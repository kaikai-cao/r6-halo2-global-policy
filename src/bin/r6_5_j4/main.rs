//! R6.5-J.4 — witnessless KeyGen -> one PK -> real K18 T0/T1 proofs.
//!
//! This driver does NOT change production code. It builds the J.1/J.3 T0 and T1
//! transitions with the real Oracle API and production witness builder, runs the
//! MockProver gates, then creates exactly one VK and one PK from the circuit
//! returned by `AasmtCircuit::without_witnesses()`. Both real proofs are created
//! with the same `&pk` and verified with `pk.get_vk()`. There is no filled-keygen
//! fallback and no retry path.

use std::fs::File;
use std::io::{BufReader, BufWriter, Write};
use std::os::raw::c_void;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use halo2_proofs::{
    dev::MockProver,
    plonk::{
        create_proof, keygen_pk, keygen_vk, verify_proof, Circuit, ProvingKey, SingleVerifier,
    },
    poly::commitment::Params,
    transcript::{Blake2bRead, Blake2bWrite},
};
use pasta_curves::{pallas::Base as F, vesta};
use rand::{rngs::StdRng, SeedableRng};

use r6f_halo2_state_transition::aasmt_circuit::{
    aasmt_tree_of, build_aasmt_witness, AasmtCircuit, AasmtWitness,
};
use r6f_halo2_state_transition::f12::apply_event_v2;
use r6f_halo2_state_transition::model::{EventKind, Oracle, RegistryEvent, ACTION_EXPORT};

const K: u32 = 18;
const N: usize = 8;
const MB: f64 = 1024.0 * 1024.0;
const GB: f64 = 1024.0 * 1024.0 * 1024.0;

const PRE_KEYGEN_PRIVATE_LIMIT_MB: f64 = 8_000.0;
const POST_KEYGEN_PRIVATE_LIMIT_MB: f64 = 12_000.0;
const PRE_KEYGEN_COMMIT_LIMIT_GB: f64 = 12.0;
const POST_KEYGEN_COMMIT_LIMIT_GB: f64 = 12.0;

const PRIVATE_HARD_MB: f64 = 38_000.0;
const AVAIL_COMMIT_HARD_GB: f64 = 0.25;
const LOW_COMMIT_TICKS_ABORT: u32 = 60; // 3 s at 50 ms sampling
const SAMPLE_INTERVAL_MS: u64 = 50;

const EXPECTED_PARAMS_SHA256: &str =
    "50645fa7a51508a3fe9e34b5b34ee31bfe6a19891364b682d801b3ca265afe33";

static KEYGEN_VK_CALLS: AtomicUsize = AtomicUsize::new(0);
static KEYGEN_PK_CALLS: AtomicUsize = AtomicUsize::new(0);
static CREATE_PROOF_CALLS: AtomicUsize = AtomicUsize::new(0);
static VERIFY_PROOF_CALLS: AtomicUsize = AtomicUsize::new(0);

fn flush_line(s: &str) {
    println!("{s}");
    let _ = std::io::stdout().flush();
}

fn epoch_ms() -> u128 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system clock after epoch")
        .as_millis()
}

#[repr(C)]
#[derive(Default)]
struct ProcessMemoryCounters {
    cb: u32,
    page_fault_count: u32,
    peak_working_set_size: usize,
    working_set_size: usize,
    quota_peak_paged_pool_usage: usize,
    quota_paged_pool_usage: usize,
    quota_peak_non_paged_pool_usage: usize,
    quota_non_paged_pool_usage: usize,
    pagefile_usage: usize,
    peak_pagefile_usage: usize,
}

#[repr(C)]
#[derive(Default)]
struct MemoryStatusEx {
    dw_length: u32,
    dw_memory_load: u32,
    ull_total_phys: u64,
    ull_avail_phys: u64,
    ull_total_page_file: u64,
    ull_avail_page_file: u64,
    ull_total_virtual: u64,
    ull_avail_virtual: u64,
    ull_avail_extended_virtual: u64,
}

#[cfg(windows)]
mod mem {
    use super::*;

    #[link(name = "psapi")]
    extern "system" {
        fn GetProcessMemoryInfo(
            process: *mut c_void,
            counters: *mut ProcessMemoryCounters,
            cb: u32,
        ) -> i32;
    }
    #[link(name = "kernel32")]
    extern "system" {
        fn GetCurrentProcess() -> *mut c_void;
        fn GlobalMemoryStatusEx(buffer: *mut MemoryStatusEx) -> i32;
    }

    pub(super) fn sample() -> Option<(usize, usize, usize)> {
        let cb = std::mem::size_of::<ProcessMemoryCounters>() as u32;
        let mut c = ProcessMemoryCounters {
            cb,
            ..Default::default()
        };
        if unsafe { GetProcessMemoryInfo(GetCurrentProcess(), &mut c, cb) } == 0 {
            return None;
        }
        Some((
            c.working_set_size,
            c.pagefile_usage,
            c.page_fault_count as usize,
        ))
    }

    pub(super) fn status() -> Option<(u32, u64, u64, u64, u64)> {
        let mut s = MemoryStatusEx {
            dw_length: std::mem::size_of::<MemoryStatusEx>() as u32,
            ..Default::default()
        };
        if unsafe { GlobalMemoryStatusEx(&mut s) } == 0 {
            return None;
        }
        Some((
            s.dw_memory_load,
            s.ull_total_phys,
            s.ull_avail_phys,
            s.ull_total_page_file,
            s.ull_avail_page_file,
        ))
    }
}

#[cfg(not(windows))]
mod mem {
    use super::*;
    pub(super) fn sample() -> Option<(usize, usize, usize)> {
        None
    }
    pub(super) fn status() -> Option<(u32, u64, u64, u64, u64)> {
        None
    }
}

/// Read both process and system resource counters. Unavailable readings are
/// never treated as a pass; they abort the run.
fn read_resource() -> (usize, usize, usize, u64) {
    match (mem::sample(), mem::status()) {
        (Some((ws, private, faults)), Some((_load, _tp, _ap, _tc, avail_commit))) => {
            (ws, private, faults, avail_commit)
        }
        _ => {
            flush_line("RESOURCE_ABORT,reason=RESOURCE_READ_UNAVAILABLE,policy=NO_DEFAULT_PASS");
            std::process::exit(99);
        }
    }
}

#[derive(Default)]
struct SampleCtx {
    stage: String,
    max_ws: usize,
    max_private: usize,
    samples: usize,
}

#[derive(Debug, Clone, Copy)]
struct StageStats {
    elapsed_ms: u128,
    peak_ws_mb: f64,
    peak_private_mb: f64,
    samples: usize,
    avail_commit_gb_end: f64,
}

struct Sampler {
    running: Arc<AtomicBool>,
    ctx: Arc<Mutex<SampleCtx>>,
    raw: Arc<Mutex<BufWriter<File>>>,
    summary: Arc<Mutex<BufWriter<File>>>,
    handle: Option<thread::JoinHandle<()>>,
}

impl Sampler {
    fn start(raw_path: &str, summary_path: &str) -> Self {
        let mut raw_file = File::create(raw_path).expect("create raw sample CSV");
        writeln!(
            raw_file,
            "epoch_ms,stage,working_set_bytes,private_usage_bytes,page_fault_count,avail_commit_gb"
        )
        .expect("raw CSV header");
        let mut summary_file = File::create(summary_path).expect("create summary CSV");
        writeln!(
            summary_file,
            "scheme,stage,elapsed_ms,peak_ws_mb,peak_private_mb,samples,avail_commit_gb_end,gate_private_limit_mb,gate_avail_commit_gb,gate_pass"
        )
        .expect("summary CSV header");

        let running = Arc::new(AtomicBool::new(true));
        let ctx = Arc::new(Mutex::new(SampleCtx {
            stage: "boot".to_string(),
            ..Default::default()
        }));
        let raw = Arc::new(Mutex::new(BufWriter::new(raw_file)));
        let summary = Arc::new(Mutex::new(BufWriter::new(summary_file)));

        let run_flag = running.clone();
        let run_ctx = ctx.clone();
        let run_raw = raw.clone();
        let run_summary = summary.clone();
        let handle = thread::spawn(move || {
            let mut low_commit_ticks = 0u32;
            while run_flag.load(Ordering::Relaxed) {
                let (ws, private, faults, avail_commit) = read_resource();
                {
                    let mut c = run_ctx.lock().unwrap();
                    c.max_ws = c.max_ws.max(ws);
                    c.max_private = c.max_private.max(private);
                    c.samples += 1;
                    let line = format!(
                        "{},{},{},{},{},{:.3}\n",
                        epoch_ms(),
                        c.stage,
                        ws,
                        private,
                        faults,
                        avail_commit as f64 / GB
                    );
                    let mut w = run_raw.lock().unwrap();
                    let _ = w.write_all(line.as_bytes());
                    let _ = w.flush();
                }
                let private_mb = private as f64 / MB;
                let avail_commit_gb = avail_commit as f64 / GB;
                let low = avail_commit_gb < AVAIL_COMMIT_HARD_GB;
                if low {
                    low_commit_ticks += 1;
                } else {
                    low_commit_ticks = 0;
                }
                if private_mb > PRIVATE_HARD_MB || low_commit_ticks >= LOW_COMMIT_TICKS_ABORT {
                    flush_line(&format!(
                        "RESOURCE_ABORT,private_mb={private_mb:.3},avail_commit_gb={avail_commit_gb:.3},low_commit_ticks={low_commit_ticks},limit_private_mb={PRIVATE_HARD_MB},limit_avail_commit_gb={AVAIL_COMMIT_HARD_GB},sustained_ticks={LOW_COMMIT_TICKS_ABORT}"
                    ));
                    let _ = run_raw.lock().unwrap().flush();
                    let _ = run_summary.lock().unwrap().flush();
                    std::process::exit(99);
                }
                thread::sleep(Duration::from_millis(SAMPLE_INTERVAL_MS));
            }
        });

        Sampler {
            running,
            ctx,
            raw,
            summary,
            handle: Some(handle),
        }
    }

    fn write_summary_row(
        &self,
        scheme: &str,
        stage: &str,
        elapsed_ms: u128,
        peak_ws_mb: f64,
        peak_private_mb: f64,
        samples: usize,
        avail_commit_gb: f64,
        gate: Option<(f64, f64, bool)>,
    ) {
        let mut w = self.summary.lock().unwrap();
        match gate {
            Some((private_limit, commit_limit, pass)) => {
                let _ = writeln!(
                    w,
                    "{scheme},{stage},{elapsed_ms},{peak_ws_mb:.3},{peak_private_mb:.3},{samples},{avail_commit_gb:.3},{private_limit:.1},{commit_limit:.2},{pass}"
                );
            }
            None => {
                let _ = writeln!(
                    w,
                    "{scheme},{stage},{elapsed_ms},{peak_ws_mb:.3},{peak_private_mb:.3},{samples},{avail_commit_gb:.3},,,,"
                );
            }
        }
        let _ = w.flush();
    }

    fn stage<T>(&self, scheme: &str, name: &str, f: impl FnOnce() -> T) -> (T, StageStats) {
        {
            let mut c = self.ctx.lock().unwrap();
            c.stage = name.to_string();
            c.max_ws = 0;
            c.max_private = 0;
            c.samples = 0;
        }
        flush_line(&format!(
            "STAGE_BEGIN,scheme={scheme},stage={name},ts_ms={}",
            epoch_ms()
        ));
        let started = Instant::now();
        let out = f();
        let elapsed_ms = started.elapsed().as_millis();
        let (final_ws, final_private, _, final_commit) = read_resource();
        let c = self.ctx.lock().unwrap();
        let peak_ws = c.max_ws.max(final_ws);
        let peak_private = c.max_private.max(final_private);
        let stats = StageStats {
            elapsed_ms,
            peak_ws_mb: peak_ws as f64 / MB,
            peak_private_mb: peak_private as f64 / MB,
            samples: c.samples,
            avail_commit_gb_end: final_commit as f64 / GB,
        };
        drop(c);
        self.write_summary_row(
            scheme,
            name,
            stats.elapsed_ms,
            stats.peak_ws_mb,
            stats.peak_private_mb,
            stats.samples,
            stats.avail_commit_gb_end,
            None,
        );
        flush_line(&format!(
            "STAGE_END,scheme={scheme},stage={name},elapsed_ms={},peak_ws_mb={:.3},peak_private_mb={:.3},samples={},avail_commit_gb_end={:.3}",
            stats.elapsed_ms,
            stats.peak_ws_mb,
            stats.peak_private_mb,
            stats.samples,
            stats.avail_commit_gb_end
        ));
        (out, stats)
    }

    fn gate_check(&self, label: &str, private_limit_mb: f64, commit_limit_gb: f64) -> bool {
        let (ws, private, _faults, avail_commit) = read_resource();
        let private_mb = private as f64 / MB;
        let avail_commit_gb = avail_commit as f64 / GB;
        let pass = private_mb < private_limit_mb && avail_commit_gb > commit_limit_gb;
        flush_line(&format!(
            "RESOURCE_GATE,label={label},private_mb={private_mb:.3},avail_commit_gb={avail_commit_gb:.3},limit_private_mb={private_limit_mb:.1},limit_avail_commit_gb={commit_limit_gb:.2},pass={pass}"
        ));
        self.write_summary_row(
            "GATE",
            label,
            0,
            ws as f64 / MB,
            private_mb,
            1,
            avail_commit_gb,
            Some((private_limit_mb, commit_limit_gb, pass)),
        );
        pass
    }

    fn stop(&mut self) {
        self.running.store(false, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
        let _ = self.raw.lock().unwrap().flush();
        let _ = self.summary.lock().unwrap().flush();
    }
}

fn write_bytes(path: &str, bytes: &[u8]) {
    let mut f = File::create(path).unwrap_or_else(|e| panic!("create {path}: {e}"));
    f.write_all(bytes)
        .unwrap_or_else(|e| panic!("write {path}: {e}"));
    flush_line(&format!("ARTIFACT,path={path},bytes={}", bytes.len()));
}

fn field_value<'a>(text: &'a str, key: &str) -> Option<&'a str> {
    text.lines()
        .find_map(|line| line.strip_prefix(&format!("{key}=")))
}

fn tag_at(index: usize) -> F {
    F::from(1000u64 + index as u64)
}

fn sealed_genesis(n: usize) -> Oracle {
    let mut oracle = Oracle::new();
    for i in 0..n {
        oracle
            .enroll_agent(tag_at(i))
            .unwrap_or_else(|e| panic!("enroll agent {i}: {}", e.reason));
    }
    oracle
        .seal_genesis()
        .unwrap_or_else(|e| panic!("seal genesis: {}", e.reason));
    assert!(oracle.genesis_sealed(), "genesis must be sealed");
    oracle
}

fn reg_event(id: u64, epoch: u64, budget: u64) -> RegistryEvent {
    RegistryEvent {
        kind: EventKind::Register,
        id: F::from(id),
        issuer: F::from(7u64),
        tag: tag_at(0),
        action: ACTION_EXPORT,
        budget,
        epoch,
    }
}

fn apply_register(oracle: &Oracle, event: &RegistryEvent) -> Oracle {
    let mut after = oracle.clone();
    apply_event_v2(&mut after, event)
        .unwrap_or_else(|e| panic!("apply_event_v2 rejected legal REGISTER: {}", e.reason));
    after
}

fn witness_and_instance(
    before: &Oracle,
    after: &Oracle,
    event: &RegistryEvent,
) -> (AasmtWitness, Vec<F>) {
    let w = build_aasmt_witness(before, after, event)
        .unwrap_or_else(|e| panic!("production build_aasmt_witness: {}", e.reason));
    let t0 = aasmt_tree_of(
        before
            .agent(&event.tag)
            .expect("target agent in before state"),
    );
    let t1 = aasmt_tree_of(
        after
            .agent(&event.tag)
            .expect("target agent in after state"),
    );
    let inst = w.instance(t0.root().0, t1.root().0);
    (w, inst)
}

fn audit_transition(
    label: &str,
    before: &Oracle,
    after: &Oracle,
    event: &RegistryEvent,
    w: &AasmtWitness,
    inst: &[F],
) {
    let a0 = before.agent(&event.tag).expect("target before");
    let a1 = after.agent(&event.tag).expect("target after");
    assert_eq!(
        w.base.record_epoch_new, a1.version,
        "record_epoch_new != st1.version"
    );
    assert_eq!(event.id, F::from(if label == "T0" { 100 } else { 101 }));
    assert_eq!(
        event.epoch, a0.version,
        "event epoch must equal local version"
    );
    assert_eq!(
        a1.version,
        a0.version + 1,
        "local version must advance by 1"
    );
    assert_eq!(
        after.global_version(),
        before.global_version() + 1,
        "GV must advance by 1"
    );
    assert_eq!(w.global_version_old, before.global_version());
    assert_eq!(w.global_version_new, after.global_version());
    assert_eq!(inst.len(), 7);
    assert_eq!(inst[3], F::from(before.global_version()));
    assert_eq!(inst[4], F::from(after.global_version()));
    for i in 1..N {
        let t = tag_at(i);
        let b0 = before.agent(&t).expect("non-target before");
        let b1 = after.agent(&t).expect("non-target after");
        assert_eq!(b0.records, b1.records, "non-target records changed");
        assert_eq!(b0.aggregate, b1.aggregate, "non-target aggregate changed");
        assert_eq!(
            b0.aggregate_blinding, b1.aggregate_blinding,
            "non-target blinding changed"
        );
        assert_eq!(b0.version, b1.version, "non-target version changed");
    }
    flush_line(&format!(
        "TRANSITION_AUDIT,label={label},event_id={:?},issuer=7,action=EXPORT,budget={},event_epoch={},local_old={},local_new={},record_epoch_new={},gv_old={},gv_new={},non_target_unchanged=true,instances=7",
        event.id, event.budget, event.epoch, a0.version, a1.version,
        w.base.record_epoch_new, w.global_version_old, w.global_version_new
    ));
}

#[derive(Debug, Clone)]
struct MockOutcome {
    passed: bool,
    failures: usize,
    first: Option<String>,
}

impl MockOutcome {
    fn error(msg: &str) -> Self {
        Self {
            passed: false,
            failures: 0,
            first: Some(msg.to_string()),
        }
    }
}

fn mock_check(label: &str, w: &AasmtWitness, inst: &[F]) -> MockOutcome {
    let prover = match MockProver::run(
        K,
        &AasmtCircuit {
            witness: Some(w.clone()),
        },
        vec![inst.to_vec()],
    ) {
        Ok(p) => p,
        Err(e) => {
            flush_line(&format!(
                "MOCK_RESULT,label={label},status=RUN_ERROR,error={e:?}"
            ));
            return MockOutcome::error("MockProver::run error");
        }
    };
    match prover.verify() {
        Ok(()) => {
            flush_line(&format!("MOCK_RESULT,label={label},status=PASS,failures=0"));
            MockOutcome {
                passed: true,
                failures: 0,
                first: None,
            }
        }
        Err(failures) => {
            flush_line(&format!(
                "MOCK_RESULT,label={label},status=FAIL,failures={},first={:?}",
                failures.len(),
                failures.first()
            ));
            for (i, f) in failures.iter().take(8).enumerate() {
                flush_line(&format!("MOCK_FAILURE,label={label},index={i},debug={f:?}"));
            }
            MockOutcome {
                passed: false,
                failures: failures.len(),
                first: Some(format!("{:?}", failures.first())),
            }
        }
    }
}

fn prove_and_verify(
    params: &Params<vesta::Affine>,
    pk: &ProvingKey<vesta::Affine>,
    sampler: &Sampler,
    label: &str,
    w: &AasmtWitness,
    inst: &[F],
    seed: u64,
) -> bool {
    flush_line(&format!(
        "SHARED_PK_USAGE,label={label},pk_object=SINGLE,pk_ref=&pk,vk_source=pk.get_vk(),transcript=FRESH_BLAKE2B,rng_seed={seed}"
    ));
    let create_calls = CREATE_PROOF_CALLS.fetch_add(1, Ordering::SeqCst) + 1;
    let (proof, _) = sampler.stage(label, "create_proof", || {
        let circuit = AasmtCircuit {
            witness: Some(w.clone()),
        };
        let inst_refs: Vec<&[F]> = vec![inst];
        let all: Vec<&[&[F]]> = vec![&inst_refs];
        let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
        match create_proof(
            params,
            pk,
            &[circuit],
            &all,
            StdRng::seed_from_u64(seed),
            &mut transcript,
        ) {
            Ok(()) => Ok(transcript.finalize()),
            Err(e) => Err(format!("{e:?}")),
        }
    });
    let proof = match proof {
        Ok(p) => p,
        Err(e) => {
            flush_line(&format!(
                "PROOF,label={label},create=false,error={e},create_calls={create_calls}"
            ));
            return false;
        }
    };
    let path = if label == "T0" {
        "results/R6.5-J.4/t0-witnessless-keygen-proof.bin"
    } else {
        "results/R6.5-J.4/t1-witnessless-keygen-proof.bin"
    };
    write_bytes(path, &proof);
    flush_line(&format!(
        "PROOF,label={label},create=true,bytes={},seed={},path={path},create_calls={create_calls},pk_object=SINGLE",
        proof.len(),
        seed
    ));

    let verify_calls = VERIFY_PROOF_CALLS.fetch_add(1, Ordering::SeqCst) + 1;
    let verify_ok = sampler
        .stage(label, "verify_proof", || {
            let inst_refs: Vec<&[F]> = vec![inst];
            let all: Vec<&[&[F]]> = vec![&inst_refs];
            let mut reader = Blake2bRead::init(&proof[..]);
            match verify_proof(
                params,
                pk.get_vk(),
                SingleVerifier::new(params),
                &all,
                &mut reader,
            ) {
                Ok(()) => true,
                Err(e) => {
                    flush_line(&format!("PROOF,label={label},verify=false,error={e:?}"));
                    false
                }
            }
        })
        .0;
    drop(proof);
    if verify_ok {
        flush_line(&format!(
            "PROOF,label={label},verify=true,vk_source=pk.get_vk(),verify_calls={verify_calls}"
        ));
    }
    verify_ok
}

fn main() {
    flush_line(&format!(
        "RUN,R6.5-J.4,pid={},K={},N={},circuit=B1_PRODUCTION,keygen_mode=WITNESSLESS_ONLY,fallback=FORBIDDEN",
        std::process::id(),
        K,
        N
    ));
    match mem::status() {
        Some((load, total_phys, avail_phys, total_commit, avail_commit)) => {
            flush_line(&format!(
                "SYSTEM_MEM,load_pct={load},total_phys_gb={:.2},avail_phys_gb={:.2},total_commit_gb={:.2},avail_commit_gb={:.2}",
                total_phys as f64 / GB,
                avail_phys as f64 / GB,
                total_commit as f64 / GB,
                avail_commit as f64 / GB
            ));
        }
        None => {
            flush_line("RESOURCE_ABORT,reason=SYSTEM_MEM_UNAVAILABLE,policy=NO_DEFAULT_PASS");
            std::process::exit(99);
        }
    }

    let mut sampler = Sampler::start(
        "results/R6.5-J.4/resource-samples.csv",
        "results/R6.5-J.4/resource-summary.csv",
    );

    let genesis = sampler
        .stage("SHARED", "scenario_oracle", || sealed_genesis(N))
        .0;
    let ev0 = reg_event(100, 0, 20);
    let after0 = apply_register(&genesis, &ev0);
    let ev1 = reg_event(101, 1, 20);
    let after1 = apply_register(&after0, &ev1);
    flush_line(&format!(
        "SCENARIO_CHAIN,genesis_sealed=true,n={},t0_gv={},t1_gv={},t0_local={},t1_local={}",
        N,
        after0.global_version(),
        after1.global_version(),
        after0.agent(&tag_at(0)).unwrap().version,
        after1.agent(&tag_at(0)).unwrap().version
    ));

    let (w0, inst0) = sampler
        .stage("T0", "scenario_witness", || {
            witness_and_instance(&genesis, &after0, &ev0)
        })
        .0;
    let (w1, inst1) = sampler
        .stage("T1", "scenario_witness", || {
            witness_and_instance(&after0, &after1, &ev1)
        })
        .0;
    audit_transition("T0", &genesis, &after0, &ev0, &w0, &inst0);
    audit_transition("T1", &after0, &after1, &ev1, &w1, &inst1);
    assert_eq!(inst0.len(), 7, "T0 must have seven instances");
    assert_eq!(inst1.len(), 7, "T1 must have seven instances");
    assert_eq!(inst0[1], inst1[0], "global root continuity failed");
    assert_eq!(inst0[4], inst1[3], "GV continuity failed");
    flush_line(&format!(
        "INSTANCE_CONTINUITY,t0_instances=7,t1_instances=7,global_root_continuous={},gv_continuous={},t0_gv_new={:?},t1_gv_old={:?}",
        inst0[1] == inst1[0],
        inst0[4] == inst1[3],
        inst0[4],
        inst1[3]
    ));
    flush_line(&format!(
        "WITNESS_DIFF,record_epoch_new={}->{},event_id={:?}->{:?},event_epoch={}->{},local={}->{},gv={}->{},c_event={:?}->{:?},root_old={:?}->{:?},root_new={:?}->{:?}",
        w0.base.record_epoch_new,
        w1.base.record_epoch_new,
        w0.base.id,
        w1.base.id,
        w0.base.epoch,
        w1.base.epoch,
        w0.base.version_old,
        w1.base.version_old,
        w0.global_version_old,
        w1.global_version_old,
        inst0[2],
        inst1[2],
        inst0[0],
        inst1[0],
        inst0[1],
        inst1[1]
    ));
    drop(genesis);
    drop(after0);
    drop(after1);
    drop(ev0);
    drop(ev1);

    let mock0 = sampler
        .stage("MOCK", "mock_prover_t0", || mock_check("T0", &w0, &inst0))
        .0;
    let mock1 = sampler
        .stage("MOCK", "mock_prover_t1", || mock_check("T1", &w1, &inst1))
        .0;
    let mut w_neg = w1.clone();
    w_neg.base.record_epoch_new = w1.base.version_new + 7;
    flush_line(&format!(
        "MOCK_NEG_SETUP,label=EPOCH_NEG,base_version_new={},legal_record_epoch_new={},tampered_record_epoch_new={},instances_unchanged=true",
        w1.base.version_new, w1.base.record_epoch_new, w_neg.base.record_epoch_new
    ));
    let neg = sampler
        .stage("MOCK", "mock_prover_epoch_neg", || {
            mock_check("EPOCH_NEG", &w_neg, &inst1)
        })
        .0;
    let first_neg = neg.first.clone().unwrap_or_else(|| "none".to_string());
    let epoch_gate_hit = first_neg.contains("epoch binding");
    flush_line(&format!(
        "MOCK_NEG_GATE,label=EPOCH_NEG,passed={},failures={},first_evidence={first_neg}",
        neg.passed, neg.failures
    ));
    drop(w_neg);
    if !mock0.passed || !mock1.passed || neg.passed || !epoch_gate_hit {
        flush_line(&format!(
            "RESULT,decision=NO-GO-J.4,mock_gate_fail=true,t0={},t1={},epoch_neg_rejected={},keygen_stage=NOT_RUN",
            mock0.passed, mock1.passed, !neg.passed
        ));
        sampler.stop();
        return;
    }

    let preflight = std::fs::read_to_string("results/R6.5-J.4/params-hash-preflight.txt")
        .expect("J.4 params hash preflight");
    let actual = field_value(&preflight, "ACTUAL_SHA256").unwrap_or("");
    let expected = field_value(&preflight, "EXPECTED_SHA256").unwrap_or("");
    let j1_record = field_value(&preflight, "J1_RECORD_SHA256").unwrap_or("");
    let consistent = field_value(&preflight, "ALL_CONSISTENT").unwrap_or("");
    assert_eq!(
        actual, EXPECTED_PARAMS_SHA256,
        "external Params body hash mismatch"
    );
    assert_eq!(
        expected, EXPECTED_PARAMS_SHA256,
        "preflight expected digest mismatch"
    );
    assert_eq!(
        j1_record, EXPECTED_PARAMS_SHA256,
        "J.1 record digest mismatch"
    );
    assert_eq!(consistent, "True", "preflight consistency flag mismatch");
    flush_line(&format!(
        "PARAMS_PREFLIGHT,path=results/R6.5-I/params-k18.bin,source=EXTERNAL_PYTHON_SHA256,actual={actual},expected={expected},j1_record={j1_record},all_consistent=true,computed_in_process=false"
    ));

    let params = sampler
        .stage("SHARED", "params_load", || {
            let path = "results/R6.5-I/params-k18.bin";
            let f = File::open(path).unwrap_or_else(|e| panic!("open I params cache: {e}"));
            Params::<vesta::Affine>::read(&mut BufReader::new(f))
                .unwrap_or_else(|e| panic!("read I params cache: {e}"))
        })
        .0;
    flush_line("PARAMS,cache=hit,regenerated=false,sha256_computed_externally=true");

    if !sampler.gate_check(
        "pre_keygen",
        PRE_KEYGEN_PRIVATE_LIMIT_MB,
        PRE_KEYGEN_COMMIT_LIMIT_GB,
    ) {
        flush_line("RESULT,decision=NO-GO-J.4,resource_gate=pre_keygen,keygen_stage=NOT_RUN");
        sampler.stop();
        return;
    }

    let filled_t0 = AasmtCircuit {
        witness: Some(w0.clone()),
    };
    let keygen_circuit = filled_t0.without_witnesses();
    assert!(
        keygen_circuit.witness.is_none(),
        "keygen circuit must be witnessless"
    );
    drop(filled_t0);
    flush_line(
        "WITNESSLESS_KEYGEN_CIRCUIT,derived_from=filled_t0_clone,witness_is_none=true,original_witness_not_retained=true",
    );
    flush_line(
        "LAYOUT_MODE,mode=witnessless,placeholder=for_unknown_layout,early_return=false,advice_values=unknown,fixed_tables_and_domain_separators=known",
    );

    flush_line("KEYGEN_PLAN,vk_calls=1,pk_calls=1,keygen_mode=WITNESSLESS");
    let (vk, vk_stats) = sampler.stage("KEYGEN", "keygen_vk", || {
        KEYGEN_VK_CALLS.fetch_add(1, Ordering::SeqCst);
        keygen_vk(&params, &keygen_circuit)
            .unwrap_or_else(|e| panic!("witnessless keygen_vk failed; no fallback: {e}"))
    });
    flush_line(&format!(
        "KEYGEN_RESULT,mode=WITNESSLESS,keygen_vk=1,elapsed_ms={},peak_private_mb={:.3}",
        vk_stats.elapsed_ms, vk_stats.peak_private_mb
    ));
    let (pk, pk_stats) = sampler.stage("KEYGEN", "keygen_pk", || {
        KEYGEN_PK_CALLS.fetch_add(1, Ordering::SeqCst);
        keygen_pk(&params, vk, &keygen_circuit)
            .unwrap_or_else(|e| panic!("witnessless keygen_pk failed; no fallback: {e}"))
    });
    flush_line(&format!(
        "KEYGEN_RESULT,mode=WITNESSLESS,keygen_pk=1,elapsed_ms={},peak_private_mb={:.3}",
        pk_stats.elapsed_ms, pk_stats.peak_private_mb
    ));
    let vk_calls = KEYGEN_VK_CALLS.load(Ordering::SeqCst);
    let pk_calls = KEYGEN_PK_CALLS.load(Ordering::SeqCst);
    assert_eq!(vk_calls, 1, "formal keygen_vk must be called exactly once");
    assert_eq!(pk_calls, 1, "formal keygen_pk must be called exactly once");
    flush_line(&format!(
        "KEYGEN_CALL_COUNTS,vk={vk_calls},pk={pk_calls},fallback_calls=0"
    ));
    flush_line("KEYGEN_DONE,keygen_mode=WITNESSLESS,vk=1,pk=1,same_circuit=true");
    drop(keygen_circuit);

    if !sampler.gate_check(
        "after_keygen_pk_before_t0",
        POST_KEYGEN_PRIVATE_LIMIT_MB,
        POST_KEYGEN_COMMIT_LIMIT_GB,
    ) {
        flush_line("RESULT,decision=NO-GO-J.4,resource_gate=after_keygen_pk_before_t0,real_proof_stage=NOT_RUN");
        sampler.stop();
        return;
    }

    let ok0 = prove_and_verify(&params, &pk, &sampler, "T0", &w0, &inst0, 20_261_129_941);
    if !ok0 {
        flush_line("RESULT,decision=NO-GO-J.4,t0_real_proof_fail=true,t1_stage=NOT_RUN");
        sampler.stop();
        return;
    }

    drop(w0);
    drop(inst0);
    thread::sleep(Duration::from_secs(5));
    if !sampler.gate_check(
        "after_t0_before_t1",
        POST_KEYGEN_PRIVATE_LIMIT_MB,
        POST_KEYGEN_COMMIT_LIMIT_GB,
    ) {
        flush_line("RESULT,decision=NO-GO-J.4,resource_gate=after_t0_before_t1,t1_stage=NOT_RUN");
        sampler.stop();
        return;
    }

    let ok1 = prove_and_verify(&params, &pk, &sampler, "T1", &w1, &inst1, 20_261_129_942);
    let create_calls = CREATE_PROOF_CALLS.load(Ordering::SeqCst);
    let verify_calls = VERIFY_PROOF_CALLS.load(Ordering::SeqCst);
    let decision = if ok1 { "GO-J.4" } else { "NO-GO-J.4" };
    flush_line(&format!(
        "RESULT,decision={decision},t0_create_verify=true,t1_create_verify={ok1},keygen_mode=WITNESSLESS,vk_calls={vk_calls},pk_calls={pk_calls},create_calls={create_calls},verify_calls={verify_calls},one_pk_object=true,vk_source=pk.get_vk(),fallback=NOT_USED"
    ));
    sampler.stop();
}

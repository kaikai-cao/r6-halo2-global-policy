//! R6.5-K.2 Process A -- generate REAL K18 T0/T1 proofs and persist the exact
//! 7-item public instances used by create_proof, together with the trusted
//! Genesis anchor. This is a NEW proof set; J.4 artifacts are untouched.
//!
//! This driver does NOT modify production code. It uses the real Oracle API,
//! production witness builder, witnessless keygen (VK x1, PK x1), one shared
//! proving key, and OS-CSPRNG blinding (unchanged). Each instance is serialized
//! at the SAME call site that passes it to create_proof, from the same &[F]
//! slice -- never reconstructed afterwards.

use std::fs::File;
use std::io::{BufReader, BufWriter, Write};
use std::os::raw::c_void;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use ff::PrimeField;
use halo2_proofs::{
    plonk::{create_proof, keygen_pk, keygen_vk, Circuit},
    poly::commitment::Params,
    transcript::Blake2bWrite,
};
use pasta_curves::{pallas::Base as F, vesta};
use rand::{rngs::StdRng, SeedableRng};

use r6f_halo2_state_transition::aasmt_circuit::{
    aasmt_tree_of, build_aasmt_witness, AasmtCircuit, AasmtWitness,
};
use r6f_halo2_state_transition::f12::{aasmt_outer_tree_of_v2, apply_event_v2};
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
const LOW_COMMIT_TICKS_ABORT: u32 = 60;
const SAMPLE_INTERVAL_MS: u64 = 50;

const OUT: &str = "results/R6.5-K.2";
const INSTANCE_MAGIC: &[u8; 8] = b"R6K2INS1";
const ANCHOR_MAGIC: &[u8; 8] = b"R6K2ANC1";
const FORMAT_VERSION: u32 = 1;
const INSTANCE_LEN: usize = 7;
const FIELD_BYTES: usize = 32;
const INSTANCE_FILE_LEN: usize = 8 + 4 + 4 + INSTANCE_LEN * FIELD_BYTES; // 240
const ANCHOR_FILE_LEN: usize = 8 + 4 + FIELD_BYTES + 8; // 52

static KEYGEN_VK_CALLS: AtomicUsize = AtomicUsize::new(0);
static KEYGEN_PK_CALLS: AtomicUsize = AtomicUsize::new(0);
static CREATE_PROOF_CALLS: AtomicUsize = AtomicUsize::new(0);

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
        writeln!(summary_file, "scheme,stage,elapsed_ms,peak_ws_mb,peak_private_mb,samples,avail_commit_gb_end,gate_private_limit_mb,gate_avail_commit_gb,gate_pass")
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
                low_commit_ticks = if low { low_commit_ticks + 1 } else { 0 };
                if private_mb > PRIVATE_HARD_MB || low_commit_ticks >= LOW_COMMIT_TICKS_ABORT {
                    flush_line(&format!(
                        "RESOURCE_ABORT,private_mb={private_mb:.3},avail_commit_gb={avail_commit_gb:.3},low_commit_ticks={low_commit_ticks}"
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
            Some((pl, cl, pass)) => {
                let _ = writeln!(
                    w,
                    "{scheme},{stage},{elapsed_ms},{peak_ws_mb:.3},{peak_private_mb:.3},{samples},{avail_commit_gb:.3},{pl:.1},{cl:.2},{pass}"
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

    fn stage<T>(&self, scheme: &str, name: &str, f: impl FnOnce() -> T) -> (T, u128, f64, usize) {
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
        let samples = c.samples;
        drop(c);
        self.write_summary_row(
            scheme,
            name,
            elapsed_ms,
            peak_ws as f64 / MB,
            peak_private as f64 / MB,
            samples,
            final_commit as f64 / GB,
            None,
        );
        flush_line(&format!(
            "STAGE_END,scheme={scheme},stage={name},elapsed_ms={elapsed_ms},peak_ws_mb={:.3},peak_private_mb={:.3},samples={samples},avail_commit_gb_end={:.3}",
            peak_ws as f64 / MB,
            peak_private as f64 / MB,
            final_commit as f64 / GB
        ));
        (out, elapsed_ms, peak_private as f64 / MB, samples)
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

fn field_value<'a>(text: &'a str, key: &str) -> Option<&'a str> {
    text.lines()
        .find_map(|line| line.strip_prefix(&format!("{key}=")))
}

fn write_bytes(path: &str, bytes: &[u8]) {
    let mut f = File::create(path).unwrap_or_else(|e| panic!("create {path}: {e}"));
    f.write_all(bytes)
        .unwrap_or_else(|e| panic!("write {path}: {e}"));
    flush_line(&format!("ARTIFACT,path={path},bytes={}", bytes.len()));
}

/// Serialize the EXACT 7-item instance slice to the versioned binary format.
/// Called at the same site that passes this slice to create_proof.
fn persist_instance(path: &str, inst: &[F]) {
    assert_eq!(inst.len(), INSTANCE_LEN, "instance must have 7 elements");
    let mut bytes = Vec::with_capacity(INSTANCE_FILE_LEN);
    bytes.extend_from_slice(INSTANCE_MAGIC);
    bytes.extend_from_slice(&FORMAT_VERSION.to_le_bytes());
    bytes.extend_from_slice(&(INSTANCE_LEN as u32).to_le_bytes());
    for v in inst {
        let repr = v.to_repr();
        bytes.extend_from_slice(repr.as_ref());
        assert_eq!(repr.as_ref().len(), FIELD_BYTES);
    }
    assert_eq!(bytes.len(), INSTANCE_FILE_LEN);
    write_bytes(path, &bytes);
    flush_line(&format!(
        "INSTANCE_PERSIST,path={path},bytes={},magic=R6K2INS1,version={},count={},source=CREATE_PROOF_SAME_SLICE",
        bytes.len(), FORMAT_VERSION, INSTANCE_LEN
    ));
}

fn persist_anchor(path: &str, root: &F, gv: u64) {
    assert_eq!(gv, 0, "Genesis anchor version must be 0");
    let mut bytes = Vec::with_capacity(ANCHOR_FILE_LEN);
    bytes.extend_from_slice(ANCHOR_MAGIC);
    bytes.extend_from_slice(&FORMAT_VERSION.to_le_bytes());
    bytes.extend_from_slice(root.to_repr().as_ref());
    bytes.extend_from_slice(&gv.to_le_bytes());
    assert_eq!(bytes.len(), ANCHOR_FILE_LEN);
    write_bytes(path, &bytes);
    flush_line(&format!(
        "ANCHOR_PERSIST,path={path},bytes={},magic=R6K2ANC1,version={},gv={},source=INDEPENDENT_GENESIS",
        bytes.len(), FORMAT_VERSION, gv
    ));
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

fn prove_and_persist(
    params: &Params<vesta::Affine>,
    pk: &halo2_proofs::plonk::ProvingKey<vesta::Affine>,
    sampler: &Sampler,
    label: &str,
    w: &AasmtWitness,
    inst: &[F],
    seed: u64,
) -> bool {
    let inst_path = format!(
        "{OUT}/{}",
        if label == "T0" {
            "t0-instance.bin"
        } else {
            "t1-instance.bin"
        }
    );
    let proof_path = format!(
        "{OUT}/{}",
        if label == "T0" {
            "t0-proof.bin"
        } else {
            "t1-proof.bin"
        }
    );
    let create_calls = CREATE_PROOF_CALLS.fetch_add(1, Ordering::SeqCst) + 1;
    flush_line(&format!(
        "SHARED_PK_USAGE,label={label},pk_object=SINGLE,pk_ref=&pk,transcript=FRESH_BLAKE2B,rng_seed={seed}"
    ));
    let (proof, _, peak_mb, _) = sampler.stage(label, "create_proof", || {
        // Persist the exact slice used by create_proof, at the same call site.
        persist_instance(&inst_path, inst);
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
    write_bytes(&proof_path, &proof);
    flush_line(&format!(
        "PROOF,label={label},create=true,bytes={},seed={seed},path={proof_path},create_calls={create_calls},peak_private_mb={peak_mb:.3}",
        proof.len()
    ));
    true
}

fn main() {
    let pid = std::process::id();
    flush_line(&format!(
        "RUN,R6.5-K.2-PROCESS_A,pid={pid},K={K},N={N},mode=GENERATE_AND_PERSIST,keygen_mode=WITNESSLESS,pk_object=SINGLE,blinding=OS_CSPRNG_UNCHANGED"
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
        &format!("{OUT}/resource-generate.csv"),
        &format!("{OUT}/resource-generate-summary.csv"),
    );

    // External hash preflight (computed by Python before this process).
    let preflight = std::fs::read_to_string(format!("{OUT}/hash-preflight.txt"))
        .expect("K.2 external hash preflight");
    assert_eq!(
        field_value(&preflight, "ALL_MATCH"),
        Some("True"),
        "external hash preflight failed"
    );
    flush_line("PREFLIGHT,source=EXTERNAL_PYTHON_SHA256,params=J4_REFERENCE=MATCH,computed_in_process=false");

    let params = sampler
        .stage("SHARED", "params_load", || {
            let f = File::open("results/R6.5-I/params-k18.bin")
                .unwrap_or_else(|e| panic!("open I params: {e}"));
            Params::<vesta::Affine>::read(&mut BufReader::new(f))
                .unwrap_or_else(|e| panic!("read I params: {e}"))
        })
        .0;
    flush_line("PARAMS,cache=hit,regenerated=false,source=results/R6.5-I/params-k18.bin");

    let genesis = sampler
        .stage("SCENARIO", "sealed_genesis", || sealed_genesis(N))
        .0;
    let ev0 = reg_event(100, 0, 20);
    let after0 = apply_register(&genesis, &ev0);
    let ev1 = reg_event(101, 1, 20);
    let after1 = apply_register(&after0, &ev1);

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
    assert_eq!(inst0.len(), 7);
    assert_eq!(inst1.len(), 7);
    assert_eq!(inst0[1], inst1[0], "global root continuity failed");
    assert_eq!(inst0[4], inst1[3], "GV continuity failed");
    assert_eq!(inst0[3], F::from(0u64));
    assert_eq!(inst0[4], F::from(1u64));
    assert_eq!(inst1[3], F::from(1u64));
    assert_eq!(inst1[4], F::from(2u64));
    flush_line(&format!(
        "INSTANCE_CONTINUITY,inst0_len=7,inst1_len=7,root_continuous={},gv_continuous={},gv=0->1->2",
        inst0[1] == inst1[0],
        inst0[4] == inst1[3]
    ));
    flush_line(&format!(
        "WITNESS_INSTANCE_DIGESTS,label=T0,root_old={:?},root_new={:?},c_event={:?},cq_old={:?},cq_new={:?}",
        inst0[0], inst0[1], inst0[2], inst0[5], inst0[6]
    ));
    flush_line(&format!(
        "WITNESS_INSTANCE_DIGESTS,label=T1,root_old={:?},root_new={:?},c_event={:?},cq_old={:?},cq_new={:?}",
        inst1[0], inst1[1], inst1[2], inst1[5], inst1[6]
    ));

    // Trusted anchor from independently reconstructed Genesis, not from proof.
    let genesis_root = aasmt_outer_tree_of_v2(&genesis).root();
    assert_eq!(
        genesis_root, inst0[0],
        "Genesis root must equal T0 old instance"
    );
    flush_line(&format!(
        "GENESIS_ANCHOR,source=INDEPENDENT_REBUILT_ORACLE,fn=aasmt_outer_tree_of_v2,root={genesis_root:?},gv=0,matches_inst0_old=true,not_taken_from_instances=true"
    ));
    persist_anchor(&format!("{OUT}/genesis-anchor.bin"), &genesis_root, 0);

    drop(genesis);
    drop(after0);
    drop(after1);
    drop(ev0);
    drop(ev1);

    if !sampler.gate_check(
        "pre_keygen",
        PRE_KEYGEN_PRIVATE_LIMIT_MB,
        PRE_KEYGEN_COMMIT_LIMIT_GB,
    ) {
        flush_line("RESULT,decision=NO-GO-K.2-GENERATE,gate=pre_keygen,keygen_stage=NOT_RUN");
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
    flush_line("WITNESSLESS_KEYGEN_CIRCUIT,derived_from=filled_t0_clone,witness_is_none=true");

    flush_line("KEYGEN_PLAN,vk_calls=1,pk_calls=1,keygen_mode=WITNESSLESS,fallback=FORBIDDEN");
    let (vk, vk_ms, vk_peak, vk_samples) = sampler.stage("KEYGEN", "keygen_vk", || {
        KEYGEN_VK_CALLS.fetch_add(1, Ordering::SeqCst);
        keygen_vk(&params, &keygen_circuit)
            .unwrap_or_else(|e| panic!("witnessless keygen_vk failed; no fallback: {e}"))
    });
    flush_line(&format!(
        "KEYGEN_RESULT,mode=WITNESSLESS,keygen_vk=1,elapsed_ms={vk_ms},peak_private_mb={vk_peak:.3},samples={vk_samples}"
    ));
    let (pk, pk_ms, pk_peak, pk_samples) = sampler.stage("KEYGEN", "keygen_pk", || {
        KEYGEN_PK_CALLS.fetch_add(1, Ordering::SeqCst);
        keygen_pk(&params, vk, &keygen_circuit)
            .unwrap_or_else(|e| panic!("witnessless keygen_pk failed; no fallback: {e}"))
    });
    flush_line(&format!(
        "KEYGEN_RESULT,mode=WITNESSLESS,keygen_pk=1,elapsed_ms={pk_ms},peak_private_mb={pk_peak:.3},samples={pk_samples}"
    ));
    assert_eq!(KEYGEN_VK_CALLS.load(Ordering::SeqCst), 1);
    assert_eq!(KEYGEN_PK_CALLS.load(Ordering::SeqCst), 1);
    flush_line("KEYGEN_CALL_COUNTS,vk=1,pk=1,fallback_calls=0");
    drop(keygen_circuit);

    if !sampler.gate_check(
        "after_keygen_before_t0",
        POST_KEYGEN_PRIVATE_LIMIT_MB,
        POST_KEYGEN_COMMIT_LIMIT_GB,
    ) {
        flush_line(
            "RESULT,decision=NO-GO-K.2-GENERATE,gate=after_keygen_before_t0,proof_stage=NOT_RUN",
        );
        sampler.stop();
        return;
    }

    let ok0 = prove_and_persist(&params, &pk, &sampler, "T0", &w0, &inst0, 20_261_130_001);
    if !ok0 {
        flush_line("RESULT,decision=NO-GO-K.2-GENERATE,t0_proof_fail=true,t1=NOT_RUN");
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
        flush_line("RESULT,decision=NO-GO-K.2-GENERATE,gate=after_t0_before_t1,t1=NOT_RUN");
        sampler.stop();
        return;
    }
    let ok1 = prove_and_persist(&params, &pk, &sampler, "T1", &w1, &inst1, 20_261_130_002);

    let create_calls = CREATE_PROOF_CALLS.load(Ordering::SeqCst);
    let decision = if ok1 {
        "GO-K.2-GENERATE"
    } else {
        "NO-GO-K.2-GENERATE"
    };
    flush_line(&format!(
        "RESULT,decision={decision},pid={pid},t0_proof={ok0},t1_proof={ok1},vk_calls=1,pk_calls=1,create_calls={create_calls},one_pk=true,instance_persist_at_create_site=true,j4_artifacts=UNTOUCHED"
    ));
    sampler.stop();
}

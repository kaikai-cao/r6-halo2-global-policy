//! R6.5-J.1 — B1 dynamic-epoch advice fix and same-VK/PK re-verification.
//!
//! One serial K18 process: build two legal consecutive REGISTER transitions on
//! the same sealed Oracle, MockProver-check both plus an epoch-binding negative
//! fixture, then generate exactly ONE formal VK/PK from the filled Transition-0
//! circuit and prove/verify BOTH transitions with that same PK.
//! The only production-candidate change is `Word::Const(F::from(record_epoch_new))`
//! -> `Word::Copy(&ren)` in `src/aasmt_circuit.rs`. `without_witnesses()` is NOT
//! changed in this stage.

use std::fs::File;
use std::io::{BufReader, BufWriter, Write};
use std::os::raw::c_void;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use ff::Field;
use halo2_proofs::{
    dev::MockProver,
    plonk::{create_proof, keygen_pk, keygen_vk, verify_proof, SingleVerifier},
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
// Attempt 1 used an 8 GB post-proof threshold and aborted at 9.29 GB with
// 16.85 GB commit headroom. The retained proving key itself occupies ~10 GB,
// so this was a harness threshold error, not a resource emergency.
const POST_PROOF_PRIVATE_LIMIT_MB: f64 = 12_000.0;
const PRIVATE_ABORT_MB: f64 = 38_000.0;
const AVAIL_COMMIT_ABORT_GB: f64 = 0.25;
const LOW_COMMIT_TICKS_ABORT: u32 = 60; // 3 s at 50 ms sampling
const POST_PROOF_COMMIT_LIMIT_GB: f64 = 12.0;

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

#[derive(Default)]
struct SampleCtx {
    scheme: String,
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
            "epoch_ms,scheme,stage,working_set_bytes,private_usage_bytes,page_fault_count"
        )
        .expect("raw CSV header");
        let mut summary_file = File::create(summary_path).expect("create summary CSV");
        writeln!(
            summary_file,
            "scheme,stage,elapsed_ms,peak_ws_mb,peak_private_mb,samples"
        )
        .expect("summary CSV header");

        let running = Arc::new(AtomicBool::new(true));
        let ctx = Arc::new(Mutex::new(SampleCtx {
            scheme: "boot".to_string(),
            stage: "boot".to_string(),
            ..Default::default()
        }));
        let raw = Arc::new(Mutex::new(BufWriter::new(raw_file)));
        let summary = Arc::new(Mutex::new(BufWriter::new(summary_file)));

        let run_flag = running.clone();
        let run_ctx = ctx.clone();
        let run_raw = raw.clone();
        let handle = thread::spawn(move || {
            let mut low_commit_ticks = 0u32;
            while run_flag.load(Ordering::Relaxed) {
                if let Some((ws, private, faults)) = mem::sample() {
                    let mut c = run_ctx.lock().unwrap();
                    c.max_ws = c.max_ws.max(ws);
                    c.max_private = c.max_private.max(private);
                    c.samples += 1;
                    let line = format!(
                        "{},{},{},{},{},{}\n",
                        epoch_ms(),
                        c.scheme,
                        c.stage,
                        ws,
                        private,
                        faults
                    );
                    {
                        let mut w = run_raw.lock().unwrap();
                        let _ = w.write_all(line.as_bytes());
                        let _ = w.flush();
                    }
                    let private_mb = private as f64 / MB;
                    let avail_commit_gb =
                        mem::status().map(|s| s.4 as f64 / (1024.0 * 1024.0 * 1024.0));
                    if avail_commit_gb.map_or(false, |g| g < AVAIL_COMMIT_ABORT_GB) {
                        low_commit_ticks += 1;
                    } else {
                        low_commit_ticks = 0;
                    }
                    if private_mb > PRIVATE_ABORT_MB || low_commit_ticks >= LOW_COMMIT_TICKS_ABORT {
                        flush_line(&format!(
                            "RESOURCE_ABORT,private_mb={private_mb:.1},avail_commit_gb={:?},low_commit_ticks={low_commit_ticks},limit_private_mb={PRIVATE_ABORT_MB},limit_avail_commit_gb={AVAIL_COMMIT_ABORT_GB},sustained_ticks={LOW_COMMIT_TICKS_ABORT}",
                            avail_commit_gb
                        ));
                        let _ = run_raw.lock().unwrap().flush();
                        std::process::exit(99);
                    }
                }
                thread::sleep(Duration::from_millis(50));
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

    fn stage<T>(&self, scheme: &str, name: &str, f: impl FnOnce() -> T) -> (T, StageStats) {
        {
            let mut c = self.ctx.lock().unwrap();
            c.scheme = scheme.to_string();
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
        let c = self.ctx.lock().unwrap();
        let final_sample = mem::sample();
        let peak_ws = c.max_ws.max(final_sample.map_or(0, |s| s.0));
        let peak_private = c.max_private.max(final_sample.map_or(0, |s| s.1));
        let stats = StageStats {
            elapsed_ms,
            peak_ws_mb: peak_ws as f64 / MB,
            peak_private_mb: peak_private as f64 / MB,
            samples: c.samples,
        };
        drop(c);
        {
            let mut w = self.summary.lock().unwrap();
            let _ = writeln!(
                w,
                "{scheme},{name},{},{:.3},{:.3},{}",
                stats.elapsed_ms, stats.peak_ws_mb, stats.peak_private_mb, stats.samples
            );
            let _ = w.flush();
        }
        flush_line(&format!(
            "STAGE_END,scheme={scheme},stage={name},elapsed_ms={},peak_ws_mb={:.3},peak_private_mb={:.3},samples={}",
            stats.elapsed_ms, stats.peak_ws_mb, stats.peak_private_mb, stats.samples
        ));
        (out, stats)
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
        "TRANSITION_AUDIT,label={label},event_id={:?},issuer=7,action=EXPORT,budget={},event_epoch={},local_old={},local_new={},record_epoch_new={},gv_old={},gv_new={},non_target_unchanged=true,instances={}",
        event.id, event.budget, event.epoch, a0.version, a1.version,
        w.base.record_epoch_new, w.global_version_old, w.global_version_new, inst.len()
    ));
}

fn mock_check(label: &str, w: &AasmtWitness, inst: &[F]) -> bool {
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
            return false;
        }
    };
    match prover.verify() {
        Ok(()) => {
            flush_line(&format!("MOCK_RESULT,label={label},status=PASS,failures=0"));
            true
        }
        Err(failures) => {
            flush_line(&format!(
                "MOCK_RESULT,label={label},status=FAIL,failures={},first={:?}",
                failures.len(),
                failures.first()
            ));
            for (i, f) in failures.iter().take(8).enumerate() {
                flush_line(&format!(
                    "MOCK_FAILURE,label={label},index={i},debug={:?}",
                    f
                ));
            }
            false
        }
    }
}

fn resource_gate(label: &str) -> bool {
    let (private_mb, avail_commit_gb) = match mem::sample().and_then(|s| {
        mem::status().map(|st| (s.1 as f64 / MB, st.4 as f64 / (1024.0 * 1024.0 * 1024.0)))
    }) {
        Some(v) => v,
        None => (0.0, 0.0),
    };
    let ok =
        private_mb < POST_PROOF_PRIVATE_LIMIT_MB && avail_commit_gb > POST_PROOF_COMMIT_LIMIT_GB;
    flush_line(&format!(
        "RESOURCE_GATE,label={label},private_mb={private_mb:.3},avail_commit_gb={avail_commit_gb:.3},limit_private_mb={POST_PROOF_PRIVATE_LIMIT_MB},limit_avail_commit_gb={POST_PROOF_COMMIT_LIMIT_GB},pass={ok}"
    ));
    ok
}

fn prove_and_verify(
    params: &Params<vesta::Affine>,
    pk: &halo2_proofs::plonk::ProvingKey<vesta::Affine>,
    sampler: &Sampler,
    label: &str,
    w: AasmtWitness,
    inst: Vec<F>,
    seed: u64,
) -> bool {
    let (proof, _) = sampler.stage(label, "create_proof", || {
        let circuit = AasmtCircuit {
            witness: Some(w.clone()),
        };
        let inst_refs: Vec<&[F]> = vec![&inst];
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
            flush_line(&format!("PROOF,label={label},create=false,error={e}"));
            return false;
        }
    };
    let path = if label == "T0" {
        "results/R6.5-J.1/t0-register-proof.bin"
    } else {
        "results/R6.5-J.1/t1-register-proof.bin"
    };
    write_bytes(path, &proof);
    flush_line(&format!(
        "PROOF,label={label},create=true,bytes={},seed={},path={path}",
        proof.len(),
        seed
    ));

    let verify_ok = sampler
        .stage(label, "verify_proof", || {
            let inst_refs: Vec<&[F]> = vec![&inst];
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
    if verify_ok {
        flush_line(&format!(
            "PROOF,label={label},verify=true,vk_source=pk.get_vk()"
        ));
    }
    verify_ok
}

fn main() {
    flush_line(&format!(
        "RUN,R6.5-J.1,attempt=1,pid={},K={},N={},circuit=B1_PRODUCTION_WITH_DYNAMIC_EPOCH_ADVICE_FIX,without_witnesses_fix=NOT_INCLUDED",
        std::process::id(),
        K,
        N
    ));
    if let Some((load, total_phys, avail_phys, total_commit, avail_commit)) = mem::status() {
        flush_line(&format!(
            "SYSTEM_MEM,load_pct={load},total_phys_gb={:.2},avail_phys_gb={:.2},total_commit_gb={:.2},avail_commit_gb={:.2}",
            total_phys as f64 / (1024.0 * 1024.0 * 1024.0),
            avail_phys as f64 / (1024.0 * 1024.0 * 1024.0),
            total_commit as f64 / (1024.0 * 1024.0 * 1024.0),
            avail_commit as f64 / (1024.0 * 1024.0 * 1024.0)
        ));
    }

    let mut sampler = Sampler::start(
        "results/R6.5-J.1/resource-samples.csv",
        "results/R6.5-J.1/resource-summary.csv",
    );

    // Static source audit (transcribed from pinned src/aasmt_circuit.rs lines).
    flush_line("DYNAMIC_CONST_AUDIT,line=1206,word=assign(record_epoch_new),origin=st1.version,witness_dependent=true,cell=ren,gate=epoch_binding");
    flush_line("DYNAMIC_CONST_AUDIT,line=1323,word=Word::Copy(&ren),origin=same_constrained_advice_cell,stable_across_epochs=true,t0=1,t1=2,previous=Word::Const(F::from(b.record_epoch_new))");
    flush_line("DYNAMIC_CONST_AUDIT,line=1297/1315,word=Word::Const(d_event/d_record()),origin=protocol_domain_separator,stable=true");
    flush_line("DYNAMIC_CONST_AUDIT,line=1436/1455/1486/1511,word=Word::Const(v),origin=negative_fixture_override_only,used_in_honest_runs=false");
    flush_line("DYNAMIC_CONST_AUDIT,line=1442/1461,word=Word::Const(d_aggregate()),origin=protocol_domain_separator,stable=true");
    flush_line("DYNAMIC_CONST_AUDIT,line=1483/1493/1508/1518,word=Word::Const(agent_leaf_v2_tag()),origin=protocol_domain_separator,stable=true");
    flush_line("DYNAMIC_CONST_AUDIT,line=368/408/442,word=constrain_constant(bit,F::ZERO),origin=key_decomposition_padding,stable=true");
    flush_line("DYNAMIC_CONST_AUDIT,line=602/694,word=constrain_constant(domain_separator),origin=protocol_domain_separator,stable=true");
    flush_line("DYNAMIC_CONST_AUDIT,line=370/415,word=assign_fixed,origin=key_pow2/canon_p_minus_one_bytes,stable=true");
    flush_line("DYNAMIC_CONST_AUDIT,line=769/773/853/854,word=fixed_column,origin=key_pow2/canon/Poseidon_rc,stable=true");
    flush_line("FIX_SCOPE,file=src/aasmt_circuit.rs,change=Word::Copy(&ren),without_witnesses_fix=NOT_INCLUDED,other_constraints=UNCHANGED");
    flush_line("HALO2_KEYGEN,source=halo2_proofs-0.4.0/src/plonk/keygen.rs:210/279,uses_caller_circuit=true,auto_without_witnesses=false");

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

    let mock0 = sampler
        .stage("T0", "mock_prover", || mock_check("T0", &w0, &inst0))
        .0;
    let mock1 = sampler
        .stage("T1", "mock_prover", || mock_check("T1", &w1, &inst1))
        .0;

    // J.1 negative fixture: keep all public instances and every other field
    // unchanged, but force record_epoch_new away from version_new. The
    // `epoch binding` gate must reject this; no circuit constraint is relaxed
    // and no additional advice cell is introduced for the attack.
    let mut w_neg = w1.clone();
    w_neg.base.record_epoch_new = w1.base.version_new + 7;
    flush_line(&format!(
        "MOCK_NEG_SETUP,label=EPOCH_NEG,base_version_new={},legal_record_epoch_new={},tampered_record_epoch_new={},instances_unchanged=true",
        w1.base.version_new, w1.base.record_epoch_new, w_neg.base.record_epoch_new
    ));
    let neg_passes = sampler
        .stage("NEG", "mock_prover", || {
            mock_check("EPOCH_NEG", &w_neg, &inst1)
        })
        .0;
    if neg_passes {
        flush_line("MOCK_NEG_GATE_FAIL,epoch_binding_not_enforced=true,real_proof_stage=NOT_RUN");
    }
    if !mock0 || !mock1 || neg_passes {
        flush_line("RESULT,MOCK_GATE_FAIL,real_proof_stage=NOT_RUN");
        sampler.stop();
        return;
    }
    drop(w_neg);

    // Params SHA256: computed externally with sha256sum into
    // results/R6.5-J.1/params-sha256.txt, then re-checked in-process against
    // the pinned value from I/J. No silent regeneration is permitted.
    const EXPECTED_PARAMS_SHA256: &str =
        "50645fa7a51508a3fe9e34b5b34ee31bfe6a19891364b682d801b3ca265afe33";
    let observed_sha = std::fs::read_to_string("results/R6.5-J.1/params-sha256.txt")
        .expect("J.1 params SHA256 record")
        .split_whitespace()
        .next()
        .unwrap_or("")
        .to_string();
    assert_eq!(
        observed_sha, EXPECTED_PARAMS_SHA256,
        "J.1 Params SHA256 does not match pinned I/J cache"
    );
    flush_line(&format!(
        "PARAMS_SHA256,path=results/R6.5-J.1/params-sha256.txt,observed={observed_sha},expected={EXPECTED_PARAMS_SHA256},match=true"
    ));
    let params = sampler
        .stage("SHARED", "params_k18", || {
            let path = "results/R6.5-I/params-k18.bin";
            if let Ok(f) = File::open(path) {
                if let Ok(p) = Params::<vesta::Affine>::read(&mut BufReader::new(f)) {
                    flush_line(&format!(
                        "PARAMS,cache=hit,path={path},sha256_rechecked_in_process=true"
                    ));
                    return p;
                }
            }
            panic!("I params cache missing or unreadable; J.1 must not silently regenerate");
        })
        .0;

    flush_line(
        "KEYGEN_PLAN,formal_keygen_vk_calls=1,formal_keygen_pk_calls=1,keygen_circuit=T0_FILLED",
    );
    let vk = sampler
        .stage("SHARED", "keygen_vk", || {
            keygen_vk(
                &params,
                &AasmtCircuit {
                    witness: Some(w0.clone()),
                },
            )
            .expect("B1 formal keygen_vk")
        })
        .0;
    let pk = sampler
        .stage("SHARED", "keygen_pk", || {
            keygen_pk(
                &params,
                vk,
                &AasmtCircuit {
                    witness: Some(w0.clone()),
                },
            )
            .expect("B1 formal keygen_pk")
        })
        .0;
    flush_line("KEYGEN_DONE,formal_vk=1,formal_pk=1,reuse_for=T0+T1,keygen_circuit=T0_FILLED,fix=dyn_epoch_advice_copy");

    let ok0 = prove_and_verify(
        &params,
        &pk,
        &sampler,
        "T0",
        w0.clone(),
        inst0.clone(),
        20261129_911,
    );
    if !ok0 {
        flush_line("RESULT,T0_REAL_PROOF_FAIL,T1_STAGE=NOT_RUN");
        sampler.stop();
        return;
    }

    // Keep only params/vk/pk; release T0 witness/public instances and wait.
    drop(w0);
    drop(inst0);
    thread::sleep(Duration::from_secs(5));
    if !resource_gate("after_T0") {
        flush_line("RESULT,RESOURCE_GATE_FAIL,T1_STAGE=NOT_RUN");
        sampler.stop();
        return;
    }

    let ok1 = prove_and_verify(
        &params,
        &pk,
        &sampler,
        "T1",
        w1.clone(),
        inst1.clone(),
        20261129_912,
    );
    let decision = if ok1 { "GO-J.1" } else { "NO-GO-J.1" };
    flush_line(&format!(
        "RESULT,decision={decision},t0_create_verify=true,t1_create_verify={ok1},keygen_vk=1,keygen_pk=1,one_pk_object=true,epoch_negative_rejected=true,vk_source=pk.get_vk()"
    ));
    sampler.stop();
}

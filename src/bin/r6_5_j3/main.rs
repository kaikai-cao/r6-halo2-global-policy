//! R6.5-J.3 — B1 `without_witnesses()` full-layout fix verification.
//!
//! Modes (one process per invocation, strictly serial):
//!   r6_5_j3 mock
//!   r6_5_j3 filled
//!   r6_5_j3 witnessless
//!
//! `mock` runs the J.1 T0/T1 MockProver gate plus the EPOCH_NEG fixture.
//! `filled` and `witnessless` each perform exactly one K18 `keygen_vk` with
//! the I/J Params and print `format!("{:?}", vk.pinned())` between markers.
//! No keygen_pk, create_proof, verify_proof, Params regeneration or K17/K19.

use std::env;
use std::fs::{File, OpenOptions};
use std::io::{BufReader, BufWriter, Write};
use std::os::raw::c_void;
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use halo2_proofs::{
    dev::MockProver,
    plonk::{keygen_vk, Circuit},
    poly::commitment::Params,
};
use pasta_curves::{pallas::Base as F, vesta};

use r6f_halo2_state_transition::aasmt_circuit::{
    aasmt_tree_of, build_aasmt_witness, AasmtCircuit, AasmtWitness,
};
use r6f_halo2_state_transition::f12::apply_event_v2;
use r6f_halo2_state_transition::model::{EventKind, Oracle, RegistryEvent, ACTION_EXPORT};

const K: u32 = 18;
const N: usize = 8;
const MB: f64 = 1024.0 * 1024.0;
const PRIVATE_ABORT_MB: f64 = 8_000.0;
const AVAIL_COMMIT_ABORT_GB: f64 = 8.0;
const EXPECTED_PARAMS_SHA256: &str =
    "50645fa7a51508a3fe9e34b5b34ee31bfe6a19891364b682d801b3ca265afe33";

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
    summary: Arc<Mutex<BufWriter<File>>>,
    handle: Option<thread::JoinHandle<()>>,
}

impl Sampler {
    fn start(summary_path: &str) -> Self {
        let empty = !Path::new(summary_path).exists()
            || std::fs::metadata(summary_path).map_or(true, |m| m.len() == 0);
        let file = OpenOptions::new()
            .create(true)
            .append(true)
            .open(summary_path)
            .expect("open resource summary CSV");
        let mut summary_file = BufWriter::new(file);
        if empty {
            writeln!(
                summary_file,
                "mode,stage,elapsed_ms,peak_ws_mb,peak_private_mb,samples"
            )
            .expect("summary CSV header");
        }

        let running = Arc::new(AtomicBool::new(true));
        let ctx = Arc::new(Mutex::new(SampleCtx {
            stage: "boot".to_string(),
            ..Default::default()
        }));
        let summary = Arc::new(Mutex::new(summary_file));

        let run_flag = running.clone();
        let run_ctx = ctx.clone();
        let run_summary = summary.clone();
        let handle = thread::spawn(move || {
            while run_flag.load(Ordering::Relaxed) {
                if let Some((ws, private, _faults)) = mem::sample() {
                    let mut c = run_ctx.lock().unwrap();
                    c.max_ws = c.max_ws.max(ws);
                    c.max_private = c.max_private.max(private);
                    c.samples += 1;
                    drop(c);
                    let private_mb = private as f64 / MB;
                    let avail_commit_gb =
                        mem::status().map(|s| s.4 as f64 / (1024.0 * 1024.0 * 1024.0));
                    if private_mb > PRIVATE_ABORT_MB
                        || avail_commit_gb.map_or(false, |g| g < AVAIL_COMMIT_ABORT_GB)
                    {
                        flush_line(&format!(
                            "RESOURCE_ABORT,private_mb={private_mb:.1},avail_commit_gb={:?},limit_private_mb={PRIVATE_ABORT_MB},limit_avail_commit_gb={AVAIL_COMMIT_ABORT_GB}",
                            avail_commit_gb
                        ));
                        let _ = run_summary.lock().unwrap().flush();
                        std::process::exit(99);
                    }
                }
                thread::sleep(Duration::from_millis(50));
            }
        });

        Sampler {
            running,
            ctx,
            summary,
            handle: Some(handle),
        }
    }

    fn stage<T>(&self, mode: &str, name: &str, f: impl FnOnce() -> T) -> (T, StageStats) {
        {
            let mut c = self.ctx.lock().unwrap();
            c.stage = name.to_string();
            c.max_ws = 0;
            c.max_private = 0;
            c.samples = 0;
        }
        flush_line(&format!(
            "STAGE_BEGIN,mode={mode},stage={name},ts_ms={}",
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
                "{mode},{name},{},{:.3},{:.3},{}",
                stats.elapsed_ms, stats.peak_ws_mb, stats.peak_private_mb, stats.samples
            );
            let _ = w.flush();
        }
        flush_line(&format!(
            "STAGE_END,mode={mode},stage={name},elapsed_ms={},peak_ws_mb={:.3},peak_private_mb={:.3},samples={}",
            stats.elapsed_ms, stats.peak_ws_mb, stats.peak_private_mb, stats.samples
        ));
        (out, stats)
    }

    fn stop(&mut self) {
        self.running.store(false, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
        let _ = self.summary.lock().unwrap().flush();
    }
}

fn resource_gate(label: &str) -> bool {
    let observed = mem::sample().and_then(|s| {
        mem::status().map(|st| (s.1 as f64 / MB, st.4 as f64 / (1024.0 * 1024.0 * 1024.0)))
    });
    match observed {
        Some((private_mb, avail_commit_gb)) => {
            flush_line(&format!(
                "RESOURCE_GATE,{label},private_mb={private_mb:.1},avail_commit_gb={avail_commit_gb:.3},limit_private_mb={PRIVATE_ABORT_MB},limit_avail_commit_gb={AVAIL_COMMIT_ABORT_GB}"
            ));
            private_mb <= PRIVATE_ABORT_MB && avail_commit_gb >= AVAIL_COMMIT_ABORT_GB
        }
        None => {
            flush_line(&format!("RESOURCE_GATE,{label},status=UNAVAILABLE"));
            false
        }
    }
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
    assert_eq!(w.base.record_epoch_new, a1.version);
    assert_eq!(event.id, F::from(if label == "T0" { 100 } else { 101 }));
    assert_eq!(event.epoch, a0.version);
    assert_eq!(a1.version, a0.version + 1);
    assert_eq!(after.global_version(), before.global_version() + 1);
    assert_eq!(w.global_version_old, before.global_version());
    assert_eq!(w.global_version_new, after.global_version());
    assert_eq!(inst.len(), 7);
    assert_eq!(inst[3], F::from(before.global_version()));
    assert_eq!(inst[4], F::from(after.global_version()));
    for i in 1..N {
        let t = tag_at(i);
        let b0 = before.agent(&t).expect("non-target before");
        let b1 = after.agent(&t).expect("non-target after");
        assert_eq!(b0.records, b1.records);
        assert_eq!(b0.aggregate, b1.aggregate);
        assert_eq!(b0.aggregate_blinding, b1.aggregate_blinding);
        assert_eq!(b0.version, b1.version);
    }
    flush_line(&format!(
        "TRANSITION_AUDIT,label={label},event_id={:?},issuer=7,action=EXPORT,budget={},event_epoch={},local_old={},local_new={},record_epoch_new={},gv_old={},gv_new={},non_target_unchanged=true,instances=7",
        event.id, event.budget, event.epoch, a0.version, a1.version,
        w.base.record_epoch_new, w.global_version_old, w.global_version_new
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

fn main() {
    let mode = env::args().nth(1).unwrap_or_else(|| "INVALID".to_string());
    assert!(
        mode == "mock" || mode == "filled" || mode == "witnessless",
        "usage: r6_5_j3 [mock|filled|witnessless]"
    );
    flush_line(&format!(
        "RUN,R6.5-J.3,mode={mode},pid={},K=18,N=8,keygen_pk=0,create_proof=0,verify_proof=0",
        std::process::id()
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
    assert!(resource_gate("pre_scenario"), "resource gate failed");
    let mut sampler = Sampler::start("results/R6.5-J.3/resource-summary.csv");

    let genesis = sampler
        .stage(&mode, "scenario_oracle", || sealed_genesis(N))
        .0;
    let ev0 = reg_event(100, 0, 20);
    let after0 = apply_register(&genesis, &ev0);

    if mode == "mock" {
        let (w0, inst0) = sampler
            .stage("mock", "scenario_t0", || {
                witness_and_instance(&genesis, &after0, &ev0)
            })
            .0;
        audit_transition("T0", &genesis, &after0, &ev0, &w0, &inst0);

        let ev1 = reg_event(101, 1, 20);
        let after1 = apply_register(&after0, &ev1);
        let (w1, inst1) = sampler
            .stage("mock", "scenario_t1", || {
                witness_and_instance(&after0, &after1, &ev1)
            })
            .0;
        audit_transition("T1", &after0, &after1, &ev1, &w1, &inst1);

        let mock0 = sampler
            .stage("mock", "mock_prover_t0", || mock_check("T0", &w0, &inst0))
            .0;
        let mock1 = sampler
            .stage("mock", "mock_prover_t1", || mock_check("T1", &w1, &inst1))
            .0;

        let mut w_neg = w1.clone();
        w_neg.base.record_epoch_new = w1.base.version_new + 7;
        flush_line(&format!(
            "MOCK_NEG_SETUP,label=EPOCH_NEG,base_version_new={},legal_record_epoch_new={},tampered_record_epoch_new={},instances_unchanged=true",
            w1.base.version_new, w1.base.record_epoch_new, w_neg.base.record_epoch_new
        ));
        let neg_passes = sampler
            .stage("mock", "mock_prover_epoch_neg", || {
                mock_check("EPOCH_NEG", &w_neg, &inst1)
            })
            .0;
        if neg_passes {
            flush_line("MOCK_NEG_GATE_FAIL,epoch_binding_not_enforced=true");
        }
        let decision = if mock0 && mock1 && !neg_passes {
            "PASS-MOCK"
        } else {
            "FAIL-MOCK"
        };
        flush_line(&format!(
            "RESULT,mode=mock,decision={decision},t0={mock0},t1={mock1},epoch_neg_rejected={}",
            !neg_passes
        ));
        sampler.stop();
        return;
    }

    let (w0, inst0) = sampler
        .stage(&mode, "scenario_t0", || {
            witness_and_instance(&genesis, &after0, &ev0)
        })
        .0;
    audit_transition("T0", &genesis, &after0, &ev0, &w0, &inst0);

    let filled = AasmtCircuit { witness: Some(w0) };
    let keygen_circuit = if mode == "filled" {
        flush_line("WITNESS_MODE,mode=filled,witness_is_some=true");
        filled
    } else {
        let wl = filled.without_witnesses();
        assert!(wl.witness.is_none(), "without_witnesses must clear witness");
        flush_line(
            "LAYOUT_MODE,mode=witnessless,placeholder=for_unknown_layout,early_return=false,advice_values=unknown,fixed_tables_and_domain_separators=known",
        );
        flush_line("WITNESS_MODE,mode=witnessless,witness_is_none=true");
        wl
    };

    assert!(
        resource_gate("pre_keygen"),
        "resource gate failed before keygen"
    );

    let params = sampler
        .stage(&mode, "params_load", || {
            let recorded = std::fs::read_to_string("results/R6.5-J.1/params-sha256.txt")
                .expect("J.1 params SHA record");
            let observed = recorded.split_whitespace().next().unwrap_or("");
            assert_eq!(
                observed, EXPECTED_PARAMS_SHA256,
                "J.1 Params SHA record changed"
            );
            let path = "results/R6.5-I/params-k18.bin";
            let f = File::open(path).unwrap_or_else(|e| panic!("open I params cache: {e}"));
            Params::<vesta::Affine>::read(&mut BufReader::new(f))
                .unwrap_or_else(|e| panic!("read I params cache: {e}"))
        })
        .0;
    flush_line(&format!(
        "PARAMS,path=results/R6.5-I/params-k18.bin,sha256_record_match=true,expected={EXPECTED_PARAMS_SHA256},regenerated=false,sha256_computed_externally=true"
    ));

    let (vk, keygen_stats) = sampler.stage(&mode, "keygen_vk", || {
        keygen_vk(&params, &keygen_circuit).unwrap_or_else(|e| panic!("keygen_vk: {e}"))
    });
    flush_line(&format!(
        "KEYGEN_RESULT,mode={mode},status=OK,keygen_vk=1,elapsed_ms={},peak_private_mb={:.3}",
        keygen_stats.elapsed_ms, keygen_stats.peak_private_mb
    ));

    let repr = format!("{:?}", vk.pinned());
    flush_line(&format!(
        "VK_PINNED,mode={mode},len={},hash_algorithm=SHA256_computed_externally",
        repr.len()
    ));
    flush_line("PINNED_BEGIN");
    println!("{repr}");
    flush_line("PINNED_END");
    flush_line(&format!(
        "RESULT,mode={mode},decision=KEYGEN_OK,keygen_vk=1,keygen_pk=0,create_proof=0,verify_proof=0,pinned_len={}",
        repr.len()
    ));

    sampler.stop();
}

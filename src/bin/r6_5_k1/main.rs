//! R6.5-K.1 — feed the two real J.4 K18 proofs into the production
//! `chain::verify_chain()` entry point.
//!
//! This driver does NOT generate proofs and does NOT build a proving key. It
//! reconstructs the J.4 T0/T1 public instances from the real Oracle API,
//! rebuilds the trusted Genesis anchor independently, regenerates the
//! verifier key from `AasmtCircuit::without_witnesses()` exactly once, then
//! calls the public `verify_chain()` for the honest chain and for a `[T0,T0]`
//! continuity control.
//!
//! The two submitted objects are two independent single-step Halo2 proofs.
//! `verify_chain()` verifies each proof and checks `(global_root, GV)`
//! checkpoint linkage. This is not recursion and not a single compressed
//! multi-step proof.

use std::fs::File;
use std::io::{BufReader, BufWriter, Read, Write};
use std::os::raw::c_void;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use halo2_proofs::{
    plonk::{keygen_vk, Circuit},
    poly::commitment::Params,
};
use pasta_curves::{pallas::Base as F, vesta};

use r6f_halo2_state_transition::aasmt_circuit::{
    aasmt_tree_of, build_aasmt_witness, AasmtCircuit, AasmtWitness,
};
use r6f_halo2_state_transition::chain::{
    verify_chain, ChainAnchor, ChainCheckpoint, ChainError, SingleStepProof,
};
use r6f_halo2_state_transition::f12::{aasmt_outer_tree_of_v2, apply_event_v2};
use r6f_halo2_state_transition::model::{EventKind, Oracle, RegistryEvent, ACTION_EXPORT};

const K: u32 = 18;
const N: usize = 8;
const MB: f64 = 1024.0 * 1024.0;
const GB: f64 = 1024.0 * 1024.0 * 1024.0;

const PRE_KEYGEN_PRIVATE_LIMIT_MB: f64 = 8_000.0;
const PRE_KEYGEN_COMMIT_LIMIT_GB: f64 = 12.0;
const PRIVATE_HARD_MB: f64 = 38_000.0;
const AVAIL_COMMIT_HARD_GB: f64 = 0.25;
const LOW_COMMIT_TICKS_ABORT: u32 = 60;
const SAMPLE_INTERVAL_MS: u64 = 50;

static KEYGEN_VK_CALLS: AtomicUsize = AtomicUsize::new(0);
static VERIFY_CHAIN_CALLS: AtomicUsize = AtomicUsize::new(0);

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

/// Resource readings are mandatory: unavailable counters abort the run.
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
                if avail_commit_gb < AVAIL_COMMIT_HARD_GB {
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

fn read_proof(path: &str, expected_len: usize) -> Vec<u8> {
    let mut f = File::open(path).unwrap_or_else(|e| panic!("open {path}: {e}"));
    let mut bytes = Vec::new();
    f.read_to_end(&mut bytes)
        .unwrap_or_else(|e| panic!("read {path}: {e}"));
    assert_eq!(
        bytes.len(),
        expected_len,
        "unexpected proof size for {path}"
    );
    bytes
}

fn main() {
    flush_line(&format!(
        "RUN,R6.5-K.1,pid={},K={},N={},mode=REAL_J4_PROOFS,verify_chain=PUBLIC_ENTRY,keygen_pk=FORBIDDEN,create_proof=FORBIDDEN",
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
        "results/R6.5-K.1/resource-samples.csv",
        "results/R6.5-K.1/resource-summary.csv",
    );

    let preflight = std::fs::read_to_string("results/R6.5-K.1/hash-preflight.txt")
        .expect("K.1 external hash preflight");
    assert_eq!(
        field_value(&preflight, "ALL_MATCH"),
        Some("True"),
        "external hash preflight failed"
    );
    flush_line("PREFLIGHT,source=EXTERNAL_PYTHON_SHA256,params=T0_PROOF=T1_PROOF=MATCH,computed_in_process=false");

    let t0_path = "results/R6.5-J.4/t0-witnessless-keygen-proof.bin";
    let t1_path = "results/R6.5-J.4/t1-witnessless-keygen-proof.bin";
    let t0_bytes = read_proof(t0_path, 16_512);
    let t1_bytes = read_proof(t1_path, 16_512);
    flush_line(&format!(
        "PROOF_REUSE,path_t0={t0_path},path_t1={t1_path},bytes_t0={},bytes_t1={},regenerated=false,overwritten=false",
        t0_bytes.len(),
        t1_bytes.len()
    ));

    let genesis = sampler
        .stage("SCENARIO", "sealed_genesis", || sealed_genesis(N))
        .0;
    let ev0 = reg_event(100, 0, 20);
    let after0 = apply_register(&genesis, &ev0);
    let ev1 = reg_event(101, 1, 20);
    let after1 = apply_register(&after0, &ev1);

    let (w0, inst0) = sampler
        .stage("SCENARIO", "witness_t0", || {
            witness_and_instance(&genesis, &after0, &ev0)
        })
        .0;
    let (_w1, inst1) = sampler
        .stage("SCENARIO", "witness_t1", || {
            witness_and_instance(&after0, &after1, &ev1)
        })
        .0;

    assert_eq!(inst0.len(), 7, "T0 must have seven instances");
    assert_eq!(inst1.len(), 7, "T1 must have seven instances");
    assert_eq!(inst0[1], inst1[0], "global root continuity failed");
    assert_eq!(inst0[4], inst1[3], "GV continuity failed");
    assert_eq!(inst0[3], F::from(0u64), "T0 old GV must be 0");
    assert_eq!(inst0[4], F::from(1u64), "T0 new GV must be 1");
    assert_eq!(inst1[3], F::from(1u64), "T1 old GV must be 1");
    assert_eq!(inst1[4], F::from(2u64), "T1 new GV must be 2");
    flush_line(&format!(
        "INSTANCE_CONTINUANCE,instances_t0=7,instances_t1=7,root_continuous={},gv_continuous={},gv={}->{}->{}",
        inst0[1] == inst1[0],
        inst0[4] == inst1[3],
        0,
        1,
        2
    ));

    // Trusted anchor is rebuilt from an independently reconstructed Genesis
    // Oracle, never taken from the proof instances under verification.
    let genesis_root = aasmt_outer_tree_of_v2(&genesis).root();
    assert_eq!(
        genesis_root, inst0[0],
        "independent Genesis root must equal T0 old instance"
    );
    let anchor = ChainAnchor {
        global_root: genesis_root,
        global_version: 0,
    };
    flush_line(&format!(
        "GENESIS_ANCHOR,source=INDEPENDENT_REBUILT_ORACLE,fn=aasmt_outer_tree_of_v2,root={genesis_root:?},gv=0,not_taken_from_instances=true,matches_inst0_old={}",
        genesis_root == inst0[0]
    ));

    let params = sampler
        .stage("SHARED", "params_load", || {
            let f = File::open("results/R6.5-I/params-k18.bin")
                .unwrap_or_else(|e| panic!("open I params cache: {e}"));
            Params::<vesta::Affine>::read(&mut BufReader::new(f))
                .unwrap_or_else(|e| panic!("read I params cache: {e}"))
        })
        .0;
    flush_line("PARAMS,cache=hit,regenerated=false,source=results/R6.5-I/params-k18.bin");

    if !sampler.gate_check(
        "pre_keygen",
        PRE_KEYGEN_PRIVATE_LIMIT_MB,
        PRE_KEYGEN_COMMIT_LIMIT_GB,
    ) {
        flush_line(
            "RESULT,decision=INCONCLUSIVE-K.1,resource_gate=pre_keygen,keygen_stage=NOT_RUN",
        );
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
    flush_line("WITNESSLESS_KEYGEN_CIRCUIT,derived_from=filled_t0_clone,witness_is_none=true,original_witness_not_retained=true");

    flush_line("KEYGEN_PLAN,vk_calls=1,pk_calls=0,keygen_mode=WITNESSLESS,create_proof_calls=0");
    let (vk, vk_ms, vk_peak_mb, vk_samples) = sampler.stage("KEYGEN", "keygen_vk", || {
        KEYGEN_VK_CALLS.fetch_add(1, Ordering::SeqCst);
        keygen_vk(&params, &keygen_circuit)
            .unwrap_or_else(|e| panic!("witnessless keygen_vk failed; no fallback: {e}"))
    });
    let vk_calls = KEYGEN_VK_CALLS.load(Ordering::SeqCst);
    assert_eq!(vk_calls, 1, "keygen_vk must be called exactly once");
    flush_line(&format!(
        "KEYGEN_RESULT,keygen_vk=1,keygen_pk=0,elapsed_ms={vk_ms},peak_private_mb={vk_peak_mb:.3},samples={vk_samples}"
    ));
    drop(keygen_circuit);

    let honest_steps = vec![
        SingleStepProof {
            proof: t0_bytes.clone(),
            instance: inst0.clone(),
            label: "T0".to_string(),
        },
        SingleStepProof {
            proof: t1_bytes.clone(),
            instance: inst1.clone(),
            label: "T1".to_string(),
        },
    ];
    flush_line("CHAIN_PLAN,steps=T0,T1,proof_source=J4_FILES,verify_entry=chain::verify_chain,mock_verifier=NOT_USED");

    let (honest, honest_ms, honest_peak_mb, honest_samples) =
        sampler.stage("CHAIN", "verify_chain_honest", || {
            VERIFY_CHAIN_CALLS.fetch_add(1, Ordering::SeqCst);
            verify_chain(&params, &vk, &anchor, &honest_steps)
        });
    let honest = match honest {
        Ok(cp) => cp,
        Err(e) => {
            flush_line(&format!("CHAIN_HONEST,verify_chain=false,error={e:?}"));
            let result = "NO-GO-K.1";
            flush_line(&format!(
                "RESULT,decision={result},honest_chain=false,negative_control=NOT_RUN,vk_calls={vk_calls},pk_calls=0,create_proof_calls=0"
            ));
            sampler.stop();
            return;
        }
    };
    let expected_final = ChainCheckpoint {
        global_root: inst1[1],
        global_version: 2,
    };
    assert_eq!(
        honest, expected_final,
        "final chain checkpoint must equal T1 new checkpoint"
    );
    flush_line(&format!(
        "CHAIN_HONEST,verify_chain=true,steps=2,final_root={:?},final_gv={},expected_root={:?},expected_gv=2,elapsed_ms={honest_ms},peak_private_mb={honest_peak_mb:.3},samples={honest_samples}",
        honest.global_root, honest.global_version, inst1[1]
    ));

    // Negative control: both items are the ORIGINAL valid T0 proof and the
    // ORIGINAL T0 instance. No proof byte and no instance is modified, so the
    // only possible rejection at index 1 is the chain-linkage check.
    let replay_steps = vec![honest_steps[0].clone(), honest_steps[0].clone()];
    let (negative, negative_ms, negative_peak_mb, negative_samples) =
        sampler.stage("CHAIN", "verify_chain_replay_control", || {
            VERIFY_CHAIN_CALLS.fetch_add(1, Ordering::SeqCst);
            verify_chain(&params, &vk, &anchor, &replay_steps)
        });
    flush_line(&format!(
        "NEGATIVE_SETUP,sequence=T0,T0,proof_bytes_unmodified=true,instances_unmodified=true,expected=ContinuityMismatch{{index:1,field:\"root\"}}"
    ));
    let negative_ok = matches!(
        negative,
        Err(ChainError::ContinuityMismatch {
            index: 1,
            field: "root"
        })
    );
    flush_line(&format!(
        "NEGATIVE_RESULT,verify_chain_rejected={},error={:?},elapsed_ms={negative_ms},peak_private_mb={negative_peak_mb:.3},samples={negative_samples}",
        negative_ok, negative
    ));

    let chain_calls = VERIFY_CHAIN_CALLS.load(Ordering::SeqCst);
    assert_eq!(chain_calls, 2, "exactly two verify_chain calls expected");
    let decision = if negative_ok { "GO-K.1" } else { "NO-GO-K.1" };
    flush_line(&format!(
        "RESULT,decision={decision},honest_chain=true,negative_control={negative_ok},vk_calls={vk_calls},pk_calls=0,create_proof_calls=0,verify_chain_calls={chain_calls},verify_steps=4,anchor=INDEPENDENT_GENESIS,proof_source=J4_ORIGINAL_FILES"
    ));
    sampler.stop();
}

//! R6.5-K.3.1: narrow completion of K.3 (N6 expectation correction + N7).
//!
//! This driver reuses ONLY frozen K.2 artifacts. It performs one witnessless
//! `keygen_vk`, then calls the PUBLIC production entry point
//! `chain::verify_chain()` for exactly three serial cases: P0, N6, N7.
//! It does NOT rebuild an Oracle, build a witness, call `keygen_pk`,
//! `create_proof`, or direct `verify_proof`, and it NEVER writes to K.2/K.3.
//!
//! Failure handling: a case whose actual result differs from its expected
//! result stops all later cases; the final call-count check is a recorded
//! consistency check, never an unconditional assertion that can panic and
//! overwrite the real experimental failure.

use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Read, Write};
use std::os::raw::c_void;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use ff::{Field, PrimeField};
use halo2_proofs::{
    plonk::{keygen_vk, Circuit, VerifyingKey},
    poly::commitment::Params,
};
use pasta_curves::{pallas::Base as F, vesta};

use r6f_halo2_state_transition::aasmt_circuit::AasmtCircuit;
use r6f_halo2_state_transition::chain::{
    verify_chain, ChainAnchor, ChainCheckpoint, ChainError, SingleStepProof,
};

const K: u32 = 18;
const MB: f64 = 1024.0 * 1024.0;
const GB: f64 = 1024.0 * 1024.0 * 1024.0;
const PRE_KEYGEN_PRIVATE_LIMIT_MB: f64 = 8_000.0;
const PRE_KEYGEN_COMMIT_LIMIT_GB: f64 = 12.0;
const PRIVATE_HARD_MB: f64 = 38_000.0;
const AVAIL_COMMIT_HARD_GB: f64 = 0.25;
const LOW_COMMIT_TICKS_ABORT: u32 = 60;
const SAMPLE_INTERVAL_MS: u64 = 100;

const K2: &str = "results/R6.5-K.2";
const OUT: &str = "results/R6.5-K.3.1";
const INSTANCE_MAGIC: &[u8; 8] = b"R6K2INS1";
const ANCHOR_MAGIC: &[u8; 8] = b"R6K2ANC1";
const FORMAT_VERSION: u32 = 1;
const INSTANCE_LEN: usize = 7;
const FIELD_BYTES: usize = 32;
const INSTANCE_FILE_LEN: usize = 8 + 4 + 4 + INSTANCE_LEN * FIELD_BYTES;
const ANCHOR_FILE_LEN: usize = 8 + 4 + FIELD_BYTES + 8;
const PROOF_LEN: usize = 16_512;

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

fn hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn case_line(writer: &mut BufWriter<File>, line: &str) {
    flush_line(line);
    let _ = writeln!(writer, "{line}");
    let _ = writer.flush();
}

fn field_value<'a>(text: &'a str, key: &str) -> Option<&'a str> {
    text.lines()
        .find_map(|line| line.strip_prefix(&format!("{key}=")))
}

fn error_field(e: &ChainError) -> Option<&'static str> {
    match e {
        ChainError::GenesisMismatch { field } => Some(field),
        ChainError::ContinuityMismatch { field, .. } => Some(field),
        _ => None,
    }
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
            flush_line("RESOURCE_ABORT,reason=RESOURCE_READ_UNAVAILABLE,policy=INCONCLUSIVE-K.3.1");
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
    summary: Arc<Mutex<BufWriter<File>>>,
    handle: Option<thread::JoinHandle<()>>,
}

impl Sampler {
    fn start(summary_path: &str) -> Self {
        let mut summary_file = File::create(summary_path).expect("create resource summary CSV");
        writeln!(
            summary_file,
            "scheme,stage,elapsed_ms,peak_ws_mb,peak_private_mb,samples,avail_commit_gb_end,gate_private_limit_mb,gate_avail_commit_gb,gate_pass"
        )
        .expect("resource summary header");
        let running = Arc::new(AtomicBool::new(true));
        let ctx = Arc::new(Mutex::new(SampleCtx {
            stage: "boot".to_string(),
            ..Default::default()
        }));
        let summary = Arc::new(Mutex::new(BufWriter::new(summary_file)));
        let run_flag = running.clone();
        let run_ctx = ctx.clone();
        let run_summary = summary.clone();
        let handle = thread::spawn(move || {
            let mut low_commit_ticks = 0u32;
            while run_flag.load(Ordering::Relaxed) {
                let (ws, private, _faults, avail_commit) = read_resource();
                {
                    let mut c = run_ctx.lock().unwrap();
                    c.max_ws = c.max_ws.max(ws);
                    c.max_private = c.max_private.max(private);
                    c.samples += 1;
                }
                let private_mb = private as f64 / MB;
                let avail_commit_gb = avail_commit as f64 / GB;
                let low = avail_commit_gb < AVAIL_COMMIT_HARD_GB;
                low_commit_ticks = if low { low_commit_ticks + 1 } else { 0 };
                if private_mb > PRIVATE_HARD_MB || low_commit_ticks >= LOW_COMMIT_TICKS_ABORT {
                    flush_line(&format!(
                        "RESOURCE_ABORT,private_mb={private_mb:.3},avail_commit_gb={avail_commit_gb:.3},low_commit_ticks={low_commit_ticks}"
                    ));
                    let _ = run_summary.lock().unwrap().flush();
                    std::process::exit(99);
                }
                thread::sleep(Duration::from_millis(SAMPLE_INTERVAL_MS));
            }
        });
        Sampler {
            running,
            ctx,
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
        let _ = self.summary.lock().unwrap().flush();
    }
}

fn read_all(path: &str) -> Vec<u8> {
    let mut f = File::open(path).unwrap_or_else(|e| panic!("open {path}: {e}"));
    let mut bytes = Vec::new();
    f.read_to_end(&mut bytes)
        .unwrap_or_else(|e| panic!("read {path}: {e}"));
    bytes
}

fn parse_instance(path: &str) -> Vec<F> {
    let bytes = read_all(path);
    assert_eq!(bytes.len(), INSTANCE_FILE_LEN, "instance length {path}");
    assert_eq!(&bytes[0..8], INSTANCE_MAGIC, "instance magic {path}");
    let version = u32::from_le_bytes(bytes[8..12].try_into().unwrap());
    assert_eq!(version, FORMAT_VERSION, "instance version {path}");
    let count = u32::from_le_bytes(bytes[12..16].try_into().unwrap());
    assert_eq!(count as usize, INSTANCE_LEN, "instance count {path}");
    let mut out = Vec::with_capacity(INSTANCE_LEN);
    for i in 0..INSTANCE_LEN {
        let off = 16 + i * FIELD_BYTES;
        let arr: [u8; FIELD_BYTES] = bytes[off..off + FIELD_BYTES].try_into().unwrap();
        let opt = F::from_repr(arr);
        assert!(bool::from(opt.is_some()), "non-canonical instance {i}");
        let v = opt.unwrap();
        assert_eq!(v.to_repr().as_ref(), arr, "field round trip {i}");
        out.push(v);
    }
    flush_line(&format!(
        "INSTANCE_PARSED,path={path},bytes={},magic=R6K2INS1,version=1,count=7,canonical_roundtrip=true",
        bytes.len()
    ));
    out
}

fn parse_anchor(path: &str) -> ChainAnchor {
    let bytes = read_all(path);
    assert_eq!(bytes.len(), ANCHOR_FILE_LEN, "anchor length {path}");
    assert_eq!(&bytes[0..8], ANCHOR_MAGIC, "anchor magic {path}");
    let version = u32::from_le_bytes(bytes[8..12].try_into().unwrap());
    assert_eq!(version, FORMAT_VERSION, "anchor version {path}");
    let root_arr: [u8; FIELD_BYTES] = bytes[12..44].try_into().unwrap();
    let opt = F::from_repr(root_arr);
    assert!(bool::from(opt.is_some()), "non-canonical anchor root");
    let root = opt.unwrap();
    assert_eq!(root.to_repr().as_ref(), root_arr, "anchor round trip");
    let gv = u64::from_le_bytes(bytes[44..52].try_into().unwrap());
    assert_eq!(gv, 0, "Genesis GV must be 0");
    flush_line(&format!(
        "ANCHOR_PARSED,path={path},bytes={},magic=R6K2ANC1,version=1,gv=0,root={root:?}",
        bytes.len()
    ));
    ChainAnchor {
        global_root: root,
        global_version: gv,
    }
}

fn read_proof(path: &str) -> Vec<u8> {
    let bytes = read_all(path);
    assert_eq!(bytes.len(), PROOF_LEN, "proof length {path}");
    flush_line(&format!(
        "PROOF_PARSED,path={path},bytes={},raw=true",
        bytes.len()
    ));
    bytes
}

fn step(proof: Vec<u8>, instance: Vec<F>, label: &str) -> SingleStepProof {
    SingleStepProof {
        proof,
        instance,
        label: label.to_string(),
    }
}

fn expected_text(expected: &Result<ChainCheckpoint, ChainError>) -> String {
    match expected {
        Ok(cp) => format!(
            "OK(final_root={:?},final_gv={})",
            cp.global_root, cp.global_version
        ),
        Err(e) => format!("{e:?}"),
    }
}

fn run_case(
    case: &str,
    expected: Result<ChainCheckpoint, ChainError>,
    anchor: &ChainAnchor,
    steps: &[SingleStepProof],
    params: &Params<vesta::Affine>,
    vk: &VerifyingKey<vesta::Affine>,
    sampler: &Sampler,
    cases: &mut BufWriter<File>,
) -> bool {
    let expected_str = expected_text(&expected);
    let (actual, elapsed_ms, peak_private, samples) =
        sampler.stage("CHAIN", &format!("verify_chain_{case}"), || {
            VERIFY_CHAIN_CALLS.fetch_add(1, Ordering::SeqCst);
            verify_chain(params, vk, anchor, steps)
        });
    let actual_str = expected_text(&actual);
    let calls = VERIFY_CHAIN_CALLS.load(Ordering::SeqCst);
    let pass = actual == expected;
    case_line(
        cases,
        &format!(
            "CASE={case}, expected={expected_str}, actual={actual_str}, {}, verify_chain_calls={calls},elapsed_ms={elapsed_ms},peak_private_mb={peak_private:.3},samples={samples},steps={}",
            if pass { "PASS" } else { "FAIL" },
            steps
                .iter()
                .map(|s| s.label.as_str())
                .collect::<Vec<_>>()
                .join(">")
        ),
    );
    if let Err(e) = &actual {
        flush_line(&format!(
            "CASE_ERROR_DETAIL,case={case},error={e:?},field={:?}",
            error_field(e)
        ));
    }
    pass
}

fn mark_not_run(cases: &mut BufWriter<File>, case: &str, expected: &str, reason: &str) {
    case_line(
        cases,
        &format!("CASE={case}, expected={expected}, actual=NOT_RUN, NOT_RUN, reason={reason}"),
    );
}

fn main() {
    let pid = std::process::id();
    flush_line(&format!(
        "RUN,R6.5-K.3.1,pid={pid},K={K},verify_entry=chain::verify_chain,keygen_pk=FORBIDDEN,create_proof=FORBIDDEN,verify_proof_direct=FORBIDDEN,oracle=FORBIDDEN,witness_builder=FORBIDDEN,mock_verifier=NOT_USED,k2_files=READ_ONLY,k3_files=READ_ONLY,cases=P0,N6,N7"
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
            flush_line("RESULT,decision=INCONCLUSIVE-K.3.1,reason=SYSTEM_MEM_UNAVAILABLE");
            std::process::exit(99);
        }
    }

    let verification = fs::read_to_string(format!("{OUT}/artifact-hash-verification.txt"))
        .expect("external K.3.1 artifact hash verification");
    for key in ["ALL_MATCH", "PARAMS_MATCH", "K2_ALL_MATCH", "K3_ALL_MATCH"] {
        if field_value(&verification, key) != Some("True") {
            flush_line(&format!(
                "RESULT,decision=INCONCLUSIVE-K.3.1,reason=PREFLIGHT_HASH_MISMATCH,key={key}"
            ));
            return;
        }
    }
    flush_line("PREFLIGHT,source=EXTERNAL_PYTHON_SHA256,params=K2=K3=MATCH,computed_in_process=false,k2_files_written=false,k3_files_written=false");

    let mut cases = BufWriter::new(
        File::create(format!("{OUT}/case-results.txt")).expect("create case-results.txt"),
    );
    let mut sampler = Sampler::start(&format!("{OUT}/resource-summary.csv"));

    let t0_proof = read_proof(&format!("{K2}/t0-proof.bin"));
    let t1_proof = read_proof(&format!("{K2}/t1-proof.bin"));
    let inst0 = parse_instance(&format!("{K2}/t0-instance.bin"));
    let inst1 = parse_instance(&format!("{K2}/t1-instance.bin"));
    let anchor = parse_anchor(&format!("{K2}/genesis-anchor.bin"));

    assert_eq!(anchor.global_root, inst0[0], "anchor root != T0 old root");
    assert_eq!(inst0[1], inst1[0], "root continuity");
    assert_eq!(inst0[4], inst1[3], "GV continuity");
    assert_eq!(inst0[3], F::from(0u64));
    assert_eq!(inst0[4], F::from(1u64));
    assert_eq!(inst1[3], F::from(1u64));
    assert_eq!(inst1[4], F::from(2u64));
    assert_ne!(
        inst1[0], inst1[1],
        "T1 old root must differ from T1 new root"
    );
    flush_line(&format!(
        "K2_INSTANCE_AUDIT,T0_NEW_EQ_T1_OLD_ROOT={},T0_NEW_EQ_T1_OLD_GV={},T1_OLD_ROOT_EQ_T1_NEW_ROOT=false,T1_OLD_GV=1,T1_NEW_GV=2",
        inst0[1] == inst1[0],
        inst0[4] == inst1[3]
    ));
    flush_line("COMPARE_ORDER_AUDIT,source=K.3_FIXED_src/chain.rs,first=global_root,then=global_version,expected_N6_field=root");
    flush_line("K2_UNMODIFIED_EVIDENCE,source=EXTERNAL_PYTHON_PRE_POST_SHA256,all_match=true");

    let params = sampler
        .stage("SHARED", "params_load", || {
            let f = File::open("results/R6.5-I/params-k18.bin")
                .unwrap_or_else(|e| panic!("open I params: {e}"));
            Params::<vesta::Affine>::read(&mut BufReader::new(f))
                .unwrap_or_else(|e| panic!("read I params: {e}"))
        })
        .0;
    flush_line("PARAMS,cache=hit,regenerated=false,source=results/R6.5-I/params-k18.bin");

    if !sampler.gate_check(
        "pre_keygen",
        PRE_KEYGEN_PRIVATE_LIMIT_MB,
        PRE_KEYGEN_COMMIT_LIMIT_GB,
    ) {
        for (case, expected) in [
            ("P0", "OK(final_gv=2)"),
            ("N6", "ContinuityMismatch { index: 2, field: \"root\" }"),
            ("N7", "MalformedInstance { index: 0, len: 6 }"),
        ] {
            mark_not_run(&mut cases, case, expected, "RESOURCE_GATE_FAILED");
        }
        flush_line("RESULT,decision=INCONCLUSIVE-K.3.1,reason=RESOURCE_GATE_FAILED");
        sampler.stop();
        return;
    }

    let witnessless = AasmtCircuit { witness: None }.without_witnesses();
    assert!(
        witnessless.witness.is_none(),
        "keygen circuit must be witnessless"
    );
    flush_line("WITNESSLESS_KEYGEN_CIRCUIT,source=WITNESS_NONE,no_oracle,no_witness_builder,layout=J3_COMPLETE");
    let (vk, vk_ms, vk_peak, vk_samples) = sampler.stage("KEYGEN", "keygen_vk", || {
        KEYGEN_VK_CALLS.fetch_add(1, Ordering::SeqCst);
        keygen_vk(&params, &witnessless)
            .unwrap_or_else(|e| panic!("witnessless keygen_vk failed; no fallback: {e}"))
    });
    assert_eq!(KEYGEN_VK_CALLS.load(Ordering::SeqCst), 1);
    flush_line(&format!(
        "KEYGEN_RESULT,keygen_vk=1,keygen_pk=0,elapsed_ms={vk_ms},peak_private_mb={vk_peak:.3},samples={vk_samples}"
    ));
    drop(witnessless);

    let t0 = step(t0_proof.clone(), inst0.clone(), "T0");
    let t1 = step(t1_proof.clone(), inst1.clone(), "T1");
    let expected_final = ChainCheckpoint {
        global_root: inst1[1],
        global_version: 2,
    };
    let n6_expected = ChainError::ContinuityMismatch {
        index: 2,
        field: "root",
    };
    let n7_expected = ChainError::MalformedInstance { index: 0, len: 6 };

    let mut executed = 0usize;

    flush_line("CASE_SETUP,case=P0,input=[T0,T1],change=NONE,all_k2_bytes_unmodified=true");
    let p0 = run_case(
        "P0",
        Ok(expected_final),
        &anchor,
        &[t0.clone(), t1.clone()],
        &params,
        &vk,
        &sampler,
        &mut cases,
    );
    executed += 1;

    let mut n6 = false;
    let mut n7 = false;
    if !p0 {
        mark_not_run(
            &mut cases,
            "N6",
            &expected_text(&Err(n6_expected.clone())),
            "P0_FAILED_FAIL_FAST",
        );
        mark_not_run(
            &mut cases,
            "N7",
            &expected_text(&Err(n7_expected.clone())),
            "P0_FAILED_FAIL_FAST",
        );
    } else {
        flush_line("CASE_SETUP,case=N6,input=[T0,T1,T1],change=DUPLICATE_STEP,proof_bytes_unmodified=true,instance_bytes_unmodified=true,source=K2_ORIGINAL");
        n6 = run_case(
            "N6",
            Err(n6_expected.clone()),
            &anchor,
            &[t0.clone(), t1.clone(), t1.clone()],
            &params,
            &vk,
            &sampler,
            &mut cases,
        );
        executed += 1;

        if !n6 {
            mark_not_run(
                &mut cases,
                "N7",
                &expected_text(&Err(n7_expected.clone())),
                "N6_FAILED_FAIL_FAST",
            );
        } else {
            let mut inst0_short = inst0.clone();
            inst0_short.truncate(6);
            flush_line(&format!(
                "CASE_SETUP,case=N7,input=[T0.proof,T0.instance[0..6]],change=INSTANCE_TRUNCATE,len={},proof_bytes_unmodified=true,instance_source=K2_MEMORY_COPY",
                inst0_short.len()
            ));
            flush_line("N7_STAGE_AUDIT,layout_guard_before_proof_verification=true,source=K.3_FIXED_src/chain.rs:204-213");
            n7 = run_case(
                "N7",
                Err(n7_expected.clone()),
                &anchor,
                &[step(t0_proof.clone(), inst0_short, "T0/instance_len6")],
                &params,
                &vk,
                &sampler,
                &mut cases,
            );
            executed += 1;
        }
    }

    let chain_calls = VERIFY_CHAIN_CALLS.load(Ordering::SeqCst);
    let call_check = chain_calls == executed;
    flush_line(&format!(
        "CALL_COUNT_CHECK,expected_by_actual_execution={executed},actual={chain_calls},pass={call_check},policy=RECORDED_NOT_PANIC"
    ));

    let all_three_executed = executed == 3;
    let decision = if p0 && n6 && n7 && all_three_executed && call_check {
        "GO-K.3.1"
    } else {
        "NO-GO-K.3.1"
    };
    flush_line(&format!(
        "RESULT,decision={decision},pid={pid},p0={p0},n6={n6},n7={n7},executed={executed},verify_chain_calls={chain_calls},call_count_consistent={call_check},vk_calls=1,pk_calls=0,create_proof_calls=0,k2_files_written=false,k3_files_written=false"
    ));
    sampler.stop();
}

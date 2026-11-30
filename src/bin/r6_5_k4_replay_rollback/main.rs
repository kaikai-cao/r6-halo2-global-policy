//! R6.5-K.4: replay & rollback boundary characterization.
//!
//! This is a boundary-measurement driver only. It does NOT implement an
//! anti-rollback guard. It consumes frozen K.2 artifacts and calls the public
//! production entry point `chain::verify_chain()` in three explicitly separated
//! execution modes:
//!
//!   same       E0 then E1 in one OS process (one keygen_vk, two verify_chain)
//!   process-a  E2 Process A (one keygen_vk, one verify_chain), then exit
//!   process-b  E2 Process B (fresh OS process, same inputs), then exit
//!
//! No keygen_pk, create_proof, direct verify_proof, Oracle, witness builder or
//! MockProver is used. No K.2/K.3/K.3.1 input file is written. Checkpoint files
//! written by this driver are OUTPUT EVIDENCE ONLY and are never read by
//! Process B.

use std::fs::{self, File, OpenOptions};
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
const OUT: &str = "results/R6.5-K.4";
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

fn field_value<'a>(text: &'a str, key: &str) -> Option<&'a str> {
    text.lines()
        .find_map(|line| line.strip_prefix(&format!("{key}=")))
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

fn cp_text(cp: &ChainCheckpoint) -> String {
    format!(
        "OK(root=0x{},gv={})",
        hex(cp.global_root.to_repr().as_ref()),
        cp.global_version
    )
}

fn result_text(r: &Result<ChainCheckpoint, ChainError>) -> String {
    match r {
        Ok(cp) => cp_text(cp),
        Err(e) => format!("Err({e:?})"),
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
            flush_line("RESOURCE_ABORT,reason=RESOURCE_READ_UNAVAILABLE,decision=INCONCLUSIVE-K.4");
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
    mode: String,
    pid: u32,
    running: Arc<AtomicBool>,
    ctx: Arc<Mutex<SampleCtx>>,
    summary: Arc<Mutex<BufWriter<File>>>,
    handle: Option<thread::JoinHandle<()>>,
}

impl Sampler {
    fn start(mode: &str, pid: u32, summary_path: &str) -> Self {
        let need_header = fs::metadata(summary_path)
            .map(|m| m.len() == 0)
            .unwrap_or(true);
        let file = OpenOptions::new()
            .create(true)
            .append(true)
            .open(summary_path)
            .expect("open resource summary CSV");
        let mut writer = BufWriter::new(file);
        if need_header {
            writeln!(
                writer,
                "mode,pid,scheme,stage,elapsed_ms,peak_ws_mb,peak_private_mb,samples,avail_commit_gb_end,gate_private_limit_mb,gate_avail_commit_gb,gate_pass"
            )
            .expect("resource summary header");
            let _ = writer.flush();
        }
        let running = Arc::new(AtomicBool::new(true));
        let ctx = Arc::new(Mutex::new(SampleCtx {
            stage: "boot".to_string(),
            ..Default::default()
        }));
        let summary = Arc::new(Mutex::new(writer));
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
            mode: mode.to_string(),
            pid,
            running,
            ctx,
            summary,
            handle: Some(handle),
        }
    }

    fn write_row(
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
                    "{},{},{scheme},{stage},{elapsed_ms},{peak_ws_mb:.3},{peak_private_mb:.3},{samples},{avail_commit_gb:.3},{pl:.1},{cl:.2},{pass}",
                    self.mode, self.pid
                );
            }
            None => {
                let _ = writeln!(
                    w,
                    "{},{},{scheme},{stage},{elapsed_ms},{peak_ws_mb:.3},{peak_private_mb:.3},{samples},{avail_commit_gb:.3},,,,",
                    self.mode, self.pid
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
            "STAGE_BEGIN,mode={},pid={},scheme={scheme},stage={name},ts_ms={}",
            self.mode,
            self.pid,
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
        self.write_row(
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
            "STAGE_END,mode={},pid={},scheme={scheme},stage={name},elapsed_ms={elapsed_ms},peak_ws_mb={:.3},peak_private_mb={:.3},samples={samples},avail_commit_gb_end={:.3}",
            self.mode,
            self.pid,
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
            "RESOURCE_GATE,mode={},pid={},label={label},private_mb={private_mb:.3},avail_commit_gb={avail_commit_gb:.3},limit_private_mb={private_limit_mb:.1},limit_avail_commit_gb={commit_limit_gb:.2},pass={pass}",
            self.mode, self.pid
        ));
        self.write_row(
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
        "INSTANCE_PARSED,mode=K2,path={path},bytes={},magic=R6K2INS1,version=1,count=7,canonical_roundtrip=true",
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
        "ANCHOR_PARSED,mode=K2,path={path},bytes={},magic=R6K2ANC1,version=1,gv=0,root=0x{}",
        bytes.len(),
        hex(root.to_repr().as_ref())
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
        "PROOF_PARSED,mode=K2,path={path},bytes={},raw=true",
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

fn verify_case(
    case: &str,
    mode: &str,
    pid: u32,
    anchor: &ChainAnchor,
    steps: &[SingleStepProof],
    params: &Params<vesta::Affine>,
    vk: &VerifyingKey<vesta::Affine>,
    sampler: &Sampler,
    cases: &mut BufWriter<File>,
) -> (Result<ChainCheckpoint, ChainError>, u128, f64, usize) {
    let (result, elapsed_ms, peak_private, samples) =
        sampler.stage("CHAIN", &format!("verify_chain_{case}"), || {
            VERIFY_CHAIN_CALLS.fetch_add(1, Ordering::SeqCst);
            verify_chain(params, vk, anchor, steps)
        });
    let calls = VERIFY_CHAIN_CALLS.load(Ordering::SeqCst);
    case_line(
        cases,
        &format!(
            "MODE={mode},PID={pid},CASE={case},result={},verify_chain_calls={calls},elapsed_ms={elapsed_ms},peak_private_mb={peak_private:.3},samples={samples},steps={}",
            result_text(&result),
            steps
                .iter()
                .map(|s| s.label.as_str())
                .collect::<Vec<_>>()
                .join(">")
        ),
    );
    (result, elapsed_ms, peak_private, samples)
}

fn mark_not_run(cases: &mut BufWriter<File>, mode: &str, pid: u32, case: &str, reason: &str) {
    case_line(
        cases,
        &format!("MODE={mode},PID={pid},CASE={case},result=NOT_RUN,NOT_RUN,reason={reason}"),
    );
}

fn write_checkpoint_evidence(mode: &str, case: &str, cp: &ChainCheckpoint) {
    let path = format!("{OUT}/checkpoint-{mode}.txt");
    let mut f = File::create(&path).unwrap_or_else(|e| panic!("create {path}: {e}"));
    let _ = writeln!(f, "MODE={mode}");
    let _ = writeln!(f, "CASE={case}");
    let _ = writeln!(f, "FINAL_ROOT=0x{}", hex(cp.global_root.to_repr().as_ref()));
    let _ = writeln!(f, "FINAL_GV={}", cp.global_version);
    let _ = f.flush();
    flush_line(&format!(
        "CHECKPOINT_EVIDENCE_WRITTEN,mode={mode},path={path},OUTPUT_EVIDENCE_ONLY=true,READ_BY_OTHER_PROCESS=false"
    ));
}

fn finish(code: i32, sampler: &mut Sampler, cases: &mut BufWriter<File>) -> ! {
    sampler.stop();
    let _ = cases.flush();
    std::process::exit(code);
}

fn main() {
    let mode = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "INVALID".to_string());
    if !matches!(mode.as_str(), "same" | "process-a" | "process-b") {
        flush_line("RESULT,decision=INCONCLUSIVE-K.4,reason=INVALID_MODE,expected=same|process-a|process-b");
        std::process::exit(2);
    }
    let pid = std::process::id();
    flush_line(&format!(
        "RUN,R6.5-K.4,mode={mode},pid={pid},K={K},verify_entry=chain::verify_chain,keygen_pk=FORBIDDEN,create_proof=FORBIDDEN,verify_proof_direct=FORBIDDEN,oracle=FORBIDDEN,witness_builder=FORBIDDEN,mock_verifier=NOT_USED,k2_files=READ_ONLY,k3_files=READ_ONLY,k31_files=READ_ONLY,anti_rollback_guard=NOT_IMPLEMENTED"
    ));
    match mem::status() {
        Some((load, total_phys, avail_phys, total_commit, avail_commit)) => {
            flush_line(&format!(
                "SYSTEM_MEM,mode={mode},pid={pid},load_pct={load},total_phys_gb={:.2},avail_phys_gb={:.2},total_commit_gb={:.2},avail_commit_gb={:.2}",
                total_phys as f64 / GB,
                avail_phys as f64 / GB,
                total_commit as f64 / GB,
                avail_commit as f64 / GB
            ));
        }
        None => {
            flush_line("RESULT,decision=INCONCLUSIVE-K.4,reason=SYSTEM_MEM_UNAVAILABLE");
            std::process::exit(99);
        }
    }

    let verification = fs::read_to_string(format!("{OUT}/artifact-hash-verification.txt"))
        .expect("external K.4 artifact hash verification");
    for key in [
        "ALL_MATCH",
        "PARAMS_MATCH",
        "K2_ALL_MATCH",
        "K3_ALL_MATCH",
        "K31_ALL_MATCH",
    ] {
        if field_value(&verification, key) != Some("True") {
            flush_line(&format!(
                "RESULT,decision=INCONCLUSIVE-K.4,mode={mode},reason=PREFLIGHT_HASH_MISMATCH,key={key}"
            ));
            std::process::exit(99);
        }
    }
    flush_line(&format!(
        "PREFLIGHT,mode={mode},pid={pid},source=EXTERNAL_PYTHON_SHA256,params=K2=K3=K31=MATCH,computed_in_process=false,state_file_read=NONE"
    ));

    let cases_path = format!("{OUT}/case-results.txt");
    let cases_file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(&cases_path)
        .expect("open case-results.txt");
    let mut cases = BufWriter::new(cases_file);
    let mut sampler = Sampler::start(&mode, pid, &format!("{OUT}/resource-summary.csv"));

    let t0_proof = read_proof(&format!("{K2}/t0-proof.bin"));
    let t1_proof = read_proof(&format!("{K2}/t1-proof.bin"));
    let inst0 = parse_instance(&format!("{K2}/t0-instance.bin"));
    let inst1 = parse_instance(&format!("{K2}/t1-instance.bin"));
    let anchor = parse_anchor(&format!("{K2}/genesis-anchor.bin"));

    assert_eq!(anchor.global_root, inst0[0], "anchor root != T0 old root");
    assert_eq!(inst0[1], inst1[0], "root continuity");
    assert_eq!(inst0[4], inst1[3], "GV continuity");
    assert_eq!(inst1[4], F::from(2u64));
    flush_line(&format!(
        "DISK_INPUT_AUDIT,mode={mode},pid={pid},source=K2_ORIGINAL_FILES,inputs=params+t0proof+t1proof+t0instance+t1instance+anchor,state_file_read=NONE,k2_files_written=false"
    ));

    let params = sampler
        .stage("SHARED", "params_load", || {
            let f = File::open("results/R6.5-I/params-k18.bin")
                .unwrap_or_else(|e| panic!("open I params: {e}"));
            Params::<vesta::Affine>::read(&mut BufReader::new(f))
                .unwrap_or_else(|e| panic!("read I params: {e}"))
        })
        .0;
    flush_line(&format!(
        "PARAMS,mode={mode},pid={pid},cache=hit,regenerated=false,source=results/R6.5-I/params-k18.bin"
    ));

    if !sampler.gate_check(
        "pre_keygen",
        PRE_KEYGEN_PRIVATE_LIMIT_MB,
        PRE_KEYGEN_COMMIT_LIMIT_GB,
    ) {
        for case in match mode.as_str() {
            "same" => vec!["E0", "E1"],
            _ => vec!["E2"],
        } {
            mark_not_run(&mut cases, &mode, pid, case, "RESOURCE_GATE_FAILED");
        }
        flush_line(&format!(
            "RESULT,decision=INCONCLUSIVE-K.4,mode={mode},pid={pid},reason=RESOURCE_GATE_FAILED"
        ));
        finish(99, &mut sampler, &mut cases);
    }

    let witnessless = AasmtCircuit { witness: None }.without_witnesses();
    assert!(
        witnessless.witness.is_none(),
        "keygen circuit must be witnessless"
    );
    let (vk, vk_ms, vk_peak, vk_samples) = sampler.stage("KEYGEN", "keygen_vk", || {
        KEYGEN_VK_CALLS.fetch_add(1, Ordering::SeqCst);
        keygen_vk(&params, &witnessless)
            .unwrap_or_else(|e| panic!("witnessless keygen_vk failed; no fallback: {e}"))
    });
    assert_eq!(KEYGEN_VK_CALLS.load(Ordering::SeqCst), 1);
    flush_line(&format!(
        "KEYGEN_RESULT,mode={mode},pid={pid},keygen_vk=1,keygen_pk=0,elapsed_ms={vk_ms},peak_private_mb={vk_peak:.3},samples={vk_samples}"
    ));
    drop(witnessless);

    let t0 = step(t0_proof.clone(), inst0.clone(), "T0");
    let t1 = step(t1_proof.clone(), inst1.clone(), "T1");
    let expected_final = ChainCheckpoint {
        global_root: inst1[1],
        global_version: 2,
    };

    if mode == "same" {
        let (e0, _, _, _) = verify_case(
            "E0",
            &mode,
            pid,
            &anchor,
            &[t0.clone(), t1.clone()],
            &params,
            &vk,
            &sampler,
            &mut cases,
        );
        let e0 = match e0 {
            Ok(cp) if cp == expected_final => cp,
            other => {
                mark_not_run(&mut cases, &mode, pid, "E1", "E0_FAILED_FAIL_FAST");
                let expected_calls = 1usize;
                let actual_calls = VERIFY_CHAIN_CALLS.load(Ordering::SeqCst);
                flush_line(&format!(
                    "CALL_COUNT_CHECK,mode={mode},pid={pid},expected_by_actual_execution={expected_calls},actual={actual_calls},pass={},policy=RECORDED_NOT_PANIC",
                    expected_calls == actual_calls
                ));
                flush_line(&format!(
                    "RESULT,decision=NO-GO-K.4,mode={mode},pid={pid},e0={},e1=NOT_RUN,verify_chain_calls={actual_calls}",
                    result_text(&other)
                ));
                finish(1, &mut sampler, &mut cases);
            }
        };

        let (e1, _, _, _) = verify_case(
            "E1",
            &mode,
            pid,
            &anchor,
            &[t0.clone(), t1.clone()],
            &params,
            &vk,
            &sampler,
            &mut cases,
        );
        let e1_ok = matches!(&e1, Ok(cp) if *cp == e0);
        write_checkpoint_evidence(&mode, "E0/E1", &e0);
        let expected_calls = 2usize;
        let actual_calls = VERIFY_CHAIN_CALLS.load(Ordering::SeqCst);
        flush_line(&format!(
            "CALL_COUNT_CHECK,mode={mode},pid={pid},expected_by_actual_execution={expected_calls},actual={actual_calls},pass={},policy=RECORDED_NOT_PANIC",
            expected_calls == actual_calls
        ));
        flush_line(&format!(
            "REPLAY_SAME_PROCESS,e0={},e1={},identical_checkpoint={e1_ok},interpretation=NO_IN_PROCESS_REPLAY_PREVENTION",
            cp_text(&e0),
            result_text(&e1)
        ));
        let decision = if e1_ok && expected_calls == actual_calls {
            "GO-K.4"
        } else {
            "NO-GO-K.4"
        };
        flush_line(&format!(
            "RESULT,decision={decision},mode={mode},pid={pid},e0=true,e1={e1_ok},verify_chain_calls={actual_calls},keygen_vk_calls=1"
        ));
        finish(
            if decision == "GO-K.4" { 0 } else { 1 },
            &mut sampler,
            &mut cases,
        );
    }

    let (result, _, _, _) = verify_case(
        "E2",
        &mode,
        pid,
        &anchor,
        &[t0.clone(), t1.clone()],
        &params,
        &vk,
        &sampler,
        &mut cases,
    );
    let ok = matches!(&result, Ok(cp) if *cp == expected_final);
    if ok {
        if let Ok(cp) = &result {
            write_checkpoint_evidence(&mode, "E2", cp);
        }
    }
    let expected_calls = 1usize;
    let actual_calls = VERIFY_CHAIN_CALLS.load(Ordering::SeqCst);
    flush_line(&format!(
        "CALL_COUNT_CHECK,mode={mode},pid={pid},expected_by_actual_execution={expected_calls},actual={actual_calls},pass={},policy=RECORDED_NOT_PANIC",
        expected_calls == actual_calls
    ));
    flush_line(&format!(
        "CROSS_PROCESS_STATE,mode={mode},pid={pid},state_file_read=NONE,checkpoint_from_process_peer=NOT_READ,inputs=DISK_K2_ONLY"
    ));
    let decision = if ok && expected_calls == actual_calls {
        "GO-K.4"
    } else {
        "NO-GO-K.4"
    };
    flush_line(&format!(
        "RESULT,decision={decision},mode={mode},pid={pid},e2={},verify_chain_calls={actual_calls},keygen_vk_calls=1",
        result_text(&result)
    ));
    finish(
        if decision == "GO-K.4" { 0 } else { 1 },
        &mut sampler,
        &mut cases,
    );
}

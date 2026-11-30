//! R6.5-K.3: adversarial input binding and chain verifier regression.
//!
//! This driver consumes ONLY the frozen K.2 artifacts on disk. It performs one
//! witnessless `keygen_vk`, then calls the PUBLIC production entry point
//! `chain::verify_chain()` for one honest baseline (P0) and seven adversarial
//! cases (N1..N7), all in memory. It NEVER rebuilds an Oracle, NEVER builds a
//! witness, NEVER calls `keygen_pk`, NEVER calls `create_proof`, NEVER calls
//! `verify_proof` directly, and NEVER writes to K.2 files.
//!
//! Every case records the actual `ChainError` returned by `verify_chain`.
//! A case whose actual result differs from its expected result aborts the
//! remaining cases; no assertion is relaxed to manufacture a GO.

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
const OUT: &str = "results/R6.5-K.3";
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
    assert_eq!(
        bytes.len(),
        INSTANCE_FILE_LEN,
        "instance file length for {path}"
    );
    assert_eq!(&bytes[0..8], INSTANCE_MAGIC, "instance magic for {path}");
    let version = u32::from_le_bytes(bytes[8..12].try_into().unwrap());
    assert_eq!(version, FORMAT_VERSION, "instance version for {path}");
    let count = u32::from_le_bytes(bytes[12..16].try_into().unwrap());
    assert_eq!(count as usize, INSTANCE_LEN, "instance count for {path}");
    let mut out = Vec::with_capacity(INSTANCE_LEN);
    for i in 0..INSTANCE_LEN {
        let off = 16 + i * FIELD_BYTES;
        let arr: [u8; FIELD_BYTES] = bytes[off..off + FIELD_BYTES].try_into().unwrap();
        let opt = F::from_repr(arr);
        assert!(
            bool::from(opt.is_some()),
            "non-canonical field encoding at instance {i} in {path}"
        );
        let v = opt.unwrap();
        assert_eq!(
            v.to_repr().as_ref(),
            arr,
            "field round trip at instance {i}"
        );
        out.push(v);
    }
    flush_line(&format!(
        "INSTANCE_PARSED,path={path},bytes={},magic=R6K2INS1,version={FORMAT_VERSION},count=7,canonical_roundtrip=true",
        bytes.len()
    ));
    out
}

fn parse_anchor(path: &str) -> ChainAnchor {
    let bytes = read_all(path);
    assert_eq!(
        bytes.len(),
        ANCHOR_FILE_LEN,
        "anchor file length for {path}"
    );
    assert_eq!(&bytes[0..8], ANCHOR_MAGIC, "anchor magic for {path}");
    let version = u32::from_le_bytes(bytes[8..12].try_into().unwrap());
    assert_eq!(version, FORMAT_VERSION, "anchor version for {path}");
    let root_arr: [u8; FIELD_BYTES] = bytes[12..44].try_into().unwrap();
    let opt = F::from_repr(root_arr);
    assert!(bool::from(opt.is_some()), "non-canonical anchor root");
    let root = opt.unwrap();
    assert_eq!(root.to_repr().as_ref(), root_arr, "anchor root round trip");
    let gv = u64::from_le_bytes(bytes[44..52].try_into().unwrap());
    assert_eq!(gv, 0, "Genesis anchor global version must be 0");
    flush_line(&format!(
        "ANCHOR_PARSED,path={path},bytes={},magic=R6K2ANC1,version={FORMAT_VERSION},gv=0,canonical_roundtrip=true,root={root:?}",
        bytes.len()
    ));
    ChainAnchor {
        global_root: root,
        global_version: gv,
    }
}

fn read_proof(path: &str) -> Vec<u8> {
    let bytes = read_all(path);
    assert_eq!(bytes.len(), PROOF_LEN, "proof length for {path}");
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

#[allow(clippy::too_many_arguments)]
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
    let expected_text = match &expected {
        Ok(cp) => format!(
            "OK(final_root={:?},final_gv={})",
            cp.global_root, cp.global_version
        ),
        Err(e) => format!("{e:?}"),
    };
    let before_calls = VERIFY_CHAIN_CALLS.load(Ordering::SeqCst);
    let (actual, elapsed_ms, peak_private, samples) =
        sampler.stage("CHAIN", &format!("verify_chain_{case}"), || {
            VERIFY_CHAIN_CALLS.fetch_add(1, Ordering::SeqCst);
            verify_chain(params, vk, anchor, steps)
        });
    let after_calls = VERIFY_CHAIN_CALLS.load(Ordering::SeqCst);
    assert_eq!(
        after_calls,
        before_calls + 1,
        "each case must call production verify_chain exactly once"
    );
    let actual_text = match &actual {
        Ok(cp) => format!(
            "OK(final_root={:?},final_gv={})",
            cp.global_root, cp.global_version
        ),
        Err(e) => format!("{e:?}"),
    };
    let pass = actual == expected;
    case_line(
        cases,
        &format!(
            "CASE={case}, expected={expected_text}, actual={actual_text}, {}, verify_chain_calls={after_calls},elapsed_ms={elapsed_ms},peak_private_mb={peak_private:.3},samples={samples},steps={}",
            if pass { "PASS" } else { "FAIL" },
            steps
                .iter()
                .map(|s| s.label.as_str())
                .collect::<Vec<_>>()
                .join(">")
        ),
    );
    pass
}

fn main() {
    let pid = std::process::id();
    flush_line(&format!(
        "RUN,R6.5-K.3-ADVERSARIAL,pid={pid},K={K},verify_entry=chain::verify_chain,keygen_pk=FORBIDDEN,create_proof=FORBIDDEN,verify_proof_direct=FORBIDDEN,oracle=FORBIDDEN,witness_builder=FORBIDDEN,mock_verifier=NOT_USED,k2_files=READ_ONLY"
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

    // External Python SHA256 verification must pass before any K.2 file is read.
    let verification = fs::read_to_string(format!("{OUT}/artifact-hash-verification.txt"))
        .expect("external K.3 artifact hash verification");
    for key in [
        "ALL_MATCH",
        "PARAMS_MATCH",
        "T0_PAIR_MATCH",
        "T1_PAIR_MATCH",
        "ANCHOR_MATCH",
    ] {
        assert_eq!(
            field_value(&verification, key),
            Some("True"),
            "external pre-execution hash verification failed for {key}"
        );
    }
    flush_line("PREFLIGHT,source=EXTERNAL_PYTHON_SHA256,params=T0_PROOF=T0_INSTANCE=T1_PROOF=T1_INSTANCE=ANCHOR=MATCH,computed_in_process=false");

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
    assert_eq!(inst0.len(), 7);
    assert_eq!(inst1.len(), 7);
    assert_eq!(inst0[1], inst1[0], "root continuity");
    assert_eq!(inst0[4], inst1[3], "GV continuity");
    flush_line(&format!(
        "DISK_INPUT_AUDIT,source=DISK_ONLY,k2_files_written=false,anchor_matches_t0_old=true,root_continuous={},gv_continuous={},gv=0->1->2",
        inst0[1] == inst1[0],
        inst0[4] == inst1[3]
    ));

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
        flush_line("RESULT,decision=INCONCLUSIVE-K.3,gate=pre_keygen,keygen_stage=NOT_RUN");
        sampler.stop();
        return;
    }

    let witnessless = AasmtCircuit { witness: None }.without_witnesses();
    assert!(
        witnessless.witness.is_none(),
        "keygen circuit must be witnessless"
    );
    flush_line("WITNESSLESS_KEYGEN_CIRCUIT,source=WITNESS_NONE,no_filled_witness,no_oracle,no_witness_builder,witness_is_none=true,layout=J3_COMPLETE");
    flush_line("KEYGEN_PLAN,vk_calls=1,pk_calls=0,create_proof_calls=0,keygen_mode=WITNESSLESS");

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

    // P0 must pass before any negative case is executed.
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
    if !p0 {
        for (case, expected) in [
            ("N1", "InvalidProof { index: 0 }"),
            ("N2", "InvalidProof { index: 0 }"),
            ("N3", "InvalidProof { index: 0 }"),
            ("N4", "GenesisMismatch { field: \"root\" }"),
            ("N5", "GenesisMismatch { field: \"root\" }"),
            ("N6", "ContinuityMismatch { index: 2, field: \"version\" }"),
            ("N7", "MalformedInstance { index: 0, len: 6 }"),
        ] {
            case_line(
                &mut cases,
                &format!("CASE={case}, expected={expected}, actual=NOT_RUN, NOT_RUN"),
            );
        }
        flush_line("RESULT,decision=NO-GO-K.3,stopped_after=P0,p0=false");
        sampler.stop();
        return;
    }

    // N1: T0 proof paired with T1 instance.
    flush_line("CASE_SETUP,case=N1,input=[T0.proof,T1.instance],change=INSTANCE_SUBSTITUTION,proof_bytes_unmodified=true,instance_source=K2_T1");
    let n1 = run_case(
        "N1",
        Err(ChainError::InvalidProof { index: 0 }),
        &anchor,
        &[step(
            t0_proof.clone(),
            inst1.clone(),
            "T0/proof+T1/instance",
        )],
        &params,
        &vk,
        &sampler,
        &mut cases,
    );

    // N2: instance[2] (event commitment) incremented by one canonical field step.
    let mut inst0_n2 = inst0.clone();
    let n2_before = hex(inst0[2].to_repr().as_ref());
    inst0_n2[2] = inst0[2] + F::ONE;
    let n2_after = hex(inst0_n2[2].to_repr().as_ref());
    flush_line(&format!(
        "CASE_SETUP,case=N2,input=[T0.proof,T0.instance_modified],change=INSTANCE_FIELD,index=2,before=0x{n2_before},after=0x{n2_after},proof_bytes_unmodified=true"
    ));
    let n2 = if n1 {
        run_case(
            "N2",
            Err(ChainError::InvalidProof { index: 0 }),
            &anchor,
            &[step(t0_proof.clone(), inst0_n2, "T0/instance[2]+1")],
            &params,
            &vk,
            &sampler,
            &mut cases,
        )
    } else {
        false
    };

    // N3: one deterministic bit flip in T0 proof at byte offset 10.
    let mut proof_n3 = t0_proof.clone();
    let n3_before = proof_n3[10];
    proof_n3[10] ^= 0x01;
    let n3_after = proof_n3[10];
    flush_line(&format!(
        "CASE_SETUP,case=N3,input=[T0.proof_modified,T0.instance],change=PROOF_BIT,offset=10,before=0x{n3_before:02x},after=0x{n3_after:02x},instance_bytes_unmodified=true"
    ));
    let n3 = if n1 && n2 {
        run_case(
            "N3",
            Err(ChainError::InvalidProof { index: 0 }),
            &anchor,
            &[step(proof_n3, inst0.clone(), "T0/proof[10]^1")],
            &params,
            &vk,
            &sampler,
            &mut cases,
        )
    } else {
        false
    };

    // N4: trusted Genesis anchor root incremented by one canonical field step.
    let mut anchor_n4 = anchor.clone();
    let n4_before = hex(anchor.global_root.to_repr().as_ref());
    anchor_n4.global_root = anchor.global_root + F::ONE;
    let n4_after = hex(anchor_n4.global_root.to_repr().as_ref());
    anchor_n4.global_version = 0;
    flush_line(&format!(
        "CASE_SETUP,case=N4,input=[T0,T1]+bad_anchor,change=ANCHOR_ROOT,before=0x{n4_before},after=0x{n4_after},gv=0,proof_bytes_unmodified=true,instance_bytes_unmodified=true"
    ));
    let n4 = if n1 && n2 && n3 {
        run_case(
            "N4",
            Err(ChainError::GenesisMismatch { field: "root" }),
            &anchor_n4,
            &[t0.clone(), t1.clone()],
            &params,
            &vk,
            &sampler,
            &mut cases,
        )
    } else {
        false
    };

    // N5: reversed chain order with each proof/instance pair intact.
    flush_line("CASE_SETUP,case=N5,input=[T1,T0],change=CHAIN_ORDER,proof_instance_pairs=UNMODIFIED,anchor=ORIGINAL_GENESIS");
    let n5 = if n1 && n2 && n3 && n4 {
        run_case(
            "N5",
            Err(ChainError::GenesisMismatch { field: "root" }),
            &anchor,
            &[t1.clone(), t0.clone()],
            &params,
            &vk,
            &sampler,
            &mut cases,
        )
    } else {
        false
    };

    // N6: duplicate T1 at the end; all bytes are original K.2 bytes.
    flush_line("CASE_SETUP,case=N6,input=[T0,T1,T1],change=DUPLICATE_STEP,proof_bytes_unmodified=true,instance_bytes_unmodified=true");
    let n6 = if n1 && n2 && n3 && n4 && n5 {
        run_case(
            "N6",
            Err(ChainError::ContinuityMismatch {
                index: 2,
                field: "version",
            }),
            &anchor,
            &[t0.clone(), t1.clone(), t1.clone()],
            &params,
            &vk,
            &sampler,
            &mut cases,
        )
    } else {
        false
    };

    // N7: 6-element instance; verifier must reject before proof verification.
    let mut inst0_short = inst0.clone();
    inst0_short.truncate(6);
    flush_line(&format!(
        "CASE_SETUP,case=N7,input=[T0.proof,T0.instance[0..6]],change=INSTANCE_LENGTH,len={},proof_bytes_unmodified=true",
        inst0_short.len()
    ));
    let n7 = if n1 && n2 && n3 && n4 && n5 && n6 {
        run_case(
            "N7",
            Err(ChainError::MalformedInstance { index: 0, len: 6 }),
            &anchor,
            &[step(t0_proof.clone(), inst0_short, "T0/instance_len6")],
            &params,
            &vk,
            &sampler,
            &mut cases,
        )
    } else {
        false
    };

    let all_negative = n1 && n2 && n3 && n4 && n5 && n6 && n7;
    let chain_calls = VERIFY_CHAIN_CALLS.load(Ordering::SeqCst);
    assert_eq!(chain_calls, 8, "P0 + N1..N7 must call verify_chain 8 times");
    let decision = if all_negative { "GO-K.3" } else { "NO-GO-K.3" };
    flush_line(&format!(
        "RESULT,decision={decision},pid={pid},p0=true,n1={n1},n2={n2},n3={n3},n4={n4},n5={n5},n6={n6},n7={n7},verify_chain_calls={chain_calls},verify_steps=11,vk_calls=1,pk_calls=0,create_proof_calls=0,k2_files_written=false"
    ));
    sampler.stop();
}

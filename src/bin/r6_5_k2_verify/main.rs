//! R6.5-K.2 Process B -- INDEPENDENT verification process. This binary starts
//! in a fresh OS process AFTER Process A has fully exited. It loads proofs and
//! the exact 7-item public instances from disk, validates the versioned binary
//! format and canonical field encodings, rebuilds a witnessless verifier key
//! ONCE (NO keygen_pk, NO create_proof, NO Oracle, NO witness builder), then
//! calls the PUBLIC production entry point chain::verify_chain() for the honest
//! T0->T1 chain and for the [T0,T0] continuity replay control.
//!
//! All file-body SHA256 values are computed by an external Python step; this
//! driver only cross-checks the external manifest and never claims in-process
//! hash computation.

use std::fs::File;
use std::io::{BufReader, BufWriter, Read, Write};
use std::os::raw::c_void;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use ff::PrimeField;
use halo2_proofs::{
    plonk::{keygen_vk, Circuit},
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
const SAMPLE_INTERVAL_MS: u64 = 50;

const OUT: &str = "results/R6.5-K.2";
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

fn read_all(path: &str) -> Vec<u8> {
    let mut f = File::open(path).unwrap_or_else(|e| panic!("open {path}: {e}"));
    let mut bytes = Vec::new();
    f.read_to_end(&mut bytes)
        .unwrap_or_else(|e| panic!("read {path}: {e}"));
    bytes
}

/// Strictly parse a versioned instance file. Rejects wrong magic/version/count,
/// truncation, trailing bytes, and non-canonical field encodings.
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
        // Canonical round trip: reject any non-minimal representation.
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

fn main() {
    let pid = std::process::id();
    flush_line(&format!(
        "RUN,R6.5-K.2-PROCESS_B,pid={pid},K={K},mode=INDEPENDENT_VERIFY,verify_entry=chain::verify_chain,keygen_pk=FORBIDDEN,create_proof=FORBIDDEN,oracle=FORBIDDEN,mock_verifier=NOT_USED"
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
        &format!("{OUT}/resource-verify.csv"),
        &format!("{OUT}/resource-verify-summary.csv"),
    );

    // External hash verification (Python computed after Process A exited).
    let verification = std::fs::read_to_string(format!("{OUT}/hash-verification.txt"))
        .expect("K.2 external hash verification");
    assert_eq!(
        field_value(&verification, "ALL_MATCH"),
        Some("True"),
        "external hash verification failed"
    );
    assert_eq!(
        field_value(&verification, "PARAMS_MATCH"),
        Some("True"),
        "Params hash mismatch"
    );
    assert_eq!(
        field_value(&verification, "T0_PAIR_MATCH"),
        Some("True"),
        "T0 proof/instance hash mismatch"
    );
    assert_eq!(
        field_value(&verification, "T1_PAIR_MATCH"),
        Some("True"),
        "T1 proof/instance hash mismatch"
    );
    assert_eq!(
        field_value(&verification, "ANCHOR_MATCH"),
        Some("True"),
        "anchor hash mismatch"
    );
    flush_line("PREFLIGHT,source=EXTERNAL_PYTHON_SHA256,params=T0_PROOF=T0_INSTANCE=T1_PROOF=T1_INSTANCE=ANCHOR=MATCH,computed_in_process=false");

    // Load ALL verification inputs from disk. No Oracle, no witness builder.
    let t0_proof = read_proof(&format!("{OUT}/t0-proof.bin"));
    let t1_proof = read_proof(&format!("{OUT}/t1-proof.bin"));
    let inst0 = parse_instance(&format!("{OUT}/t0-instance.bin"));
    let inst1 = parse_instance(&format!("{OUT}/t1-instance.bin"));
    let anchor = parse_anchor(&format!("{OUT}/genesis-anchor.bin"));

    assert_eq!(
        anchor.global_root, inst0[0],
        "anchor root != T0 old instance"
    );
    assert_eq!(inst0.len(), 7);
    assert_eq!(inst1.len(), 7);
    assert_eq!(inst0[1], inst1[0], "global root continuity failed");
    assert_eq!(inst0[4], inst1[3], "GV continuity failed");
    assert_eq!(inst0[3], F::from(0u64));
    assert_eq!(inst0[4], F::from(1u64));
    assert_eq!(inst1[3], F::from(1u64));
    assert_eq!(inst1[4], F::from(2u64));
    flush_line(&format!(
        "DISK_INPUT_AUDIT,source=DISK_ONLY,oracle_rebuilt=false,witness_rebuilt=false,anchor_matches_t0_old=true,root_continuous={},gv_continuous={},gv=0->1->2",
        inst0[1] == inst1[0],
        inst0[4] == inst1[3]
    ));
    flush_line(&format!(
        "PERSISTED_DIGESTS,label=T0,root_old={:?},root_new={:?},c_event={:?},cq_old={:?},cq_new={:?}",
        inst0[0], inst0[1], inst0[2], inst0[5], inst0[6]
    ));
    flush_line(&format!(
        "PERSISTED_DIGESTS,label=T1,root_old={:?},root_new={:?},c_event={:?},cq_old={:?},cq_new={:?}",
        inst1[0], inst1[1], inst1[2], inst1[5], inst1[6]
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
        flush_line("RESULT,decision=INCONCLUSIVE-K.2,gate=pre_keygen,keygen_stage=NOT_RUN");
        sampler.stop();
        return;
    }

    // Rebuild a witnessless circuit WITHOUT any witness or Oracle object.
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

    let honest_steps = vec![
        SingleStepProof {
            proof: t0_proof.clone(),
            instance: inst0.clone(),
            label: "T0".to_string(),
        },
        SingleStepProof {
            proof: t1_proof.clone(),
            instance: inst1.clone(),
            label: "T1".to_string(),
        },
    ];
    flush_line("CHAIN_PLAN,steps=T0,T1,proof_source=DISK_BYTES,instance_source=DISK_PERSISTED,verify_entry=chain::verify_chain,mock_verifier=NOT_USED");

    let (honest, honest_ms, honest_peak, honest_samples) =
        sampler.stage("CHAIN", "verify_chain_honest", || {
            VERIFY_CHAIN_CALLS.fetch_add(1, Ordering::SeqCst);
            verify_chain(&params, &vk, &anchor, &honest_steps)
        });
    let honest = match honest {
        Ok(cp) => cp,
        Err(e) => {
            flush_line(&format!("CHAIN_HONEST,verify_chain=false,error={e:?}"));
            flush_line(&format!(
                "RESULT,decision=NO-GO-K.2,honest_chain=false,negative_control=NOT_RUN,pid={pid},vk_calls=1,pk_calls=0,create_proof_calls=0"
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
        "final checkpoint must equal T1 new checkpoint"
    );
    flush_line(&format!(
        "CHAIN_HONEST,verify_chain=true,steps=2,final_root={:?},final_gv={},expected_root={:?},expected_gv=2,elapsed_ms={honest_ms},peak_private_mb={honest_peak:.3},samples={honest_samples}",
        honest.global_root, honest.global_version, inst1[1]
    ));

    // Negative control: two ORIGINAL T0 proofs and ORIGINAL T0 instance; no
    // proof byte and no instance element is modified. The only possible
    // rejection at index 1 is the chain linkage (root) check.
    let replay_steps = vec![honest_steps[0].clone(), honest_steps[0].clone()];
    let (negative, negative_ms, negative_peak, negative_samples) =
        sampler.stage("CHAIN", "verify_chain_replay_control", || {
            VERIFY_CHAIN_CALLS.fetch_add(1, Ordering::SeqCst);
            verify_chain(&params, &vk, &anchor, &replay_steps)
        });
    flush_line("NEGATIVE_SETUP,sequence=T0,T0,proof_bytes_unmodified=true,instances_unmodified=true,expected=ContinuityMismatch{index:1,field:\"root\"}");
    let negative_ok = matches!(
        negative,
        Err(ChainError::ContinuityMismatch {
            index: 1,
            field: "root"
        })
    );
    flush_line(&format!(
        "NEGATIVE_RESULT,verify_chain_rejected={},error={:?},elapsed_ms={negative_ms},peak_private_mb={negative_peak:.3},samples={negative_samples}",
        negative_ok, negative
    ));

    let chain_calls = VERIFY_CHAIN_CALLS.load(Ordering::SeqCst);
    assert_eq!(chain_calls, 2, "exactly two verify_chain calls expected");
    let decision = if negative_ok { "GO-K.2" } else { "NO-GO-K.2" };
    flush_line(&format!(
        "RESULT,decision={decision},pid={pid},honest_chain=true,negative_control={negative_ok},vk_calls=1,pk_calls=0,create_proof_calls=0,verify_chain_calls={chain_calls},verify_steps=4,anchor=DISK_PERSISTED_GENESIS,proof_source=DISK_BYTES,instance_source=DISK_PERSISTED"
    ));
    sampler.stop();
}

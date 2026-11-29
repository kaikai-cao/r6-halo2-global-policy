//! R6.3-E diagnostic harness: stage-attributed timing and process memory for
//! the AASMT real-proof pipeline. Circuit gates are untouched; this is a
//! measurement entry point only.
//!
//! Usage:
//!   cargo run --release --bin aasmt_proof_diag -- <K> <register|revoke> <stop-after>
//! where <stop-after> is one of
//!   witness | params | shape | keygen_vk | keygen_pk | create_proof | verify_proof | all

use std::fs::File;
use std::io::{BufReader, BufWriter, Write};
use std::os::raw::c_void;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use halo2_proofs::{
    plonk::{create_proof, keygen_pk, keygen_vk, verify_proof, SingleVerifier},
    poly::commitment::Params,
    transcript::{Blake2bRead, Blake2bWrite},
};
use pasta_curves::{pallas::Base as F, vesta};
use rand::{rngs::StdRng, SeedableRng};

use r6f_halo2_state_transition::aasmt_circuit::{
    aasmt_circuit_metadata, aasmt_tree_of, build_aasmt_witness, AasmtCircuit, AasmtWitness,
};
use r6f_halo2_state_transition::f12::{apply_event, full_outer_tree_of};
use r6f_halo2_state_transition::model::{EventKind, Oracle, RegistryEvent, ACTION_EXPORT};

const MB: f64 = 1024.0 * 1024.0;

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

#[cfg(windows)]
mod winmem {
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
    }

    pub(super) fn sample() -> Option<(usize, usize, usize)> {
        let cb = std::mem::size_of::<ProcessMemoryCounters>() as u32;
        let mut c = ProcessMemoryCounters {
            cb,
            ..Default::default()
        };
        let ok = unsafe { GetProcessMemoryInfo(GetCurrentProcess(), &mut c, cb) };
        if ok == 0 {
            None
        } else {
            Some((
                c.working_set_size,
                c.pagefile_usage,
                c.page_fault_count as usize,
            ))
        }
    }
}

#[cfg(not(windows))]
mod winmem {
    pub(super) fn sample() -> Option<(usize, usize, usize)> {
        None
    }
}

#[derive(Default)]
struct SampleState {
    stage: String,
    max_ws: usize,
    max_private: usize,
    samples: usize,
}

struct Diag {
    started: Instant,
    state: Arc<Mutex<SampleState>>,
    running: Arc<AtomicBool>,
    sampler: Option<thread::JoinHandle<()>>,
}

impl Diag {
    fn new() -> Self {
        let state = Arc::new(Mutex::new(SampleState::default()));
        let running = Arc::new(AtomicBool::new(true));
        let sampler_state = state.clone();
        let sampler_running = running.clone();
        let sampler = thread::spawn(move || {
            while sampler_running.load(Ordering::Relaxed) {
                if let Some((ws, private, _)) = winmem::sample() {
                    let mut s = sampler_state.lock().unwrap();
                    s.max_ws = s.max_ws.max(ws);
                    s.max_private = s.max_private.max(private);
                    s.samples += 1;
                }
                thread::sleep(Duration::from_millis(50));
            }
        });
        Self {
            started: Instant::now(),
            state,
            running,
            sampler: Some(sampler),
        }
    }

    fn stage<T>(&self, name: &str, f: impl FnOnce() -> T) -> T {
        {
            let mut s = self.state.lock().unwrap();
            s.stage = name.to_string();
            s.max_ws = 0;
            s.max_private = 0;
            s.samples = 0;
        }
        let t = Instant::now();
        println!(
            "STAGE,{},START,epoch_ms={},since_start_ms={}",
            name,
            epoch_ms(),
            self.started.elapsed().as_millis()
        );
        let _ = std::io::stdout().flush();
        let out = f();
        let elapsed = t.elapsed().as_millis();
        let snap = winmem::sample();
        let s = self.state.lock().unwrap();
        let (ws, private, peak_ws, peak_private) = match snap {
            Some((w, p, _)) => (w, p, s.max_ws.max(w), s.max_private.max(p)),
            None => (0, 0, s.max_ws, s.max_private),
        };
        println!(
            "STAGE,{},END,epoch_ms={},since_start_ms={},elapsed_ms={},ws_mb={:.1},private_mb={:.1},peak_ws_mb={:.1},peak_private_mb={:.1},samples={}",
            name,
            epoch_ms(),
            self.started.elapsed().as_millis(),
            elapsed,
            ws as f64 / MB,
            private as f64 / MB,
            peak_ws as f64 / MB,
            peak_private as f64 / MB,
            s.samples
        );
        let _ = std::io::stdout().flush();
        out
    }
}

impl Drop for Diag {
    fn drop(&mut self) {
        self.running.store(false, Ordering::Relaxed);
        if let Some(h) = self.sampler.take() {
            let _ = h.join();
        }
    }
}

fn epoch_ms() -> u128 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_millis()
}

fn ev(
    kind: EventKind,
    id: u64,
    issuer: u64,
    tag: u64,
    action: u64,
    budget: u64,
    epoch: u64,
) -> RegistryEvent {
    RegistryEvent {
        kind,
        id: F::from(id),
        issuer: F::from(issuer),
        tag: F::from(tag),
        action,
        budget,
        epoch,
    }
}

/// R6.4-C: two-Agent real-proof scenario. Agent A (tag=7) is the update
/// target; Agent B (tag=8) holds one legal EXPORT grant and stays UNCHANGED
/// in both old and new states. `build_aasmt_witness` derives the outer path
/// from `full_outer_tree_of(before).path_full(tag_A)`, so A's 256-layer
/// sibling path carries B's real subtree -- the equality gates added in
/// R6.4-B.1 therefore bind a non-empty sibling during a real proof.
/// No negative-test fixture (`outer_new_path`) is used.
fn scenario(revoke: bool) -> (AasmtWitness, Vec<F>) {
    let tag_a = F::from(7u64);
    let tag_b = F::from(8u64);
    let mut oracle = Oracle::new();

    // A's old grant(s).
    apply_event(
        &mut oracle,
        &ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0),
    )
    .unwrap();
    if revoke {
        apply_event(
            &mut oracle,
            &ev(EventKind::Register, 2, 11, 7, ACTION_EXPORT, 5, 1),
        )
        .unwrap();
    }
    // B: one legal grant, present in BOTH old and new states, never updated.
    apply_event(
        &mut oracle,
        &ev(EventKind::Register, 1, 20, 8, ACTION_EXPORT, 10, 0),
    )
    .unwrap();
    let before = oracle.clone();

    let event = if revoke {
        ev(EventKind::Revoke, 1, 10, 7, ACTION_EXPORT, 10, 2)
    } else {
        ev(EventKind::Register, 2, 11, 7, ACTION_EXPORT, 5, 1)
    };
    apply_event(&mut oracle, &event).unwrap();
    let w = build_aasmt_witness(&before, &oracle, &event)
        .expect("diagnostic scenario must build a witness");

    let t0 = aasmt_tree_of(before.agent(&tag_a).unwrap());
    let t1 = aasmt_tree_of(oracle.agent(&tag_a).unwrap());
    let inst = w.instance(t0.root().0, t1.root().0);

    // Host-side sanity (NOT a circuit proof):
    //  (a) B is unchanged between old and new states;
    //  (b) A's outer sibling path in the A+B tree differs from the A-only
    //      control tree at the real A/B divergence level. This proves the
    //      256 sibling cells bound by R6.4-B.1's equality include B's real
    //      non-empty subtree (not a run of empty-tree hashes);
    //  (c) old/new global roots differ, i.e. A genuinely updated.
    let b0 = before.agent(&tag_b).unwrap();
    let b1 = oracle.agent(&tag_b).unwrap();
    assert_eq!(b0.records.len(), b1.records.len(), "B record count changed");
    assert_eq!(b0.aggregate, b1.aggregate, "B aggregate changed");
    assert_eq!(
        b0.aggregate_blinding, b1.aggregate_blinding,
        "B aggregate blinding changed"
    );

    // Control: identical A, but WITHOUT B. Same A events -> same A leaf, so
    // any path difference is exactly B's real subtree contribution.
    let mut only_a = Oracle::new();
    apply_event(
        &mut only_a,
        &ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0),
    )
    .unwrap();
    if revoke {
        apply_event(
            &mut only_a,
            &ev(EventKind::Register, 2, 11, 7, ACTION_EXPORT, 5, 1),
        )
        .unwrap();
    }
    let path_a_only = full_outer_tree_of(&only_a).path_full(&tag_a);
    let changed_levels: Vec<usize> = (0..w.base.outer_path.len())
        .filter(|&i| w.base.outer_path[i].0 != path_a_only[i].0)
        .collect();
    assert!(
        !changed_levels.is_empty(),
        "B's presence must change A's outer sibling path (non-empty subtree)"
    );
    assert!(
        changed_levels.contains(&3),
        "A/B divergence level 3 must be among changed sibling levels: {changed_levels:?}"
    );

    assert_ne!(
        inst[0], inst[1],
        "old/new global root must differ after A update"
    );
    println!(
        "SCENARIO,R6.4-C,two_agents=true,tag_a=7,tag_b=8,revoke={},outer_path_len={},b_records={},ab_sibling_changed_levels={:?},old_root={:?},new_root={:?}",
        revoke,
        w.base.outer_path.len(),
        b0.records.len(),
        changed_levels,
        inst[0],
        inst[1]
    );
    (w, inst)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let k: u32 = args
        .get(1)
        .map(|s| s.parse().expect("K must be u32"))
        .unwrap_or(18);
    let revoke = args
        .get(2)
        .map(|s| s.eq_ignore_ascii_case("revoke"))
        .unwrap_or(false);
    let stop = args.get(3).cloned().unwrap_or_else(|| "all".to_string());
    let label = if revoke { "REVOKE" } else { "REGISTER" };

    println!(
        "DIAG,R6.4-C,k={k},scenario={label},stop_after={stop},pid={}",
        std::process::id()
    );
    let diag = Diag::new();

    diag.stage("metadata", || {
        let m = aasmt_circuit_metadata();
        println!("CIRCUIT,minimum_rows={},blinding_factors={},advice_columns={},fixed_columns={},instance_columns={},selectors={}",
            m.minimum_rows, m.blinding_factors, m.advice_columns, m.fixed_columns,
            m.instance_columns, m.selectors);
        let _ = std::io::stdout().flush();
    });

    let (w, inst) = diag.stage("witness", || scenario(revoke));
    if stop.eq_ignore_ascii_case("witness") {
        return;
    }

    let cache_path = format!(
        "{}/results/r6_3e_params_k{k}.bin",
        env!("CARGO_MANIFEST_DIR")
    );
    let params = diag.stage("params", || {
        if let Ok(f) = File::open(&cache_path) {
            let mut reader = BufReader::new(f);
            if let Ok(p) = Params::<vesta::Affine>::read(&mut reader) {
                println!("PARAMS,cache=hit,path={cache_path}");
                let _ = std::io::stdout().flush();
                return p;
            }
            println!("PARAMS,cache=invalid,regenerating");
        }
        let p = Params::<vesta::Affine>::new(k);
        let mut writer = BufWriter::new(File::create(&cache_path).expect("create params cache"));
        p.write(&mut writer).expect("write params cache");
        println!("PARAMS,cache=miss,path={cache_path}");
        let _ = std::io::stdout().flush();
        p
    });
    if stop.eq_ignore_ascii_case("params") {
        return;
    }

    let shape = diag.stage("shape", || AasmtCircuit { witness: None });
    if stop.eq_ignore_ascii_case("shape") {
        return;
    }

    let vk = diag.stage("keygen_vk", || {
        keygen_vk(&params, &shape).unwrap_or_else(|e| panic!("keygen_vk failed at K={k}: {e:?}"))
    });
    if stop.eq_ignore_ascii_case("keygen_vk") {
        return;
    }

    let pk = diag.stage("keygen_pk", || {
        keygen_pk(&params, vk, &shape)
            .unwrap_or_else(|e| panic!("keygen_pk failed at K={k}: {e:?}"))
    });
    if stop.eq_ignore_ascii_case("keygen_pk") {
        return;
    }

    let inst_refs: Vec<&[F]> = vec![&inst];
    let all: Vec<&[&[F]]> = vec![&inst_refs];
    let proof = diag.stage("create_proof", || {
        let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
        create_proof(
            &params,
            &pk,
            &[AasmtCircuit { witness: Some(w) }],
            &all,
            StdRng::seed_from_u64(20261128),
            &mut transcript,
        )
        .unwrap_or_else(|e| panic!("create_proof failed at K={k}: {e:?}"));
        transcript.finalize()
    });
    if stop.eq_ignore_ascii_case("create_proof") {
        return;
    }

    diag.stage("verify_proof", || {
        let mut reader = Blake2bRead::init(&proof[..]);
        verify_proof(
            &params,
            pk.get_vk(),
            SingleVerifier::new(&params),
            &all,
            &mut reader,
        )
        .unwrap_or_else(|e| panic!("verify_proof failed at K={k}: {e:?}"));
    });
    println!("RESULT,success=true,proof_bytes={}", proof.len());
    let _ = std::io::stdout().flush();
}

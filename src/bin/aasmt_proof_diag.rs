//! R6.5-C diagnostic harness: stage-attributed timing and process memory for
//! the unified multi-Agent AASMT real-proof pipeline. Circuit gates are
//! untouched; this is a measurement entry point only.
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
use r6f_halo2_state_transition::f12::{aasmt_outer_tree_of_v2, apply_event_v2};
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

/// R6.5-C: two-Agent unified-state real-proof scenario. Genesis is a fixed
/// roster of A(tag=7) and B(tag=8), sealed before any grant is issued. All
/// grants and the target transition use the strict V2 API only. Agent A is the
/// update target; B holds one real EXPORT grant and stays unchanged. The
/// witness is built from the authoritative V2 AASMT outer tree, so A's path
/// binds B's real non-empty sibling subtree. No negative-test fixture is used.
fn scenario(revoke: bool) -> (AasmtWitness, Vec<F>) {
    let tag_a = F::from(7u64);
    let tag_b = F::from(8u64);
    let mut oracle = Oracle::new();
    oracle.enroll_agent(tag_a).unwrap();
    oracle.enroll_agent(tag_b).unwrap();
    oracle.seal_genesis().unwrap();
    assert!(oracle.genesis_sealed(), "Genesis must be sealed in R6.5-C");

    // A's old grant(s), strictly after Genesis sealing.
    apply_event_v2(
        &mut oracle,
        &ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0),
    )
    .unwrap();
    if revoke {
        apply_event_v2(
            &mut oracle,
            &ev(EventKind::Register, 2, 11, 7, ACTION_EXPORT, 5, 1),
        )
        .unwrap();
    }
    // B: one legal grant, present in BOTH old and new states, never updated.
    apply_event_v2(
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
    apply_event_v2(&mut oracle, &event).unwrap();
    let after = oracle;

    assert!(before.genesis_sealed(), "before must remain sealed");
    assert!(after.genesis_sealed(), "after must remain sealed");

    let w = build_aasmt_witness(&before, &after, &event)
        .unwrap_or_else(|e| panic!("diagnostic scenario witness failed: {}", e.reason));

    let t0 = aasmt_tree_of(before.agent(&tag_a).unwrap());
    let t1 = aasmt_tree_of(after.agent(&tag_a).unwrap());
    let inst = w.instance(t0.root().0, t1.root().0);

    let (exp_a_before, exp_b_before, exp_a_after, exp_b_after, exp_gv_before, exp_gv_after) =
        if revoke {
            (2u64, 1u64, 3u64, 1u64, 3u64, 4u64)
        } else {
            (1u64, 1u64, 2u64, 1u64, 2u64, 3u64)
        };
    assert_eq!(before.agent(&tag_a).unwrap().version, exp_a_before);
    assert_eq!(before.agent(&tag_b).unwrap().version, exp_b_before);
    assert_eq!(after.agent(&tag_a).unwrap().version, exp_a_after);
    assert_eq!(after.agent(&tag_b).unwrap().version, exp_b_after);
    assert_eq!(before.global_version(), exp_gv_before);
    assert_eq!(after.global_version(), exp_gv_after);
    assert_eq!(w.global_version_old, exp_gv_before);
    assert_eq!(w.global_version_new, exp_gv_after);
    assert_eq!(inst[3], F::from(exp_gv_before));
    assert_eq!(inst[4], F::from(exp_gv_after));

    // B is unchanged between old and new states: records, aggregate,
    // aggregate blinding and local version.
    let b0 = before.agent(&tag_b).unwrap();
    let b1 = after.agent(&tag_b).unwrap();
    assert_eq!(b0.records, b1.records, "B records changed");
    assert_eq!(b0.aggregate, b1.aggregate, "B aggregate changed");
    assert_eq!(
        b0.aggregate_blinding, b1.aggregate_blinding,
        "B aggregate blinding changed"
    );
    assert_eq!(b0.version, b1.version, "B local version changed");

    // The witness builder must publish the same old/new global roots as the
    // authoritative V2 host rebuild. Public instances [3]/[4] carry GV.
    assert_eq!(inst[0], aasmt_outer_tree_of_v2(&before).root());
    assert_eq!(inst[1], aasmt_outer_tree_of_v2(&after).root());
    assert_ne!(
        inst[0], inst[1],
        "old/new global root must differ after A update"
    );

    // A-only control uses the same sealed strict-V2 flow. Same A events
    // without B give the same A leaf; any path difference is exactly B's
    // real subtree contribution.
    let mut only_a = Oracle::new();
    only_a.enroll_agent(tag_a).unwrap();
    only_a.seal_genesis().unwrap();
    apply_event_v2(
        &mut only_a,
        &ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0),
    )
    .unwrap();
    if revoke {
        apply_event_v2(
            &mut only_a,
            &ev(EventKind::Register, 2, 11, 7, ACTION_EXPORT, 5, 1),
        )
        .unwrap();
    }
    let path_a_only = aasmt_outer_tree_of_v2(&only_a).path_full(&tag_a);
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

    println!(
        "SCENARIO,R6.5-C,two_agents=true,tag_a=7,tag_b=8,revoke={},genesis_sealed_before=true,genesis_sealed_after=true,outer_path_len={},a_v_before={},b_v_before={},a_v_after={},b_v_after={},gv_old={},gv_new={},ab_divergence_level=3,b_sibling_changed_levels={:?},b_records={},old_root={:?},new_root={:?}",
        revoke,
        w.base.outer_path.len(),
        exp_a_before,
        exp_b_before,
        exp_a_after,
        exp_b_after,
        exp_gv_before,
        exp_gv_after,
        changed_levels,
        b0.records.len(),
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
        "DIAG,R6.5-C,k={k},scenario={label},stop_after={stop},pid={}",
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

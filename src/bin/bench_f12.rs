//! R6-F1.2 Stage C: post-fix proof-cost benchmark (release build).
//!
//!   cargo run --release --bin bench_f12 -- smoke    # single smoke sample
//!   cargo run --release --bin bench_f12 -- full     # formal measurement
//!
//! Reports SEPARATELY (never conflated):
//!   - Halo2 circuit proving cost (keygen once / prove / verify / proof bytes)
//!   - witness + path construction cost (host side)
//!   - state::rebuild() full reconstruction cost (host side)
//!
//! Fixed circuit depth = 4 (16 slots). We do NOT claim 256-slot coverage.
//! Fixed circuit structure => proof size / gate structure is expected to be
//! roughly independent of N, but host-side witness/rebuild cost may grow.

use std::time::{Instant, SystemTime, UNIX_EPOCH};

use halo2_proofs::{
    plonk::{create_proof, keygen_pk, keygen_vk, verify_proof, ProvingKey, SingleVerifier},
    poly::commitment::Params,
    transcript::{Blake2bRead, Blake2bWrite},
};
use pasta_curves::{pallas::Base as F, vesta};
use rand::{rngs::StdRng, SeedableRng};

use r6f_halo2_state_transition::f12::{build_witness_for_step, check_incremental_vs_rebuild};
use r6f_halo2_state_transition::full_circuit::FullCircuit;
use r6f_halo2_state_transition::model::{
    reg_event, revoke_event, EventKind, Oracle, ACTION_EXPORT,
};
use r6f_halo2_state_transition::state::rebuild;

const K: u32 = 14;
const TAG: u64 = 7;

/// Build an Oracle with `n_active` active EXPORT grants (id 1..=n_active), all
/// budget 5 (sum <= 100 up to 16 grants). Host-side initialization only.
fn oracle_with(n_active: usize) -> Oracle {
    let mut o = Oracle::new();
    for i in 1..=n_active {
        let e = reg_event(
            i as u64,
            10 + (i as u64 % 3),
            TAG,
            ACTION_EXPORT,
            5,
            (i - 1) as u64,
        );
        o.register(&e, e.digest()).expect("seed register");
    }
    o
}

/// One measurement sample. `op` = "REGISTER"/"REVOKE".
/// REGISTER n: state has n-1 active, add n-th (post-count n).
/// REVOKE n: state has n active, revoke one (pre-count n).
fn sample(
    op: &str,
    n: usize,
    seed: u64,
    params: &Params<vesta::Affine>,
    pk: &ProvingKey<vesta::Affine>,
) -> String {
    let (before, event) = if op == "REGISTER" {
        let o = oracle_with(n - 1);
        let e = reg_event(
            n as u64,
            10 + (n as u64 % 3),
            TAG,
            ACTION_EXPORT,
            5,
            (n - 1) as u64,
        );
        (o, e)
    } else {
        let o = oracle_with(n);
        let e = revoke_event(1u64, 10 + (1u64 % 3), TAG, ACTION_EXPORT, 5, n as u64);
        (o, e)
    };

    // Apply the event exactly once: the post-state gets its own persisted
    // aggregate blinding, which the witness must carry as r_q_new.
    let mut after = before.clone();
    match event.kind {
        EventKind::Register => {
            after.register(&event, event.digest()).unwrap();
        }
        EventKind::Revoke => {
            let old = before
                .agent(&F::from(TAG))
                .unwrap()
                .records
                .iter()
                .find(|r| r.id == event.id)
                .unwrap()
                .commitment();
            after.revoke(&event, event.digest(), old).unwrap();
        }
    }

    // witness + path construction (host side) time
    let tw = Instant::now();
    let w = build_witness_for_step(&before, &after, &event);
    let witness_ms = tw.elapsed().as_millis();

    // state::rebuild() full reconstruction (host side) time
    let trb = Instant::now();
    let _rb = rebuild(&after);
    let rebuild_ms = trb.elapsed().as_millis();

    let cc = check_incremental_vs_rebuild(&before, &after, &w, F::from(TAG));
    assert!(cc.all_ok(), "{} n={} consistency: {:?}", op, n, cc);

    let instance = w.instance();
    let inst_refs: Vec<&[F]> = vec![&instance];
    let all: Vec<&[&[F]]> = vec![&inst_refs];

    let tp = Instant::now();
    let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
    create_proof(
        params,
        pk,
        &[FullCircuit {
            witness: Some(w.clone()),
        }],
        &all,
        StdRng::seed_from_u64(seed),
        &mut transcript,
    )
    .expect("create_proof");
    let proof = transcript.finalize();
    let prove_ms = tp.elapsed().as_millis();

    let tv = Instant::now();
    let mut reader = Blake2bRead::init(&proof[..]);
    verify_proof(
        params,
        pk.get_vk(),
        SingleVerifier::new(params),
        &all,
        &mut reader,
    )
    .expect("verify_proof");
    let verify_ms = tv.elapsed().as_millis();

    format!(
        "{},{},{},{},{},{},{},{},{},{}",
        op,
        n,
        seed,
        witness_ms,
        rebuild_ms,
        prove_ms,
        verify_ms,
        proof.len(),
        K,
        1u64 << K
    )
}

/// Parse pinned VK Debug for accurate post-fix structure counts.
fn pinned_metadata(pk: &ProvingKey<vesta::Affine>) -> String {
    let dbg = format!("{:?}", pk.get_vk().pinned());
    let g = |key: &str| -> String {
        dbg.find(key)
            .and_then(|i| {
                let rest = &dbg[i + key.len()..];
                let rest = rest.trim_start();
                let end = rest
                    .find(|c: char| !c.is_ascii_digit())
                    .unwrap_or(rest.len());
                Some(rest[..end].to_string())
            })
            .unwrap_or_else(|| "NA".to_string())
    };
    format!(
        "num_fixed_columns={},num_advice_columns={},num_instance_columns={},num_selectors={}",
        g("num_fixed_columns:"),
        g("num_advice_columns:"),
        g("num_instance_columns:"),
        g("num_selectors:")
    )
}

fn main() {
    let mode = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "smoke".to_string());
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();
    println!(
        "# F1.2 benchmark mode={} unix_ts={} K={} domain={}",
        mode,
        now,
        K,
        1u64 << K
    );
    println!("op,n,seed,witness_ms,rebuild_ms,prove_ms,verify_ms,proof_bytes,K,domain_size");

    // keygen ONCE (structure fixed), reported separately
    let t0 = Instant::now();
    let params = Params::<vesta::Affine>::new(K);
    let vk = keygen_vk(&params, &FullCircuit { witness: None }).expect("keygen_vk");
    let pk = keygen_pk(&params, vk, &FullCircuit { witness: None }).expect("keygen_pk");
    let keygen_ms = t0.elapsed().as_millis();
    let meta = pinned_metadata(&pk);

    if mode == "smoke" {
        let s = sample("REGISTER", 2, 20261130, &params, &pk);
        println!("{}", s);
        println!(
            "# SMOKE_OK keygen_ms={} {} (one keygen + 1 prove/verify)",
            keygen_ms, meta
        );
        return;
    }

    let register_ns: Vec<usize> = vec![2, 4, 8, 12, 16];
    let revoke_ns: Vec<usize> = vec![1, 4, 8, 12, 16];
    let seeds: Vec<u64> = vec![20261130, 20261131, 20261132];

    let mut count = 0usize;
    for n in &register_ns {
        for seed in &seeds {
            let s = sample("REGISTER", *n, *seed, &params, &pk);
            println!("{}", s);
            count += 1;
        }
    }
    for n in &revoke_ns {
        for seed in &seeds {
            let s = sample("REVOKE", *n, *seed, &params, &pk);
            println!("{}", s);
            count += 1;
        }
    }

    println!(
        "# KEYGEN_ONCE keygen_ms={} K={} domain={} {}",
        keygen_ms,
        K,
        1u64 << K,
        meta
    );
    println!("# TOTAL_SAMPLES={} RESULT=PASS", count);
}

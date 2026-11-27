//! R6-F1.2 Stage B: real create_proof/verify_proof chain + Stage A sequence CSV.
//!
//! Run in release: cargo run --release --bin f12_chain
//!
//! This does NOT claim a recursive SNARK. Each step is an independent single
//! transition proof; the chain is linked only through public inputs, which are
//! checked here (root / C_Q / version linkage). Genesis is a host-side init.

use std::time::Instant;

use halo2_proofs::{
    plonk::{create_proof, keygen_pk, keygen_vk, verify_proof, SingleVerifier},
    poly::commitment::Params,
    transcript::{Blake2bRead, Blake2bWrite},
};
use pasta_curves::{pallas::Base as F, vesta};
use rand::{rngs::StdRng, SeedableRng};

use r6f_halo2_state_transition::f12::{build_f12_sequence, sequence_csv_row, SEQUENCE_CSV_HEADER};
use r6f_halo2_state_transition::full_circuit::FullCircuit;

const K: u32 = 14;

fn main() {
    // ---- Stage A: emit sequence CSV ------------------------------------
    let seq = build_f12_sequence();
    println!("=== F1.2 SEQUENCE (21 accepted transitions, tag=7, 3 issuers) ===");
    println!("{}", SEQUENCE_CSV_HEADER);
    for s in &seq {
        println!("{}", sequence_csv_row(s));
    }
    let all_consistent = seq.iter().all(|s| s.consistency.all_ok());
    let all_agg = seq
        .iter()
        .all(|s| s.aggregate_matches_recompute && s.policy_holds);
    println!(
        "SEQUENCE_SUMMARY steps={} all_consistency_ok={} all_policy_agg_ok={}",
        seq.len(),
        all_consistent,
        all_agg
    );
    assert!(all_consistent && all_agg, "Stage A correctness must hold");

    // ---- Stage B: real proof chain (4 steps: REGISTER/REVOKE mix) -------
    let chain: Vec<_> = seq.iter().skip(1).take(4).collect();
    println!(
        "\n=== F1.2 REAL PROOF CHAIN ({} steps, one keygen) ===",
        chain.len()
    );

    let t0 = Instant::now();
    let params = Params::<vesta::Affine>::new(K);
    let shape = FullCircuit { witness: None };
    let vk = keygen_vk(&params, &shape).expect("keygen_vk");
    let pk = keygen_pk(&params, vk, &shape).expect("keygen_pk");
    let keygen_ms = t0.elapsed().as_millis();
    println!(
        "KEYGEN_K={} domain={} keygen_ms={}",
        K,
        1u64 << K,
        keygen_ms
    );

    let mut prev: Option<(String, String, u64)> = None; // (new_root_hex, new_cq_hex, version_new)
    fn hx(v: F) -> String {
        use ff::PrimeField;
        let r = v.to_repr();
        let mut s = String::from("0x");
        for b in r.as_ref().iter().rev() {
            s.push_str(&format!("{:02x}", b));
        }
        s
    }

    let mut proofs_ok = 0usize;
    for (i, s) in chain.iter().enumerate() {
        let w = &s.witness;
        let instance = w.instance();
        let inst_refs: Vec<&[F]> = vec![&instance];
        let all: Vec<&[&[F]]> = vec![&inst_refs];

        // public-input linkage with previous step
        if let Some((pr, pcq, pv)) = &prev {
            assert_eq!(
                hx(w.global_root_old()),
                *pr,
                "chain step {}: old root must equal previous new root",
                s.step
            );
            assert_eq!(
                hx(w.c_q_old()),
                *pcq,
                "chain step {}: old C_Q must equal previous new C_Q",
                s.step
            );
            assert_eq!(
                w.version_old,
                *pv,
                "chain step {}: version_old must equal previous version_new",
                s.step
            );
            println!(
                "LINK step {} OK: old_root==prev_new_root, old_C_Q==prev_new_C_Q, version {}(old)=={}(prev_new) -> {}",
                s.step, w.version_old, pv, w.version_new
            );
        }

        let tp = Instant::now();
        let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
        create_proof(
            &params,
            &pk,
            &[FullCircuit {
                witness: Some(w.clone()),
            }],
            &all,
            StdRng::seed_from_u64(20261130 + i as u64),
            &mut transcript,
        )
        .expect("create_proof");
        let proof = transcript.finalize();
        let prove_ms = tp.elapsed().as_millis();

        let tv = Instant::now();
        let strategy = SingleVerifier::new(&params);
        let mut reader = Blake2bRead::init(&proof[..]);
        verify_proof(&params, pk.get_vk(), strategy, &all, &mut reader)
            .expect("verify_proof must succeed");
        let verify_ms = tv.elapsed().as_millis();
        proofs_ok += 1;

        println!(
            "PROOF step={} kind={} id={} version={}->{} proof_bytes={} prove_ms={} verify_ms={} VERIFY_OK",
            s.step, s.kind, s.id, s.version_old, s.version_new, proof.len(), prove_ms, verify_ms
        );

        prev = Some((hx(w.global_root_new()), hx(w.c_q_new()), w.version_new));
    }

    // ---- REVOKE real proof explicitly (F1.1 regression parity) ----------
    let revoke_step = seq.iter().find(|s| s.kind == 2).expect("a revoke exists");
    let w = &revoke_step.witness;
    let instance = w.instance();
    let inst_refs: Vec<&[F]> = vec![&instance];
    let all: Vec<&[&[F]]> = vec![&inst_refs];
    let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
    create_proof(
        &params,
        &pk,
        &[FullCircuit {
            witness: Some(w.clone()),
        }],
        &all,
        StdRng::seed_from_u64(20261130),
        &mut transcript,
    )
    .expect("revoke create_proof");
    let proof = transcript.finalize();
    let mut reader = Blake2bRead::init(&proof[..]);
    verify_proof(
        &params,
        pk.get_vk(),
        SingleVerifier::new(&params),
        &all,
        &mut reader,
    )
    .expect("revoke verify_proof");
    println!(
        "REVOKE_STANDALONE step={} proof_bytes={} VERIFY_OK",
        revoke_step.step,
        proof.len()
    );

    println!(
        "CHAIN_SUMMARY steps={} proofs_verified={} keygen_ms={} RESULT={}",
        chain.len(),
        proofs_ok,
        keygen_ms,
        if proofs_ok == chain.len() {
            "PASS"
        } else {
            "FAIL"
        }
    );
    assert_eq!(proofs_ok, chain.len());
}

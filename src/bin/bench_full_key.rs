//! R6.1-B: real Halo2 proof roundtrip and cost measurement for FullKeyCircuit.
//!
//! Run in release mode:
//!   cargo run --release --bin bench_full_key
//!
//! Output: results/full_key_proof_cost.csv

use std::fs;
use std::time::Instant;

use halo2_proofs::{
    plonk::{create_proof, keygen_pk, keygen_vk, verify_proof, SingleVerifier},
    poly::commitment::Params,
    transcript::{Blake2bRead, Blake2bWrite},
};
use pasta_curves::{pallas::Base as F, vesta};
use rand::{rngs::StdRng, SeedableRng};

use r6f_halo2_state_transition::f12::{apply_event, build_full_key_witness_for_step};
use r6f_halo2_state_transition::field::field_to_hex;
use r6f_halo2_state_transition::full_key_circuit::{FullKeyCircuit, FullKeyWitness};
use r6f_halo2_state_transition::model::{reg_event, revoke_event, Oracle, ACTION_EXPORT};

/// Minimal K verified by MockProver: K=16 fails with NotEnoughRowsAvailable,
/// K=17 succeeds. No silent fallback to a shallower path is used.
const K: u32 = 17;
const KEY_DEPTH: usize = 256;

fn fix_blinding(o: &mut Oracle, tag: F, value: u64) {
    let key = field_to_hex(&tag);
    o.agents.get_mut(&key).unwrap().aggregate_blinding = F::from(value);
}

fn register_witness() -> FullKeyWitness {
    let mut o0 = Oracle::new();
    let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 5, 0);
    o0.register(&e1, e1.digest()).unwrap();
    fix_blinding(&mut o0, F::from(7u64), 111);
    let epoch = o0.agent(&F::from(7u64)).unwrap().version;
    let e2 = reg_event(2, 11, 7, ACTION_EXPORT, 5, epoch);
    let before = o0.clone();
    apply_event(&mut o0, &e2);
    fix_blinding(&mut o0, F::from(7u64), 222);
    build_full_key_witness_for_step(&before, &o0, &e2)
}

fn revoke_witness() -> FullKeyWitness {
    let mut o0 = Oracle::new();
    let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 5, 0);
    o0.register(&e1, e1.digest()).unwrap();
    fix_blinding(&mut o0, F::from(7u64), 111);
    let rev = revoke_event(1, 10, 7, ACTION_EXPORT, 5, 1);
    let before = o0.clone();
    apply_event(&mut o0, &rev);
    fix_blinding(&mut o0, F::from(7u64), 222);
    build_full_key_witness_for_step(&before, &o0, &rev)
}

fn measure_proof(
    name: &str,
    params: &Params<vesta::Affine>,
    pk: &halo2_proofs::plonk::ProvingKey<vesta::Affine>,
    witness: FullKeyWitness,
    seed: u64,
) -> (usize, u128, u128) {
    let instance = witness.instance();
    let circuit = FullKeyCircuit {
        witness: Some(witness),
    };
    let inst_refs: Vec<&[F]> = vec![&instance];
    let all: Vec<&[&[F]]> = vec![&inst_refs];

    let t0 = Instant::now();
    let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
    create_proof(
        params,
        pk,
        &[circuit],
        &all,
        StdRng::seed_from_u64(seed),
        &mut transcript,
    )
    .expect("create_proof");
    let proof = transcript.finalize();
    let prove_ms = t0.elapsed().as_millis();
    assert!(!proof.is_empty(), "proof must not be empty");

    let t1 = Instant::now();
    let strategy = SingleVerifier::new(params);
    let mut reader = Blake2bRead::init(&proof[..]);
    verify_proof(params, pk.get_vk(), strategy, &all, &mut reader).expect("verify_proof");
    let verify_ms = t1.elapsed().as_millis();

    println!(
        "{name}: proof={} bytes, prove={prove_ms}ms, verify={verify_ms}ms",
        proof.len()
    );
    (proof.len(), prove_ms, verify_ms)
}

fn main() {
    let t0 = Instant::now();
    let params = Params::<vesta::Affine>::new(K);
    let shape = FullKeyCircuit { witness: None };
    let vk = keygen_vk(&params, &shape).expect("keygen_vk");
    let pk = keygen_pk(&params, vk, &shape).expect("keygen_pk");
    let keygen_ms = t0.elapsed().as_millis();
    println!("FullKeyCircuit K={K} keygen={keygen_ms}ms");

    let (reg_bytes, reg_prove, reg_verify) =
        measure_proof("REGISTER", &params, &pk, register_witness(), 20261127);
    let (rev_bytes, rev_prove, rev_verify) =
        measure_proof("REVOKE", &params, &pk, revoke_witness(), 20261128);

    let csv = format!(
        "scenario,path_depth,k,keygen_ms,prove_ms,verify_ms,proof_bytes\n\
         REGISTER,{KEY_DEPTH},{K},{keygen_ms},{reg_prove},{reg_verify},{reg_bytes}\n\
         REVOKE,{KEY_DEPTH},{K},{keygen_ms},{rev_prove},{rev_verify},{rev_bytes}\n"
    );
    fs::write("results/full_key_proof_cost.csv", csv).expect("write cost csv");
    println!("wrote results/full_key_proof_cost.csv");
}

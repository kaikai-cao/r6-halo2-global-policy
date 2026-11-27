//! Stage E benchmark: constraint count, proof size, keygen/prove/verify timings.
//! Single-step circuit, depth 4 (16 slots). Release build expected.
use ff::Field;
use halo2_proofs::{
    dev::MockProver,
    plonk::{create_proof, keygen_pk, keygen_vk, verify_proof, SingleVerifier},
    poly::commitment::Params,
    transcript::{Blake2bRead, Blake2bWrite},
};
use pasta_curves::{pallas::Base as F, vesta};
use r6f_halo2_state_transition::full_circuit::{FullCircuit, FullWitness};
use r6f_halo2_state_transition::model::{reg_event, Oracle, ACTION_EXPORT};
use r6f_halo2_state_transition::smt::{agent_leaf as outer_agent_leaf, SparseMerkleTree};
use r6f_halo2_state_transition::state::{INNER_DEPTH, OUTER_DEPTH};
use rand::{rngs::StdRng, SeedableRng};
use std::time::Instant;

fn witness() -> FullWitness {
    let mut o = Oracle::new();
    let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
    o.register(&e1, e1.digest()).unwrap();
    let tag = F::from(7u64);
    let st0 = o.agent(&tag).unwrap();
    let mut inner0 = SparseMerkleTree::new(INNER_DEPTH);
    for r in &st0.records {
        inner0.set(inner0.index_of(&r.id), r.commitment());
    }
    let id2 = F::from(2u64);
    let inner_path = inner0.path(inner0.index_of(&id2));
    let c_q0 = o.commitment_of(tag);
    let mut outer0 = SparseMerkleTree::new(OUTER_DEPTH);
    outer0.set(outer0.index_of(&tag), outer_agent_leaf(inner0.root(), c_q0));
    let outer_path = outer0.path(outer0.index_of(&tag));
    let e2 = reg_event(2, 11, 7, ACTION_EXPORT, 30, 1);
    let mut o1 = o.clone();
    o1.register(&e2, e2.digest()).unwrap();
    let st1 = o1.agent(&tag).unwrap();
    FullWitness {
        kind: 1,
        id: id2,
        issuer: F::from(11u64),
        tag,
        action: ACTION_EXPORT,
        budget: 30,
        epoch: 1,
        c_e_old: st0.aggregate.c_e,
        c_d_old: st0.aggregate.c_d,
        c_r_old: st0.aggregate.c_r,
        b_old: st0.aggregate.b,
        c_e_new: st1.aggregate.c_e,
        c_d_new: st1.aggregate.c_d,
        c_r_new: st1.aggregate.c_r,
        b_new: st1.aggregate.b,
        version_old: st0.version,
        version_new: st1.version,
        r_q_old: st0.aggregate_blinding,
        r_q_new: st1.aggregate_blinding,
        record_epoch_old: 0,
        record_epoch_new: st1.version,
        inner_path,
        outer_path,
        old_leaf_override: None,
    }
}

fn main() {
    const K: u32 = 14;
    let w = witness();
    let instance = w.instance();

    // MockProver sanity + constraint/row estimate from minimum degree
    let prover = MockProver::run(
        K,
        &FullCircuit {
            witness: Some(w.clone()),
        },
        vec![instance.clone()],
    )
    .expect("run");
    prover.verify().expect("mock prover must pass");

    let t0 = Instant::now();
    let params = Params::<vesta::Affine>::new(K);
    let shape = FullCircuit { witness: None };
    let vk = keygen_vk(&params, &shape).expect("vk");
    let pk = keygen_pk(&params, vk, &shape).expect("pk");
    let keygen_ms = t0.elapsed().as_millis();

    // Count gate polynomials from the pinned verifying key's Debug representation.
    let pinned_dbg = format!("{:?}", pk.get_vk().pinned());
    // Parse the `gates: [ ... ]` slice; top-level comma-separated items = gate polynomials.
    let gate_polynomials = {
        let start = pinned_dbg.find("gates: [").map(|i| i + "gates: [".len());
        match start {
            Some(st) => {
                let bytes = pinned_dbg.as_bytes();
                let mut depth = 1i32;
                let mut count = 0usize;
                let mut i = st;
                while i < bytes.len() && depth > 0 {
                    match bytes[i] {
                        b'[' | b'(' | b'{' => depth += 1,
                        b']' | b')' | b'}' => depth -= 1,
                        b',' if depth == 1 => count += 1,
                        _ => {}
                    }
                    i += 1;
                }
                if count > 0 {
                    count + 1
                } else {
                    0
                }
            }
            None => 0,
        }
    };

    let inst_refs: Vec<&[F]> = vec![&instance];
    let all: Vec<&[&[F]]> = vec![&inst_refs];
    let t1 = Instant::now();
    let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
    create_proof(
        &params,
        &pk,
        &[FullCircuit { witness: Some(w) }],
        &all,
        StdRng::seed_from_u64(20261127),
        &mut transcript,
    )
    .expect("create_proof");
    let proof = transcript.finalize();
    let prove_ms = t1.elapsed().as_millis();

    let t2 = Instant::now();
    let strategy = SingleVerifier::new(&params);
    let mut reader = Blake2bRead::init(&proof[..]);
    verify_proof(&params, pk.get_vk(), strategy, &all, &mut reader).expect("verify");
    let verify_ms = t2.elapsed().as_millis();

    println!("N=1,K={},domain_size={},gate_polynomials={},keygen_ms={},prove_ms={},verify_ms={},proof_bytes={},instance_len={}",
        K, 1u64<<K, gate_polynomials, keygen_ms, prove_ms, verify_ms, proof.len(), instance.len());
}

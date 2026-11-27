//! Stage A: compatibility baseline.
//!
//! (1) compiled minimum Poseidon Chip example,
//! (2) minimum MockProver example,
//! (3) one real create_proof / verify_proof round trip.
//! Acceptance: in-circuit Poseidon equals off-circuit helper; MockProver passes;
//! a real proof verifies under the correct instance and fails under a tampered one.

use ff::Field;
use halo2_gadgets::poseidon::{
    primitives::{ConstantLength, P128Pow5T3},
    Hash, Pow5Chip, Pow5Config,
};
use halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    dev::MockProver,
    plonk::{
        Advice, Circuit, Column, ConstraintSystem, Error, Instance,
    },
};
use pasta_curves::pallas::Base as F;

use crate::field::{d_node, poseidon};

#[derive(Clone, Debug)]
struct PoseidonConfig {
    poseidon: Pow5Config<F, 3, 2>,
    input: Column<Advice>,
    instance: Column<Instance>,
}

#[derive(Clone, Debug, Default)]
struct PoseidonCircuit {
    /// private witness inputs; public output = node_hash(a,b)
    inputs: [Value<F>; 2],
}

impl Circuit<F> for PoseidonCircuit {
    type Config = PoseidonConfig;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self::default()
    }

    fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
        let state = [meta.advice_column(), meta.advice_column(), meta.advice_column()];
        let input = meta.advice_column();
        let rc_a = [meta.fixed_column(), meta.fixed_column(), meta.fixed_column()];
        let rc_b = [meta.fixed_column(), meta.fixed_column(), meta.fixed_column()];
        let instance = meta.instance_column();
        meta.enable_constant(rc_b[0]);
        meta.enable_equality(instance);
        meta.enable_equality(input);
        for col in state {
            meta.enable_equality(col);
        }
        let poseidon = Pow5Chip::configure::<P128Pow5T3>(
            meta, state, input, rc_a, rc_b,
        );
        PoseidonConfig { poseidon, input, instance }
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<F>,
    ) -> Result<(), Error> {
        let chip = Pow5Chip::construct(config.poseidon.clone());
        let hasher = Hash::<_, _, P128Pow5T3, ConstantLength<3>, 3, 2>::init(
            chip,
            layouter.namespace(|| "init"),
        )?;
        let words = layouter.assign_region(
            || "assign words",
            |mut region| {
                let d = region.assign_advice_from_instance(
                    || "D_NODE",
                    config.instance,
                    1,
                    config.input,
                    0,
                )?;
                let a = region.assign_advice(
                    || "a",
                    config.input,
                    1,
                    || self.inputs[0],
                )?;
                let b = region.assign_advice(
                    || "b",
                    config.input,
                    2,
                    || self.inputs[1],
                )?;
                Ok([d, a, b])
            },
        )?;
        let out = hasher.hash(layouter.namespace(|| "hash"), words)?;
        layouter.constrain_instance(out.cell(), config.instance, 0)
    }
}

fn make_circuit(a: F, b: F) -> PoseidonCircuit {
    PoseidonCircuit {
        inputs: [Value::known(a), Value::known(b)],
    }
}

#[test]
fn stage_a_poseidon_chip_and_mock_prover() {
    let a = F::from(11u64);
    let b = F::from(23u64);
    let expected = poseidon::<3>([d_node(), a, b]);
    let circuit = make_circuit(a, b);
    // instance[0] = expected output, instance[1] = D_NODE tag.
    let instance = vec![vec![expected, d_node()]];
    let prover = MockProver::run(10, &circuit, instance).expect("MockProver::run");
    prover.verify().expect("MockProver must pass for a valid Poseidon witness");

    // A tampered public output must fail MockProver.
    let bad_instance = vec![vec![expected + F::ONE, d_node()]];
    let bad = MockProver::run(10, &circuit, bad_instance).expect("MockProver::run");
    assert!(bad.verify().is_err(), "tampered output must fail the circuit");
}

#[test]
fn stage_a_real_proof_roundtrip() {
    use halo2_proofs::{
        plonk::{create_proof, keygen_pk, keygen_vk, verify_proof, SingleVerifier},
        poly::commitment::Params,
        transcript::{Blake2bRead, Blake2bWrite},
    };
    use pasta_curves::vesta;
    use rand::{rngs::StdRng, SeedableRng};

    const K: u32 = 10;
    let a = F::from(11u64);
    let b = F::from(23u64);
    let expected = poseidon::<3>([d_node(), a, b]);
    let instance = vec![vec![expected, d_node()]];

    let params = Params::<vesta::Affine>::new(K);
    let shape = PoseidonCircuit::default(); // without_witnesses => keygen shape
    let vk = keygen_vk(&params, &shape).expect("keygen_vk");
    let pk = keygen_pk(&params, vk, &shape).expect("keygen_pk");

    let circuit = make_circuit(a, b);
    let instance_refs: Vec<&[F]> = instance.iter().map(|v| &v[..]).collect();
    let all_instances: Vec<&[&[F]]> = vec![&instance_refs];

    let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
    create_proof(
        &params,
        &pk,
        &[circuit],
        &all_instances,
        StdRng::seed_from_u64(20261127),
        &mut transcript,
    )
    .expect("create_proof");
    let proof = transcript.finalize();
    assert!(!proof.is_empty());

    // verify with correct instance
    let strategy = SingleVerifier::new(&params);
    let mut reader = Blake2bRead::init(&proof[..]);
    assert!(
        verify_proof(&params, &pk.get_vk(), strategy, &all_instances, &mut reader)
            .is_ok(),
        "valid proof must verify"
    );

    // verify with tampered instance must fail
    let bad_instance = vec![vec![expected + F::ONE, d_node()]];
    let bad_refs: Vec<&[F]> = bad_instance.iter().map(|v| &v[..]).collect();
    let bad_all: Vec<&[&[F]]> = vec![&bad_refs];
    let strategy = SingleVerifier::new(&params);
    let mut reader = Blake2bRead::init(&proof[..]);
    assert!(
        verify_proof(&params, &pk.get_vk(), strategy, &bad_all, &mut reader).is_err(),
        "proof must not verify under tampered instance"
    );
}

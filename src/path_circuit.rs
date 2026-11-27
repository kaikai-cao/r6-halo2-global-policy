//! Stage D2 building block: in-circuit Poseidon Merkle path folding gadget.
//!
//! For one leaf value and a depth-D sibling path with direction bits, the gadget
//! constrains the reconstructed root to equal a supplied (public or chained)
//! root. It is tested here against the off-circuit `smt::SparseMerkleTree::fold_path`
//! to prove the in-circuit node_hash/select semantics match the Oracle exactly.
//!
//! Direction convention matches smt.rs `path()` (bottom-up, root-side consumed last):
//!   bit=true  -> leaf is the RIGHT child => node = H(sibling, current)
//!   bit=false -> leaf is the LEFT  child => node = H(current, sibling)

use ff::Field;
use halo2_gadgets::poseidon::{
    primitives::{ConstantLength, P128Pow5T3},
    Hash, Pow5Chip, Pow5Config,
};
use halo2_proofs::{
    circuit::{AssignedCell, Layouter, SimpleFloorPlanner, Value},
    dev::MockProver,
    plonk::{
        Advice, Circuit, Column, ConstraintSystem, Constraints, Error, Expression, Instance,
        Selector,
    },
    poly::Rotation,
};
use pasta_curves::pallas::Base as F;

use crate::field::{d_node, poseidon};
use crate::smt::SparseMerkleTree;

pub const DEPTH: usize = 4;

fn node_hash(left: F, right: F) -> F {
    poseidon::<3>([d_node(), left, right])
}

#[derive(Clone, Debug)]
pub struct PathConfig {
    poseidon: Pow5Config<F, 3, 2>,
    cur: Column<Advice>,
    sib: Column<Advice>,
    bit: Column<Advice>,
    left: Column<Advice>,
    right: Column<Advice>,
    out: Column<Advice>,
    w0: Column<Advice>,
    w1: Column<Advice>,
    w2: Column<Advice>,
    instance: Column<Instance>,
    q_select: Selector,
    q_bit: Selector,
    q_node: Selector,
}

#[derive(Clone)]
pub struct PathCircuit {
    pub leaf: F,
    pub path: Vec<(F, bool)>,     // (sibling, leaf_is_right)
    pub expected_root: Option<F>, // if Some, bind to instance; if None, bind to public via instance anyway
}

// F1.4.1-R2: leaf and sibling path are private witness data. Keep only the
// path length and whether an expected root is bound.
impl std::fmt::Debug for PathCircuit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PathCircuit")
            .field("leaf", &crate::model::REDACTED)
            .field("path_len", &self.path.len())
            .field("expected_root_is_some", &self.expected_root.is_some())
            .finish()
    }
}

impl Circuit<F> for PathCircuit {
    type Config = PathConfig;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self {
            leaf: F::ZERO,
            path: vec![(F::ZERO, false); DEPTH],
            expected_root: None,
        }
    }

    fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
        let cur = meta.advice_column();
        let sib = meta.advice_column();
        let bit = meta.advice_column();
        let left = meta.advice_column();
        let right = meta.advice_column();
        let out = meta.advice_column();
        let w0 = meta.advice_column();
        let w1 = meta.advice_column();
        let w2 = meta.advice_column();
        let instance = meta.instance_column();
        let q_select = meta.selector();
        let q_bit = meta.selector();
        let q_node = meta.selector();

        meta.enable_equality(instance);
        for c in [cur, sib, bit, left, right, out, w0, w1, w2] {
            meta.enable_equality(c);
        }

        // bit ∈ {0,1}
        meta.create_gate("bit boolean", |meta| {
            let q = meta.query_selector(q_bit);
            let b = meta.query_advice(bit, Rotation::cur());
            Constraints::with_selector(q, vec![b.clone() * (Expression::Constant(F::ONE) - b)])
        });

        // left = cur*(1-bit) + sib*bit ; right = sib*(1-bit) + cur*bit
        meta.create_gate("child select", |meta| {
            let q = meta.query_selector(q_select);
            let one = Expression::Constant(F::ONE);
            let c = meta.query_advice(cur, Rotation::cur());
            let s = meta.query_advice(sib, Rotation::cur());
            let b = meta.query_advice(bit, Rotation::cur());
            let l = meta.query_advice(left, Rotation::cur());
            let r = meta.query_advice(right, Rotation::cur());
            Constraints::with_selector(
                q,
                vec![
                    l - (c.clone() * (one.clone() - b.clone()) + s.clone() * b.clone()),
                    r - (s * (one - b.clone()) + c * b),
                ],
            )
        });

        // node must be Poseidon(D_NODE, left, right): enforced by hasher output equality
        // to `out` plus the D_NODE word constraint below.
        meta.create_gate("domain tag D_NODE", |meta| {
            let q = meta.query_selector(q_node);
            let w0 = meta.query_advice(w0, Rotation::cur());
            Constraints::with_selector(q, vec![w0 - Expression::Constant(d_node())])
        });

        let state = [
            meta.advice_column(),
            meta.advice_column(),
            meta.advice_column(),
        ];
        let input = meta.advice_column();
        let rc_a = [
            meta.fixed_column(),
            meta.fixed_column(),
            meta.fixed_column(),
        ];
        let rc_b = [
            meta.fixed_column(),
            meta.fixed_column(),
            meta.fixed_column(),
        ];
        meta.enable_constant(rc_b[0]);
        let poseidon = Pow5Chip::configure::<P128Pow5T3>(meta, state, input, rc_a, rc_b);

        PathConfig {
            poseidon,
            cur,
            sib,
            bit,
            left,
            right,
            out,
            w0,
            w1,
            w2,
            instance,
            q_select,
            q_bit,
            q_node,
        }
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<F>,
    ) -> Result<(), Error> {
        assert_eq!(self.path.len(), DEPTH, "path depth must equal DEPTH");

        let mut current: AssignedCell<F, F> = layouter.assign_region(
            || "leaf",
            |mut region| region.assign_advice(|| "leaf", config.cur, 0, || Value::known(self.leaf)),
        )?;

        for (i, (sibling, is_right)) in self.path.iter().enumerate() {
            let bitv = if *is_right { F::ONE } else { F::ZERO };
            // select: copy current, assign sibling/bit, compute left/right
            let (left, right) = layouter.assign_region(
                || format!("select_{i}"),
                |mut region| {
                    let c = current.copy_advice(|| "cur", &mut region, config.cur, 0)?;
                    let s =
                        region.assign_advice(|| "sib", config.sib, 0, || Value::known(*sibling))?;
                    let b = region.assign_advice(|| "bit", config.bit, 0, || Value::known(bitv))?;
                    config.q_bit.enable(&mut region, 0)?;
                    let lv = c
                        .value()
                        .copied()
                        .zip(s.value().copied())
                        .zip(b.value().copied())
                        .map(|((c, s), b)| c * (F::ONE - b) + s * b);
                    let rv = c
                        .value()
                        .copied()
                        .zip(s.value().copied())
                        .zip(b.value().copied())
                        .map(|((c, s), b)| s * (F::ONE - b) + c * b);
                    let l = region.assign_advice(|| "left", config.left, 0, || lv)?;
                    let r = region.assign_advice(|| "right", config.right, 0, || rv)?;
                    config.q_select.enable(&mut region, 0)?;
                    Ok((l, r))
                },
            )?;

            // hash D_NODE, left, right -> node
            let node = layouter.assign_region(
                || format!("words_{i}"),
                |mut region| {
                    let w0 = region.assign_advice(
                        || "D_NODE",
                        config.w0,
                        0,
                        || Value::known(d_node()),
                    )?;
                    let l = left.copy_advice(|| "left", &mut region, config.w1, 0)?;
                    let r = right.copy_advice(|| "right", &mut region, config.w2, 0)?;
                    config.q_node.enable(&mut region, 0)?;
                    Ok([w0, l, r])
                },
            )?;
            let chip = Pow5Chip::construct(config.poseidon.clone());
            let hasher = Hash::<_, _, P128Pow5T3, ConstantLength<3>, 3, 2>::init(
                chip,
                layouter.namespace(|| format!("init_{i}")),
            )?;
            current = hasher.hash(layouter.namespace(|| format!("hash_{i}")), node)?;
        }

        let root_cell = layouter.assign_region(
            || "root",
            |mut region| current.copy_advice(|| "root", &mut region, config.out, 0),
        )?;
        layouter.constrain_instance(root_cell.cell(), config.instance, 0)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn d2_path_folding_matches_off_circuit() {
        let mut tree = SparseMerkleTree::new(DEPTH);
        tree.set(3, F::from(42u64));
        tree.set(7, F::from(99u64));
        tree.set(11, F::from(7u64));
        let leaf = tree.get(3).unwrap();
        let path = tree.path(3);
        let expected = tree.root();
        let circuit = PathCircuit {
            leaf,
            path,
            expected_root: Some(expected),
        };
        let instance = vec![vec![expected]];
        let prover = MockProver::run(10, &circuit, instance).expect("run");
        prover
            .verify()
            .expect("in-circuit fold must match off-circuit root");
    }

    #[test]
    fn d2_tampered_root_rejected() {
        let mut tree = SparseMerkleTree::new(DEPTH);
        tree.set(3, F::from(42u64));
        let leaf = tree.get(3).unwrap();
        let path = tree.path(3);
        let bad_root = tree.root() + F::ONE;
        let circuit = PathCircuit {
            leaf,
            path,
            expected_root: None,
        };
        let prover = MockProver::run(10, &circuit, vec![vec![bad_root]]).expect("run");
        assert!(prover.verify().is_err(), "tampered root must fail");
    }

    #[test]
    fn d2_tampered_bit_rejected() {
        let mut tree = SparseMerkleTree::new(DEPTH);
        tree.set(3, F::from(42u64));
        let leaf = tree.get(3).unwrap();
        let mut path = tree.path(3);
        path[0].1 = !path[0].1; // flip lowest direction bit
        let circuit = PathCircuit {
            leaf,
            path,
            expected_root: None,
        };
        let prover = MockProver::run(10, &circuit, vec![vec![tree.root()]]).expect("run");
        assert!(prover.verify().is_err(), "flipped direction bit must fail");
    }

    #[test]
    fn f14_1_r2_path_circuit_debug_hides_leaf_and_siblings() {
        let leaf = F::from(403_001u64);
        let sib = F::from(403_002u64);
        let c = PathCircuit {
            leaf,
            path: vec![(sib, false), (F::from(403_003u64), true)],
            expected_root: Some(F::from(403_004u64)),
        };
        let f_secrets = [leaf, sib, F::from(403_003u64), F::from(403_004u64)];
        for rendered in [format!("{:?}", c), format!("{:#?}", c)] {
            for s in &f_secrets {
                assert!(
                    !rendered.contains(&crate::field::field_to_hex(s))
                        && !rendered.contains(&format!("{:?}", s)),
                    "private leaf/sibling {:?} leaked in PathCircuit Debug: {}",
                    s,
                    rendered
                );
            }
            assert!(rendered.contains("path_len"));
            assert!(rendered.contains("2"), "path length missing");
            assert!(rendered.contains(crate::model::REDACTED));
        }
    }
}

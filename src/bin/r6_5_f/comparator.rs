//! R6.5-F isolated outer-path isolation comparators.
//!
//! This module is NOT part of the production library API. It lives under
//! `src/bin/r6_5_f/` and is compiled only as a diagnostic binary and its unit
//! tests. It implements two outer-layer comparators:
//!
//! - B1: current R6 full-field SMT, outer depth 256;
//! - B2: fixed-roster indexed Merkle tree, outer depth log2(N).
//!
//! The inner AASMT depth remains a separate constant (256). This module does
//! NOT replace the full R6 authorization circuit, Model P, public instance,
//! checkpoint, or V2 Agent Leaf definition.

use std::collections::{HashMap, HashSet};
use std::time::Instant;

use ff::Field;
use halo2_gadgets::poseidon::{
    primitives::{ConstantLength, P128Pow5T3},
    Hash, Pow5Chip, Pow5Config,
};
use halo2_proofs::{
    circuit::{AssignedCell, Layouter, SimpleFloorPlanner, Value},
    dev::{MockProver, VerifyFailure},
    plonk::{
        Advice, Circuit, Column, ConstraintSystem, Constraints, Error, Expression, Fixed, Instance,
        Selector,
    },
    poly::Rotation,
};
use pasta_curves::pallas::Base as F;

use r6f_halo2_state_transition::field::{d_agent_v2, d_node, label_to_field, poseidon};
use r6f_halo2_state_transition::smt::{agent_leaf_v2, SparseMerkleTree, FULL_KEY_BITS};

/// The inner authorization record tree is intentionally kept at full depth.
/// R6.5-F must not shorten this when shortening the outer roster tree.
pub const INNER_AASMT_LEVELS: usize = FULL_KEY_BITS;
/// B1 outer depth is the full canonical key depth.
pub const B1_OUTER_DEPTH: usize = FULL_KEY_BITS;

pub fn d_agent_idx() -> F {
    label_to_field("R6F-D-AGENTIDX-v1")
}

pub fn d_roster() -> F {
    label_to_field("R6F-D-ROSTER-v1")
}

fn node_hash(left: F, right: F) -> F {
    poseidon::<3>([d_node(), left, right])
}

pub fn b2_leaf(index: usize, tag: F, inner_root: F, c_q: F, version: F) -> F {
    poseidon::<6>([
        d_agent_idx(),
        F::from(index as u64),
        tag,
        inner_root,
        c_q,
        version,
    ])
}

pub fn roster_leaf(index: usize, tag: F) -> F {
    poseidon::<3>([d_roster(), F::from(index as u64), tag])
}

/// Minimal host-side indexed Merkle tree for B2 diagnostics.
#[derive(Clone, Debug)]
pub struct IndexedTree {
    depth: usize,
    leaves: HashMap<usize, F>,
}

impl IndexedTree {
    pub fn new(depth: usize) -> Self {
        Self {
            depth,
            leaves: HashMap::new(),
        }
    }

    pub fn set(&mut self, index: usize, value: F) {
        assert!(index < (1usize << self.depth), "index out of range");
        self.leaves.insert(index, value);
    }

    fn root_at(&self, height: usize, prefix: usize) -> F {
        if height == 0 {
            return self.leaves.get(&prefix).copied().unwrap_or(F::ZERO);
        }
        let half = 1usize << (height - 1);
        let left = self.root_at(height - 1, prefix);
        let right = self.root_at(height - 1, prefix | half);
        node_hash(left, right)
    }

    pub fn root(&self) -> F {
        self.root_at(self.depth, 0)
    }

    pub fn path(&self, index: usize) -> Vec<(F, bool)> {
        assert!(index < (1usize << self.depth), "index out of range");
        let mut out = Vec::with_capacity(self.depth);
        for level in 0..self.depth {
            let bit = ((index >> level) & 1) == 1;
            let sibling = index ^ (1usize << level);
            out.push((self.root_at(level, sibling), bit));
        }
        out
    }

    pub fn fold_path(&self, leaf: F, path: &[(F, bool)]) -> F {
        assert_eq!(path.len(), self.depth);
        let mut cur = leaf;
        for (sibling, bit) in path {
            cur = if *bit {
                node_hash(*sibling, cur)
            } else {
                node_hash(cur, *sibling)
            };
        }
        cur
    }

    pub fn depth(&self) -> usize {
        self.depth
    }
}

/// Build a fixed Genesis roster tree with explicit index/tag uniqueness checks.
/// These checks are host/Genesis semantics; the circuit separately binds the
/// selected index/tag pair into the leaf and roster root.
pub fn build_roster_tree(depth: usize, entries: &[(usize, F)]) -> Result<IndexedTree, String> {
    let mut seen_index = HashSet::new();
    let mut seen_tag: Vec<F> = Vec::new();
    let mut tree = IndexedTree::new(depth);
    for (index, tag) in entries {
        if *index >= (1usize << depth) {
            return Err(format!("INDEX_OUT_OF_RANGE:{index}"));
        }
        if !seen_index.insert(*index) {
            return Err(format!("DUPLICATE_INDEX:{index}"));
        }
        if seen_tag.contains(tag) {
            return Err("DUPLICATE_TAG".to_string());
        }
        seen_tag.push(*tag);
        tree.set(*index, roster_leaf(*index, *tag));
    }
    Ok(tree)
}

fn pinned_count(debug: &str, key: &str) -> usize {
    let needle = format!("{key}: ");
    debug
        .find(&needle)
        .and_then(|i| {
            let rest = &debug[i + needle.len()..];
            let end = rest
                .find(|c: char| !c.is_ascii_digit())
                .unwrap_or(rest.len());
            rest[..end].parse().ok()
        })
        .unwrap_or(0)
}

#[derive(Debug, Clone, Copy)]
pub struct ComparatorMetadata {
    pub minimum_rows: usize,
    pub advice_columns: usize,
    pub fixed_columns: usize,
    pub instance_columns: usize,
    pub selectors: usize,
}

pub fn comparator_metadata<C: Circuit<F>>() -> ComparatorMetadata {
    let mut cs = ConstraintSystem::<F>::default();
    let _ = C::configure(&mut cs);
    let pinned = format!("{:?}", cs.pinned());
    ComparatorMetadata {
        minimum_rows: cs.minimum_rows(),
        advice_columns: pinned_count(&pinned, "num_advice_columns"),
        fixed_columns: pinned_count(&pinned, "num_fixed_columns"),
        instance_columns: pinned_count(&pinned, "num_instance_columns"),
        selectors: pinned_count(&pinned, "num_selectors"),
    }
}

#[derive(Clone, Debug)]
pub struct OuterConfig {
    poseidon: Pow5Config<F, 3, 2>,
    cur: Column<Advice>,
    sib: Column<Advice>,
    bit: Column<Advice>,
    left: Column<Advice>,
    right: Column<Advice>,
    out: Column<Advice>,
    node_word: [Column<Advice>; 3],
    leaf_word: [Column<Advice>; 6],
    idx_bit: Column<Advice>,
    acc: Column<Advice>,
    acc_next: Column<Advice>,
    pow2: Column<Fixed>,
    instance: Column<Instance>,
    q_bit: Selector,
    q_select: Selector,
    q_acc: Selector,
}

impl OuterConfig {
    fn assign_words<const N: usize, L: Layouter<F>>(
        &self,
        layouter: &mut L,
        words: [AssignedCell<F, F>; N],
        name: &str,
    ) -> Result<Vec<AssignedCell<F, F>>, Error> {
        assert!(N <= self.leaf_word.len());
        layouter.assign_region(
            || name,
            |mut region| {
                let mut out = Vec::with_capacity(N);
                for (i, word) in words.iter().enumerate() {
                    out.push(word.copy_advice(
                        || format!("word_{i}"),
                        &mut region,
                        self.leaf_word[i],
                        0,
                    )?);
                }
                Ok(out)
            },
        )
    }

    fn assign_const<const N: usize, L: Layouter<F>>(
        &self,
        layouter: &mut L,
        values: [F; N],
        name: &str,
    ) -> Result<Vec<AssignedCell<F, F>>, Error> {
        assert!(N <= self.leaf_word.len());
        layouter.assign_region(
            || name,
            |mut region| {
                let mut out = Vec::with_capacity(N);
                for (i, value) in values.iter().enumerate() {
                    let cell = region.assign_advice(
                        || format!("const_{i}"),
                        self.leaf_word[i],
                        0,
                        || Value::known(*value),
                    )?;
                    region.constrain_constant(cell.cell(), *value)?;
                    out.push(cell);
                }
                Ok(out)
            },
        )
    }

    fn hash_words<const N: usize, L: Layouter<F>>(
        &self,
        layouter: &mut L,
        words: Vec<AssignedCell<F, F>>,
        name: &str,
    ) -> Result<AssignedCell<F, F>, Error> {
        let array: [AssignedCell<F, F>; N] = words
            .try_into()
            .map_err(|_| Error::Synthesis)
            .expect("word count checked");
        let chip = Pow5Chip::construct(self.poseidon.clone());
        let hasher = Hash::<_, _, P128Pow5T3, ConstantLength<N>, 3, 2>::init(
            chip,
            layouter.namespace(|| format!("{name}_init")),
        )?;
        hasher.hash(layouter.namespace(|| format!("{name}_hash")), array)
    }

    fn hash_node<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        left: AssignedCell<F, F>,
        right: AssignedCell<F, F>,
        name: &str,
    ) -> Result<AssignedCell<F, F>, Error> {
        let words = layouter.assign_region(
            || format!("{name}_words"),
            |mut region| {
                let d = region.assign_advice(
                    || "D_NODE",
                    self.node_word[0],
                    0,
                    || Value::known(d_node()),
                )?;
                region.constrain_constant(d.cell(), d_node())?;
                let l = left.copy_advice(|| "left", &mut region, self.node_word[1], 0)?;
                let r = right.copy_advice(|| "right", &mut region, self.node_word[2], 0)?;
                Ok([d, l, r])
            },
        )?;
        self.hash_words::<3, _>(layouter, words.to_vec(), name)
    }

    fn fold_path<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        leaf: AssignedCell<F, F>,
        leaf_value: F,
        path: &[(F, bool)],
        name: &str,
    ) -> Result<
        (
            AssignedCell<F, F>,
            F,
            Vec<AssignedCell<F, F>>,
            Vec<AssignedCell<F, F>>,
        ),
        Error,
    > {
        let mut cur = leaf;
        let mut cur_value = leaf_value;
        let mut sibs = Vec::with_capacity(path.len());
        let mut bits = Vec::with_capacity(path.len());
        for (i, (sibling, bit)) in path.iter().enumerate() {
            let (left_cell, right_cell, sib_cell, bit_cell) = layouter.assign_region(
                || format!("{name}_select_{i}"),
                |mut region| {
                    cur.copy_advice(|| "cur", &mut region, self.cur, 0)?;
                    let sib_cell =
                        region.assign_advice(|| "sib", self.sib, 0, || Value::known(*sibling))?;
                    let bit_cell = region.assign_advice(
                        || "bit",
                        self.bit,
                        0,
                        || Value::known(if *bit { F::ONE } else { F::ZERO }),
                    )?;
                    self.q_bit.enable(&mut region, 0)?;
                    let left_value = if *bit { *sibling } else { cur_value };
                    let right_value = if *bit { cur_value } else { *sibling };
                    let left_cell = region.assign_advice(
                        || "left",
                        self.left,
                        0,
                        || Value::known(left_value),
                    )?;
                    let right_cell = region.assign_advice(
                        || "right",
                        self.right,
                        0,
                        || Value::known(right_value),
                    )?;
                    self.q_select.enable(&mut region, 0)?;
                    Ok((left_cell, right_cell, sib_cell, bit_cell))
                },
            )?;
            let out =
                self.hash_node(layouter, left_cell, right_cell, &format!("{name}_node_{i}"))?;
            cur = out;
            cur_value = node_hash(
                if *bit { *sibling } else { cur_value },
                if *bit { cur_value } else { *sibling },
            );
            sibs.push(sib_cell);
            bits.push(bit_cell);
        }
        Ok((cur, cur_value, sibs, bits))
    }

    fn bind_bits_to_src<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        bits: &[AssignedCell<F, F>],
        bit_values: &[bool],
        src: AssignedCell<F, F>,
        name: &str,
    ) -> Result<(), Error> {
        assert_eq!(bits.len(), bit_values.len());
        layouter.assign_region(
            || format!("{name}_acc"),
            |mut region| {
                let mut acc_value = F::ZERO;
                let mut pow = F::ONE;
                let mut last: Option<AssignedCell<F, F>> = None;
                for (i, bit) in bits.iter().enumerate() {
                    region.assign_advice(|| "acc", self.acc, i, || Value::known(acc_value))?;
                    bit.copy_advice(|| "bit", &mut region, self.idx_bit, i)?;
                    region.assign_fixed(|| "pow2", self.pow2, i, || Value::known(pow))?;
                    let bit_value = if bit_values[i] { F::ONE } else { F::ZERO };
                    let next_value = acc_value + bit_value * pow;
                    let next = region.assign_advice(
                        || "acc_next",
                        self.acc_next,
                        i,
                        || Value::known(next_value),
                    )?;
                    self.q_acc.enable(&mut region, i)?;
                    last = Some(next);
                    acc_value = next_value;
                    pow = pow + pow;
                }
                let last = last.expect("at least one accumulator row");
                region.constrain_equal(last.cell(), src.cell())?;
                Ok(())
            },
        )
    }
}

fn configure_outer(meta: &mut ConstraintSystem<F>) -> OuterConfig {
    let cur = meta.advice_column();
    let sib = meta.advice_column();
    let bit = meta.advice_column();
    let left = meta.advice_column();
    let right = meta.advice_column();
    let out = meta.advice_column();
    let node_word = [0; 3].map(|_| meta.advice_column());
    let leaf_word = [0; 6].map(|_| meta.advice_column());
    let idx_bit = meta.advice_column();
    let acc = meta.advice_column();
    let acc_next = meta.advice_column();
    let pow2 = meta.fixed_column();
    let instance = meta.instance_column();
    let q_bit = meta.selector();
    let q_select = meta.selector();
    let q_acc = meta.selector();

    for c in [cur, sib, bit, left, right, out, idx_bit, acc, acc_next] {
        meta.enable_equality(c);
    }
    for c in node_word.iter().chain(leaf_word.iter()) {
        meta.enable_equality(*c);
    }
    meta.enable_equality(instance);

    meta.create_gate("bit boolean", |meta| {
        let q = meta.query_selector(q_bit);
        let b = meta.query_advice(bit, Rotation::cur());
        Constraints::with_selector(q, vec![b.clone() * (Expression::Constant(F::ONE) - b)])
    });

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

    meta.create_gate("bit accumulator", |meta| {
        let q = meta.query_selector(q_acc);
        let a = meta.query_advice(acc, Rotation::cur());
        let n = meta.query_advice(acc_next, Rotation::cur());
        let b = meta.query_advice(idx_bit, Rotation::cur());
        let p = meta.query_fixed(pow2);
        Constraints::with_selector(q, vec![n - a - b * p])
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

    OuterConfig {
        poseidon,
        cur,
        sib,
        bit,
        left,
        right,
        out,
        node_word,
        leaf_word,
        idx_bit,
        acc,
        acc_next,
        pow2,
        instance,
        q_bit,
        q_select,
        q_acc,
    }
}

// ---------------------------------------------------------------------------
// B1: current R6 full-field outer SMT comparator
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct B1Witness {
    pub tag: F,
    pub old_leaf_input: [F; 3], // inner_root, C_Q, v_A
    pub new_leaf_input: [F; 3],
    pub old_path: Vec<(F, bool)>,
    pub new_path: Vec<(F, bool)>,
}

#[derive(Clone)]
pub struct B1Circuit<const D: usize> {
    pub witness: B1Witness,
}

impl<const D: usize> Circuit<F> for B1Circuit<D> {
    type Config = OuterConfig;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self {
            witness: B1Witness {
                tag: F::ZERO,
                old_leaf_input: [F::ZERO; 3],
                new_leaf_input: [F::ZERO; 3],
                old_path: vec![(F::ZERO, false); D],
                new_path: vec![(F::ZERO, false); D],
            },
        }
    }

    fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
        configure_outer(meta)
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<F>,
    ) -> Result<(), Error> {
        assert_eq!(self.witness.old_path.len(), D);
        assert_eq!(self.witness.new_path.len(), D);

        let tag_cell = config
            .assign_const::<1, _>(&mut layouter, [self.witness.tag], "b1_tag")?
            .remove(0);
        let old_words = config.assign_const::<4, _>(
            &mut layouter,
            [
                d_agent_v2(),
                self.witness.old_leaf_input[0],
                self.witness.old_leaf_input[1],
                self.witness.old_leaf_input[2],
            ],
            "b1_old_leaf_words",
        )?;
        let new_words = config.assign_const::<4, _>(
            &mut layouter,
            [
                d_agent_v2(),
                self.witness.new_leaf_input[0],
                self.witness.new_leaf_input[1],
                self.witness.new_leaf_input[2],
            ],
            "b1_new_leaf_words",
        )?;
        let old_leaf = config.hash_words::<4, _>(&mut layouter, old_words, "b1_old_leaf")?;
        let new_leaf = config.hash_words::<4, _>(&mut layouter, new_words, "b1_new_leaf")?;
        let old_leaf_value = agent_leaf_v2(
            self.witness.old_leaf_input[0],
            self.witness.old_leaf_input[1],
            self.witness.old_leaf_input[2],
        );
        let new_leaf_value = agent_leaf_v2(
            self.witness.new_leaf_input[0],
            self.witness.new_leaf_input[1],
            self.witness.new_leaf_input[2],
        );

        let (old_root, old_root_value, old_sibs, old_bits) = config.fold_path(
            &mut layouter,
            old_leaf,
            old_leaf_value,
            &self.witness.old_path,
            "b1_old",
        )?;
        let (new_root, new_root_value, new_sibs, new_bits) = config.fold_path(
            &mut layouter,
            new_leaf,
            new_leaf_value,
            &self.witness.new_path,
            "b1_new",
        )?;

        for i in 0..D {
            layouter.assign_region(
                || format!("b1_bind_{i}"),
                |mut region| {
                    region.constrain_equal(new_sibs[i].cell(), old_sibs[i].cell())?;
                    region.constrain_equal(new_bits[i].cell(), old_bits[i].cell())?;
                    Ok(())
                },
            )?;
        }
        let old_bit_values: Vec<bool> = self.witness.old_path.iter().map(|p| p.1).collect();
        config.bind_bits_to_src(
            &mut layouter,
            &old_bits,
            &old_bit_values,
            tag_cell,
            "b1_tag_bits",
        )?;

        layouter.constrain_instance(old_root.cell(), config.instance, 0)?;
        layouter.constrain_instance(new_root.cell(), config.instance, 1)?;
        debug_assert_eq!(
            old_root_value,
            SparseMerkleTree::new_full().fold_path(old_leaf_value, &self.witness.old_path)
        );
        debug_assert_eq!(
            new_root_value,
            SparseMerkleTree::new_full().fold_path(new_leaf_value, &self.witness.new_path)
        );
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// B2: fixed-roster indexed outer Merkle comparator
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct B2Witness {
    pub leaf_index: u64,
    pub roster_index: u64,
    pub leaf_tag: F,
    pub roster_tag: F,
    pub event_tag: F,
    pub old_leaf_input: [F; 3], // inner_root, C_Q, v_A
    pub new_leaf_input: [F; 3],
    pub old_path: Vec<(F, bool)>,
    pub new_path: Vec<(F, bool)>,
    pub roster_path: Vec<(F, bool)>,
}

#[derive(Clone)]
pub struct B2Circuit<const D: usize> {
    pub witness: B2Witness,
}

impl<const D: usize> Circuit<F> for B2Circuit<D> {
    type Config = OuterConfig;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self {
            witness: B2Witness {
                leaf_index: 0,
                roster_index: 0,
                leaf_tag: F::ZERO,
                roster_tag: F::ZERO,
                event_tag: F::ZERO,
                old_leaf_input: [F::ZERO; 3],
                new_leaf_input: [F::ZERO; 3],
                old_path: vec![(F::ZERO, false); D],
                new_path: vec![(F::ZERO, false); D],
                roster_path: vec![(F::ZERO, false); D],
            },
        }
    }

    fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
        configure_outer(meta)
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<F>,
    ) -> Result<(), Error> {
        assert_eq!(self.witness.old_path.len(), D);
        assert_eq!(self.witness.new_path.len(), D);
        assert_eq!(self.witness.roster_path.len(), D);

        let leaf_index_cell = config
            .assign_const::<1, _>(
                &mut layouter,
                [F::from(self.witness.leaf_index)],
                "b2_leaf_index",
            )?
            .remove(0);
        let roster_index_cell = config
            .assign_const::<1, _>(
                &mut layouter,
                [F::from(self.witness.roster_index)],
                "b2_roster_index",
            )?
            .remove(0);
        let leaf_tag_cell = config
            .assign_const::<1, _>(&mut layouter, [self.witness.leaf_tag], "b2_leaf_tag")?
            .remove(0);
        let roster_tag_cell = config
            .assign_const::<1, _>(&mut layouter, [self.witness.roster_tag], "b2_roster_tag")?
            .remove(0);
        let event_tag_cell = config
            .assign_const::<1, _>(&mut layouter, [self.witness.event_tag], "b2_event_tag")?
            .remove(0);

        layouter.assign_region(
            || "b2_index_tag_binding",
            |mut region| {
                region.constrain_equal(leaf_index_cell.cell(), roster_index_cell.cell())?;
                region.constrain_equal(leaf_tag_cell.cell(), roster_tag_cell.cell())?;
                region.constrain_equal(event_tag_cell.cell(), leaf_tag_cell.cell())?;
                Ok(())
            },
        )?;

        let domain_old = config
            .assign_const::<1, _>(&mut layouter, [d_agent_idx()], "b2_leaf_domain_old")?
            .remove(0);
        let old_inner = config
            .assign_const::<1, _>(
                &mut layouter,
                [self.witness.old_leaf_input[0]],
                "b2_old_inner",
            )?
            .remove(0);
        let old_cq = config
            .assign_const::<1, _>(&mut layouter, [self.witness.old_leaf_input[1]], "b2_old_cq")?
            .remove(0);
        let old_v = config
            .assign_const::<1, _>(&mut layouter, [self.witness.old_leaf_input[2]], "b2_old_v")?
            .remove(0);
        let old_words = config.assign_words::<6, _>(
            &mut layouter,
            [
                domain_old,
                leaf_index_cell.clone(),
                leaf_tag_cell.clone(),
                old_inner,
                old_cq,
                old_v,
            ],
            "b2_old_leaf_words",
        )?;

        let domain_new = config
            .assign_const::<1, _>(&mut layouter, [d_agent_idx()], "b2_leaf_domain_new")?
            .remove(0);
        let new_inner = config
            .assign_const::<1, _>(
                &mut layouter,
                [self.witness.new_leaf_input[0]],
                "b2_new_inner",
            )?
            .remove(0);
        let new_cq = config
            .assign_const::<1, _>(&mut layouter, [self.witness.new_leaf_input[1]], "b2_new_cq")?
            .remove(0);
        let new_v = config
            .assign_const::<1, _>(&mut layouter, [self.witness.new_leaf_input[2]], "b2_new_v")?
            .remove(0);
        let new_words = config.assign_words::<6, _>(
            &mut layouter,
            [
                domain_new,
                leaf_index_cell.clone(),
                leaf_tag_cell.clone(),
                new_inner,
                new_cq,
                new_v,
            ],
            "b2_new_leaf_words",
        )?;
        let old_leaf = config.hash_words::<6, _>(&mut layouter, old_words, "b2_old_leaf")?;
        let new_leaf = config.hash_words::<6, _>(&mut layouter, new_words, "b2_new_leaf")?;
        let old_leaf_value = b2_leaf(
            self.witness.leaf_index as usize,
            self.witness.leaf_tag,
            self.witness.old_leaf_input[0],
            self.witness.old_leaf_input[1],
            self.witness.old_leaf_input[2],
        );
        let new_leaf_value = b2_leaf(
            self.witness.leaf_index as usize,
            self.witness.leaf_tag,
            self.witness.new_leaf_input[0],
            self.witness.new_leaf_input[1],
            self.witness.new_leaf_input[2],
        );

        let (old_root, _old_root_value, old_sibs, old_bits) = config.fold_path(
            &mut layouter,
            old_leaf,
            old_leaf_value,
            &self.witness.old_path,
            "b2_old",
        )?;
        let (new_root, _new_root_value, new_sibs, new_bits) = config.fold_path(
            &mut layouter,
            new_leaf,
            new_leaf_value,
            &self.witness.new_path,
            "b2_new",
        )?;

        for i in 0..D {
            layouter.assign_region(
                || format!("b2_outer_bind_{i}"),
                |mut region| {
                    region.constrain_equal(new_sibs[i].cell(), old_sibs[i].cell())?;
                    region.constrain_equal(new_bits[i].cell(), old_bits[i].cell())?;
                    Ok(())
                },
            )?;
        }
        let old_bit_values: Vec<bool> = self.witness.old_path.iter().map(|p| p.1).collect();
        config.bind_bits_to_src(
            &mut layouter,
            &old_bits,
            &old_bit_values,
            leaf_index_cell,
            "b2_index_bits",
        )?;

        let roster_domain = config
            .assign_const::<1, _>(&mut layouter, [d_roster()], "b2_roster_domain")?
            .remove(0);
        let roster_words = config.assign_words::<3, _>(
            &mut layouter,
            [roster_domain, roster_index_cell, roster_tag_cell],
            "b2_roster_words",
        )?;
        let roster_leaf_cell =
            config.hash_words::<3, _>(&mut layouter, roster_words, "b2_roster_leaf")?;
        let roster_leaf_value =
            roster_leaf(self.witness.roster_index as usize, self.witness.roster_tag);
        let (roster_root, _roster_root_value, _roster_sibs, roster_bits) = config.fold_path(
            &mut layouter,
            roster_leaf_cell,
            roster_leaf_value,
            &self.witness.roster_path,
            "b2_roster",
        )?;
        for i in 0..D {
            layouter.assign_region(
                || format!("b2_roster_bind_{i}"),
                |mut region| {
                    region.constrain_equal(roster_bits[i].cell(), old_bits[i].cell())?;
                    Ok(())
                },
            )?;
        }

        layouter.constrain_instance(old_root.cell(), config.instance, 0)?;
        layouter.constrain_instance(new_root.cell(), config.instance, 1)?;
        layouter.constrain_instance(roster_root.cell(), config.instance, 2)?;
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Host scenario builders
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct B1Scenario {
    pub witness: B1Witness,
    pub instance: Vec<F>,
}

pub fn b1_scenario(tag_a: F, tag_b: F, b_tampered: bool, a_tampered_path: bool) -> B1Scenario {
    let old_a = [F::from(11u64), F::from(21u64), F::from(3u64)];
    let new_a = [F::from(12u64), F::from(22u64), F::from(4u64)];
    let old_b = [F::from(31u64), F::from(41u64), F::from(5u64)];
    let new_b = [F::from(32u64), F::from(42u64), F::from(6u64)];

    let mut before = SparseMerkleTree::new_full();
    before.set_full(&tag_a, agent_leaf_v2(old_a[0], old_a[1], old_a[2]));
    before.set_full(&tag_b, agent_leaf_v2(old_b[0], old_b[1], old_b[2]));
    let mut after = before.clone();
    after.set_full(&tag_a, agent_leaf_v2(new_a[0], new_a[1], new_a[2]));
    if b_tampered {
        after.set_full(&tag_b, agent_leaf_v2(new_b[0], new_b[1], new_b[2]));
    }
    let path_for_a = if a_tampered_path {
        after.path_full(&tag_a)
    } else {
        after.path_full(&tag_a)
    };
    let witness = B1Witness {
        tag: tag_a,
        old_leaf_input: old_a,
        new_leaf_input: new_a,
        old_path: before.path_full(&tag_a),
        new_path: path_for_a,
    };
    // When b_tampered=true, the honest after-tree already contains B's changed
    // leaf, so A's new path carries the real after-B sibling.
    let instance = vec![before.root(), after.root()];
    B1Scenario { witness, instance }
}

#[derive(Clone, Debug)]
pub struct B2Scenario {
    pub witness: B2Witness,
    pub instance: Vec<F>,
    pub depth: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct B2ScenarioOptions {
    pub n: usize,
    pub index_a: usize,
    pub index_b: usize,
    pub b_tampered: bool,
    pub event_tag_mismatch: bool,
    pub leaf_tag_mismatch: bool,
    pub index_mismatch: bool,
    pub index_out_of_range: bool,
    pub new_bits_mismatch: bool,
    pub old_root_mismatch: bool,
    pub index_reorder: bool,
}

impl Default for B2ScenarioOptions {
    fn default() -> Self {
        Self {
            n: 8,
            index_a: 0,
            index_b: 4,
            b_tampered: false,
            event_tag_mismatch: false,
            leaf_tag_mismatch: false,
            index_mismatch: false,
            index_out_of_range: false,
            new_bits_mismatch: false,
            old_root_mismatch: false,
            index_reorder: false,
        }
    }
}

pub fn b2_scenario(opts: B2ScenarioOptions) -> B2Scenario {
    let depth = opts.n.trailing_zeros() as usize;
    assert_eq!(1usize << depth, opts.n, "N must be a power of two");
    let tag_a = F::from(101u64 + opts.index_a as u64);
    let tag_b = F::from(201u64 + opts.index_b as u64);
    let leaf_index = if opts.index_out_of_range {
        opts.n
    } else if opts.index_mismatch {
        opts.index_b
    } else {
        opts.index_a
    };
    let roster_index = if opts.index_reorder {
        opts.index_b
    } else {
        opts.index_a
    };
    let leaf_tag = if opts.leaf_tag_mismatch {
        F::from(999u64)
    } else {
        tag_a
    };
    let event_tag = if opts.event_tag_mismatch {
        F::from(888u64)
    } else {
        leaf_tag
    };
    let old_a = [F::from(11u64), F::from(21u64), F::from(3u64)];
    let new_a = [F::from(12u64), F::from(22u64), F::from(4u64)];
    let old_b = [F::from(31u64), F::from(41u64), F::from(5u64)];
    let new_b = [F::from(32u64), F::from(42u64), F::from(6u64)];

    let roster_entries = if opts.index_reorder {
        vec![(opts.index_b, tag_a), (opts.index_a, tag_b)]
    } else {
        vec![(opts.index_a, tag_a), (opts.index_b, tag_b)]
    };
    let roster = build_roster_tree(depth, &roster_entries).expect("valid diagnostic roster");

    let mut before = IndexedTree::new(depth);
    before.set(
        opts.index_a,
        b2_leaf(opts.index_a, tag_a, old_a[0], old_a[1], old_a[2]),
    );
    before.set(
        opts.index_b,
        b2_leaf(opts.index_b, tag_b, old_b[0], old_b[1], old_b[2]),
    );
    let mut after = before.clone();
    after.set(
        opts.index_a,
        b2_leaf(opts.index_a, tag_a, new_a[0], new_a[1], new_a[2]),
    );
    if opts.b_tampered {
        after.set(
            opts.index_b,
            b2_leaf(opts.index_b, tag_b, new_b[0], new_b[1], new_b[2]),
        );
    }

    let old_path = before.path(opts.index_a);
    let mut new_path = after.path(opts.index_a);
    if opts.new_bits_mismatch && depth > 0 {
        new_path[0].1 = !new_path[0].1;
    }
    let roster_path = roster.path(roster_index);

    let witness = B2Witness {
        leaf_index: leaf_index as u64,
        roster_index: roster_index as u64,
        leaf_tag,
        roster_tag: tag_a,
        event_tag,
        old_leaf_input: old_a,
        new_leaf_input: new_a,
        old_path,
        new_path,
        roster_path,
    };
    let old_root = if opts.old_root_mismatch {
        before.root() + F::ONE
    } else {
        before.root()
    };
    let instance = vec![old_root, after.root(), roster.root()];
    B2Scenario {
        witness,
        instance,
        depth,
    }
}

pub fn run_b1(scenario: &B1Scenario, k: u32) -> Result<(), Vec<VerifyFailure>> {
    let circuit = B1Circuit::<B1_OUTER_DEPTH> {
        witness: scenario.witness.clone(),
    };
    let prover =
        MockProver::run(k, &circuit, vec![scenario.instance.clone()]).expect("B1 MockProver::run");
    let result = prover.verify();
    if let Err(errs) = &result {
        eprintln!("B1_VERIFY_FAIL,{:?}", errs);
    }
    result
}

pub fn run_b2<const D: usize>(scenario: &B2Scenario, k: u32) -> Result<(), Vec<VerifyFailure>> {
    let circuit = B2Circuit::<D> {
        witness: scenario.witness.clone(),
    };
    let prover =
        MockProver::run(k, &circuit, vec![scenario.instance.clone()]).expect("B2 MockProver::run");
    let result = prover.verify();
    if let Err(errs) = &result {
        eprintln!("B2_VERIFY_FAIL,{:?}", errs);
    }
    result
}

pub fn run_b2_for_depth(scenario: &B2Scenario, k: u32) -> Result<(), Vec<VerifyFailure>> {
    match scenario.depth {
        1 => run_b2::<1>(scenario, k),
        2 => run_b2::<2>(scenario, k),
        3 => run_b2::<3>(scenario, k),
        4 => run_b2::<4>(scenario, k),
        6 => run_b2::<6>(scenario, k),
        d => panic!("unsupported B2 depth {d}"),
    }
}

pub fn time_b1_witness() -> std::time::Duration {
    let start = Instant::now();
    let _ = b1_scenario(F::from(7u64), F::from(8u64), false, false);
    start.elapsed()
}

pub fn time_b2_witness(n: usize) -> std::time::Duration {
    let start = Instant::now();
    let _ = b2_scenario(B2ScenarioOptions {
        n,
        index_a: 0,
        index_b: n / 2,
        ..Default::default()
    });
    start.elapsed()
}

#[cfg(test)]
mod tests {
    use super::*;

    const B1_K: u32 = 18;
    const B2_K: u32 = 12;

    #[test]
    fn inner_and_outer_depths_are_separated() {
        assert_eq!(INNER_AASMT_LEVELS, 256);
        assert_eq!(B1_OUTER_DEPTH, 256);
        assert!(1usize << 6 < INNER_AASMT_LEVELS);
    }

    #[test]
    fn b1_honest_update_accepted() {
        let s = b1_scenario(F::from(7u64), F::from(8u64), false, false);
        assert!(run_b1(&s, B1_K).is_ok());
    }

    #[test]
    fn b1_real_b_subtree_change_rejected() {
        let s = b1_scenario(F::from(7u64), F::from(8u64), true, true);
        assert!(run_b1(&s, B1_K).is_err());
    }

    #[test]
    fn b2_honest_update_accepted() {
        let s = b2_scenario(B2ScenarioOptions {
            n: 8,
            index_a: 0,
            index_b: 4,
            ..Default::default()
        });
        assert!(run_b2::<3>(&s, B2_K).is_ok());
    }

    #[test]
    fn b2_real_b_subtree_change_rejected() {
        let s = b2_scenario(B2ScenarioOptions {
            n: 8,
            index_a: 0,
            index_b: 4,
            b_tampered: true,
            ..Default::default()
        });
        assert!(run_b2::<3>(&s, B2_K).is_err());
    }

    #[test]
    fn b2_event_tag_mismatch_rejected() {
        let s = b2_scenario(B2ScenarioOptions {
            n: 8,
            index_a: 0,
            index_b: 4,
            event_tag_mismatch: true,
            ..Default::default()
        });
        assert!(run_b2::<3>(&s, B2_K).is_err());
    }

    #[test]
    fn b2_leaf_tag_mismatch_rejected() {
        let s = b2_scenario(B2ScenarioOptions {
            n: 8,
            index_a: 0,
            index_b: 4,
            leaf_tag_mismatch: true,
            ..Default::default()
        });
        assert!(run_b2::<3>(&s, B2_K).is_err());
    }

    #[test]
    fn b2_index_out_of_range_rejected() {
        let s = b2_scenario(B2ScenarioOptions {
            n: 8,
            index_a: 0,
            index_b: 4,
            index_out_of_range: true,
            ..Default::default()
        });
        assert!(run_b2::<3>(&s, B2_K).is_err());
    }

    #[test]
    fn b2_new_index_bits_mismatch_rejected() {
        let s = b2_scenario(B2ScenarioOptions {
            n: 8,
            index_a: 0,
            index_b: 4,
            new_bits_mismatch: true,
            ..Default::default()
        });
        assert!(run_b2::<3>(&s, B2_K).is_err());
    }

    #[test]
    fn b2_old_root_mismatch_rejected() {
        let s = b2_scenario(B2ScenarioOptions {
            n: 8,
            index_a: 0,
            index_b: 4,
            old_root_mismatch: true,
            ..Default::default()
        });
        assert!(run_b2::<3>(&s, B2_K).is_err());
    }

    #[test]
    fn b2_duplicate_index_rejected_by_genesis_builder() {
        let err = build_roster_tree(3, &[(0, F::from(101u64)), (0, F::from(201u64))]).unwrap_err();
        assert!(err.starts_with("DUPLICATE_INDEX"));
    }

    #[test]
    fn b2_duplicate_tag_rejected_by_genesis_builder() {
        let err = build_roster_tree(3, &[(0, F::from(101u64)), (4, F::from(101u64))]).unwrap_err();
        assert_eq!(err, "DUPLICATE_TAG");
    }

    #[test]
    fn b2_index_reorder_rejected() {
        let s = b2_scenario(B2ScenarioOptions {
            n: 8,
            index_a: 0,
            index_b: 4,
            index_reorder: true,
            ..Default::default()
        });
        assert!(run_b2::<3>(&s, B2_K).is_err());
    }
}

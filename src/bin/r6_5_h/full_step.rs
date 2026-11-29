//! R6.3-D: minimal executable AASMT prototype circuit.
//!
//! The single acceptance target of this stage: the AASMT root summary must be
//! produced by a complete 256-level authenticated path, and the SAME root
//! summary cells must drive the incremental arithmetic and the C_Q opening.
//! Genesis certification, C_event privacy, anti-rollback, formal soundness/ZK
//! and performance comparison are explicitly out of scope.
//!
//! Frozen seven-item public instance layout (R6.5-B semantics):
//!   [0] old global root, [1] new global root, [2] C_event,
//!   [3] GV_old, [4] GV_new, [5] C_Q_old, [6] C_Q_new.
//! Per-Agent local versions stay private and are bound into Agent leaves.

use std::collections::BTreeMap;
use std::fmt;
use std::marker::PhantomData;

use ff::{Field, PrimeField};
use halo2_gadgets::poseidon::{
    primitives::{ConstantLength, P128Pow5T3},
    Hash, Pow5Chip, Pow5Config,
};
use halo2_proofs::{
    circuit::{AssignedCell, Layouter, Region, SimpleFloorPlanner, Value},
    plonk::{
        Advice, Any, Assignment, Circuit, Column, ConstraintSystem, Constraints, Error, Expression,
        Fixed, FloorPlanner, Instance, Selector, TableColumn,
    },
    poly::Rotation,
};
use pasta_curves::pallas::Base as F;

use r6f_halo2_state_transition::aasmt::Summary;
use r6f_halo2_state_transition::field::{d_aasmt_node, d_aggregate, d_event, d_node, d_record};
use r6f_halo2_state_transition::full_circuit::FullWitness;
use r6f_halo2_state_transition::model::BUDGET_MAX;
use r6f_halo2_state_transition::smt::{
    agent_leaf_v2, agent_leaf_v2_tag, SparseMerkleTree, FULL_KEY_BITS,
};

const AASMT_WORDS: usize = 11;
const AASMT_LEVELS: usize = FULL_KEY_BITS;
const LIMB_BITS: usize = 16;
const LIMB_MAX: u64 = (1u64 << LIMB_BITS) - 1;

/// Shape-only synthesis uses unknown advice values; filled witness synthesis
/// uses the actual private values. Fixed columns, lookup tables and domain
/// separators remain known in both modes.
fn advice_value(v: F, shape_only: bool) -> Value<F> {
    if shape_only {
        Value::unknown()
    } else {
        Value::known(v)
    }
}

enum Word<'a> {
    Const(F),
    Copy(&'a AssignedCell<F, F>),
}

/// Aggregate-authenticated witness. `base` carries the ordinary transition
/// fields; the two paths carry (H, Q, bit) siblings. Optional fields are
/// negative-test fixtures: honest witnesses leave all of them `None`. They
/// inject attacker-controlled values into witness cells; they never relax a
/// production gate.
#[derive(Clone)]
pub struct GStepWitness {
    pub base: FullWitness,
    pub inner_old_path: Vec<r6f_halo2_state_transition::aasmt::PathEntry>,
    pub inner_new_path: Vec<r6f_halo2_state_transition::aasmt::PathEntry>,
    /// Negative-test fixture (R6.4-B.1): an independently supplied NEW outer
    /// path. Honest witnesses leave this `None`, so the new walk reuses the
    /// host's `base.outer_path`. When set, only the NEW outer walk consumes
    /// these siblings. This injects attacker-controlled values into witness
    /// cells; it never adds, removes or relaxes a production gate.
    pub outer_new_path: Option<Vec<(F, bool)>>,
    /// (level, component, value) applied to the NEW path sibling Q.
    pub sibling_q_override: Option<(usize, usize, F)>,
    /// (level, component, value) applied to the NEW path parent Q.
    pub parent_q_override: Option<(usize, usize, F)>,
    /// Replace the arithmetic Q cells with values not copied from the path.
    pub arith_q_override: Option<[F; 8]>,
    /// Replace one C_Q blinding cell (true = old, false = new).
    pub cq_blinding_override: Option<(bool, F)>,
    /// Replace the new aggregate B cell with an out-of-range value.
    pub b_override: Option<F>,
    /// Replace the constrained status_new cell.
    pub status_new_override: Option<F>,
    /// R6.5-B: system-wide versions carried by this single step. These are
    /// the witnesses for public instances [3]/[4]; independent from the
    /// target Agent's LOCAL versions in `base.version_old/new`.
    pub global_version_old: u64,
    pub global_version_new: u64,
    /// Negative-test fixture: replace the OLD/NEW global-version witness cell
    /// (true = old) so it disagrees with the public instance value.
    pub gv_override: Option<(bool, F)>,
    /// Negative-test fixture: replace the local version that feeds the OLD/NEW
    /// Agent-leaf hash (true = old), so the leaf-bound version disagrees with
    /// the arithmetic-gate version cell.
    pub leaf_version_override: Option<(bool, F)>,
    /// R6.5-G: fixed-roster index of the target Agent (dynamic advice witness).
    pub roster_index: u64,
    /// R6.5-G: B2 old/new indexed-tree paths and roster membership path.
    pub old_b2_path: Vec<(F, bool)>,
    pub roster_path: Vec<(F, bool)>,
    /// R6.5-G negative fixtures. Each injects attacker-controlled data into an
    /// advice cell; none adds or relaxes a gate.
    pub index_new_override: Option<u64>,
    /// R6.5-G.1 negative fixture: independently replace the OLD/NEW index
    /// bit vectors used by the indexed-tree folds. Honest witnesses leave
    /// these `None`, so bits come from the canonical `roster_index`. This
    /// injects witness bits only; it never adds or relaxes a gate.
    pub index_old_bits_override: Option<Vec<bool>>,
    pub index_new_bits_override: Option<Vec<bool>>,
    pub leaf_tag_override: Option<F>,
    pub event_tag_override: Option<F>,
    pub roster_tag_override: Option<F>,
    pub new_b2_path_override: Option<Vec<(F, bool)>>,
    pub roster_path_override: Option<Vec<(F, bool)>>,
    pub roster_root_override: Option<F>,
}

impl fmt::Debug for GStepWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GStepWitness")
            .field("inner_old_path_len", &self.inner_old_path.len())
            .field("inner_new_path_len", &self.inner_new_path.len())
            .field("outer_new_path", &self.outer_new_path.is_some())
            .field("sibling_q_override", &self.sibling_q_override.is_some())
            .field("parent_q_override", &self.parent_q_override.is_some())
            .field("arith_q_override", &self.arith_q_override.is_some())
            .field("cq_blinding_override", &self.cq_blinding_override.is_some())
            .field("b_override", &self.b_override.is_some())
            .field("status_new_override", &self.status_new_override.is_some())
            .field("global_version_old", &self.global_version_old)
            .field("global_version_new", &self.global_version_new)
            .field("gv_override", &self.gv_override.is_some())
            .field(
                "leaf_version_override",
                &self.leaf_version_override.is_some(),
            )
            .field("roster_index", &self.roster_index)
            .field("old_b2_path_len", &self.old_b2_path.len())
            .field("roster_path_len", &self.roster_path.len())
            .field("index_new_override", &self.index_new_override)
            .field(
                "index_old_bits_override",
                &self.index_old_bits_override.is_some(),
            )
            .field(
                "index_new_bits_override",
                &self.index_new_bits_override.is_some(),
            )
            .field("leaf_tag_override", &self.leaf_tag_override.is_some())
            .field("event_tag_override", &self.event_tag_override.is_some())
            .field("roster_tag_override", &self.roster_tag_override.is_some())
            .field("new_b2_path_override", &self.new_b2_path_override.is_some())
            .field("roster_path_override", &self.roster_path_override.is_some())
            .field("roster_root_override", &self.roster_root_override.is_some())
            .finish()
    }
}

impl GStepWitness {
    /// Non-secret, shape-only witness used solely by `synthesize()` when the
    /// circuit has no witness. It carries correct vector lengths and neutral
    /// field values so every gate/selector/copy is laid out, but all dynamic
    /// advice cells are assigned `Value::unknown()` via `advice_value()`.
    /// It is NOT a real REGISTER or REVOKE witness and is never used for proof.
    pub fn shape_only(roster_depth: usize) -> Self {
        let inner = vec![(F::ZERO, [F::ZERO; 4], false); AASMT_LEVELS];
        let short = vec![(F::ZERO, false); roster_depth];
        let base = FullWitness {
            kind: 1,
            id: F::ZERO,
            issuer: F::ZERO,
            tag: F::ZERO,
            action: 1,
            budget: 0,
            epoch: 0,
            c_e_old: 0,
            c_d_old: 0,
            c_r_old: 0,
            b_old: 0,
            c_e_new: 0,
            c_d_new: 0,
            c_r_new: 0,
            b_new: 0,
            version_old: 0,
            version_new: 1,
            r_q_old: F::ZERO,
            r_q_new: F::ZERO,
            record_epoch_old: 0,
            record_epoch_new: 1,
            inner_path: vec![(F::ZERO, false); AASMT_LEVELS],
            outer_path: vec![(F::ZERO, false); AASMT_LEVELS],
            old_leaf_override: None,
        };
        Self {
            base,
            inner_old_path: inner.clone(),
            inner_new_path: inner,
            outer_new_path: None,
            sibling_q_override: None,
            parent_q_override: None,
            arith_q_override: None,
            cq_blinding_override: None,
            b_override: None,
            status_new_override: None,
            global_version_old: 0,
            global_version_new: 1,
            gv_override: None,
            leaf_version_override: None,
            roster_index: 0,
            old_b2_path: short.clone(),
            roster_path: short,
            index_new_override: None,
            index_old_bits_override: None,
            index_new_bits_override: None,
            leaf_tag_override: None,
            event_tag_override: None,
            roster_tag_override: None,
            new_b2_path_override: None,
            roster_path_override: None,
            roster_root_override: None,
        }
    }

    pub fn new(
        base: FullWitness,
        old: Vec<r6f_halo2_state_transition::aasmt::PathEntry>,
        new: Vec<r6f_halo2_state_transition::aasmt::PathEntry>,
    ) -> Self {
        assert_eq!(old.len(), AASMT_LEVELS);
        assert_eq!(new.len(), AASMT_LEVELS);
        Self {
            base,
            inner_old_path: old,
            inner_new_path: new,
            outer_new_path: None,
            sibling_q_override: None,
            parent_q_override: None,
            arith_q_override: None,
            cq_blinding_override: None,
            b_override: None,
            status_new_override: None,
            global_version_old: 0,
            global_version_new: 0,
            gv_override: None,
            leaf_version_override: None,
            roster_index: 0,
            old_b2_path: Vec::new(),
            roster_path: Vec::new(),
            index_new_override: None,
            index_old_bits_override: None,
            index_new_bits_override: None,
            leaf_tag_override: None,
            event_tag_override: None,
            roster_tag_override: None,
            new_b2_path_override: None,
            roster_path_override: None,
            roster_root_override: None,
        }
    }

    /// R6.5-B: build a witness with explicit system-wide versions. The
    /// `global_version_old/new` are bound to public instances [3]/[4]; the
    /// target Agent's local versions remain in `base.version_old/new`.
    pub fn with_global_versions(mut self, gv_old: u64, gv_new: u64) -> Self {
        self.global_version_old = gv_old;
        self.global_version_new = gv_new;
        self
    }

    /// Seven instances computed from AASMT inner roots (not from the legacy
    /// hash-only inner tree). The outer tree stays hash-only by design.
    ///
    /// R6.5-B: Agent leaves are the 4-input V2 form binding the local version;
    /// instances [3]/[4] carry the GLOBAL versions, not the Agent-local ones.
    pub fn instance(&self, inner_old_h: F, inner_new_h: F) -> Vec<F> {
        let v_old = F::from(self.base.version_old);
        let v_new = F::from(self.base.version_new);
        let old_leaf = agent_leaf_v2(inner_old_h, self.base.c_q_old(), v_old);
        let new_leaf = agent_leaf_v2(inner_new_h, self.base.c_q_new(), v_new);
        // Honest witnesses use the single host outer_path for both roots.
        // The negative-test fixture folds the NEW root from the attacker-
        // supplied path, modelling a prover who publishes a tampered root.
        let new_outer = self
            .outer_new_path
            .as_deref()
            .unwrap_or(&self.base.outer_path);
        vec![
            SparseMerkleTree::new_full().fold_path(old_leaf, &self.base.outer_path),
            SparseMerkleTree::new_full().fold_path(new_leaf, new_outer),
            self.base.event_digest(),
            F::from(self.global_version_old),
            F::from(self.global_version_new),
            self.base.c_q_old(),
            self.base.c_q_new(),
        ]
    }
}

#[derive(Clone)]
struct GPeer {
    h: AssignedCell<F, F>,
    q: [AssignedCell<F, F>; 4],
}

#[derive(Clone, Debug)]
pub struct GStepConfig {
    poseidon: Pow5Config<F, 3, 2>,
    c_e_old: Column<Advice>,
    c_d_old: Column<Advice>,
    c_r_old: Column<Advice>,
    b_old: Column<Advice>,
    c_e_new: Column<Advice>,
    c_d_new: Column<Advice>,
    c_r_new: Column<Advice>,
    b_new: Column<Advice>,
    budget: Column<Advice>,
    action: Column<Advice>,
    kind: Column<Advice>,
    id: Column<Advice>,
    issuer: Column<Advice>,
    tag: Column<Advice>,
    epoch: Column<Advice>,
    version_old: Column<Advice>,
    version_new: Column<Advice>,
    /// R6.5-B: system-wide version cells (public instances [3]/[4]).
    global_version_old: Column<Advice>,
    global_version_new: Column<Advice>,
    r_q_old: Column<Advice>,
    r_q_new: Column<Advice>,
    record_epoch_old: Column<Advice>,
    record_epoch_new: Column<Advice>,
    status_new: Column<Advice>,
    old_leaf: Column<Advice>,
    old_rec_hash: Column<Advice>,
    leaf_q_old: [Column<Advice>; 4],
    leaf_q_new: [Column<Advice>; 4],
    wa: [Column<Advice>; AASMT_WORDS],
    wn: [Column<Advice>; 3],
    input: Column<Advice>,
    sel_h_cur: Column<Advice>,
    sel_h_sib: Column<Advice>,
    sel_bit: Column<Advice>,
    sel_h_left: Column<Advice>,
    sel_h_right: Column<Advice>,
    q_cur: [Column<Advice>; 4],
    q_sib: [Column<Advice>; 4],
    q_left: [Column<Advice>; 4],
    q_right: [Column<Advice>; 4],
    q_parent: [Column<Advice>; 4],
    limb: [Column<Advice>; 4],
    limb_src: Column<Advice>,
    key_bit: Column<Advice>,
    key_acc: Column<Advice>,
    key_pow2: Column<Fixed>,
    canon_x: Column<Advice>,
    canon_b: Column<Advice>,
    canon_d: Column<Advice>,
    canon_m: Column<Fixed>,
    range_table: TableColumn,
    limb_table: TableColumn,
    q_arith: Selector,
    q_bool: Selector,
    q_policy: Selector,
    q_epoch: Selector,
    q_old_leaf: Selector,
    q_status: Selector,
    q_leaf_q: Selector,
    q_bit: Selector,
    q_h_select: Selector,
    q_q_select: Selector,
    q_q_add: Selector,
    q_limb_recomb: Selector,
    q_range: Selector,
    q_limb_lookup: Selector,
    q_key_decomp: Selector,
    q_canon: Selector,
    /// R6.5-G B2 full-step columns. Dynamic data (index, tags, leaves) are
    /// advice cells; only domain separators are fixed constants.
    b2_index_old: Column<Advice>,
    b2_index_new: Column<Advice>,
    b2_event_tag: Column<Advice>,
    idx_bit: Column<Advice>,
    idx_acc: Column<Advice>,
    idx_acc_next: Column<Advice>,
    idx_pow2: Column<Fixed>,
    q_idx: Selector,
    instance: Column<Instance>,
    /// Fixed column used by the floor planner to materialise constrained
    /// constants. Exposed only for the read-only structural census.
    constant_column: Column<Fixed>,
}

fn limb_values(v: F) -> [F; 4] {
    let repr = v.to_repr();
    let mut bytes = [0u8; 16];
    bytes.copy_from_slice(&repr.as_ref()[..16]);
    let x = u128::from_le_bytes(bytes);
    core::array::from_fn(|i| F::from(((x >> (LIMB_BITS * i)) & (LIMB_MAX as u128)) as u64))
}

fn p_minus_one_bytes() -> [u8; 32] {
    let repr = (-F::ONE).to_repr();
    let mut out = [0u8; 32];
    out.copy_from_slice(repr.as_ref());
    out
}

impl GStepConfig {
    fn words<'a, L: Layouter<F>>(
        &self,
        layouter: &mut L,
        src: &[Word<'a>],
        name: &'static str,
    ) -> Result<Vec<AssignedCell<F, F>>, Error> {
        assert!(src.len() <= AASMT_WORDS);
        layouter.assign_region(
            || name,
            |mut region| {
                let mut out = Vec::with_capacity(src.len());
                for (i, w) in src.iter().enumerate() {
                    let c = match w {
                        Word::Const(v) => {
                            let c = region.assign_advice(
                                || "const",
                                self.wa[i],
                                0,
                                || Value::known(*v),
                            )?;
                            region.constrain_constant(c.cell(), *v)?;
                            c
                        }
                        Word::Copy(cell) => {
                            cell.copy_advice(|| "copy", &mut region, self.wa[i], 0)?
                        }
                    };
                    out.push(c);
                }
                Ok(out)
            },
        )
    }

    fn hash<const N: usize, L: Layouter<F>>(
        &self,
        layouter: &mut L,
        words: [AssignedCell<F, F>; N],
        name: &str,
    ) -> Result<AssignedCell<F, F>, Error> {
        let chip = Pow5Chip::construct(self.poseidon.clone());
        let hasher = Hash::<_, _, P128Pow5T3, ConstantLength<N>, 3, 2>::init(
            chip,
            layouter.namespace(|| format!("{name}_init")),
        )?;
        hasher.hash(layouter.namespace(|| format!("{name}_hash")), words)
    }

    /// Enforce src = l0 + 2^16*l1 + 2^32*l2 + 2^48*l3 with each limb in
    /// [0,65535]. `row` is the first row of a 4-row band owned by this gadget.
    fn u64_gadget(
        &self,
        region: &mut Region<'_, F>,
        src: &AssignedCell<F, F>,
        row: usize,
        name: &str,
        shape_only: bool,
    ) -> Result<(), Error> {
        let _ = shape_only; // limb values inherit unknown from src
        src.copy_advice(|| format!("{name}_src"), region, self.limb_src, row)?;
        let vals = src.value().copied().map(limb_values);
        for i in 0..4 {
            let v = vals.map(|a| a[i]);
            region.assign_advice(|| format!("{name}_limb_{i}"), self.limb[i], row + i, || v)?;
            self.q_limb_lookup.enable(region, row + i)?;
        }
        self.q_limb_recomb.enable(region, row)?;
        Ok(())
    }

    /// 256-bit canonical decomposition of a field element, copied verbatim in
    /// relation from the frozen full-key circuit: accumulator binding plus
    /// borrow chain against p-1. Direction bits must be the canonical bits of
    /// the record id, otherwise the path could be redirected off-circuit.
    fn key_bits<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        cell: &AssignedCell<F, F>,
        bits: &[bool],
        shape_only: bool,
    ) -> Result<Vec<AssignedCell<F, F>>, Error> {
        assert_eq!(bits.len(), FULL_KEY_BITS);
        let (cells, acc_last) = layouter.assign_region(
            || "key_bit_decompose",
            |mut region| {
                let mut out = Vec::with_capacity(FULL_KEY_BITS);
                let mut acc = region.assign_advice(
                    || "acc0",
                    self.key_acc,
                    0,
                    || advice_value(F::ZERO, shape_only),
                )?;
                let mut pow = F::ONE;
                for i in 0..FULL_KEY_BITS {
                    self.q_key_decomp.enable(&mut region, i)?;
                    let bit = region.assign_advice(
                        || format!("bit_{i}"),
                        self.key_bit,
                        i,
                        || advice_value(if bits[i] { F::ONE } else { F::ZERO }, shape_only),
                    )?;
                    if i == FULL_KEY_BITS - 1 {
                        region.constrain_constant(bit.cell(), F::ZERO)?;
                    }
                    region.assign_fixed(
                        || format!("pow2_{i}"),
                        self.key_pow2,
                        i,
                        || Value::known(pow),
                    )?;
                    let next = acc
                        .value()
                        .copied()
                        .zip(bit.value().copied())
                        .map(|(a, b)| a + b * pow);
                    acc = region.assign_advice(
                        || format!("acc_{}", i + 1),
                        self.key_acc,
                        i + 1,
                        || next,
                    )?;
                    out.push(bit);
                    pow = pow + pow;
                }
                Ok((out, acc))
            },
        )?;
        layouter.assign_region(
            || "key_acc_bind",
            |mut region| region.constrain_equal(acc_last.cell(), cell.cell()),
        )?;

        let m_bytes = p_minus_one_bytes();
        layouter.assign_region(
            || "canonical_range",
            |mut region| {
                let b0 = region.assign_advice(
                    || "borrow_0",
                    self.canon_b,
                    0,
                    || advice_value(F::ZERO, shape_only),
                )?;
                region.constrain_constant(b0.cell(), F::ZERO)?;
                let mut borrow = 0i32;
                let mut last = b0;
                for i in 0..FULL_KEY_BITS {
                    self.q_canon.enable(&mut region, i)?;
                    let _x = cells[i].copy_advice(|| "x", &mut region, self.canon_x, i)?;
                    let m_bit = (m_bytes[i / 8] >> (i % 8)) & 1 == 1;
                    region.assign_fixed(
                        || format!("m_{i}"),
                        self.canon_m,
                        i,
                        || Value::known(if m_bit { F::ONE } else { F::ZERO }),
                    )?;
                    let diff = i32::from(m_bit) - i32::from(bits[i]) - borrow;
                    let (next_borrow, d) = if diff >= 0 {
                        (0i32, diff)
                    } else {
                        (1i32, diff + 2)
                    };
                    debug_assert!(d == 0 || d == 1);
                    region.assign_advice(
                        || format!("d_{i}"),
                        self.canon_d,
                        i,
                        || advice_value(F::from(d as u64), shape_only),
                    )?;
                    last = region.assign_advice(
                        || format!("borrow_{}", i + 1),
                        self.canon_b,
                        i + 1,
                        || advice_value(F::from(next_borrow as u64), shape_only),
                    )?;
                    borrow = next_borrow;
                }
                region.constrain_constant(last.cell(), F::ZERO)?;
                Ok(())
            },
        )?;
        Ok(cells)
    }

    /// AASMT inner path. Every level binds sibling H and Q, performs the Q
    /// mux/addition, constrains each u64 count and each B, then folds with the
    /// 11-input node hash.
    #[allow(clippy::too_many_arguments)]
    fn walk_aasmt<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        leaf_h: AssignedCell<F, F>,
        leaf_q: [AssignedCell<F, F>; 4],
        path: &[r6f_halo2_state_transition::aasmt::PathEntry],
        bits: &[AssignedCell<F, F>],
        peers: Option<&[GPeer]>,
        sibling_q_override: Option<(usize, usize, F)>,
        parent_q_override: Option<(usize, usize, F)>,
        name: &str,
        shape_only: bool,
    ) -> Result<(AssignedCell<F, F>, [AssignedCell<F, F>; 4], Vec<GPeer>), Error> {
        assert_eq!(path.len(), AASMT_LEVELS);
        assert_eq!(bits.len(), AASMT_LEVELS);
        let mut h = leaf_h;
        let mut q = leaf_q;
        let mut out_peers = Vec::with_capacity(AASMT_LEVELS);

        for (i, (sib_h, sib_q, _host_bit)) in path.iter().enumerate() {
            let (h_left, h_right, h_sib, q_left, q_right, q_sib) = layouter.assign_region(
                || format!("{name}_sel_{i}"),
                |mut region| {
                    let hc = h.copy_advice(|| "h_cur", &mut region, self.sel_h_cur, 0)?;
                    let hs = region.assign_advice(
                        || "h_sib",
                        self.sel_h_sib,
                        0,
                        || advice_value(*sib_h, shape_only),
                    )?;
                    if let Some(p) = peers {
                        region.constrain_equal(hs.cell(), p[i].h.cell())?;
                    }
                    let b = bits[i].copy_advice(|| "bit", &mut region, self.sel_bit, 0)?;
                    self.q_bit.enable(&mut region, 0)?;
                    let one = F::ONE;
                    let hv = hc.value().copied();
                    let sv = hs.value().copied();
                    let bv = b.value().copied();
                    let hl = hv.zip(sv).zip(bv).map(|((c, s), b)| c * (one - b) + s * b);
                    let hr = hv.zip(sv).zip(bv).map(|((c, s), b)| s * (one - b) + c * b);
                    let h_left = region.assign_advice(|| "h_l", self.sel_h_left, 0, || hl)?;
                    let h_right = region.assign_advice(|| "h_r", self.sel_h_right, 0, || hr)?;
                    self.q_h_select.enable(&mut region, 0)?;

                    let mut qc: [Option<AssignedCell<F, F>>; 4] = core::array::from_fn(|_| None);
                    let mut qs: [Option<AssignedCell<F, F>>; 4] = core::array::from_fn(|_| None);
                    for j in 0..4 {
                        qc[j] =
                            Some(q[j].copy_advice(|| "q_cur", &mut region, self.q_cur[j], 0)?);
                        let forced = sibling_q_override
                            .filter(|(li, lj, _)| *li == i && *lj == j)
                            .map(|(_, _, v)| v);
                        qs[j] = Some(region.assign_advice(
                            || "q_sib",
                            self.q_sib[j],
                            0,
                            || advice_value(forced.unwrap_or(sib_q[j]), shape_only),
                        )?);
                        if let Some(p) = peers {
                            region
                                .constrain_equal(qs[j].clone().unwrap().cell(), p[i].q[j].cell())?;
                        }
                    }
                    let mut ql: [Option<AssignedCell<F, F>>; 4] = core::array::from_fn(|_| None);
                    let mut qr: [Option<AssignedCell<F, F>>; 4] = core::array::from_fn(|_| None);
                    for j in 0..4 {
                        let cv = qc[j].clone().unwrap().value().copied();
                        let sv = qs[j].clone().unwrap().value().copied();
                        let bv = b.value().copied();
                        let lv = cv.zip(sv).zip(bv).map(|((c, s), b)| c * (one - b) + s * b);
                        let rv = cv.zip(sv).zip(bv).map(|((c, s), b)| s * (one - b) + c * b);
                        ql[j] = Some(region.assign_advice(|| "q_l", self.q_left[j], 0, || lv)?);
                        qr[j] = Some(region.assign_advice(|| "q_r", self.q_right[j], 0, || rv)?);
                    }
                    self.q_q_select.enable(&mut region, 0)?;
                    Ok((
                        h_left,
                        h_right,
                        hs,
                        ql.map(|x| x.unwrap()),
                        qr.map(|x| x.unwrap()),
                        qs.map(|x| x.unwrap()),
                    ))
                },
            )?;

            let q_parent = layouter.assign_region(
                || format!("{name}_add_{i}"),
                |mut region| {
                    let mut out: [Option<AssignedCell<F, F>>; 4] = core::array::from_fn(|_| None);
                    // Gates and lookups below query these columns inside THIS
                    // region; copy the values selected one region earlier.
                    for j in 0..4 {
                        let _ =
                            q_left[j].copy_advice(|| "q_l_add", &mut region, self.q_left[j], 0)?;
                        let _ = q_right[j].copy_advice(
                            || "q_r_add",
                            &mut region,
                            self.q_right[j],
                            0,
                        )?;
                    }
                    let _ = q_sib[3].copy_advice(|| "sib_b_add", &mut region, self.q_sib[3], 0)?;
                    for j in 0..4 {
                        let sum = q_left[j]
                            .value()
                            .copied()
                            .zip(q_right[j].value().copied())
                            .map(|(l, r)| l + r);
                        let forced = parent_q_override
                            .filter(|(li, lj, _)| *li == i && *lj == j)
                            .map(|(_, _, v)| v);
                        out[j] = Some(region.assign_advice(
                            || "q_parent",
                            self.q_parent[j],
                            0,
                            || match forced {
                                Some(v) => advice_value(v, shape_only),
                                None => sum,
                            },
                        )?);
                    }
                    self.q_q_add.enable(&mut region, 0)?;
                    self.q_range.enable(&mut region, 0)?;
                    // Disjoint 4-row bands: sibling counts at rows 1,5,9;
                    // parent counts at rows 13,17,21.
                    for j in 0..3 {
                        self.u64_gadget(
                            &mut region,
                            &q_sib[j],
                            1 + j * 4,
                            &format!("sib_q_{j}"),
                            shape_only,
                        )?;
                        self.u64_gadget(
                            &mut region,
                            &out[j].clone().unwrap(),
                            13 + j * 4,
                            &format!("par_q_{j}"),
                            shape_only,
                        )?;
                    }
                    Ok(out.map(|x| x.unwrap()))
                },
            )?;

            let wn = layouter.assign_region(
                || format!("{name}_wn_{i}"),
                |mut region| {
                    let mut words = Vec::with_capacity(AASMT_WORDS);
                    let d = region.assign_advice(
                        || "D_AASMT",
                        self.wa[0],
                        0,
                        || Value::known(d_aasmt_node()),
                    )?;
                    region.constrain_constant(d.cell(), d_aasmt_node())?;
                    words.push(d);
                    words.push(h_left.copy_advice(|| "h_l", &mut region, self.wa[1], 0)?);
                    for j in 0..4 {
                        words.push(q_left[j].copy_advice(
                            || "q_l",
                            &mut region,
                            self.wa[2 + j],
                            0,
                        )?);
                    }
                    words.push(h_right.copy_advice(|| "h_r", &mut region, self.wa[6], 0)?);
                    for j in 0..4 {
                        words.push(q_right[j].copy_advice(
                            || "q_r",
                            &mut region,
                            self.wa[7 + j],
                            0,
                        )?);
                    }
                    Ok([
                        words[0].clone(),
                        words[1].clone(),
                        words[2].clone(),
                        words[3].clone(),
                        words[4].clone(),
                        words[5].clone(),
                        words[6].clone(),
                        words[7].clone(),
                        words[8].clone(),
                        words[9].clone(),
                        words[10].clone(),
                    ])
                },
            )?;
            h = self.hash::<AASMT_WORDS, L>(layouter, wn, &format!("{name}_node_{i}"))?;
            q = q_parent;
            out_peers.push(GPeer { h: h_sib, q: q_sib });
        }
        Ok((h, q, out_peers))
    }

    /// Hash-only outer SMT walk, retained from B.1 by design (no AASMT summary
    /// is propagated into the outer layer).
    fn walk_outer<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        leaf: AssignedCell<F, F>,
        path: &[(F, bool)],
        bits: &[AssignedCell<F, F>],
        peers: Option<&[AssignedCell<F, F>]>,
        name: &str,
        shape_only: bool,
    ) -> Result<(AssignedCell<F, F>, Vec<AssignedCell<F, F>>), Error> {
        assert_eq!(path.len(), AASMT_LEVELS);
        let mut cur = leaf;
        // R6.4-B.1: expose each level's sibling cell so the NEW walk can be
        // constrained equal to the OLD walk's sibling, closing the outer-path
        // binding gap. Mirrors the inner walk_aasmt peer pattern.
        let mut out_peers = Vec::with_capacity(AASMT_LEVELS);
        for (i, (sib, _)) in path.iter().enumerate() {
            let (l, r, s) = layouter.assign_region(
                || format!("{name}_sel_{i}"),
                |mut region| {
                    let c = cur.copy_advice(|| "cur", &mut region, self.sel_h_cur, 0)?;
                    let s = region.assign_advice(
                        || "sib",
                        self.sel_h_sib,
                        0,
                        || advice_value(*sib, shape_only),
                    )?;
                    if let Some(p) = peers {
                        region.constrain_equal(s.cell(), p[i].cell())?;
                    }
                    let b = bits[i].copy_advice(|| "bit", &mut region, self.sel_bit, 0)?;
                    self.q_bit.enable(&mut region, 0)?;
                    let one = F::ONE;
                    let cv = c.value().copied();
                    let sv = s.value().copied();
                    let bv = b.value().copied();
                    let lv = cv.zip(sv).zip(bv).map(|((c, s), b)| c * (one - b) + s * b);
                    let rv = cv.zip(sv).zip(bv).map(|((c, s), b)| s * (one - b) + c * b);
                    let l = region.assign_advice(|| "l", self.sel_h_left, 0, || lv)?;
                    let r = region.assign_advice(|| "r", self.sel_h_right, 0, || rv)?;
                    self.q_h_select.enable(&mut region, 0)?;
                    Ok((l, r, s))
                },
            )?;
            let wn = layouter.assign_region(
                || format!("{name}_wn_{i}"),
                |mut region| {
                    let w0 = region.assign_advice(
                        || "D_NODE",
                        self.wa[0],
                        0,
                        || Value::known(d_node()),
                    )?;
                    region.constrain_constant(w0.cell(), d_node())?;
                    let w1 = l.copy_advice(|| "l", &mut region, self.wa[1], 0)?;
                    let w2 = r.copy_advice(|| "r", &mut region, self.wa[2], 0)?;
                    Ok([w0, w1, w2])
                },
            )?;
            cur = self.hash::<3, L>(layouter, wn, &format!("{name}_node_{i}"))?;
            out_peers.push(s);
        }
        Ok((cur, out_peers))
    }

    /// R6.5-G.1: decompose a short roster index into `d` boolean advice bits
    /// and bind the FULL accumulator chain to `index_cell`:
    ///
    ///   acc_0 = 0
    ///   acc_next_i = acc_i + bit_i * 2^i        (enforced by q_idx gate)
    ///   acc_next_i = acc_{i+1}                   (copy constraints)
    ///   acc_next_{d-1} = index_cell             (copy constraint)
    ///
    /// A host-computed fallback value is never used as the binding target.
    fn index_bits<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        index_cell: &AssignedCell<F, F>,
        index_value: u64,
        d: usize,
        bits_override: Option<&[bool]>,
        name: &str,
        shape_only: bool,
    ) -> Result<Vec<AssignedCell<F, F>>, Error> {
        if let Some(bits) = bits_override {
            assert_eq!(bits.len(), d, "index bit override length mismatch");
        }
        let bits = layouter.assign_region(
            || format!("{name}_bits"),
            |mut region| {
                let mut out = Vec::with_capacity(d);
                let mut acc_cells = Vec::with_capacity(d);
                let mut next_cells = Vec::with_capacity(d);
                let mut pow = F::ONE;
                let mut acc_value = F::ZERO;
                for i in 0..d {
                    self.q_idx.enable(&mut region, i)?;
                    let bit = match bits_override {
                        Some(over) => over[i],
                        None => ((index_value >> i) & 1) == 1,
                    };
                    let acc_cell = region.assign_advice(
                        || format!("idx_acc_{i}"),
                        self.idx_acc,
                        i,
                        || advice_value(acc_value, shape_only),
                    )?;
                    let bit_cell = region.assign_advice(
                        || format!("idx_bit_{i}"),
                        self.idx_bit,
                        i,
                        || advice_value(if bit { F::ONE } else { F::ZERO }, shape_only),
                    )?;
                    region.assign_fixed(
                        || format!("idx_pow2_{i}"),
                        self.idx_pow2,
                        i,
                        || Value::known(pow),
                    )?;
                    let next_value = acc_value + if bit { pow } else { F::ZERO };
                    let next_cell = region.assign_advice(
                        || format!("idx_acc_next_{i}"),
                        self.idx_acc_next,
                        i,
                        || advice_value(next_value, shape_only),
                    )?;
                    acc_cells.push(acc_cell);
                    next_cells.push(next_cell);
                    out.push(bit_cell);
                    acc_value = next_value;
                    pow = pow + pow;
                }
                if d == 0 {
                    region.constrain_constant(index_cell.cell(), F::ZERO)?;
                } else {
                    region.constrain_constant(acc_cells[0].cell(), F::ZERO)?;
                    for i in 0..d - 1 {
                        region.constrain_equal(next_cells[i].cell(), acc_cells[i + 1].cell())?;
                    }
                    region.constrain_equal(next_cells[d - 1].cell(), index_cell.cell())?;
                }
                Ok(out)
            },
        )?;
        Ok(bits)
    }

    /// R6.5-G: generic indexed-tree fold of arbitrary depth `path.len()`,
    /// reusing the frozen H mux + D_NODE Poseidon gates. Returns the folded
    /// root plus per-level sibling cells for old/new equality binding.
    fn walk_indexed<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        leaf: AssignedCell<F, F>,
        path: &[(F, bool)],
        bits: &[AssignedCell<F, F>],
        peers: Option<&[AssignedCell<F, F>]>,
        name: &str,
        shape_only: bool,
    ) -> Result<(AssignedCell<F, F>, Vec<AssignedCell<F, F>>), Error> {
        assert_eq!(path.len(), bits.len());
        let mut cur = leaf;
        let mut out_peers = Vec::with_capacity(path.len());
        for (i, (sib, _)) in path.iter().enumerate() {
            let (l, r, s) = layouter.assign_region(
                || format!("{name}_sel_{i}"),
                |mut region| {
                    let c = cur.copy_advice(|| "cur", &mut region, self.sel_h_cur, 0)?;
                    let s = region.assign_advice(
                        || "sib",
                        self.sel_h_sib,
                        0,
                        || advice_value(*sib, shape_only),
                    )?;
                    if let Some(p) = peers {
                        region.constrain_equal(s.cell(), p[i].cell())?;
                    }
                    let b = bits[i].copy_advice(|| "bit", &mut region, self.sel_bit, 0)?;
                    self.q_bit.enable(&mut region, 0)?;
                    let one = F::ONE;
                    let cv = c.value().copied();
                    let sv = s.value().copied();
                    let bv = b.value().copied();
                    let lv = cv.zip(sv).zip(bv).map(|((c, s), b)| c * (one - b) + s * b);
                    let rv = cv.zip(sv).zip(bv).map(|((c, s), b)| s * (one - b) + c * b);
                    let l = region.assign_advice(|| "l", self.sel_h_left, 0, || lv)?;
                    let r = region.assign_advice(|| "r", self.sel_h_right, 0, || rv)?;
                    self.q_h_select.enable(&mut region, 0)?;
                    Ok((l, r, s))
                },
            )?;
            let wn = layouter.assign_region(
                || format!("{name}_wn_{i}"),
                |mut region| {
                    let w0 = region.assign_advice(
                        || "D_NODE",
                        self.wa[0],
                        0,
                        || Value::known(d_node()),
                    )?;
                    region.constrain_constant(w0.cell(), d_node())?;
                    let w1 = l.copy_advice(|| "l", &mut region, self.wa[1], 0)?;
                    let w2 = r.copy_advice(|| "r", &mut region, self.wa[2], 0)?;
                    Ok([w0, w1, w2])
                },
            )?;
            cur = self.hash::<3, L>(layouter, wn, &format!("{name}_node_{i}"))?;
            out_peers.push(s);
        }
        Ok((cur, out_peers))
    }

    /// R6.5-G: B2 Agent leaf = Poseidon<6>(D_AGENT_IDX, index, tag, R, C_Q, v).
    /// `domain` is a fixed const; index/tag/root/cq/version are advice copies.
    #[allow(clippy::too_many_arguments)]
    fn b2_leaf<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        index: AssignedCell<F, F>,
        tag: AssignedCell<F, F>,
        inner_root: AssignedCell<F, F>,
        cq: AssignedCell<F, F>,
        version: AssignedCell<F, F>,
        name: &str,
    ) -> Result<AssignedCell<F, F>, Error> {
        let domain = layouter.assign_region(
            || format!("{name}_domain"),
            |mut region| {
                let c = region.assign_advice(
                    || "D_AGENT_IDX",
                    self.wa[0],
                    0,
                    || Value::known(crate::roster::d_agent_idx()),
                )?;
                region.constrain_constant(c.cell(), crate::roster::d_agent_idx())?;
                Ok(c)
            },
        )?;
        let words = layouter.assign_region(
            || format!("{name}_words"),
            |mut region| {
                let mut out = Vec::with_capacity(6);
                out.push(domain.copy_advice(|| "d", &mut region, self.wa[0], 0)?);
                out.push(index.copy_advice(|| "index", &mut region, self.wa[1], 0)?);
                out.push(tag.copy_advice(|| "tag", &mut region, self.wa[2], 0)?);
                out.push(inner_root.copy_advice(|| "root", &mut region, self.wa[3], 0)?);
                out.push(cq.copy_advice(|| "cq", &mut region, self.wa[4], 0)?);
                out.push(version.copy_advice(|| "v", &mut region, self.wa[5], 0)?);
                Ok(out)
            },
        )?;
        self.hash::<6, L>(layouter, words.try_into().unwrap(), name)
    }

    /// R6.5-G: roster membership leaf = Poseidon<3>(D_ROSTER, index, tag).
    fn roster_leaf_cell<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        index: AssignedCell<F, F>,
        tag: AssignedCell<F, F>,
        name: &str,
    ) -> Result<AssignedCell<F, F>, Error> {
        let domain = layouter.assign_region(
            || format!("{name}_domain"),
            |mut region| {
                let c = region.assign_advice(
                    || "D_ROSTER",
                    self.wa[0],
                    0,
                    || Value::known(crate::roster::d_roster()),
                )?;
                region.constrain_constant(c.cell(), crate::roster::d_roster())?;
                Ok(c)
            },
        )?;
        let words = layouter.assign_region(
            || format!("{name}_words"),
            |mut region| {
                let mut out = Vec::with_capacity(3);
                out.push(domain.copy_advice(|| "d", &mut region, self.wa[0], 0)?);
                out.push(index.copy_advice(|| "index", &mut region, self.wa[1], 0)?);
                out.push(tag.copy_advice(|| "tag", &mut region, self.wa[2], 0)?);
                Ok(out)
            },
        )?;
        self.hash::<3, L>(layouter, words.try_into().unwrap(), name)
    }
}

#[derive(Clone, Debug)]
pub struct GStepCircuit {
    pub witness: Option<GStepWitness>,
    /// Fixed-roster tree depth d = log2(N). Not proof-dependent.
    pub roster_depth: usize,
}

impl GStepCircuit {
    pub fn roster_depth(&self) -> usize {
        self.roster_depth
    }
}

impl Circuit<F> for GStepCircuit {
    type Config = GStepConfig;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self {
            witness: None,
            roster_depth: self.roster_depth,
        }
    }

    fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
        let one = || Expression::Constant(F::ONE);
        let two = || Expression::Constant(F::from(2u64));
        let c_e_old = meta.advice_column();
        let c_d_old = meta.advice_column();
        let c_r_old = meta.advice_column();
        let b_old = meta.advice_column();
        let c_e_new = meta.advice_column();
        let c_d_new = meta.advice_column();
        let c_r_new = meta.advice_column();
        let b_new = meta.advice_column();
        let budget = meta.advice_column();
        let action = meta.advice_column();
        let kind = meta.advice_column();
        let id = meta.advice_column();
        let issuer = meta.advice_column();
        let tag = meta.advice_column();
        let epoch = meta.advice_column();
        let version_old = meta.advice_column();
        let version_new = meta.advice_column();
        // R6.5-B: global-version cells, bound to public instances [3]/[4].
        let global_version_old = meta.advice_column();
        let global_version_new = meta.advice_column();
        let r_q_old = meta.advice_column();
        let r_q_new = meta.advice_column();
        let record_epoch_old = meta.advice_column();
        let record_epoch_new = meta.advice_column();
        let status_new = meta.advice_column();
        let old_leaf = meta.advice_column();
        let old_rec_hash = meta.advice_column();
        let leaf_q_old = core::array::from_fn(|_| meta.advice_column());
        let leaf_q_new = core::array::from_fn(|_| meta.advice_column());
        let wa = core::array::from_fn(|_| meta.advice_column());
        let wn = core::array::from_fn(|_| meta.advice_column());
        let input = meta.advice_column();
        let sel_h_cur = meta.advice_column();
        let sel_h_sib = meta.advice_column();
        let sel_bit = meta.advice_column();
        let sel_h_left = meta.advice_column();
        let sel_h_right = meta.advice_column();
        let q_cur = core::array::from_fn(|_| meta.advice_column());
        let q_sib = core::array::from_fn(|_| meta.advice_column());
        let q_left = core::array::from_fn(|_| meta.advice_column());
        let q_right = core::array::from_fn(|_| meta.advice_column());
        let q_parent = core::array::from_fn(|_| meta.advice_column());
        let limb = core::array::from_fn(|_| meta.advice_column());
        let limb_src = meta.advice_column();
        let key_bit = meta.advice_column();
        let key_acc = meta.advice_column();
        let key_pow2 = meta.fixed_column();
        let canon_x = meta.advice_column();
        let canon_b = meta.advice_column();
        let canon_d = meta.advice_column();
        let canon_m = meta.fixed_column();
        let range_table = meta.lookup_table_column();
        let limb_table = meta.lookup_table_column();
        let q_arith = meta.selector();
        let q_bool = meta.selector();
        let q_policy = meta.selector();
        let q_epoch = meta.selector();
        let q_old_leaf = meta.selector();
        let q_status = meta.selector();
        let q_leaf_q = meta.selector();
        let q_bit = meta.selector();
        let q_h_select = meta.selector();
        let q_q_select = meta.selector();
        let q_q_add = meta.selector();
        let q_limb_recomb = meta.selector();
        let q_range = meta.complex_selector();
        let q_limb_lookup = meta.complex_selector();
        let q_key_decomp = meta.selector();
        let q_canon = meta.selector();
        // R6.5-G B2 columns (all dynamic data is advice, never fixed constants)
        let b2_index_old = meta.advice_column();
        let b2_index_new = meta.advice_column();
        let b2_event_tag = meta.advice_column();
        let idx_bit = meta.advice_column();
        let idx_acc = meta.advice_column();
        let idx_acc_next = meta.advice_column();
        let idx_pow2 = meta.fixed_column();
        let q_idx = meta.selector();
        let instance = meta.instance_column();

        meta.enable_equality(instance);
        for c in [
            c_e_old,
            c_d_old,
            c_r_old,
            b_old,
            c_e_new,
            c_d_new,
            c_r_new,
            b_new,
            budget,
            action,
            kind,
            id,
            issuer,
            tag,
            epoch,
            version_old,
            version_new,
            global_version_old,
            global_version_new,
            r_q_old,
            r_q_new,
            record_epoch_old,
            record_epoch_new,
            status_new,
            old_leaf,
            old_rec_hash,
            sel_h_cur,
            sel_h_sib,
            sel_bit,
            sel_h_left,
            sel_h_right,
            limb_src,
            key_bit,
            key_acc,
            canon_x,
            canon_b,
            canon_d,
            b2_index_old,
            b2_index_new,
            b2_event_tag,
            idx_bit,
            idx_acc,
            idx_acc_next,
        ] {
            meta.enable_equality(c);
        }
        for c in wa
            .iter()
            .chain(wn.iter())
            .chain(leaf_q_old.iter())
            .chain(leaf_q_new.iter())
            .chain(q_cur.iter())
            .chain(q_sib.iter())
            .chain(q_left.iter())
            .chain(q_right.iter())
            .chain(q_parent.iter())
            .chain(limb.iter())
        {
            meta.enable_equality(*c);
        }
        meta.enable_equality(input);

        let state = core::array::from_fn(|_| meta.advice_column());
        let rc_a = core::array::from_fn(|_| meta.fixed_column());
        let rc_b = core::array::from_fn(|_| meta.fixed_column());
        meta.enable_constant(rc_b[0]);
        let poseidon = Pow5Chip::configure::<P128Pow5T3>(meta, state, input, rc_a, rc_b);

        meta.create_gate("aggregate arithmetic", |meta| {
            let q = meta.query_selector(q_arith);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            let a = g(action) - one();
            let k = g(kind) - one();
            Constraints::with_selector(
                q,
                vec![
                    g(c_e_new) - g(c_e_old) - (one() - a.clone()) * (one() - two() * k.clone()),
                    g(c_d_new) - g(c_d_old) - a.clone() * (one() - two() * k.clone()),
                    g(c_r_new) - g(c_r_old) - k.clone(),
                    g(b_new) - g(b_old) - g(budget) * (one() - two() * k),
                    // R6.5-B: target-Agent LOCAL version increments by one.
                    g(version_new) - g(version_old) - one(),
                    // R6.5-B: system-wide GLOBAL version increments by one.
                    g(global_version_new) - g(global_version_old) - one(),
                ],
            )
        });
        meta.create_gate("kind/action boolean", |meta| {
            let q = meta.query_selector(q_bool);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            let a = g(action) - one();
            let k = g(kind) - one();
            Constraints::with_selector(q, vec![a.clone() * (one() - a), k.clone() * (one() - k)])
        });
        meta.create_gate("policy c_e*c_d=0", |meta| {
            let q = meta.query_selector(q_policy);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            Constraints::with_selector(q, vec![g(c_e_new) * g(c_d_new)])
        });
        meta.create_gate("epoch binding", |meta| {
            let q = meta.query_selector(q_epoch);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            Constraints::with_selector(
                q,
                vec![
                    g(epoch) - g(version_old),
                    g(record_epoch_new) - g(version_new),
                ],
            )
        });
        meta.create_gate("old leaf binding", |meta| {
            let q = meta.query_selector(q_old_leaf);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            let k = g(kind) - one();
            Constraints::with_selector(q, vec![g(old_leaf) - k * g(old_rec_hash)])
        });
        meta.create_gate("status_new = kind", |meta| {
            let q = meta.query_selector(q_status);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            Constraints::with_selector(q, vec![g(status_new) - g(kind)])
        });
        meta.create_gate("leaf Q contributions", |meta| {
            let q = meta.query_selector(q_leaf_q);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            let a = g(action) - one();
            let k = g(kind) - one();
            Constraints::with_selector(
                q,
                vec![
                    g(leaf_q_old[0]) - k.clone() * (one() - a.clone()),
                    g(leaf_q_old[1]) - k.clone() * a.clone(),
                    g(leaf_q_old[2]),
                    g(leaf_q_old[3]) - k.clone() * g(budget),
                    g(leaf_q_new[0]) - (one() - a.clone()) * (one() - k.clone()),
                    g(leaf_q_new[1]) - a.clone() * (one() - k.clone()),
                    g(leaf_q_new[2]) - k.clone(),
                    g(leaf_q_new[3]) - g(budget) * (one() - k),
                ],
            )
        });
        meta.create_gate("bit boolean", |meta| {
            let q = meta.query_selector(q_bit);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            Constraints::with_selector(q, vec![g(sel_bit) * (one() - g(sel_bit))])
        });
        meta.create_gate("H mux", |meta| {
            let q = meta.query_selector(q_h_select);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            let b = g(sel_bit);
            Constraints::with_selector(
                q,
                vec![
                    g(sel_h_left)
                        - (g(sel_h_cur).clone() * (one() - b.clone())
                            + g(sel_h_sib).clone() * b.clone()),
                    g(sel_h_right) - (g(sel_h_sib) * (one() - b.clone()) + g(sel_h_cur) * b),
                ],
            )
        });
        meta.create_gate("Q mux", |meta| {
            let q = meta.query_selector(q_q_select);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            let b = g(sel_bit);
            let mut cs = Vec::new();
            for j in 0..4 {
                cs.push(
                    g(q_left[j])
                        - (g(q_cur[j]).clone() * (one() - b.clone())
                            + g(q_sib[j]).clone() * b.clone()),
                );
                cs.push(
                    g(q_right[j]) - (g(q_sib[j]) * (one() - b.clone()) + g(q_cur[j]) * b.clone()),
                );
            }
            Constraints::with_selector(q, cs)
        });
        meta.create_gate("Q parent add", |meta| {
            let q = meta.query_selector(q_q_add);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            let mut cs = Vec::new();
            for j in 0..4 {
                cs.push(g(q_parent[j]) - g(q_left[j]).clone() - g(q_right[j]).clone());
            }
            Constraints::with_selector(q, cs)
        });
        meta.create_gate("u64 limb recombination", |meta| {
            let q = meta.query_selector(q_limb_recomb);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            let mut expr = g(limb_src);
            for i in 0..4 {
                expr = expr
                    - Expression::Constant(F::from(1u64 << (LIMB_BITS * i)))
                        * meta.query_advice(limb[i], Rotation(i as i32));
            }
            Constraints::with_selector(q, vec![expr])
        });
        meta.create_gate("key bit decomposition", |meta| {
            let q = meta.query_selector(q_key_decomp);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            let x = meta.query_advice(key_bit, Rotation::cur());
            Constraints::with_selector(
                q,
                vec![
                    x.clone() * (one() - x.clone()),
                    meta.query_advice(key_acc, Rotation::next())
                        - meta.query_advice(key_acc, Rotation::cur())
                        - x * meta.query_fixed(key_pow2),
                ],
            )
        });
        meta.create_gate("canonical p-1 borrow chain", |meta| {
            let q = meta.query_selector(q_canon);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            let x = meta.query_advice(canon_x, Rotation::cur());
            let b = meta.query_advice(canon_b, Rotation::cur());
            let bn = meta.query_advice(canon_b, Rotation::next());
            let d = meta.query_advice(canon_d, Rotation::cur());
            let m = meta.query_fixed(canon_m);
            Constraints::with_selector(
                q,
                vec![
                    x.clone() * (one() - x),
                    b.clone() * (one() - b),
                    bn.clone() * (one() - bn),
                    d.clone() * (one() - d),
                    m - meta.query_advice(canon_x, Rotation::cur())
                        - meta.query_advice(canon_b, Rotation::cur())
                        + two() * meta.query_advice(canon_b, Rotation::next())
                        - meta.query_advice(canon_d, Rotation::cur()),
                ],
            )
        });

        for col in [budget, b_old, b_new, q_sib[3], q_parent[3]] {
            meta.lookup(move |meta| {
                let q = meta.query_selector(q_range);
                let v = meta.query_advice(col, Rotation::cur()) * q;
                vec![(v, range_table)]
            });
        }
        for col in limb {
            meta.lookup(move |meta| {
                let q = meta.query_selector(q_limb_lookup);
                let v = meta.query_advice(col, Rotation::cur()) * q;
                vec![(v, limb_table)]
            });
        }
        // R6.5-G: index bit boolean + accumulator recurrence (short roster indices).
        meta.create_gate("index bit decomposition", |meta| {
            let q = meta.query_selector(q_idx);
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            let x = g(idx_bit);
            Constraints::with_selector(
                q,
                vec![
                    x.clone() * (one() - x.clone()),
                    g(idx_acc_next) - g(idx_acc) - x * meta.query_fixed(idx_pow2),
                ],
            )
        });

        GStepConfig {
            poseidon,
            c_e_old,
            c_d_old,
            c_r_old,
            b_old,
            c_e_new,
            c_d_new,
            c_r_new,
            b_new,
            budget,
            action,
            kind,
            id,
            issuer,
            tag,
            epoch,
            version_old,
            version_new,
            global_version_old,
            global_version_new,
            r_q_old,
            r_q_new,
            record_epoch_old,
            record_epoch_new,
            status_new,
            old_leaf,
            old_rec_hash,
            leaf_q_old,
            leaf_q_new,
            wa,
            wn,
            input,
            sel_h_cur,
            sel_h_sib,
            sel_bit,
            sel_h_left,
            sel_h_right,
            q_cur,
            q_sib,
            q_left,
            q_right,
            q_parent,
            limb,
            limb_src,
            key_bit,
            key_acc,
            key_pow2,
            canon_x,
            canon_b,
            canon_d,
            canon_m,
            range_table,
            limb_table,
            q_arith,
            q_bool,
            q_policy,
            q_epoch,
            q_old_leaf,
            q_status,
            q_leaf_q,
            q_bit,
            q_h_select,
            q_q_select,
            q_q_add,
            q_limb_recomb,
            q_range,
            q_limb_lookup,
            q_key_decomp,
            q_canon,
            b2_index_old,
            b2_index_new,
            b2_event_tag,
            idx_bit,
            idx_acc,
            idx_acc_next,
            idx_pow2,
            q_idx,
            instance,
            constant_column: rc_b[0],
        }
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<F>,
    ) -> Result<(), Error> {
        layouter.assign_table(
            || "range_0_100",
            |mut table| {
                for i in 0..=BUDGET_MAX {
                    table.assign_cell(
                        || "range",
                        config.range_table,
                        i as usize,
                        || Value::known(F::from(i)),
                    )?;
                }
                Ok(())
            },
        )?;
        layouter.assign_table(
            || "limb_16bit",
            |mut table| {
                for i in 0..=LIMB_MAX {
                    table.assign_cell(
                        || "limb",
                        config.limb_table,
                        i as usize,
                        || Value::known(F::from(i)),
                    )?;
                }
                Ok(())
            },
        )?;

        let shape_only = self.witness.is_none();
        let placeholder = GStepWitness::shape_only(self.roster_depth);
        let w = self.witness.as_ref().unwrap_or(&placeholder);
        let b = &w.base;
        let id_bits_vec: Vec<bool> = {
            let r = b.id.to_repr();
            (0..FULL_KEY_BITS)
                .map(|i| (r[i / 8] >> (i % 8)) & 1 == 1)
                .collect()
        };
        let tag_bits_vec: Vec<bool> = {
            let r = b.tag.to_repr();
            (0..FULL_KEY_BITS)
                .map(|i| (r[i / 8] >> (i % 8)) & 1 == 1)
                .collect()
        };
        // One authoritative source cell per key. The path direction bits and
        // every record/event hash must use the SAME cell, otherwise the path
        // could be redirected to a different key than the record commitment.
        let id_src = key_source(&mut layouter, &config, b.id, shape_only)?;
        let tag_src = key_source(&mut layouter, &config, b.tag, shape_only)?;
        let id_bits = config.key_bits(&mut layouter, &id_src, &id_bits_vec, shape_only)?;
        let tag_bits = config.key_bits(&mut layouter, &tag_src, &tag_bits_vec, shape_only)?;

        // Base region: all non-root witness values and leaf contributions.
        let base = layouter.assign_region(
            || "base",
            |mut region| {
                let av = |v: u64| advice_value(F::from(v), shape_only);
                let id = id_src.copy_advice(|| "id", &mut region, config.id, 0)?;
                let tag = tag_src.copy_advice(|| "tag", &mut region, config.tag, 0)?;
                let mut assign =
                    |col, v, name: &'static str| region.assign_advice(|| name, col, 0, || v);
                let issuer = assign(config.issuer, advice_value(b.issuer, shape_only), "issuer")?;
                let kind = assign(config.kind, av(b.kind), "kind")?;
                let action = assign(config.action, av(b.action), "action")?;
                let budget = assign(config.budget, av(b.budget), "budget")?;
                let epoch = assign(config.epoch, av(b.epoch), "epoch")?;
                let vo = assign(config.version_old, av(b.version_old), "vo")?;
                let vn = assign(config.version_new, av(b.version_new), "vn")?;
                // R6.5-B: system-wide version witness cells. Negative fixture
                // `gv_override` injects a value that disagrees with the public
                // instance, so the instance binding below must reject it.
                let gvo_val = match w.gv_override {
                    Some((true, v)) => advice_value(v, shape_only),
                    _ => av(w.global_version_old),
                };
                let gvn_val = match w.gv_override {
                    Some((false, v)) => advice_value(v, shape_only),
                    _ => av(w.global_version_new),
                };
                let gvo = assign(config.global_version_old, gvo_val, "gvo")?;
                let gvn = assign(config.global_version_new, gvn_val, "gvn")?;
                let _reo = assign(config.record_epoch_old, av(b.record_epoch_old), "reo")?;
                let ren = assign(config.record_epoch_new, av(b.record_epoch_new), "ren")?;
                let r_q_old = assign(config.r_q_old, advice_value(b.r_q_old, shape_only), "rqo")?;
                let r_q_new = assign(config.r_q_new, advice_value(b.r_q_new, shape_only), "rqn")?;
                let status = match w.status_new_override {
                    Some(v) => advice_value(v, shape_only),
                    None => av(if b.kind == 1 { 1 } else { 2 }),
                };
                let status_new = assign(config.status_new, status, "status_new")?;
                let old_hash = assign(
                    config.old_rec_hash,
                    advice_value(b.old_record_commitment(), shape_only),
                    "old_rec_hash",
                )?;
                let old_leaf = assign(
                    config.old_leaf,
                    advice_value(b.old_leaf_value(), shape_only),
                    "old_leaf",
                )?;

                // Leaf Q contributions are derived from action/kind/budget
                // cells by q_leaf_q; these assigned cells are their witnesses.
                let old_q: Summary = if b.kind == 1 {
                    [F::ZERO; 4]
                } else {
                    r6f_halo2_state_transition::aasmt::record_summary(b.action, b.budget, 1)
                };
                let new_q = r6f_halo2_state_transition::aasmt::record_summary(
                    b.action,
                    b.budget,
                    if b.kind == 1 { 1 } else { 2 },
                );
                let mut lqo: [Option<AssignedCell<F, F>>; 4] = core::array::from_fn(|_| None);
                let mut lqn: [Option<AssignedCell<F, F>>; 4] = core::array::from_fn(|_| None);
                for j in 0..4 {
                    lqo[j] = Some(assign(
                        config.leaf_q_old[j],
                        advice_value(old_q[j], shape_only),
                        "lqo",
                    )?);
                    lqn[j] = Some(assign(
                        config.leaf_q_new[j],
                        advice_value(new_q[j], shape_only),
                        "lqn",
                    )?);
                }
                config.q_bool.enable(&mut region, 0)?;
                config.q_epoch.enable(&mut region, 0)?;
                config.q_old_leaf.enable(&mut region, 0)?;
                config.q_status.enable(&mut region, 0)?;
                config.q_leaf_q.enable(&mut region, 0)?;
                config.q_range.enable(&mut region, 0)?;
                Ok((
                    id,
                    issuer,
                    tag,
                    kind,
                    action,
                    budget,
                    epoch,
                    vo,
                    vn,
                    gvo,
                    gvn,
                    r_q_old,
                    r_q_new,
                    status_new,
                    old_hash,
                    old_leaf,
                    lqo.map(|x| x.unwrap()),
                    lqn.map(|x| x.unwrap()),
                    ren,
                ))
            },
        )?;
        let (
            id,
            issuer,
            tag,
            kind,
            action,
            budget,
            epoch,
            vo,
            vn,
            gvo,
            gvn,
            r_q_old,
            r_q_new,
            status_new,
            old_hash,
            old_leaf,
            leaf_q_old,
            leaf_q_new,
            ren,
        ) = base;

        let event_words = config.words(
            &mut layouter,
            &[
                Word::Const(d_event()),
                Word::Copy(&kind),
                Word::Copy(&id),
                Word::Copy(&issuer),
                Word::Copy(&tag),
                Word::Copy(&action),
                Word::Copy(&budget),
                Word::Copy(&epoch),
            ],
            "event_words",
        )?;
        let c_event =
            config.hash::<8, _>(&mut layouter, event_words.try_into().unwrap(), "event")?;

        let new_leaf = {
            let words = config.words(
                &mut layouter,
                &[
                    Word::Const(d_record()),
                    Word::Copy(&id),
                    Word::Copy(&issuer),
                    Word::Copy(&tag),
                    Word::Copy(&action),
                    Word::Copy(&budget),
                    Word::Copy(&ren),
                    Word::Copy(&status_new),
                ],
                "new_record_words",
            )?;
            config.hash::<8, _>(&mut layouter, words.try_into().unwrap(), "new_record")?
        };

        let (inner_old_h, q_root_old, peers_old) = config.walk_aasmt(
            &mut layouter,
            old_leaf,
            leaf_q_old,
            &w.inner_old_path,
            &id_bits,
            None,
            None,
            None,
            "aasmt_old",
            shape_only,
        )?;
        let (inner_new_h, q_root_new, _peers_new) = config.walk_aasmt(
            &mut layouter,
            new_leaf,
            leaf_q_new,
            &w.inner_new_path,
            &id_bits,
            Some(&peers_old),
            w.sibling_q_override,
            w.parent_q_override,
            "aasmt_new",
            shape_only,
        )?;

        // Arithmetic region: Q cells are COPIED from the AASMT root summary
        // cells. There is no second, independent aggregate witness.
        let arith = layouter.assign_region(
            || "arith_root_binding",
            |mut region| {
                let cols = [
                    config.c_e_old,
                    config.c_d_old,
                    config.c_r_old,
                    config.b_old,
                    config.c_e_new,
                    config.c_d_new,
                    config.c_r_new,
                    config.b_new,
                ];
                let roots = [
                    &q_root_old[0],
                    &q_root_old[1],
                    &q_root_old[2],
                    &q_root_old[3],
                    &q_root_new[0],
                    &q_root_new[1],
                    &q_root_new[2],
                    &q_root_new[3],
                ];
                let mut qs: [Option<AssignedCell<F, F>>; 8] = core::array::from_fn(|_| None);
                for j in 0..8 {
                    let forced = match (j, w.arith_q_override, w.b_override) {
                        (7, _, Some(v)) => Some(v),
                        (_, Some(vals), _) => Some(vals[j]),
                        _ => None,
                    };
                    qs[j] = Some(match forced {
                        Some(v) => region.assign_advice(
                            || "q_arith_forced",
                            cols[j],
                            0,
                            || advice_value(v, shape_only),
                        )?,
                        None => {
                            roots[j]
                                .clone()
                                .copy_advice(|| "q_root", &mut region, cols[j], 0)?
                        }
                    });
                }
                let k = kind.copy_advice(|| "kind", &mut region, config.kind, 0)?;
                let a = action.copy_advice(|| "action", &mut region, config.action, 0)?;
                let bud = budget.copy_advice(|| "budget", &mut region, config.budget, 0)?;
                let _vo = vo.copy_advice(|| "vo", &mut region, config.version_old, 0)?;
                let _vn = vn.copy_advice(|| "vn", &mut region, config.version_new, 0)?;
                // R6.5-B: GV cells feed the global-version increment gate.
                let _gvo = gvo.copy_advice(|| "gvo", &mut region, config.global_version_old, 0)?;
                let _gvn = gvn.copy_advice(|| "gvn", &mut region, config.global_version_new, 0)?;
                let r_old = r_q_old.copy_advice(|| "rqo", &mut region, config.r_q_old, 0)?;
                let r_new = r_q_new.copy_advice(|| "rqn", &mut region, config.r_q_new, 0)?;
                config.q_arith.enable(&mut region, 0)?;
                config.q_policy.enable(&mut region, 0)?;
                config.q_range.enable(&mut region, 0)?;
                Ok((qs.map(|x| x.unwrap()), k, a, bud, r_old, r_new))
            },
        )?;
        let (q_arith, _k2, _a2, _bud2, r_old_arith, r_new_arith) = arith;

        // R6.5-B: canonical u64 range constraints for all FOUR version values.
        // The existing u64 gadget enforces src = sum of four 16-bit limbs and
        // range-checks each limb; a field value >= 2^64 (modular wrap) cannot
        // be expressed and is rejected. This covers local v_old/v_new and
        // global GV_old/GV_new, each in its own 4-row band.
        layouter.assign_region(
            || "version_u64_range",
            |mut region| {
                config.u64_gadget(&mut region, &vo, 0, "v_old", shape_only)?;
                config.u64_gadget(&mut region, &vn, 4, "v_new", shape_only)?;
                config.u64_gadget(&mut region, &gvo, 8, "gv_old", shape_only)?;
                config.u64_gadget(&mut region, &gvn, 12, "gv_new", shape_only)?;
                Ok(())
            },
        )?;

        let cq_old = {
            let rq = match w.cq_blinding_override {
                Some((true, v)) => Word::Const(v),
                _ => Word::Copy(&r_old_arith),
            };
            let words = config.words(
                &mut layouter,
                &[
                    Word::Const(d_aggregate()),
                    Word::Copy(&q_arith[0]),
                    Word::Copy(&q_arith[1]),
                    Word::Copy(&q_arith[2]),
                    Word::Copy(&q_arith[3]),
                    rq,
                ],
                "cq_old_words",
            )?;
            config.hash::<6, _>(&mut layouter, words.try_into().unwrap(), "cq_old")?
        };
        let cq_new = {
            let rq = match w.cq_blinding_override {
                Some((false, v)) => Word::Const(v),
                _ => Word::Copy(&r_new_arith),
            };
            let words = config.words(
                &mut layouter,
                &[
                    Word::Const(d_aggregate()),
                    Word::Copy(&q_arith[4]),
                    Word::Copy(&q_arith[5]),
                    Word::Copy(&q_arith[6]),
                    Word::Copy(&q_arith[7]),
                    rq,
                ],
                "cq_new_words",
            )?;
            config.hash::<6, _>(&mut layouter, words.try_into().unwrap(), "cq_new")?
        };

        // R6.5-B: AgentLeaf = Poseidon<4>(D_AGENT_V2, R_AASMT, C_Q, v_local).
        // The version word is the SAME cell (`vo`/`vn`) used by the epoch
        // binding and local-version increment gate -- no independent host
        // recomputation. A negative fixture may inject a divergent version
        // word, which then breaks the global-root instance binding.
        // ------------------------------------------------------------------
        // R6.5-G: B2 full-step outer layer.
        // All dynamic values (index, tags, event tag, roots, versions) are
        // advice cells. Only domain separators are fixed constants. The
        // trusted roster root is a verifier-owned anchor checked against
        // instance[7] by `verify_with_anchor`, not a free prover value.
        // ------------------------------------------------------------------
        let d = self.roster_depth();
        assert_eq!(w.old_b2_path.len(), d);
        assert_eq!(w.roster_path.len(), d);
        let new_b2_path = w.new_b2_path_override.as_deref().unwrap_or(&w.old_b2_path);
        assert_eq!(new_b2_path.len(), d);
        let roster_path = w.roster_path_override.as_deref().unwrap_or(&w.roster_path);
        assert_eq!(roster_path.len(), d);

        // Dynamic index advice cells (old and new). Both are checked against
        // the canonical `roster_index` witness below via bit accumulator bind.
        let index_old_value = w.roster_index;
        let index_new_value = w.index_new_override.unwrap_or(w.roster_index);
        let index_old_cell = layouter.assign_region(
            || "b2_index_old",
            |mut region| {
                region.assign_advice(
                    || "idx_old",
                    config.b2_index_old,
                    0,
                    || advice_value(F::from(index_old_value), shape_only),
                )
            },
        )?;
        let index_new_cell = layouter.assign_region(
            || "b2_index_new",
            |mut region| {
                region.assign_advice(
                    || "idx_new",
                    config.b2_index_new,
                    0,
                    || advice_value(F::from(index_new_value), shape_only),
                )
            },
        )?;
        // Event tag must come from the certified event digest fields, not an
        // independent free input. It is copied from the SAME `tag` cell that
        // feeds `c_event` (see event_words above); a negative fixture may
        // inject a divergent value here.
        let event_tag_cell = layouter.assign_region(
            || "b2_event_tag",
            |mut region| match w.event_tag_override {
                Some(v) => region.assign_advice(
                    || "event_tag_override",
                    config.b2_event_tag,
                    0,
                    || advice_value(v, shape_only),
                ),
                None => tag.copy_advice(|| "event_tag", &mut region, config.b2_event_tag, 0),
            },
        )?;
        // Leaf tag and roster tag must equal the identity tag. Negative
        // fixtures inject divergent advice values, which are rejected by the
        // equality constraints below.
        let leaf_tag_cell = layouter.assign_region(
            || "b2_leaf_tag",
            |mut region| match w.leaf_tag_override {
                Some(v) => region.assign_advice(
                    || "leaf_tag_override",
                    config.wa[2],
                    0,
                    || advice_value(v, shape_only),
                ),
                None => tag.copy_advice(|| "leaf_tag", &mut region, config.wa[2], 0),
            },
        )?;
        let roster_tag_cell = layouter.assign_region(
            || "b2_roster_tag",
            |mut region| match w.roster_tag_override {
                Some(v) => region.assign_advice(
                    || "roster_tag_override",
                    config.wa[2],
                    0,
                    || advice_value(v, shape_only),
                ),
                None => tag.copy_advice(|| "roster_tag", &mut region, config.wa[2], 0),
            },
        )?;
        layouter.assign_region(
            || "b2_identity_binding",
            |mut region| {
                region.constrain_equal(event_tag_cell.cell(), tag.cell())?;
                region.constrain_equal(leaf_tag_cell.cell(), tag.cell())?;
                region.constrain_equal(roster_tag_cell.cell(), tag.cell())?;
                Ok(())
            },
        )?;

        // Index bit decomposition binds index cells to their canonical values.
        let index_old_bits = config.index_bits(
            &mut layouter,
            &index_old_cell,
            index_old_value as u64,
            d,
            w.index_old_bits_override.as_deref(),
            "b2_old",
            shape_only,
        )?;
        let index_new_bits = config.index_bits(
            &mut layouter,
            &index_new_cell,
            index_new_value as u64,
            d,
            w.index_new_bits_override.as_deref(),
            "b2_new",
            shape_only,
        )?;
        // R6.5-G.1: bind the index advice cells themselves, not just bits.
        layouter.assign_region(
            || "b2_index_cell_eq",
            |mut region| region.constrain_equal(index_old_cell.cell(), index_new_cell.cell()),
        )?;
        // old/new index bit equality
        for i in 0..d {
            layouter.assign_region(
                || format!("b2_index_bit_eq_{i}"),
                |mut region| {
                    region.constrain_equal(index_old_bits[i].cell(), index_new_bits[i].cell())
                },
            )?;
        }

        // B2 Agent leaves: Poseidon<6>(D_AGENT_IDX, index, tag, R, C_Q, v).
        let agent_old = config.b2_leaf(
            &mut layouter,
            index_old_cell.clone(),
            leaf_tag_cell.clone(),
            inner_old_h.clone(),
            cq_old.clone(),
            vo.clone(),
            "b2_agent_old",
        )?;
        // Negative fixture: inject a divergent local-version word into the
        // NEW leaf only. The arithmetic gate still uses `vn`, so the leaf no
        // longer matches the arithmetic-committed version and the global root
        // instance binding must reject it.
        let new_version_word = match w.leaf_version_override {
            Some((false, v)) => layouter.assign_region(
                || "b2_new_version_override",
                |mut region| {
                    region.assign_advice(
                        || "v_override",
                        config.wa[5],
                        0,
                        || advice_value(v, shape_only),
                    )
                },
            )?,
            _ => vn.clone(),
        };
        let agent_new = config.b2_leaf(
            &mut layouter,
            index_new_cell.clone(),
            leaf_tag_cell,
            inner_new_h,
            cq_new.clone(),
            new_version_word,
            "b2_agent_new",
        )?;

        // Outer indexed-tree walks with sibling equality (P2).
        let (global_old, outer_peers_old) = config.walk_indexed(
            &mut layouter,
            agent_old,
            &w.old_b2_path,
            &index_old_bits,
            None,
            "b2_outer_old",
            shape_only,
        )?;
        let (global_new, _outer_peers_new) = config.walk_indexed(
            &mut layouter,
            agent_new,
            new_b2_path,
            &index_new_bits,
            Some(&outer_peers_old),
            "b2_outer_new",
            shape_only,
        )?;

        // Roster membership path: leaf Poseidon<3>(D_ROSTER, index, tag),
        // folded with the SAME index bits as the outer path. The roster root
        // is bound to instance[7] and checked by the verifier anchor.
        let roster_leaf_cell = config.roster_leaf_cell(
            &mut layouter,
            index_old_cell.clone(),
            roster_tag_cell,
            "b2_roster_leaf",
        )?;
        let (roster_root, _roster_peers) = config.walk_indexed(
            &mut layouter,
            roster_leaf_cell,
            roster_path,
            &index_old_bits,
            None,
            "b2_roster",
            shape_only,
        )?;
        let roster_root_cell = match w.roster_root_override {
            Some(v) => layouter.assign_region(
                || "b2_roster_root_override",
                |mut region| {
                    region.assign_advice(
                        || "override",
                        config.wa[0],
                        0,
                        || advice_value(v, shape_only),
                    )
                },
            )?,
            None => roster_root,
        };

        // Public instances: [0..6] frozen, [7] roster root.
        for (cell, idx) in [
            (&global_old, 0),
            (&global_new, 1),
            (&c_event, 2),
            (&gvo, 3),
            (&gvn, 4),
            (&cq_old, 5),
            (&cq_new, 6),
            (&roster_root_cell, 7),
        ] {
            layouter.constrain_instance(cell.cell(), config.instance, idx)?;
        }
        Ok(())
    }
}

/// Allocate a one-row cell carrying the key whose canonical bits are being
/// decomposed. This cell is constrained equal to the accumulator by
/// `key_bits`; using a dedicated region avoids aliasing with other columns.
fn key_source(
    layouter: &mut impl Layouter<F>,
    config: &GStepConfig,
    value: F,
    shape_only: bool,
) -> Result<AssignedCell<F, F>, Error> {
    layouter.assign_region(
        || "key_source",
        |mut region| {
            region.assign_advice(|| "key", config.id, 0, || advice_value(value, shape_only))
        },
    )
}

// ---------------------------------------------------------------------------
// Host-side witness construction (production path for this prototype)
// ---------------------------------------------------------------------------

use r6f_halo2_state_transition::aasmt::AasmtTree;
use r6f_halo2_state_transition::model::{
    AgentState, EventKind, ModelError, Oracle, RegistryEvent, STATUS_ACTIVE, STATUS_REVOKED,
};

/// Build the AASMT inner tree for one Agent. Leaf hash is the record
/// commitment; leaf summary is derived from that record's own fields.
pub fn g_aasmt_tree_of(agent: &AgentState) -> AasmtTree {
    // R6.5-B: delegate to the single authoritative constructor so host tree
    // building, state::rebuild and this witness builder cannot diverge.
    AasmtTree::of_agent(agent)
}

/// Build an AASMT witness for one accepted transition.
///
/// R6.5-B.1: host-boundary failures are returned as checkable `ModelError`s
/// instead of panicking. Circuit constraints and public-instance layout are
/// unchanged; only the host builder's failure mode is hardened.
pub fn g_build_aasmt_witness(
    before: &Oracle,
    after: &Oracle,
    event: &RegistryEvent,
) -> Result<GStepWitness, ModelError> {
    let tag = event.tag;
    let st0 = before
        .agent(&tag)
        .ok_or_else(|| ModelError::new("WITNESS_AGENT_NOT_IN_BEFORE"))?;
    let st1 = after
        .agent(&tag)
        .ok_or_else(|| ModelError::new("WITNESS_AGENT_NOT_IN_AFTER"))?;
    let tree0 = g_aasmt_tree_of(st0);
    let tree1 = g_aasmt_tree_of(st1);
    let path0 = tree0.path(&event.id);
    let path1 = tree1.path(&event.id);
    let (root0, q0) = tree0.root();
    let (root1, q1) = tree1.root();

    let (kind, record_epoch_old) = match event.kind {
        EventKind::Register => (1u64, 0u64),
        EventKind::Revoke => {
            let old = st0
                .records
                .iter()
                .find(|r| r.id == event.id && r.tag == event.tag)
                .ok_or_else(|| ModelError::new("WITNESS_REVOKE_RECORD_NOT_FOUND"))?;
            (2u64, old.epoch)
        }
    };

    let base = FullWitness {
        kind,
        id: event.id,
        issuer: event.issuer,
        tag,
        action: event.action,
        budget: event.budget,
        epoch: event.epoch,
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
        record_epoch_old,
        record_epoch_new: st1.version,
        inner_path: Vec::new(), // AASMT uses the typed paths below.
        // R6.5-B: the outer path MUST come from the same authoritative V2
        // tree (AASMT inner + V2 leaf) that `instance()` and `state::rebuild`
        // use. Using the legacy hash-only tree here was the R6.4-D fault.
        outer_path: r6f_halo2_state_transition::f12::aasmt_outer_tree_of_v2(before).path_full(&tag),
        old_leaf_override: None,
    };

    // Host sanity: tree root summary must match the model aggregate. This is
    // a builder invariant, NOT a substitute for the in-circuit binding.
    let expected_q0 = [
        F::from(st0.aggregate.c_e),
        F::from(st0.aggregate.c_d),
        F::from(st0.aggregate.c_r),
        F::from(st0.aggregate.b),
    ];
    if q0 != expected_q0 {
        return Err(ModelError::new("WITNESS_OLD_AGGREGATE_SUMMARY_MISMATCH"));
    }
    let expected_q1 = [
        F::from(st1.aggregate.c_e),
        F::from(st1.aggregate.c_d),
        F::from(st1.aggregate.c_r),
        F::from(st1.aggregate.b),
    ];
    if q1 != expected_q1 {
        return Err(ModelError::new("WITNESS_NEW_AGGREGATE_SUMMARY_MISMATCH"));
    }
    let old_leaf_q = if kind == 1 {
        [F::ZERO; 4]
    } else {
        r6f_halo2_state_transition::aasmt::record_summary(event.action, event.budget, STATUS_ACTIVE)
    };
    let new_leaf_q = r6f_halo2_state_transition::aasmt::record_summary(
        event.action,
        event.budget,
        if kind == 1 {
            STATUS_ACTIVE
        } else {
            STATUS_REVOKED
        },
    );
    let (fold0, _) = tree0.fold(base.old_leaf_value(), old_leaf_q, &path0);
    let (fold1, _) = tree1.fold(base.new_record_commitment(), new_leaf_q, &path1);
    if fold0 != root0 {
        return Err(ModelError::new("WITNESS_OLD_PATH_FOLD_MISMATCH"));
    }
    if fold1 != root1 {
        return Err(ModelError::new("WITNESS_NEW_PATH_FOLD_MISMATCH"));
    }

    // R6.5-B host consistency: authoritative V2 global root must equal the
    // root `instance()` will publish, for BEFORE and AFTER snapshots. This is
    // a builder invariant, not a substitute for in-circuit binding.
    let w = GStepWitness::new(base, path0, path1)
        .with_global_versions(before.global_version(), after.global_version());
    let inst = w.instance(root0, root1);
    if inst[0] != r6f_halo2_state_transition::f12::aasmt_outer_tree_of_v2(before).root() {
        return Err(ModelError::new("WITNESS_OLD_GLOBAL_ROOT_MISMATCH"));
    }
    if inst[1] != r6f_halo2_state_transition::f12::aasmt_outer_tree_of_v2(after).root() {
        return Err(ModelError::new("WITNESS_NEW_GLOBAL_ROOT_MISMATCH"));
    }
    if inst[3] != F::from(before.global_version()) {
        return Err(ModelError::new("WITNESS_OLD_GV_MISMATCH"));
    }
    if inst[4] != F::from(after.global_version()) {
        return Err(ModelError::new("WITNESS_NEW_GV_MISMATCH"));
    }
    Ok(w)
}

/// Circuit-shape metadata for R6.5-G diagnostics. Reads the same
/// `ConstraintSystem` that `keygen_vk` builds; it does not add or relax gates.
#[derive(Debug, Clone, Copy)]
pub struct GStepCircuitMetadata {
    pub minimum_rows: usize,
    pub advice_columns: usize,
    pub fixed_columns: usize,
    pub instance_columns: usize,
    pub selectors: usize,
    pub permutation_columns: usize,
    pub blinding_factors: usize,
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

fn pinned_permutation_columns(debug: &str) -> usize {
    let marker = "permutation: Argument { columns: [";
    let Some(start) = debug.find(marker).map(|i| i + marker.len()) else {
        return 0;
    };
    let end = debug[start..]
        .find(']')
        .map(|i| start + i)
        .unwrap_or(debug.len());
    debug[start..end].matches("Column {").count()
}

/// Public diagnostic accessor for the B2 full-step circuit shape. Halo2 keeps
/// the column counters private, so they are read from its
/// `PinnedConstraintSystem` Debug representation, a read-only view of the same
/// `ConstraintSystem` that keygen would consume.
pub fn g_step_metadata() -> GStepCircuitMetadata {
    let mut cs = ConstraintSystem::<F>::default();
    let _ = GStepCircuit::configure(&mut cs);
    let pinned = format!("{:?}", cs.pinned());
    GStepCircuitMetadata {
        minimum_rows: cs.minimum_rows(),
        advice_columns: pinned_count(&pinned, "num_advice_columns"),
        fixed_columns: pinned_count(&pinned, "num_fixed_columns"),
        instance_columns: pinned_count(&pinned, "num_instance_columns"),
        selectors: pinned_count(&pinned, "num_selectors"),
        permutation_columns: pinned_permutation_columns(&pinned),
        blinding_factors: cs.blinding_factors(),
    }
}

/// Read-only synthesis census. It replays `synthesize()` into a counting
/// `Assignment` and counts gadget invocations and copy relations. It never
/// builds a proof and never relaxes a gate.
#[derive(Debug, Clone, Copy, Default)]
pub struct GStepCensus {
    pub total_poseidon: usize,
    pub inner_aasmt_poseidon: usize,
    pub outer_poseidon: usize,
    pub agent_leaf_poseidon: usize,
    pub roster_leaf_poseidon: usize,
    pub roster_membership_poseidon: usize,
    pub other_poseidon: usize,
    pub copy_relations: usize,
    pub equality_copies: usize,
    pub instance_copies: usize,
    pub constant_copies: usize,
    pub advice_assignments: usize,
    pub fixed_assignments: usize,
    pub selectors_enabled: usize,
}

fn poseidon_category(name: &str) -> Option<&'static str> {
    let prefix = name.strip_suffix("_hash")?;
    if prefix.starts_with("aasmt_old_node_") || prefix.starts_with("aasmt_new_node_") {
        Some("inner_aasmt")
    } else if prefix.starts_with("b2_outer_old_node_") || prefix.starts_with("b2_outer_new_node_") {
        Some("outer")
    } else if prefix.starts_with("b2_roster_node_") {
        Some("roster_membership")
    } else if prefix == "b2_agent_old" || prefix == "b2_agent_new" {
        Some("agent_leaf")
    } else if prefix == "b2_roster_leaf" {
        Some("roster_leaf")
    } else {
        Some("other")
    }
}

#[derive(Default)]
struct CensusAssignment<F: Field> {
    poseidon: BTreeMap<&'static str, usize>,
    copy_relations: usize,
    instance_copies: usize,
    constant_copies: usize,
    advice_assignments: usize,
    fixed_assignments: usize,
    selectors_enabled: usize,
    _marker: PhantomData<F>,
}

impl<F: Field> Assignment<F> for CensusAssignment<F> {
    fn enter_region<NR, N>(&mut self, _name_fn: N)
    where
        NR: Into<String>,
        N: FnOnce() -> NR,
    {
    }

    fn exit_region(&mut self) {}

    fn enable_selector<A, AR>(
        &mut self,
        _annotation: A,
        _selector: &Selector,
        _row: usize,
    ) -> Result<(), Error>
    where
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        self.selectors_enabled += 1;
        Ok(())
    }

    fn query_instance(&self, _column: Column<Instance>, _row: usize) -> Result<Value<F>, Error> {
        Ok(Value::unknown())
    }

    fn assign_advice<V, VR, A, AR>(
        &mut self,
        _annotation: A,
        _column: Column<Advice>,
        _row: usize,
        _to: V,
    ) -> Result<(), Error>
    where
        V: FnOnce() -> Value<VR>,
        VR: Into<halo2_proofs::plonk::Assigned<F>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        self.advice_assignments += 1;
        Ok(())
    }

    fn assign_fixed<V, VR, A, AR>(
        &mut self,
        annotation: A,
        _column: Column<Fixed>,
        _row: usize,
        _to: V,
    ) -> Result<(), Error>
    where
        V: FnOnce() -> Value<VR>,
        VR: Into<halo2_proofs::plonk::Assigned<F>>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        self.fixed_assignments += 1;
        let label: String = annotation().into();
        if label.starts_with("Constant(") {
            self.constant_copies += 1;
        }
        Ok(())
    }

    fn copy(
        &mut self,
        left_column: Column<Any>,
        _left_row: usize,
        right_column: Column<Any>,
        _right_row: usize,
    ) -> Result<(), Error> {
        self.copy_relations += 1;
        if matches!(left_column.column_type(), Any::Instance)
            || matches!(right_column.column_type(), Any::Instance)
        {
            self.instance_copies += 1;
        }
        Ok(())
    }

    fn fill_from_row(
        &mut self,
        _column: Column<Fixed>,
        _row: usize,
        _to: Value<halo2_proofs::plonk::Assigned<F>>,
    ) -> Result<(), Error> {
        self.fixed_assignments += 1;
        Ok(())
    }

    fn push_namespace<NR, N>(&mut self, name_fn: N)
    where
        NR: Into<String>,
        N: FnOnce() -> NR,
    {
        let name: String = name_fn().into();
        if let Some(category) = poseidon_category(&name) {
            *self.poseidon.entry(category).or_insert(0) += 1;
        }
    }

    fn pop_namespace(&mut self, _gadget_name: Option<String>) {}
}

/// Replay a concrete B2 witness through `synthesize()` with a counting backend
/// and return structural gadget counts. No proof is generated.
pub fn g_step_census(w: &GStepWitness, roster_depth: usize) -> GStepCensus {
    let mut cs = ConstraintSystem::<F>::default();
    let config = <GStepCircuit as Circuit<F>>::configure(&mut cs);
    let circuit = GStepCircuit {
        witness: Some(w.clone()),
        roster_depth,
    };
    let mut census = CensusAssignment::<F>::default();
    <SimpleFloorPlanner as FloorPlanner>::synthesize(
        &mut census,
        &circuit,
        config.clone(),
        vec![config.constant_column],
    )
    .expect("read-only synthesis census");
    let get = |key: &str| *census.poseidon.get(key).unwrap_or(&0);
    let equality_copies = census
        .copy_relations
        .saturating_sub(census.instance_copies + census.constant_copies);
    GStepCensus {
        total_poseidon: census.poseidon.values().sum(),
        inner_aasmt_poseidon: get("inner_aasmt"),
        outer_poseidon: get("outer"),
        agent_leaf_poseidon: get("agent_leaf"),
        roster_leaf_poseidon: get("roster_leaf"),
        roster_membership_poseidon: get("roster_membership"),
        other_poseidon: get("other"),
        copy_relations: census.copy_relations,
        equality_copies,
        instance_copies: census.instance_copies,
        constant_copies: census.constant_copies,
        advice_assignments: census.advice_assignments,
        fixed_assignments: census.fixed_assignments,
        selectors_enabled: census.selectors_enabled,
    }
}

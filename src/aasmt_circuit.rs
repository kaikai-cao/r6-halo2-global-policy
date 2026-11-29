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

use std::fmt;

use ff::{Field, PrimeField};
use halo2_gadgets::poseidon::{
    primitives::{ConstantLength, P128Pow5T3},
    Hash, Pow5Chip, Pow5Config,
};
use halo2_proofs::{
    circuit::{AssignedCell, Layouter, Region, SimpleFloorPlanner, Value},
    plonk::{
        Advice, Circuit, Column, ConstraintSystem, Constraints, Error, Expression, Fixed, Instance,
        Selector, TableColumn,
    },
    poly::Rotation,
};
use pasta_curves::pallas::Base as F;

use crate::aasmt::Summary;
use crate::field::{d_aasmt_node, d_aggregate, d_event, d_node, d_record};
use crate::full_circuit::FullWitness;
use crate::model::BUDGET_MAX;
use crate::smt::{agent_leaf_v2, agent_leaf_v2_tag, SparseMerkleTree, FULL_KEY_BITS};

const AASMT_WORDS: usize = 11;
const AASMT_LEVELS: usize = FULL_KEY_BITS;
const LIMB_BITS: usize = 16;
const LIMB_MAX: u64 = (1u64 << LIMB_BITS) - 1;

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
pub struct AasmtWitness {
    pub base: FullWitness,
    pub inner_old_path: Vec<crate::aasmt::PathEntry>,
    pub inner_new_path: Vec<crate::aasmt::PathEntry>,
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
}

impl fmt::Debug for AasmtWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AasmtWitness")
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
            .finish()
    }
}

impl AasmtWitness {
    pub fn new(
        base: FullWitness,
        old: Vec<crate::aasmt::PathEntry>,
        new: Vec<crate::aasmt::PathEntry>,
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

    /// R6.5-J.3: deterministic shape-only placeholder for `witness=None`.
    /// It exists solely to drive loop bounds and region layout. It carries no
    /// authorization meaning, is never stored in `AasmtCircuit.witness`, and
    /// every witness-dependent advice assignment derived from it is unknown.
    fn for_unknown_layout() -> Self {
        let base = FullWitness {
            kind: 1, // REGISTER: same honest branch as the J.1 T0 scenario.
            id: F::from(1u64),
            issuer: F::from(1u64),
            tag: F::from(1u64),
            action: crate::model::ACTION_EXPORT,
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
            inner_path: Vec::new(),
            outer_path: vec![(F::ZERO, false); AASMT_LEVELS],
            old_leaf_override: None,
        };
        let path = vec![(F::ZERO, [F::ZERO; 4], false); AASMT_LEVELS];
        Self::new(base, path.clone(), path).with_global_versions(0, 1)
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
struct AasmtPeer {
    h: AssignedCell<F, F>,
    q: [AssignedCell<F, F>; 4],
}

#[derive(Clone, Debug)]
pub struct AasmtConfig {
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
    instance: Column<Instance>,
}

/// R6.5-J.3: one helper for the two synthesis modes. Filled witnesses keep
/// every existing `Value::known(...)` path unchanged; witnessless synthesis
/// keeps only the layout shape and makes all witness-dependent advice cells
/// unknown. Fixed columns, lookups and domain separators never use this.
fn witness_value<T: Copy>(known: bool, value: T) -> Value<T> {
    if known {
        Value::known(value)
    } else {
        Value::unknown()
    }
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

impl AasmtConfig {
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
    ) -> Result<(), Error> {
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
        known: bool,
    ) -> Result<Vec<AssignedCell<F, F>>, Error> {
        assert_eq!(bits.len(), FULL_KEY_BITS);
        let (cells, acc_last) = layouter.assign_region(
            || "key_bit_decompose",
            |mut region| {
                let mut out = Vec::with_capacity(FULL_KEY_BITS);
                let mut acc =
                    region.assign_advice(|| "acc0", self.key_acc, 0, || Value::known(F::ZERO))?;
                let mut pow = F::ONE;
                for i in 0..FULL_KEY_BITS {
                    self.q_key_decomp.enable(&mut region, i)?;
                    let bit = region.assign_advice(
                        || format!("bit_{i}"),
                        self.key_bit,
                        i,
                        || witness_value(known, if bits[i] { F::ONE } else { F::ZERO }),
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
                    || Value::known(F::ZERO),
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
                        || witness_value(known, F::from(d as u64)),
                    )?;
                    last = region.assign_advice(
                        || format!("borrow_{}", i + 1),
                        self.canon_b,
                        i + 1,
                        || witness_value(known, F::from(next_borrow as u64)),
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
        path: &[crate::aasmt::PathEntry],
        bits: &[AssignedCell<F, F>],
        known: bool,
        peers: Option<&[AasmtPeer]>,
        sibling_q_override: Option<(usize, usize, F)>,
        parent_q_override: Option<(usize, usize, F)>,
        name: &str,
    ) -> Result<(AssignedCell<F, F>, [AssignedCell<F, F>; 4], Vec<AasmtPeer>), Error> {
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
                        || witness_value(known, *sib_h),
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
                        let forced = if known {
                            sibling_q_override
                                .filter(|(li, lj, _)| *li == i && *lj == j)
                                .map(|(_, _, v)| v)
                        } else {
                            None
                        };
                        qs[j] = Some(region.assign_advice(
                            || "q_sib",
                            self.q_sib[j],
                            0,
                            || witness_value(known, forced.unwrap_or(sib_q[j])),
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
                        let forced = if known {
                            parent_q_override
                                .filter(|(li, lj, _)| *li == i && *lj == j)
                                .map(|(_, _, v)| v)
                        } else {
                            None
                        };
                        out[j] = Some(region.assign_advice(
                            || "q_parent",
                            self.q_parent[j],
                            0,
                            || match forced {
                                Some(v) => Value::known(v),
                                None => sum,
                            },
                        )?);
                    }
                    self.q_q_add.enable(&mut region, 0)?;
                    self.q_range.enable(&mut region, 0)?;
                    // Disjoint 4-row bands: sibling counts at rows 1,5,9;
                    // parent counts at rows 13,17,21.
                    for j in 0..3 {
                        self.u64_gadget(&mut region, &q_sib[j], 1 + j * 4, &format!("sib_q_{j}"))?;
                        self.u64_gadget(
                            &mut region,
                            &out[j].clone().unwrap(),
                            13 + j * 4,
                            &format!("par_q_{j}"),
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
            out_peers.push(AasmtPeer { h: h_sib, q: q_sib });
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
        known: bool,
        peers: Option<&[AssignedCell<F, F>]>,
        name: &str,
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
                        || witness_value(known, *sib),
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
}

#[derive(Clone, Debug)]
pub struct AasmtCircuit {
    pub witness: Option<AasmtWitness>,
}

impl Circuit<F> for AasmtCircuit {
    type Config = AasmtConfig;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self { witness: None }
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

        AasmtConfig {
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
            instance,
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

        // R6.5-J.3: keep the exact same production synthesis graph in both
        // modes. A `None` witness only changes advice VALUES to unknown; it
        // must never shorten the layout. The placeholder lives for this
        // synthesize call only and derives no value from the real witness.
        let placeholder = if self.witness.is_none() {
            Some(AasmtWitness::for_unknown_layout())
        } else {
            None
        };
        let (w, known) = match &self.witness {
            Some(w) => (w, true),
            None => (placeholder.as_ref().expect("layout placeholder"), false),
        };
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
        let id_src = key_source(&mut layouter, &config, b.id, known)?;
        let tag_src = key_source(&mut layouter, &config, b.tag, known)?;
        let id_bits = config.key_bits(&mut layouter, &id_src, &id_bits_vec, known)?;
        let tag_bits = config.key_bits(&mut layouter, &tag_src, &tag_bits_vec, known)?;

        // Base region: all non-root witness values and leaf contributions.
        let wv = |v: F| witness_value(known, v);
        let base = layouter.assign_region(
            || "base",
            |mut region| {
                let id = id_src.copy_advice(|| "id", &mut region, config.id, 0)?;
                let tag = tag_src.copy_advice(|| "tag", &mut region, config.tag, 0)?;
                let mut assign =
                    |col, v, name: &'static str| region.assign_advice(|| name, col, 0, || v);
                let issuer = assign(config.issuer, wv(b.issuer), "issuer")?;
                let kind = assign(config.kind, wv(F::from(b.kind)), "kind")?;
                let action = assign(config.action, wv(F::from(b.action)), "action")?;
                let budget = assign(config.budget, wv(F::from(b.budget)), "budget")?;
                let epoch = assign(config.epoch, wv(F::from(b.epoch)), "epoch")?;
                let vo = assign(config.version_old, wv(F::from(b.version_old)), "vo")?;
                let vn = assign(config.version_new, wv(F::from(b.version_new)), "vn")?;
                // R6.5-B: system-wide version witness cells. The negative
                // fixture is deliberately disabled in witnessless mode; the
                // region graph must not depend on override values.
                let gvo_val = if known {
                    match w.gv_override {
                        Some((true, v)) => Value::known(v),
                        _ => wv(F::from(w.global_version_old)),
                    }
                } else {
                    Value::unknown()
                };
                let gvn_val = if known {
                    match w.gv_override {
                        Some((false, v)) => Value::known(v),
                        _ => wv(F::from(w.global_version_new)),
                    }
                } else {
                    Value::unknown()
                };
                let gvo = assign(config.global_version_old, gvo_val, "gvo")?;
                let gvn = assign(config.global_version_new, gvn_val, "gvn")?;
                let _reo = assign(
                    config.record_epoch_old,
                    wv(F::from(b.record_epoch_old)),
                    "reo",
                )?;
                // R6.5-J.1: retain the advice cell. It is constrained by the
                // `epoch binding` gate (record_epoch_new == version_new) and is
                // reused by the new-record hash via Word::Copy. Previously the
                // dynamic epoch was also written into a fixed column through
                // Word::Const, binding the VK to one specific witness value.
                let ren = assign(
                    config.record_epoch_new,
                    wv(F::from(b.record_epoch_new)),
                    "ren",
                )?;
                let r_q_old = assign(config.r_q_old, wv(b.r_q_old), "rqo")?;
                let r_q_new = assign(config.r_q_new, wv(b.r_q_new), "rqn")?;
                let status = if known {
                    match w.status_new_override {
                        Some(v) => Value::known(v),
                        None => wv(F::from(if b.kind == 1 { 1 } else { 2 })),
                    }
                } else {
                    Value::unknown()
                };
                let status_new = assign(config.status_new, status, "status_new")?;
                let old_hash = assign(
                    config.old_rec_hash,
                    wv(b.old_record_commitment()),
                    "old_rec_hash",
                )?;
                let old_leaf = assign(config.old_leaf, wv(b.old_leaf_value()), "old_leaf")?;

                // Leaf Q contributions are derived from action/kind/budget
                // cells by q_leaf_q; these assigned cells are their witnesses.
                let old_q: Summary = if b.kind == 1 {
                    [F::ZERO; 4]
                } else {
                    crate::aasmt::record_summary(b.action, b.budget, 1)
                };
                let new_q = crate::aasmt::record_summary(
                    b.action,
                    b.budget,
                    if b.kind == 1 { 1 } else { 2 },
                );
                let mut lqo: [Option<AssignedCell<F, F>>; 4] = core::array::from_fn(|_| None);
                let mut lqn: [Option<AssignedCell<F, F>>; 4] = core::array::from_fn(|_| None);
                for j in 0..4 {
                    lqo[j] = Some(assign(config.leaf_q_old[j], wv(old_q[j]), "lqo")?);
                    lqn[j] = Some(assign(config.leaf_q_new[j], wv(new_q[j]), "lqn")?);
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
                    ren,
                    gvo,
                    gvn,
                    r_q_old,
                    r_q_new,
                    status_new,
                    old_hash,
                    old_leaf,
                    lqo.map(|x| x.unwrap()),
                    lqn.map(|x| x.unwrap()),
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
            ren,
            gvo,
            gvn,
            r_q_old,
            r_q_new,
            status_new,
            old_hash,
            old_leaf,
            leaf_q_old,
            leaf_q_new,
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
                    // R6.5-J.1: use the SAME advice cell that the epoch binding
                    // gate constrains. No witness-dependent fixed assignment.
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
            known,
            None,
            None,
            None,
            "aasmt_old",
        )?;
        let (inner_new_h, q_root_new, _peers_new) = config.walk_aasmt(
            &mut layouter,
            new_leaf,
            leaf_q_new,
            &w.inner_new_path,
            &id_bits,
            known,
            Some(&peers_old),
            if known { w.sibling_q_override } else { None },
            if known { w.parent_q_override } else { None },
            "aasmt_new",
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
                    let forced = if known {
                        match (j, w.arith_q_override, w.b_override) {
                            (7, _, Some(v)) => Some(v),
                            (_, Some(vals), _) => Some(vals[j]),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    qs[j] = Some(match forced {
                        Some(v) => region.assign_advice(
                            || "q_arith_forced",
                            cols[j],
                            0,
                            || Value::known(v),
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
                config.u64_gadget(&mut region, &vo, 0, "v_old")?;
                config.u64_gadget(&mut region, &vn, 4, "v_new")?;
                config.u64_gadget(&mut region, &gvo, 8, "gv_old")?;
                config.u64_gadget(&mut region, &gvn, 12, "gv_new")?;
                Ok(())
            },
        )?;

        let cq_old = {
            let rq = match if known { w.cq_blinding_override } else { None } {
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
            let rq = match if known { w.cq_blinding_override } else { None } {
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
        let agent_old = {
            let words = match if known { w.leaf_version_override } else { None } {
                Some((true, v)) => config.words(
                    &mut layouter,
                    &[
                        Word::Const(agent_leaf_v2_tag()),
                        Word::Copy(&inner_old_h),
                        Word::Copy(&cq_old),
                        Word::Const(v),
                    ],
                    "agent_old_words",
                )?,
                _ => config.words(
                    &mut layouter,
                    &[
                        Word::Const(agent_leaf_v2_tag()),
                        Word::Copy(&inner_old_h),
                        Word::Copy(&cq_old),
                        Word::Copy(&vo),
                    ],
                    "agent_old_words",
                )?,
            };
            config.hash::<4, _>(&mut layouter, words.try_into().unwrap(), "agent_old")?
        };
        let agent_new = {
            let words = match if known { w.leaf_version_override } else { None } {
                Some((false, v)) => config.words(
                    &mut layouter,
                    &[
                        Word::Const(agent_leaf_v2_tag()),
                        Word::Copy(&inner_new_h),
                        Word::Copy(&cq_new),
                        Word::Const(v),
                    ],
                    "agent_new_words",
                )?,
                _ => config.words(
                    &mut layouter,
                    &[
                        Word::Const(agent_leaf_v2_tag()),
                        Word::Copy(&inner_new_h),
                        Word::Copy(&cq_new),
                        Word::Copy(&vn),
                    ],
                    "agent_new_words",
                )?,
            };
            config.hash::<4, _>(&mut layouter, words.try_into().unwrap(), "agent_new")?
        };
        let (global_old, outer_peers_old) = config.walk_outer(
            &mut layouter,
            agent_old,
            &b.outer_path,
            &tag_bits,
            known,
            None,
            "outer_old",
        )?;
        // R6.4-B.1: bind the NEW outer walk's sibling cell at every level to
        // the OLD walk's sibling cell. A tampered outer_new_path (negative-
        // test fixture) now fails the permutation argument even though the
        // published global root is recomputed consistently.
        let outer_new_path = w.outer_new_path.as_deref().unwrap_or(&b.outer_path);
        let (global_new, _outer_peers_new) = config.walk_outer(
            &mut layouter,
            agent_new,
            outer_new_path,
            &tag_bits,
            known,
            Some(&outer_peers_old),
            "outer_new",
        )?;

        // R6.5-B: instances [3]/[4] are the GLOBAL versions (GV), not the
        // target Agent's local versions. Local versions are private witness
        // and bound only inside the V2 Agent leaf + epoch gate.
        for (cell, idx) in [
            (&global_old, 0),
            (&global_new, 1),
            (&c_event, 2),
            (&gvo, 3),
            (&gvn, 4),
            (&cq_old, 5),
            (&cq_new, 6),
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
    config: &AasmtConfig,
    value: F,
    known: bool,
) -> Result<AssignedCell<F, F>, Error> {
    layouter.assign_region(
        || "key_source",
        |mut region| region.assign_advice(|| "key", config.id, 0, || witness_value(known, value)),
    )
}

// ---------------------------------------------------------------------------
// Host-side witness construction (production path for this prototype)
// ---------------------------------------------------------------------------

use crate::aasmt::AasmtTree;
use crate::model::{
    AgentState, EventKind, ModelError, Oracle, RegistryEvent, STATUS_ACTIVE, STATUS_REVOKED,
};

/// Build the AASMT inner tree for one Agent. Leaf hash is the record
/// commitment; leaf summary is derived from that record's own fields.
pub fn aasmt_tree_of(agent: &AgentState) -> AasmtTree {
    // R6.5-B: delegate to the single authoritative constructor so host tree
    // building, state::rebuild and this witness builder cannot diverge.
    AasmtTree::of_agent(agent)
}

/// Build an AASMT witness for one accepted transition.
///
/// R6.5-B.1: host-boundary failures are returned as checkable `ModelError`s
/// instead of panicking. Circuit constraints and public-instance layout are
/// unchanged; only the host builder's failure mode is hardened.
pub fn build_aasmt_witness(
    before: &Oracle,
    after: &Oracle,
    event: &RegistryEvent,
) -> Result<AasmtWitness, ModelError> {
    let tag = event.tag;
    let st0 = before
        .agent(&tag)
        .ok_or_else(|| ModelError::new("WITNESS_AGENT_NOT_IN_BEFORE"))?;
    let st1 = after
        .agent(&tag)
        .ok_or_else(|| ModelError::new("WITNESS_AGENT_NOT_IN_AFTER"))?;
    let tree0 = aasmt_tree_of(st0);
    let tree1 = aasmt_tree_of(st1);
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
        outer_path: crate::f12::aasmt_outer_tree_of_v2(before).path_full(&tag),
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
        crate::aasmt::record_summary(event.action, event.budget, STATUS_ACTIVE)
    };
    let new_leaf_q = crate::aasmt::record_summary(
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
    let w = AasmtWitness::new(base, path0, path1)
        .with_global_versions(before.global_version, after.global_version);
    let inst = w.instance(root0, root1);
    if inst[0] != crate::f12::aasmt_outer_tree_of_v2(before).root() {
        return Err(ModelError::new("WITNESS_OLD_GLOBAL_ROOT_MISMATCH"));
    }
    if inst[1] != crate::f12::aasmt_outer_tree_of_v2(after).root() {
        return Err(ModelError::new("WITNESS_NEW_GLOBAL_ROOT_MISMATCH"));
    }
    if inst[3] != F::from(before.global_version) {
        return Err(ModelError::new("WITNESS_OLD_GV_MISMATCH"));
    }
    if inst[4] != F::from(after.global_version) {
        return Err(ModelError::new("WITNESS_NEW_GV_MISMATCH"));
    }
    Ok(w)
}

/// Circuit-shape metadata for R6.3-E diagnostics. Reads the same
/// `ConstraintSystem` that `keygen_vk` builds; it does not add or relax gates.
#[derive(Debug, Clone, Copy)]
pub struct AasmtCircuitMetadata {
    pub minimum_rows: usize,
    pub advice_columns: usize,
    pub fixed_columns: usize,
    pub instance_columns: usize,
    pub selectors: usize,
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

/// Public diagnostic accessor for the AASMT circuit shape. Halo2 keeps the
/// column counters private, so they are read from its `PinnedConstraintSystem`
/// Debug representation (a read-only view of the same `ConstraintSystem`).
pub fn aasmt_circuit_metadata() -> AasmtCircuitMetadata {
    let mut cs = ConstraintSystem::<F>::default();
    let _ = AasmtCircuit::configure(&mut cs);
    let pinned = format!("{:?}", cs.pinned());
    AasmtCircuitMetadata {
        minimum_rows: cs.minimum_rows(),
        advice_columns: pinned_count(&pinned, "num_advice_columns"),
        fixed_columns: pinned_count(&pinned, "num_fixed_columns"),
        instance_columns: pinned_count(&pinned, "num_instance_columns"),
        selectors: pinned_count(&pinned, "num_selectors"),
        blinding_factors: cs.blinding_factors(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::f12::apply_event;
    use crate::model::{EventKind, Oracle, RegistryEvent, ACTION_EXPORT};
    use halo2_proofs::dev::{MockProver, VerifyFailure};

    // MockProver needs a domain larger than the AASMT circuit's row count.
    // The real keygen/proof feasibility is checked separately at K=17/K=18.
    const K: u32 = 18;

    pub(super) fn ev(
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

    pub(super) fn register_scenario() -> (AasmtWitness, Vec<F>) {
        let mut oracle = Oracle::new();
        apply_event(
            &mut oracle,
            &ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0),
        )
        .unwrap();
        let before = oracle.clone();
        let e = ev(EventKind::Register, 2, 11, 7, ACTION_EXPORT, 5, 1);
        apply_event(&mut oracle, &e).unwrap();
        let w = build_aasmt_witness(&before, &oracle, &e).unwrap();
        let t0 = aasmt_tree_of(before.agent(&F::from(7u64)).unwrap());
        let t1 = aasmt_tree_of(oracle.agent(&F::from(7u64)).unwrap());
        let inst = w.instance(t0.root().0, t1.root().0);
        (w, inst)
    }

    pub(super) fn revoke_scenario() -> (AasmtWitness, Vec<F>) {
        let mut oracle = Oracle::new();
        apply_event(
            &mut oracle,
            &ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0),
        )
        .unwrap();
        apply_event(
            &mut oracle,
            &ev(EventKind::Register, 2, 11, 7, ACTION_EXPORT, 5, 1),
        )
        .unwrap();
        let before = oracle.clone();
        let e = ev(EventKind::Revoke, 1, 10, 7, ACTION_EXPORT, 10, 2);
        apply_event(&mut oracle, &e).unwrap();
        let w = build_aasmt_witness(&before, &oracle, &e).unwrap();
        let t0 = aasmt_tree_of(before.agent(&F::from(7u64)).unwrap());
        let t1 = aasmt_tree_of(oracle.agent(&F::from(7u64)).unwrap());
        let inst = w.instance(t0.root().0, t1.root().0);
        (w, inst)
    }

    fn mock_ok(w: &AasmtWitness, inst: &[F]) -> bool {
        let prover = MockProver::run(
            K,
            &AasmtCircuit {
                witness: Some(w.clone()),
            },
            vec![inst.to_vec()],
        )
        .expect("mock run");
        match prover.verify() {
            Ok(()) => true,
            Err(f) => {
                eprintln!("mock failures ({}): {f:#?}", f.len());
                false
            }
        }
    }

    fn mock_failures(w: &AasmtWitness, inst: &[F]) -> Vec<VerifyFailure> {
        MockProver::run(
            K,
            &AasmtCircuit {
                witness: Some(w.clone()),
            },
            vec![inst.to_vec()],
        )
        .expect("mock run")
        .verify()
        .err()
        .unwrap_or_default()
    }

    fn has_permutation(f: &[VerifyFailure]) -> bool {
        f.iter()
            .any(|x| matches!(x, VerifyFailure::Permutation { .. }))
    }

    fn has_lookup(f: &[VerifyFailure]) -> bool {
        f.iter().any(|x| matches!(x, VerifyFailure::Lookup { .. }))
    }

    fn has_gate(f: &[VerifyFailure]) -> bool {
        f.iter()
            .any(|x| matches!(x, VerifyFailure::ConstraintNotSatisfied { .. }))
    }

    /// R6.4-B.1 malicious witness: ONLY the NEW outer path's siblings at
    /// `levels` are replaced by arbitrary field values, modelling unauthorised
    /// changes to sibling Agent subtrees. All inner-AASMT paths, C_Q openings,
    /// event digest and version values stay honest. The published NEW global
    /// root is recomputed from the tampered path, so the ONLY inconsistency is
    /// the outer sibling divergence the fix must reject.
    fn outer_tamper_scenario(levels: &[usize]) -> (AasmtWitness, Vec<F>) {
        let (mut w, _honest_inst) = register_scenario();
        let mut tampered = w.base.outer_path.clone();
        for &level in levels {
            let (sib, dir) = tampered[level];
            tampered[level] = (sib + F::ONE, dir);
        }
        w.outer_new_path = Some(tampered);

        let fold = AasmtTree::new();
        let oq = if w.base.kind == 1 {
            [F::ZERO; 4]
        } else {
            crate::aasmt::record_summary(w.base.action, w.base.budget, STATUS_ACTIVE)
        };
        let nq = crate::aasmt::record_summary(
            w.base.action,
            w.base.budget,
            if w.base.kind == 1 {
                STATUS_ACTIVE
            } else {
                STATUS_REVOKED
            },
        );
        let old_h = fold.fold(w.base.old_leaf_value(), oq, &w.inner_old_path).0;
        let new_h = fold
            .fold(w.base.new_record_commitment(), nq, &w.inner_new_path)
            .0;
        let inst = w.instance(old_h, new_h);
        (w, inst)
    }

    /// R6.4-B.1.1: concrete Agent-B subtree attack. Agent A (tag 7) performs a
    /// legal REGISTER; Agent B (tag 8) independently performs a legal REGISTER
    /// that changes B's real inner root and aggregate commitment, hence B's
    /// real outer leaf. A's NEW outer path is replaced by the genuine sibling
    /// path taken from the AFTER-B outer tree at A's key position. The tampered
    /// sibling is therefore a real Poseidon subtree root containing B's changed
    /// state — not an arbitrary `sib + 1`. The published NEW global root is
    /// recomputed from A's honest NEW leaf folded along that real path.
    ///
    /// Returns (witness, instances, divergence_level, changed_levels).
    fn concrete_agent_b_tamper_scenario() -> (AasmtWitness, Vec<F>, usize, Vec<usize>) {
        use crate::f12::{aasmt_agent_leaf_v2, aasmt_outer_tree_of_v2};
        use crate::smt::full_key_bit;

        let tag_a = F::from(7u64);
        let tag_b = F::from(8u64);

        // before: A and B both already initialised (Genesis is host-side).
        let mut oracle = Oracle::new();
        apply_event(
            &mut oracle,
            &ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0),
        )
        .unwrap();
        apply_event(
            &mut oracle,
            &ev(EventKind::Register, 1, 20, 8, ACTION_EXPORT, 10, 0),
        )
        .unwrap();
        let before = oracle.clone();

        // A's honest REGISTER transition.
        let e_a = ev(EventKind::Register, 2, 11, 7, ACTION_EXPORT, 5, 1);
        let mut after_a = before.clone();
        apply_event(&mut after_a, &e_a).unwrap();
        let w = build_aasmt_witness(&before, &after_a, &e_a).unwrap();

        // B's independent legal REGISTER on a separate branch from `before`;
        // A is untouched here.
        let e_b = ev(EventKind::Register, 2, 21, 8, ACTION_EXPORT, 7, 1);
        let mut after_b = before.clone();
        apply_event(&mut after_b, &e_b).unwrap();

        // Real outer-layer divergence: find the highest key bit where A and B
        // differ; at that level A's sibling subtree contains B's leaf.
        let tree = aasmt_outer_tree_of_v2(&before);
        let ka = tree.key_of(&tag_a);
        let kb = tree.key_of(&tag_b);
        let divergence = (0..AASMT_LEVELS)
            .rev()
            .find(|&i| full_key_bit(&ka, i) != full_key_bit(&kb, i))
            .expect("A and B must differ at some key bit");

        // Honest OLD path (from the outer tree A witness was built on) and the
        // attacker's NEW path (from the AFTER-B outer tree at A's position).
        let honest_path = aasmt_outer_tree_of_v2(&before).path_full(&tag_a);
        let malicious_path = aasmt_outer_tree_of_v2(&after_b).path_full(&tag_a);
        assert_eq!(honest_path.len(), AASMT_LEVELS);
        assert_eq!(malicious_path.len(), AASMT_LEVELS);

        // The sibling hashes must actually differ at the divergence level:
        // this proves the injected values are B's REAL post-change subtree.
        let changed: Vec<usize> = (0..AASMT_LEVELS)
            .filter(|&i| honest_path[i].0 != malicious_path[i].0)
            .collect();
        assert!(
            changed.contains(&divergence),
            "B's real state change must alter A's sibling at divergence level {divergence}; changed={changed:?}"
        );

        // Verify the injected sibling is a genuine subtree root: folding B's
        // OLD leaf along the honest path and B's NEW leaf along the malicious
        // path must each reconstruct the respective real outer tree roots.
        let leaf_b_old = aasmt_agent_leaf_v2(before.agent(&tag_b).unwrap());
        let leaf_b_new = aasmt_agent_leaf_v2(after_b.agent(&tag_b).unwrap());
        assert_ne!(leaf_b_old, leaf_b_new, "B's real V2 outer leaf must change");
        // B's honest sibling path at its own position reconstructs the real
        // AFTER-B root — confirming malicious_path's siblings are real nodes.
        let path_b_new = aasmt_outer_tree_of_v2(&after_b).path_full(&tag_b);
        assert_eq!(
            aasmt_outer_tree_of_v2(&after_b).fold_path(leaf_b_new, &path_b_new),
            aasmt_outer_tree_of_v2(&after_b).root(),
            "B's changed V2 leaf must fold to the real AFTER-B outer root"
        );

        let mut w_tampered = w.clone();
        w_tampered.outer_new_path = Some(malicious_path);

        // Recompute public inputs from A's honest NEW leaf folded along the
        // real AFTER-B sibling path.
        let fold = AasmtTree::new();
        let oq = if w_tampered.base.kind == 1 {
            [F::ZERO; 4]
        } else {
            crate::aasmt::record_summary(
                w_tampered.base.action,
                w_tampered.base.budget,
                STATUS_ACTIVE,
            )
        };
        let nq = crate::aasmt::record_summary(
            w_tampered.base.action,
            w_tampered.base.budget,
            if w_tampered.base.kind == 1 {
                STATUS_ACTIVE
            } else {
                STATUS_REVOKED
            },
        );
        let old_h = fold
            .fold(
                w_tampered.base.old_leaf_value(),
                oq,
                &w_tampered.inner_old_path,
            )
            .0;
        let new_h = fold
            .fold(
                w_tampered.base.new_record_commitment(),
                nq,
                &w_tampered.inner_new_path,
            )
            .0;
        let inst = w_tampered.instance(old_h, new_h);
        (w_tampered, inst, divergence, changed)
    }

    // --- R6.5-J.3 witnessless layout placeholder -------------------------

    #[test]
    fn j3_without_witnesses_clears_witness() {
        let (w, _) = register_scenario();
        let filled = AasmtCircuit { witness: Some(w) };
        let wl = filled.without_witnesses();
        assert!(wl.witness.is_none(), "J.3 must keep witness=None");
    }

    #[test]
    fn j3_unknown_layout_placeholder_has_full_shape() {
        let p = AasmtWitness::for_unknown_layout();
        assert_eq!(p.inner_old_path.len(), AASMT_LEVELS);
        assert_eq!(p.inner_new_path.len(), AASMT_LEVELS);
        assert_eq!(p.base.outer_path.len(), AASMT_LEVELS);
        assert!(p.outer_new_path.is_none());
        assert!(p.sibling_q_override.is_none());
        assert!(p.parent_q_override.is_none());
        assert!(p.arith_q_override.is_none());
        assert!(p.cq_blinding_override.is_none());
        assert!(p.b_override.is_none());
        assert!(p.status_new_override.is_none());
        assert!(p.gv_override.is_none());
        assert!(p.leaf_version_override.is_none());
        assert!(p.base.old_leaf_override.is_none());
    }

    #[test]
    fn j3_filled_witness_shape_and_values_unchanged() {
        let (w, inst) = register_scenario();
        assert_eq!(w.base.kind, 1);
        assert_eq!(w.base.action, ACTION_EXPORT);
        assert_eq!(w.inner_old_path.len(), AASMT_LEVELS);
        assert_eq!(w.inner_new_path.len(), AASMT_LEVELS);
        assert_eq!(w.base.outer_path.len(), AASMT_LEVELS);
        assert_eq!(w.base.record_epoch_new, w.base.version_new);
        assert_eq!(inst.len(), 7);
        assert!(mock_ok(&w, &inst), "filled REGISTER must remain valid");
    }

    // --- R6.4-B.1 minimal outer-path binding tests -----------------------
    // Task A recorded (pre-fix, git parent c103e41): outer_tamper_scenario(&[0])
    // returned mock_ok=true with 0 failures -> the vulnerability is real and
    // reproducible. The same constructor is reused below after the fix.

    #[test]
    fn b1_honest_register_passes() {
        let (w, inst) = register_scenario();
        assert!(mock_ok(&w, &inst), "B1 honest REGISTER must pass: {:?}", w);
    }

    #[test]
    fn b2_honest_revoke_passes() {
        let (w, inst) = revoke_scenario();
        assert!(mock_ok(&w, &inst), "B2 honest REVOKE must pass: {:?}", w);
    }

    #[test]
    fn b3_single_outer_sibling_tamper_is_rejected() {
        let (w, inst) = outer_tamper_scenario(&[0]);
        let f = mock_failures(&w, &inst);
        assert!(
            has_permutation(&f),
            "B3 single outer sibling tamper must be rejected by equality: {f:?}"
        );
    }

    #[test]
    fn b4_multi_level_outer_sibling_tamper_is_rejected() {
        let (w, inst) = outer_tamper_scenario(&[0, 7, 63, 128]);
        let f = mock_failures(&w, &inst);
        let perm_count = f
            .iter()
            .filter(|x| matches!(x, VerifyFailure::Permutation { .. }))
            .count();
        assert!(
            has_permutation(&f),
            "B4 multi-level outer sibling tamper must be rejected: {f:?}"
        );
        // All four tampered levels must surface as permutation failures.
        assert!(
            perm_count >= 4,
            "B4 expected >=4 permutation failures (one per tampered level), got {perm_count}: {f:?}"
        );
    }

    // --- R6.4-B.1.1 concrete Agent-B subtree attack ----------------------

    #[test]
    fn b1_1_concrete_agent_b_subtree_attack_is_rejected() {
        let (w, inst, divergence, changed) = concrete_agent_b_tamper_scenario();
        // The injected siblings are B's REAL post-change subtree nodes, and
        // the divergence level (highest differing tag-key bit) must be among
        // the changed levels.
        assert!(
            changed.contains(&divergence),
            "divergence level {divergence} must be tampered: {changed:?}"
        );
        println!(
            "B1.1: A(tag7)/B(tag8) divergence_level={divergence}, changed_levels={changed:?}, changed_count={}",
            changed.len()
        );
        let f = mock_failures(&w, &inst);
        assert!(
            has_permutation(&f),
            "B.1.1 concrete Agent-B subtree attack must be rejected: {f:?}"
        );
    }

    #[test]
    fn d_t1_register_path_summary_binds_arithmetic_and_cq() {
        let (w, inst) = register_scenario();
        assert!(mock_ok(&w, &inst), "honest REGISTER must pass: {:?}", w);
    }

    #[test]
    fn d_t2_revoke_path_summary_binds_arithmetic_and_cq() {
        let (w, inst) = revoke_scenario();
        assert!(mock_ok(&w, &inst), "honest REVOKE must pass: {:?}", w);
    }

    #[test]
    fn d_t3_fresh_new_blinding_is_not_an_attack() {
        let (mut w, _) = register_scenario();
        // Change only the new blinding and recompute the instance honestly.
        w.base.r_q_new = F::from(987654321u64);
        let fold = AasmtTree::new();
        let oq = if w.base.kind == 1 {
            [F::ZERO; 4]
        } else {
            crate::aasmt::record_summary(w.base.action, w.base.budget, STATUS_ACTIVE)
        };
        let nq = crate::aasmt::record_summary(
            w.base.action,
            w.base.budget,
            if w.base.kind == 1 {
                STATUS_ACTIVE
            } else {
                STATUS_REVOKED
            },
        );
        let old_h = fold.fold(w.base.old_leaf_value(), oq, &w.inner_old_path).0;
        let new_h = fold
            .fold(w.base.new_record_commitment(), nq, &w.inner_new_path)
            .0;
        let inst = w.instance(old_h, new_h);
        assert!(mock_ok(&w, &inst), "rerandomized C_Q_new must remain valid");
    }

    #[test]
    fn d_n1_inner_sibling_q_tampered_is_rejected() {
        let (mut w, inst) = register_scenario();
        let q = w.inner_new_path[0].1[0];
        w.sibling_q_override = Some((0, 0, q + F::ONE));
        let f = mock_failures(&w, &inst);
        assert!(has_permutation(&f), "sibling Q equality must reject: {f:?}");
    }

    #[test]
    fn d_n2_parent_summary_above_u64_max_is_rejected() {
        let (mut w, inst) = register_scenario();
        // 2^64 is a valid field element but not a valid u64; the limb
        // recombination gate cannot express it with four 16-bit limbs.
        w.parent_q_override = Some((0, 0, F::from_u128(1u128 << 64)));
        let f = mock_failures(&w, &inst);
        assert!(
            !f.is_empty() && (has_lookup(&f) || has_gate(&f)),
            "out-of-u64 parent summary must reject: {f:?}"
        );
    }

    #[test]
    fn d_n3_two_u64_children_overflowing_add_is_rejected() {
        let (mut w, inst) = register_scenario();
        // u64::MAX + 1 wraps to 2^64 in the field. The declared parent is
        // exactly that wrapped value; parent range must reject it.
        let wrapped = F::from(u64::MAX) + F::ONE;
        w.parent_q_override = Some((0, 0, wrapped));
        let f = mock_failures(&w, &inst);
        assert!(
            !f.is_empty() && (has_lookup(&f) || has_gate(&f)),
            "wrapped parent sum must reject: {f:?}"
        );
    }

    #[test]
    fn d_n4_forged_cq_opening_is_rejected() {
        let (mut w, inst) = register_scenario();
        w.cq_blinding_override = Some((true, F::from(424242u64)));
        let f = mock_failures(&w, &inst);
        assert!(has_permutation(&f), "forged C_Q opening must reject: {f:?}");
    }

    #[test]
    fn d_n5_path_and_arithmetic_witness_divergence_is_rejected() {
        let (mut w, inst) = register_scenario();
        let mut vals = [F::ZERO; 8];
        vals[4] = F::from(w.base.c_e_new) + F::ONE;
        // Fill the remaining slots from the honest path summary so the only
        // difference is the arithmetic copy source.
        vals[0] = F::from(w.base.c_e_old);
        vals[1] = F::from(w.base.c_d_old);
        vals[2] = F::from(w.base.c_r_old);
        vals[3] = F::from(w.base.b_old);
        vals[5] = F::from(w.base.c_d_new);
        vals[6] = F::from(w.base.c_r_new);
        vals[7] = F::from(w.base.b_new);
        w.arith_q_override = Some(vals);
        let f = mock_failures(&w, &inst);
        assert!(
            !f.is_empty(),
            "divergent arithmetic witness must reject: {f:?}"
        );
    }

    #[test]
    fn d_n6_b_101_and_modular_wrap_are_rejected() {
        let (mut w, inst) = register_scenario();
        w.b_override = Some(F::from(101u64));
        let f = mock_failures(&w, &inst);
        assert!(has_lookup(&f) || has_gate(&f), "B=101 must reject: {f:?}");

        let (mut w2, inst2) = register_scenario();
        w2.b_override = Some(-F::ONE); // p-1, would wrap in field arithmetic
        let f2 = mock_failures(&w2, &inst2);
        assert!(!f2.is_empty(), "modular-wrapped B must reject: {f2:?}");
    }

    #[test]
    fn d_n7_status_new_inconsistent_with_kind_is_rejected() {
        let (mut w, inst) = register_scenario();
        w.status_new_override = Some(F::from(2u64)); // kind=1 (REGISTER)
        let f = mock_failures(&w, &inst);
        assert!(
            has_gate(&f) || has_permutation(&f),
            "status_new != kind must reject: {f:?}"
        );
    }
}

/// R6.5-B: unified global-state prototype tests. These validate that
/// A REGISTER -> B REGISTER -> A REVOKE -> B REGISTER forms ONE global chain
/// with continuous (R_global, GV), that each Agent's local version advances
/// independently, and that version/root divergences are rejected. All checks
/// are MockProver / host-side only: NO real proving pipeline.
#[cfg(test)]
mod r65b_tests {
    use super::tests::ev;
    use super::*;
    use crate::f12::{aasmt_agent_leaf_v2, aasmt_outer_tree_of_v2, apply_event, apply_event_v2};
    use crate::model::{
        EventKind, GrantRecord, Oracle, ACTION_DELETE, ACTION_EXPORT, STATUS_ACTIVE,
    };
    use halo2_proofs::dev::MockProver;

    const K: u32 = 18;

    fn mock_run(w: &AasmtWitness, inst: &[F]) -> bool {
        // Reuse the same domain size as the frozen AASMT tests.
        let prover = MockProver::run(
            K,
            &AasmtCircuit {
                witness: Some(w.clone()),
            },
            vec![inst.to_vec()],
        )
        .expect("mock run");
        prover.verify().is_ok()
    }

    fn mock_err(w: &AasmtWitness, inst: &[F]) -> Vec<halo2_proofs::dev::VerifyFailure> {
        MockProver::run(
            K,
            &AasmtCircuit {
                witness: Some(w.clone()),
            },
            vec![inst.to_vec()],
        )
        .expect("mock run")
        .verify()
        .err()
        .unwrap_or_default()
    }

    fn assert_rejected(label: &str, w: &AasmtWitness, inst: &[F]) {
        let f = mock_err(w, inst);
        assert!(!f.is_empty(), "{label} must be rejected: {f:?}");
    }

    /// Honest A REGISTER from Genesis, returned together with both snapshots.
    fn honest_step() -> (Oracle, Oracle, RegistryEvent, AasmtWitness, Vec<F>) {
        let before = genesis();
        let event = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0);
        let mut after = before.clone();
        apply_event_v2(&mut after, &event).unwrap();
        let (w, inst) = step(&before, &after, &event);
        (before, after, event, w, inst)
    }

    /// Authoritative AASMT inner roots for the target Agent of one step.
    fn step_roots(before: &Oracle, after: &Oracle, event: &RegistryEvent) -> (F, F) {
        (
            aasmt_tree_of(before.agent(&event.tag).unwrap()).root().0,
            aasmt_tree_of(after.agent(&event.tag).unwrap()).root().0,
        )
    }

    /// Fold a (possibly tampered) witness' inner paths exactly as the circuit
    /// does, so a negative fixture can publish a self-consistent but
    /// host-divergent root and be detected at the authority layer.
    fn fold_witness_roots(w: &AasmtWitness) -> (F, F) {
        let tree = AasmtTree::new();
        let old_q = if w.base.kind == 1 {
            [F::ZERO; 4]
        } else {
            crate::aasmt::record_summary(w.base.action, w.base.budget, STATUS_ACTIVE)
        };
        let new_q = crate::aasmt::record_summary(
            w.base.action,
            w.base.budget,
            if w.base.kind == 1 {
                STATUS_ACTIVE
            } else {
                STATUS_REVOKED
            },
        );
        (
            tree.fold(w.base.old_leaf_value(), old_q, &w.inner_old_path)
                .0,
            tree.fold(w.base.new_record_commitment(), new_q, &w.inner_new_path)
                .0,
        )
    }

    /// Genesis: pre-enrol A(tag7), B(tag8), both local version 0, GV=0.
    fn genesis() -> Oracle {
        let mut o = Oracle::new();
        o.enroll_agent(F::from(7u64)).unwrap();
        o.enroll_agent(F::from(8u64)).unwrap();
        o.seal_genesis().unwrap();
        assert!(o.genesis_sealed());
        assert_eq!(o.global_version(), 0);
        assert_eq!(o.agent(&F::from(7u64)).unwrap().version, 0);
        assert_eq!(o.agent(&F::from(8u64)).unwrap().version, 0);
        o
    }

    /// Build a witness from an EXPLICIT before/after pair. The snapshots must
    /// be the same objects used by the caller: `register/revoke` resample the
    /// aggregate blinding, so re-applying the same event a second time would
    /// create a different C_Q and break root continuity.
    fn step(before: &Oracle, after: &Oracle, e: &RegistryEvent) -> (AasmtWitness, Vec<F>) {
        let w = build_aasmt_witness(before, after, e).unwrap();
        let t_old = aasmt_tree_of(before.agent(&e.tag).unwrap());
        let t_new = aasmt_tree_of(after.agent(&e.tag).unwrap());
        let inst = w.instance(t_old.root().0, t_new.root().0);
        (w, inst)
    }

    /// The core acceptance test: A/B/A/B interleaved updates form one chain.
    #[test]
    fn r65b_t1_four_step_interleaved_global_chain() {
        let o0 = genesis();
        let tag_a = F::from(7u64);
        let tag_b = F::from(8u64);

        // Step 1: A REGISTER (GV 0->1, A local 0->1, B unchanged).
        // The SAME post-state snapshot is reused by the next step; re-applying
        // the event would resample the blinding and create a different C_Q.
        let e1 = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0);
        let mut o1 = o0.clone();
        apply_event_v2(&mut o1, &e1).unwrap();
        let (w1, i1) = step(&o0, &o1, &e1);
        assert!(mock_run(&w1, &i1), "step1 honest must pass");
        assert_eq!((i1[3], i1[4]), (F::from(0u64), F::from(1u64)));
        assert_eq!(o1.global_version(), 1);
        assert_eq!(o1.agent(&tag_a).unwrap().version, 1);
        assert_eq!(o1.agent(&tag_b).unwrap().version, 0);
        let b_leaf_before = aasmt_agent_leaf_v2(o0.agent(&tag_b).unwrap());
        let b_leaf_after1 = aasmt_agent_leaf_v2(o1.agent(&tag_b).unwrap());
        assert_eq!(
            b_leaf_before, b_leaf_after1,
            "non-target B leaf must not change"
        );

        // Step 2: B REGISTER (GV 1->2, B local 0->1, A unchanged).
        let e2 = ev(EventKind::Register, 1, 20, 8, ACTION_EXPORT, 7, 0);
        let mut o2 = o1.clone();
        apply_event_v2(&mut o2, &e2).unwrap();
        let (w2, i2) = step(&o1, &o2, &e2);
        assert!(mock_run(&w2, &i2), "step2 honest must pass");
        assert_eq!((i2[3], i2[4]), (F::from(1u64), F::from(2u64)));
        assert_eq!(i2[0], i1[1], "step2 old root must equal step1 new root");
        assert_eq!(o2.global_version(), 2);
        assert_eq!(o2.agent(&tag_a).unwrap().version, 1);
        assert_eq!(o2.agent(&tag_b).unwrap().version, 1);
        let a_leaf_after1 = aasmt_agent_leaf_v2(o1.agent(&tag_a).unwrap());
        let a_leaf_after2 = aasmt_agent_leaf_v2(o2.agent(&tag_a).unwrap());
        assert_eq!(
            a_leaf_after1, a_leaf_after2,
            "non-target A leaf must not change"
        );

        // Step 3: A REVOKE (GV 2->3, A local 1->2, B unchanged).
        let e3 = ev(EventKind::Revoke, 1, 10, 7, ACTION_EXPORT, 10, 1);
        let mut o3 = o2.clone();
        apply_event_v2(&mut o3, &e3).unwrap();
        let (w3, i3) = step(&o2, &o3, &e3);
        assert!(mock_run(&w3, &i3), "step3 honest must pass");
        assert_eq!((i3[3], i3[4]), (F::from(2u64), F::from(3u64)));
        assert_eq!(i3[0], i2[1], "step3 old root must equal step2 new root");
        assert_eq!(o3.global_version(), 3);
        assert_eq!(o3.agent(&tag_a).unwrap().version, 2);
        assert_eq!(o3.agent(&tag_b).unwrap().version, 1);

        // Step 4: B REGISTER (GV 3->4, B local 1->2, A unchanged).
        // Same ACTION as B's first grant, so policy P (per-Agent EXPORT/DELETE
        // mutual exclusion) still holds; this is the model-P boundary.
        let e4 = ev(EventKind::Register, 2, 21, 8, ACTION_EXPORT, 5, 1);
        let mut o4 = o3.clone();
        apply_event_v2(&mut o4, &e4).unwrap();
        let (w4, i4) = step(&o3, &o4, &e4);
        assert!(mock_run(&w4, &i4), "step4 honest must pass");
        assert_eq!((i4[3], i4[4]), (F::from(3u64), F::from(4u64)));
        assert_eq!(i4[0], i3[1], "step4 old root must equal step3 new root");
        assert_eq!(o4.global_version(), 4);
        assert_eq!(o4.agent(&tag_a).unwrap().version, 2);
        assert_eq!(o4.agent(&tag_b).unwrap().version, 2);

        // Host authority: the final published root equals a from-scratch
        // authoritative V2 rebuild of the final Oracle.
        assert_eq!(
            i4[1],
            aasmt_outer_tree_of_v2(&o4).root(),
            "final new root must equal authoritative rebuild"
        );
        println!("R6.5-B A/B/A/B chain: GV 0->1->2->3->4, local A=2 B=2, root continuous");
    }

    /// GV public instance [3]/[4] must match the circuit GV witness cell.
    #[test]
    fn r65b_t2_gv_instance_witness_mismatch_rejected() {
        let o0 = genesis();
        let e1 = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0);
        let mut o1 = o0.clone();
        apply_event_v2(&mut o1, &e1).unwrap();
        let (w, inst) = step(&o0, &o1, &e1);
        let mut w_bad = w.clone();
        w_bad.gv_override = Some((true, F::from(999u64)));
        let f = mock_err(&w_bad, &inst);
        assert!(
            !f.is_empty(),
            "GV witness != instance [3] must reject: {f:?}"
        );
    }

    /// Local version feeding the Agent leaf must be the same cell as the
    /// arithmetic-gate local version; a divergent leaf version is rejected.
    #[test]
    fn r65b_t3_leaf_local_version_mismatch_rejected() {
        let o0 = genesis();
        let e1 = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0);
        let mut o1 = o0.clone();
        apply_event_v2(&mut o1, &e1).unwrap();
        let (w, inst) = step(&o0, &o1, &e1);
        let mut w_bad = w.clone();
        w_bad.leaf_version_override = Some((false, F::from(777u64)));
        let f = mock_err(&w_bad, &inst);
        assert!(
            !f.is_empty(),
            "leaf local version != arithmetic version must reject: {f:?}"
        );
    }

    /// Host-side (no proof): Genesis validation rejects an incoherent roster.
    #[test]
    fn r65b_t4_genesis_validation_and_enrol_boundary() {
        let mut o = Oracle::new();
        o.enroll_agent(F::from(7u64)).unwrap();
        assert!(o.validate_genesis().is_ok());
        // Double enrol must be rejected.
        assert!(o.enroll_agent(F::from(7u64)).is_err());
        // Global version not zero at genesis -> rejected.
        o.global_version = 1;
        assert!(o.validate_genesis().is_err());
    }

    /// Host-side: rejected events must not change global/local versions.
    #[test]
    fn r65b_t5_rejected_event_leaves_versions_unchanged() {
        let mut o = genesis();
        // Duplicate envelope digest check: tampered digest is rejected.
        let e = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0);
        let bad_digest = e.digest() + F::ONE;
        assert!(o.register_v2(&e, bad_digest).is_err());
        assert_eq!(o.global_version(), 0);
        assert_eq!(o.agent(&F::from(7u64)).unwrap().version, 0);
    }

    // --- R6.5-B mandatory negative matrix: N01..N16 -----------------------
    // Layer labels in the report are authoritative: MockProver cases prove a
    // circuit constraint; host/model cases prove a state-machine or authority
    // boundary that is deliberately NOT delegated to the circuit.

    /// N01: target Agent local version reset (v_new = v_old) must be rejected.
    #[test]
    fn r65b_n01_target_local_version_reset_rejected() {
        let (before, after, event, mut w, _) = honest_step();
        w.base.version_new = w.base.version_old;
        let (ro, rn) = step_roots(&before, &after, &event);
        let inst = w.instance(ro, rn);
        assert_rejected("N01 local version reset", &w, &inst);
    }

    /// N02: replacing a NON-target Agent's local version changes its outer
    /// leaf; the new outer sibling must no longer match the old one.
    #[test]
    fn r65b_n02_non_target_local_version_swap_rejected() {
        let (before, after, event, mut w, _) = honest_step();
        let tag_b = F::from(8u64);
        let mut after_bad = after.clone();
        let b_state = after_bad
            .agents
            .values_mut()
            .find(|s| s.tag == tag_b)
            .expect("B enrolled");
        b_state.version = 42;
        assert_ne!(
            aasmt_agent_leaf_v2(after.agent(&tag_b).unwrap()),
            aasmt_agent_leaf_v2(after_bad.agent(&tag_b).unwrap()),
            "non-target B leaf must change under local-version substitution"
        );
        w.outer_new_path = Some(aasmt_outer_tree_of_v2(&after_bad).path_full(&event.tag));
        let (ro, rn) = step_roots(&before, &after, &event);
        let inst = w.instance(ro, rn);
        assert_rejected("N02 non-target local version swap", &w, &inst);
    }

    /// N03: local u64::MAX cannot increment. Model layer rejects atomically;
    /// the circuit gate rejects a field-level wrap attempt.
    #[test]
    fn r65b_n03_local_version_u64_overflow_rejected() {
        let mut o = genesis();
        let tag_a = F::from(7u64);
        o.agents
            .values_mut()
            .find(|s| s.tag == tag_a)
            .unwrap()
            .version = u64::MAX;
        let e = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, u64::MAX);
        let err = o.register_v2(&e, e.digest()).unwrap_err();
        assert_eq!(err.reason, "LOCAL_VERSION_OVERFLOW");
        assert_eq!(o.global_version(), 0);
        assert_eq!(o.agent(&tag_a).unwrap().version, u64::MAX);

        let (before, after, event, mut w, _) = honest_step();
        w.base.version_old = u64::MAX;
        w.base.version_new = 0;
        let (ro, rn) = step_roots(&before, &after, &event);
        let inst = w.instance(ro, rn);
        assert_rejected("N03 local version wrap", &w, &inst);
    }

    /// N04: GV_new = GV_old must be rejected by the global increment gate.
    #[test]
    fn r65b_n04_global_version_not_incremented_rejected() {
        let (before, after, event, mut w, _) = honest_step();
        w.global_version_new = w.global_version_old;
        let (ro, rn) = step_roots(&before, &after, &event);
        let mut inst = w.instance(ro, rn);
        inst[4] = F::from(w.global_version_new);
        assert_rejected("N04 GV not incremented", &w, &inst);
    }

    /// N05: GV_old+2 skip must be rejected.
    #[test]
    fn r65b_n05_global_version_skip_rejected() {
        let (before, after, event, mut w, _) = honest_step();
        w.global_version_new = w.global_version_old + 2;
        let (ro, rn) = step_roots(&before, &after, &event);
        let mut inst = w.instance(ro, rn);
        inst[4] = F::from(w.global_version_new);
        assert_rejected("N05 GV skip", &w, &inst);
    }

    /// N06: a non-canonical / wrapped GV cell (2^64) must be rejected.
    #[test]
    fn r65b_n06_global_version_u64_overflow_rejected() {
        let (before, after, event, mut w, _) = honest_step();
        let wrapped = F::from(u64::MAX) + F::ONE;
        w.gv_override = Some((true, wrapped));
        let (ro, rn) = step_roots(&before, &after, &event);
        let mut inst = w.instance(ro, rn);
        inst[3] = wrapped;
        assert_rejected("N06 GV modular wrap", &w, &inst);
    }

    /// N09: a self-consistent but host-divergent AASMT root is detectable at
    /// the authority layer before any proof is accepted.
    #[test]
    fn r65b_n09_leaf_aasmt_root_host_rebuild_mismatch() {
        let (_, _, _, mut w, honest) = honest_step();
        w.inner_old_path[0].0 += F::ONE;
        let (ro, rn) = fold_witness_roots(&w);
        let inst = w.instance(ro, rn);
        assert_ne!(
            inst[0], honest[0],
            "host must detect an AASMT root that diverges from authoritative rebuild"
        );
    }

    /// N10: a C_Q opening that disagrees with the instance / Agent leaf must
    /// be rejected.
    #[test]
    fn r65b_n10_leaf_cq_opening_mismatch_rejected() {
        let (_, _, _, mut w, inst) = honest_step();
        w.cq_blinding_override = Some((true, F::from(4242u64)));
        assert_rejected("N10 C_Q opening mismatch", &w, &inst);
    }

    /// N11: changing a non-target Agent's state changes outer siblings at one
    /// or more levels; the B.1 equality gate is the rejecting layer.
    #[test]
    fn r65b_n11_non_target_sibling_tamper_detected() {
        let (_, after, event, _, _) = honest_step();
        let tag_b = F::from(8u64);
        let mut after_bad = after.clone();
        after_bad
            .agents
            .values_mut()
            .find(|s| s.tag == tag_b)
            .unwrap()
            .aggregate
            .c_e = 1;
        let good = aasmt_outer_tree_of_v2(&after).path_full(&event.tag);
        let bad = aasmt_outer_tree_of_v2(&after_bad).path_full(&event.tag);
        let changed = good
            .iter()
            .zip(bad.iter())
            .filter(|(g, b)| g.0 != b.0)
            .count();
        assert!(changed > 0, "non-target sibling must change: {changed}");
    }

    /// N12: a target new state that violates policy P is rejected by the model
    /// before any version advances.
    #[test]
    fn r65b_n12_target_policy_violation_rejected() {
        let mut o = genesis();
        let tag_a = F::from(7u64);
        let first = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 60, 0);
        o.register_v2(&first, first.digest()).unwrap();
        let before = o.clone();
        let second = ev(EventKind::Register, 2, 10, 7, ACTION_EXPORT, 60, 1);
        let err = o.register_v2(&second, second.digest()).unwrap_err();
        assert_eq!(err.reason, "POLICY_VIOLATION");
        assert_eq!(o.global_version(), before.global_version());
        assert_eq!(
            o.agent(&tag_a).unwrap().version,
            before.agent(&tag_a).unwrap().version
        );
        assert_eq!(o.agent(&tag_a).unwrap().records.len(), 1);
    }

    /// N13: R6.5-B.1 fixed empty-roster Genesis rejects ANY seeded records,
    /// including a policy-violating pair that R6.5-B previously isolated.
    #[test]
    fn r65b_n13_genesis_nonempty_records_rejected() {
        let mut o = genesis();
        let tag = o.agents.values().next().unwrap().tag;
        {
            let records = vec![
                GrantRecord {
                    id: F::from(1u64),
                    issuer: F::from(10u64),
                    tag,
                    action: ACTION_EXPORT,
                    budget: 10,
                    epoch: 1,
                    status: STATUS_ACTIVE,
                },
                GrantRecord {
                    id: F::from(2u64),
                    issuer: F::from(10u64),
                    tag,
                    action: ACTION_DELETE,
                    budget: 10,
                    epoch: 1,
                    status: STATUS_ACTIVE,
                },
            ];
            let state = o.agents.values_mut().next().unwrap();
            state.records = records;
            state.aggregate = crate::model::Aggregate {
                c_e: 1,
                c_d: 1,
                c_r: 0,
                b: 20,
            };
        }
        assert!(!o.recompute_aggregate(&tag).policy_holds());
        assert_eq!(
            o.validate_genesis().unwrap_err().reason,
            "GENESIS_RECORDS_NOT_EMPTY"
        );
    }

    /// N14: R6.5-B.1 Genesis auditor requires a zero aggregate in the fixed
    /// empty-roster model before recomputation and policy checks.
    #[test]
    fn r65b_n14_genesis_nonzero_aggregate_rejected() {
        let mut o = genesis();
        let state = o.agents.values_mut().next().unwrap();
        state.aggregate.c_e = 1;
        assert_eq!(
            o.validate_genesis().unwrap_err().reason,
            "GENESIS_AGGREGATE_NOT_ZERO"
        );
    }

    /// N15: a first-enrolment REGISTER may still be auto-created by the legacy
    /// model, but the R6.5-B witness builder now returns a checkable error
    /// instead of panicking and can never yield a proven transition.
    #[test]
    fn r65b_n15_unregistered_agent_update_not_proven() {
        let before = Oracle::new();
        let mut after = before.clone();
        let e = ev(EventKind::Register, 9, 10, 9, ACTION_EXPORT, 10, 0);
        // Legacy auto-create is only available BEFORE Genesis is sealed; it
        // still can never become a proven R6.5-B transition.
        apply_event(&mut after, &e).unwrap();
        let result = build_aasmt_witness(&before, &after, &e);
        assert_eq!(
            result.unwrap_err().reason,
            "WITNESS_AGENT_NOT_IN_BEFORE",
            "unregistered Agent must not yield an AASMT witness"
        );
    }

    /// N16: rejected events leave versions, records and blinding untouched.
    #[test]
    fn r65b_n16_rejected_event_leaves_state_unchanged() {
        let mut o = genesis();
        let tag_a = F::from(7u64);
        let e = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0);
        let before = o.clone();
        assert!(o.register_v2(&e, e.digest() + F::ONE).is_err());
        assert_eq!(o.global_version(), before.global_version());
        let after_a = o.agent(&tag_a).unwrap();
        let before_a = before.agent(&tag_a).unwrap();
        assert_eq!(after_a.version, before_a.version);
        assert_eq!(after_a.records.len(), before_a.records.len());
        assert_eq!(after_a.aggregate, before_a.aggregate);
        assert_eq!(after_a.aggregate_blinding, before_a.aggregate_blinding);
    }
}

#[cfg(test)]
mod d_real_proof_tests {
    use super::tests::{register_scenario, revoke_scenario};
    use super::*;
    use halo2_proofs::{
        plonk::{create_proof, keygen_pk, keygen_vk, verify_proof, SingleVerifier},
        poly::commitment::Params,
        transcript::{Blake2bRead, Blake2bWrite},
    };
    use pasta_curves::vesta;
    use rand::{rngs::StdRng, SeedableRng};
    use std::time::Instant;

    fn roundtrip(k: u32, label: &str, revoke: bool) {
        let (w, inst) = if revoke {
            revoke_scenario()
        } else {
            register_scenario()
        };
        let t0 = Instant::now();
        let params = Params::<vesta::Affine>::new(k);
        let shape = AasmtCircuit { witness: None };
        let vk = keygen_vk(&params, &shape)
            .unwrap_or_else(|e| panic!("{label}: keygen_vk failed at K={k}: {e:?}"));
        let pk = keygen_pk(&params, vk, &shape)
            .unwrap_or_else(|e| panic!("{label}: keygen_pk failed at K={k}: {e:?}"));
        let keygen_ms = t0.elapsed().as_millis();

        let inst_refs: Vec<&[F]> = vec![&inst];
        let all: Vec<&[&[F]]> = vec![&inst_refs];
        let t1 = Instant::now();
        let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
        create_proof(
            &params,
            &pk,
            &[AasmtCircuit { witness: Some(w) }],
            &all,
            StdRng::seed_from_u64(20261128),
            &mut transcript,
        )
        .unwrap_or_else(|e| panic!("{label}: create_proof failed at K={k}: {e:?}"));
        let proof = transcript.finalize();
        let prove_ms = t1.elapsed().as_millis();

        let t2 = Instant::now();
        let mut reader = Blake2bRead::init(&proof[..]);
        verify_proof(
            &params,
            pk.get_vk(),
            SingleVerifier::new(&params),
            &all,
            &mut reader,
        )
        .unwrap_or_else(|e| panic!("{label}: verify_proof failed at K={k}: {e:?}"));
        let verify_ms = t2.elapsed().as_millis();

        let csv = format!(
            "scenario,k,domain_size,keygen_ms,prove_ms,verify_ms,proof_bytes\n\
             {label},{k},{},{keygen_ms},{prove_ms},{verify_ms},{}\n",
            1u64 << k,
            proof.len()
        );
        std::fs::write(format!("results/{label}_real_proof.csv"), csv).expect("write csv");
        println!(
            "{label}: K={k} keygen={keygen_ms}ms prove={prove_ms}ms verify={verify_ms}ms proof={}B",
            proof.len()
        );
    }

    #[test]
    #[ignore = "expensive K=17 real proof; run explicitly in release mode"]
    fn d_t4_k17_register_real_proof() {
        roundtrip(17, "D_T4_K17_REGISTER", false);
    }

    #[test]
    #[ignore = "expensive K=18 real proof; run explicitly in release mode"]
    fn d_t5_k18_register_real_proof() {
        roundtrip(18, "D_T5_K18_REGISTER", false);
    }

    #[test]
    #[ignore = "expensive K=18 real proof; run explicitly in release mode"]
    fn d_t6_k18_revoke_real_proof() {
        roundtrip(18, "D_T6_K18_REVOKE", true);
    }
}

#[cfg(test)]
mod r65b1_tests {
    use super::tests::ev;
    use super::*;
    use crate::f12::{apply_event, apply_event_v2};
    use crate::model::{
        EventKind, GrantRecord, Oracle, ACTION_EXPORT, BUDGET_MAX, STATUS_ACTIVE, STATUS_REVOKED,
    };

    fn sealed_oracle() -> Oracle {
        let mut o = Oracle::new();
        o.enroll_agent(F::from(7u64)).unwrap();
        o.enroll_agent(F::from(8u64)).unwrap();
        o.seal_genesis().unwrap();
        o
    }

    fn assert_full_state_unchanged(before: &Oracle, after: &Oracle) {
        // Oracle derives PartialEq over agents, blinding, local versions,
        // global_version and the Genesis-sealed flag. Debug is redacted but
        // equality still compares every private field.
        assert_eq!(before, after);
    }

    fn malformed_oracle(record: GrantRecord) -> Oracle {
        let mut o = Oracle::new();
        o.enroll_agent(F::from(7u64)).unwrap();
        o.agents.values_mut().next().unwrap().records.push(record);
        o
    }

    #[test]
    fn r65b1_t01_enroll_before_seal_allowed() {
        let mut o = Oracle::new();
        assert!(!o.genesis_sealed());
        o.enroll_agent(F::from(7u64)).unwrap();
        o.enroll_agent(F::from(8u64)).unwrap();
        o.seal_genesis().unwrap();
        assert!(o.genesis_sealed());
        assert_eq!(o.global_version(), 0);
    }

    #[test]
    fn r65b1_t02_enroll_after_seal_rejected() {
        let mut o = sealed_oracle();
        let before = o.clone();
        let err = o.enroll_agent(F::from(9u64)).unwrap_err();
        assert_eq!(err.reason, "GENESIS_ALREADY_SEALED");
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_t03_enroll_after_global_version_moved_rejected() {
        let mut o = Oracle::new();
        o.enroll_agent(F::from(7u64)).unwrap();
        o.global_version = 1;
        let before = o.clone();
        let err = o.enroll_agent(F::from(8u64)).unwrap_err();
        assert_eq!(err.reason, "GENESIS_NOT_INITIAL");
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_t04_seal_preserves_global_version() {
        let mut o = Oracle::new();
        o.enroll_agent(F::from(7u64)).unwrap();
        o.seal_genesis().unwrap();
        assert_eq!(o.global_version(), 0);
        assert!(o.genesis_sealed());
    }

    #[test]
    fn r65b1_t05_unsealed_v2_register_rejected() {
        let mut o = Oracle::new();
        o.enroll_agent(F::from(7u64)).unwrap();
        let e = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0);
        let before = o.clone();
        let err = apply_event_v2(&mut o, &e).unwrap_err();
        assert_eq!(err.reason, "GENESIS_NOT_SEALED");
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_t06_unregistered_v2_register_rejected() {
        let mut o = sealed_oracle();
        let e = ev(EventKind::Register, 9, 10, 9, ACTION_EXPORT, 10, 0);
        let before = o.clone();
        let err = apply_event_v2(&mut o, &e).unwrap_err();
        assert_eq!(err.reason, "AGENT_NOT_ENROLLED");
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_t07_failed_register_does_not_create_agent() {
        let mut o = sealed_oracle();
        let e = ev(EventKind::Register, 9, 10, 9, ACTION_EXPORT, 10, 0);
        let before = o.clone();
        assert!(apply_event_v2(&mut o, &e).is_err());
        assert!(o.agent(&F::from(9u64)).is_none());
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_t08_epoch_error_does_not_change_state() {
        let mut o = sealed_oracle();
        let e = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 1);
        let before = o.clone();
        let err = apply_event_v2(&mut o, &e).unwrap_err();
        assert_eq!(err.reason, "VERSION_MISMATCH");
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_t09_global_version_overflow_does_not_change_state() {
        let mut o = sealed_oracle();
        o.global_version = u64::MAX;
        let e = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0);
        let before = o.clone();
        let err = apply_event_v2(&mut o, &e).unwrap_err();
        assert_eq!(err.reason, "GLOBAL_VERSION_OVERFLOW");
        assert_full_state_unchanged(&before, &o);
    }

    fn valid_record() -> GrantRecord {
        GrantRecord {
            id: F::from(1u64),
            issuer: F::from(10u64),
            tag: F::from(7u64),
            action: ACTION_EXPORT,
            budget: 10,
            epoch: 1,
            status: STATUS_ACTIVE,
        }
    }

    #[test]
    fn r65b1_t10_malformed_genesis_action_rejected() {
        let mut r = valid_record();
        r.action = 99;
        let mut o = malformed_oracle(r);
        let before = o.clone();
        assert_eq!(
            o.seal_genesis().unwrap_err().reason,
            "GENESIS_INVALID_ACTION"
        );
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_t11_malformed_genesis_status_rejected() {
        let mut r = valid_record();
        r.status = 99;
        let mut o = malformed_oracle(r);
        let before = o.clone();
        assert_eq!(
            o.seal_genesis().unwrap_err().reason,
            "GENESIS_INVALID_STATUS"
        );
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_t12_malformed_genesis_budget_rejected() {
        let mut r = valid_record();
        r.budget = BUDGET_MAX + 1;
        let mut o = malformed_oracle(r);
        let before = o.clone();
        assert_eq!(
            o.seal_genesis().unwrap_err().reason,
            "GENESIS_BUDGET_OUT_OF_RANGE"
        );
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_t13_malformed_genesis_epoch_rejected() {
        let mut r = valid_record();
        r.epoch = 0;
        let mut o = malformed_oracle(r);
        let before = o.clone();
        assert_eq!(
            o.seal_genesis().unwrap_err().reason,
            "GENESIS_INVALID_EPOCH"
        );
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_t14_genesis_record_status_vocabulary_is_revoked() {
        let mut r = valid_record();
        r.status = STATUS_REVOKED;
        let o = malformed_oracle(r);
        assert_eq!(
            o.validate_genesis().unwrap_err().reason,
            "GENESIS_RECORDS_NOT_EMPTY"
        );
    }

    #[test]
    fn r65b1_t15_tag_key_mismatch_rejected() {
        let mut o = Oracle::new();
        o.enroll_agent(F::from(7u64)).unwrap();
        let state = o.agents.values().next().unwrap().clone();
        o.agents.insert("tampered-key".to_string(), state);
        let before = o.clone();
        assert_eq!(
            o.seal_genesis().unwrap_err().reason,
            "GENESIS_TAG_KEY_MISMATCH"
        );
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_t16_seal_after_global_version_moved_rejected() {
        let mut o = Oracle::new();
        o.enroll_agent(F::from(7u64)).unwrap();
        o.global_version = 1;
        let before = o.clone();
        assert_eq!(
            o.seal_genesis().unwrap_err().reason,
            "GENESIS_GLOBAL_VERSION_NOT_ZERO"
        );
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_t17_witness_builder_returns_error_for_unregistered_agent() {
        let before = Oracle::new();
        let mut after = before.clone();
        let e = ev(EventKind::Register, 9, 10, 9, ACTION_EXPORT, 10, 0);
        // Legacy auto-create is unsealed-only and is never a V2 update source.
        apply_event(&mut after, &e).unwrap();
        assert_eq!(
            build_aasmt_witness(&before, &after, &e).unwrap_err().reason,
            "WITNESS_AGENT_NOT_IN_BEFORE"
        );
    }
}

#[cfg(test)]
mod r65b1_1_tests {
    use super::tests::ev;
    use super::*;
    use crate::f12::{apply_event, apply_event_v2};
    use crate::model::{EventKind, Oracle, ACTION_EXPORT};

    fn sealed_oracle() -> Oracle {
        let mut o = Oracle::new();
        o.enroll_agent(F::from(7u64)).unwrap();
        o.enroll_agent(F::from(8u64)).unwrap();
        o.seal_genesis().unwrap();
        o
    }

    fn sealed_oracle_with_one_record() -> Oracle {
        let mut o = sealed_oracle();
        let e = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0);
        apply_event_v2(&mut o, &e).unwrap();
        o
    }

    fn assert_full_state_unchanged(before: &Oracle, after: &Oracle) {
        // Derived PartialEq compares the whole Oracle: roster, records,
        // aggregate, aggregate_blinding, local versions, global_version and
        // genesis_sealed. Debug is redacted but equality is not.
        assert_eq!(before, after);
    }

    #[test]
    fn r65b1_1_t01_sealed_legacy_register_enrolled_agent_rejected() {
        let mut o = sealed_oracle();
        let e = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0);
        let before = o.clone();
        let err = o.register(&e, e.digest()).unwrap_err();
        assert_eq!(err.reason, "LEGACY_UPDATE_DISABLED_AFTER_SEAL");
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_1_t02_sealed_legacy_register_new_agent_rejected() {
        let mut o = sealed_oracle();
        let e = ev(EventKind::Register, 1, 10, 9, ACTION_EXPORT, 10, 0);
        let before = o.clone();
        let err = o.register(&e, e.digest()).unwrap_err();
        assert_eq!(err.reason, "LEGACY_UPDATE_DISABLED_AFTER_SEAL");
        assert!(o.agent(&F::from(9u64)).is_none());
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_1_t03_sealed_legacy_revoke_existing_record_rejected() {
        let mut o = sealed_oracle_with_one_record();
        let e = ev(EventKind::Revoke, 1, 10, 7, ACTION_EXPORT, 10, 1);
        let old = o.record_commitment(&e.tag, &e.id).unwrap();
        let before = o.clone();
        let err = o.revoke(&e, e.digest(), old).unwrap_err();
        assert_eq!(err.reason, "LEGACY_UPDATE_DISABLED_AFTER_SEAL");
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_1_t04_sealed_legacy_apply_event_register_returns_error() {
        let mut o = sealed_oracle();
        let e = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0);
        let before = o.clone();
        let err = apply_event(&mut o, &e).unwrap_err();
        assert_eq!(err.reason, "LEGACY_UPDATE_DISABLED_AFTER_SEAL");
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_1_t05_sealed_legacy_apply_event_revoke_returns_error() {
        let mut o = sealed_oracle_with_one_record();
        let e = ev(EventKind::Revoke, 1, 10, 7, ACTION_EXPORT, 10, 1);
        let before = o.clone();
        let err = apply_event(&mut o, &e).unwrap_err();
        assert_eq!(err.reason, "LEGACY_UPDATE_DISABLED_AFTER_SEAL");
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_1_t08_sealed_legacy_apply_event_revoke_missing_record_returns_seal_error() {
        let mut o = sealed_oracle_with_one_record();
        let e = ev(EventKind::Revoke, 2, 10, 7, ACTION_EXPORT, 10, 1);
        let before = o.clone();
        let err = apply_event(&mut o, &e).unwrap_err();
        assert_eq!(err.reason, "LEGACY_UPDATE_DISABLED_AFTER_SEAL");
        assert_full_state_unchanged(&before, &o);
    }

    #[test]
    fn r65b1_1_t06_preseal_legacy_register_still_works() {
        let mut o = Oracle::new();
        let e = ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0);
        o.register(&e, e.digest()).unwrap();
        assert!(!o.genesis_sealed());
        assert_eq!(o.global_version(), 1);
        let st = o.agent(&F::from(7u64)).unwrap();
        assert_eq!(st.version, 1);
        assert_eq!(st.records.len(), 1);
        assert_eq!(st.aggregate.c_e, 1);
    }

    #[test]
    fn r65b1_1_t07_preseal_legacy_revoke_still_works() {
        let mut o = Oracle::new();
        apply_event(
            &mut o,
            &ev(EventKind::Register, 1, 10, 7, ACTION_EXPORT, 10, 0),
        )
        .unwrap();
        apply_event(
            &mut o,
            &ev(EventKind::Register, 2, 11, 7, ACTION_EXPORT, 5, 1),
        )
        .unwrap();
        let old = o.record_commitment(&F::from(7u64), &F::from(1u64)).unwrap();
        let e = ev(EventKind::Revoke, 1, 10, 7, ACTION_EXPORT, 10, 2);
        o.revoke(&e, e.digest(), old).unwrap();
        assert!(!o.genesis_sealed());
        assert_eq!(o.global_version(), 3);
        let st = o.agent(&F::from(7u64)).unwrap();
        assert_eq!(st.version, 3);
        assert_eq!(st.records[0].status, crate::model::STATUS_REVOKED);
        assert_eq!(st.aggregate.c_r, 1);
    }
}

//! R6.1-B: full-field-key Halo2 state-transition circuit.
//!
//! This is an ADDITIVE prototype. The frozen F1.x / R6.1-A 4-level `FullCircuit`
//! remains untouched and is still the legacy experimental baseline.
//!
//! Public inputs (same layout as legacy `FullCircuit`):
//!   [0] old_global_root   [1] new_global_root   [2] C_event
//!   [3] version_old       [4] version_new       [5] C_Q_old   [6] C_Q_new
//!
//! Differences from the legacy circuit:
//!   - inner and outer Merkle paths are both FULL_KEY_BITS = 256 levels;
//!   - grant_id and tag are decomposed into canonical 32-byte field bits and
//!     every path direction bit is copied from those in-circuit bits;
//!   - the decomposition additionally enforces x < p via a borrow chain, so a
//!     non-canonical bit string congruent to a field element is rejected.
//!
//! R6.2-B.1: the old and new Merkle paths are no longer allowed to use
//! independent sibling advice cells. One equality per level is enforced on the
//! inner path and one on the outer path (2 * FULL_KEY_BITS = 512 copy
//! constraints). Host-side overrides exist only to construct forked-sibling
//! negative fixtures; honest witnesses leave them unset.

use std::fmt;

use ff::{Field, PrimeField};
use halo2_gadgets::poseidon::{
    primitives::{ConstantLength, P128Pow5T3},
    Hash, Pow5Chip, Pow5Config,
};
use halo2_proofs::{
    circuit::{AssignedCell, Layouter, SimpleFloorPlanner, Value},
    plonk::{
        Advice, Circuit, Column, ConstraintSystem, Constraints, Error, Expression, Fixed, Instance,
        Selector, TableColumn,
    },
    poly::Rotation,
};
use pasta_curves::pallas::Base as F;

use crate::field::{d_aggregate, d_event, d_node, d_record};
use crate::full_circuit::FullWitness;
use crate::model::{BUDGET_MAX, STATUS_ACTIVE, STATUS_REVOKED};
use crate::smt::{agent_leaf_tag, FULL_KEY_BITS};

/// R6.2-B.1: one sibling equality per level, for old/new inner and outer paths.
pub const SIBLING_EQUALITY_COUNT: usize = 2 * FULL_KEY_BITS;

/// Pallas Base modulus p, little-endian canonical bytes.
const PALLAS_P_LE: [u8; 32] = [
    0x01, 0x00, 0x00, 0x00, 0xed, 0x30, 0x2d, 0x99, 0x1b, 0xf9, 0x4c, 0x09, 0xfc, 0x98, 0x46, 0x22,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40,
];

/// Pallas Base modulus minus one, little-endian canonical bytes.
const PALLAS_M_LE: [u8; 32] = [
    0x00, 0x00, 0x00, 0x00, 0xed, 0x30, 0x2d, 0x99, 0x1b, 0xf9, 0x4c, 0x09, 0xfc, 0x98, 0x46, 0x22,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40,
];

fn bit_le(bytes: &[u8; 32], bit: usize) -> bool {
    debug_assert!(bit < FULL_KEY_BITS);
    ((bytes[bit / 8] >> (bit % 8)) & 1) == 1
}

fn canonical_bits(value: &F) -> Vec<bool> {
    let repr = value.to_repr();
    let mut bytes = [0u8; 32];
    bytes.copy_from_slice(repr.as_ref());
    (0..FULL_KEY_BITS).map(|i| bit_le(&bytes, i)).collect()
}

/// Witness for the full-key circuit. The authorization payload is the frozen
/// `FullWitness`; bit overrides exist only for B-T8-style hostile witnesses.
#[derive(Clone)]
pub struct FullKeyWitness {
    pub base: FullWitness,
    pub id_bits_override: Option<Vec<bool>>,
    pub tag_bits_override: Option<Vec<bool>>,
    /// R6.2-B.1 test fixture only: when set, the NEW inner walk uses these
    /// siblings while the OLD inner walk keeps `base.inner_path`. Honest
    /// witnesses leave this as None.
    pub inner_new_path_override: Option<Vec<(F, bool)>>,
    /// R6.2-B.1 test fixture only: NEW outer walk sibling override.
    pub outer_new_path_override: Option<Vec<(F, bool)>>,
    /// R6.2-B.4 / B.4.1 test fixture only: field-level overrides for the six
    /// aggregate count cells `[c_e_old, c_d_old, c_r_old, c_e_new, c_d_new,
    /// c_r_new]`. Honest witnesses leave this None (counts come from the u64
    /// fields). It lets a test inject `old = p-1, new = 0` to exercise modular
    /// wrap-around and the new old-count range lookups. This does NOT bypass
    /// any gate: every arithmetic/policy/Poseidon/range constraint still
    /// applies to the overridden values. B.4.1 restricts the field, its
    /// builder, its Debug output and its synthesize read path to `cfg(test)`.
    #[cfg(test)]
    pub agg_count_field_override: Option<[F; 6]>,
}

impl fmt::Debug for FullKeyWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut dbg = f.debug_struct("FullKeyWitness");
        dbg.field("base", &self.base)
            .field("id_bits_override_present", &self.id_bits_override.is_some())
            .field(
                "tag_bits_override_present",
                &self.tag_bits_override.is_some(),
            )
            .field(
                "inner_new_path_override_present",
                &self.inner_new_path_override.is_some(),
            )
            .field(
                "outer_new_path_override_present",
                &self.outer_new_path_override.is_some(),
            );
        #[cfg(test)]
        dbg.field(
            "agg_count_field_override_present",
            &self.agg_count_field_override.is_some(),
        );
        dbg.finish()
    }
}

impl FullKeyWitness {
    pub fn new(base: FullWitness) -> Self {
        assert_eq!(base.inner_path.len(), FULL_KEY_BITS);
        assert_eq!(base.outer_path.len(), FULL_KEY_BITS);
        Self {
            base,
            id_bits_override: None,
            tag_bits_override: None,
            inner_new_path_override: None,
            outer_new_path_override: None,
            #[cfg(test)]
            agg_count_field_override: None,
        }
    }

    pub fn with_id_bits(mut self, bits: Vec<bool>) -> Self {
        assert_eq!(bits.len(), FULL_KEY_BITS);
        self.id_bits_override = Some(bits);
        self
    }

    pub fn with_tag_bits(mut self, bits: Vec<bool>) -> Self {
        assert_eq!(bits.len(), FULL_KEY_BITS);
        self.tag_bits_override = Some(bits);
        self
    }

    /// R6.2-B.1 negative fixture: force the NEW inner walk to use a different
    /// sibling vector. Not used by honest witnesses.
    pub fn with_inner_new_path(mut self, path: Vec<(F, bool)>) -> Self {
        assert_eq!(path.len(), FULL_KEY_BITS);
        self.inner_new_path_override = Some(path);
        self
    }

    /// R6.2-B.1 negative fixture: force the NEW outer walk to use a different
    /// sibling vector. Not used by honest witnesses.
    pub fn with_outer_new_path(mut self, path: Vec<(F, bool)>) -> Self {
        assert_eq!(path.len(), FULL_KEY_BITS);
        self.outer_new_path_override = Some(path);
        self
    }

    /// R6.2-B.4 negative fixture: override the six aggregate count cells with
    /// field values. Test-only; honest witnesses never call this. B.4.1 makes
    /// the fixture unavailable outside `cfg(test)` builds.
    #[cfg(test)]
    pub fn with_agg_count_fields(mut self, fields: [F; 6]) -> Self {
        self.agg_count_field_override = Some(fields);
        self
    }

    pub fn id_bits(&self) -> Vec<bool> {
        self.id_bits_override
            .clone()
            .unwrap_or_else(|| canonical_bits(&self.base.id))
    }

    pub fn tag_bits(&self) -> Vec<bool> {
        self.tag_bits_override
            .clone()
            .unwrap_or_else(|| canonical_bits(&self.base.tag))
    }

    pub fn instance(&self) -> Vec<F> {
        self.base.full_instance()
    }
}

enum Word<'a> {
    Const(F),
    Copy(&'a AssignedCell<F, F>),
}

#[derive(Clone, Debug)]
pub struct FullKeyConfig {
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
    version_old: Column<Advice>,
    version_new: Column<Advice>,
    r_q_old: Column<Advice>,
    r_q_new: Column<Advice>,
    record_epoch_old: Column<Advice>,
    record_epoch_new: Column<Advice>,
    epoch: Column<Advice>,
    wa: [Column<Advice>; 8],
    sel_cur: Column<Advice>,
    sel_sib: Column<Advice>,
    sel_bit: Column<Advice>,
    sel_left: Column<Advice>,
    sel_right: Column<Advice>,
    wn: [Column<Advice>; 3],
    old_leaf_col: Column<Advice>,
    old_rec_hash_col: Column<Advice>,
    input: Column<Advice>,
    const_col: Column<Fixed>,
    instance: Column<Instance>,
    q_arith: Selector,
    q_bool: Selector,
    q_policy: Selector,
    q_epoch: Selector,
    q_range: Selector,
    q_bit: Selector,
    q_select: Selector,
    q_old_leaf: Selector,
    range_table: TableColumn,
    // canonical field-element bit decomposition + integer range proof
    q_key_decomp: Selector,
    key_bit: Column<Advice>,
    key_acc: Column<Advice>,
    key_pow2: Column<Fixed>,
    q_canon: Selector,
    canon_x: Column<Advice>,
    canon_b: Column<Advice>,
    canon_d: Column<Advice>,
    canon_m: Column<Fixed>,
}

#[derive(Clone, Debug)]
pub struct FullKeyCircuit {
    pub witness: Option<FullKeyWitness>,
}

impl FullKeyConfig {
    fn words<'a, L: Layouter<F>>(
        &self,
        layouter: &mut L,
        src: &[Word<'a>],
        name: &'static str,
    ) -> Result<Vec<AssignedCell<F, F>>, Error> {
        layouter.assign_region(
            || name,
            |mut region| {
                let mut out = Vec::with_capacity(src.len());
                for (i, w) in src.iter().enumerate() {
                    match w {
                        Word::Const(v) => {
                            let c = region.assign_advice(
                                || "const",
                                self.wa[i],
                                0,
                                || Value::known(*v),
                            )?;
                            region.constrain_constant(c.cell(), *v)?;
                            out.push(c);
                        }
                        Word::Copy(cell) => {
                            out.push(cell.copy_advice(|| "copy", &mut region, self.wa[i], 0)?);
                        }
                    }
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

    fn walk<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        leaf: AssignedCell<F, F>,
        path: &[(F, bool)],
        index_bits: &[AssignedCell<F, F>],
        name: &str,
        sibling_peers: Option<&[AssignedCell<F, F>]>,
    ) -> Result<(AssignedCell<F, F>, Vec<AssignedCell<F, F>>), Error> {
        assert_eq!(path.len(), FULL_KEY_BITS);
        assert_eq!(index_bits.len(), FULL_KEY_BITS);
        if let Some(peers) = sibling_peers {
            assert_eq!(peers.len(), FULL_KEY_BITS);
        }
        let mut current = leaf;
        let mut siblings = Vec::with_capacity(FULL_KEY_BITS);
        for (i, (sib, _host_bit)) in path.iter().enumerate() {
            let (left, right, s) = layouter.assign_region(
                || format!("{name}_sel_{i}"),
                |mut region| {
                    let c = current.copy_advice(|| "cur", &mut region, self.sel_cur, 0)?;
                    let s =
                        region.assign_advice(|| "sib", self.sel_sib, 0, || Value::known(*sib))?;
                    // R6.2-B.1: bind this level's sibling to the corresponding
                    // sibling of the paired (old/new) walk. Without this
                    // equality the two walks may use different tree nodes and
                    // the "one leaf changed" locality of an update is lost.
                    if let Some(peers) = sibling_peers {
                        region.constrain_equal(s.cell(), peers[i].cell())?;
                    }
                    // Direction bit is copied from the in-circuit canonical key bits.
                    let b =
                        index_bits[i].copy_advice(|| "key_bit", &mut region, self.sel_bit, 0)?;
                    self.q_bit.enable(&mut region, 0)?;
                    let one = F::ONE;
                    let lv = c
                        .value()
                        .copied()
                        .zip(s.value().copied())
                        .zip(b.value().copied())
                        .map(|((c, s), b)| c * (one - b) + s * b);
                    let rv = c
                        .value()
                        .copied()
                        .zip(s.value().copied())
                        .zip(b.value().copied())
                        .map(|((c, s), b)| s * (one - b) + c * b);
                    let l = region.assign_advice(|| "left", self.sel_left, 0, || lv)?;
                    let r = region.assign_advice(|| "right", self.sel_right, 0, || rv)?;
                    self.q_select.enable(&mut region, 0)?;
                    Ok((l, r, s))
                },
            )?;
            let wn = layouter.assign_region(
                || format!("{name}_wn_{i}"),
                |mut region| {
                    let w0 = region.assign_advice(
                        || "D_NODE",
                        self.wn[0],
                        0,
                        || Value::known(d_node()),
                    )?;
                    region.constrain_constant(w0.cell(), d_node())?;
                    let w1 = left.copy_advice(|| "left", &mut region, self.wn[1], 0)?;
                    let w2 = right.copy_advice(|| "right", &mut region, self.wn[2], 0)?;
                    Ok([w0, w1, w2])
                },
            )?;
            current = self.hash::<3, L>(layouter, wn, &format!("{name}_node_{i}"))?;
            siblings.push(s);
        }
        Ok((current, siblings))
    }

    /// Decompose a field element into 256 canonical little-endian bits.
    /// Bit 255 is forced to zero and the accumulator is constrained equal to
    /// the source field element. A separate borrow chain then enforces x < p.
    fn decompose_canonical<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        cell: &AssignedCell<F, F>,
        bits: &[bool],
        name: &str,
    ) -> Result<Vec<AssignedCell<F, F>>, Error> {
        assert_eq!(bits.len(), FULL_KEY_BITS);
        let (bit_cells, acc_last) = layouter.assign_region(
            || name,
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
                        || Value::known(if bits[i] { F::ONE } else { F::ZERO }),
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
            || format!("{name}_recompose"),
            |mut region| region.constrain_equal(acc_last.cell(), cell.cell()),
        )?;
        Ok(bit_cells)
    }

    /// Borrow-chain proof that the integer represented by `bits` is <= p-1.
    /// For every bit i: m_i - x_i - b_i + 2*b_{i+1} - d_i = 0, with b_0 = 0
    /// and b_256 = 0. All b/d/x cells are Boolean.
    fn enforce_canonical_range<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        bits: &[AssignedCell<F, F>],
        bit_values: &[bool],
        name: &str,
    ) -> Result<(), Error> {
        assert_eq!(bits.len(), FULL_KEY_BITS);
        assert_eq!(bit_values.len(), FULL_KEY_BITS);
        layouter.assign_region(
            || name,
            |mut region| {
                let b0 = region.assign_advice(
                    || "borrow_0",
                    self.canon_b,
                    0,
                    || Value::known(F::ZERO),
                )?;
                region.constrain_constant(b0.cell(), F::ZERO)?;

                let mut borrow = 0i32;
                let mut last_borrow = b0;
                for i in 0..FULL_KEY_BITS {
                    self.q_canon.enable(&mut region, i)?;
                    let _x = bits[i].copy_advice(|| "x", &mut region, self.canon_x, i)?;
                    let m_bit = bit_le(&PALLAS_M_LE, i);
                    region.assign_fixed(
                        || format!("m_{i}"),
                        self.canon_m,
                        i,
                        || Value::known(if m_bit { F::ONE } else { F::ZERO }),
                    )?;
                    let diff = i32::from(m_bit) - i32::from(bit_values[i]) - borrow;
                    let (next_borrow, d) = if diff >= 0 {
                        (0i32, diff)
                    } else {
                        (1i32, diff + 2)
                    };
                    debug_assert!(d == 0 || d == 1, "borrow chain produced d={d}");
                    region.assign_advice(
                        || format!("d_{i}"),
                        self.canon_d,
                        i,
                        || Value::known(F::from(d as u64)),
                    )?;
                    last_borrow = region.assign_advice(
                        || format!("borrow_{}", i + 1),
                        self.canon_b,
                        i + 1,
                        || Value::known(F::from(next_borrow as u64)),
                    )?;
                    borrow = next_borrow;
                }
                region.constrain_constant(last_borrow.cell(), F::ZERO)?;
                Ok(())
            },
        )
    }
}

impl Circuit<F> for FullKeyCircuit {
    type Config = FullKeyConfig;
    type FloorPlanner = SimpleFloorPlanner;

    fn without_witnesses(&self) -> Self {
        Self { witness: None }
    }

    fn configure(meta: &mut ConstraintSystem<F>) -> Self::Config {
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
        let version_old = meta.advice_column();
        let version_new = meta.advice_column();
        let r_q_old = meta.advice_column();
        let r_q_new = meta.advice_column();
        let record_epoch_old = meta.advice_column();
        let record_epoch_new = meta.advice_column();
        let epoch = meta.advice_column();
        let wa = core::array::from_fn(|_| meta.advice_column());
        let sel_cur = meta.advice_column();
        let sel_sib = meta.advice_column();
        let sel_bit = meta.advice_column();
        let sel_left = meta.advice_column();
        let sel_right = meta.advice_column();
        let wn = core::array::from_fn(|_| meta.advice_column());
        let old_leaf_col = meta.advice_column();
        let old_rec_hash_col = meta.advice_column();
        let input = meta.advice_column();
        let instance = meta.instance_column();
        let range_table = meta.lookup_table_column();

        let q_arith = meta.selector();
        let q_bool = meta.selector();
        let q_policy = meta.selector();
        let q_epoch = meta.selector();
        let q_range = meta.complex_selector();
        let q_bit = meta.selector();
        let q_select = meta.selector();
        let q_old_leaf = meta.selector();
        let q_key_decomp = meta.selector();
        let key_bit = meta.advice_column();
        let key_acc = meta.advice_column();
        let key_pow2 = meta.fixed_column();
        let q_canon = meta.selector();
        let canon_x = meta.advice_column();
        let canon_b = meta.advice_column();
        let canon_d = meta.advice_column();
        let canon_m = meta.fixed_column();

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
            version_old,
            version_new,
            r_q_old,
            r_q_new,
            record_epoch_old,
            record_epoch_new,
            epoch,
            sel_cur,
            // R6.2-B.1: required so old/new sibling cells can be tied by
            // `constrain_equal` at every level of both Merkle paths.
            sel_sib,
            sel_bit,
            sel_left,
            sel_right,
            old_leaf_col,
            old_rec_hash_col,
            key_bit,
            key_acc,
            canon_x,
            canon_b,
            canon_d,
        ] {
            meta.enable_equality(c);
        }
        for c in wa.iter().chain(wn.iter()) {
            meta.enable_equality(*c);
        }
        meta.enable_equality(input);

        let state = core::array::from_fn(|_| meta.advice_column());
        let rc_a = core::array::from_fn(|_| meta.fixed_column());
        let rc_b = core::array::from_fn(|_| meta.fixed_column());
        meta.enable_constant(rc_b[0]);
        let const_col = rc_b[0];
        let poseidon = Pow5Chip::configure::<P128Pow5T3>(meta, state, input, rc_a, rc_b);

        meta.create_gate("aggregate arithmetic", |meta| {
            let q = meta.query_selector(q_arith);
            let one = Expression::Constant(F::ONE);
            let two = Expression::Constant(F::from(2u64));
            let mut g = |c| meta.query_advice(c, Rotation::cur());
            let ceo = g(c_e_old);
            let cdo = g(c_d_old);
            let cro = g(c_r_old);
            let bo = g(b_old);
            let cen = g(c_e_new);
            let cdn = g(c_d_new);
            let crn = g(c_r_new);
            let bn = g(b_new);
            let bud = g(budget);
            let a = g(action) - one.clone();
            let k = g(kind) - one.clone();
            let vo = g(version_old);
            let vn = g(version_new);
            Constraints::with_selector(
                q,
                vec![
                    cen - ceo - (one.clone() - a.clone()) * (one.clone() - two.clone() * k.clone()),
                    cdn - cdo - a.clone() * (one.clone() - two.clone() * k.clone()),
                    crn - cro - k.clone(),
                    bn - bo - bud * (one.clone() - two.clone() * k),
                    vn - vo - one,
                ],
            )
        });
        meta.create_gate("kind/action boolean", |meta| {
            let q = meta.query_selector(q_bool);
            let one = Expression::Constant(F::ONE);
            let a = meta.query_advice(action, Rotation::cur()) - one.clone();
            let k = meta.query_advice(kind, Rotation::cur()) - one.clone();
            Constraints::with_selector(
                q,
                vec![a.clone() * (one.clone() - a), k.clone() * (one - k)],
            )
        });
        meta.create_gate("policy c_e*c_d=0", |meta| {
            let q = meta.query_selector(q_policy);
            let cen = meta.query_advice(c_e_new, Rotation::cur());
            let cdn = meta.query_advice(c_d_new, Rotation::cur());
            Constraints::with_selector(q, vec![cen * cdn])
        });
        meta.create_gate("epoch binding", |meta| {
            let q = meta.query_selector(q_epoch);
            let ep = meta.query_advice(epoch, Rotation::cur());
            let vo = meta.query_advice(version_old, Rotation::cur());
            let ren = meta.query_advice(record_epoch_new, Rotation::cur());
            let vn = meta.query_advice(version_new, Rotation::cur());
            Constraints::with_selector(q, vec![ep - vo, ren - vn])
        });
        meta.create_gate("old leaf binding", |meta| {
            let q = meta.query_selector(q_old_leaf);
            let one = Expression::Constant(F::ONE);
            let k = meta.query_advice(kind, Rotation::cur()) - one;
            let ol = meta.query_advice(old_leaf_col, Rotation::cur());
            let h = meta.query_advice(old_rec_hash_col, Rotation::cur());
            Constraints::with_selector(q, vec![ol - k * h])
        });
        meta.create_gate("canonical key bit decomposition", |meta| {
            let q = meta.query_selector(q_key_decomp);
            let one = Expression::Constant(F::ONE);
            let b = meta.query_advice(key_bit, Rotation::cur());
            let acc = meta.query_advice(key_acc, Rotation::cur());
            let acc_next = meta.query_advice(key_acc, Rotation::next());
            let pow2 = meta.query_fixed(key_pow2);
            Constraints::with_selector(
                q,
                vec![b.clone() * (one - b.clone()), acc_next - acc - b * pow2],
            )
        });
        meta.create_gate("canonical p-1 borrow chain", |meta| {
            let q = meta.query_selector(q_canon);
            let one = Expression::Constant(F::ONE);
            let two = Expression::Constant(F::from(2u64));
            let x = meta.query_advice(canon_x, Rotation::cur());
            let b = meta.query_advice(canon_b, Rotation::cur());
            let b_next = meta.query_advice(canon_b, Rotation::next());
            let d = meta.query_advice(canon_d, Rotation::cur());
            let m = meta.query_fixed(canon_m);
            Constraints::with_selector(
                q,
                vec![
                    x.clone() * (one.clone() - x.clone()),
                    b.clone() * (one.clone() - b.clone()),
                    b_next.clone() * (one.clone() - b_next.clone()),
                    d.clone() * (one - d.clone()),
                    m - x - b + two * b_next - d,
                ],
            )
        });
        // R6.2-B.4 (C4): the old aggregate counts must be range-constrained
        // symmetrically with the new counts. Without this, a malicious prover
        // could feed an out-of-domain old count (e.g. p-1) into the arithmetic
        // gate and exploit field modular wrap-around. b_old was already covered
        // and is intentionally not repeated here.
        for col in [
            budget, b_old, b_new, c_e_new, c_d_new, c_r_new, c_e_old, c_d_old, c_r_old,
        ] {
            meta.lookup(move |meta| {
                let q = meta.query_selector(q_range);
                let v = meta.query_advice(col, Rotation::cur()) * q;
                vec![(v, range_table)]
            });
        }
        meta.create_gate("bit boolean", |meta| {
            let q = meta.query_selector(q_bit);
            let b = meta.query_advice(sel_bit, Rotation::cur());
            Constraints::with_selector(q, vec![b.clone() * (Expression::Constant(F::ONE) - b)])
        });
        meta.create_gate("child select", |meta| {
            let q = meta.query_selector(q_select);
            let one = Expression::Constant(F::ONE);
            let c = meta.query_advice(sel_cur, Rotation::cur());
            let s = meta.query_advice(sel_sib, Rotation::cur());
            let b = meta.query_advice(sel_bit, Rotation::cur());
            let l = meta.query_advice(sel_left, Rotation::cur());
            let r = meta.query_advice(sel_right, Rotation::cur());
            Constraints::with_selector(
                q,
                vec![
                    l - (c.clone() * (one.clone() - b.clone()) + s.clone() * b.clone()),
                    r - (s * (one - b.clone()) + c * b),
                ],
            )
        });

        FullKeyConfig {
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
            version_old,
            version_new,
            r_q_old,
            r_q_new,
            record_epoch_old,
            record_epoch_new,
            epoch,
            wa,
            sel_cur,
            sel_sib,
            sel_bit,
            sel_left,
            sel_right,
            wn,
            old_leaf_col,
            old_rec_hash_col,
            input,
            const_col,
            instance,
            q_arith,
            q_bool,
            q_policy,
            q_epoch,
            q_range,
            q_bit,
            q_select,
            q_old_leaf,
            range_table,
            q_key_decomp,
            key_bit,
            key_acc,
            key_pow2,
            q_canon,
            canon_x,
            canon_b,
            canon_d,
            canon_m,
        }
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<F>,
    ) -> Result<(), Error> {
        layouter.assign_table(
            || "range",
            |mut table| {
                for i in 0..=BUDGET_MAX {
                    table.assign_cell(
                        || format!("r{i}"),
                        config.range_table,
                        i as usize,
                        || Value::known(F::from(i)),
                    )?;
                }
                Ok(())
            },
        )?;

        let full_w = match &self.witness {
            Some(w) => w,
            None => return Ok(()),
        };
        // R6.2-B.4 / B.4.1 test-only field override for the six aggregate
        // count cells. The field and this read exist only in `cfg(test)`
        // builds; production/non-test builds always take the None path and
        // assign counts from the u64 witness fields. See FullKeyWitness doc.
        #[cfg(test)]
        let count_override = full_w.agg_count_field_override;
        #[cfg(not(test))]
        let count_override: Option<[F; 6]> = None;
        let w = &full_w.base;

        let cells = layouter.assign_region(
            || "arithmetic",
            |mut region| {
                config.q_arith.enable(&mut region, 0)?;
                config.q_bool.enable(&mut region, 0)?;
                config.q_policy.enable(&mut region, 0)?;
                config.q_epoch.enable(&mut region, 0)?;
                config.q_range.enable(&mut region, 0)?;
                let av = |r: &mut halo2_proofs::circuit::Region<'_, F>, col, v: u64| {
                    r.assign_advice(|| "w", col, 0, || Value::known(F::from(v)))
                };
                let af = |r: &mut halo2_proofs::circuit::Region<'_, F>, col, v: F| {
                    r.assign_advice(|| "w", col, 0, || Value::known(v))
                };
                // R6.2-B.4: an optional test-only field override supplies the
                // six count cells verbatim (u64 inputs are F::from(u64)). The
                // range lookups added in configure() still apply to these cells.
                let cnt =
                    |r: &mut halo2_proofs::circuit::Region<'_, F>, col, u: u64, slot: usize| {
                        match count_override {
                            Some(fields) => af(r, col, fields[slot]),
                            None => av(r, col, u),
                        }
                    };
                Ok((
                    af(&mut region, config.id, w.id)?,
                    af(&mut region, config.issuer, w.issuer)?,
                    af(&mut region, config.tag, w.tag)?,
                    av(&mut region, config.kind, w.kind)?,
                    av(&mut region, config.action, w.action)?,
                    av(&mut region, config.budget, w.budget)?,
                    av(&mut region, config.epoch, w.epoch)?,
                    cnt(&mut region, config.c_e_old, w.c_e_old, 0)?,
                    cnt(&mut region, config.c_d_old, w.c_d_old, 1)?,
                    cnt(&mut region, config.c_r_old, w.c_r_old, 2)?,
                    av(&mut region, config.b_old, w.b_old)?,
                    cnt(&mut region, config.c_e_new, w.c_e_new, 3)?,
                    cnt(&mut region, config.c_d_new, w.c_d_new, 4)?,
                    cnt(&mut region, config.c_r_new, w.c_r_new, 5)?,
                    av(&mut region, config.b_new, w.b_new)?,
                    av(&mut region, config.version_old, w.version_old)?,
                    av(&mut region, config.version_new, w.version_new)?,
                    af(&mut region, config.r_q_old, w.r_q_old)?,
                    af(&mut region, config.r_q_new, w.r_q_new)?,
                    av(&mut region, config.record_epoch_old, w.record_epoch_old)?,
                    av(&mut region, config.record_epoch_new, w.record_epoch_new)?,
                    af(&mut region, config.old_leaf_col, w.old_leaf_value())?,
                ))
            },
        )?;
        let (
            id_cell,
            issuer_cell,
            tag_cell,
            kind_cell,
            action_cell,
            budget_cell,
            epoch_cell,
            ceo,
            cdo,
            cro,
            bo,
            cen,
            cdn,
            crn,
            bn,
            vo,
            vn,
            rqo,
            rqn,
            reo,
            ren,
            old_leaf_cell,
        ) = cells;

        let witness = self.witness.as_ref().unwrap();
        let id_bit_values = witness.id_bits();
        let tag_bit_values = witness.tag_bits();
        let id_bits = config.decompose_canonical(
            &mut layouter,
            &id_cell,
            &id_bit_values,
            "id_canonical_bits",
        )?;
        let tag_bits = config.decompose_canonical(
            &mut layouter,
            &tag_cell,
            &tag_bit_values,
            "tag_canonical_bits",
        )?;
        config.enforce_canonical_range(
            &mut layouter,
            &id_bits,
            &id_bit_values,
            "id_range_p_minus_one",
        )?;
        config.enforce_canonical_range(
            &mut layouter,
            &tag_bits,
            &tag_bit_values,
            "tag_range_p_minus_one",
        )?;

        let ev = config.words(
            &mut layouter,
            &[
                Word::Const(d_event()),
                Word::Copy(&kind_cell),
                Word::Copy(&id_cell),
                Word::Copy(&issuer_cell),
                Word::Copy(&tag_cell),
                Word::Copy(&action_cell),
                Word::Copy(&budget_cell),
                Word::Copy(&epoch_cell),
            ],
            "event_words",
        )?;
        let c_event = config.hash::<8, _>(&mut layouter, ev.try_into().unwrap(), "event")?;

        let old_rec = config.words(
            &mut layouter,
            &[
                Word::Const(d_record()),
                Word::Copy(&id_cell),
                Word::Copy(&issuer_cell),
                Word::Copy(&tag_cell),
                Word::Copy(&action_cell),
                Word::Copy(&budget_cell),
                Word::Copy(&reo),
                Word::Const(F::from(STATUS_ACTIVE)),
            ],
            "old_record_words",
        )?;
        let old_rec_hash =
            config.hash::<8, _>(&mut layouter, old_rec.try_into().unwrap(), "old_record")?;
        layouter.assign_region(
            || "old_leaf_binding",
            |mut region| {
                config.q_old_leaf.enable(&mut region, 0)?;
                kind_cell.copy_advice(|| "kind", &mut region, config.kind, 0)?;
                old_leaf_cell.copy_advice(|| "old_leaf", &mut region, config.old_leaf_col, 0)?;
                old_rec_hash.copy_advice(
                    || "old_rec_hash",
                    &mut region,
                    config.old_rec_hash_col,
                    0,
                )?;
                Ok(())
            },
        )?;

        let status_new = if w.kind == 1 {
            STATUS_ACTIVE
        } else {
            STATUS_REVOKED
        };
        let new_rec = config.words(
            &mut layouter,
            &[
                Word::Const(d_record()),
                Word::Copy(&id_cell),
                Word::Copy(&issuer_cell),
                Word::Copy(&tag_cell),
                Word::Copy(&action_cell),
                Word::Copy(&budget_cell),
                Word::Copy(&ren),
                Word::Const(F::from(status_new)),
            ],
            "new_record_words",
        )?;
        let new_leaf =
            config.hash::<8, _>(&mut layouter, new_rec.try_into().unwrap(), "new_record")?;

        let cq_old = config.words(
            &mut layouter,
            &[
                Word::Const(d_aggregate()),
                Word::Copy(&ceo),
                Word::Copy(&cdo),
                Word::Copy(&cro),
                Word::Copy(&bo),
                Word::Copy(&rqo),
            ],
            "cq_old_words",
        )?;
        let c_q_old = config.hash::<6, _>(&mut layouter, cq_old.try_into().unwrap(), "cq_old")?;
        let cq_new = config.words(
            &mut layouter,
            &[
                Word::Const(d_aggregate()),
                Word::Copy(&cen),
                Word::Copy(&cdn),
                Word::Copy(&crn),
                Word::Copy(&bn),
                Word::Copy(&rqn),
            ],
            "cq_new_words",
        )?;
        let c_q_new = config.hash::<6, _>(&mut layouter, cq_new.try_into().unwrap(), "cq_new")?;

        let (inner_old, inner_old_sibs) = config.walk(
            &mut layouter,
            old_leaf_cell,
            &w.inner_path,
            &id_bits,
            "inner_old_full",
            None,
        )?;
        // R6.2-B.1: honest witnesses reuse the same 256 siblings; the override
        // exists solely so a forked sibling can be exercised as a negative
        // fixture instead of remaining a paper-only attack sketch.
        let inner_new_path = witness
            .inner_new_path_override
            .as_deref()
            .unwrap_or(&w.inner_path);
        let (inner_new, _inner_new_sibs) = config.walk(
            &mut layouter,
            new_leaf,
            inner_new_path,
            &id_bits,
            "inner_new_full",
            Some(&inner_old_sibs),
        )?;

        let agent_old = config.words(
            &mut layouter,
            &[
                Word::Const(agent_leaf_tag()),
                Word::Copy(&inner_old),
                Word::Copy(&c_q_old),
            ],
            "agent_old_words",
        )?;
        let agent_old_leaf =
            config.hash::<3, _>(&mut layouter, agent_old.try_into().unwrap(), "agent_old")?;
        let agent_new = config.words(
            &mut layouter,
            &[
                Word::Const(agent_leaf_tag()),
                Word::Copy(&inner_new),
                Word::Copy(&c_q_new),
            ],
            "agent_new_words",
        )?;
        let agent_new_leaf =
            config.hash::<3, _>(&mut layouter, agent_new.try_into().unwrap(), "agent_new")?;

        let (global_old, outer_old_sibs) = config.walk(
            &mut layouter,
            agent_old_leaf,
            &w.outer_path,
            &tag_bits,
            "outer_old_full",
            None,
        )?;
        let outer_new_path = witness
            .outer_new_path_override
            .as_deref()
            .unwrap_or(&w.outer_path);
        let (global_new, _outer_new_sibs) = config.walk(
            &mut layouter,
            agent_new_leaf,
            outer_new_path,
            &tag_bits,
            "outer_new_full",
            Some(&outer_old_sibs),
        )?;

        for (cell, row) in [
            (global_old, 0usize),
            (global_new, 1),
            (c_event, 2),
            (vo, 3),
            (vn, 4),
            (c_q_old, 5),
            (c_q_new, 6),
        ] {
            layouter.constrain_instance(cell.cell(), config.instance, row)?;
        }
        let _ = (crn, config.const_col);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{
        reg_event, revoke_event, AgentState, Aggregate, EventKind, Oracle, RegistryEvent,
        ACTION_EXPORT,
    };
    use crate::smt::{full_key, SparseMerkleTree};
    use halo2_proofs::dev::{MockProver, VerifyFailure};

    const K: u32 = 17;

    fn fix_blinding(o: &mut Oracle, tag: F, value: u64) {
        let key = crate::field::field_to_hex(&tag);
        o.agents.get_mut(&key).unwrap().aggregate_blinding = F::from(value);
    }

    pub(super) fn register_witness(tag: u64, first_id: u64, event_id: u64) -> FullKeyWitness {
        let mut o0 = Oracle::new();
        let e1 = reg_event(first_id, 10, tag, ACTION_EXPORT, 5, 0);
        o0.register(&e1, e1.digest()).unwrap();
        fix_blinding(&mut o0, F::from(tag), 111);
        let epoch = o0.agent(&F::from(tag)).unwrap().version;
        let e2 = reg_event(event_id, 11, tag, ACTION_EXPORT, 5, epoch);
        let before = o0.clone();
        crate::f12::apply_event(&mut o0, &e2).unwrap();
        fix_blinding(&mut o0, F::from(tag), 222);
        crate::f12::build_full_key_witness_for_step(&before, &o0, &e2)
    }

    pub(super) fn revoke_witness() -> FullKeyWitness {
        let mut o0 = Oracle::new();
        let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 10, 0);
        o0.register(&e1, e1.digest()).unwrap();
        fix_blinding(&mut o0, F::from(7u64), 111);
        let rev = revoke_event(1, 10, 7, ACTION_EXPORT, 10, 1);
        let before = o0.clone();
        crate::f12::apply_event(&mut o0, &rev).unwrap();
        fix_blinding(&mut o0, F::from(7u64), 222);
        crate::f12::build_full_key_witness_for_step(&before, &o0, &rev)
    }

    fn mock_ok(w: &FullKeyWitness) -> bool {
        MockProver::run(
            K,
            &FullKeyCircuit {
                witness: Some(w.clone()),
            },
            vec![w.instance()],
        )
        .expect("MockProver::run")
        .verify()
        .is_ok()
    }

    // ---- R6.2-B.1 fixtures: real forked-sibling witnesses -----------------
    //
    // The instance is rebuilt from the forked NEW path so that the only
    // remaining unsatisfied item is the sibling equality (permutation) itself,
    // not a stale public root. This makes the negative case attributable to
    // the new constraint rather than to an unrelated root mismatch.

    fn mock_failures(w: &FullKeyWitness, instance: Vec<F>) -> Vec<VerifyFailure> {
        MockProver::run(
            K,
            &FullKeyCircuit {
                witness: Some(w.clone()),
            },
            vec![instance],
        )
        .expect("MockProver::run")
        .verify()
        .err()
        .unwrap_or_default()
    }

    fn instance_with_forked_inner(w: &FullKeyWitness, forked: &[(F, bool)]) -> Vec<F> {
        let mut inst = w.instance();
        let inner_new =
            SparseMerkleTree::new_full().fold_path(w.base.new_record_commitment(), forked);
        let agent_new = crate::smt::agent_leaf(inner_new, w.base.c_q_new());
        inst[1] = SparseMerkleTree::new_full().fold_path(agent_new, &w.base.outer_path);
        inst
    }

    fn instance_with_forked_outer(w: &FullKeyWitness, forked: &[(F, bool)]) -> Vec<F> {
        let mut inst = w.instance();
        let agent_new = crate::smt::agent_leaf(w.base.full_inner_root_new(), w.base.c_q_new());
        inst[1] = SparseMerkleTree::new_full().fold_path(agent_new, forked);
        inst
    }

    fn has_permutation_failure(failures: &[VerifyFailure]) -> bool {
        failures
            .iter()
            .any(|f| matches!(f, VerifyFailure::Permutation { .. }))
    }

    #[test]
    fn b_t1_register_full_key_passes() {
        assert!(mock_ok(&register_witness(7, 1, 2)));
    }

    #[test]
    fn b_t2_revoke_full_key_passes() {
        assert!(mock_ok(&revoke_witness()));
    }

    #[test]
    fn b_t3_id_1_and_17_paths_are_distinct_and_both_valid() {
        // Two independent Agents each register a colliding id. Both witnesses
        // must be accepted, proving low-4-bit IDs are no longer folded.
        assert!(mock_ok(&register_witness(7, 1, 17)));
        assert!(mock_ok(&register_witness(8, 1, 17)));
    }

    #[test]
    fn b_t4_id_17_path_with_wrong_id_1_is_rejected() {
        let w = register_witness(7, 1, 17);
        let mut bad = w.clone();
        bad.base.id = F::from(1u64);
        // Keep the id=17 path; its direction bits still come from id=17.
        assert!(!mock_ok(&bad));
    }

    #[test]
    fn b_t5_tags_1_and_17_both_outer_paths_valid() {
        assert!(mock_ok(&register_witness(1, 1, 2)));
        assert!(mock_ok(&register_witness(17, 1, 2)));
    }

    #[test]
    fn b_t6_tag_17_path_with_wrong_tag_1_is_rejected() {
        let w = register_witness(17, 1, 2);
        let mut bad = w.clone();
        bad.base.tag = F::from(1u64);
        assert!(!mock_ok(&bad));
    }

    #[test]
    fn b_t7_id_and_tag_above_64_bits_pass() {
        let big_id = F::from_str_vartime("20181234567890123456789012345678901234567890").unwrap();
        let big_tag = F::from_str_vartime("19876543210987654321098765432109876543210").unwrap();
        for (name, v) in [("id", &big_id), ("tag", &big_tag)] {
            let repr = v.to_repr();
            assert!(
                repr.as_ref()[7..].iter().any(|b| *b != 0),
                "{name} must exceed 64 bits"
            );
        }
        let mut o0 = Oracle::new();
        let e0 = RegistryEvent {
            kind: EventKind::Register,
            id: F::from(1u64),
            issuer: F::from(10u64),
            tag: big_tag,
            action: ACTION_EXPORT,
            budget: 5,
            epoch: 0,
        };
        o0.register(&e0, e0.digest()).unwrap();
        fix_blinding(&mut o0, big_tag, 111);
        let e1 = RegistryEvent {
            kind: EventKind::Register,
            id: big_id,
            issuer: F::from(12u64),
            tag: big_tag,
            action: ACTION_EXPORT,
            budget: 5,
            epoch: 1,
        };
        let before = o0.clone();
        crate::f12::apply_event(&mut o0, &e1).unwrap();
        fix_blinding(&mut o0, big_tag, 222);
        let w = crate::f12::build_full_key_witness_for_step(&before, &o0, &e1);
        assert!(mock_ok(&w));
    }

    // ---- R6.1-B.1: two colliding Agents coexisting in ONE Oracle --------
    //
    // S_empty = literal empty Oracle. Genesis (R6.1-B host-side assumption)
    // initializes both empty Agent leaves in S0. S1 = REGISTER(tag=1,id=1),
    // S2 = REGISTER(tag=17,id=17). Both registrations are real FullKeyCircuit
    // transitions over the same Oracle and the same full-key outer tree.

    pub(super) fn coexist_setup() -> (
        Oracle,
        Oracle,
        Oracle,
        Oracle,
        FullKeyWitness,
        FullKeyWitness,
    ) {
        let s_empty = Oracle::new();
        let mut s0 = s_empty.clone();
        for tag in [1u64, 17u64] {
            let t = F::from(tag);
            s0.agents.insert(
                crate::field::field_to_hex(&t),
                AgentState {
                    tag: t,
                    records: Vec::new(),
                    aggregate: Aggregate::default(),
                    version: 0,
                    aggregate_blinding: F::ZERO,
                },
            );
        }

        let e1 = reg_event(1, 10, 1, ACTION_EXPORT, 5, 0);
        let mut s1 = s0.clone();
        crate::f12::apply_event(&mut s1, &e1).unwrap();
        fix_blinding(&mut s1, F::from(1u64), 111);
        let w1 = crate::f12::build_full_key_witness_for_step(&s0, &s1, &e1);

        let e2 = reg_event(17, 11, 17, ACTION_EXPORT, 5, 0);
        let mut s2 = s1.clone();
        crate::f12::apply_event(&mut s2, &e2).unwrap();
        fix_blinding(&mut s2, F::from(17u64), 222);
        let w2 = crate::f12::build_full_key_witness_for_step(&s1, &s2, &e2);
        (s_empty, s0, s1, s2, w1, w2)
    }

    #[test]
    fn b1_t1_two_colliding_agents_coexist_in_one_oracle() {
        let (s_empty, s0, s1, s2, _, _) = coexist_setup();
        assert!(s_empty.agents.is_empty(), "literal S0 must start empty");
        assert_eq!(s0.agents.len(), 2, "Genesis initializes both empty leaves");
        assert!(s0.agent(&F::from(1u64)).unwrap().records.is_empty());
        assert!(s0.agent(&F::from(17u64)).unwrap().records.is_empty());
        assert_eq!(s1.agent(&F::from(1u64)).unwrap().records.len(), 1);
        assert!(s1.agent(&F::from(17u64)).unwrap().records.is_empty());
        assert_eq!(s2.agent(&F::from(1u64)).unwrap().records.len(), 1);
        assert_eq!(s2.agent(&F::from(17u64)).unwrap().records.len(), 1);
        // Deliberately colliding low 4 bits, distinct canonical full keys.
        let k1 = full_key(&F::from(1u64));
        let k17 = full_key(&F::from(17u64));
        assert_eq!(k1[0] & 0x0f, k17[0] & 0x0f);
        assert_ne!(k1, k17);
    }

    #[test]
    fn b1_t2_first_transition_matches_genesis_and_passes_mockprover() {
        let (s_empty, s0, _, _, w1, _) = coexist_setup();
        assert!(s_empty.agents.is_empty());
        assert_eq!(
            w1.base.full_global_root_old(),
            crate::state::rebuild(&s0).full_global_root
        );
        assert!(mock_ok(&w1));
    }

    #[test]
    fn b1_t3_second_transition_passes_mockprover() {
        let (_, _, _, _, _, w2) = coexist_setup();
        assert!(mock_ok(&w2));
    }

    #[test]
    fn b1_t4_second_old_root_links_first_new_root() {
        let (_, _, s1, s2, w1, w2) = coexist_setup();
        assert_eq!(
            w1.base.full_global_root_new(),
            w2.base.full_global_root_old()
        );
        assert_eq!(
            w1.base.full_global_root_new(),
            crate::state::rebuild(&s1).full_global_root
        );
        assert_eq!(
            w2.base.full_global_root_new(),
            crate::state::rebuild(&s2).full_global_root
        );
        assert_ne!(
            w2.base.full_global_root_old(),
            w2.base.full_global_root_new()
        );
        println!(
            "S0_full_root={}\nS1_full_root={}\nS2_full_root={}",
            crate::field::field_to_hex(&w1.base.full_global_root_old()),
            crate::field::field_to_hex(&w1.base.full_global_root_new()),
            crate::field::field_to_hex(&w2.base.full_global_root_new()),
        );
    }

    #[test]
    fn b1_t5_both_full_key_leaves_fold_to_the_same_global_root() {
        let (_, _, _, s2, _, _) = coexist_setup();
        let outer = crate::f12::full_outer_tree_of(&s2);
        assert_eq!(
            outer.leaf_count(),
            2,
            "both Agents must occupy the outer tree"
        );
        let t1 = F::from(1u64);
        let t17 = F::from(17u64);
        let l1 = outer.get_full(&t1).expect("tag 1 leaf must exist");
        let l17 = outer.get_full(&t17).expect("tag 17 leaf must exist");
        assert_ne!(l1, l17, "colliding low-4-bit tags must not share a leaf");
        for (tag, leaf) in [(t1, l1), (t17, l17)] {
            let path = outer.path_full(&tag);
            assert_eq!(path.len(), FULL_KEY_BITS);
            assert_eq!(outer.fold_path(leaf, &path), outer.root());
        }
        for (tag, id) in [(t1, F::from(1u64)), (t17, F::from(17u64))] {
            let inner = crate::f12::full_inner_tree_of(s2.agent(&tag).unwrap());
            let leaf = inner.get_full(&id).expect("grant leaf must exist");
            let path = inner.path_full(&id);
            assert_eq!(path.len(), FULL_KEY_BITS);
            assert_eq!(inner.fold_path(leaf, &path), inner.root());
        }
    }

    #[test]
    fn b1_t7_wrong_agent_path_is_rejected() {
        let (_, _, s1, _, _, w2) = coexist_setup();
        // Replace the tag=17 outer path with the path of tag=1 from S1.
        // Direction bits still come from the in-circuit tag=17 decomposition,
        // so the full-key binding must reject this witness.
        let wrong_path = crate::f12::full_outer_tree_of(&s1).path_full(&F::from(1u64));
        let mut bad = w2.clone();
        bad.base.outer_path = wrong_path;
        assert!(!mock_ok(&bad), "wrong-agent path must be rejected");
    }

    #[test]
    fn b_t8_non_canonical_p_bit_string_is_rejected() {
        let mut w = register_witness(7, 1, 2);
        // Bits representing the integer p, not its reduced field element zero.
        let mut p_bits = vec![false; FULL_KEY_BITS];
        for (i, bit) in p_bits.iter_mut().enumerate() {
            *bit = bit_le(&PALLAS_P_LE, i);
        }
        assert_eq!(full_key(&F::ZERO), [0u8; 32]);
        // Make the recomposition constraint pass: p == 0 mod p, so the field
        // cell is zero while the integer bit string is p. Only the range
        // comparison can reject this witness.
        w.base.id = F::ZERO;
        w.id_bits_override = Some(p_bits);
        assert!(!mock_ok(&w), "non-canonical p encoding must be rejected");
    }

    // ---- R6.2-B.1: one equality per level, on both paths ------------------

    #[test]
    fn b2_t1_inner_sibling_fork_is_rejected_by_equality() {
        let honest = register_witness(7, 1, 2);
        let mut forked = honest.base.inner_path.clone();
        let level = 0usize;
        forked[level].0 = forked[level].0 + F::ONE;
        let bad = honest.clone().with_inner_new_path(forked.clone());
        let inst = instance_with_forked_inner(&honest, &forked);
        let failures = mock_failures(&bad, inst);
        assert!(
            has_permutation_failure(&failures),
            "inner sibling fork at level {level} must break equality; got {failures:?}"
        );
    }

    #[test]
    fn b2_t2_outer_sibling_fork_is_rejected_by_equality() {
        let honest = revoke_witness();
        let mut forked = honest.base.outer_path.clone();
        let level = FULL_KEY_BITS - 1;
        forked[level].0 = forked[level].0 + F::ONE;
        let bad = honest.clone().with_outer_new_path(forked.clone());
        let inst = instance_with_forked_outer(&honest, &forked);
        let failures = mock_failures(&bad, inst);
        assert!(
            has_permutation_failure(&failures),
            "outer sibling fork at level {level} must break equality; got {failures:?}"
        );
    }

    #[test]
    fn b2_t3_honest_register_and_revoke_still_pass() {
        assert!(mock_ok(&register_witness(7, 1, 2)));
        assert!(mock_ok(&revoke_witness()));
    }

    #[test]
    fn b2_t4_equality_budget_is_two_times_256() {
        assert_eq!(FULL_KEY_BITS, 256);
        assert_eq!(SIBLING_EQUALITY_COUNT, 512);
    }

    // ---- R6.2-B.4: old aggregate count range lookups ---------------------

    /// Rebuild the 7-item public instance when the six aggregate count cells
    /// are replaced by explicit field values. C_Q = Poseidon(D_AGG,ce,cd,cr,b,rq),
    /// so both commitments (and hence both agent leaves / global roots) change.
    /// Event digest, versions, SMT paths and b_old/b_new are untouched.
    fn instance_with_count_fields(w: &FullKeyWitness, f: [F; 6]) -> Vec<F> {
        use crate::field::{d_aggregate, poseidon};
        let b = &w.base;
        let cq_old = poseidon::<6>([d_aggregate(), f[0], f[1], f[2], F::from(b.b_old), b.r_q_old]);
        let cq_new = poseidon::<6>([d_aggregate(), f[3], f[4], f[5], F::from(b.b_new), b.r_q_new]);
        let inner_old = SparseMerkleTree::new_full().fold_path(b.old_leaf_value(), &b.inner_path);
        let inner_new =
            SparseMerkleTree::new_full().fold_path(b.new_record_commitment(), &b.inner_path);
        let agent_old = crate::smt::agent_leaf(inner_old, cq_old);
        let agent_new = crate::smt::agent_leaf(inner_new, cq_new);
        let root_old = SparseMerkleTree::new_full().fold_path(agent_old, &b.outer_path);
        let root_new = SparseMerkleTree::new_full().fold_path(agent_new, &b.outer_path);
        vec![
            root_old,
            root_new,
            b.event_digest(),
            F::from(b.version_old),
            F::from(b.version_new),
            cq_old,
            cq_new,
        ]
    }

    /// Build a REGISTER DELETE witness (action=2, k=0,a=1) so the c_d delta is
    /// +1: useful for the c_d_old modular-wrap-around negative case.
    fn register_delete_witness(tag: u64, first_id: u64, event_id: u64) -> FullKeyWitness {
        let mut o0 = Oracle::new();
        let e1 = reg_event(first_id, 10, tag, crate::model::ACTION_DELETE, 5, 0);
        o0.register(&e1, e1.digest()).unwrap();
        fix_blinding(&mut o0, F::from(tag), 111);
        let epoch = o0.agent(&F::from(tag)).unwrap().version;
        let e2 = reg_event(event_id, 11, tag, crate::model::ACTION_DELETE, 5, epoch);
        let before = o0.clone();
        crate::f12::apply_event(&mut o0, &e2).unwrap();
        fix_blinding(&mut o0, F::from(tag), 222);
        crate::f12::build_full_key_witness_for_step(&before, &o0, &e2)
    }

    // B4-T1: old counts at domain boundaries 0 and 100 are accepted.
    #[test]
    fn b4_t1_old_count_boundaries_zero_and_hundred_pass() {
        // Use an honest witness and verify its old counts (0 for c_d/c_r on a
        // REGISTER EXPORT) are in-domain; then a field-override with c_e_old=0
        // still passes. The 100 boundary is exercised via c_e_old=100 with a
        // consistent new value (c_e_new=100, delta_e=0 for REGISTER DELETE).
        let w = register_witness(7, 1, 2);
        assert!(mock_ok(&w), "honest witness must pass");
        // REGISTER EXPORT here: ceo=1,cen=2. Override ceo=0, cen=1 to keep
        // cen-ceo=1; c_d/c_r unchanged. New commitment/root rebuilt.
        let zero = F::ZERO;
        let f0 = [
            zero,
            F::from(w.base.c_d_old),
            F::from(w.base.c_r_old),
            F::ONE,
            F::from(w.base.c_d_new),
            F::from(w.base.c_r_new),
        ];
        let w0 = w.clone().with_agg_count_fields(f0);
        let inst0 = instance_with_count_fields(&w, f0);
        assert!(mock_failures(&w0, inst0).is_empty(), "c_e_old=0 must pass");

        // REVOKE EXPORT: delta_e=-1, so ceo=100, cen=99 keeps the arithmetic
        // gate satisfied; both in-domain. c_d stays 0 so policy cen*cdn=0.
        let wr = revoke_witness();
        let f100 = [
            F::from(100u64),
            F::from(wr.base.c_d_old),
            F::from(wr.base.c_r_old),
            F::from(99u64),
            F::from(wr.base.c_d_new),
            F::from(wr.base.c_r_new),
        ];
        let w100 = wr.clone().with_agg_count_fields(f100);
        let inst100 = instance_with_count_fields(&wr, f100);
        assert!(
            mock_failures(&w100, inst100).is_empty(),
            "c_e_old=100 must pass"
        );
    }

    /// Assert an out-of-domain old-count witness fails *only* through the range
    /// lookup: every failure is a `VerifyFailure::Lookup` (so no
    /// arithmetic/policy/Poseidon `ConstraintNotSatisfied` or any other failure
    /// source), and the set of failing lookup indices is exactly `{expect_idx}`.
    fn lookup_indices(failures: &[VerifyFailure]) -> Vec<usize> {
        failures
            .iter()
            .filter_map(|f| match f {
                VerifyFailure::Lookup { lookup_index, .. } => Some(*lookup_index),
                _ => None,
            })
            .collect()
    }

    fn assert_old_count_lookup_only(w: &FullKeyWitness, f: [F; 6], label: &str, expect_idx: usize) {
        let bad = w.clone().with_agg_count_fields(f);
        let inst = instance_with_count_fields(w, f);
        let failures = mock_failures(&bad, inst);
        // B.4.1: encode the report's "unique failure source" claim directly:
        // non-Lookup failures are rejected as a class, not just one variant.
        assert!(
            !failures.is_empty()
                && failures
                    .iter()
                    .all(|f| matches!(f, VerifyFailure::Lookup { .. })),
            "{label}: every failure must be a range lookup; got {failures:?}"
        );
        // Range lookups are registered in configure() in array order:
        // 0=budget 1=b_old 2=b_new 3=c_e_new 4=c_d_new 5=c_r_new
        // 6=c_e_old 7=c_d_old 8=c_r_old. The failing lookup index set must be
        // exactly the overridden old count, not a new-count or budget lookup.
        // Duplicate reports at the same index are tolerated; any other index
        // is not.
        let indices: std::collections::BTreeSet<usize> =
            lookup_indices(&failures).into_iter().collect();
        let expected: std::collections::BTreeSet<usize> = [expect_idx].into_iter().collect();
        assert_eq!(
            indices, expected,
            "{label}: failing lookup index set must be {{{expect_idx}}}, got {indices:?}"
        );
    }

    // B4-T2: c_e_old = p-1 (modular -1), REGISTER EXPORT delta_e=+1 -> cen=0.
    #[test]
    fn b4_t2_ce_old_out_of_domain_rejected_by_lookup() {
        let w = register_witness(7, 1, 2);
        let m = -F::ONE; // p-1
        let f = [
            m,
            F::from(w.base.c_d_old),
            F::from(w.base.c_r_old),
            F::ZERO,
            F::from(w.base.c_d_new),
            F::from(w.base.c_r_new),
        ];
        assert_old_count_lookup_only(&w, f, "c_e_old=p-1", 6);
    }

    // B4-T3: c_d_old = p-1, REGISTER DELETE delta_d=+1 -> cdn=0.
    #[test]
    fn b4_t3_cd_old_out_of_domain_rejected_by_lookup() {
        let w = register_delete_witness(7, 1, 2);
        let m = -F::ONE;
        let f = [
            F::from(w.base.c_e_old),
            m,
            F::from(w.base.c_r_old),
            F::from(w.base.c_e_new),
            F::ZERO,
            F::from(w.base.c_r_new),
        ];
        assert_old_count_lookup_only(&w, f, "c_d_old=p-1", 7);
    }

    // B4-T4: c_r_old = p-1, REVOKE delta_r=+1 -> crn=0.
    #[test]
    fn b4_t4_cr_old_out_of_domain_rejected_by_lookup() {
        let w = revoke_witness();
        let m = -F::ONE;
        let f = [
            F::from(w.base.c_e_old),
            F::from(w.base.c_d_old),
            m,
            F::from(w.base.c_e_new),
            F::from(w.base.c_d_new),
            F::ZERO,
        ];
        assert_old_count_lookup_only(&w, f, "c_r_old=p-1", 8);
    }

    // B4-T5: honest REGISTER/REVOKE still pass (no regression).
    #[test]
    fn b4_t5_honest_transitions_no_regression() {
        assert!(mock_ok(&register_witness(7, 1, 2)));
        assert!(mock_ok(&register_delete_witness(7, 1, 2)));
        assert!(mock_ok(&revoke_witness()));
    }
}

#[cfg(test)]
mod b1_real_proof_tests {
    use super::*;
    use halo2_proofs::{
        plonk::{create_proof, keygen_pk, keygen_vk, verify_proof, SingleVerifier},
        poly::commitment::Params,
        transcript::{Blake2bRead, Blake2bWrite},
    };
    use pasta_curves::vesta;
    use rand::{rngs::StdRng, SeedableRng};
    use std::time::Instant;

    const K: u32 = 17;

    /// B1-T6: real create/verify for the SECOND transition (S1 -> S2).
    /// Ignored by default because K=17 real proving is expensive in debug mode.
    /// Run explicitly with:
    ///   cargo test --release -- --ignored b1_t6_second_transition_real_proof_roundtrip
    #[test]
    #[ignore = "expensive K=17 real proof; run explicitly in release mode"]
    fn b1_t6_second_transition_real_proof_roundtrip() {
        let (_, _, _, _, _, w2) = super::tests::coexist_setup();

        let t0 = Instant::now();
        let params = Params::<vesta::Affine>::new(K);
        let shape = FullKeyCircuit { witness: None };
        let vk = keygen_vk(&params, &shape).expect("keygen_vk");
        let pk = keygen_pk(&params, vk, &shape).expect("keygen_pk");
        let keygen_ms = t0.elapsed().as_millis();

        let instance = w2.instance();
        let inst_refs: Vec<&[F]> = vec![&instance];
        let all: Vec<&[&[F]]> = vec![&inst_refs];
        let circuit = FullKeyCircuit { witness: Some(w2) };

        let t1 = Instant::now();
        let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
        create_proof(
            &params,
            &pk,
            &[circuit],
            &all,
            StdRng::seed_from_u64(20261128),
            &mut transcript,
        )
        .expect("create_proof");
        let proof = transcript.finalize();
        let prove_ms = t1.elapsed().as_millis();
        assert!(!proof.is_empty(), "proof must not be empty");

        let t2 = Instant::now();
        let strategy = SingleVerifier::new(&params);
        let mut reader = Blake2bRead::init(&proof[..]);
        verify_proof(&params, pk.get_vk(), strategy, &all, &mut reader).expect("verify_proof");
        let verify_ms = t2.elapsed().as_millis();

        let csv = format!(
            "scenario,path_depth,k,keygen_ms,prove_ms,verify_ms,proof_bytes\n\
             B1_T6_second_transition,{FULL_KEY_BITS},{K},{keygen_ms},{prove_ms},{verify_ms},{}\n",
            proof.len()
        );
        std::fs::write("results/B1_T6_real_proof.csv", csv).expect("write cost csv");
        println!(
            "B1-T6: keygen={keygen_ms}ms prove={prove_ms}ms verify={verify_ms}ms proof={} bytes",
            proof.len()
        );
    }
}

#[cfg(test)]
mod b2_real_proof_tests {
    use super::*;
    use halo2_proofs::{
        plonk::{create_proof, keygen_pk, keygen_vk, verify_proof, SingleVerifier},
        poly::commitment::Params,
        transcript::{Blake2bRead, Blake2bWrite},
    };
    use pasta_curves::vesta;
    use rand::{rngs::StdRng, SeedableRng};
    use std::time::Instant;

    const K: u32 = 17;

    /// R6.2-B.1 acceptance: one real create/verify round-trip with all 512
    /// sibling equalities active. Ignored by default because K=17 real proving
    /// is expensive; run explicitly with:
    ///   cargo test --release -- --ignored b2_t5_sibling_equality_real_proof_roundtrip
    #[test]
    #[ignore = "expensive K=17 real proof; run explicitly in release mode"]
    fn b2_t5_sibling_equality_real_proof_roundtrip() {
        let w = super::tests::register_witness(7, 1, 2);

        let t0 = Instant::now();
        let params = Params::<vesta::Affine>::new(K);
        let shape = FullKeyCircuit { witness: None };
        let vk = keygen_vk(&params, &shape).expect("keygen_vk");
        let pk = keygen_pk(&params, vk, &shape).expect("keygen_pk");
        let keygen_ms = t0.elapsed().as_millis();

        let instance = w.instance();
        let inst_refs: Vec<&[F]> = vec![&instance];
        let all: Vec<&[&[F]]> = vec![&inst_refs];
        let circuit = FullKeyCircuit { witness: Some(w) };

        let t1 = Instant::now();
        let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
        create_proof(
            &params,
            &pk,
            &[circuit],
            &all,
            StdRng::seed_from_u64(20261128),
            &mut transcript,
        )
        .expect("create_proof");
        let proof = transcript.finalize();
        let prove_ms = t1.elapsed().as_millis();
        assert!(!proof.is_empty(), "proof must not be empty");

        let t2 = Instant::now();
        let strategy = SingleVerifier::new(&params);
        let mut reader = Blake2bRead::init(&proof[..]);
        verify_proof(&params, pk.get_vk(), strategy, &all, &mut reader).expect("verify_proof");
        let verify_ms = t2.elapsed().as_millis();

        let csv = format!(
            "scenario,path_depth,k,keygen_ms,prove_ms,verify_ms,proof_bytes\n\
             B2_T5_sibling_equality,{FULL_KEY_BITS},{K},{keygen_ms},{prove_ms},{verify_ms},{}\n",
            proof.len()
        );
        std::fs::write("results/B2_T5_real_proof.csv", csv).expect("write cost csv");
        println!(
            "B2-T5: eq={SIBLING_EQUALITY_COUNT} keygen={keygen_ms}ms prove={prove_ms}ms verify={verify_ms}ms proof={} bytes",
            proof.len()
        );
    }
}

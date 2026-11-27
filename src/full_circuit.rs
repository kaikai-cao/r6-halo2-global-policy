//! Stage D (final): single-step authorization state-transition circuit.
//!
//! Public inputs (instance column):
//!   [0] old_global_root   [1] new_global_root   [2] C_event
//!   [3] version_old       [4] version_new       [5] C_Q_old   [6] C_Q_new
//!
//! Private witness binds: certified event fields, aggregate increment + policy,
//! old/new record commitments (ACTIVE->REVOKED), inner SMT path for the single
//! grant leaf, outer SMT path for the agent state leaf. Both layers use the same
//! sibling path for old/new states (only one leaf changes per step).
//!
//! Soundness detail: every field feeding a Poseidon commitment is permutation-
//! copied from the arithmetic witness column, so the policy checked in arithmetic
//! is the same aggregate committed in C_Q.
//!
//! Trust boundary: issuer signatures verified outside by Registry; C_event is the
//! certified digest. No in-circuit signature, no consensus, no recursion.

use std::fmt;

use ff::Field;
use halo2_gadgets::poseidon::{
    primitives::{ConstantLength, P128Pow5T3},
    Hash, Pow5Chip, Pow5Config,
};
use halo2_proofs::{
    circuit::{AssignedCell, Layouter, SimpleFloorPlanner, Value},
    dev::MockProver,
    plonk::{
        Advice, Circuit, Column, ConstraintSystem, Constraints, Error, Expression, Fixed, Instance,
        Selector, TableColumn,
    },
    poly::Rotation,
};
use pasta_curves::pallas::Base as F;

use crate::field::{d_aggregate, d_event, d_node, d_record, field_to_hex, poseidon};
use crate::model::{BUDGET_MAX, STATUS_ACTIVE, STATUS_REVOKED};
use crate::smt::{agent_leaf as outer_agent_leaf, SparseMerkleTree};
use crate::state::{INNER_DEPTH, OUTER_DEPTH};

/// Private witness for one full transition step.
#[derive(Clone)]
pub struct FullWitness {
    pub kind: u64, // 1 REGISTER, 2 REVOKE
    pub id: F,
    pub issuer: F,
    pub tag: F,
    pub action: u64, // 1 EXPORT, 2 DELETE
    pub budget: u64,
    pub epoch: u64,
    pub c_e_old: u64,
    pub c_d_old: u64,
    pub c_r_old: u64,
    pub b_old: u64,
    pub c_e_new: u64,
    pub c_d_new: u64,
    pub c_r_new: u64,
    pub b_new: u64,
    pub version_old: u64,
    pub version_new: u64,
    /// Private aggregate blindings persisted in the old/new Agent states.
    /// These replace version in C_Q; version remains a separate public field.
    ///
    /// F1.4.1: deliberately NOT printed by `Debug`. A derived impl would emit
    /// these secrets on any `println!("{:?}", witness)` or nested log.
    pub r_q_old: F,
    pub r_q_new: F,
    pub record_epoch_old: u64,
    pub record_epoch_new: u64,
    // paths (sibling, leaf_is_right) bottom-up, shared by old/new states
    pub inner_path: Vec<(F, bool)>,
    pub outer_path: Vec<(F, bool)>,
    // Test-only override used to create an inconsistent old leaf. Honest
    // witnesses must set this to None; the circuit gate still rejects any
    // value that differs from the in-circuit ACTIVE record commitment.
    pub old_leaf_override: Option<F>,
}

impl fmt::Debug for FullWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // F1.4.1-R1: FullWitness is a PRIVATE witness container. Every field is
        // protected authorization data: event kind/id/issuer/tag/action/budget/
        // epoch, old/new aggregate tuples, versions, record epochs, blindings
        // and the SMT path siblings. Emit only structure that reveals no value:
        // path lengths and whether an optional override is present. No field
        // VALUE (neither plaintext nor hex) is printed.
        f.debug_struct("FullWitness")
            .field("inner_path_len", &self.inner_path.len())
            .field("outer_path_len", &self.outer_path.len())
            .field(
                "old_leaf_override_present",
                &self.old_leaf_override.is_some(),
            )
            .finish()
    }
}

impl FullWitness {
    pub fn old_record_commitment(&self) -> F {
        // REGISTER: old leaf is empty (zero). REVOKE: commitment of stored ACTIVE record.
        if self.kind == 1 {
            F::ZERO
        } else {
            poseidon::<8>([
                d_record(),
                self.id,
                self.issuer,
                self.tag,
                F::from(self.action),
                F::from(self.budget),
                F::from(self.record_epoch_old),
                F::from(STATUS_ACTIVE),
            ])
        }
    }
    pub fn old_leaf_value(&self) -> F {
        self.old_leaf_override
            .unwrap_or_else(|| self.old_record_commitment())
    }
    pub fn new_record_commitment(&self) -> F {
        let status = if self.kind == 1 {
            STATUS_ACTIVE
        } else {
            STATUS_REVOKED
        };
        poseidon::<8>([
            d_record(),
            self.id,
            self.issuer,
            self.tag,
            F::from(self.action),
            F::from(self.budget),
            F::from(self.record_epoch_new),
            F::from(status),
        ])
    }
    pub fn event_digest(&self) -> F {
        let k = if self.kind == 1 {
            F::ONE
        } else {
            F::from(2u64)
        };
        poseidon::<8>([
            d_event(),
            k,
            self.id,
            self.issuer,
            self.tag,
            F::from(self.action),
            F::from(self.budget),
            F::from(self.epoch),
        ])
    }
    pub fn c_q(&self, c_e: u64, c_d: u64, c_r: u64, b: u64, r_q: F) -> F {
        poseidon::<6>([
            d_aggregate(),
            F::from(c_e),
            F::from(c_d),
            F::from(c_r),
            F::from(b),
            r_q,
        ])
    }
    pub fn c_q_old(&self) -> F {
        self.c_q(
            self.c_e_old,
            self.c_d_old,
            self.c_r_old,
            self.b_old,
            self.r_q_old,
        )
    }
    pub fn c_q_new(&self) -> F {
        self.c_q(
            self.c_e_new,
            self.c_d_new,
            self.c_r_new,
            self.b_new,
            self.r_q_new,
        )
    }

    pub fn inner_root_old(&self) -> F {
        SparseMerkleTree::new(INNER_DEPTH).fold_path(self.old_leaf_value(), &self.inner_path)
    }
    pub fn inner_root_new(&self) -> F {
        SparseMerkleTree::new(OUTER_DEPTH.min(INNER_DEPTH))
            .fold_path(self.new_record_commitment(), &self.inner_path)
    }
    pub fn agent_leaf_old(&self) -> F {
        outer_agent_leaf(self.inner_root_old(), self.c_q_old())
    }
    pub fn agent_leaf_new(&self) -> F {
        outer_agent_leaf(self.inner_root_new(), self.c_q_new())
    }
    pub fn global_root_old(&self) -> F {
        SparseMerkleTree::new(OUTER_DEPTH).fold_path(self.agent_leaf_old(), &self.outer_path)
    }
    pub fn global_root_new(&self) -> F {
        SparseMerkleTree::new(OUTER_DEPTH).fold_path(self.agent_leaf_new(), &self.outer_path)
    }

    // ---- R6.1-B: off-circuit full-key helpers ---------------------------
    //
    // These do NOT change the legacy 4-level helpers above. They let the same
    // witness container carry 256-level full-key paths for FullKeyCircuit while
    // every existing F1.x test keeps using the frozen legacy semantics.

    pub fn full_inner_root_old(&self) -> F {
        SparseMerkleTree::new_full().fold_path(self.old_leaf_value(), &self.inner_path)
    }
    pub fn full_inner_root_new(&self) -> F {
        SparseMerkleTree::new_full().fold_path(self.new_record_commitment(), &self.inner_path)
    }
    pub fn full_agent_leaf_old(&self) -> F {
        outer_agent_leaf(self.full_inner_root_old(), self.c_q_old())
    }
    pub fn full_agent_leaf_new(&self) -> F {
        outer_agent_leaf(self.full_inner_root_new(), self.c_q_new())
    }
    pub fn full_global_root_old(&self) -> F {
        SparseMerkleTree::new_full().fold_path(self.full_agent_leaf_old(), &self.outer_path)
    }
    pub fn full_global_root_new(&self) -> F {
        SparseMerkleTree::new_full().fold_path(self.full_agent_leaf_new(), &self.outer_path)
    }
    pub fn full_instance(&self) -> Vec<F> {
        vec![
            self.full_global_root_old(),
            self.full_global_root_new(),
            self.event_digest(),
            F::from(self.version_old),
            F::from(self.version_new),
            self.c_q_old(),
            self.c_q_new(),
        ]
    }

    pub fn instance(&self) -> Vec<F> {
        vec![
            self.global_root_old(),
            self.global_root_new(),
            self.event_digest(),
            F::from(self.version_old),
            F::from(self.version_new),
            self.c_q_old(),
            self.c_q_new(),
        ]
    }
}

#[derive(Clone, Debug)]
pub struct FullConfig {
    poseidon: Pow5Config<F, 3, 2>,
    // arithmetic witness columns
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
    // generic hash word columns
    wa: [Column<Advice>; 8],
    // path select columns
    sel_cur: Column<Advice>,
    sel_sib: Column<Advice>,
    sel_bit: Column<Advice>,
    sel_left: Column<Advice>,
    sel_right: Column<Advice>,
    wn: [Column<Advice>; 3],
    root_cell: Column<Advice>,
    input: Column<Advice>,
    const_col: Column<Fixed>,
    instance: Column<Instance>,
    // arithmetic gates
    q_arith: Selector,
    q_bool: Selector,
    q_policy: Selector,
    q_epoch: Selector,
    q_range: Selector,
    range_table: TableColumn,
    // domain-tag gates (word[0] == constant)
    // path gates
    q_bit: Selector,
    q_select: Selector,
    // old leaf binding: old_leaf = (kind - 1) * in-circuit old ACTIVE record hash
    q_old_leaf: Selector,
    old_leaf_col: Column<Advice>,
    old_rec_hash_col: Column<Advice>,
    // canonical u64 bit decomposition for id and tag
    q_bitdec: Selector,
    bit_col: Column<Advice>,
    acc_col: Column<Advice>,
    pow2_col: Column<Fixed>,
}

#[derive(Clone, Debug)]
pub struct FullCircuit {
    pub witness: Option<FullWitness>,
}

// ---- helper: assign words from either a constant (with domain-tag selector) or a copied cell ----
enum Word<'a> {
    Const(F),
    Copy(&'a AssignedCell<F, F>),
}

impl FullConfig {
    fn words<'a, L: Layouter<F>>(
        &self,
        layouter: &mut L,
        src: &[Word<'a>],
        name: &'static str,
    ) -> Result<Vec<AssignedCell<F, F>>, Error> {
        layouter.assign_region(
            || name,
            |mut region| {
                let mut out = Vec::new();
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
        let init_ns = format!("{name}_init");
        let hash_ns = format!("{name}_hash");
        let chip = Pow5Chip::construct(self.poseidon.clone());
        let hasher = Hash::<_, _, P128Pow5T3, ConstantLength<N>, 3, 2>::init(
            chip,
            layouter.namespace(|| init_ns),
        )?;
        hasher.hash(layouter.namespace(|| hash_ns), words)
    }

    fn walk<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        leaf: AssignedCell<F, F>,
        path: &[(F, bool)],
        index_bits: &[AssignedCell<F, F>],
        name: &str,
    ) -> Result<AssignedCell<F, F>, Error> {
        assert_eq!(path.len(), self.path_depth());
        assert!(index_bits.len() >= path.len());
        let mut current = leaf;
        for (i, (sib, _host_bit)) in path.iter().enumerate() {
            let (left, right) = layouter.assign_region(
                || format!("{name}_sel_{i}"),
                |mut region| {
                    let c = current.copy_advice(|| "cur", &mut region, self.sel_cur, 0)?;
                    let s =
                        region.assign_advice(|| "sib", self.sel_sib, 0, || Value::known(*sib))?;
                    // Direction bit is copied from the in-circuit canonical index bits.
                    let b =
                        index_bits[i].copy_advice(|| "index_bit", &mut region, self.sel_bit, 0)?;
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
                    Ok((l, r))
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
        }
        Ok(current)
    }

    /// Decompose a field element into 64 canonical little-endian u64 bits.
    /// The final accumulator is constrained equal to the source cell, so a
    /// field value outside [0, 2^64) cannot be silently truncated.
    fn decompose_u64<L: Layouter<F>>(
        &self,
        layouter: &mut L,
        cell: &AssignedCell<F, F>,
        name: &str,
    ) -> Result<Vec<AssignedCell<F, F>>, Error> {
        let (bits, acc_last) = layouter.assign_region(
            || name,
            |mut region| {
                let mut bits = Vec::with_capacity(64);
                let mut acc_prev =
                    region.assign_advice(|| "acc0", self.acc_col, 0, || Value::known(F::ZERO))?;
                for i in 0..64 {
                    self.q_bitdec.enable(&mut region, i)?;
                    let bit = region.assign_advice(
                        || format!("bit_{i}"),
                        self.bit_col,
                        i,
                        || {
                            cell.value()
                                .copied()
                                .map(|v| F::from((v.to_repr_u64() >> i) & 1))
                        },
                    )?;
                    let pow2 = F::from(1u64 << i);
                    region.assign_fixed(
                        || format!("pow2_{i}"),
                        self.pow2_col,
                        i,
                        || Value::known(pow2),
                    )?;
                    acc_prev = region.assign_advice(
                        || format!("acc_{}", i + 1),
                        self.acc_col,
                        i + 1,
                        || {
                            acc_prev
                                .value()
                                .copied()
                                .zip(bit.value().copied())
                                .map(|(a, b)| a + b * pow2)
                        },
                    )?;
                    bits.push(bit);
                }
                Ok((bits, acc_prev))
            },
        )?;
        layouter.assign_region(
            || "u64_recompose_equal",
            |mut region| region.constrain_equal(acc_last.cell(), cell.cell()),
        )?;
        Ok(bits)
    }

    fn path_depth(&self) -> usize {
        INNER_DEPTH
    }
}

impl Circuit<F> for FullCircuit {
    type Config = FullConfig;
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
        let wa = [
            meta.advice_column(),
            meta.advice_column(),
            meta.advice_column(),
            meta.advice_column(),
            meta.advice_column(),
            meta.advice_column(),
            meta.advice_column(),
            meta.advice_column(),
        ];
        let sel_cur = meta.advice_column();
        let sel_sib = meta.advice_column();
        let sel_bit = meta.advice_column();
        let sel_left = meta.advice_column();
        let sel_right = meta.advice_column();
        let wn = [
            meta.advice_column(),
            meta.advice_column(),
            meta.advice_column(),
        ];
        let root_cell = meta.advice_column();
        let old_leaf_col = meta.advice_column();
        let old_rec_hash_col = meta.advice_column();
        let bit_col = meta.advice_column();
        let acc_col = meta.advice_column();
        let pow2_col = meta.fixed_column();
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
        let q_bitdec = meta.selector();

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
            sel_bit,
            sel_left,
            sel_right,
            root_cell,
            old_leaf_col,
            old_rec_hash_col,
            bit_col,
            acc_col,
        ] {
            meta.enable_equality(c);
        }
        for c in wa.iter() {
            meta.enable_equality(*c);
        }
        for c in wn.iter() {
            meta.enable_equality(*c);
        }
        meta.enable_equality(input);

        let state = [
            meta.advice_column(),
            meta.advice_column(),
            meta.advice_column(),
        ];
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
        let const_col = rc_b[0];
        let poseidon = Pow5Chip::configure::<P128Pow5T3>(meta, state, input, rc_a, rc_b);

        // aggregate arithmetic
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
        // old_leaf = (kind - 1) * in-circuit old ACTIVE record commitment.
        // kind=1 (REGISTER) => old_leaf = 0; kind=2 (REVOKE) => old_leaf = hash.
        meta.create_gate("old leaf binding", |meta| {
            let q = meta.query_selector(q_old_leaf);
            let one = Expression::Constant(F::ONE);
            let k = meta.query_advice(kind, Rotation::cur()) - one;
            let ol = meta.query_advice(old_leaf_col, Rotation::cur());
            let h = meta.query_advice(old_rec_hash_col, Rotation::cur());
            Constraints::with_selector(q, vec![ol - k * h])
        });
        // Canonical u64 decomposition: bit boolean + running accumulator.
        meta.create_gate("u64 bit decomposition", |meta| {
            let q = meta.query_selector(q_bitdec);
            let one = Expression::Constant(F::ONE);
            let b = meta.query_advice(bit_col, Rotation::cur());
            let acc = meta.query_advice(acc_col, Rotation::cur());
            let acc_next = meta.query_advice(acc_col, Rotation::next());
            let pow2 = meta.query_fixed(pow2_col);
            Constraints::with_selector(
                q,
                vec![b.clone() * (one - b.clone()), acc_next - acc - b * pow2],
            )
        });
        for col in [budget, b_old, b_new, c_e_new, c_d_new, c_r_new] {
            meta.lookup(move |meta| {
                let q = meta.query_selector(q_range);
                let input = meta.query_advice(col, Rotation::cur()) * q;
                vec![(input, range_table)]
            });
        }
        // bit boolean + child select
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

        FullConfig {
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
            root_cell,
            input,
            const_col,
            instance,
            q_arith,
            q_bool,
            q_policy,
            q_epoch,
            q_range,
            range_table,
            q_bit,
            q_select,
            q_old_leaf,
            old_leaf_col,
            old_rec_hash_col,
            q_bitdec,
            bit_col,
            acc_col,
            pow2_col,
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
        let w = match &self.witness {
            Some(w) => w,
            None => return Ok(()),
        };

        // arithmetic block: assign all fields to their witness columns
        let cells = layouter.assign_region(
            || "arithmetic",
            |mut region| {
                config.q_arith.enable(&mut region, 0)?;
                config.q_bool.enable(&mut region, 0)?;
                config.q_policy.enable(&mut region, 0)?;
                config.q_epoch.enable(&mut region, 0)?;
                config.q_range.enable(&mut region, 0)?;
                let a = &mut region;
                let av = |a: &mut halo2_proofs::circuit::Region<'_, F>, col, v: u64| {
                    a.assign_advice(|| "w", col, 0, || Value::known(F::from(v)))
                };
                let af = |a: &mut halo2_proofs::circuit::Region<'_, F>, col, v: F| {
                    a.assign_advice(|| "w", col, 0, || Value::known(v))
                };
                Ok((
                    af(a, config.id, w.id)?,
                    af(a, config.issuer, w.issuer)?,
                    af(a, config.tag, w.tag)?,
                    av(a, config.kind, w.kind)?,
                    av(a, config.action, w.action)?,
                    av(a, config.budget, w.budget)?,
                    av(a, config.epoch, w.epoch)?,
                    av(a, config.c_e_old, w.c_e_old)?,
                    av(a, config.c_d_old, w.c_d_old)?,
                    av(a, config.c_r_old, w.c_r_old)?,
                    av(a, config.b_old, w.b_old)?,
                    av(a, config.c_e_new, w.c_e_new)?,
                    av(a, config.c_d_new, w.c_d_new)?,
                    av(a, config.c_r_new, w.c_r_new)?,
                    av(a, config.b_new, w.b_new)?,
                    av(a, config.version_old, w.version_old)?,
                    av(a, config.version_new, w.version_new)?,
                    af(a, config.r_q_old, w.r_q_old)?,
                    af(a, config.r_q_new, w.r_q_new)?,
                    av(a, config.record_epoch_old, w.record_epoch_old)?,
                    av(a, config.record_epoch_new, w.record_epoch_new)?,
                    a.assign_advice(
                        || "old_leaf",
                        config.old_leaf_col,
                        0,
                        || Value::known(w.old_leaf_value()),
                    )?,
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

        // Canonical u64 decomposition for the two SMT keys. Gate enforces no truncation.
        let id_bits = config.decompose_u64(&mut layouter, &id_cell, "id_u64_bits")?;
        let tag_bits = config.decompose_u64(&mut layouter, &tag_cell, "tag_u64_bits")?;

        // event digest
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

        // old record commitment (revoke) / zero (register)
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
        // Bind the host-supplied old leaf cell to the in-circuit hash.
        // REGISTER (kind=1 => k=0): old_leaf = 0.
        // REVOKE    (kind=2 => k=1): old_leaf = old_rec_hash.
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

        // new record commitment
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

        // aggregate commitments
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

        // inner paths (old/new share siblings; direction bits come from grant_id)
        let inner_old_root = config.walk(
            &mut layouter,
            old_leaf_cell,
            &w.inner_path,
            &id_bits[..INNER_DEPTH],
            "inner_old",
        )?;
        let inner_new_root = config.walk(
            &mut layouter,
            new_leaf,
            &w.inner_path,
            &id_bits[..INNER_DEPTH],
            "inner_new",
        )?;

        // outer agent leaves: H(D_AGENTLEAF, inner_root, C_Q)
        let agent_old = config.words(
            &mut layouter,
            &[
                Word::Const(crate::smt::agent_leaf_tag()),
                Word::Copy(&inner_old_root),
                Word::Copy(&c_q_old),
            ],
            "agent_old_words",
        )?;
        let agent_old_leaf =
            config.hash::<3, _>(&mut layouter, agent_old.try_into().unwrap(), "agent_old")?;
        let agent_new = config.words(
            &mut layouter,
            &[
                Word::Const(crate::smt::agent_leaf_tag()),
                Word::Copy(&inner_new_root),
                Word::Copy(&c_q_new),
            ],
            "agent_new_words",
        )?;
        let agent_new_leaf =
            config.hash::<3, _>(&mut layouter, agent_new.try_into().unwrap(), "agent_new")?;

        // outer paths (direction bits come from tag)
        let global_old = config.walk(
            &mut layouter,
            agent_old_leaf,
            &w.outer_path,
            &tag_bits[..OUTER_DEPTH],
            "outer_old",
        )?;
        let global_new = config.walk(
            &mut layouter,
            agent_new_leaf,
            &w.outer_path,
            &tag_bits[..OUTER_DEPTH],
            "outer_new",
        )?;

        // bind to public instance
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
        let _ = (tag_cell, crn);
        Ok(())
    }
}

// F -> u64 helper used above; values in this prototype are small field elements.
trait ToU64 {
    fn to_repr_u64(&self) -> u64;
}
impl ToU64 for F {
    fn to_repr_u64(&self) -> u64 {
        use ff::PrimeField;
        let r = self.to_repr();
        let mut v = 0u64;
        for (i, b) in r.as_ref().iter().take(8).enumerate() {
            v |= (*b as u64) << (8 * i);
        }
        v
    }
}

#[cfg(test)]
pub(crate) mod test_helpers {
    use super::*;
    use crate::model::{reg_event, revoke_event, Oracle, ACTION_EXPORT};

    pub(crate) const K: u32 = 14;

    pub(crate) fn register_witness() -> FullWitness {
        let mut o0 = Oracle::new();
        let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
        o0.register(&e1, e1.digest()).unwrap();
        let tag = F::from(7u64);
        let st0 = o0.agent(&tag).unwrap();
        let mut inner0 = SparseMerkleTree::new(INNER_DEPTH);
        for r in &st0.records {
            inner0.set(inner0.index_of(&r.id), r.commitment());
        }
        let id2 = F::from(2u64);
        let inner_path = inner0.path(inner0.index_of(&id2));
        let c_q0 = o0.commitment_of(tag);
        let mut outer0 = SparseMerkleTree::new(OUTER_DEPTH);
        outer0.set(outer0.index_of(&tag), outer_agent_leaf(inner0.root(), c_q0));
        let outer_path = outer0.path(outer0.index_of(&tag));

        let e2 = reg_event(2, 11, 7, ACTION_EXPORT, 30, 1);
        let mut o1 = o0.clone();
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

    pub(crate) fn revoke_witness() -> FullWitness {
        let mut o0 = Oracle::new();
        let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
        o0.register(&e1, e1.digest()).unwrap();
        let tag = F::from(7u64);
        let st0 = o0.agent(&tag).unwrap();
        let old_record = st0.records[0].clone();
        let mut inner0 = SparseMerkleTree::new(INNER_DEPTH);
        for r in &st0.records {
            inner0.set(inner0.index_of(&r.id), r.commitment());
        }
        let inner_path = inner0.path(inner0.index_of(&old_record.id));
        let c_q0 = o0.commitment_of(tag);
        let mut outer0 = SparseMerkleTree::new(OUTER_DEPTH);
        outer0.set(outer0.index_of(&tag), outer_agent_leaf(inner0.root(), c_q0));
        let outer_path = outer0.path(outer0.index_of(&tag));

        let rev = revoke_event(1, 10, 7, ACTION_EXPORT, 30, 1);
        let mut o1 = o0.clone();
        o1.revoke(&rev, rev.digest(), old_record.commitment())
            .unwrap();
        let st1 = o1.agent(&tag).unwrap();

        FullWitness {
            kind: 2,
            id: old_record.id,
            issuer: old_record.issuer,
            tag,
            action: old_record.action,
            budget: old_record.budget,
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
            record_epoch_old: old_record.epoch,
            record_epoch_new: st1.version,
            inner_path,
            outer_path,
            old_leaf_override: None,
        }
    }

    pub(crate) fn mock_result(
        w: &FullWitness,
        instance: Vec<F>,
    ) -> Result<(), Vec<halo2_proofs::dev::VerifyFailure>> {
        MockProver::run(
            K,
            &FullCircuit {
                witness: Some(w.clone()),
            },
            vec![instance],
        )
        .expect("MockProver::run")
        .verify()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::field_to_hex;
    use crate::model::{reg_event, Oracle, ACTION_EXPORT};

    /// Test-only fixed blinding: these fixtures construct the same witness
    /// multiple times, so they pin rho instead of using the OS CSPRNG.
    fn fix_blinding(o: &mut Oracle, tag: F, value: u64) {
        let key = field_to_hex(&tag);
        o.agents.get_mut(&key).unwrap().aggregate_blinding = F::from(value);
    }

    fn mk_register_witness() -> FullWitness {
        // Build a real 2-step Oracle state: register g1 then g2, prove the g2 step.
        let mut o0 = Oracle::new();
        let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
        o0.register(&e1, e1.digest()).unwrap();
        fix_blinding(&mut o0, F::from(7u64), 111);

        // inner tree for agent BEFORE the step (1 record id=1)
        let tag = F::from(7u64);
        let st0 = o0.agent(&tag).unwrap();
        let mut inner0 = SparseMerkleTree::new(INNER_DEPTH);
        for r in &st0.records {
            inner0.set(inner0.index_of(&r.id), r.commitment());
        }
        // register g2 at id=2; empty old leaf
        let id2 = F::from(2u64);
        let inner_idx = inner0.index_of(&id2);
        let inner_path = inner0.path(inner_idx);

        // outer tree BEFORE (one agent leaf at tag index)
        let c_q0 = o0.commitment_of(tag);
        let inner_root0 = inner0.root();
        let mut outer0 = SparseMerkleTree::new(OUTER_DEPTH);
        outer0.set(outer0.index_of(&tag), outer_agent_leaf(inner_root0, c_q0));
        let outer_path = outer0.path(outer0.index_of(&tag));

        // AFTER aggregates
        let e2 = reg_event(2, 11, 7, ACTION_EXPORT, 30, 1);
        let mut o1 = o0.clone();
        o1.register(&e2, e2.digest()).unwrap();
        fix_blinding(&mut o1, tag, 222);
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

    #[test]
    fn d_full_off_circuit_roots_match_rebuild() {
        let w = mk_register_witness();
        // Recompute expected global root from the actual Oracle after-state.
        let mut o = Oracle::new();
        let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
        o.register(&e1, e1.digest()).unwrap();
        fix_blinding(&mut o, F::from(7u64), 111);
        let e2 = reg_event(2, 11, 7, ACTION_EXPORT, 30, 1);
        o.register(&e2, e2.digest()).unwrap();
        fix_blinding(&mut o, F::from(7u64), 222);
        let tag = F::from(7u64);
        let st = o.agent(&tag).unwrap();
        let mut inner = SparseMerkleTree::new(INNER_DEPTH);
        for r in &st.records {
            inner.set(inner.index_of(&r.id), r.commitment());
        }
        let mut outer = SparseMerkleTree::new(OUTER_DEPTH);
        outer.set(
            outer.index_of(&tag),
            outer_agent_leaf(inner.root(), o.commitment_of(tag)),
        );
        assert_eq!(
            w.global_root_new(),
            outer.root(),
            "witness new root must match rebuilt state"
        );
        assert_ne!(w.global_root_old(), w.global_root_new());
    }

    #[test]
    fn d_full_register_mockprover_passes() {
        let w = mk_register_witness();
        let circuit = FullCircuit {
            witness: Some(w.clone()),
        };
        let prover = MockProver::run(14, &circuit, vec![w.instance()]).expect("run");
        prover
            .verify()
            .expect("valid full step must pass MockProver");
    }
}

#[cfg(test)]
mod real_proof_tests {
    use super::*;
    use crate::field::field_to_hex;
    use crate::full_circuit::test_helpers::revoke_witness;
    use crate::model::{reg_event, Oracle, ACTION_EXPORT};
    use halo2_proofs::{
        plonk::{create_proof, keygen_pk, keygen_vk, verify_proof, SingleVerifier},
        poly::commitment::Params,
        transcript::{Blake2bRead, Blake2bWrite},
    };
    use pasta_curves::vesta;
    use rand::{rngs::StdRng, SeedableRng};

    const K: u32 = 14;

    /// Test-only fixed blinding for a reusable real-proof fixture.
    fn fix_blinding(o: &mut Oracle, tag: F, value: u64) {
        let key = field_to_hex(&tag);
        o.agents.get_mut(&key).unwrap().aggregate_blinding = F::from(value);
    }

    fn witness() -> FullWitness {
        let mut o = Oracle::new();
        let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
        o.register(&e1, e1.digest()).unwrap();
        fix_blinding(&mut o, F::from(7u64), 111);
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
        fix_blinding(&mut o1, tag, 222);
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

    #[test]
    fn d_full_real_proof_roundtrip() {
        let params = Params::<vesta::Affine>::new(K);
        let shape = FullCircuit { witness: None };
        let vk = keygen_vk(&params, &shape).expect("keygen_vk");
        let pk = keygen_pk(&params, vk, &shape).expect("keygen_pk");

        let w = witness();
        let instance = w.instance();
        let circuit = FullCircuit { witness: Some(w) };
        let inst_refs: Vec<&[F]> = vec![&instance];
        let all: Vec<&[&[F]]> = vec![&inst_refs];

        let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
        create_proof(
            &params,
            &pk,
            &[circuit],
            &all,
            StdRng::seed_from_u64(20261127),
            &mut transcript,
        )
        .expect("create_proof");
        let proof = transcript.finalize();
        assert!(!proof.is_empty());

        let strategy = SingleVerifier::new(&params);
        let mut reader = Blake2bRead::init(&proof[..]);
        assert!(
            verify_proof(&params, pk.get_vk(), strategy, &all, &mut reader).is_ok(),
            "valid full-step proof must verify"
        );
        println!("REGISTER real proof verified: {} bytes", proof.len());
    }

    #[test]
    fn d_revoke_real_proof_roundtrip() {
        use std::time::Instant;
        let t0 = Instant::now();
        let params = Params::<vesta::Affine>::new(K);
        let shape = FullCircuit { witness: None };
        let vk = keygen_vk(&params, &shape).expect("keygen_vk");
        let pk = keygen_pk(&params, vk, &shape).expect("keygen_pk");
        let keygen_ms = t0.elapsed().as_millis();

        let t1 = Instant::now();
        let w = revoke_witness();
        let instance = w.instance();
        let circuit = FullCircuit { witness: Some(w) };
        let inst_refs: Vec<&[F]> = vec![&instance];
        let all: Vec<&[&[F]]> = vec![&inst_refs];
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

        let t2 = Instant::now();
        let strategy = SingleVerifier::new(&params);
        let mut reader = Blake2bRead::init(&proof[..]);
        assert!(
            verify_proof(&params, pk.get_vk(), strategy, &all, &mut reader).is_ok(),
            "valid REVOKE proof must verify"
        );
        println!(
            "REVOKE real proof verified: {} bytes, keygen={}ms, prove={}ms, verify={}ms",
            proof.len(),
            keygen_ms,
            prove_ms,
            t2.elapsed().as_millis()
        );
    }
}

#[cfg(test)]
mod attack_tests {
    use super::*;
    use crate::field::field_to_hex;
    use crate::model::{reg_event, Oracle, ACTION_EXPORT};

    const K: u32 = 14;

    /// Test-only fixed blinding: attack fixtures call w() repeatedly and
    /// compare instances across calls; production uses OS CSPRNG.
    fn fix_blinding(o: &mut Oracle, tag: F, value: u64) {
        let key = field_to_hex(&tag);
        o.agents.get_mut(&key).unwrap().aggregate_blinding = F::from(value);
    }

    fn w() -> FullWitness {
        let mut o = Oracle::new();
        let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
        o.register(&e1, e1.digest()).unwrap();
        fix_blinding(&mut o, F::from(7u64), 111);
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
        fix_blinding(&mut o1, tag, 222);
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

    fn verify(inst: Vec<F>) -> bool {
        let circuit = FullCircuit { witness: Some(w()) };
        MockProver::run(K, &circuit, vec![inst])
            .expect("run")
            .verify()
            .is_ok()
    }

    #[test]
    fn d_t01_valid_instance_passes() {
        assert!(verify(w().instance()));
    }

    #[test]
    fn d_t02_tampered_old_root_rejected() {
        let mut i = w().instance();
        i[0] += F::ONE;
        assert!(!verify(i));
    }
    #[test]
    fn d_t03_tampered_new_root_rejected() {
        let mut i = w().instance();
        i[1] += F::ONE;
        assert!(!verify(i));
    }
    #[test]
    fn d_t04_tampered_event_digest_rejected() {
        let mut i = w().instance();
        i[2] += F::ONE;
        assert!(!verify(i));
    }
    #[test]
    fn d_t05_tampered_version_old_rejected() {
        let mut i = w().instance();
        i[3] += F::ONE;
        assert!(!verify(i));
    }
    #[test]
    fn d_t06_tampered_cq_old_rejected() {
        let mut i = w().instance();
        i[5] += F::ONE;
        assert!(!verify(i));
    }
    #[test]
    fn d_t07_tampered_inner_path_bit_rejected() {
        // Direction bits are no longer taken from the path tuple; they are
        // derived in-circuit from grant_id. Tamper the key instead while
        // keeping the original path and public instance (stronger check).
        let honest = w();
        let original_instance = honest.instance();
        let mut wit = honest;
        wit.id = F::from(3u64);
        let circuit = FullCircuit { witness: Some(wit) };
        assert!(MockProver::run(K, &circuit, vec![original_instance])
            .expect("run")
            .verify()
            .is_err());
    }
    #[test]
    fn d_t08_tampered_outer_path_sibling_rejected() {
        let mut wit = w();
        let (s, b) = wit.outer_path[0];
        wit.outer_path[0] = (s + F::ONE, b);
        let circuit = FullCircuit { witness: Some(wit) };
        assert!(MockProver::run(K, &circuit, vec![w().instance()])
            .expect("run")
            .verify()
            .is_err());
    }
}

#[cfg(test)]
mod revoke_tests {
    use super::*;
    use crate::model::{reg_event, revoke_event, Oracle, ACTION_EXPORT};
    const K: u32 = 14;

    #[test]
    fn d_revoke_mockprover_passes() {
        let mut o = Oracle::new();
        let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
        o.register(&e1, e1.digest()).unwrap();
        let tag = F::from(7u64);
        let st0 = o.agent(&tag).unwrap();
        let old_record = st0.records[0].clone();
        let old_leaf = old_record.commitment();
        let mut inner0 = SparseMerkleTree::new(INNER_DEPTH);
        for r in &st0.records {
            inner0.set(inner0.index_of(&r.id), r.commitment());
        }
        let inner_path = inner0.path(inner0.index_of(&old_record.id));
        let c_q0 = o.commitment_of(tag);
        let mut outer0 = SparseMerkleTree::new(OUTER_DEPTH);
        outer0.set(outer0.index_of(&tag), outer_agent_leaf(inner0.root(), c_q0));
        let outer_path = outer0.path(outer0.index_of(&tag));

        let rev = revoke_event(1, 10, 7, ACTION_EXPORT, 30, 1);
        let mut o1 = o.clone();
        o1.revoke(&rev, rev.digest(), old_leaf).unwrap();
        let st1 = o1.agent(&tag).unwrap();

        let w = FullWitness {
            kind: 2,
            id: old_record.id,
            issuer: old_record.issuer,
            tag,
            action: old_record.action,
            budget: old_record.budget,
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
            record_epoch_old: old_record.epoch,
            record_epoch_new: st1.version,
            inner_path,
            outer_path,
            old_leaf_override: None,
        };
        let circuit = FullCircuit {
            witness: Some(w.clone()),
        };
        let prover = MockProver::run(K, &circuit, vec![w.instance()]).expect("run");
        prover.verify().expect("valid REVOKE step must pass");
    }

    #[test]
    fn d_revoke_wrong_old_leaf_rejected() {
        let mut o = Oracle::new();
        let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
        o.register(&e1, e1.digest()).unwrap();
        let tag = F::from(7u64);
        let st0 = o.agent(&tag).unwrap();
        let old_record = st0.records[0].clone();
        let mut inner0 = SparseMerkleTree::new(INNER_DEPTH);
        for r in &st0.records {
            inner0.set(inner0.index_of(&r.id), r.commitment());
        }
        let inner_path = inner0.path(inner0.index_of(&old_record.id));
        let c_q0 = o.commitment_of(tag);
        let mut outer0 = SparseMerkleTree::new(OUTER_DEPTH);
        outer0.set(outer0.index_of(&tag), outer_agent_leaf(inner0.root(), c_q0));
        let outer_path = outer0.path(outer0.index_of(&tag));
        let rev = revoke_event(1, 10, 7, ACTION_EXPORT, 30, 1);
        let mut o1 = o.clone();
        o1.revoke(&rev, rev.digest(), old_record.commitment())
            .unwrap();
        let st1 = o1.agent(&tag).unwrap();
        let mut w = FullWitness {
            kind: 2,
            id: old_record.id,
            issuer: old_record.issuer,
            tag,
            action: old_record.action,
            budget: old_record.budget,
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
            record_epoch_old: old_record.epoch,
            record_epoch_new: st1.version,
            inner_path,
            outer_path,
            old_leaf_override: None,
        };
        // tamper budget in witness while keeping event digest from instance: old leaf
        // path now anchored at a wrong leaf; must fail (old_leaf_col changes inner root)
        let original_instance = w.instance(); // compute BEFORE tampering
        w.record_epoch_old += 1;
        let circuit = FullCircuit { witness: Some(w) };
        assert!(
            MockProver::run(K, &circuit, vec![original_instance])
                .expect("run")
                .verify()
                .is_err(),
            "tampered old-record epoch must break the old inner root binding"
        );
    }
}

#[cfg(test)]
mod soundness_tests {
    use super::*;
    use crate::full_circuit::test_helpers::{mock_result, register_witness, revoke_witness};
    use ff::PrimeField;

    fn assert_rejected(
        label: &str,
        witness: &FullWitness,
        instance: Vec<F>,
        expect_gate: Option<&str>,
    ) {
        let errs = mock_result(witness, instance).expect_err("attack witness must be rejected");
        let rendered = format!("{:?}", errs);
        println!("{label} rejected with: {rendered}");
        if let Some(gate) = expect_gate {
            assert!(
                rendered.contains(gate),
                "{label} must fail at gate '{gate}', got: {rendered}"
            );
        }
    }

    #[test]
    fn f11_a1_revoke_old_record_field_mismatch_rejected() {
        let honest = revoke_witness();
        let original_instance = honest.instance();
        let mut w = honest;
        w.record_epoch_old += 1;
        assert_rejected("A1", &w, original_instance, None);
    }

    #[test]
    fn f11_a2_old_leaf_not_equal_to_in_circuit_record_hash_rejected() {
        let honest = revoke_witness();
        let original_instance = honest.instance();
        let mut w = honest;
        w.old_leaf_override = Some(w.old_record_commitment() + F::ONE);
        assert_rejected("A2", &w, original_instance, Some("old leaf binding"));
    }

    #[test]
    fn f11_b1_grant_id_path_index_mismatch_rejected() {
        let honest = register_witness();
        let original_instance = honest.instance();
        let mut w = honest;
        w.id = F::from(3u64); // index 2 -> index 3; path bytes unchanged
        assert_rejected("B1", &w, original_instance, None);
    }

    #[test]
    fn f11_b2_self_consistent_wrong_id_wrong_path_rejected() {
        let honest = register_witness();
        let mut w = honest;
        w.id = F::from(3u64);
        // Attacker recomputes C_event, host-side roots and all public inputs,
        // but keeps the path that belongs to the original grant_id.
        let instance = w.instance();
        assert_eq!(instance[2], w.event_digest());
        println!(
            "B2 recomputed public inputs: {:?}",
            instance.iter().map(|x| x.to_repr_u64()).collect::<Vec<_>>()
        );
        assert_rejected("B2", &w, instance, None);
    }

    #[test]
    fn f11_c1_tag_path_index_mismatch_rejected() {
        let honest = register_witness();
        let original_instance = honest.instance();
        let mut w = honest;
        w.tag = F::from(8u64); // index 7 -> index 8; path bytes unchanged
        assert_rejected("C1", &w, original_instance, None);
    }

    #[test]
    fn f11_c2_self_consistent_wrong_tag_wrong_path_rejected() {
        let honest = register_witness();
        let mut w = honest;
        w.tag = F::from(8u64);
        let instance = w.instance();
        assert_eq!(instance[2], w.event_digest());
        println!(
            "C2 recomputed public inputs: {:?}",
            instance.iter().map(|x| x.to_repr_u64()).collect::<Vec<_>>()
        );
        assert_rejected("C2", &w, instance, None);
    }

    #[test]
    fn f11_honest_register_and_revoke_still_pass() {
        let w = register_witness();
        mock_result(&w, w.instance()).expect("honest REGISTER must pass");
        let w = revoke_witness();
        mock_result(&w, w.instance()).expect("honest REVOKE must pass");
    }

    #[test]
    fn f11_index_rule_matches_circuit_bit_order() {
        use crate::smt::SparseMerkleTree;
        let w = register_witness();
        let id_index = SparseMerkleTree::new(INNER_DEPTH).index_of(&w.id);
        let tag_index = SparseMerkleTree::new(OUTER_DEPTH).index_of(&w.tag);
        for (level, (_, host_bit)) in w.inner_path.iter().enumerate() {
            assert_eq!(*host_bit, SparseMerkleTree::index_bit(id_index, level));
        }
        for (level, (_, host_bit)) in w.outer_path.iter().enumerate() {
            assert_eq!(*host_bit, SparseMerkleTree::index_bit(tag_index, level));
        }
    }

    #[test]
    fn f11_u64_range_check_kept_for_key_witnesses() {
        // The circuit must not silently truncate a field element above 2^64.
        let mut w = register_witness();
        let original_instance = w.instance();
        let mut repr = [0u8; 32];
        repr[8..16].copy_from_slice(&1u64.to_le_bytes()); // 2^64
        w.id = F::from_repr(repr).unwrap();
        // The recomposition equality fails (permutation in id_u64_bits), not a
        // silent truncation; the exact failure kind is check-independent.
        assert_rejected("U64-range", &w, original_instance, None);
    }
}

/// F1.3 Stage B: circuit-level policy counterexamples. Unlike the Oracle-level
/// f12_a2_policy_boundaries test, these run MockProver on a FullWitness that
/// deliberately violates Phi while keeping every recomputed public input
/// self-consistent (C_event, record commitments, roots and instance are all
/// derived from the tampered witness by FullWitness methods).
#[cfg(test)]
mod policy_circuit_tests {
    use super::*;
    use crate::full_circuit::test_helpers::{mock_result, register_witness};
    use crate::model::ACTION_DELETE;

    fn expect_rejected(label: &str, w: &FullWitness, needle: &str) {
        let instance = w.instance(); // recompute all public inputs from the attack witness
        let err = match mock_result(w, instance) {
            Ok(()) => panic!("{}: circuit ACCEPTED a policy-violating witness", label),
            Err(e) => e,
        };
        let msg = format!("{:?}", err);
        println!(
            "{} MockProver rejection (needle='{}'): {}",
            label, needle, msg
        );
        assert!(
            msg.to_ascii_lowercase()
                .contains(&needle.to_ascii_lowercase()),
            "{} rejection must hit the expected constraint ({}); got: {}",
            label,
            needle,
            msg
        );
    }

    #[test]
    fn f13_policy_cross_issuer_export_delete_conflict_rejected_by_circuit() {
        let mut w = register_witness();
        // Old state already has issuer 10's ACTIVE EXPORT: c_e_old = 1, c_d_old = 0.
        assert_eq!((w.c_e_old, w.c_d_old), (1, 0));
        // Adversary: a different issuer registers DELETE. The arithmetic gate
        // forces c_e_new = 1 and c_d_new = 1; only the policy gate
        // "policy c_e*c_d=0" can reject this self-consistent witness.
        w.action = ACTION_DELETE;
        w.c_e_new = 1;
        w.c_d_new = 1;
        expect_rejected("EXPORT+DELETE", &w, "policy");
    }

    #[test]
    fn f13_policy_budget_overflow_rejected_by_circuit() {
        let mut w = register_witness();
        // Old budget 30 + new REGISTER budget 80 = 110 > BUDGET_MAX (100).
        // The arithmetic gate is satisfied (110 - 30 - 80 = 0); the circuit's
        // 0..=100 range lookup rejects b_new = 110.
        assert_eq!(w.b_old, 30);
        w.budget = 80;
        w.b_new = 110;
        expect_rejected("BUDGET>100", &w, "lookup");
    }
}

/// F1.4 lifecycle checks: the secret aggregate blinding must stay private,
/// must be bound to the in-circuit C_Q, and must not be replaced by version.
#[cfg(test)]
mod blinding_tests {
    use super::*;
    use crate::full_circuit::test_helpers::{mock_result, register_witness};

    #[test]
    fn f14_blinding_not_in_public_instance_but_version_is() {
        let w = register_witness();
        let instance = w.instance();
        assert_eq!(instance.len(), 7);
        assert_eq!(instance[3], F::from(w.version_old));
        assert_eq!(instance[4], F::from(w.version_new));
        assert!(
            !instance.contains(&w.r_q_old),
            "old blinding must stay private"
        );
        assert!(
            !instance.contains(&w.r_q_new),
            "new blinding must stay private"
        );
    }

    #[test]
    fn f14_wrong_old_blinding_rejected_by_circuit() {
        let w = register_witness();
        let original_instance = w.instance();
        let mut bad = w.clone();
        bad.r_q_old += F::ONE;
        let err = match mock_result(&bad, original_instance) {
            Ok(()) => panic!("wrong old blinding was accepted by the circuit"),
            Err(e) => e,
        };
        println!("wrong old blinding rejected: {:?}", err);
    }

    #[test]
    fn f14_wrong_new_blinding_rejected_by_circuit() {
        let w = register_witness();
        let original_instance = w.instance();
        let mut bad = w.clone();
        bad.r_q_new += F::ONE;
        let err = match mock_result(&bad, original_instance) {
            Ok(()) => panic!("wrong new blinding was accepted by the circuit"),
            Err(e) => e,
        };
        println!("wrong new blinding rejected: {:?}", err);
    }

    // ---- F1.4.1-R1: FullWitness Debug must not leak ANY private field ----

    /// Build a witness whose every private field is a distinctive fixed value,
    /// so a negative assertion is deterministic and unambiguous.
    fn pinned_private_witness() -> FullWitness {
        let mut w = register_witness();
        w.kind = 11;
        w.id = F::from(101_001u64);
        w.issuer = F::from(102_002u64);
        w.tag = F::from(103_003u64);
        w.action = 12;
        w.budget = 104_004;
        w.epoch = 105_005;
        w.c_e_old = 106_006;
        w.c_d_old = 107_007;
        w.c_r_old = 108_008;
        w.b_old = 109_009;
        w.c_e_new = 110_010;
        w.c_d_new = 111_011;
        w.c_r_new = 112_012;
        w.b_new = 113_013;
        w.version_old = 114_014;
        w.version_new = 115_015;
        w.r_q_old = F::from(116_016u64);
        w.r_q_new = F::from(117_017u64);
        w.record_epoch_old = 118_018;
        w.record_epoch_new = 119_019;
        w.old_leaf_override = Some(F::from(120_020u64));
        w
    }

    /// Assert no private field value appears in a rendered Debug string, in
    /// either hex, Debug, or plain-decimal form. Positive tokens prove the
    /// structural summary is still present.
    fn assert_private_fields_hidden(rendered: &str, w: &FullWitness, must_have: &[&str]) {
        // Field-valued (F) secrets: hex form and F's own Debug form.
        let mut f_secrets = vec![w.id, w.issuer, w.tag, w.r_q_old, w.r_q_new];
        if let Some(v) = w.old_leaf_override {
            f_secrets.push(v);
        }
        // SMT path siblings are private witness data too.
        for (sib, _) in w.inner_path.iter().chain(w.outer_path.iter()) {
            f_secrets.push(*sib);
        }
        for secret in f_secrets {
            let secret_hex = field_to_hex(&secret);
            let secret_debug = format!("{:?}", secret);
            assert!(
                !rendered.contains(&secret_hex),
                "private field hex {} leaked in Debug: {}",
                secret_hex,
                rendered
            );
            assert!(
                !rendered.contains(&secret_debug),
                "private field Debug form {:?} leaked: {}",
                secret,
                rendered
            );
        }
        // Plain-decimal secrets (u64 fields).
        let u64_secrets = [
            ("kind", w.kind),
            ("action", w.action),
            ("budget", w.budget),
            ("epoch", w.epoch),
            ("c_e_old", w.c_e_old),
            ("c_d_old", w.c_d_old),
            ("c_r_old", w.c_r_old),
            ("b_old", w.b_old),
            ("c_e_new", w.c_e_new),
            ("c_d_new", w.c_d_new),
            ("c_r_new", w.c_r_new),
            ("b_new", w.b_new),
            ("version_old", w.version_old),
            ("version_new", w.version_new),
            ("record_epoch_old", w.record_epoch_old),
            ("record_epoch_new", w.record_epoch_new),
        ];
        for (name, value) in u64_secrets {
            let needle = value.to_string();
            assert!(
                !rendered.contains(&needle),
                "private field {} value {} leaked in Debug: {}",
                name,
                needle,
                rendered
            );
        }
        for token in must_have {
            assert!(
                rendered.contains(token),
                "structural token '{}' missing in Debug: {}",
                token,
                rendered
            );
        }
    }

    #[test]
    fn f14_1_r1_full_witness_debug_hides_all_private_fields() {
        let w = pinned_private_witness();
        let dbg = format!("{:?}", w);
        let pretty = format!("{:#?}", w);
        for rendered in [&dbg, &pretty] {
            assert_private_fields_hidden(
                rendered,
                &w,
                &[
                    "FullWitness",
                    "inner_path_len",
                    "outer_path_len",
                    "old_leaf_override_present",
                ],
            );
        }
    }

    #[test]
    fn f14_1_r1_full_circuit_nested_debug_hides_all_private_fields() {
        let w = pinned_private_witness();
        let circuit = FullCircuit {
            witness: Some(w.clone()),
        };
        let dbg = format!("{:?}", circuit);
        let pretty = format!("{:#?}", circuit);
        for rendered in [&dbg, &pretty] {
            assert_private_fields_hidden(
                rendered,
                &w,
                &["FullCircuit", "FullWitness", "inner_path_len"],
            );
        }
    }
}

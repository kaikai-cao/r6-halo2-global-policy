//! Stage D1b/D: single-step authorization state-transition circuit.
//!
//! Proves (for one REGISTER or REVOKE event certified by the Registry):
//!   1. C_event = H(D_e, kind, id, issuer, tag, action, budget, epoch)  [event binding]
//!   2. old/new record commitments bind all record fields, status ACTIVE->REVOKED
//!   3. aggregate increment (c_e,c_d,c_r,B) with bounded budget/B and Phi
//!   4. old/new aggregate commitments C_Q = H(D_Q, c_e,c_d,c_r,B, r_Q)
//!   5. inner SMT membership path update for the single grant leaf
//!   6. outer SMT membership path update binding (inner_root, C_Q)
//!   7. old/new global roots + versions bound to public instance
//!
//! Trust boundary: issuer Ed25519 signatures are verified OUTSIDE the circuit by
//! the Registry; C_event is the certified digest the circuit binds to. No in-circuit
//! signature check, no consensus, no recursion.
//!
//! Status: incrementally built. This file first establishes commitments + arithmetic
//! (D1b). SMT path columns/gates are added in the next iteration, then a real proof
//! round trip.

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

use crate::field::{d_aggregate, d_event, d_record, poseidon};
use crate::model::{
    Aggregate, GrantRecord, RegistryEvent, ACTION_EXPORT, BUDGET_MAX, STATUS_ACTIVE, STATUS_REVOKED,
};

/// Full private witness for one transition step.
#[derive(Clone)]
pub struct StepWitness {
    pub kind: u64, // 1 REGISTER, 2 REVOKE
    pub id: F,
    pub issuer: F,
    pub tag: F,
    pub action: u64, // 1 EXPORT, 2 DELETE
    pub budget: u64,
    pub epoch: u64, // version the event applies to (= version_old)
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
    pub status_old: u64,       // 0 (empty) for REGISTER, ACTIVE for REVOKE
    pub status_new: u64,       // ACTIVE for REGISTER, REVOKED for REVOKE
    pub record_epoch_old: u64, // epoch stored in the old leaf (0 if empty)
    pub record_epoch_new: u64, // epoch stored in the new leaf
}

// F1.4.1-R2: every field is private authorization/witness data. Redact all.
impl std::fmt::Debug for StepWitness {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("StepWitness")
            .field("kind", &crate::model::REDACTED)
            .field("id", &crate::model::REDACTED)
            .field("issuer", &crate::model::REDACTED)
            .field("tag", &crate::model::REDACTED)
            .field("action", &crate::model::REDACTED)
            .field("budget", &crate::model::REDACTED)
            .field("epoch", &crate::model::REDACTED)
            .field("c_e_old", &crate::model::REDACTED)
            .field("c_d_old", &crate::model::REDACTED)
            .field("c_r_old", &crate::model::REDACTED)
            .field("b_old", &crate::model::REDACTED)
            .field("c_e_new", &crate::model::REDACTED)
            .field("c_d_new", &crate::model::REDACTED)
            .field("c_r_new", &crate::model::REDACTED)
            .field("b_new", &crate::model::REDACTED)
            .field("version_old", &crate::model::REDACTED)
            .field("version_new", &crate::model::REDACTED)
            .field("status_old", &crate::model::REDACTED)
            .field("status_new", &crate::model::REDACTED)
            .field("record_epoch_old", &crate::model::REDACTED)
            .field("record_epoch_new", &crate::model::REDACTED)
            .finish()
    }
}

impl StepWitness {
    /// Build a REGISTER witness from the Oracle's before/after aggregates.
    pub fn for_register(
        ev: &RegistryEvent,
        before: &Aggregate,
        after: &Aggregate,
        version_old: u64,
        version_new: u64,
    ) -> Self {
        Self {
            kind: 1,
            id: ev.id,
            issuer: ev.issuer,
            tag: ev.tag,
            action: ev.action,
            budget: ev.budget,
            epoch: ev.epoch,
            c_e_old: before.c_e,
            c_d_old: before.c_d,
            c_r_old: before.c_r,
            b_old: before.b,
            c_e_new: after.c_e,
            c_d_new: after.c_d,
            c_r_new: after.c_r,
            b_new: after.b,
            version_old,
            version_new,
            status_old: 0,
            status_new: STATUS_ACTIVE,
            record_epoch_old: 0,
            record_epoch_new: version_new,
        }
    }

    /// Build a REVOKE witness; old record fields come from the Oracle's stored leaf.
    pub fn for_revoke(
        ev: &RegistryEvent,
        old_record: &GrantRecord,
        before: &Aggregate,
        after: &Aggregate,
        version_old: u64,
        version_new: u64,
    ) -> Self {
        Self {
            kind: 2,
            id: ev.id,
            issuer: ev.issuer,
            tag: ev.tag,
            action: ev.action,
            budget: ev.budget,
            epoch: ev.epoch,
            c_e_old: before.c_e,
            c_d_old: before.c_d,
            c_r_old: before.c_r,
            b_old: before.b,
            c_e_new: after.c_e,
            c_d_new: after.c_d,
            c_r_new: after.c_r,
            b_new: after.b,
            version_old,
            version_new,
            status_old: STATUS_ACTIVE,
            status_new: STATUS_REVOKED,
            record_epoch_old: old_record.epoch,
            record_epoch_new: version_new,
        }
    }

    fn record_commitment_of(&self, status: u64, epoch: u64) -> F {
        poseidon::<8>([
            d_record(),
            self.id,
            self.issuer,
            self.tag,
            F::from(self.action),
            F::from(self.budget),
            F::from(epoch),
            F::from(status),
        ])
    }

    pub fn old_leaf(&self) -> F {
        if self.kind == 1 {
            F::ZERO
        } else {
            self.record_commitment_of(self.status_old, self.record_epoch_old)
        }
    }
    pub fn new_leaf(&self) -> F {
        self.record_commitment_of(self.status_new, self.record_epoch_new)
    }
    pub fn event_digest(&self) -> F {
        let kind_f = if self.kind == 1 {
            F::ONE
        } else {
            F::from(2u64)
        };
        poseidon::<8>([
            d_event(),
            kind_f,
            self.id,
            self.issuer,
            self.tag,
            F::from(self.action),
            F::from(self.budget),
            F::from(self.epoch),
        ])
    }
    pub fn aggregate_commitment(&self, c_e: u64, c_d: u64, c_r: u64, b: u64, version: u64) -> F {
        poseidon::<6>([
            d_aggregate(),
            F::from(c_e),
            F::from(c_d),
            F::from(c_r),
            F::from(b),
            F::from(version),
        ])
    }
    pub fn c_q_old(&self) -> F {
        self.aggregate_commitment(
            self.c_e_old,
            self.c_d_old,
            self.c_r_old,
            self.b_old,
            self.version_old,
        )
    }
    pub fn c_q_new(&self) -> F {
        self.aggregate_commitment(
            self.c_e_new,
            self.c_d_new,
            self.c_r_new,
            self.b_new,
            self.version_new,
        )
    }
}

#[derive(Clone, Debug)]
pub struct StepConfig {
    poseidon: Pow5Config<F, 3, 2>,
    // witness columns for arithmetic gate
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
    version_old: Column<Advice>,
    version_new: Column<Advice>,
    status_old: Column<Advice>,
    status_new: Column<Advice>,
    epoch: Column<Advice>,
    record_epoch_old: Column<Advice>,
    record_epoch_new: Column<Advice>,
    // generic advice columns for Poseidon word assignment
    wa: [Column<Advice>; 8],
    input: Column<Advice>,
    instance: Column<Instance>,
    q_arith: Selector,
    q_bool: Selector,
    q_policy: Selector,
    q_status: Selector,
    q_epoch: Selector,
    q_range: Selector,
    range_table: TableColumn,
    q_event_kind: Selector,
}

#[derive(Clone, Debug)]
pub struct StepCircuit {
    pub witness: Option<StepWitness>,
}

fn assign_words<L: Layouter<F>>(
    layouter: &mut L,
    config: &StepConfig,
    vals: &[F],
    name: &'static str,
) -> Result<Vec<AssignedCell<F, F>>, Error> {
    layouter.assign_region(
        || name,
        |mut region| {
            let mut out = Vec::new();
            for (i, v) in vals.iter().enumerate() {
                out.push(region.assign_advice(|| "word", config.wa[i], 0, || Value::known(*v))?);
            }
            Ok(out)
        },
    )
}

fn hash8<L: Layouter<F>>(
    layouter: &mut L,
    config: &StepConfig,
    words: [AssignedCell<F, F>; 8],
    name: &'static str,
) -> Result<AssignedCell<F, F>, Error> {
    let chip = Pow5Chip::construct(config.poseidon.clone());
    let hasher = Hash::<_, _, P128Pow5T3, ConstantLength<8>, 3, 2>::init(
        chip,
        layouter.namespace(|| format!("{name}_init")),
    )?;
    hasher.hash(layouter.namespace(|| format!("{name}_hash")), words)
}

fn hash6<L: Layouter<F>>(
    layouter: &mut L,
    config: &StepConfig,
    words: [AssignedCell<F, F>; 6],
    name: &'static str,
) -> Result<AssignedCell<F, F>, Error> {
    let chip = Pow5Chip::construct(config.poseidon.clone());
    let hasher = Hash::<_, _, P128Pow5T3, ConstantLength<6>, 3, 2>::init(
        chip,
        layouter.namespace(|| format!("{name}_init")),
    )?;
    hasher.hash(layouter.namespace(|| format!("{name}_hash")), words)
}

impl Circuit<F> for StepCircuit {
    type Config = StepConfig;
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
        let version_old = meta.advice_column();
        let version_new = meta.advice_column();
        let status_old = meta.advice_column();
        let status_new = meta.advice_column();
        let epoch = meta.advice_column();
        let record_epoch_old = meta.advice_column();
        let record_epoch_new = meta.advice_column();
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
        let input = meta.advice_column();
        let instance = meta.instance_column();
        let range_table = meta.lookup_table_column();

        let q_arith = meta.selector();
        let q_bool = meta.selector();
        let q_policy = meta.selector();
        let q_status = meta.selector();
        let q_epoch = meta.selector();
        let q_range = meta.complex_selector();
        let q_event_kind = meta.selector();

        meta.enable_equality(instance);
        meta.enable_equality(input);
        for c in wa.iter() {
            meta.enable_equality(*c);
        }
        // gates need equality from arithmetic columns into Poseidon word cells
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
            version_old,
            version_new,
            status_old,
            status_new,
            epoch,
            record_epoch_old,
            record_epoch_new,
        ] {
            meta.enable_equality(c);
        }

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
        let poseidon = Pow5Chip::configure::<P128Pow5T3>(meta, state, input, rc_a, rc_b);

        // ---- aggregate arithmetic (same as D1a) ----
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

        meta.create_gate("leaf status transition", |meta| {
            let q = meta.query_selector(q_status);
            let one = Expression::Constant(F::ONE);
            let active = Expression::Constant(F::from(STATUS_ACTIVE));
            let revoked = Expression::Constant(F::from(STATUS_REVOKED));
            let so = meta.query_advice(status_old, Rotation::cur());
            let sn = meta.query_advice(status_new, Rotation::cur());
            let k = meta.query_advice(kind, Rotation::cur()) - one.clone();
            Constraints::with_selector(
                q,
                vec![
                    so - k.clone() * active.clone(),
                    sn - ((one - k.clone()) * active + k * revoked),
                ],
            )
        });

        // event.epoch must equal version_old; record_epoch_new must equal version_new.
        meta.create_gate("epoch binding", |meta| {
            let q = meta.query_selector(q_epoch);
            let ep = meta.query_advice(epoch, Rotation::cur());
            let vo = meta.query_advice(version_old, Rotation::cur());
            let ren = meta.query_advice(record_epoch_new, Rotation::cur());
            let vn = meta.query_advice(version_new, Rotation::cur());
            Constraints::with_selector(q, vec![ep - vo, ren - vn])
        });

        // REGISTER => record_epoch_old = 0 ; REVOKE => status_old = ACTIVE (already)
        meta.create_gate("kind-gated old leaf", |meta| {
            let q = meta.query_selector(q_event_kind);
            let one = Expression::Constant(F::ONE);
            let k = meta.query_advice(kind, Rotation::cur()) - one.clone();
            let reo = meta.query_advice(record_epoch_old, Rotation::cur());
            // k=0 (REGISTER): reo must be 0; k=1 (REVOKE): reo unconstrained here
            Constraints::with_selector(q, vec![(one - k) * reo])
        });

        for col in [budget, b_old, b_new, c_e_new, c_d_new, c_r_new] {
            meta.lookup(move |meta| {
                let q = meta.query_selector(q_range);
                let input = meta.query_advice(col, Rotation::cur()) * q;
                vec![(input, range_table)]
            });
        }

        StepConfig {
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
            version_old,
            version_new,
            status_old,
            status_new,
            epoch,
            record_epoch_old,
            record_epoch_new,
            wa,
            input,
            instance,
            q_arith,
            q_bool,
            q_policy,
            q_status,
            q_epoch,
            q_range,
            range_table,
            q_event_kind,
        }
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<F>,
    ) -> Result<(), Error> {
        // range table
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

        // arithmetic block at row 0
        let (b_new_cell, c_e_new_cell) = layouter.assign_region(
            || "arithmetic",
            |mut region| {
                config.q_arith.enable(&mut region, 0)?;
                config.q_bool.enable(&mut region, 0)?;
                config.q_policy.enable(&mut region, 0)?;
                config.q_status.enable(&mut region, 0)?;
                config.q_epoch.enable(&mut region, 0)?;
                config.q_event_kind.enable(&mut region, 0)?;
                config.q_range.enable(&mut region, 0)?;
                let a = &mut region;
                let av = |a: &mut halo2_proofs::circuit::Region<'_, F>, col, v: u64| {
                    a.assign_advice(|| "w", col, 0, || Value::known(F::from(v)))
                };
                let bnc = av(a, config.b_new, w.b_new)?;
                let cenc = av(a, config.c_e_new, w.c_e_new)?;
                av(a, config.c_e_old, w.c_e_old)?;
                av(a, config.c_d_old, w.c_d_old)?;
                av(a, config.c_r_old, w.c_r_old)?;
                av(a, config.b_old, w.b_old)?;
                av(a, config.c_d_new, w.c_d_new)?;
                av(a, config.c_r_new, w.c_r_new)?;
                av(a, config.budget, w.budget)?;
                av(a, config.action, w.action)?;
                av(a, config.kind, w.kind)?;
                av(a, config.version_old, w.version_old)?;
                av(a, config.version_new, w.version_new)?;
                av(a, config.status_old, w.status_old)?;
                av(a, config.status_new, w.status_new)?;
                av(a, config.epoch, w.epoch)?;
                av(a, config.record_epoch_old, w.record_epoch_old)?;
                av(a, config.record_epoch_new, w.record_epoch_new)?;
                Ok((bnc, cenc))
            },
        )?;
        // public: new aggregate count/budget; will be replaced by C_Q in full circuit
        layouter.constrain_instance(b_new_cell.cell(), config.instance, 0)?;
        layouter.constrain_instance(c_e_new_cell.cell(), config.instance, 1)?;

        // ---- Poseidon commitments (via module-level helpers) ----

        // event digest: [D_e, kind, id, issuer, tag, action, budget, epoch]
        let kind_f = if w.kind == 1 { F::ONE } else { F::from(2u64) };
        let ev_words = assign_words(
            &mut layouter,
            &config,
            &[
                d_event(),
                kind_f,
                w.id,
                w.issuer,
                w.tag,
                F::from(w.action),
                F::from(w.budget),
                F::from(w.epoch),
            ],
            "event words",
        )?;
        let ev_arr: [AssignedCell<F, F>; 8] = ev_words.try_into().expect("8 words");
        let c_event_cell = hash8(&mut layouter, &config, ev_arr, "event")?;

        // new record commitment [D_g, id, issuer, tag, action, budget, epoch_new, status_new]
        let rec_words = assign_words(
            &mut layouter,
            &config,
            &[
                d_record(),
                w.id,
                w.issuer,
                w.tag,
                F::from(w.action),
                F::from(w.budget),
                F::from(w.record_epoch_new),
                F::from(w.status_new),
            ],
            "record words",
        )?;
        let rec_arr: [AssignedCell<F, F>; 8] = rec_words.try_into().expect("8 words");
        let new_leaf_cell = hash8(&mut layouter, &config, rec_arr, "record")?;

        // aggregate commitment new [D_Q, c_e,c_d,c_r,B,r_Q=version_new]
        let agg_words = assign_words(
            &mut layouter,
            &config,
            &[
                d_aggregate(),
                F::from(w.c_e_new),
                F::from(w.c_d_new),
                F::from(w.c_r_new),
                F::from(w.b_new),
                F::from(w.version_new),
            ],
            "aggregate words",
        )?;
        let agg_arr: [AssignedCell<F, F>; 6] = agg_words.try_into().expect("6 words");
        let c_q_new_cell = hash6(&mut layouter, &config, agg_arr, "aggregate")?;

        // bind computed commitments to public instance (slots 2,3,4)
        layouter.constrain_instance(c_event_cell.cell(), config.instance, 2)?;
        layouter.constrain_instance(new_leaf_cell.cell(), config.instance, 3)?;
        layouter.constrain_instance(c_q_new_cell.cell(), config.instance, 4)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn d1b_register_commitments_match_off_circuit() {
        let w = StepWitness {
            kind: 1,
            id: F::from(1u64),
            issuer: F::from(10u64),
            tag: F::from(7u64),
            action: ACTION_EXPORT,
            budget: 30,
            epoch: 0,
            c_e_old: 0,
            c_d_old: 0,
            c_r_old: 0,
            b_old: 0,
            c_e_new: 1,
            c_d_new: 0,
            c_r_new: 0,
            b_new: 30,
            version_old: 0,
            version_new: 1,
            status_old: 0,
            status_new: STATUS_ACTIVE,
            record_epoch_old: 0,
            record_epoch_new: 1,
        };
        let instance = vec![vec![
            F::from(w.b_new),
            F::from(w.c_e_new),
            w.event_digest(),
            w.new_leaf(),
            w.c_q_new(),
        ]];
        let circuit = StepCircuit {
            witness: Some(w.clone()),
        };
        let prover = MockProver::run(12, &circuit, instance).expect("run");
        prover.verify().expect("valid step must pass");
    }

    #[test]
    fn d1b_tampered_event_digest_rejected() {
        let w = StepWitness {
            kind: 1,
            id: F::from(1u64),
            issuer: F::from(10u64),
            tag: F::from(7u64),
            action: ACTION_EXPORT,
            budget: 30,
            epoch: 0,
            c_e_old: 0,
            c_d_old: 0,
            c_r_old: 0,
            b_old: 0,
            c_e_new: 1,
            c_d_new: 0,
            c_r_new: 0,
            b_new: 30,
            version_old: 0,
            version_new: 1,
            status_old: 0,
            status_new: STATUS_ACTIVE,
            record_epoch_old: 0,
            record_epoch_new: 1,
        };
        let mut instance = vec![vec![
            F::from(w.b_new),
            F::from(w.c_e_new),
            w.event_digest(),
            w.new_leaf(),
            w.c_q_new(),
        ]];
        instance[0][2] += F::ONE; // tamper event digest
        let circuit = StepCircuit { witness: Some(w) };
        let prover = MockProver::run(12, &circuit, instance).expect("run");
        assert!(prover.verify().is_err(), "tampered event digest must fail");
    }

    #[test]
    fn f14_1_r2_step_witness_debug_hides_all_fields() {
        let w = StepWitness {
            kind: 1,
            id: F::from(402_001u64),
            issuer: F::from(402_002u64),
            tag: F::from(402_003u64),
            action: ACTION_EXPORT,
            budget: 402_004,
            epoch: 402_005,
            c_e_old: 402_006,
            c_d_old: 402_007,
            c_r_old: 402_008,
            b_old: 402_009,
            c_e_new: 402_010,
            c_d_new: 402_011,
            c_r_new: 402_012,
            b_new: 402_013,
            version_old: 402_014,
            version_new: 402_015,
            status_old: STATUS_ACTIVE,
            status_new: STATUS_REVOKED,
            record_epoch_old: 402_016,
            record_epoch_new: 402_017,
        };
        let f_secrets = [w.id, w.issuer, w.tag];
        let u64_secrets = [
            402_004u64, 402_005, 402_006, 402_007, 402_008, 402_009, 402_010, 402_011, 402_012,
            402_013, 402_014, 402_015, 402_016, 402_017,
        ];
        for rendered in [format!("{:?}", w), format!("{:#?}", w)] {
            for s in &f_secrets {
                assert!(
                    !rendered.contains(&crate::field::field_to_hex(s))
                        && !rendered.contains(&format!("{:?}", s)),
                    "private field {:?} leaked in StepWitness Debug: {}",
                    s,
                    rendered
                );
            }
            for s in &u64_secrets {
                assert!(
                    !rendered.contains(&s.to_string()),
                    "private value {} leaked in StepWitness Debug: {}",
                    s,
                    rendered
                );
            }
            assert!(rendered.contains(crate::model::REDACTED));
        }
        // Derived Debug on the circuit must recurse into the redacted witness.
        let circuit = StepCircuit {
            witness: Some(w.clone()),
        };
        for rendered in [format!("{:?}", circuit), format!("{:#?}", circuit)] {
            for s in &f_secrets {
                assert!(
                    !rendered.contains(&crate::field::field_to_hex(s)),
                    "field {:?} leaked through nested StepCircuit Debug: {}",
                    s,
                    rendered
                );
            }
            for s in &u64_secrets {
                assert!(
                    !rendered.contains(&s.to_string()),
                    "value {} leaked through nested StepCircuit Debug: {}",
                    s,
                    rendered
                );
            }
        }
    }
}

//! Stage D1a: aggregate-transition arithmetic circuit (no Poseidon yet).
//!
//! Proves, for one REGISTER/REVOKE step, the incremental update of
//! Aggregate (c_e, c_d, c_r, B), bounded budget/B, the mutual-exclusion
//! policy Phi, and version continuity. Kind and action are private booleans
//! so a prover cannot select an inconsistent transition rule.
//!
//! This module is an intermediate verification step: it is NOT the final
//! state-transition circuit. It exists to validate gate/range logic with
//! MockProver before adding Poseidon commitments and SMT paths.

use ff::Field;
use halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner, Value},
    dev::MockProver,
    plonk::{
        Advice, Circuit, Column, ConstraintSystem, Constraints, Error, Expression, Fixed, Instance,
        Selector, TableColumn,
    },
    poly::Rotation,
};
use pasta_curves::pallas::Base as F;

use crate::model::{ACTION_DELETE, ACTION_EXPORT, BUDGET_MAX, STATUS_ACTIVE, STATUS_REVOKED};

/// Witness for one aggregate transition step.
#[derive(Clone)]
pub struct AggWitness {
    pub c_e_old: u64,
    pub c_d_old: u64,
    pub c_r_old: u64,
    pub b_old: u64,
    pub c_e_new: u64,
    pub c_d_new: u64,
    pub c_r_new: u64,
    pub b_new: u64,
    pub budget: u64,
    pub action: u64, // ACTION_EXPORT or ACTION_DELETE
    pub kind: u64,   // 1 = REGISTER, 2 = REVOKE
    pub version_old: u64,
    pub version_new: u64,
}

// F1.4.1-R2: every field is a private aggregate/event value. Redact all of them.
impl std::fmt::Debug for AggWitness {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("AggWitness")
            .field("c_e_old", &crate::model::REDACTED)
            .field("c_d_old", &crate::model::REDACTED)
            .field("c_r_old", &crate::model::REDACTED)
            .field("b_old", &crate::model::REDACTED)
            .field("c_e_new", &crate::model::REDACTED)
            .field("c_d_new", &crate::model::REDACTED)
            .field("c_r_new", &crate::model::REDACTED)
            .field("b_new", &crate::model::REDACTED)
            .field("budget", &crate::model::REDACTED)
            .field("action", &crate::model::REDACTED)
            .field("kind", &crate::model::REDACTED)
            .field("version_old", &crate::model::REDACTED)
            .field("version_new", &crate::model::REDACTED)
            .finish()
    }
}

#[derive(Clone, Debug)]
pub struct AggConfig {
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
    q_arith: Selector,
    q_bool: Selector,
    q_policy: Selector,
    q_status: Selector,
    q_range: Selector,
    range_table: TableColumn,
    instance: Column<Instance>,
}

#[derive(Clone, Debug, Default)]
pub struct AggCircuit {
    pub witness: Option<AggWitness>,
}

impl Circuit<F> for AggCircuit {
    type Config = AggConfig;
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
        let instance = meta.instance_column();
        let range_table = meta.lookup_table_column();

        let q_arith = meta.selector();
        let q_bool = meta.selector();
        let q_policy = meta.selector();
        let q_status = meta.selector();
        // lookup input must not contain a simple selector; use a complex selector.
        let q_range = meta.complex_selector();

        meta.enable_equality(instance);
        meta.enable_equality(b_new);
        meta.enable_equality(c_e_new);

        // a = action - 1 in {0,1} (0=EXPORT, 1=DELETE)
        // k = kind   - 1 in {0,1} (0=REGISTER, 1=REVOKE)
        // Delta(c_e) = (1-a)(1-2k); Delta(c_d) = a(1-2k)
        // Delta(c_r) = k;           Delta(B)   = budget(1-2k)
        // Delta(version) = 1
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

        // status_old, status_new are witnesses of the leaf status before/after.
        // REGISTER: old status must be 0 (empty), new status ACTIVE.
        // REVOKE:   old status must be ACTIVE, new status REVOKED.
        // Constraint: (status_new - status_old) == (1 - a) - k ... we only require
        // the pair to be one of (0,ACTIVE) or (ACTIVE,REVOKED), encoded by:
        //   (status_old - a*ACTIVE - (1-a)*0) == 0  via kind select handled in test layout.
        // Simpler: constrain status_old * status_new relationship through kind:
        //   status_new == (1-k)*ACTIVE + k*REVOKED
        //   status_old == k*ACTIVE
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

        // Range check budget, B_old, B_new, c_e_new, c_d_new, c_r_new in [0, BUDGET_MAX].
        // Halo2 0.4 lookup matches rows across ALL columns of one argument, so a
        // 6-column argument would require a table row [b0,b1,...] to exist. We use
        // six INDEPENDENT single-column lookups against the same 0..=100 table.
        for col in [budget, b_old, b_new, c_e_new, c_d_new, c_r_new] {
            meta.lookup(move |meta| {
                let q = meta.query_selector(q_range);
                let input = meta.query_advice(col, Rotation::cur()) * q;
                vec![(input, range_table)]
            });
        }

        AggConfig {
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
            q_arith,
            q_bool,
            q_policy,
            q_status,
            q_range,
            range_table,
            instance,
        }
    }

    fn synthesize(
        &self,
        config: Self::Config,
        mut layouter: impl Layouter<F>,
    ) -> Result<(), Error> {
        layouter.assign_table(
            || "range table 0..=BUDGET_MAX",
            |mut table| {
                for i in 0..=BUDGET_MAX {
                    table.assign_cell(
                        || format!("range {i}"),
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

        let assign = |region: &mut halo2_proofs::circuit::Region<'_, F>, col, offset, val: u64| {
            region.assign_advice(|| "w", col, offset, || Value::known(F::from(val)))
        };

        let (b_new_cell, c_e_new_cell) = layouter.assign_region(
            || "aggregate transition",
            |mut region| {
                config.q_arith.enable(&mut region, 0)?;
                config.q_bool.enable(&mut region, 0)?;
                config.q_policy.enable(&mut region, 0)?;
                config.q_status.enable(&mut region, 0)?;
                config.q_range.enable(&mut region, 0)?;
                let a = &mut region;
                // Public outputs: new budget sum and new EXPORT count.
                // Bound so a tampered instance cannot verify.
                let b_new_cell = assign(a, config.b_new, 0, w.b_new)?;
                let c_e_new_cell = assign(a, config.c_e_new, 0, w.c_e_new)?;
                assign(a, config.c_e_old, 0, w.c_e_old)?;
                assign(a, config.c_d_old, 0, w.c_d_old)?;
                assign(a, config.c_r_old, 0, w.c_r_old)?;
                assign(a, config.b_old, 0, w.b_old)?;
                assign(a, config.c_d_new, 0, w.c_d_new)?;
                assign(a, config.c_r_new, 0, w.c_r_new)?;
                assign(a, config.budget, 0, w.budget)?;
                assign(a, config.action, 0, w.action)?;
                assign(a, config.kind, 0, w.kind)?;
                assign(a, config.version_old, 0, w.version_old)?;
                assign(a, config.version_new, 0, w.version_new)?;
                let so = if w.kind == 1 { 0 } else { STATUS_ACTIVE };
                let sn = if w.kind == 1 {
                    STATUS_ACTIVE
                } else {
                    STATUS_REVOKED
                };
                assign(a, config.status_old, 0, so)?;
                assign(a, config.status_new, 0, sn)?;
                Ok((b_new_cell, c_e_new_cell))
            },
        )?;
        layouter.constrain_instance(b_new_cell.cell(), config.instance, 0)?;
        layouter.constrain_instance(c_e_new_cell.cell(), config.instance, 1)?;
        Ok(())
    }
}

fn witness_register(
    c_e_old: u64,
    c_d_old: u64,
    b_old: u64,
    budget: u64,
    action: u64,
) -> AggWitness {
    let (ce, cd) = if action == ACTION_EXPORT {
        (c_e_old + 1, c_d_old)
    } else {
        (c_e_old, c_d_old + 1)
    };
    AggWitness {
        c_e_old,
        c_d_old,
        c_r_old: 0,
        b_old,
        c_e_new: ce,
        c_d_new: cd,
        c_r_new: 0,
        b_new: b_old + budget,
        budget,
        action,
        kind: 1,
        version_old: 5,
        version_new: 6,
    }
}

fn instance_of(w: &AggWitness) -> Vec<Vec<F>> {
    vec![vec![F::from(w.b_new), F::from(w.c_e_new)]]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(
        k: u32,
        w: &AggWitness,
        instance: Vec<Vec<F>>,
    ) -> Result<(), Vec<halo2_proofs::dev::VerifyFailure>> {
        let circuit = AggCircuit {
            witness: Some(w.clone()),
        };
        MockProver::run(k, &circuit, instance)
            .expect("MockProver::run")
            .verify()
    }

    #[test]
    fn d1a_valid_register_export_passes() {
        let w = witness_register(1, 0, 30, 30, ACTION_EXPORT); // -> (2,0,B=60)
        assert!(run(8, &w, instance_of(&w)).is_ok());
    }

    #[test]
    fn d1a_valid_revoke_export_passes() {
        let w = AggWitness {
            c_e_old: 2,
            c_d_old: 0,
            c_r_old: 0,
            b_old: 60,
            c_e_new: 1,
            c_d_new: 0,
            c_r_new: 1,
            b_new: 30,
            budget: 30,
            action: ACTION_EXPORT,
            kind: 2,
            version_old: 6,
            version_new: 7,
        };
        assert!(run(8, &w, instance_of(&w)).is_ok());
    }

    #[test]
    fn d1a_mutual_exclusion_rejected() {
        // Old has an EXPORT; registering a DELETE must violate c_e*c_d=0.
        let w = AggWitness {
            c_e_old: 1,
            c_d_old: 0,
            c_r_old: 0,
            b_old: 10,
            c_e_new: 1,
            c_d_new: 1,
            c_r_new: 0,
            b_new: 20,
            budget: 10,
            action: ACTION_DELETE,
            kind: 1,
            version_old: 1,
            version_new: 2,
        };
        assert!(run(8, &w, instance_of(&w)).is_err());
    }

    #[test]
    fn d1a_budget_overflow_rejected() {
        let w = AggWitness {
            c_e_old: 1,
            c_d_old: 0,
            c_r_old: 0,
            b_old: 60,
            c_e_new: 2,
            c_d_new: 0,
            c_r_new: 0,
            b_new: 120,
            budget: 60,
            action: ACTION_EXPORT,
            kind: 1,
            version_old: 1,
            version_new: 2,
        };
        assert!(run(8, &w, instance_of(&w)).is_err(), "B=120 out of range");
    }

    #[test]
    fn d1a_budget_field_witness_rejected() {
        // budget=101 is out of the lookup table.
        let w = AggWitness {
            c_e_old: 0,
            c_d_old: 0,
            c_r_old: 0,
            b_old: 0,
            c_e_new: 1,
            c_d_new: 0,
            c_r_new: 0,
            b_new: 101,
            budget: 101,
            action: ACTION_EXPORT,
            kind: 1,
            version_old: 0,
            version_new: 1,
        };
        assert!(run(8, &w, instance_of(&w)).is_err());
    }

    #[test]
    fn d1a_bad_kind_rejected() {
        // kind=3 => k=2, violates boolean gate.
        let mut w = witness_register(1, 0, 30, 30, ACTION_EXPORT);
        w.kind = 3;
        assert!(run(8, &w, instance_of(&w)).is_err());
    }

    #[test]
    fn d1a_bad_action_rejected() {
        let mut w = witness_register(1, 0, 30, 30, ACTION_EXPORT);
        w.action = 7;
        assert!(run(8, &w, instance_of(&w)).is_err());
    }

    #[test]
    fn d1a_tampered_instance_rejected() {
        let w = witness_register(1, 0, 30, 30, ACTION_EXPORT);
        let mut inst = instance_of(&w);
        inst[0][0] += F::ONE;
        assert!(run(8, &w, inst).is_err());
    }

    #[test]
    fn d1a_version_discontinuity_rejected() {
        let mut w = witness_register(1, 0, 30, 30, ACTION_EXPORT);
        w.version_new = 99;
        assert!(run(8, &w, instance_of(&w)).is_err());
    }

    #[test]
    fn f14_1_r2_agg_witness_debug_hides_all_values() {
        let w = AggWitness {
            c_e_old: 401_001,
            c_d_old: 401_002,
            c_r_old: 401_003,
            b_old: 401_004,
            c_e_new: 401_005,
            c_d_new: 401_006,
            c_r_new: 401_007,
            b_new: 401_008,
            budget: 401_009,
            action: ACTION_EXPORT,
            kind: 1,
            version_old: 401_010,
            version_new: 401_011,
        };
        let secrets = [
            401_001u64, 401_002, 401_003, 401_004, 401_005, 401_006, 401_007, 401_008, 401_009,
            401_010, 401_011,
        ];
        for rendered in [format!("{:?}", w), format!("{:#?}", w)] {
            for s in &secrets {
                assert!(
                    !rendered.contains(&s.to_string()),
                    "private aggregate value {} leaked in AggWitness Debug: {}",
                    s,
                    rendered
                );
            }
            assert!(rendered.contains(crate::model::REDACTED));
        }
        // Derived Debug on the circuit must recurse into the redacted witness.
        let circuit = AggCircuit {
            witness: Some(w.clone()),
        };
        for rendered in [format!("{:?}", circuit), format!("{:#?}", circuit)] {
            for s in &secrets {
                assert!(
                    !rendered.contains(&s.to_string()),
                    "value {} leaked through nested AggCircuit Debug: {}",
                    s,
                    rendered
                );
            }
        }
    }
}

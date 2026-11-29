//! R6.5-I: read-only synthesis census for the two REGISTER circuits.
//!
//! This replays `synthesize()` into a counting `Assignment`. It never builds
//! a proof and never changes a gate. The Poseidon categories are derived from
//! the gadget namespaces actually pushed during synthesis, not from a
//! hand-written guess.

use std::collections::BTreeMap;
use std::marker::PhantomData;

use ff::Field;
use halo2_proofs::{
    circuit::Value,
    plonk::{
        Advice, Any, Assignment, Circuit, Column, ConstraintSystem, Error, Fixed, FloorPlanner,
        Instance, Selector, TableColumn,
    },
};

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CircuitCounts {
    pub total_poseidon: usize,
    pub inner_aasmt_poseidon: usize,
    pub outer_poseidon: usize,
    pub agent_leaf_poseidon: usize,
    pub roster_leaf_poseidon: usize,
    pub roster_membership_poseidon: usize,
    pub other_poseidon: usize,
    pub copy_relations: usize,
    pub instance_copies: usize,
    pub constant_copies: usize,
    pub advice_assignments: usize,
    pub fixed_assignments: usize,
    pub selectors_enabled: usize,
}

fn category(name: &str) -> Option<&'static str> {
    let prefix = name.strip_suffix("_hash")?;
    if prefix.starts_with("aasmt_old_node_") || prefix.starts_with("aasmt_new_node_") {
        Some("inner_aasmt")
    } else if prefix.contains("outer_old_node_") || prefix.contains("outer_new_node_") {
        Some("outer")
    } else if prefix.starts_with("b2_roster_node_") {
        Some("roster_membership")
    } else if prefix == "agent_old"
        || prefix == "agent_new"
        || prefix == "b2_agent_old"
        || prefix == "b2_agent_new"
    {
        Some("agent_leaf")
    } else if prefix == "b2_roster_leaf" {
        Some("roster_leaf")
    } else {
        Some("other")
    }
}

#[derive(Default)]
struct CountingAssignment<F: Field> {
    poseidon: BTreeMap<&'static str, usize>,
    copy_relations: usize,
    instance_copies: usize,
    constant_copies: usize,
    advice_assignments: usize,
    fixed_assignments: usize,
    selectors_enabled: usize,
    _marker: PhantomData<F>,
}

impl<F: Field> Assignment<F> for CountingAssignment<F> {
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
        if let Some(key) = category(&name) {
            *self.poseidon.entry(key).or_insert(0) += 1;
        }
    }

    fn pop_namespace(&mut self, _gadget_name: Option<String>) {}
}

/// Read-only synthesis of one concrete filled circuit. `extra_constant` is a
/// fresh equality-enabled fixed column used only to satisfy Halo2's global
/// constant bookkeeping during the synthetic layout; it is not a gate change.
pub fn count_synthesis<F: Field, C: Circuit<F>>(circuit: &C) -> CircuitCounts {
    let mut cs = ConstraintSystem::<F>::default();
    let config = C::configure(&mut cs);
    let extra_constant = cs.fixed_column();
    cs.enable_equality(extra_constant);

    let mut counting = CountingAssignment::<F>::default();
    <C::FloorPlanner as FloorPlanner>::synthesize(
        &mut counting,
        circuit,
        config,
        vec![extra_constant],
    )
    .expect("I read-only synthesis census");

    let get = |key: &str| *counting.poseidon.get(key).unwrap_or(&0);
    CircuitCounts {
        total_poseidon: counting.poseidon.values().sum(),
        inner_aasmt_poseidon: get("inner_aasmt"),
        outer_poseidon: get("outer"),
        agent_leaf_poseidon: get("agent_leaf"),
        roster_leaf_poseidon: get("roster_leaf"),
        roster_membership_poseidon: get("roster_membership"),
        other_poseidon: get("other"),
        copy_relations: counting.copy_relations,
        instance_copies: counting.instance_copies,
        constant_copies: counting.constant_copies,
        advice_assignments: counting.advice_assignments,
        fixed_assignments: counting.fixed_assignments,
        selectors_enabled: counting.selectors_enabled,
    }
}

// Keep the TableColumn import used explicitly so the trait set mirrors H's
// census backend; no table semantics are altered.
#[allow(dead_code)]
fn _table_marker(_: TableColumn) {}

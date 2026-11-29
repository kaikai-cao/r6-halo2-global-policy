//! R6.5-G diagnostic binary: B2 full-step circuit feasibility.
//! Only MockProver, host witness, and structural metrics. No real Halo2 proof.

mod full_step;
mod host;
mod roster;
#[cfg(test)]
mod tests;

use std::time::Instant;

use ff::Field;
use halo2_proofs::dev::MockProver;
use pasta_curves::pallas::Base as F;

use full_step::{g_step_census, g_step_metadata, GStepCircuit};
use host::{
    b2_global_tree, build_step, register_step, revoke_step, sealed_genesis, tag_at, GScenario,
};
use roster::{
    build_full_roster, verify_with_anchor, FullRoster, TrustedRosterAnchor, B2_INSTANCE_COUNT,
};

const K: u32 = 18;

fn ms(d: std::time::Duration) -> u128 {
    d.as_millis()
}

fn run(s: &GScenario) -> bool {
    let circuit = GStepCircuit {
        witness: Some(s.witness.clone()),
        roster_depth: s.depth,
    };
    match MockProver::run(K, &circuit, vec![s.instance.clone()]) {
        Ok(p) => p.verify().is_ok(),
        Err(_) => false,
    }
}

fn roster_n(n: usize) -> FullRoster {
    let tags: Vec<F> = (0..n).map(|i| tag_at(i)).collect();
    build_full_roster(n, &tags).expect("full roster")
}

fn check(name: &str, ok: bool, expected: bool) {
    let pass = ok == expected;
    println!(
        "CHECK,name={},condition_met={},expected={},pass={}",
        name, ok, expected, pass
    );
    assert!(pass, "check failed: {name}");
}

fn main() {
    println!(
        "SCENARIO,R6.5-G,full_step=true,inner_aasmt_levels=256,mockprover_only=true,real_proof=false,K17_K18_K19_REAL=false"
    );
    println!("NOTE,circuit_k_for_mockprover={K} (NOT a real proof K)");
    println!(
        "NOTE,R6.5-G.1,index_acc_chain_closed=true,index_cell_eq_explicit=true,u64_range_negative_fixture=true"
    );

    // ---- E1: honest REGISTER/REVOKE + P2 tampering ----
    let before = sealed_genesis(8);
    let roster = roster_n(8);
    let (reg_ev, after_reg) = register_step(&before, 0, 42, 50);
    let witness_start = Instant::now();
    let reg_scenario = build_step(&before, &after_reg, &reg_ev, &roster, 1);
    let b2_witness_ms = ms(witness_start.elapsed());
    let b1_witness_start = Instant::now();
    let _b1_witness = r6f_halo2_state_transition::aasmt_circuit::build_aasmt_witness(
        &before, &after_reg, &reg_ev,
    )
    .expect("B1 production witness builder");
    let b1_witness_ms = ms(b1_witness_start.elapsed());
    let start = Instant::now();
    check("E1_B2_honest_register", run(&reg_scenario), true);
    let b2_mockprover_ms = ms(start.elapsed());
    println!(
        "E1,scheme=B2,case=honest_register,k={K},witness_ms={b2_witness_ms},mockprover_ms={b2_mockprover_ms}"
    );

    let (rev_ev, after_rev) = revoke_step(&after_reg, 0, 42);
    let rev_scenario = build_step(&after_reg, &after_rev, &rev_ev, &roster, 2);
    check("E1_B2_honest_revoke", run(&rev_scenario), true);

    // B real subtree tampering at multiple divergence levels.
    for (ia, ib) in [(0usize, 4usize), (0, 2), (0, 1)] {
        let b = sealed_genesis(8);
        let (ev, after) = register_step(&b, ia, 42, 50);
        let mut s = build_step(&b, &after, &ev, &roster, 1);
        let (_ev_b, after_b) = register_step(&after, ib, 77, 30);
        let tampered = b2_global_tree(&after_b, &roster).path(ia).unwrap();
        s.witness.new_b2_path_override = Some(tampered);
        let divergence = (ia ^ ib).trailing_zeros() as usize;
        check(
            &format!("E1_B2_real_b_tamper_div{divergence}"),
            run(&s),
            false,
        );
    }

    // ---- E3: negative cases ----
    let cases: Vec<(&str, Box<dyn Fn(&mut GScenario)>)> = vec![
        (
            "index_tag_mismatch",
            Box::new(|s| s.witness.index_new_override = Some(1)),
        ),
        (
            "event_tag_mismatch",
            Box::new(|s| s.witness.event_tag_override = Some(F::from(999u64))),
        ),
        (
            "leaf_tag_mismatch",
            Box::new(|s| s.witness.leaf_tag_override = Some(F::from(999u64))),
        ),
        (
            "roster_root_substitution",
            Box::new(|s| s.instance[7] += F::ONE),
        ),
        (
            "local_version_reset",
            Box::new(|s| s.witness.leaf_version_override = Some((false, F::ZERO))),
        ),
        (
            "gv_not_increment",
            Box::new(|s| s.instance[4] = s.instance[3]),
        ),
        (
            "gv_jump",
            Box::new(|s| s.instance[4] = s.instance[3] + F::from(2u64)),
        ),
        (
            "checkpoint_root_mismatch",
            Box::new(|s| s.instance[0] += F::ONE),
        ),
    ];
    for (name, mutate) in cases {
        let mut s = build_step(&before, &after_reg, &reg_ev, &roster, 1);
        mutate(&mut s);
        check(&format!("E3_{name}"), run(&s), false);
    }

    // Anchor verifier checks (not in-circuit).
    let anchor = TrustedRosterAnchor::from_roster(&roster, 1);
    let mut bad = reg_scenario.instance.clone();
    bad[7] += F::ONE;
    check(
        "E3_verifier_rejects_attacker_roster",
        verify_with_anchor(&bad, &anchor, 8, 1).is_err(),
        true,
    );

    // Genesis roster boundary checks.
    check(
        "E3_duplicate_tag_rejected",
        build_full_roster(4, &[tag_at(0), tag_at(0), tag_at(2), tag_at(3)]).is_err(),
        true,
    );
    check(
        "E3_missing_index_rejected",
        build_full_roster(8, &[tag_at(0), tag_at(1)]).is_err(),
        true,
    );

    // ---- E2: structural metrics from the FULL circuit ----
    let m = g_step_metadata();
    let census = g_step_census(&reg_scenario.witness, reg_scenario.depth);
    println!(
        "E2,scheme=B2_full_step,N=8,inner_aasmt_levels=256,outer_depth=3,instances={},minimum_rows={},advice_columns={},fixed_columns={},instance_columns={},selectors={},permutation_columns={},blinding_factors={},inner_aasmt_poseidon={},outer_poseidon={},agent_leaf_poseidon={},roster_leaf_poseidon={},roster_membership_poseidon={},other_poseidon={},total_poseidon={},copy_relations={},equality_copies={},instance_copies={},constant_copies={},advice_assignments={},fixed_assignments={},selectors_enabled={},witness_ms={b2_witness_ms},mockprover_ms={b2_mockprover_ms},k_mockprover={K},keygen=NOT_RUN,prove=NOT_RUN,verify=NOT_RUN,proof_bytes=NOT_RUN,peak_ws=NOT_RUN,peak_private=NOT_RUN",
        B2_INSTANCE_COUNT,
        m.minimum_rows,
        m.advice_columns,
        m.fixed_columns,
        m.instance_columns,
        m.selectors,
        m.permutation_columns,
        m.blinding_factors,
        census.inner_aasmt_poseidon,
        census.outer_poseidon,
        census.agent_leaf_poseidon,
        census.roster_leaf_poseidon,
        census.roster_membership_poseidon,
        census.other_poseidon,
        census.total_poseidon,
        census.copy_relations,
        census.equality_copies,
        census.instance_copies,
        census.constant_copies,
        census.advice_assignments,
        census.fixed_assignments,
        census.selectors_enabled,
    );
    // B1 baseline: the frozen production AasmtCircuit shape (256-level
    // full-field outer SMT). Read-only metadata accessor from the library.
    let b1 = r6f_halo2_state_transition::aasmt_circuit::aasmt_circuit_metadata();
    println!(
        "E2,scheme=B1_production_baseline,inner_aasmt_levels=256,outer_depth=256,instances=7,minimum_rows={},advice_columns={},fixed_columns={},instance_columns={},selectors={},blinding_factors={},witness_ms={b1_witness_ms},keygen=NOT_RUN,prove=NOT_RUN,verify=NOT_RUN,proof_bytes=NOT_RUN,peak_ws=NOT_RUN,peak_private=NOT_RUN",
        b1.minimum_rows,
        b1.advice_columns,
        b1.fixed_columns,
        b1.instance_columns,
        b1.selectors,
        b1.blinding_factors,
    );
    println!("NOTE,B1_poseidon_topology_analytic=inner_512_outer_512_agent_leaf_2_other_4;B2_poseidon_counts_from_read_only_synthesis_census;real_proof_costs=NOT_RUN");

    println!("RESULT,all_checks_passed=true,real_proof=false");
}

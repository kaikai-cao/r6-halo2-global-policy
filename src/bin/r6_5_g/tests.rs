//! R6.5-G MockProver test matrix (task five). Uses the B2 full-step circuit
//! with the real 256-level inner AASMT. No real proof is generated.

use ff::Field;
use halo2_proofs::dev::{MockProver, VerifyFailure};
use halo2_proofs::plonk::Circuit;
use pasta_curves::pallas::Base as F;
use r6f_halo2_state_transition::aasmt::AasmtTree;

use crate::full_step::{g_step_metadata, GStepCircuit};
use crate::host::{
    b2_global_tree, b2_root, build_step, register_step, revoke_step, sealed_genesis, tag_at,
    GScenario,
};
use crate::roster::{
    b2_leaf as b2_leaf_host, build_full_roster, roster_leaf as roster_leaf_host,
    verify_with_anchor, FullRoster, TrustedRosterAnchor, VerifyError,
};

const K: u32 = 18;
const N: usize = 8;
const VERSION: u64 = 1;

fn roster8() -> FullRoster {
    let tags: Vec<F> = (0..N).map(|i| tag_at(i)).collect();
    build_full_roster(N, &tags).expect("full roster")
}

fn run(s: &GScenario) -> Result<(), Vec<VerifyFailure>> {
    let circuit = GStepCircuit {
        witness: Some(s.witness.clone()),
        roster_depth: s.depth,
    };
    let prover = MockProver::run(K, &circuit, vec![s.instance.clone()]).expect("MockProver::run");
    let result = prover.verify();
    if let Err(ref errs) = result {
        eprintln!("G_VERIFY_FAIL,count={},detail={:?}", errs.len(), errs);
    }
    result
}

/// Standard honest REGISTER scenario: before = sealed Genesis, after = before + REGISTER.
fn honest_register() -> (GScenario, FullRoster) {
    let before = sealed_genesis(N);
    let roster = roster8();
    let (ev, after) = register_step(&before, 0, 42, 50);
    let s = build_step(&before, &after, &ev, &roster, VERSION);
    (s, roster)
}

#[test]
fn g01_honest_register_accepted() {
    let (s, _) = honest_register();
    assert!(run(&s).is_ok(), "honest REGISTER must be accepted");
    assert_eq!(
        verify_with_anchor(&s.instance, &s.anchor, s.roster_size, s.roster_version),
        Ok(())
    );
}

#[test]
fn g02_honest_revoke_accepted() {
    let before = sealed_genesis(N);
    let roster = roster8();
    let (_reg_ev, after_reg) = register_step(&before, 0, 42, 50);
    let (rev_ev, after_rev) = revoke_step(&after_reg, 0, 42);
    let s = build_step(&after_reg, &after_rev, &rev_ev, &roster, 2);
    assert!(run(&s).is_ok(), "honest REVOKE must be accepted");
}

#[test]
fn g03_abab_chain_accepted() {
    let mut oracle = sealed_genesis(N);
    let roster = roster8();
    let mut version = 0u64;
    let mut prev_root = b2_root(&oracle, &roster);
    // A=index 0, B=index 4. Each revoke targets the record its own agent holds.
    let steps: [(usize, u64, bool); 4] = [
        (0, 100, true),
        (4, 200, true),
        (0, 100, false),
        (4, 200, false),
    ];
    for (round, (index, id, is_register)) in steps.iter().enumerate() {
        let before = oracle.clone();
        let (event, after) = if *is_register {
            register_step(&before, *index, *id, 50)
        } else {
            revoke_step(&before, *index, *id)
        };
        version += 1;
        oracle = after;
        let s = build_step(&before, &oracle, &event, &roster, version);
        assert!(run(&s).is_ok(), "A/B/A/B step {round} must be accepted");
        assert_eq!(s.instance[0], prev_root, "checkpoint old root continuity");
        assert_ne!(s.instance[1], prev_root, "new root must change");
        assert_eq!(s.instance[3], F::from(version - 1));
        assert_eq!(s.instance[4], F::from(version));
        assert_eq!(
            verify_with_anchor(&s.instance, &s.anchor, s.roster_size, s.roster_version),
            Ok(())
        );
        prev_root = s.instance[1];
    }
    assert_eq!(oracle.global_version(), 4);
}

#[test]
fn g04_b_real_state_change_rejected() {
    let (mut s, roster) = honest_register();
    let before = sealed_genesis(N);
    let (_ev, after) = register_step(&before, 0, 42, 50);
    let (_ev_b, after_b) = register_step(&after, 4, 77, 30);
    let tampered_path = b2_global_tree(&after_b, &roster).path(0).unwrap();
    s.witness.new_b2_path_override = Some(tampered_path);
    assert!(run(&s).is_err(), "real B subtree change must be rejected");
}

#[test]
fn g05_divergence_levels_rejected() {
    for (ia, ib) in [(0usize, 4usize), (0, 2), (0, 1)] {
        let before = sealed_genesis(N);
        let roster = roster8();
        let (ev, after) = register_step(&before, ia, 42, 50);
        let mut s = build_step(&before, &after, &ev, &roster, VERSION);
        let (_ev_b, after_b) = register_step(&after, ib, 77, 30);
        let tampered = b2_global_tree(&after_b, &roster).path(ia).unwrap();
        s.witness.new_b2_path_override = Some(tampered);
        assert!(
            run(&s).is_err(),
            "divergence level {ia}/{ib} must be rejected"
        );
    }
}

#[test]
fn g06_index_tag_mismatch_rejected() {
    let (mut s, _) = honest_register();
    s.witness.index_new_override = Some(1);
    assert!(run(&s).is_err());
}

#[test]
fn g07_event_tag_mismatch_rejected() {
    let (mut s, _) = honest_register();
    s.witness.event_tag_override = Some(F::from(999u64));
    assert!(run(&s).is_err());
}

#[test]
fn g08_leaf_tag_mismatch_rejected() {
    let (mut s, _) = honest_register();
    s.witness.leaf_tag_override = Some(F::from(999u64));
    assert!(run(&s).is_err());
}

#[test]
fn g09_roster_root_substitution_rejected() {
    let (mut s, _) = honest_register();
    s.instance[7] = s.instance[7] + F::ONE;
    assert_eq!(
        verify_with_anchor(&s.instance, &s.anchor, s.roster_size, s.roster_version),
        Err(VerifyError::RosterRootMismatch)
    );
}

#[test]
fn g10_roster_membership_missing_rejected() {
    let (mut s, _) = honest_register();
    let wrong_path = roster8().tree.path(1).unwrap();
    s.witness.roster_path_override = Some(wrong_path);
    assert!(run(&s).is_err());
}

#[test]
fn g11_duplicate_index_rejected_by_genesis() {
    let dup = vec![tag_at(0), tag_at(0), tag_at(2), tag_at(3)];
    assert!(build_full_roster(4, &dup).is_err());
}

#[test]
fn g12_duplicate_tag_rejected_by_genesis() {
    let dup = vec![tag_at(0), tag_at(0)];
    assert!(build_full_roster(2, &dup).is_err());
}

#[test]
fn g13_roster_missing_index_rejected() {
    assert!(build_full_roster(8, &[tag_at(0), tag_at(1)]).is_err());
}

#[test]
fn g14_local_version_reset_rejected() {
    let (mut s, _) = honest_register();
    s.witness.leaf_version_override = Some((false, F::ZERO));
    assert!(run(&s).is_err());
}

#[test]
fn g15_global_version_not_increment_rejected() {
    let (mut s, _) = honest_register();
    s.instance[4] = s.instance[3];
    assert!(run(&s).is_err());
}

#[test]
fn g16_global_version_jump_rejected() {
    let (mut s, _) = honest_register();
    s.instance[4] = s.instance[3] + F::from(2u64);
    assert!(run(&s).is_err());
}

#[test]
fn g17_u64_overflow_rejected() {
    let (mut s, _) = honest_register();
    // The witness and the public instance agree: GV_old = u64::MAX and
    // GV_new = 2^64 (as a field element). The arithmetic increment gate is
    // therefore satisfied in the field, and the only expected failure is the
    // u64 range gadget rejecting the 2^64 limb decomposition.
    let gv_new = F::from(u64::MAX) + F::ONE;
    s.witness.global_version_old = u64::MAX;
    s.witness.gv_override = Some((false, gv_new));
    s.instance[3] = F::from(u64::MAX);
    s.instance[4] = gv_new;
    let errs = run(&s).expect_err("out-of-u64 GV_new must be rejected");
    let detail = format!("{errs:?}");
    assert!(
        detail.contains("u64 limb recombination")
            || errs
                .iter()
                .any(|e| matches!(e, VerifyFailure::Lookup { .. })),
        "failure must come from the u64 range gadget, not instance mismatch"
    );
}

#[test]
fn g18_checkpoint_root_mismatch_rejected() {
    let (mut s, _) = honest_register();
    s.instance[0] = s.instance[0] + F::ONE;
    assert!(run(&s).is_err());
}

#[test]
fn g19_roster_root_cross_step_change_rejected() {
    let roster = roster8();
    let anchor_v1 = TrustedRosterAnchor::from_roster(&roster, 1);
    let bad_instance = {
        let mut inst = vec![F::ZERO; 8];
        inst[7] = anchor_v1.roster_root + F::ONE;
        inst
    };
    assert_eq!(
        verify_with_anchor(&bad_instance, &anchor_v1, 8, 1),
        Err(VerifyError::RosterRootMismatch)
    );
}

#[test]
fn g20_metadata_is_reported() {
    let m = g_step_metadata();
    assert!(m.minimum_rows > 0);
    assert!(m.advice_columns > 0);
}

#[test]
fn g21_without_witnesses_preserves_circuit_shape() {
    // without_witnesses() and configure() keep the same ConstraintSystem shape.
    // This is shape-only evidence: synthesize() returns early without witness,
    // so this test does NOT claim real VK/PK proving-key reuse. H must verify
    // that with actual keygen/prove for two filled events.
    use crate::full_step::GStepCircuit;
    use halo2_proofs::plonk::ConstraintSystem;
    let mut cs1 = ConstraintSystem::<F>::default();
    let _ = <GStepCircuit as Circuit<F>>::configure(&mut cs1);
    let mut cs2 = ConstraintSystem::<F>::default();
    let _ = <GStepCircuit as Circuit<F>>::configure(&mut cs2);
    assert_eq!(cs1.minimum_rows(), cs2.minimum_rows());
    assert_eq!(
        format!("{:?}", cs1.pinned()),
        format!("{:?}", cs2.pinned()),
        "configure() must be witness-independent"
    );
    // without_witnesses keeps roster_depth; dynamic data is advice, not const.
    let c = GStepCircuit {
        witness: Some(honest_register().0.witness),
        roster_depth: 3,
    };
    let empty = <GStepCircuit as Circuit<F>>::without_witnesses(&c);
    assert_eq!(empty.roster_depth(), 3);
    assert!(empty.witness.is_none());
}

#[test]
fn g22_different_tag_and_index_same_shape() {
    // Different Agent tags and indices must use the same circuit shape: the
    // same configure() output and the same K, with only advice values changing.
    let before = sealed_genesis(N);
    let roster = roster8();
    for index in [0usize, 3, 7] {
        let (ev, after) = register_step(&before, index, 500 + index as u64, 40);
        let s = build_step(&before, &after, &ev, &roster, VERSION);
        assert_eq!(
            s.depth, roster.depth,
            "shape depth must not depend on index"
        );
        assert_eq!(s.instance.len(), 8);
        // The circuit shape is fixed by roster_depth, not by tag/index.
        assert!(
            run(&s).is_ok(),
            "honest register at index {index} must pass"
        );
    }
}

#[test]
fn g23_new_index_bits_spoofed_as_zero_rejected() {
    // Concrete attack shape from the G review: old index 0, new index 1, but
    // the NEW path bits remain [0,0,0]. The new instance root is recomputed so
    // that the fold is self-consistent; the rejection must come from the
    // index-cell equality and the closed accumulator chain.
    let before = sealed_genesis(N);
    let roster = roster8();
    let (ev, after) = register_step(&before, 0, 501, 40);
    let mut s = build_step(&before, &after, &ev, &roster, VERSION);

    s.witness.index_new_override = Some(1);
    s.witness.index_new_bits_override = Some(vec![false; 3]);
    let spoof_path: Vec<(F, bool)> = s
        .witness
        .old_b2_path
        .iter()
        .map(|(sib, _)| (*sib, false))
        .collect();
    s.witness.new_b2_path_override = Some(spoof_path.clone());

    let agent = after.agent(&tag_at(0)).expect("agent 0");
    let inner_root = AasmtTree::of_agent(agent).root().0;
    let cq = agent.aggregate.commitment(agent.aggregate_blinding);
    let spoofed_leaf = b2_leaf_host(1, tag_at(0), inner_root, cq, F::from(agent.version));
    s.instance[1] = b2_global_tree(&before, &roster).fold_path(spoofed_leaf, &spoof_path);

    assert!(
        run(&s).is_err(),
        "new index 1 with index-0 path bits must be rejected"
    );
}

#[test]
fn g24_index_bit_decomposition_inconsistency_rejected() {
    // Both old/new index cells remain 1 and both bit vectors are spoofed to
    // [0,0,0]. Old/new bit equality therefore passes, isolating the closed
    // accumulator chain: acc_next must equal index_cell = 1, but folds to 0.
    let before = sealed_genesis(N);
    let roster = roster8();
    let (ev, after) = register_step(&before, 1, 502, 40);
    let mut s = build_step(&before, &after, &ev, &roster, VERSION);

    let spoof_bits = vec![false; 3];
    s.witness.index_old_bits_override = Some(spoof_bits.clone());
    s.witness.index_new_bits_override = Some(spoof_bits);
    let spoof_b2_path: Vec<(F, bool)> = s
        .witness
        .old_b2_path
        .iter()
        .map(|(sib, _)| (*sib, false))
        .collect();
    let spoof_roster_path: Vec<(F, bool)> = s
        .witness
        .roster_path
        .iter()
        .map(|(sib, _)| (*sib, false))
        .collect();
    s.witness.new_b2_path_override = Some(spoof_b2_path.clone());
    s.witness.roster_path_override = Some(spoof_roster_path.clone());

    let before_tree = b2_global_tree(&before, &roster);
    let after_tree = b2_global_tree(&after, &roster);
    s.instance[0] = before_tree.fold_path(before_tree.get(1), &spoof_b2_path);
    s.instance[1] = after_tree.fold_path(after_tree.get(1), &spoof_b2_path);
    s.instance[7] = roster
        .tree
        .fold_path(roster_leaf_host(1, tag_at(1)), &spoof_roster_path);

    let errs = run(&s).expect_err("index/bit decomposition mismatch must be rejected");
    assert!(
        errs.iter()
            .any(|e| matches!(e, VerifyFailure::Permutation { .. })),
        "failure must include the accumulator-to-index copy constraint"
    );
}

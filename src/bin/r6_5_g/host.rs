//! R6.5-G host-side witness construction for the B2 full-step prototype.
//!
//! Builds:
//!   * a sealed Genesis Oracle with exactly N agents and unique tags;
//!   * a complete fixed-roster anchor from the same N tags;
//!   * honest REGISTER/REVOKE witnesses using the production AASMT inner
//!     paths (256-bit record key) and the B2 indexed outer paths;
//!   * A/B/A/B interleaving snapshots and tampering fixtures.
//!
//! The inner path construction delegates to the production AASMT builder so
//! the 256-bit inner semantics are not reimplemented in this diagnostic.

use ff::Field;
use pasta_curves::pallas::Base as F;

use r6f_halo2_state_transition::aasmt::AasmtTree;
use r6f_halo2_state_transition::f12::apply_event_v2;
use r6f_halo2_state_transition::field::{d_node, poseidon};
use r6f_halo2_state_transition::model::{
    reg_event, revoke_event, EventKind, Oracle, RegistryEvent, ACTION_EXPORT,
};
use r6f_halo2_state_transition::smt::{agent_leaf_v2, FULL_KEY_BITS};

use crate::full_step::{g_build_aasmt_witness, GStepWitness};
use crate::roster::{
    b2_leaf, build_full_roster, FullRoster, IndexedTree, TrustedRosterAnchor, B2_INSTANCE_COUNT,
};

/// A full-step scenario: circuit witness, 8-item public instance, and the
/// verifier-owned trusted roster anchor.
#[derive(Clone)]
pub struct GScenario {
    pub witness: GStepWitness,
    pub instance: Vec<F>,
    pub anchor: TrustedRosterAnchor,
    pub depth: usize,
    pub roster_size: usize,
    pub roster_version: u64,
}

/// Build a sealed Genesis with N enrolled agents (empty records, version 0).
/// Tags are deterministic and unique: tag(i) = 1000 + i.
pub fn sealed_genesis(n: usize) -> Oracle {
    let tags: Vec<F> = (0..n).map(|i| F::from(1000u64 + i as u64)).collect();
    let mut oracle = Oracle::new();
    for tag in &tags {
        oracle.enroll_agent(*tag).expect("enroll agent");
    }
    oracle.seal_genesis().expect("seal genesis");
    oracle
}

pub fn tag_at(index: usize) -> F {
    F::from(1000u64 + index as u64)
}

fn node_hash(left: F, right: F) -> F {
    poseidon::<3>([d_node(), left, right])
}

/// Build the B2 global state tree for an Oracle snapshot over a fixed roster.
/// Leaf = Poseidon<6>(D_AGENT_IDX, index, tag, R_AASMT, C_Q, v_A).
pub fn b2_global_tree(oracle: &Oracle, roster: &FullRoster) -> IndexedTree {
    let mut tree = IndexedTree::new(roster.depth);
    for (index, tag) in roster.tags.iter().enumerate() {
        let agent = oracle.agent(tag).expect("roster tag must exist in oracle");
        let inner_root = AasmtTree::of_agent(agent).root().0;
        let cq = agent.aggregate.commitment(agent.aggregate_blinding);
        tree.set(
            index,
            b2_leaf(index as u64, *tag, inner_root, cq, F::from(agent.version)),
        )
        .expect("set b2 leaf");
    }
    tree
}

/// Rebuild a witness for `event` applied to `before`.
///
/// The inner AASMT paths and base witness come from the production builder
/// `g_build_aasmt_witness`. The outer B2 paths and roster membership path are
/// built from the authoritative B2 global tree over `before`/`after`.
pub fn build_step(
    before: &Oracle,
    after: &Oracle,
    event: &RegistryEvent,
    roster: &FullRoster,
    roster_version: u64,
) -> GScenario {
    let mut base_witness =
        g_build_aasmt_witness(before, after, event).expect("production full-step witness build");
    // Index of the target agent in the fixed roster.
    let index = roster
        .tags
        .iter()
        .position(|t| *t == event.tag)
        .expect("target tag in roster");
    let before_tree = b2_global_tree(before, roster);
    let after_tree = b2_global_tree(after, roster);
    let inner_old = before_tree.path(index).expect("before path");
    let inner_new = after_tree.path(index).expect("after path");
    let roster_path = roster.tree.path(index).expect("roster path");

    base_witness.roster_index = index as u64;
    base_witness.old_b2_path = inner_old;
    base_witness.roster_path = roster_path;

    // Override the production instance() which uses the legacy full-field
    // outer tree. The G circuit reads the B2 paths from the witness fields;
    // instances are rebuilt below.
    let anchor = TrustedRosterAnchor::from_roster(roster, roster_version);
    let mut instance = vec![F::ZERO; B2_INSTANCE_COUNT];
    instance[0] = before_tree.root();
    instance[1] = after_tree.root();
    // C_event must be the event digest of the FULL event fields. This is the
    // same digest the production base witness computes.
    instance[2] = base_witness.base.event_digest();
    instance[3] = F::from(before.global_version());
    instance[4] = F::from(after.global_version());
    instance[5] = base_witness.base.c_q_old();
    instance[6] = base_witness.base.c_q_new();
    instance[7] = anchor.roster_root;

    GScenario {
        witness: base_witness,
        instance,
        anchor,
        depth: roster.depth,
        roster_size: roster.n,
        roster_version,
    }
}

/// Build (and apply) a REGISTER step from `oracle`. Returns the event and the
/// post-state Oracle. The event epoch equals the target Agent's LOCAL version
/// (the strict V2 rule), and the caller's `oracle` is the honest before-state.
pub fn register_step(
    oracle: &Oracle,
    index: usize,
    id: u64,
    budget: u64,
) -> (RegistryEvent, Oracle) {
    let tag = 1000u64 + index as u64;
    let epoch = oracle
        .agent(&tag_at(index))
        .expect("agent enrolled")
        .version;
    let event = reg_event(id, 7u64, tag, ACTION_EXPORT, budget, epoch);
    let mut after = oracle.clone();
    apply_event_v2(&mut after, &event).expect("apply register v2");
    (event, after)
}

/// Build (and apply) a REVOKE step from `oracle`. Returns event and post-state.
pub fn revoke_step(oracle: &Oracle, index: usize, id: u64) -> (RegistryEvent, Oracle) {
    let tag = 1000u64 + index as u64;
    let epoch = oracle
        .agent(&tag_at(index))
        .expect("agent enrolled")
        .version;
    let event = revoke_event(id, 7u64, tag, ACTION_EXPORT, 50, epoch);
    let mut after = oracle.clone();
    apply_event_v2(&mut after, &event).expect("apply revoke v2");
    (event, after)
}

/// The correct B2 global root recomputed from a snapshot (for assertions).
pub fn b2_root(oracle: &Oracle, roster: &FullRoster) -> F {
    b2_global_tree(oracle, roster).root()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn genesis_is_sealed_with_full_roster() {
        let n = 8;
        let oracle = sealed_genesis(n);
        assert!(oracle.genesis_sealed());
        let tags: Vec<F> = (0..n).map(|i| tag_at(i)).collect();
        let roster = build_full_roster(n, &tags).expect("roster");
        assert_eq!(roster.n, n);
        assert_eq!(roster.tags.len(), n);
        for i in 0..n {
            assert!(oracle.agent(&tag_at(i)).is_some());
        }
    }

    #[test]
    fn register_then_revoke_advances_versions() {
        let n = 8;
        let mut oracle = sealed_genesis(n);
        let tags: Vec<F> = (0..n).map(|i| tag_at(i)).collect();
        let roster = build_full_roster(n, &tags).unwrap();
        let id = 42u64;
        let (ev, after_reg) = register_step(&oracle, 0, id, 50);
        assert_eq!(ev.kind, EventKind::Register);
        assert_eq!(after_reg.global_version(), 1);
        assert_eq!(after_reg.agent(&tag_at(0)).unwrap().version, 1);
        let (_ev2, after_rev) = revoke_step(&after_reg, 0, id);
        assert_eq!(after_rev.global_version(), 2);
        assert_eq!(after_rev.agent(&tag_at(0)).unwrap().version, 2);
        assert_ne!(b2_root(&oracle, &roster), b2_root(&after_rev, &roster));
    }
}

//! R6-F1.2: incremental-state correctness helpers and shared witness builders.
//!
//! This module does NOT change the F1.1 circuit or the Oracle state machine.
//! It only adds auditable helpers that (a) build real per-step `FullWitness`
//! values from an Oracle snapshot, and (b) compare the "incremental" path-fold
//! roots against a from-scratch `state::rebuild()` of the same Oracle state.
//!
//! Boundaries that this module deliberately respects:
//!   1. The circuit proves a SINGLE transition. A multi-step chain is verified
//!      step by step by an external verifier through public-input linkage; it is
//!      NOT a recursive SNARK.
//!   2. Genesis (first registration creating an Agent) is a host-side
//!      initialization assumption, not a circuit-proven transition. Every chain
//!      and benchmark scenario starts from an already-initialized Agent.
//!   3. Fixed-depth circuit cost is NOT end-to-end cost. Witness/path folding
//!      and `state::rebuild()` are measured separately from Halo2 proving.

use ff::Field;
use pasta_curves::pallas::Base as F;

use crate::full_circuit::FullWitness;
use crate::full_key_circuit::FullKeyWitness;
use crate::model::{
    reg_event, AgentState, Aggregate, EventKind, ModelError, Oracle, RegistryEvent, ACTION_EXPORT,
};
use crate::smt::{agent_leaf as outer_agent_leaf, SparseMerkleTree, FULL_KEY_BITS};
use crate::state::{rebuild, StateCommitments, INNER_DEPTH, OUTER_DEPTH};

/// Inner SMT for one Agent, reconstructed from ALL its records (ACTIVE + tombstone).
pub fn inner_tree_of(agent: &AgentState) -> SparseMerkleTree {
    let mut t = SparseMerkleTree::new(INNER_DEPTH);
    for r in &agent.records {
        t.set(t.index_of(&r.id), r.commitment());
    }
    t
}

/// Outer SMT built from all Agents currently present in the Oracle.
pub fn outer_tree_of(oracle: &Oracle) -> SparseMerkleTree {
    let mut t = SparseMerkleTree::new(OUTER_DEPTH);
    for agent in oracle.agents.values() {
        let inner = inner_tree_of(agent);
        let cq = agent.aggregate.commitment(agent.aggregate_blinding);
        t.set(t.index_of(&agent.tag), outer_agent_leaf(inner.root(), cq));
    }
    t
}

/// R6.1-B: authoritative full-key inner tree for one Agent.
pub fn full_inner_tree_of(agent: &AgentState) -> SparseMerkleTree {
    let mut t = SparseMerkleTree::new_full();
    for r in &agent.records {
        t.set_full(&r.id, r.commitment());
    }
    t
}

/// R6.1-B: authoritative full-key outer tree built from all Agents.
///
/// LEGACY / DIAGNOSTIC ONLY (R6.5-B): this tree uses the hash-only
/// `full_inner_tree_of` root and the 3-input `agent_leaf`. It is RETAINED so
/// F1/F2/legacy tests keep their exact roots. It is NOT the authority for
/// AASMT transition proofs. Use `aasmt_outer_tree_of_v2` for that.
pub fn full_outer_tree_of(oracle: &Oracle) -> SparseMerkleTree {
    let mut t = SparseMerkleTree::new_full();
    for agent in oracle.agents.values() {
        let inner = full_inner_tree_of(agent);
        let cq = agent.aggregate.commitment(agent.aggregate_blinding);
        t.set_full(&agent.tag, outer_agent_leaf(inner.root(), cq));
    }
    t
}

/// R6.5-B: the SINGLE authoritative global-state tree. Each Agent leaf is
/// `AgentLeaf_v2 = Poseidon<4>(D_AGENT_V2, R_AASMT_A, C_Q_A, v_A)` where
/// `R_AASMT_A` is the unique AASMT inner root from `AasmtTree::of_agent`,
/// `C_Q_A` the aggregate commitment and `v_A` the Agent's LOCAL version.
/// The Agent tag is the outer-SMT path key. Both `state::rebuild` and the
/// AASMT circuit instance/builder MUST agree with this tree.
pub fn aasmt_outer_tree_of_v2(oracle: &Oracle) -> SparseMerkleTree {
    use crate::aasmt::AasmtTree;
    use crate::smt::agent_leaf_v2;
    let mut t = SparseMerkleTree::new_full();
    for agent in oracle.agents.values() {
        let inner_root = AasmtTree::of_agent(agent).root().0;
        let cq = agent.aggregate.commitment(agent.aggregate_blinding);
        t.set_full(
            &agent.tag,
            agent_leaf_v2(inner_root, cq, F::from(agent.version)),
        );
    }
    t
}

/// R6.5-B: authoritative AASMT Agent leaf for one tag. Shared by host checks
/// and tests; must equal the circuit's in-circuit agent_old/new leaf.
pub fn aasmt_agent_leaf_v2(agent: &crate::model::AgentState) -> F {
    use crate::aasmt::AasmtTree;
    use crate::smt::agent_leaf_v2;
    let inner_root = AasmtTree::of_agent(agent).root().0;
    let cq = agent.aggregate.commitment(agent.aggregate_blinding);
    agent_leaf_v2(inner_root, cq, F::from(agent.version))
}

/// Apply a certified event to an Oracle through the LEGACY state machine.
/// REVOKE is bound to the exact stored record commitment (same rule as the
/// F1.1 circuit).
///
/// R6.5-B.1.1: this helper now propagates checkable errors instead of turning
/// normal business rejections into panics. After Genesis is sealed, the
/// underlying `register()` / `revoke()` return
/// `LEGACY_UPDATE_DISABLED_AFTER_SEAL`; use `apply_event_v2()` for sealed
/// transitions.
pub fn apply_event(oracle: &mut Oracle, event: &RegistryEvent) -> Result<(), ModelError> {
    if oracle.genesis_sealed() {
        return Err(ModelError::new("LEGACY_UPDATE_DISABLED_AFTER_SEAL"));
    }
    match event.kind {
        EventKind::Register => {
            oracle.register(event, event.digest())?;
        }
        EventKind::Revoke => {
            let old = oracle.record_commitment(&event.tag, &event.id)?;
            oracle.revoke(event, event.digest(), old)?;
        }
    }
    Ok(())
}

/// R6.5-B.1 strict update helper. Uses only the sealed-Genesis V2 API and
/// returns checkable errors; this is the entry point R6.5-B scenarios must use
/// instead of the legacy auto-create `apply_event`.
pub fn apply_event_v2(oracle: &mut Oracle, event: &RegistryEvent) -> Result<(), ModelError> {
    match event.kind {
        EventKind::Register => {
            oracle.register_v2(event, event.digest())?;
        }
        EventKind::Revoke => {
            let old = oracle.record_commitment(&event.tag, &event.id)?;
            oracle.revoke_v2(event, event.digest(), old)?;
        }
    }
    Ok(())
}

/// Build the FullWitness for one transition applied to `before`.
///
/// `before` must already contain the target Agent; `after` must be the Oracle
/// obtained by applying `event` to `before` exactly once. Both snapshots are
/// required because each accepted transition persists a fresh aggregate
/// blinding: the old blinding comes from `before`, the new one from `after`.
/// Genesis (first registration creating an Agent) is host-side initialization
/// and is NOT represented here (the circuit updates an existing Agent leaf).
pub fn build_witness_for_step(
    before: &Oracle,
    after: &Oracle,
    event: &RegistryEvent,
) -> FullWitness {
    let tag = event.tag;
    let st0 = before.agent(&tag).expect("target agent must already exist");

    let inner0 = inner_tree_of(st0);
    let inner_path = inner0.path(inner0.index_of(&event.id));
    let outer0 = outer_tree_of(before);
    let outer_path = outer0.path(outer0.index_of(&tag));

    let (kind, record_epoch_old) = match event.kind {
        EventKind::Register => (1u64, 0u64),
        EventKind::Revoke => {
            let old = st0
                .records
                .iter()
                .find(|r| r.id == event.id && r.tag == event.tag)
                .expect("record exists for revoke");
            (2u64, old.epoch)
        }
    };

    let st1 = after
        .agent(&tag)
        .expect("after state must contain target agent");

    FullWitness {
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
        inner_path,
        outer_path,
        old_leaf_override: None,
    }
}

/// R6.1-B: locate the authoritative full inner root and C_Q for one Agent.
fn find_full_commitments(rebuilt: &StateCommitments, tag: F) -> (F, F) {
    let inner = rebuilt
        .full_inner_roots
        .iter()
        .find(|(t, _)| *t == tag)
        .map(|(_, r)| *r)
        .expect("agent full inner root must exist");
    let cq = rebuilt
        .aggregate_commitments
        .iter()
        .find(|(t, _)| *t == tag)
        .map(|(_, c)| *c)
        .expect("agent aggregate commitment must exist");
    (inner, cq)
}

/// R6.1-B witness for one transition on the authoritative full-key trees.
///
/// The legacy `build_witness_for_step()` above is untouched. This builder uses
/// `new_full()` / `path_full()` on both layers and asserts the resulting roots
/// against `StateCommitments.full_inner_roots` / `full_global_root`.
///
/// R6.1-B boundary retained: Genesis (creating an Agent leaf) is a host-side
/// initialization assumption, not a circuit-proven transition. The builder
/// therefore requires the target Agent to be present in `before`.
pub fn build_full_key_witness_for_step(
    before: &Oracle,
    after: &Oracle,
    event: &RegistryEvent,
) -> FullKeyWitness {
    let tag = event.tag;
    let st0 = before.agent(&tag).expect("target agent must already exist");

    let inner0 = full_inner_tree_of(st0);
    let inner_path = inner0.path_full(&event.id);
    let outer0 = full_outer_tree_of(before);
    let outer_path = outer0.path_full(&tag);
    assert_eq!(inner_path.len(), FULL_KEY_BITS);
    assert_eq!(outer_path.len(), FULL_KEY_BITS);

    let rb_before = rebuild(before);
    let (inner_root_before, cq_before) = find_full_commitments(&rb_before, tag);
    assert_eq!(
        inner0.root(),
        inner_root_before,
        "before inner full root must match rebuild"
    );
    assert_eq!(
        cq_before,
        st0.aggregate.commitment(st0.aggregate_blinding),
        "before C_Q must match persisted blinding"
    );
    assert_eq!(
        outer0.root(),
        rb_before.full_global_root,
        "before outer full root must match rebuild"
    );

    let (kind, record_epoch_old) = match event.kind {
        EventKind::Register => (1u64, 0u64),
        EventKind::Revoke => {
            let old = st0
                .records
                .iter()
                .find(|r| r.id == event.id && r.tag == event.tag)
                .expect("record exists for revoke");
            (2u64, old.epoch)
        }
    };

    let st1 = after
        .agent(&tag)
        .expect("after state must contain target agent");
    let inner1 = full_inner_tree_of(st1);
    let outer1 = full_outer_tree_of(after);
    let rb_after = rebuild(after);
    let (inner_root_after, cq_after) = find_full_commitments(&rb_after, tag);
    assert_eq!(inner1.root(), inner_root_after);
    assert_eq!(outer1.root(), rb_after.full_global_root);
    assert_eq!(cq_after, st1.aggregate.commitment(st1.aggregate_blinding));

    FullKeyWitness::new(FullWitness {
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
        inner_path,
        outer_path,
        old_leaf_override: None,
    })
}

/// Result of comparing incremental path-fold roots against a full rebuild.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ConsistencyCheck {
    pub inner_root_old_ok: bool,
    pub inner_root_new_ok: bool,
    pub aggregate_old_ok: bool,
    pub aggregate_new_ok: bool,
    pub agent_leaf_old_ok: bool,
    pub agent_leaf_new_ok: bool,
    pub global_root_old_ok: bool,
    pub global_root_new_ok: bool,
}

impl ConsistencyCheck {
    pub fn all_ok(&self) -> bool {
        self.inner_root_old_ok
            && self.inner_root_new_ok
            && self.aggregate_old_ok
            && self.aggregate_new_ok
            && self.agent_leaf_old_ok
            && self.agent_leaf_new_ok
            && self.global_root_old_ok
            && self.global_root_new_ok
    }
}

fn find_commitments<'a>(rebuilt: &'a StateCommitments, tag: F) -> (F, F) {
    let inner = rebuilt
        .inner_roots
        .iter()
        .find(|(t, _)| *t == tag)
        .map(|(_, r)| *r)
        .unwrap_or_else(|| SparseMerkleTree::new(INNER_DEPTH).root());
    let cq = rebuilt
        .aggregate_commitments
        .iter()
        .find(|(t, _)| *t == tag)
        .map(|(_, c)| *c)
        .unwrap_or_else(|| Aggregate::default().commitment(F::ZERO));
    (inner, cq)
}

/// For one step: compare the witness's incremental path-fold roots (both old
/// and new states) with a from-scratch `state::rebuild()` of each Oracle state.
pub fn check_incremental_vs_rebuild(
    before: &Oracle,
    after: &Oracle,
    witness: &FullWitness,
    tag: F,
) -> ConsistencyCheck {
    let rb_before = rebuild(before);
    let rb_after = rebuild(after);
    let (inner_old, cq_old) = find_commitments(&rb_before, tag);
    let (inner_new, cq_new) = find_commitments(&rb_after, tag);
    let agent_old = outer_agent_leaf(inner_old, cq_old);
    let agent_new = outer_agent_leaf(inner_new, cq_new);

    ConsistencyCheck {
        inner_root_old_ok: witness.inner_root_old() == inner_old,
        inner_root_new_ok: witness.inner_root_new() == inner_new,
        aggregate_old_ok: witness.c_q_old() == cq_old,
        aggregate_new_ok: witness.c_q_new() == cq_new,
        agent_leaf_old_ok: witness.agent_leaf_old() == agent_old,
        agent_leaf_new_ok: witness.agent_leaf_new() == agent_new,
        global_root_old_ok: witness.global_root_old() == rb_before.global_root,
        global_root_new_ok: witness.global_root_new() == rb_after.global_root,
    }
}

/// One recorded step of the deterministic F1.2 sequence.
#[derive(Clone)]
pub struct SeqStep {
    pub step: usize,
    pub kind: u64, // 1 REGISTER, 2 REVOKE
    pub id: u64,
    pub issuer: u64,
    pub tag: u64,
    pub action: u64,
    pub budget: u64,
    pub event_epoch: u64,
    pub version_old: u64,
    pub version_new: u64,
    pub c_e: u64,
    pub c_d: u64,
    pub c_r: u64,
    pub b: u64,
    pub policy_holds: bool,
    pub aggregate_matches_recompute: bool,
    pub consistency: ConsistencyCheck,
    pub incremental_inner_new: F,
    pub rebuilt_inner_new: F,
    pub incremental_global_new: F,
    pub rebuilt_global_new: F,
    pub witness: FullWitness,
}

// F1.4.1-R2: keep only the non-sensitive sequence index, check booleans and
// the consistency summary. All authorization fields, roots and the embedded
// witness are redacted (the witness also has its own redacted Debug).
impl std::fmt::Debug for SeqStep {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SeqStep")
            .field("step", &self.step)
            .field("kind", &crate::model::REDACTED)
            .field("id", &crate::model::REDACTED)
            .field("issuer", &crate::model::REDACTED)
            .field("tag", &crate::model::REDACTED)
            .field("action", &crate::model::REDACTED)
            .field("budget", &crate::model::REDACTED)
            .field("event_epoch", &crate::model::REDACTED)
            .field("version_old", &crate::model::REDACTED)
            .field("version_new", &crate::model::REDACTED)
            .field("c_e", &crate::model::REDACTED)
            .field("c_d", &crate::model::REDACTED)
            .field("c_r", &crate::model::REDACTED)
            .field("b", &crate::model::REDACTED)
            .field("policy_holds", &self.policy_holds)
            .field(
                "aggregate_matches_recompute",
                &self.aggregate_matches_recompute,
            )
            .field("consistency", &self.consistency)
            .field("incremental_inner_new", &crate::model::REDACTED)
            .field("rebuilt_inner_new", &crate::model::REDACTED)
            .field("incremental_global_new", &crate::model::REDACTED)
            .field("rebuilt_global_new", &crate::model::REDACTED)
            .field("witness", &crate::model::REDACTED)
            .finish()
    }
}

fn mk_event(
    kind: EventKind,
    id: u64,
    issuer: u64,
    tag: u64,
    budget: u64,
    epoch: u64,
) -> RegistryEvent {
    RegistryEvent {
        kind,
        id: F::from(id),
        issuer: F::from(issuer),
        tag: F::from(tag),
        action: ACTION_EXPORT,
        budget,
        epoch,
    }
}

/// Deterministic multi-issuer / single-Agent sequence on tag = 7.
///
/// Step 0 (Genesis) registers id=1 on the host only; it is the initialization
/// assumption and is not circuit-proven. Steps 1..=21 are transitions on the
/// already-initialized Agent, each with a real FullWitness and a strict
/// incremental-vs-rebuild consistency check.
///
/// grant_id low-4-bit indices used: 1..15 and 0 (id 1..16) — all distinct at
/// depth 4. Budgets are all 5 and action is EXPORT, so policy stays legal.
pub fn build_f12_sequence() -> Vec<SeqStep> {
    const TAG: u64 = 7;
    let mut oracle = Oracle::new();

    // Genesis: host-side initialization (NOT a circuit-proven transition).
    let genesis = mk_event(EventKind::Register, 1, 10, TAG, 5, 0);
    apply_event(&mut oracle, &genesis).expect("F12 genesis must be valid");

    // (id, kind, issuer) for steps 1..=21.
    use EventKind::{Register, Revoke};
    let spec: Vec<(u64, EventKind, u64)> = vec![
        (2, Register, 11),
        (3, Register, 12),
        (4, Register, 10),
        (2, Revoke, 11),
        (5, Register, 11),
        (6, Register, 12),
        (7, Register, 10),
        (3, Revoke, 12),
        (4, Revoke, 10),
        (8, Register, 11),
        (9, Register, 12),
        (10, Register, 10),
        (5, Revoke, 11),
        (11, Register, 11),
        (12, Register, 12),
        (13, Register, 10),
        (6, Revoke, 12),
        (14, Register, 11),
        (15, Register, 12),
        (16, Register, 10),
        (1, Revoke, 10),
    ];

    let tag_f = F::from(TAG);
    let mut out = Vec::with_capacity(spec.len());
    for (i, (id, kind, issuer)) in spec.into_iter().enumerate() {
        let step = i + 1;
        let agent = oracle.agent(&tag_f).unwrap();
        let epoch = agent.version;
        let event = mk_event(kind, id, issuer, TAG, 5, epoch);
        let before = oracle.clone();
        apply_event(&mut oracle, &event).expect("F12 sequence step must be valid");
        let witness = build_witness_for_step(&before, &oracle, &event);
        let after_state = oracle.agent(&tag_f).unwrap();
        let agg = after_state.aggregate;
        let recompute = oracle.recompute_aggregate(&tag_f);
        let consistency = check_incremental_vs_rebuild(&before, &oracle, &witness, tag_f);
        let rb_after = rebuild(&oracle);
        let (rebuilt_inner_new, _) = find_commitments(&rb_after, tag_f);

        out.push(SeqStep {
            step,
            kind: witness.kind,
            id,
            issuer,
            tag: TAG,
            action: ACTION_EXPORT,
            budget: 5,
            event_epoch: epoch,
            version_old: witness.version_old,
            version_new: witness.version_new,
            c_e: agg.c_e,
            c_d: agg.c_d,
            c_r: agg.c_r,
            b: agg.b,
            policy_holds: agg.policy_holds(),
            aggregate_matches_recompute: agg == recompute,
            consistency,
            incremental_inner_new: witness.inner_root_new(),
            rebuilt_inner_new,
            incremental_global_new: witness.global_root_new(),
            rebuilt_global_new: rb_after.global_root,
            witness,
        });
    }
    out
}

/// CSV header for the sequence results file.
pub const SEQUENCE_CSV_HEADER: &str =
    "step,kind,id,issuer,tag,action,budget,epoch,version_old,version_new,c_e,c_d,c_r,b,policy_ok,agg_recompute_ok,inner_old_ok,inner_new_ok,agg_old_ok,agg_new_ok,agent_old_ok,agent_new_ok,global_old_ok,global_new_ok,all_ok,incremental_inner_new,rebuilt_inner_new,incremental_global_new,rebuilt_global_new";

/// One CSV row for a sequence step (field hex values are canonical repr hex).
pub fn sequence_csv_row(s: &SeqStep) -> String {
    fn hx(v: F) -> String {
        use ff::PrimeField;
        let r = v.to_repr();
        let mut s = String::from("0x");
        for b in r.as_ref().iter().rev() {
            s.push_str(&format!("{:02x}", b));
        }
        s
    }
    let c = &s.consistency;
    format!(
        "{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
        s.step,
        s.kind,
        s.id,
        s.issuer,
        s.tag,
        s.action,
        s.budget,
        s.event_epoch,
        s.version_old,
        s.version_new,
        s.c_e,
        s.c_d,
        s.c_r,
        s.b,
        s.policy_holds,
        s.aggregate_matches_recompute,
        c.inner_root_old_ok,
        c.inner_root_new_ok,
        c.aggregate_old_ok,
        c.aggregate_new_ok,
        c.agent_leaf_old_ok,
        c.agent_leaf_new_ok,
        c.global_root_old_ok,
        c.global_root_new_ok,
        c.all_ok(),
        hx(s.incremental_inner_new),
        hx(s.rebuilt_inner_new),
        hx(s.incremental_global_new),
        hx(s.rebuilt_global_new),
    )
}

#[cfg(test)]
mod correctness_tests {
    use super::*;
    use crate::model::{revoke_event, ACTION_DELETE, BUDGET_MAX};

    /// A1 + A4: deterministic multi-issuer sequence, every step consistent.
    #[test]
    fn f12_a1_a4_sequence_consistency() {
        let seq = build_f12_sequence();
        assert_eq!(seq.len(), 21, "expected 21 accepted transitions");
        for s in &seq {
            assert_eq!(s.version_new, s.version_old + 1, "step {}", s.step);
            assert!(s.policy_holds, "step {}", s.step);
            assert!(s.aggregate_matches_recompute, "step {}", s.step);
            assert!(
                s.consistency.all_ok(),
                "step {} consistency failed: {:?}",
                s.step,
                s.consistency
            );
            assert_eq!(s.witness.version_old, s.event_epoch);
            assert_eq!(s.witness.version_new, s.version_new);
        }
        // Multi-issuer: three distinct issuers appear.
        let issuers: std::collections::BTreeSet<u64> = seq.iter().map(|s| s.issuer).collect();
        assert_eq!(issuers, [10u64, 11, 12].into_iter().collect());
        // Revoke steps occupy tombstones: c_r strictly increases at each revoke.
        let mut last_cr = 0u64;
        for s in seq.iter().filter(|s| s.kind == 2) {
            assert!(
                s.c_r > last_cr,
                "tombstone count must grow: step {}",
                s.step
            );
            last_cr = s.c_r;
        }
        // grant_id never reused: ids in the full sequence have distinct low-4-bit
        // indices (1..15 and 0). Verify via index_of.
        let tree = SparseMerkleTree::new(INNER_DEPTH);
        let mut idx = std::collections::BTreeSet::new();
        for id in 1u64..=16u64 {
            let i = tree.index_of(&F::from(id));
            assert!(idx.insert(i), "index collision for id {}", id);
        }
        assert_eq!(idx.len(), 16);
    }

    /// A2: policy boundaries with retained error reasons.
    #[test]
    fn f12_a2_policy_boundaries() {
        // 1) EXPORT vs DELETE mutual exclusion
        {
            let mut o = Oracle::new();
            let a = reg_event(1, 10, 7, ACTION_EXPORT, 10, 0);
            apply_event(&mut o, &a).unwrap();
            let b = reg_event(2, 11, 7, ACTION_DELETE, 10, 1);
            let err = o.register(&b, b.digest()).unwrap_err();
            assert_eq!(err.reason, "POLICY_VIOLATION");
        }
        // 2) budget sum exactly 100 allowed
        {
            let mut o = Oracle::new();
            for i in 0..10u64 {
                let e = reg_event(i + 1, 10 + (i % 3), 7, ACTION_EXPORT, 10, i);
                apply_event(&mut o, &e).unwrap();
            }
            let st = o.agent(&F::from(7u64)).unwrap();
            assert_eq!(st.aggregate.b, BUDGET_MAX);
            assert!(st.aggregate.policy_holds());
        }
        // 3) budget sum > 100 rejected with reason
        {
            let mut o = Oracle::new();
            for i in 0..10u64 {
                let e = reg_event(i + 1, 10, 7, ACTION_EXPORT, 10, i);
                apply_event(&mut o, &e).unwrap();
            }
            let over = reg_event(11, 10, 7, ACTION_EXPORT, 1, 10);
            let err = o.register(&over, over.digest()).unwrap_err();
            assert_eq!(err.reason, "POLICY_VIOLATION");
        }
        // 4) revoke reduces budget correctly
        {
            let mut o = Oracle::new();
            apply_event(&mut o, &reg_event(1, 10, 7, ACTION_EXPORT, 30, 0)).unwrap();
            apply_event(&mut o, &reg_event(2, 11, 7, ACTION_EXPORT, 20, 1)).unwrap();
            assert_eq!(o.agent(&F::from(7u64)).unwrap().aggregate.b, 50);
            let old = o.agent(&F::from(7u64)).unwrap().records[0].commitment();
            let rev = revoke_event(1, 10, 7, ACTION_EXPORT, 30, 2);
            o.revoke(&rev, rev.digest(), old).unwrap();
            assert_eq!(o.agent(&F::from(7u64)).unwrap().aggregate.b, 20);
        }
        // 5) tombstone still occupies grant_id
        {
            let mut o = Oracle::new();
            apply_event(&mut o, &reg_event(1, 10, 7, ACTION_EXPORT, 10, 0)).unwrap();
            let old = o.agent(&F::from(7u64)).unwrap().records[0].commitment();
            let rev = revoke_event(1, 10, 7, ACTION_EXPORT, 10, 1);
            o.revoke(&rev, rev.digest(), old).unwrap();
            let again = reg_event(1, 12, 7, ACTION_EXPORT, 5, 2);
            assert_eq!(
                o.register(&again, again.digest()).unwrap_err().reason,
                "DUPLICATE_GRANT_ID"
            );
        }
    }

    /// A3: 2 and 4 Agents, distinct tags, independent grant sets, global root
    /// incremental vs rebuild consistency at every step; one Agent's change
    /// does not alter another Agent's aggregate.
    #[test]
    fn f12_a3_multi_agent_consistency() {
        for tags in [vec![7u64, 8], vec![7u64, 8, 9, 10]] {
            let mut o = Oracle::new();
            // Genesis for each agent (host-side).
            for (j, &t) in tags.iter().enumerate() {
                let e = reg_event(1, 10 + j as u64, t, ACTION_EXPORT, 5, 0);
                apply_event(&mut o, &e).unwrap();
            }
            // One transition per agent, twice around (2 tags => 4 steps, 4 tags => 8).
            for round in 0..2u64 {
                for (j, &t) in tags.iter().enumerate() {
                    let prev: std::collections::BTreeMap<u64, Aggregate> = tags
                        .iter()
                        .map(|&tt| (tt, o.agent(&F::from(tt)).unwrap().aggregate))
                        .collect();
                    let id = round * 10 + j as u64 + 2;
                    let epoch = o.agent(&F::from(t)).unwrap().version;
                    let e = reg_event(id, 10 + j as u64, t, ACTION_EXPORT, 5, epoch);
                    let before = o.clone();
                    apply_event(&mut o, &e).unwrap();
                    let w = build_witness_for_step(&before, &o, &e);
                    let cc = check_incremental_vs_rebuild(&before, &o, &w, F::from(t));
                    assert!(
                        cc.all_ok(),
                        "tags={:?} t={} round={}: {:?}",
                        tags,
                        t,
                        round,
                        cc
                    );
                    assert_eq!(w.global_root_new(), rebuild(&o).global_root);
                    // Other agents unchanged
                    for &tt in &tags {
                        if tt != t {
                            assert_eq!(o.agent(&F::from(tt)).unwrap().aggregate, prev[&tt]);
                        }
                    }
                }
            }
            // distinct tag indices at depth 4
            let tree = SparseMerkleTree::new(OUTER_DEPTH);
            let mut seen = std::collections::BTreeSet::new();
            for &t in &tags {
                assert!(
                    seen.insert(tree.index_of(&F::from(t))),
                    "tag index collision {}",
                    t
                );
            }
        }
    }

    /// Stage B (fast form): a 4-step chain built with real witnesses, checked
    /// by MockProver and by public-input linkage. Real create/verify proofs for
    /// this chain are produced by the `f12_chain` release binary.
    #[test]
    fn f12_b_chain_witness_linkage_and_mockprover() {
        let seq = build_f12_sequence();
        let chain: Vec<&SeqStep> = seq.iter().skip(1).take(4).collect();
        assert_eq!(chain.len(), 4);
        for i in 0..chain.len() {
            let s = chain[i];
            // witness must be accepted by MockProver
            let prover = halo2_proofs::dev::MockProver::run(
                14,
                &crate::full_circuit::FullCircuit {
                    witness: Some(s.witness.clone()),
                },
                vec![s.witness.instance()],
            )
            .expect("MockProver::run");
            prover.verify().expect("chain step must pass MockProver");
            if i + 1 < chain.len() {
                let nxt = chain[i + 1];
                assert_eq!(s.witness.global_root_new(), nxt.witness.global_root_old());
                assert_eq!(s.witness.c_q_new(), nxt.witness.c_q_old());
                assert_eq!(s.version_new, nxt.version_old);
            }
        }
    }

    #[test]
    fn f12_genesis_boundary_is_explicit() {
        // The circuit witness builder requires a pre-existing Agent. A brand-new
        // Agent (empty Oracle) cannot be passed — document this as a boundary.
        let empty = Oracle::new();
        let e = reg_event(1, 10, 7, ACTION_EXPORT, 5, 0);
        assert!(empty.agent(&F::from(7u64)).is_none());
        // host-side initialization is allowed and becomes the chain start
        let mut o = empty;
        apply_event(&mut o, &e).unwrap();
        assert!(o.agent(&F::from(7u64)).is_some());
    }

    #[test]
    fn f14_1_r2_seq_step_debug_hides_private_fields() {
        let steps = build_f12_sequence();
        assert!(!steps.is_empty(), "sequence must contain at least one step");
        for s in &steps {
            for rendered in [format!("{:?}", s), format!("{:#?}", s)] {
                // Sequence index and boolean check results are allowed.
                assert!(rendered.contains("SeqStep"));
                assert!(rendered.contains("step"));
                // Private authorization fields and the embedded witness must
                // never appear as concrete values (they are always redacted).
                for fld in [
                    "id",
                    "issuer",
                    "tag",
                    "action",
                    "budget",
                    "event_epoch",
                    "c_e",
                    "c_d",
                    "c_r",
                    "b",
                    "incremental_inner_new",
                    "rebuilt_inner_new",
                    "incremental_global_new",
                    "rebuilt_global_new",
                    "witness",
                ] {
                    let needle = format!("{}: \"{}\"", fld, crate::model::REDACTED);
                    assert!(
                        rendered.contains(&needle),
                        "field '{}' must be redacted in SeqStep Debug: {}",
                        fld,
                        rendered
                    );
                }
                assert!(!rendered.contains("inner_path_len"));
                assert!(!rendered.contains("r_q_old"));
            }
        }
    }
}

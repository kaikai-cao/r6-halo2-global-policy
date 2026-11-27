//! Stage C: two-layer state commitment built on top of the Oracle.
//!
//! Inner SMT per Agent: grant_id -> record commitment (ACTIVE or tombstone).
//! Outer SMT:            tag     -> agent_leaf(inner_root, C_Q).
//!
//! `RebuiltState` proves that, for the same Oracle, an incremental view and a
//! full from-scratch rebuild produce identical roots (mirrors the R5-A-B1 idea
//! but with Poseidon domain separation, in preparation for the circuit).

use pasta_curves::pallas::Base as F;

use crate::model::{AgentState, Oracle};
use crate::smt::{agent_leaf, SparseMerkleTree};

pub const INNER_DEPTH: usize = 4; // 16 slots (minimum circuit scale)
pub const OUTER_DEPTH: usize = 4;

#[derive(Clone)]
pub struct StateCommitments {
    /// Legacy depth-4 inner roots, retained ONLY for the Halo2 circuit witness
    /// interface (which still uses low-bit indices; see report).
    pub inner_roots: Vec<(F, F)>, // (tag, inner_root)
    pub aggregate_commitments: Vec<(F, F)>,
    /// Legacy depth-4 global root, retained ONLY for circuit compatibility.
    pub global_root: F,
    /// R6.1-A authoritative inner roots: complete-canonical-key trees.
    pub full_inner_roots: Vec<(F, F)>, // (tag, inner_root)
    /// R6.1-A authoritative global root: complete-canonical-key outer tree.
    pub full_global_root: F,
}

// F1.4.1-R2: this structure holds private agent tags, inner roots, aggregate
// commitments and the global root. Keep only vector lengths as structural info.
impl std::fmt::Debug for StateCommitments {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("StateCommitments")
            .field("inner_roots_len", &self.inner_roots.len())
            .field(
                "aggregate_commitments_len",
                &self.aggregate_commitments.len(),
            )
            .field("global_root", &crate::model::REDACTED)
            .field("full_inner_roots_len", &self.full_inner_roots.len())
            .field("full_global_root", &crate::model::REDACTED)
            .finish()
    }
}

/// Build the two-layer commitments from an Oracle snapshot, from scratch.
///
/// R6.1-A: both layers are keyed by the COMPLETE canonical field
/// representation (`new_full()`), so ids/tags sharing low bits no longer
/// collide. The `full_*` fields are the authoritative host-side roots.
/// Legacy fields are also produced from depth-4 trees so the still-unfixed
/// Halo2 circuit and the F1.2 witness consistency checks keep working; see
/// `reports/R6.1-A-full-key-smt.md` for the compatibility boundary.
pub fn rebuild(oracle: &Oracle) -> StateCommitments {
    let mut outer_full = SparseMerkleTree::new_full();
    let mut outer_legacy = SparseMerkleTree::new(OUTER_DEPTH);
    let mut inner_roots = Vec::new();
    let mut full_inner_roots = Vec::new();
    let mut aggregate_commitments = Vec::new();

    for (key, agent) in oracle.agents.iter() {
        let tag = agent.tag;
        let mut inner_full = SparseMerkleTree::new_full();
        let mut inner_legacy = SparseMerkleTree::new(INNER_DEPTH);
        for record in &agent.records {
            inner_full.set_full(&record.id, record.commitment());
            inner_legacy.set(inner_legacy.index_of(&record.id), record.commitment());
        }
        let inner_root_full = inner_full.root();
        let inner_root_legacy = inner_legacy.root();
        // r_Q is the persisted secret blinding of this Agent state; rebuild
        // reuses it and never re-samples (otherwise the root would change).
        let c_q = agent.aggregate.commitment(agent.aggregate_blinding);
        outer_full.set_full(&tag, agent_leaf(inner_root_full, c_q));
        outer_legacy.set(
            outer_legacy.index_of(&tag),
            agent_leaf(inner_root_legacy, c_q),
        );

        inner_roots.push((tag, inner_root_legacy));
        full_inner_roots.push((tag, inner_root_full));
        aggregate_commitments.push((tag, c_q));
        let _ = key; // key is tag hex, kept for HashMap storage only
    }

    StateCommitments {
        inner_roots,
        aggregate_commitments,
        global_root: outer_legacy.root(),
        full_inner_roots,
        full_global_root: outer_full.root(),
    }
}

/// Verify that an Agent leaf opens to the given (inner_root, C_Q) at its tag.
/// R6.1-A: uses the same complete-key rule as `rebuild()` on both layers.
pub fn verify_agent_leaf_opening(outer: &SparseMerkleTree, agent: &AgentState, c_q: F) -> bool {
    let tag = agent.tag;
    let leaf = outer.get_full(&tag);
    let mut inner = SparseMerkleTree::new_full();
    for record in &agent.records {
        inner.set_full(&record.id, record.commitment());
    }
    let inner_root = inner.root();
    match leaf {
        Some(v) => {
            v == agent_leaf(inner_root, c_q)
                && outer.root() == outer.fold_path(v, &outer.path_full(&tag))
        }
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{reg_event, revoke_event, ACTION_EXPORT};

    #[test]
    fn c_global_root_binding_consistency() {
        let mut o = Oracle::new();
        let t = F::from(7u64);
        let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
        let e2 = reg_event(2, 11, 7, ACTION_EXPORT, 30, 1);
        o.register(&e1, e1.digest()).unwrap();
        o.register(&e2, e2.digest()).unwrap();

        let c = rebuild(&o);
        assert_eq!(c.inner_roots.len(), 1);
        assert_eq!(c.aggregate_commitments.len(), 1);
        let (_, c_q) = c.aggregate_commitments[0];
        assert_eq!(c_q, o.commitment_of(t));

        let mut outer = SparseMerkleTree::new(OUTER_DEPTH);
        for (key, agent) in o.agents.iter() {
            let _ = key;
            outer.set(
                outer.index_of(&agent.tag),
                agent_leaf(c.inner_roots[0].1, c_q),
            );
        }
        assert_eq!(outer.root(), c.global_root);
    }

    #[test]
    fn c_oracle_vs_smt_after_revoke_with_tombstone() {
        let mut o = Oracle::new();
        let e = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
        o.register(&e, e.digest()).unwrap();
        let old = o.agent(&F::from(7u64)).unwrap().records[0].commitment();
        let rev = revoke_event(1, 10, 7, ACTION_EXPORT, 30, 1);
        o.revoke(&rev, rev.digest(), old).unwrap();

        let c = rebuild(&o);
        // inner tree still has the tombstone leaf (id index occupied)
        assert_eq!(c.inner_roots.len(), 1);
        let st = o.agent(&F::from(7u64)).unwrap();
        assert_eq!(st.records.len(), 1);
        assert_eq!(st.records[0].status, crate::model::STATUS_REVOKED);

        let mut outer = SparseMerkleTree::new(OUTER_DEPTH);
        outer.set(
            outer.index_of(&st.tag),
            agent_leaf(c.inner_roots[0].1, o.commitment_of(st.tag)),
        );
        assert_eq!(outer.root(), c.global_root);
    }

    #[test]
    fn c_agent_leaf_opening_verifies() {
        let mut o = Oracle::new();
        let e = reg_event(1, 10, 7, ACTION_EXPORT, 20, 0);
        o.register(&e, e.digest()).unwrap();
        let mut outer = SparseMerkleTree::new_full();
        let c = rebuild(&o);
        let st = o.agent(&F::from(7u64)).unwrap();
        outer.set_full(
            &st.tag,
            agent_leaf(c.full_inner_roots[0].1, o.commitment_of(st.tag)),
        );
        assert!(verify_agent_leaf_opening(
            &outer,
            st,
            o.commitment_of(st.tag)
        ));
    }

    /// R6.1-A T6: two grant ids with identical low 4 bits (1 and 17) must be
    /// kept as two distinct leaves by the authoritative full-key inner tree,
    /// and each leaf's own full path must independently fold to the root
    /// reported by `rebuild()`.
    #[test]
    fn r6_1_a_t6_state_rebuild_low4_collision_paths() {
        let mut o = Oracle::new();
        let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 10, 0);
        let e2 = reg_event(17, 11, 7, ACTION_EXPORT, 20, 1);
        o.register(&e1, e1.digest()).unwrap();
        o.register(&e2, e2.digest()).unwrap();

        let c = rebuild(&o);
        let tag = F::from(7u64);
        let reported = c
            .full_inner_roots
            .iter()
            .find(|(t, _)| *t == tag)
            .map(|(_, r)| *r)
            .expect("agent present");

        // Independent authoritative full-key inner tree.
        let st = o.agent(&tag).unwrap();
        let mut inner = SparseMerkleTree::new_full();
        for record in &st.records {
            inner.set_full(&record.id, record.commitment());
        }
        assert_eq!(
            inner.leaf_count(),
            2,
            "both low-4-bit-colliding ids coexist"
        );
        assert_eq!(
            reported,
            inner.root(),
            "rebuild root matches independent tree"
        );

        let id1 = F::from(1u64);
        let id17 = F::from(17u64);
        let v1 = inner.get_full(&id1).expect("id 1 leaf");
        let v17 = inner.get_full(&id17).expect("id 17 leaf");
        assert_ne!(v1, v17);
        let p1 = inner.path_full(&id1);
        let p17 = inner.path_full(&id17);
        assert_eq!(reported, inner.fold_path(v1, &p1));
        assert_eq!(reported, inner.fold_path(v17, &p17));
        assert_ne!(p1, p17);

        // The legacy inner tree still collapses them to one slot (unfixed circuit).
        let mut legacy = SparseMerkleTree::new(INNER_DEPTH);
        for record in &st.records {
            legacy.set(legacy.index_of(&record.id), record.commitment());
        }
        assert_eq!(legacy.leaf_count(), 1);
    }

    #[test]
    fn f14_rebuild_reuses_persisted_blinding() {
        let mut o = Oracle::new();
        let e = reg_event(1, 10, 7, ACTION_EXPORT, 20, 0);
        o.register(&e, e.digest()).unwrap();
        let t = F::from(7u64);
        let st = o.agent(&t).unwrap().clone();

        let first = rebuild(&o);
        let second = rebuild(&o);
        let cq1 = first
            .aggregate_commitments
            .iter()
            .find(|(tag, _)| *tag == t)
            .unwrap()
            .1;
        let cq2 = second
            .aggregate_commitments
            .iter()
            .find(|(tag, _)| *tag == t)
            .unwrap()
            .1;
        assert_eq!(cq1, st.aggregate.commitment(st.aggregate_blinding));
        assert_eq!(cq1, o.commitment_of(t));
        assert_eq!(cq1, cq2, "rebuild must not re-sample blinding");
        assert_eq!(first.global_root, second.global_root);
    }

    #[test]
    fn f14_1_r2_state_commitments_debug_hides_all_values() {
        let st = StateCommitments {
            inner_roots: vec![(F::from(405_001u64), F::from(405_002u64))],
            aggregate_commitments: vec![(F::from(405_003u64), F::from(405_004u64))],
            global_root: F::from(405_005u64),
            full_inner_roots: vec![(F::from(405_006u64), F::from(405_007u64))],
            full_global_root: F::from(405_008u64),
        };
        let secrets = [
            F::from(405_001u64),
            F::from(405_002u64),
            F::from(405_003u64),
            F::from(405_004u64),
            F::from(405_005u64),
            F::from(405_006u64),
            F::from(405_007u64),
            F::from(405_008u64),
        ];
        for rendered in [format!("{:?}", st), format!("{:#?}", st)] {
            for s in &secrets {
                assert!(
                    !rendered.contains(&crate::field::field_to_hex(s))
                        && !rendered.contains(&format!("{:?}", s)),
                    "private state commitment {:?} leaked in Debug: {}",
                    s,
                    rendered
                );
            }
            assert!(rendered.contains("inner_roots_len"));
            assert!(rendered.contains("aggregate_commitments_len"));
            assert!(rendered.contains("full_inner_roots_len"));
            assert!(rendered.contains(crate::model::REDACTED));
        }
    }
}

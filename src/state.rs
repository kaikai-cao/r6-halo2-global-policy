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
    pub inner_roots: Vec<(F, F)>, // (tag, inner_root)
    pub aggregate_commitments: Vec<(F, F)>,
    pub global_root: F,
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
            .finish()
    }
}

/// Build the two-layer commitments from an Oracle snapshot, from scratch.
pub fn rebuild(oracle: &Oracle) -> StateCommitments {
    let mut outer = SparseMerkleTree::new(OUTER_DEPTH);
    let mut inner_roots = Vec::new();
    let mut aggregate_commitments = Vec::new();

    for (key, agent) in oracle.agents.iter() {
        let tag = agent.tag;
        let mut inner = SparseMerkleTree::new(INNER_DEPTH);
        for record in &agent.records {
            let idx = inner.index_of(&record.id);
            inner.set(idx, record.commitment());
        }
        let inner_root = inner.root();
        // r_Q is the persisted secret blinding of this Agent state; rebuild
        // reuses it and never re-samples (otherwise the root would change).
        let c_q = agent.aggregate.commitment(agent.aggregate_blinding);
        let a_leaf = agent_leaf(inner_root, c_q);
        outer.set(outer.index_of(&tag), a_leaf);

        inner_roots.push((tag, inner_root));
        aggregate_commitments.push((tag, c_q));
        let _ = key; // key is tag hex, kept for HashMap storage only
    }

    StateCommitments {
        inner_roots,
        aggregate_commitments,
        global_root: outer.root(),
    }
}

/// Verify that an Agent leaf opens to the given (inner_root, C_Q) at its tag.
pub fn verify_agent_leaf_opening(outer: &SparseMerkleTree, agent: &AgentState, c_q: F) -> bool {
    let tag = agent.tag;
    let idx = outer.index_of(&tag);
    let leaf = outer.get(idx);
    let mut inner = SparseMerkleTree::new(INNER_DEPTH);
    for record in &agent.records {
        inner.set(inner.index_of(&record.id), record.commitment());
    }
    let inner_root = inner.root();
    match leaf {
        Some(v) => {
            v == agent_leaf(inner_root, c_q) && outer.root() == outer.fold_path(v, &outer.path(idx))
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
        let mut outer = SparseMerkleTree::new(OUTER_DEPTH);
        let c = rebuild(&o);
        let st = o.agent(&F::from(7u64)).unwrap();
        outer.set(
            outer.index_of(&st.tag),
            agent_leaf(c.inner_roots[0].1, o.commitment_of(st.tag)),
        );
        assert!(verify_agent_leaf_opening(
            &outer,
            st,
            o.commitment_of(st.tag)
        ));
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
        };
        let secrets = [
            F::from(405_001u64),
            F::from(405_002u64),
            F::from(405_003u64),
            F::from(405_004u64),
            F::from(405_005u64),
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
            assert!(rendered.contains(crate::model::REDACTED));
        }
    }
}

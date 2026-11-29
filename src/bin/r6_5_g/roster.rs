//! R6.5-G: isolated fixed-roster indexed Merkle tree and trusted Genesis
//! roster anchor. This module is NOT part of the production library API.
//!
//! R6.5-F problems addressed here:
//!   * F built only 2 roster entries for every N; here N is a full roster with
//!     indices 0..N-1 and unique tags.
//!   * F bound the roster root only to a public instance; here a verifier-owned
//!     `TrustedRosterAnchor` compares that instance field against a trusted
//!     Genesis roster root, so a prover cannot substitute a self-built roster.

use std::collections::HashSet;

use ff::Field;
use pasta_curves::pallas::Base as F;

use r6f_halo2_state_transition::field::{label_to_field, poseidon};

/// Domain separator for the B2 Agent leaf (distinct from V2 leaf).
pub fn d_agent_idx() -> F {
    label_to_field("R6F-D-AGENTIDX-v1")
}

/// Domain separator for the roster membership leaf.
pub fn d_roster() -> F {
    label_to_field("R6F-D-ROSTER-v1")
}

fn node_hash(left: F, right: F) -> F {
    poseidon::<3>([r6f_halo2_state_transition::field::d_node(), left, right])
}

/// B2 Agent leaf: Poseidon(D_AGENT_IDX, index, tag, R_AASMT, C_Q, v_A).
pub fn b2_leaf(index: u64, tag: F, inner_root: F, c_q: F, version: F) -> F {
    poseidon::<6>([d_agent_idx(), F::from(index), tag, inner_root, c_q, version])
}

/// Roster membership leaf: Poseidon(D_ROSTER, index, tag).
pub fn roster_leaf(index: u64, tag: F) -> F {
    poseidon::<3>([d_roster(), F::from(index), tag])
}

/// Minimal host-side fixed-depth indexed Merkle tree. Leaves at indices not
/// explicitly set are the field zero (this is a complete tree of depth d).
#[derive(Clone, Debug)]
pub struct IndexedTree {
    depth: usize,
    leaves: Vec<F>,
}

impl IndexedTree {
    pub fn new(depth: usize) -> Self {
        Self {
            depth,
            leaves: vec![F::ZERO; 1usize << depth],
        }
    }

    pub fn depth(&self) -> usize {
        self.depth
    }

    pub fn size(&self) -> usize {
        self.leaves.len()
    }

    pub fn set(&mut self, index: usize, value: F) -> Result<(), String> {
        if index >= self.leaves.len() {
            return Err(format!("INDEX_OUT_OF_RANGE:{index}"));
        }
        self.leaves[index] = value;
        Ok(())
    }

    pub fn get(&self, index: usize) -> F {
        self.leaves[index]
    }

    fn root_at(&self, height: usize, prefix: usize) -> F {
        if height == 0 {
            return self.leaves[prefix];
        }
        let half = 1usize << (height - 1);
        node_hash(
            self.root_at(height - 1, prefix),
            self.root_at(height - 1, prefix | half),
        )
    }

    pub fn root(&self) -> F {
        self.root_at(self.depth, 0)
    }

    /// Path bottom-up: for each level, (sibling, bit of target index at level).
    pub fn path(&self, index: usize) -> Result<Vec<(F, bool)>, String> {
        if index >= self.leaves.len() {
            return Err(format!("INDEX_OUT_OF_RANGE:{index}"));
        }
        let mut out = Vec::with_capacity(self.depth);
        for level in 0..self.depth {
            let bit = ((index >> level) & 1) == 1;
            let sibling = index ^ (1usize << level);
            // root_at(height, prefix) treats the low `height` bits of prefix
            // as don't-care; zero them so we address the sibling subtree.
            let sibling_prefix = sibling & !((1usize << level) - 1);
            out.push((self.root_at(level, sibling_prefix), bit));
        }
        Ok(out)
    }

    pub fn fold_path(&self, leaf: F, path: &[(F, bool)]) -> F {
        assert_eq!(path.len(), self.depth);
        let mut cur = leaf;
        for (sibling, bit) in path {
            cur = if *bit {
                node_hash(*sibling, cur)
            } else {
                node_hash(cur, *sibling)
            };
        }
        cur
    }
}

/// A complete fixed Genesis roster: exactly N agents, indices 0..N-1, unique
/// tags, unique indices. `N` must be a power of two and `tags.len() == N`.
#[derive(Clone, Debug)]
pub struct FullRoster {
    pub n: usize,
    pub depth: usize,
    pub tags: Vec<F>,
    pub tree: IndexedTree,
}

/// Build a complete Genesis roster. Rejects missing/duplicate/out-of-range
/// indices and duplicate tags at the host/Genesis boundary.
pub fn build_full_roster(n: usize, tags: &[F]) -> Result<FullRoster, String> {
    if n == 0 || !n.is_power_of_two() {
        return Err(format!("N_NOT_POWER_OF_TWO:{n}"));
    }
    if tags.len() != n {
        return Err(format!("TAG_COUNT_MISMATCH:{}:{}", tags.len(), n));
    }
    let depth = n.trailing_zeros() as usize;
    let mut seen = HashSet::new();
    for t in tags {
        if !seen.insert(format!("{:?}", t)) {
            return Err("DUPLICATE_TAG".to_string());
        }
    }
    let mut tree = IndexedTree::new(depth);
    for (index, tag) in tags.iter().enumerate() {
        // index is 0..N-1 by construction; duplicates impossible.
        tree.set(index, roster_leaf(index as u64, *tag))?;
    }
    Ok(FullRoster {
        n,
        depth,
        tags: tags.to_vec(),
        tree,
    })
}

/// Verifier-owned trusted Genesis roster anchor. This configuration is fixed
/// outside the circuit and is NOT a per-proof witness. The verifier wrapper
/// compares the circuit's public roster-root instance against `roster_root`.
#[derive(Clone, Debug)]
pub struct TrustedRosterAnchor {
    pub roster_root: F,
    pub roster_size: usize,
    pub roster_version: u64,
}

impl TrustedRosterAnchor {
    pub fn from_roster(roster: &FullRoster, version: u64) -> Self {
        Self {
            roster_root: roster.tree.root(),
            roster_size: roster.n,
            roster_version: version,
        }
    }
}

/// Public instance layout for the B2 full-step circuit:
///   [0] R_global_old  [1] R_global_new  [2] C_event
///   [3] GV_old        [4] GV_new        [5] C_Q_old
///   [6] C_Q_new       [7] R_roster
pub const B2_INSTANCE_ROSTER_INDEX: usize = 7;
pub const B2_INSTANCE_COUNT: usize = 8;

/// Verifier wrapper result. `Ok` only when the public roster root equals the
/// trusted Genesis anchor and all structural fields agree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    RosterRootMismatch,
    RosterSizeMismatch,
    RosterVersionMismatch,
    InstanceLengthMismatch,
}

/// Verify the public instances against the trusted Genesis roster anchor.
/// This models the verifier comparing instance[7] with its own trusted config;
/// it rejects a prover who substitutes a self-built roster and root.
pub fn verify_with_anchor(
    instance: &[F],
    anchor: &TrustedRosterAnchor,
    expected_size: usize,
    expected_version: u64,
) -> Result<(), VerifyError> {
    if instance.len() != B2_INSTANCE_COUNT {
        return Err(VerifyError::InstanceLengthMismatch);
    }
    if instance[B2_INSTANCE_ROSTER_INDEX] != anchor.roster_root {
        return Err(VerifyError::RosterRootMismatch);
    }
    if expected_size != anchor.roster_size {
        return Err(VerifyError::RosterSizeMismatch);
    }
    if expected_version != anchor.roster_version {
        return Err(VerifyError::RosterVersionMismatch);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    const NS: [usize; 5] = [2, 4, 8, 16, 64];

    fn tags_for(n: usize) -> Vec<F> {
        (0..n).map(|i| F::from(1000u64 + i as u64)).collect()
    }

    #[test]
    fn full_roster_has_n_entries_indices_0_to_n_minus_1() {
        for n in NS {
            let r = build_full_roster(n, &tags_for(n)).expect("full roster");
            assert_eq!(r.n, n);
            assert_eq!(r.tree.size(), n);
            assert_eq!(r.depth, n.trailing_zeros() as usize);
            for i in 0..n {
                assert_eq!(
                    r.tree.get(i),
                    roster_leaf(i as u64, F::from(1000u64 + i as u64))
                );
            }
        }
    }

    #[test]
    fn full_roster_rejects_duplicate_tag_and_count_mismatch() {
        let dup = vec![F::from(7u64), F::from(7u64), F::from(8u64), F::from(9u64)];
        assert_eq!(build_full_roster(4, &dup).unwrap_err(), "DUPLICATE_TAG");
        assert!(build_full_roster(4, &tags_for(3))
            .unwrap_err()
            .starts_with("TAG_COUNT_MISMATCH"));
    }

    #[test]
    fn anchor_accepts_trusted_root_rejects_substituted_root() {
        let r = build_full_roster(8, &tags_for(8)).unwrap();
        let anchor = TrustedRosterAnchor::from_roster(&r, 1);
        let mut inst = vec![F::ZERO; B2_INSTANCE_COUNT];
        inst[B2_INSTANCE_ROSTER_INDEX] = anchor.roster_root;
        assert_eq!(verify_with_anchor(&inst, &anchor, 8, 1), Ok(()));
        inst[B2_INSTANCE_ROSTER_INDEX] += F::ONE;
        assert_eq!(
            verify_with_anchor(&inst, &anchor, 8, 1),
            Err(VerifyError::RosterRootMismatch)
        );
    }

    #[test]
    fn anchor_rejects_size_version_and_length_changes() {
        let r = build_full_roster(8, &tags_for(8)).unwrap();
        let anchor = TrustedRosterAnchor::from_roster(&r, 1);
        let mut inst = vec![F::ZERO; B2_INSTANCE_COUNT];
        inst[B2_INSTANCE_ROSTER_INDEX] = anchor.roster_root;
        assert_eq!(
            verify_with_anchor(&inst, &anchor, 16, 1),
            Err(VerifyError::RosterSizeMismatch)
        );
        assert_eq!(
            verify_with_anchor(&inst, &anchor, 8, 2),
            Err(VerifyError::RosterVersionMismatch)
        );
        assert_eq!(
            verify_with_anchor(&inst[..7], &anchor, 8, 1),
            Err(VerifyError::InstanceLengthMismatch)
        );
    }

    #[test]
    fn anchor_stays_fixed_across_steps() {
        let r = build_full_roster(8, &tags_for(8)).unwrap();
        let anchor_v1 = TrustedRosterAnchor::from_roster(&r, 1);
        let anchor_v1_again = TrustedRosterAnchor::from_roster(&r, 1);
        let anchor_v2 = TrustedRosterAnchor::from_roster(&r, 2);
        assert_eq!(anchor_v1.roster_root, anchor_v1_again.roster_root);
        assert_eq!(anchor_v1.roster_root, anchor_v2.roster_root);
        assert_ne!(anchor_v1.roster_version, anchor_v2.roster_version);
    }
}

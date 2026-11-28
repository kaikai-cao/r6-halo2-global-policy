//! R6.3-D: host-side aggregate-authenticated sparse Merkle tree (AASMT).
//!
//! This module is ADDITIVE. The frozen hash-only `SparseMerkleTree` in
//! `smt.rs` is not modified: every earlier stage keeps its exact root.
//! The AASMT node is `T_v = (H_v, Q_v)` with `Q_v = (c_E, c_D, c_R, B)`:
//!
//!   H_v = Poseidon(D_AASMT, H_L, Q_L[0..4], H_R, Q_R[0..4])   (11 inputs)
//!   Q_v = Q_L + Q_R                                           (integer add)
//!
//! The exact input order frozen for this prototype is:
//!   [D_AASMT, H_L, cE_L, cD_L, cR_L, B_L, H_R, cE_R, cD_R, cR_R, B_R]
//! and is shared by this file, `aasmt_circuit.rs` and the empty-subtree
//! recursion below. No legacy path uses this tag.

use std::collections::HashMap;

use ff::{Field, PrimeField};
use pasta_curves::pallas::Base as F;

use crate::field::{d_aasmt_node, poseidon};
use crate::model::{AgentState, ACTION_EXPORT, STATUS_ACTIVE, STATUS_REVOKED};
use crate::smt::{full_key, full_key_bit, FullKey, FULL_KEY_BITS};

/// Aggregate summary carried by every AASMT node: (c_E, c_D, c_R, B).
pub type Summary = [F; 4];

pub const ZERO_SUMMARY: Summary = [F::ZERO; 4];

/// The 11-word node preimage. Frozen order; do not reorder without changing
/// the circuit and every host-side fold/root computation together.
pub fn node_preimage(h_l: F, q_l: &Summary, h_r: F, q_r: &Summary) -> [F; 11] {
    [
        d_aasmt_node(),
        h_l,
        q_l[0],
        q_l[1],
        q_l[2],
        q_l[3],
        h_r,
        q_r[0],
        q_r[1],
        q_r[2],
        q_r[3],
    ]
}

pub fn node_hash(h_l: F, q_l: &Summary, h_r: F, q_r: &Summary) -> F {
    poseidon::<11>(node_preimage(h_l, q_l, h_r, q_r))
}

/// Summary of a single record, derived from its own fields (not from any
/// externally supplied aggregate hint). REVOKED contributes one tombstone and
/// no active budget.
pub fn record_summary(action: u64, budget: u64, status: u64) -> Summary {
    if status == STATUS_REVOKED {
        [F::ZERO, F::ZERO, F::ONE, F::ZERO]
    } else if status == STATUS_ACTIVE {
        if action == ACTION_EXPORT {
            [F::ONE, F::ZERO, F::ZERO, F::from(budget)]
        } else {
            [F::ZERO, F::ONE, F::ZERO, F::from(budget)]
        }
    } else {
        panic!("record_summary: invalid status");
    }
}

/// One path entry: sibling hash, sibling summary, direction bit of the
/// *target* key at this level (true = target is the right child).
pub type PathEntry = (F, Summary, bool);

#[derive(Clone)]
pub struct AasmtTree {
    depth: usize,
    leaves: HashMap<FullKey, (F, Summary)>,
    /// empty_h[d] = hash of an entirely empty height-d subtree.
    /// empty_h[0] = 0 is the empty *leaf*, not a hash.
    empty_h: Vec<F>,
}

impl std::fmt::Debug for AasmtTree {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("AasmtTree")
            .field("depth", &self.depth)
            .field("leaves_len", &self.leaves.len())
            .field("empty_len", &self.empty_h.len())
            .finish()
    }
}

impl AasmtTree {
    pub fn new() -> Self {
        let depth = FULL_KEY_BITS;
        let mut empty_h = vec![F::ZERO; depth + 1];
        for d in 1..=depth {
            empty_h[d] = node_hash(empty_h[d - 1], &ZERO_SUMMARY, empty_h[d - 1], &ZERO_SUMMARY);
        }
        Self {
            depth,
            leaves: HashMap::new(),
            empty_h,
        }
    }

    pub fn empty_hash(&self, height: usize) -> F {
        self.empty_h[height]
    }

    pub fn set(&mut self, key: &F, leaf_hash: F, leaf_summary: Summary) {
        self.leaves.insert(full_key(key), (leaf_hash, leaf_summary));
    }

    pub fn get(&self, key: &F) -> Option<(F, Summary)> {
        self.leaves.get(&full_key(key)).copied()
    }

    pub fn leaf_count(&self) -> usize {
        self.leaves.len()
    }

    fn high_bits_match(a: &FullKey, b: &FullKey, height: usize) -> bool {
        for bit in height..FULL_KEY_BITS {
            if full_key_bit(a, bit) != full_key_bit(b, bit) {
                return false;
            }
        }
        true
    }

    /// Returns (H_v, Q_v) for the height-`height` subtree containing `key`.
    pub fn subtree_root(&self, height: usize, key: &FullKey) -> (F, Summary) {
        if height == 0 {
            return self
                .leaves
                .get(key)
                .copied()
                .unwrap_or((F::ZERO, ZERO_SUMMARY));
        }
        let populated = self
            .leaves
            .keys()
            .any(|k| Self::high_bits_match(k, key, height));
        if !populated {
            return (self.empty_h[height], ZERO_SUMMARY);
        }
        let mut left = *key;
        left[(height - 1) / 8] &= !(1u8 << ((height - 1) % 8));
        let mut right = *key;
        right[(height - 1) / 8] |= 1u8 << ((height - 1) % 8);
        let (hl, ql) = self.subtree_root(height - 1, &left);
        let (hr, qr) = self.subtree_root(height - 1, &right);
        let q = [ql[0] + qr[0], ql[1] + qr[1], ql[2] + qr[2], ql[3] + qr[3]];
        (node_hash(hl, &ql, hr, &qr), q)
    }

    pub fn root(&self) -> (F, Summary) {
        self.subtree_root(self.depth, &[0u8; 32])
    }

    /// Bottom-up path for `key`: sibling (H,Q) and the target's bit per level.
    pub fn path(&self, key: &F) -> Vec<PathEntry> {
        let key = full_key(key);
        let mut out = Vec::with_capacity(FULL_KEY_BITS);
        for level in 0..self.depth {
            let mut sibling_key = key;
            sibling_key[level / 8] ^= 1u8 << (level % 8);
            let (h, q) = self.subtree_root(level, &sibling_key);
            out.push((h, q, full_key_bit(&key, level)));
        }
        out
    }

    /// R6.5-B: the SINGLE authoritative host-side AASMT constructor for one
    /// Agent, derived from that Agent's FULL record set (ACTIVE + REVOKED
    /// tombstones). Every V2 tree builder (f12, state::rebuild) and every
    /// AASMT witness builder must call this function so there is exactly one
    /// inner-root definition. Do NOT duplicate this logic in other modules.
    pub fn of_agent(agent: &AgentState) -> Self {
        let mut tree = Self::new();
        for r in &agent.records {
            tree.set(
                &r.id,
                r.commitment(),
                record_summary(r.action, r.budget, r.status),
            );
        }
        tree
    }

    /// Recompute (H,Q) from a leaf and a path. Used by tests and by the
    /// witness builder to cross-check the circuit's fold.
    pub fn fold(&self, leaf_hash: F, leaf_summary: Summary, path: &[PathEntry]) -> (F, Summary) {
        assert_eq!(path.len(), self.depth);
        let mut h = leaf_hash;
        let mut q = leaf_summary;
        for (sib_h, sib_q, goes_right) in path {
            let (hl, ql, hr, qr) = if *goes_right {
                (*sib_h, *sib_q, h, q)
            } else {
                (h, q, *sib_h, *sib_q)
            };
            q = [ql[0] + qr[0], ql[1] + qr[1], ql[2] + qr[2], ql[3] + qr[3]];
            h = node_hash(hl, &ql, hr, &qr);
        }
        (h, q)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{d_aasmt_node, d_node};
    use pasta_curves::pallas::Base;

    #[test]
    fn d_aasmt_tag_is_distinct_from_legacy_node_tag() {
        assert_ne!(d_aasmt_node(), d_node());
    }

    #[test]
    fn empty_tree_summary_is_zero_and_root_is_stable() {
        let t = AasmtTree::new();
        let (h, q) = t.root();
        assert_eq!(h, t.empty_hash(FULL_KEY_BITS));
        assert_eq!(q, ZERO_SUMMARY);
        assert_eq!(t.empty_hash(0), Base::ZERO);
    }

    #[test]
    fn path_fold_matches_root_after_insert() {
        let mut t = AasmtTree::new();
        let k = Base::from(17u64);
        let leaf = Base::from(1234u64);
        let qs: Summary = [Base::ONE, Base::ZERO, Base::ZERO, Base::from(9u64)];
        t.set(&k, leaf, qs);
        let (root_h, root_q) = t.root();
        let (fold_h, fold_q) = t.fold(leaf, qs, &t.path(&k));
        assert_eq!(fold_h, root_h);
        assert_eq!(fold_q, root_q);
        assert_eq!(root_q, qs);
    }

    #[test]
    fn two_leaves_summary_is_componentwise_sum() {
        let mut t = AasmtTree::new();
        let k1 = Base::from(1u64);
        let k2 = Base::from(2u64);
        let q1: Summary = [Base::ONE, Base::ZERO, Base::ZERO, Base::from(3u64)];
        let q2: Summary = [Base::ZERO, Base::ONE, Base::ZERO, Base::from(4u64)];
        t.set(&k1, Base::from(11u64), q1);
        t.set(&k2, Base::from(22u64), q2);
        let (_, q) = t.root();
        assert_eq!(q, [Base::ONE, Base::ONE, Base::ZERO, Base::from(7u64)]);
    }
}

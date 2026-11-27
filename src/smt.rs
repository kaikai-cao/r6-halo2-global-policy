//! Stage C: domain-separated Poseidon Sparse Merkle Tree.
//!
//! Two layers:
//!   Inner SMT: grant_id -> GrantRecord commitment
//!   Outer SMT: tag      -> Poseidon(D_AGENT, inner_root, aggregate_commitment)
//!
//! All internal nodes use Poseidon(D_NODE, left, right); empty subtrees are
//! precomputed with the same domain tag. Depth is configurable so the circuit
//! stage can pick a minimal depth (e.g. 4 -> 16 slots) and cost experiments a
//! larger one (e.g. 8 -> 256 slots).

use std::collections::HashMap;

use ff::{Field, PrimeField};
use pasta_curves::pallas::Base as F;

use crate::field::{d_node, poseidon};

pub fn node_hash(left: F, right: F) -> F {
    poseidon::<3>([d_node(), left, right])
}

/// Domain tag for an outer (Agent state) leaf, distinct from record/internal.
pub fn agent_leaf_tag() -> F {
    crate::field::label_to_field("R6F-D-AGENTLEAF-v1")
}

pub fn agent_leaf(inner_root: F, aggregate_commitment: F) -> F {
    poseidon::<3>([agent_leaf_tag(), inner_root, aggregate_commitment])
}

/// Sparse Merkle tree with fixed depth and Poseidon internal nodes.
#[derive(Clone)]
pub struct SparseMerkleTree {
    pub depth: usize,
    pub slots: usize,
    leaves: HashMap<usize, F>,
    empty: Vec<F>, // empty[d] = root hash of an empty subtree at depth d
}

// F1.4.1-R2: leaves hold private record/agent-leaf commitments and `empty`
// holds internal hashes. Keep only structural parameters and leaf count.
impl std::fmt::Debug for SparseMerkleTree {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SparseMerkleTree")
            .field("depth", &self.depth)
            .field("slots", &self.slots)
            .field("leaves_len", &self.leaves.len())
            .field("empty_len", &self.empty.len())
            .finish()
    }
}

impl SparseMerkleTree {
    pub fn new(depth: usize) -> Self {
        let slots = 1usize << depth;
        let mut empty = vec![F::ZERO; depth + 1];
        empty[0] = F::ZERO; // an empty leaf is the zero field element
        for d in 1..=depth {
            empty[d] = node_hash(empty[d - 1], empty[d - 1]);
        }
        Self {
            depth,
            slots,
            leaves: HashMap::new(),
            empty,
        }
    }

    /// Deterministic leaf index from a field id.
    ///
    /// Canonical rule (also enforced in the Halo2 circuit by a 64-bit
    /// little-endian decomposition): take the low `depth` bits of the field
    /// element's canonical byte representation, where byte 0 contributes
    /// bits 0..8, byte 1 contributes bits 8..16, and so on. For depth 4 the
    /// index is `id mod 16`. In `path()` the level-`i` direction bit is
    /// `(index >> i) & 1` (bottom-up, leaf partner first).
    pub fn index_of(&self, id: &F) -> usize {
        let repr = id.to_repr();
        let bytes = repr.as_ref();
        let mut value = 0usize;
        for byte in bytes.iter().take((self.depth + 7) / 8) {
            value = (value << 8) | usize::from(*byte);
        }
        value & (self.slots - 1)
    }

    /// Direction bit at a bottom-up Merkle level for a canonical index.
    pub fn index_bit(index: usize, level: usize) -> bool {
        ((index >> level) & 1) == 1
    }

    pub fn set(&mut self, index: usize, value: F) {
        assert!(index < self.slots, "index out of range");
        self.leaves.insert(index, value);
    }

    pub fn get(&self, index: usize) -> Option<F> {
        self.leaves.get(&index).copied()
    }

    pub fn leaf_count(&self) -> usize {
        self.leaves.len()
    }

    pub fn root(&self) -> F {
        self.root_subtree(self.depth, 0)
    }

    /// Sibling path for a leaf index (root-side first). Each entry is (sibling, bit).
    pub fn path(&self, index: usize) -> Vec<(F, bool)> {
        assert!(index < self.slots, "index out of range");
        let mut path = Vec::with_capacity(self.depth);
        let mut idx = index;
        // Bottom-up: level 0 sibling is the leaf's partner; each step halves idx.
        for level in 0..self.depth {
            let sibling_index = if idx % 2 == 0 { idx + 1 } else { idx - 1 };
            let sibling = self.root_subtree(level, sibling_index);
            let bit = Self::index_bit(idx, 0); // true => leaf is right child
            path.push((sibling, bit));
            idx /= 2;
        }
        path
    }

    /// Root of the subtree of height `depth` whose leaves are [index*2^depth, ...).
    fn root_subtree(&self, depth: usize, index: usize) -> F {
        if depth == 0 {
            return self.leaves.get(&index).copied().unwrap_or(F::ZERO);
        }
        // A leaf k is inside subtree (depth, index) iff k >> depth == index.
        let populated = self.leaves.keys().any(|k| (*k >> depth) == index);
        if !populated {
            return self.empty[depth];
        }
        let left = self.root_subtree(depth - 1, index * 2);
        let right = self.root_subtree(depth - 1, index * 2 + 1);
        node_hash(left, right)
    }

    /// Fold a leaf value along a path to reconstruct the root (independent check).
    pub fn fold_path(&self, leaf: F, path: &[(F, bool)]) -> F {
        assert_eq!(path.len(), self.depth);
        let mut cur = leaf;
        for (sibling, goes_right) in path {
            cur = if *goes_right {
                node_hash(*sibling, cur)
            } else {
                node_hash(cur, *sibling)
            };
        }
        cur
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn c_empty_root_and_single_leaf() {
        let mut t = SparseMerkleTree::new(4);
        let empty_root = t.root();
        assert_eq!(empty_root, t.empty[4]);
        t.set(3, F::from(42u64));
        assert_ne!(t.root(), empty_root);
        assert_eq!(t.root(), t.fold_path(F::from(42u64), &t.path(3)));
    }

    #[test]
    fn c_path_matches_root_after_updates() {
        let mut t = SparseMerkleTree::new(4);
        for i in 0..5usize {
            t.set(i, F::from((i as u64) + 1));
        }
        for i in 0..5usize {
            let leaf = t.get(i).unwrap();
            assert_eq!(t.root(), t.fold_path(leaf, &t.path(i)));
        }
        // non-membership: an empty leaf folds back to the same root
        assert_eq!(t.root(), t.fold_path(F::ZERO, &t.path(9)));
    }

    #[test]
    fn c_path_bits_follow_canonical_index() {
        let t = SparseMerkleTree::new(4);
        for index in 0..t.slots {
            let path = t.path(index);
            for (level, (_, bit)) in path.iter().enumerate() {
                assert_eq!(*bit, SparseMerkleTree::index_bit(index, level));
            }
        }
    }

    #[test]
    fn c_domain_separation_node_vs_agent() {
        let x = node_hash(F::from(1u64), F::from(2u64));
        let y = agent_leaf(F::from(1u64), F::from(2u64));
        assert_ne!(x, y);
    }

    #[test]
    fn f14_1_r2_smt_debug_hides_leaf_and_internal_hashes() {
        let mut t = SparseMerkleTree::new(4);
        let leaf = F::from(406_001u64);
        t.set(3, leaf);
        let rendered = format!("{:?}", t);
        let pretty = format!("{:#?}", t);
        for out in [&rendered, &pretty] {
            assert!(
                !out.contains(&crate::field::field_to_hex(&leaf)),
                "private leaf commitment leaked in SparseMerkleTree Debug: {}",
                out
            );
            assert!(out.contains("leaves_len"), "leaf count missing: {}", out);
            assert!(out.contains("1"), "leaf count value missing: {}", out);
            assert!(!out.contains("empty ["), "internal hashes must not print");
        }
    }
}

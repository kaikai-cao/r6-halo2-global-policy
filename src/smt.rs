//! Stage C: domain-separated Poseidon Sparse Merkle Tree.
//!
//! Two layers:
//!   Inner SMT: grant_id -> GrantRecord commitment
//!   Outer SMT: tag      -> Poseidon(D_AGENT, inner_root, aggregate_commitment)
//!
//! All internal nodes use Poseidon(D_NODE, left, right); empty subtrees are
//! precomputed with the same domain tag.
//!
//! R6.1-A — Full-field-key addressing:
//!   The legacy API (`new(depth)`, `index_of`, `set(usize)`, `path(usize)`)
//!   keeps the low-`depth`-bit index used by the Halo2 circuit and the F1.2
//!   witness builders. It is RETAINED for circuit compatibility and is still
//!   vulnerable to low-bit collisions (e.g. 1 mod 16 == 17 mod 16).
//!   The new full-key API (`new_full`, `set_full`, `get_full`, `path_full`)
//!   uses the COMPLETE canonical 32-byte Pallas Base representation as the
//!   leaf key and every one of its 256 bits as Merkle path material. It has
//!   no low-bit truncation and is what the host-side state layer uses.
//!
//! R6.1-A.1 — Addressing-mode enforcement:
//!   The two APIs now carry an explicit tree mode plus structural checks.
//!   A legacy low-bit tree can no longer be passed to the full-key API (and
//!   vice versa), even when a particular key happens to encode identically.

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

/// R6.5-B authoritative Agent leaf: binds the AASMT inner root, the aggregate
/// commitment C_Q and the Agent's LOCAL version in one Poseidon digest.
///
/// `AgentLeaf = Poseidon<4>(D_AGENT_V2, R_AASMT, C_Q, v_A)`.
/// The Agent tag remains the outer-SMT path key, not a hash input.
/// This is deliberately a distinct domain and arity from the legacy
/// `agent_leaf` so a v1 leaf can never be reinterpreted as a v2 leaf.
pub fn agent_leaf_v2_tag() -> F {
    crate::field::d_agent_v2()
}

pub fn agent_leaf_v2(inner_root: F, aggregate_commitment: F, local_version: F) -> F {
    poseidon::<4>([
        agent_leaf_v2_tag(),
        inner_root,
        aggregate_commitment,
        local_version,
    ])
}

/// Complete canonical key of a Pallas Base field element: all 32 bytes of
/// `F::to_repr()`. Byte 0 is the least-significant byte; bit 0 is its LSB.
pub type FullKey = [u8; 32];

/// Number of path bits in the full canonical representation (32 bytes * 8).
pub const FULL_KEY_BITS: usize = 256;

/// Explicit addressing mode. R6.1-A.1: never infer this from `depth` alone —
/// a caller may mutate the public `depth`/`slots` fields after construction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TreeMode {
    LegacyIndex,
    FullCanonical,
}

/// Convert a field element to its complete canonical byte key.
pub fn full_key(x: &F) -> FullKey {
    let repr = x.to_repr();
    let mut out = [0u8; 32];
    out.copy_from_slice(repr.as_ref());
    out
}

/// Direction bit at position `bit` of a full key, little-endian bit order:
/// bit 0 = LSB of byte 0, bit 8 = LSB of byte 1, ... (verified by tests).
pub fn full_key_bit(key: &FullKey, bit: usize) -> bool {
    debug_assert!(bit < FULL_KEY_BITS);
    ((key[bit / 8] >> (bit % 8)) & 1) == 1
}

/// Legacy index encoded as a full key (little-endian in the first 8 bytes).
/// Only used by the retained 4-bit API; kept distinct from `full_key(F)`.
fn index_key(index: usize) -> FullKey {
    let mut out = [0u8; 32];
    out[..8].copy_from_slice(&index.to_le_bytes());
    out
}

/// True iff `a` and `b` share bits `[height, depth)` (the bits that identify
/// a subtree of height `height`). Bit 0 is the first (bottom) branch.
fn high_bits_match(a: &FullKey, b: &FullKey, height: usize, depth: usize) -> bool {
    for bit in height..depth {
        if full_key_bit(a, bit) != full_key_bit(b, bit) {
            return false;
        }
    }
    true
}

/// Sparse Merkle tree with fixed path depth and Poseidon internal nodes.
///
/// `new(depth)` creates the legacy low-bit-index tree (depth 4 in this repo).
/// `new_full()` creates the collision-free 256-bit canonical-key tree.
#[derive(Clone)]
pub struct SparseMerkleTree {
    pub depth: usize,
    pub slots: usize, // legacy only; 0 for full-key trees
    mode: TreeMode,
    leaves: HashMap<FullKey, F>,
    empty: Vec<F>, // empty[d] = root hash of an empty subtree at height d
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
    /// Legacy constructor: low-`depth`-bit index tree (circuit-compatible).
    pub fn new(depth: usize) -> Self {
        assert!(depth < 64, "legacy index depth must fit usize");
        let slots = 1usize << depth;
        let mut empty = vec![F::ZERO; depth + 1];
        empty[0] = F::ZERO;
        for d in 1..=depth {
            empty[d] = node_hash(empty[d - 1], empty[d - 1]);
        }
        Self {
            depth,
            slots,
            mode: TreeMode::LegacyIndex,
            leaves: HashMap::new(),
            empty,
        }
    }

    /// R6.1-A: collision-free tree keyed by the complete canonical 32-byte
    /// representation, using all 256 bits for the Merkle path.
    pub fn new_full() -> Self {
        let depth = FULL_KEY_BITS;
        let mut empty = vec![F::ZERO; depth + 1];
        for d in 1..=depth {
            empty[d] = node_hash(empty[d - 1], empty[d - 1]);
        }
        Self {
            depth,
            slots: 0,
            mode: TreeMode::FullCanonical,
            leaves: HashMap::new(),
            empty,
        }
    }

    // ---- R6.1-A.1: explicit mode + structural invariant checks ----------

    /// True only for a structurally intact full-canonical-key tree.
    /// The public `depth`/`slots` fields are checked as well as the explicit
    /// mode, so a mutated tree cannot masquerade as a full-key tree.
    pub(crate) fn is_full_key_tree(&self) -> bool {
        self.mode == TreeMode::FullCanonical
            && self.depth == FULL_KEY_BITS
            && self.slots == 0
            && self.empty.len() == FULL_KEY_BITS + 1
    }

    /// True only for a structurally intact legacy low-bit-index tree.
    /// Companion guard for the retained circuit-compatible API.
    pub(crate) fn is_legacy_tree(&self) -> bool {
        if self.mode != TreeMode::LegacyIndex || self.depth >= 64 {
            return false;
        }
        self.slots == (1usize << self.depth) && self.empty.len() == self.depth + 1
    }

    // ---- Full-key API (R6.1-A / guarded in R6.1-A.1) ---------------------

    pub fn set_full(&mut self, key: &F, value: F) {
        assert!(
            self.is_full_key_tree(),
            "full-key API requires an intact FullCanonical tree"
        );
        self.leaves.insert(full_key(key), value);
    }

    pub fn get_full(&self, key: &F) -> Option<F> {
        assert!(
            self.is_full_key_tree(),
            "full-key API requires an intact FullCanonical tree"
        );
        self.leaves.get(&full_key(key)).copied()
    }

    /// Complete sibling path for a full canonical key (root-side first).
    /// Each entry is (sibling, bit) where `bit` is the key bit at that level.
    pub fn path_full(&self, key: &F) -> Vec<(F, bool)> {
        assert!(
            self.is_full_key_tree(),
            "full-key API requires an intact FullCanonical tree"
        );
        self.path_of_key(&full_key(key))
    }

    /// The canonical full key for a field element (exposed for path checks).
    pub fn key_of(&self, x: &F) -> FullKey {
        full_key(x)
    }

    // ---- Legacy low-bit-index API (retained for circuit compatibility) ----

    /// Deterministic leaf index from a field id: low `depth` bits of the
    /// canonical representation. NOTE: collisions for ids sharing low bits
    /// (1 and 17 both map to 1 at depth 4). Kept only for the Halo2 circuit.
    pub fn index_of(&self, id: &F) -> usize {
        assert!(
            self.is_legacy_tree(),
            "legacy API requires an intact LegacyIndex tree"
        );
        let repr = id.to_repr();
        let bytes = repr.as_ref();
        let mut value = 0usize;
        for byte in bytes.iter().take((self.depth + 7) / 8) {
            value = (value << 8) | usize::from(*byte);
        }
        value & (self.slots - 1)
    }

    pub fn index_bit(index: usize, level: usize) -> bool {
        ((index >> level) & 1) == 1
    }

    pub fn set(&mut self, index: usize, value: F) {
        assert!(
            self.is_legacy_tree(),
            "legacy API requires an intact LegacyIndex tree"
        );
        assert!(index < self.slots, "index out of range");
        self.leaves.insert(index_key(index), value);
    }

    pub fn get(&self, index: usize) -> Option<F> {
        assert!(
            self.is_legacy_tree(),
            "legacy API requires an intact LegacyIndex tree"
        );
        self.leaves.get(&index_key(index)).copied()
    }

    pub fn path(&self, index: usize) -> Vec<(F, bool)> {
        assert!(
            self.is_legacy_tree(),
            "legacy API requires an intact LegacyIndex tree"
        );
        assert!(index < self.slots, "index out of range");
        self.path_of_key(&index_key(index))
    }

    // ---- Shared internals -------------------------------------------------

    pub fn leaf_count(&self) -> usize {
        self.leaves.len()
    }

    pub fn root(&self) -> F {
        self.subtree_root(self.depth, &[0u8; 32])
    }

    /// Root of the subtree of height `height` whose leaves share bits
    /// `[height, depth)` with `key`. The bottom (height 0) leaf is addressed
    /// by the full key; bit `height-1` selects left/right at this level.
    fn subtree_root(&self, height: usize, key: &FullKey) -> F {
        if height == 0 {
            return self.leaves.get(key).copied().unwrap_or(F::ZERO);
        }
        let populated = self
            .leaves
            .keys()
            .any(|k| high_bits_match(k, key, height, self.depth));
        if !populated {
            return self.empty[height];
        }
        let mut left = *key;
        left[(height - 1) / 8] &= !(1u8 << ((height - 1) % 8));
        let mut right = *key;
        right[(height - 1) / 8] |= 1u8 << ((height - 1) % 8);
        node_hash(
            self.subtree_root(height - 1, &left),
            self.subtree_root(height - 1, &right),
        )
    }

    /// Sibling path built from the complete key, bottom-up (leaf partner first).
    fn path_of_key(&self, key: &FullKey) -> Vec<(F, bool)> {
        let mut path = Vec::with_capacity(self.depth);
        for level in 0..self.depth {
            let mut sibling = *key;
            sibling[level / 8] ^= 1u8 << (level % 8);
            path.push((self.subtree_root(level, &sibling), full_key_bit(key, level)));
        }
        path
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

    // ---- Legacy API regression (must remain circuit-compatible) ----------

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
    fn r6_5_b_v2_leaf_binds_local_version_and_is_domain_separated() {
        let root = F::from(11u64);
        let cq = F::from(22u64);
        // Same (root, C_Q) with different local versions must give different leaves.
        let v0 = agent_leaf_v2(root, cq, F::ZERO);
        let v1 = agent_leaf_v2(root, cq, F::ONE);
        assert_ne!(v0, v1, "local version must be bound into the v2 leaf");
        // v2 tag must be distinct from the legacy 3-input leaf tag.
        assert_ne!(agent_leaf_v2_tag(), agent_leaf_tag());
        // A v1 leaf must never equal a v2 leaf even with identical inputs.
        assert_ne!(agent_leaf(root, cq), v0);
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

    // ---- R6.1-A: full-key collision regression ---------------------------

    #[test]
    fn r6_1_a_key_encoding_little_endian_bits() {
        // Verify byte order / bit order from the actual canonical repr, not a comment.
        let x = F::from(0x0102u64);
        let key = full_key(&x);
        let repr = x.to_repr();
        assert_eq!(
            &key[..],
            repr.as_ref(),
            "full key must equal canonical repr bytes"
        );
        // 0x0102 = bytes [0x02, 0x01, 0, ...]; bit 1 (val 2) and bit 8 (val 256) set.
        assert!(full_key_bit(&key, 1), "byte0 bit1 must be set");
        assert!(full_key_bit(&key, 8), "byte1 bit0 must be set");
        assert!(!full_key_bit(&key, 0));
        assert!(!full_key_bit(&key, 2));
        // Highest bit of byte 0 must NOT be confused with byte 1 bit 0.
        let k2 = F::from(0x0080u64);
        let key2 = full_key(&k2);
        assert!(full_key_bit(&key2, 7));
        assert!(!full_key_bit(&key2, 8));
    }

    #[test]
    fn r6_1_a_t1_grant_id_collision_1_and_17() {
        // 1 mod 16 == 17 mod 16: the legacy tree covers one leaf, full tree keeps both.
        let mut legacy = SparseMerkleTree::new(4);
        legacy.set(legacy.index_of(&F::from(1u64)), F::from(101u64));
        legacy.set(legacy.index_of(&F::from(17u64)), F::from(117u64));
        assert_eq!(legacy.leaf_count(), 1, "legacy tree is expected to collide");

        let mut full = SparseMerkleTree::new_full();
        let id1 = F::from(1u64);
        let id17 = F::from(17u64);
        full.set_full(&id1, F::from(101u64));
        full.set_full(&id17, F::from(117u64));
        assert_eq!(full.leaf_count(), 2, "full-key tree must keep both leaves");
        assert_eq!(full.get_full(&id1), Some(F::from(101u64)));
        assert_eq!(full.get_full(&id17), Some(F::from(117u64)));

        let root = full.root();
        let p1 = full.path_full(&id1);
        let p17 = full.path_full(&id17);
        assert_eq!(p1.len(), FULL_KEY_BITS);
        assert_eq!(p17.len(), FULL_KEY_BITS);
        assert_ne!(p1, p17, "paths for 1 and 17 must diverge");
        assert_eq!(root, full.fold_path(F::from(101u64), &p1));
        assert_eq!(root, full.fold_path(F::from(117u64), &p17));
        // Path bits must follow the full canonical key, not a 4-bit index.
        for (level, (_, bit)) in p1.iter().enumerate() {
            assert_eq!(*bit, full_key_bit(&full_key(&id1), level));
        }
    }

    #[test]
    fn r6_1_a_t2_agent_tag_collision_1_and_17() {
        let mut legacy = SparseMerkleTree::new(4);
        legacy.set(legacy.index_of(&F::from(1u64)), F::from(11u64));
        legacy.set(legacy.index_of(&F::from(17u64)), F::from(27u64));
        assert_eq!(legacy.leaf_count(), 1);

        let mut full = SparseMerkleTree::new_full();
        let t1 = F::from(1u64);
        let t17 = F::from(17u64);
        let l1 = agent_leaf(F::from(10u64), F::from(20u64));
        let l17 = agent_leaf(F::from(30u64), F::from(40u64));
        full.set_full(&t1, l1);
        full.set_full(&t17, l17);
        assert_eq!(full.leaf_count(), 2, "both Agent leaves must coexist");
        let root = full.root();
        assert_eq!(root, full.fold_path(l1, &full.path_full(&t1)));
        assert_eq!(root, full.fold_path(l17, &full.path_full(&t17)));
    }

    #[test]
    fn r6_1_a_t3_full_paths_rebuild_root() {
        let mut full = SparseMerkleTree::new_full();
        // Multiple distinct field elements, including values beyond 4 bits.
        let keys = [
            F::from(1u64),
            F::from(17u64),
            F::from(257u64),
            F::from(4097u64),
            F::from(65_537u64),
        ];
        for (i, k) in keys.iter().enumerate() {
            full.set_full(k, F::from((i as u64) + 100));
        }
        let root = full.root();
        for (i, k) in keys.iter().enumerate() {
            let path = full.path_full(k);
            assert_eq!(path.len(), FULL_KEY_BITS);
            assert_eq!(root, full.fold_path(F::from((i as u64) + 100), &path));
            for (level, (_, bit)) in path.iter().enumerate() {
                assert_eq!(*bit, full_key_bit(&full_key(k), level));
            }
        }
    }

    #[test]
    fn r6_1_a_t4_non_membership_empty_path() {
        let mut full = SparseMerkleTree::new_full();
        full.set_full(&F::from(1u64), F::from(101u64));
        full.set_full(&F::from(17u64), F::from(117u64));
        let root = full.root();
        let absent = F::from(33u64);
        assert!(full.get_full(&absent).is_none());
        // Empty leaf folds back to the same root via its full path.
        assert_eq!(root, full.fold_path(F::ZERO, &full.path_full(&absent)));
    }

    #[test]
    fn r6_1_a_t5_duplicate_key_update() {
        let mut full = SparseMerkleTree::new_full();
        let key = F::from(123_456u64);
        full.set_full(&key, F::from(1u64));
        assert_eq!(full.leaf_count(), 1);
        full.set_full(&key, F::from(999u64));
        assert_eq!(full.leaf_count(), 1, "repeated key must not add a leaf");
        assert_eq!(full.get_full(&key), Some(F::from(999u64)));
        let root = full.root();
        assert_eq!(root, full.fold_path(F::from(999u64), &full.path_full(&key)));
    }

    // ---- R6.1-A.1: addressing-mode guards -------------------------------

    #[test]
    fn r6_1_a_1_mode_flags_are_explicit() {
        let legacy = SparseMerkleTree::new(4);
        assert!(legacy.is_legacy_tree());
        assert!(!legacy.is_full_key_tree());

        let full = SparseMerkleTree::new_full();
        assert!(full.is_full_key_tree());
        assert!(!full.is_legacy_tree());
    }

    #[test]
    #[should_panic(expected = "full-key API requires an intact FullCanonical tree")]
    fn r6_1_a_1_t3_set_full_rejects_legacy_tree() {
        let mut legacy = SparseMerkleTree::new(4);
        legacy.set_full(&F::from(7u64), F::from(99u64));
    }

    #[test]
    #[should_panic(expected = "full-key API requires an intact FullCanonical tree")]
    fn r6_1_a_1_t3_get_full_rejects_legacy_tree() {
        let legacy = SparseMerkleTree::new(4);
        let _ = legacy.get_full(&F::from(7u64));
    }

    #[test]
    #[should_panic(expected = "full-key API requires an intact FullCanonical tree")]
    fn r6_1_a_1_t3_path_full_rejects_legacy_tree() {
        let legacy = SparseMerkleTree::new(4);
        let _ = legacy.path_full(&F::from(7u64));
    }

    #[test]
    #[should_panic(expected = "legacy API requires an intact LegacyIndex tree")]
    fn r6_1_a_1_t4_index_of_rejects_full_tree() {
        let full = SparseMerkleTree::new_full();
        let _ = full.index_of(&F::from(7u64));
    }

    #[test]
    #[should_panic(expected = "legacy API requires an intact LegacyIndex tree")]
    fn r6_1_a_1_t4_set_rejects_full_tree() {
        let mut full = SparseMerkleTree::new_full();
        full.set(7, F::from(99u64));
    }

    #[test]
    #[should_panic(expected = "legacy API requires an intact LegacyIndex tree")]
    fn r6_1_a_1_t4_get_rejects_full_tree() {
        let full = SparseMerkleTree::new_full();
        let _ = full.get(7);
    }

    #[test]
    #[should_panic(expected = "legacy API requires an intact LegacyIndex tree")]
    fn r6_1_a_1_t4_path_rejects_full_tree() {
        let full = SparseMerkleTree::new_full();
        let _ = full.path(7);
    }

    #[test]
    fn r6_1_a_1_t5_mutated_depth_invalidates_full_mode() {
        let mut full = SparseMerkleTree::new_full();
        full.set_full(&F::from(7u64), F::from(99u64));
        assert!(full.is_full_key_tree());

        // `depth` is a public field; mutating it must not preserve the claim
        // that this is an intact full-canonical-key tree.
        full.depth = 4;
        assert!(!full.is_full_key_tree());
        assert!(!full.is_legacy_tree(), "mode is still FullCanonical");
    }

    #[test]
    #[should_panic(expected = "full-key API requires an intact FullCanonical tree")]
    fn r6_1_a_1_t5_mutated_depth_blocks_full_api() {
        let mut full = SparseMerkleTree::new_full();
        full.set_full(&F::from(7u64), F::from(99u64));
        full.depth = 4;
        let _ = full.path_full(&F::from(7u64));
    }
}

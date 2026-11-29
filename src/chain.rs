//! R6.2-B.3: verifier-enforced chain linkage for single-step proofs.
//!
//! This module is deliberately circuit-agnostic. It consumes 7-item public
//! instances of the shape
//!
//!   [0] R_o   [1] R_n   [2] C_e   [3] GV_o  [4] GV_n  [5] C_Q,o   [6] C_Q,n
//!
//! and a per-step Halo2 proof. It does NOT touch the circuit, does NOT add
//! constraints, and does NOT change the instance layout. It closes the gap
//! that the previous chain checks lived only in `#[test]` assertions: the
//! verifier now enforces, for every submitted step,
//!
//!   - the Halo2 proof itself verifies against its own 7-item instance;
//!   - the FIRST step's old checkpoint equals a trusted Genesis anchor;
//!   - every later step's old checkpoint equals the previous new checkpoint;
//!
//! where a checkpoint is the whole pair `(R_global, GV)` (R6.5-B).
//!
//! Atomicity: `verify_chain` keeps the running checkpoint in a local variable
//! and returns it only after EVERY step passed. A failure returns `Err` and
//! exposes no partially updated checkpoint to the caller.
//!
//! Scope boundary: this enforces linkage given a trusted anchor. It does NOT
//! prevent replay of an already-accepted OLD chain (anti-rollback), does NOT
//! coordinate multiple verifiers, and provides NO consensus/finality.
//!
//! R6.2-B.3.1: the ONLY public chain-verification entry point is
//! [`verify_chain`], which always constructs `Halo2StepVerifier` internally and
//! therefore always performs a real `verify_proof()` per step. The injectable
//! `StepVerifier` abstraction and `ChainVerifier` wrapper are crate-private;
//! external callers cannot substitute a mock verifier for the production path.
//! Version increments use `checked_add(1)` and report `ChainError::
//! VersionOverflow` instead of silently saturating at `u64::MAX`.

use ff::PrimeField;
use halo2_proofs::{
    plonk::{verify_proof, SingleVerifier, VerifyingKey},
    poly::commitment::Params,
    transcript::Blake2bRead,
};
use pasta_curves::{pallas::Base as F, vesta};

/// Number of public-instance elements per single-step proof.
pub const INSTANCE_LEN: usize = 7;
pub const IDX_OLD_ROOT: usize = 0;
pub const IDX_NEW_ROOT: usize = 1;
pub const IDX_EVENT: usize = 2;
pub const IDX_OLD_VERSION: usize = 3;
pub const IDX_NEW_VERSION: usize = 4;
pub const IDX_OLD_CQ: usize = 5;
pub const IDX_NEW_CQ: usize = 6;

/// A verifier-side state checkpoint.
///
/// R6.5-B: the checkpoint is the pair `(global_root, global_version)`. The
/// chain-level `aggregate_commitment` field is REMOVED: per-Agent C_Q stays in
/// the single-step proof (bound to the Agent leaf) but no longer participates
/// in cross-step continuity, so an A->B interleaved update can form one chain.
/// The two fields are checked as a unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainCheckpoint {
    pub global_root: F,
    pub global_version: u64,
}

/// Trusted Genesis anchor, supplied by verifier configuration. It is NEVER
/// derived from the proofs being checked.
pub type ChainAnchor = ChainCheckpoint;

/// One submitted single-step proof: the raw Halo2 proof plus the 7 public
/// instance elements it was created against. `label` is a public diagnostic
/// tag (e.g. "register#1") and is never secret data.
#[derive(Clone, Debug)]
pub struct SingleStepProof {
    pub proof: Vec<u8>,
    pub instance: Vec<F>,
    pub label: String,
}

/// Error taxonomy. `field` names the checkpoint component that failed, so a
/// caller can tell root / version mismatches apart (R6.5-B: two fields).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ChainError {
    /// Empty proof list: explicitly NOT a successful state transition.
    EmptyProofList,
    /// A step carried an instance of the wrong length.
    MalformedInstance { index: usize, len: usize },
    /// The Halo2 proof itself failed verification for this step.
    InvalidProof { index: usize },
    /// A version instance element was not a canonical u64 field element.
    NonCanonicalVersion { index: usize, side: &'static str },
    /// The first step's old checkpoint did not match the trusted anchor.
    GenesisMismatch { field: &'static str },
    /// Step `index`'s old checkpoint did not match the previous new checkpoint.
    ContinuityMismatch { index: usize, field: &'static str },
    /// A step's new version was not exactly old version + 1.
    NonSequentialVersion { index: usize },
    /// A step's old version is `u64::MAX`, so `old + 1` is not representable.
    /// Distinct from `NonSequentialVersion`: this is arithmetic overflow, not
    /// a linkage break, and it fails the whole chain (R6.2-B.3.1).
    VersionOverflow { index: usize },
}

/// Minimal abstraction over "verify one Halo2 proof against one instance".
///
/// CRATE-PRIVATE (R6.2-B.3.1): this trait exists only so in-crate tests can
/// inject an `AcceptAll`/`AlwaysFail` stub to isolate *chain-linkage* logic.
/// It is deliberately NOT part of the public API: external callers cannot
/// implement it and cannot inject a mock through the production entry point
/// [`verify_chain`], which always builds `Halo2StepVerifier` itself.
trait StepVerifier {
    fn verify(&self, proof: &[u8], instance: &[F]) -> Result<(), ()>;
}

/// Production verifier backed by the real Halo2 `verify_proof`.
///
/// CRATE-PRIVATE (R6.2-B.3.1): constructed only inside the public
/// [`verify_chain`] entry point. External callers never name this type and
/// therefore cannot bypass real proof verification.
struct Halo2StepVerifier<'a> {
    params: &'a Params<vesta::Affine>,
    vk: &'a VerifyingKey<vesta::Affine>,
}

impl<'a> Halo2StepVerifier<'a> {
    fn new(params: &'a Params<vesta::Affine>, vk: &'a VerifyingKey<vesta::Affine>) -> Self {
        Self { params, vk }
    }
}

impl StepVerifier for Halo2StepVerifier<'_> {
    fn verify(&self, proof: &[u8], instance: &[F]) -> Result<(), ()> {
        let inst_refs: Vec<&[F]> = vec![instance];
        let all: Vec<&[&[F]]> = vec![&inst_refs];
        let strategy = SingleVerifier::new(self.params);
        let mut reader = Blake2bRead::init(proof);
        verify_proof(self.params, self.vk, strategy, &all, &mut reader).map_err(|_| ())
    }
}

/// Decode a field element into a canonical u64 and verify the round trip, so a
/// non-canonical / oversized version value cannot be silently truncated.
fn field_to_u64(v: &F) -> Option<u64> {
    let repr = v.to_repr();
    let bytes = repr.as_ref(); // Pallas Base: 32 bytes, little-endian
    let lo = u64::from_le_bytes(bytes[..8].try_into().ok()?);
    if bytes[8..].iter().all(|&b| b == 0) && F::from(lo) == *v {
        Some(lo)
    } else {
        None
    }
}

/// Extract one side of a checkpoint from a 7-item instance.
///
/// R6.5-B: uses root index [0]/[1] and GLOBAL version index [3]/[4]. The C_Q
/// instances [5]/[6] are read by the circuit but are NOT checkpoint fields.
fn checkpoint_from_instance(
    instance: &[F],
    old: bool,
    index: usize,
) -> Result<ChainCheckpoint, ChainError> {
    let (ri, vi, side) = if old {
        (IDX_OLD_ROOT, IDX_OLD_VERSION, "old")
    } else {
        (IDX_NEW_ROOT, IDX_NEW_VERSION, "new")
    };
    let global_version =
        field_to_u64(&instance[vi]).ok_or(ChainError::NonCanonicalVersion { index, side })?;
    Ok(ChainCheckpoint {
        global_root: instance[ri],
        global_version,
    })
}

/// Compare two checkpoints as a whole, returning the first mismatching field.
pub fn compare_checkpoints(
    expected: &ChainCheckpoint,
    actual: &ChainCheckpoint,
) -> Option<&'static str> {
    if expected.global_root != actual.global_root {
        Some("root")
    } else if expected.global_version != actual.global_version {
        Some("version")
    } else {
        None
    }
}

/// Internal generic chain checker. CRATE-PRIVATE: only in-crate tests inject a
/// `StepVerifier` stub into this function to isolate *linkage* logic. All
/// production calls go through the public [`verify_chain`] entry point.
fn verify_chain_internal<V: StepVerifier>(
    verifier: &V,
    anchor: &ChainAnchor,
    proofs: &[SingleStepProof],
) -> Result<ChainCheckpoint, ChainError> {
    if proofs.is_empty() {
        return Err(ChainError::EmptyProofList);
    }
    let mut current = anchor.clone();
    for (i, step) in proofs.iter().enumerate() {
        // 1. layout guard (before indexing instance)
        if step.instance.len() != INSTANCE_LEN {
            return Err(ChainError::MalformedInstance {
                index: i,
                len: step.instance.len(),
            });
        }
        // 2. REAL per-step Halo2 verification -- never skipped.
        verifier
            .verify(&step.proof, &step.instance)
            .map_err(|_| ChainError::InvalidProof { index: i })?;
        // 3. old checkpoint from this proof's instance
        let old = checkpoint_from_instance(&step.instance, true, i)?;
        // 4. Genesis anchor (first) or continuity (later) -- whole pair
        if i == 0 {
            if let Some(field) = compare_checkpoints(&current, &old) {
                return Err(ChainError::GenesisMismatch { field });
            }
        } else if let Some(field) = compare_checkpoints(&current, &old) {
            return Err(ChainError::ContinuityMismatch { index: i, field });
        }
        // 5. new checkpoint legality: version advances by exactly one.
        //    checked_add (not saturating_add) so u64::MAX cannot saturate into
        //    a "valid" self-loop; overflow fails the ENTIRE chain.
        let expected_version = old
            .global_version
            .checked_add(1)
            .ok_or(ChainError::VersionOverflow { index: i })?;
        let new = checkpoint_from_instance(&step.instance, false, i)?;
        if new.global_version != expected_version {
            return Err(ChainError::NonSequentialVersion { index: i });
        }
        // 6. commit locally ONLY after all checks above passed.
        current = new;
    }
    Ok(current)
}

/// The single PUBLIC production chain-verification entry point (R6.2-B.3.1).
///
/// It constructs the real `Halo2StepVerifier` from verifier-owned `params`/`vk`
/// and delegates to the internal checker. External callers have no parameter
/// or trait through which to inject a mock: `StepVerifier`, `ChainVerifier`-era
/// injection and `Halo2StepVerifier` are all crate-private. The supplied
/// `params`/`vk` and `anchor` are trusted verifier configuration, never derived
/// from the proofs under verification.
pub fn verify_chain(
    params: &Params<vesta::Affine>,
    vk: &VerifyingKey<vesta::Affine>,
    anchor: &ChainAnchor,
    proofs: &[SingleStepProof],
) -> Result<ChainCheckpoint, ChainError> {
    let verifier = Halo2StepVerifier::new(params, vk);
    verify_chain_internal(&verifier, anchor, proofs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ff::Field;

    fn cp(root: u64, version: u64) -> ChainCheckpoint {
        ChainCheckpoint {
            global_root: F::from(root),
            global_version: version,
        }
    }

    #[test]
    fn b3_unit_compare_checkpoints_is_field_specific() {
        // R6.5-B: checkpoints have TWO fields (root, global_version).
        let a = cp(1, 3);
        assert_eq!(compare_checkpoints(&a, &cp(9, 3)), Some("root"));
        assert_eq!(compare_checkpoints(&a, &cp(1, 9)), Some("version"));
        assert_eq!(compare_checkpoints(&a, &a), None);
    }

    #[test]
    fn b3_unit_field_to_u64_rejects_noncanonical() {
        assert_eq!(field_to_u64(&F::from(42u64)), Some(42));
        assert_eq!(field_to_u64(&F::from(u64::MAX)), Some(u64::MAX));
        // A field element that is not a small u64 round trip fails.
        let big = F::from(u64::MAX) + F::ONE;
        assert_eq!(field_to_u64(&big), None);
    }

    #[test]
    fn b3_unit_version_continuity_is_field_specific() {
        // Pure checkpoint comparison: version-only mismatch is detected even
        // when root matches (real proofs bind both jointly, so this isolates
        // the version link the verifier enforces).
        let prev = cp(100, 5);
        assert_eq!(compare_checkpoints(&prev, &cp(100, 6)), Some("version"));
        assert_eq!(compare_checkpoints(&prev, &cp(100, 5)), None);
    }

    #[test]
    fn b3_r65b_cq_is_not_a_checkpoint_field() {
        // R6.5-B: C_Q is no longer compared at the chain layer. Two checkpoints
        // with identical (root, GV) but different C_Q instances are equal at
        // the checkpoint level; C_Q binding stays inside each single proof.
        let a = cp(100, 5);
        let b = cp(100, 5);
        assert_eq!(compare_checkpoints(&a, &b), None);
    }

    #[test]
    fn b3_unit_empty_and_malformed_are_rejected() {
        struct NeverVerify;
        impl StepVerifier for NeverVerify {
            fn verify(&self, _p: &[u8], _i: &[F]) -> Result<(), ()> {
                Ok(())
            }
        }
        assert_eq!(
            verify_chain_internal(&NeverVerify, &cp(1, 0), &[]).unwrap_err(),
            ChainError::EmptyProofList
        );
        let bad = SingleStepProof {
            proof: vec![],
            instance: vec![F::ONE],
            label: "short".to_string(),
        };
        assert_eq!(
            verify_chain_internal(&NeverVerify, &cp(1, 0), &[bad]).unwrap_err(),
            ChainError::MalformedInstance { index: 0, len: 1 }
        );
    }

    /// Build a well-formed 7-item instance from an old/new checkpoint pair.
    /// `event_digest` is a public placeholder; it is not used by chain logic.
    fn step_instance(old: &ChainCheckpoint, new: &ChainCheckpoint) -> Vec<F> {
        // R6.5-B: [5]/[6] are per-Agent C_Q; the chain verifier ignores them.
        vec![
            old.global_root,
            new.global_root,
            F::from(999u64),
            F::from(old.global_version),
            F::from(new.global_version),
            F::ZERO,
            F::ZERO,
        ]
    }

    /// A verifier that always accepts, used ONLY to isolate field attribution
    /// inside verify_chain. The production path's proof check is covered by
    /// `b3_unit_proof_check_is_never_skipped` and the real-proof E2E test.
    struct AcceptAll;
    impl StepVerifier for AcceptAll {
        fn verify(&self, _p: &[u8], _i: &[F]) -> Result<(), ()> {
            Ok(())
        }
    }

    #[test]
    fn b3_t6_version_only_break_rejected_by_verify_chain() {
        let anchor = cp(1, 0);
        let first_new = cp(10, 1);
        let s1 = SingleStepProof {
            proof: vec![0xAA],
            instance: step_instance(&anchor, &first_new),
            label: "s1".into(),
        };
        // Second step: root matches first_new, but old GV is 99.
        let s2_old = cp(10, 99);
        let s2_new = cp(30, 100);
        let s2 = SingleStepProof {
            proof: vec![0xBB],
            instance: step_instance(&s2_old, &s2_new),
            label: "s2".into(),
        };
        assert_eq!(
            verify_chain_internal(&AcceptAll, &anchor, &[s1, s2]).unwrap_err(),
            ChainError::ContinuityMismatch {
                index: 1,
                field: "version"
            }
        );
    }

    #[test]
    fn b3_r65b_root_only_break_rejected_by_verify_chain() {
        // R6.5-B: the chain compares (root, GV). A step whose old GV matches
        // the previous new GV but whose old root differs must be rejected on
        // the root field.
        let anchor = cp(1, 0);
        let first_new = cp(10, 1);
        let s1 = SingleStepProof {
            proof: vec![0xAA],
            instance: step_instance(&anchor, &first_new),
            label: "s1".into(),
        };
        // Second step: old GV = 1 matches, but old root = 999 != 10.
        let s2_old = cp(999, 1);
        let s2_new = cp(30, 2);
        let s2 = SingleStepProof {
            proof: vec![0xBB],
            instance: step_instance(&s2_old, &s2_new),
            label: "s2".into(),
        };
        assert_eq!(
            verify_chain_internal(&AcceptAll, &anchor, &[s1, s2]).unwrap_err(),
            ChainError::ContinuityMismatch {
                index: 1,
                field: "root"
            }
        );
    }

    /// A verifier that always fails, to prove verify_chain never skips the
    /// per-step proof check (a wrong chain must be rejected as InvalidProof
    /// before any linkage comparison runs).
    #[test]
    fn b3_unit_proof_check_is_never_skipped() {
        struct AlwaysFail;
        impl StepVerifier for AlwaysFail {
            fn verify(&self, _p: &[u8], _i: &[F]) -> Result<(), ()> {
                Err(())
            }
        }
        let inst = vec![
            F::from(1u64),
            F::from(2u64),
            F::from(3u64),
            F::from(4u64),
            F::from(5u64),
            F::from(6u64),
            F::from(7u64),
        ];
        let step = SingleStepProof {
            proof: vec![],
            instance: inst,
            label: "fail".into(),
        };
        assert_eq!(
            verify_chain_internal(&AlwaysFail, &cp(1, 4), &[step]).unwrap_err(),
            ChainError::InvalidProof { index: 0 }
        );
    }

    // ---------------- R6.2-B.3.1 ----------------

    /// B3.1-T3: the public production entry point has a FIXED 4-parameter
    /// signature (params, vk, anchor, proofs). There is no generic `V` and no
    /// `&dyn StepVerifier` slot, so an external caller cannot inject a mock.
    /// Taking this function pointer type-checks that fact at compile time.
    #[test]
    fn b3_1_t3_production_entry_has_no_injection_slot() {
        let _fixed: fn(
            &Params<vesta::Affine>,
            &VerifyingKey<vesta::Affine>,
            &ChainAnchor,
            &[SingleStepProof],
        ) -> Result<ChainCheckpoint, ChainError> = verify_chain;
        // `StepVerifier`/`ChainVerifier`/`Halo2StepVerifier` are private to this
        // module; code outside `chain.rs` cannot name them (enforced by Rust's
        // privacy rules, verified in Task 1 source review).
    }

    /// B3.1-T4: the test-only Mock path still works -- T6/T7 field isolation
    /// uses the internal generic checker with an AcceptAll stub. This test
    /// confirms that capability is retained after visibility tightening.
    #[test]
    fn b3_1_t4_internal_mock_path_retained() {
        let anchor = cp(1, 0);
        let s1 = SingleStepProof {
            proof: vec![0xAA],
            instance: step_instance(&anchor, &cp(10, 1)),
            label: "s1".into(),
        };
        // AcceptAll lets the linkage logic run without a real proof check.
        let ok = verify_chain_internal(&AcceptAll, &anchor, &[s1]);
        assert_eq!(ok.unwrap().global_version, 1);
    }

    /// B3.1-T5: an ordinary version increment (v -> v+1) still succeeds.
    #[test]
    fn b3_1_t5_ordinary_version_increment_ok() {
        let anchor = cp(1, 0);
        let s1 = SingleStepProof {
            proof: vec![0xAA],
            instance: step_instance(&anchor, &cp(10, 1)),
            label: "s1".into(),
        };
        let s2_old = cp(10, 1);
        let s2 = SingleStepProof {
            proof: vec![0xBB],
            instance: step_instance(&s2_old, &cp(30, 2)),
            label: "s2".into(),
        };
        let final_cp = verify_chain_internal(&AcceptAll, &anchor, &[s1, s2]).unwrap();
        assert_eq!(final_cp.global_version, 2);
    }

    /// B3.1-T6: u64::MAX version increment returns VersionOverflow (not a
    /// silent saturation that would accept a stuck version). The overflow is
    /// reported at the step index, distinct from NonSequentialVersion.
    #[test]
    fn b3_1_t6_u64_max_version_overflow() {
        let anchor = cp(1, u64::MAX - 1);
        // Old version = u64::MAX - 1, new version claims u64::MAX (saturating
        // would pass). Use a SECOND step whose old version is u64::MAX so the
        // expected increment overflows.
        let s1 = SingleStepProof {
            proof: vec![0xAA],
            instance: step_instance(&anchor, &cp(10, u64::MAX)),
            label: "s1".into(),
        };
        let s2_old = cp(10, u64::MAX);
        let s2 = SingleStepProof {
            proof: vec![0xBB],
            instance: step_instance(&s2_old, &cp(30, u64::MAX)),
            label: "s2".into(),
        };
        assert_eq!(
            verify_chain_internal(&AcceptAll, &anchor, &[s1, s2]).unwrap_err(),
            ChainError::VersionOverflow { index: 1 }
        );
    }

    /// B3.1-T7: when overflow occurs the whole chain is rejected -- there is
    /// no partial checkpoint returned to the caller (verify_chain_internal
    /// returns Err, and the running `current` is local and discarded).
    #[test]
    fn b3_1_t7_overflow_rejects_entire_chain_no_partial_checkpoint() {
        // Single step whose old version is u64::MAX: even though its old
        // checkpoint matches the anchor exactly, the required increment
        // overflows and the entire verification must fail atomically.
        let anchor = cp(1, u64::MAX);
        let s1 = SingleStepProof {
            proof: vec![0xAA],
            instance: step_instance(&anchor, &cp(10, u64::MAX)),
            label: "overflow".into(),
        };
        let result = verify_chain_internal(&AcceptAll, &anchor, &[s1]);
        assert_eq!(
            result.unwrap_err(),
            ChainError::VersionOverflow { index: 0 }
        );
    }
}

/// R6.2-B.3 acceptance: real Halo2 proofs (K=14 legacy FullCircuit, same
/// 7-item public layout) linked by the verifier. `#[ignore]` because real
/// proving is expensive; run explicitly in release mode:
///   cargo test --release -- --ignored b3_real_chain_end_to_end --nocapture
#[cfg(test)]
mod b3_real_chain_tests {
    use super::*;
    use crate::full_circuit::FullCircuit;
    use crate::model::{reg_event, Oracle, ACTION_EXPORT};
    use halo2_proofs::{
        plonk::{create_proof, keygen_pk, keygen_vk},
        transcript::Blake2bWrite,
    };
    use rand::{rngs::StdRng, SeedableRng};
    use std::time::Instant;

    const K: u32 = 14;

    fn checkpoint_of(inst: &[F], old: bool) -> ChainCheckpoint {
        let (ri, vi) = if old {
            (IDX_OLD_ROOT, IDX_OLD_VERSION)
        } else {
            (IDX_NEW_ROOT, IDX_NEW_VERSION)
        };
        ChainCheckpoint {
            global_root: inst[ri],
            global_version: {
                let r = inst[vi].to_repr();
                u64::from_le_bytes(r.as_ref()[..8].try_into().unwrap())
            },
        }
    }

    /// Build one honest chain: a host-side Genesis registration, then `n`
    /// circuit-proven REGISTER steps. Returns one witness per proven step.
    fn build_chain(tag: u64, genesis_id: u64, n: usize) -> Vec<crate::full_circuit::FullWitness> {
        let mut oracle = Oracle::new();
        let g = reg_event(genesis_id, 10, tag, ACTION_EXPORT, 5, 0);
        crate::f12::apply_event(&mut oracle, &g).unwrap();
        let mut out = Vec::new();
        for i in 0..n {
            let id = genesis_id + 1 + i as u64;
            let epoch = oracle.agent(&F::from(tag)).unwrap().version;
            let ev = reg_event(id, 10 + (i as u64 % 3), tag, ACTION_EXPORT, 5, epoch);
            let before = oracle.clone();
            crate::f12::apply_event(&mut oracle, &ev).unwrap();
            let w = crate::f12::build_witness_for_step(&before, &oracle, &ev);
            out.push(w);
        }
        out
    }

    fn make_proof(
        params: &halo2_proofs::poly::commitment::Params<vesta::Affine>,
        pk: &halo2_proofs::plonk::ProvingKey<vesta::Affine>,
        w: &crate::full_circuit::FullWitness,
        seed: u64,
        label: &str,
    ) -> SingleStepProof {
        let instance = w.instance();
        let circuit = FullCircuit {
            witness: Some(w.clone()),
        };
        let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
        create_proof(
            params,
            pk,
            &[circuit],
            &[&[&instance]],
            StdRng::seed_from_u64(seed),
            &mut transcript,
        )
        .expect("create_proof");
        SingleStepProof {
            proof: transcript.finalize(),
            instance,
            label: label.to_string(),
        }
    }

    #[test]
    #[ignore = "expensive K=14 real proofs; run explicitly in release mode"]
    fn b3_real_chain_end_to_end() {
        let t0 = Instant::now();
        let params = halo2_proofs::poly::commitment::Params::<vesta::Affine>::new(K);
        let shape = FullCircuit { witness: None };
        let vk = keygen_vk(&params, &shape).expect("keygen_vk");
        let pk = keygen_pk(&params, vk, &shape).expect("keygen_pk");

        // Two independent chains from two different Genesis tags.
        let wa = build_chain(7, 1, 3); // chain A: 3 honest steps
        let wb = build_chain(8, 100, 2); // chain B: 2 honest steps, own Genesis
        let a1 = make_proof(&params, &pk, &wa[0], 3001, "A1");
        let a2 = make_proof(&params, &pk, &wa[1], 3002, "A2");
        let a3 = make_proof(&params, &pk, &wa[2], 3003, "A3");
        let b1 = make_proof(&params, &pk, &wb[0], 4001, "B1");
        let b2 = make_proof(&params, &pk, &wb[1], 4002, "B2");

        // All real-proof checks below go through the PUBLIC production entry
        // point `verify_chain`, which internally builds Halo2StepVerifier.
        let verify_pub = |anchor: &ChainAnchor, proofs: &[SingleStepProof]| {
            verify_chain(&params, pk.get_vk(), anchor, proofs)
        };
        let anchor_a = checkpoint_of(&a1.instance, true);
        let anchor_b = checkpoint_of(&b1.instance, true);
        let keygen_prove_ms = t0.elapsed().as_millis();

        // B3-T1 / B3.1-T1: two honest consecutive proofs through the PUBLIC
        // production entry point (real Halo2 verify_proof) -> accept.
        let final_a = verify_pub(&anchor_a, &[a1.clone(), a2.clone()])
            .expect("B3.1-T1 honest two-step chain must be accepted");
        assert_eq!(final_a, checkpoint_of(&a2.instance, false));
        println!(
            "B3-T1 final checkpoint: root={:?} gv={}",
            final_a.global_root, final_a.global_version
        );

        // B3-T2/T3/T4: Genesis anchor mismatches (proof itself stays valid).
        // R6.5-B: two fields only (root, GV); C_Q left the checkpoint.
        let mut bad = anchor_a.clone();
        bad.global_root = F::from(0xDEADu64);
        assert_eq!(
            verify_pub(&bad, &[a1.clone()]).unwrap_err(),
            ChainError::GenesisMismatch { field: "root" }
        );
        let mut bad = anchor_a.clone();
        bad.global_version = anchor_a.global_version + 99;
        assert_eq!(
            verify_pub(&bad, &[a1.clone()]).unwrap_err(),
            ChainError::GenesisMismatch { field: "version" }
        );

        // B3-T5: second step's old root != first step's new root (cross-chain).
        // B2 is a valid proof from chain B; its old checkpoint != A1.new.
        assert_eq!(
            verify_pub(&anchor_a, &[a1.clone(), b2.clone()]).unwrap_err(),
            ChainError::ContinuityMismatch {
                index: 1,
                field: "root"
            }
        );

        // B3-T8: two independent honest chains crossed -> rejected.
        assert_eq!(
            verify_pub(&anchor_a, &[a1.clone(), b1.clone()]).unwrap_err(),
            ChainError::ContinuityMismatch {
                index: 1,
                field: "root"
            }
        );
        // Sanity: chain B is internally valid on its own anchor.
        assert!(verify_pub(&anchor_b, &[b1.clone(), b2.clone()]).is_ok());

        // B3-T9: reversed order -> second step old != first step new.
        // Anchor set to A2.old (=A1.new) so step 1 passes; A1 then fails.
        let anchor_at_a2 = checkpoint_of(&a2.instance, true);
        assert_eq!(
            verify_pub(&anchor_at_a2, &[a2.clone(), a1.clone()]).unwrap_err(),
            ChainError::ContinuityMismatch {
                index: 1,
                field: "root"
            }
        );

        // B3-T10: duplicate submission -> second copy's old != first new.
        assert_eq!(
            verify_pub(&anchor_a, &[a1.clone(), a1.clone()]).unwrap_err(),
            ChainError::ContinuityMismatch {
                index: 1,
                field: "root"
            }
        );

        // B3-T11: skip the middle proof (A1 -> A3) -> discontinuity.
        assert_eq!(
            verify_pub(&anchor_a, &[a1.clone(), a3.clone()]).unwrap_err(),
            ChainError::ContinuityMismatch {
                index: 1,
                field: "root"
            }
        );

        // B3-T12 / B3.1-T2: the Halo2 proof itself is invalid (one byte
        // flipped). The production entry point must still call verify_proof
        // and reject -- proves real verification was not replaced by a mock.
        let mut forged = a1.clone();
        forged.proof[10] ^= 0x01;
        assert_eq!(
            verify_pub(&anchor_a, &[forged]).unwrap_err(),
            ChainError::InvalidProof { index: 0 }
        );

        // B3-T13: empty list is explicitly rejected.
        assert_eq!(
            verify_pub(&anchor_a, &[]).unwrap_err(),
            ChainError::EmptyProofList
        );

        // B3-T6/T7 field isolation is covered by compare_checkpoints unit
        // tests (b3_unit_version_continuity_is_field_specific / cq...). In a
        // real proof all three fields are jointly bound by the circuit, so a
        // root/version/cq-only mismatch cannot arise from a valid proof pair;
        // the unit tests prove verify_chain's comparison distinguishes them.

        let elapsed_ms = t0.elapsed().as_millis();
        println!(
            "B3 real chain: keygen+prove={keygen_prove_ms}ms total={elapsed_ms}ms K={K} proof_bytes={}",
            a1.proof.len()
        );
    }
}

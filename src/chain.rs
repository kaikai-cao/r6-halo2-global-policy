//! R6.2-B.3: verifier-enforced chain linkage for single-step proofs.
//!
//! This module is deliberately circuit-agnostic. It consumes 7-item public
//! instances of the shape
//!
//!   [0] R_o   [1] R_n   [2] C_e   [3] v_o   [4] v_n   [5] C_Q,o   [6] C_Q,n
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
//! where a checkpoint is the whole triple `(R, C_Q, version)`.
//!
//! Atomicity: `verify_chain` keeps the running checkpoint in a local variable
//! and returns it only after EVERY step passed. A failure returns `Err` and
//! exposes no partially updated checkpoint to the caller.
//!
//! Scope boundary: this enforces linkage given a trusted anchor. It does NOT
//! prevent replay of an already-accepted OLD chain (anti-rollback), does NOT
//! coordinate multiple verifiers, and provides NO consensus/finality.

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

/// A verifier-side state checkpoint. The three fields are checked as a unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainCheckpoint {
    pub global_root: F,
    pub aggregate_commitment: F,
    pub version: u64,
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
/// caller can tell root / C_Q / version mismatches apart.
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
}

/// Minimal abstraction over "verify one Halo2 proof against one instance".
/// The production implementation is `Halo2StepVerifier`; tests may inject
/// their own implementation, but EVERY implementation must perform a real
/// proof check -- `verify_chain` never skips this call.
pub trait StepVerifier {
    fn verify(&self, proof: &[u8], instance: &[F]) -> Result<(), ()>;
}

/// Production verifier backed by the real Halo2 `verify_proof`.
pub struct Halo2StepVerifier<'a> {
    params: &'a Params<vesta::Affine>,
    vk: &'a VerifyingKey<vesta::Affine>,
}

impl<'a> Halo2StepVerifier<'a> {
    pub fn new(params: &'a Params<vesta::Affine>, vk: &'a VerifyingKey<vesta::Affine>) -> Self {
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
fn checkpoint_from_instance(
    instance: &[F],
    old: bool,
    index: usize,
) -> Result<ChainCheckpoint, ChainError> {
    let (ri, vi, ci, side) = if old {
        (IDX_OLD_ROOT, IDX_OLD_VERSION, IDX_OLD_CQ, "old")
    } else {
        (IDX_NEW_ROOT, IDX_NEW_VERSION, IDX_NEW_CQ, "new")
    };
    let version =
        field_to_u64(&instance[vi]).ok_or(ChainError::NonCanonicalVersion { index, side })?;
    Ok(ChainCheckpoint {
        global_root: instance[ri],
        aggregate_commitment: instance[ci],
        version,
    })
}

/// Compare two checkpoints as a whole, returning the first mismatching field.
pub fn compare_checkpoints(
    expected: &ChainCheckpoint,
    actual: &ChainCheckpoint,
) -> Option<&'static str> {
    if expected.global_root != actual.global_root {
        Some("root")
    } else if expected.aggregate_commitment != actual.aggregate_commitment {
        Some("c_q")
    } else if expected.version != actual.version {
        Some("version")
    } else {
        None
    }
}

/// The verifier-side chain checker.
pub struct ChainVerifier<'a, V: StepVerifier> {
    verifier: &'a V,
}

impl<'a, V: StepVerifier> ChainVerifier<'a, V> {
    pub fn new(verifier: &'a V) -> Self {
        Self { verifier }
    }

    /// Verify a whole chain from `anchor`. On success return the final
    /// checkpoint; on ANY failure return `Err` and expose no partial state.
    pub fn verify_chain(
        &self,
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
            self.verifier
                .verify(&step.proof, &step.instance)
                .map_err(|_| ChainError::InvalidProof { index: i })?;
            // 3. old checkpoint from this proof's instance
            let old = checkpoint_from_instance(&step.instance, true, i)?;
            // 4. Genesis anchor (first) or continuity (later) -- whole triple
            if i == 0 {
                if let Some(field) = compare_checkpoints(&current, &old) {
                    return Err(ChainError::GenesisMismatch { field });
                }
            } else if let Some(field) = compare_checkpoints(&current, &old) {
                return Err(ChainError::ContinuityMismatch { index: i, field });
            }
            // 5. new checkpoint legality: version advances by exactly one.
            let new = checkpoint_from_instance(&step.instance, false, i)?;
            if new.version != old.version.saturating_add(1) {
                return Err(ChainError::NonSequentialVersion { index: i });
            }
            // 6. commit locally ONLY after all checks above passed.
            current = new;
        }
        Ok(current)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ff::Field;

    fn cp(root: u64, cq: u64, version: u64) -> ChainCheckpoint {
        ChainCheckpoint {
            global_root: F::from(root),
            aggregate_commitment: F::from(cq),
            version,
        }
    }

    #[test]
    fn b3_unit_compare_checkpoints_is_field_specific() {
        let a = cp(1, 2, 3);
        assert_eq!(compare_checkpoints(&a, &cp(9, 2, 3)), Some("root"));
        assert_eq!(compare_checkpoints(&a, &cp(1, 9, 3)), Some("c_q"));
        assert_eq!(compare_checkpoints(&a, &cp(1, 2, 9)), Some("version"));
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
        // when root and C_Q match (real proofs bind all three jointly, so this
        // isolates the version link the verifier enforces).
        let prev = cp(100, 200, 5);
        assert_eq!(
            compare_checkpoints(&prev, &cp(100, 200, 6)),
            Some("version")
        );
        assert_eq!(compare_checkpoints(&prev, &cp(100, 200, 5)), None);
    }

    #[test]
    fn b3_unit_cq_continuity_is_field_specific() {
        let prev = cp(100, 200, 5);
        assert_eq!(compare_checkpoints(&prev, &cp(100, 999, 5)), Some("c_q"));
    }

    #[test]
    fn b3_unit_empty_and_malformed_are_rejected() {
        struct NeverVerify;
        impl StepVerifier for NeverVerify {
            fn verify(&self, _p: &[u8], _i: &[F]) -> Result<(), ()> {
                Ok(())
            }
        }
        let v = ChainVerifier::new(&NeverVerify);
        assert_eq!(
            v.verify_chain(&cp(1, 2, 0), &[]).unwrap_err(),
            ChainError::EmptyProofList
        );
        let bad = SingleStepProof {
            proof: vec![],
            instance: vec![F::ONE],
            label: "short".to_string(),
        };
        assert_eq!(
            v.verify_chain(&cp(1, 2, 0), &[bad]).unwrap_err(),
            ChainError::MalformedInstance { index: 0, len: 1 }
        );
    }

    /// Build a well-formed 7-item instance from an old/new checkpoint pair.
    /// `event_digest` is a public placeholder; it is not used by chain logic.
    fn step_instance(old: &ChainCheckpoint, new: &ChainCheckpoint) -> Vec<F> {
        vec![
            old.global_root,
            new.global_root,
            F::from(999u64),
            F::from(old.version),
            F::from(new.version),
            old.aggregate_commitment,
            new.aggregate_commitment,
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
        let v = ChainVerifier::new(&AcceptAll);
        let anchor = cp(1, 2, 0);
        let first_new = cp(10, 20, 1);
        let s1 = SingleStepProof {
            proof: vec![0xAA],
            instance: step_instance(&anchor, &first_new),
            label: "s1".into(),
        };
        // Second step: root and C_Q match first_new, but old version is 99.
        let s2_old = cp(10, 20, 99);
        let s2_new = cp(30, 40, 100);
        let s2 = SingleStepProof {
            proof: vec![0xBB],
            instance: step_instance(&s2_old, &s2_new),
            label: "s2".into(),
        };
        assert_eq!(
            v.verify_chain(&anchor, &[s1, s2]).unwrap_err(),
            ChainError::ContinuityMismatch {
                index: 1,
                field: "version"
            }
        );
    }

    #[test]
    fn b3_t7_cq_only_break_rejected_by_verify_chain() {
        let v = ChainVerifier::new(&AcceptAll);
        let anchor = cp(1, 2, 0);
        let first_new = cp(10, 20, 1);
        let s1 = SingleStepProof {
            proof: vec![0xAA],
            instance: step_instance(&anchor, &first_new),
            label: "s1".into(),
        };
        // Second step: root and version match first_new, but old C_Q is 999.
        let s2_old = cp(10, 999, 1);
        let s2_new = cp(30, 1000, 2);
        let s2 = SingleStepProof {
            proof: vec![0xBB],
            instance: step_instance(&s2_old, &s2_new),
            label: "s2".into(),
        };
        assert_eq!(
            v.verify_chain(&anchor, &[s1, s2]).unwrap_err(),
            ChainError::ContinuityMismatch {
                index: 1,
                field: "c_q"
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
        let v = ChainVerifier::new(&AlwaysFail);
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
            v.verify_chain(&cp(1, 6, 4), &[step]).unwrap_err(),
            ChainError::InvalidProof { index: 0 }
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
        let (ri, vi, ci) = if old {
            (IDX_OLD_ROOT, IDX_OLD_VERSION, IDX_OLD_CQ)
        } else {
            (IDX_NEW_ROOT, IDX_NEW_VERSION, IDX_NEW_CQ)
        };
        ChainCheckpoint {
            global_root: inst[ri],
            aggregate_commitment: inst[ci],
            version: {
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
        crate::f12::apply_event(&mut oracle, &g);
        let mut out = Vec::new();
        for i in 0..n {
            let id = genesis_id + 1 + i as u64;
            let epoch = oracle.agent(&F::from(tag)).unwrap().version;
            let ev = reg_event(id, 10 + (i as u64 % 3), tag, ACTION_EXPORT, 5, epoch);
            let before = oracle.clone();
            crate::f12::apply_event(&mut oracle, &ev);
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

        let verifier = Halo2StepVerifier::new(&params, pk.get_vk());
        let cv = ChainVerifier::new(&verifier);
        let anchor_a = checkpoint_of(&a1.instance, true);
        let anchor_b = checkpoint_of(&b1.instance, true);
        let keygen_prove_ms = t0.elapsed().as_millis();

        // B3-T1: two honest consecutive proofs -> accept.
        let final_a = cv
            .verify_chain(&anchor_a, &[a1.clone(), a2.clone()])
            .expect("B3-T1 honest two-step chain must be accepted");
        assert_eq!(final_a, checkpoint_of(&a2.instance, false));
        println!(
            "B3-T1 final checkpoint: root={:?} cq={:?} version={}",
            final_a.global_root, final_a.aggregate_commitment, final_a.version
        );

        // B3-T2/T3/T4: Genesis anchor mismatches (proof itself stays valid).
        let mut bad = anchor_a.clone();
        bad.global_root = F::from(0xDEADu64);
        assert_eq!(
            cv.verify_chain(&bad, &[a1.clone()]).unwrap_err(),
            ChainError::GenesisMismatch { field: "root" }
        );
        let mut bad = anchor_a.clone();
        bad.aggregate_commitment = F::from(0xBEEFu64);
        assert_eq!(
            cv.verify_chain(&bad, &[a1.clone()]).unwrap_err(),
            ChainError::GenesisMismatch { field: "c_q" }
        );
        let mut bad = anchor_a.clone();
        bad.version = anchor_a.version + 99;
        assert_eq!(
            cv.verify_chain(&bad, &[a1.clone()]).unwrap_err(),
            ChainError::GenesisMismatch { field: "version" }
        );

        // B3-T5: second step's old root != first step's new root (cross-chain).
        // B2 is a valid proof from chain B; its old checkpoint != A1.new.
        assert_eq!(
            cv.verify_chain(&anchor_a, &[a1.clone(), b2.clone()])
                .unwrap_err(),
            ChainError::ContinuityMismatch {
                index: 1,
                field: "root"
            }
        );

        // B3-T8: two independent honest chains crossed -> rejected.
        assert_eq!(
            cv.verify_chain(&anchor_a, &[a1.clone(), b1.clone()])
                .unwrap_err(),
            ChainError::ContinuityMismatch {
                index: 1,
                field: "root"
            }
        );
        // Sanity: chain B is internally valid on its own anchor.
        assert!(cv
            .verify_chain(&anchor_b, &[b1.clone(), b2.clone()])
            .is_ok());

        // B3-T9: reversed order -> second step old != first step new.
        // Anchor set to A2.old (=A1.new) so step 1 passes; A1 then fails.
        let anchor_at_a2 = checkpoint_of(&a2.instance, true);
        assert_eq!(
            cv.verify_chain(&anchor_at_a2, &[a2.clone(), a1.clone()])
                .unwrap_err(),
            ChainError::ContinuityMismatch {
                index: 1,
                field: "root"
            }
        );

        // B3-T10: duplicate submission -> second copy's old != first new.
        assert_eq!(
            cv.verify_chain(&anchor_a, &[a1.clone(), a1.clone()])
                .unwrap_err(),
            ChainError::ContinuityMismatch {
                index: 1,
                field: "root"
            }
        );

        // B3-T11: skip the middle proof (A1 -> A3) -> discontinuity.
        assert_eq!(
            cv.verify_chain(&anchor_a, &[a1.clone(), a3.clone()])
                .unwrap_err(),
            ChainError::ContinuityMismatch {
                index: 1,
                field: "root"
            }
        );

        // B3-T12: the Halo2 proof itself is invalid (one byte flipped).
        let mut forged = a1.clone();
        forged.proof[10] ^= 0x01;
        assert_eq!(
            cv.verify_chain(&anchor_a, &[forged]).unwrap_err(),
            ChainError::InvalidProof { index: 0 }
        );

        // B3-T13: empty list is explicitly rejected.
        assert_eq!(
            cv.verify_chain(&anchor_a, &[]).unwrap_err(),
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

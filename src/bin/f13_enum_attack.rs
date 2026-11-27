//! F1.3 Attack A: recover the hidden aggregate tuple from the public C_Q by
//! low-entropy enumeration. This binary does NOT touch the circuit; it only
//! uses values that are public in the proof instance:
//!   C_Q, version, and the fixed domain-separation constant d_aggregate().
//!
//! Current construction: C_Q = H(D_Q, c_E, c_D, c_R, B, version).
//! The verifier sees C_Q and version, so anyone can enumerate the small tuple
//! (c_E, c_D, c_R, B) and find the unique preimage. No Poseidon collision and
//! no Halo2 proof break is needed: the hash is simply evaluated on candidate
//! inputs, exactly as an honest prover would.

use std::time::Instant;

use pasta_curves::pallas::Base as F;

use r6f_halo2_state_transition::field::{d_aggregate, field_to_hex, poseidon};
use r6f_halo2_state_transition::model::{reg_event, Oracle, ACTION_EXPORT};

fn main() {
    // A real, honestly generated single-agent state (version = 1 after one REGISTER).
    let mut oracle = Oracle::new();
    let event = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
    oracle.register(&event, event.digest()).unwrap();
    let tag = F::from(7u64);
    let state = oracle.agent(&tag).unwrap();

    let c_q_public = oracle.commitment_of(tag);
    let version_public = state.version;
    let truth = oracle.recompute_aggregate(&tag);

    println!("=== F1.3 ENUMERATION ATTACK ON AGGREGATE COMMITMENT ===");
    println!("construction: C_Q = H(D_Q, c_E, c_D, c_R, B, version)");
    println!("public inputs used: C_Q, version, D_Q (fixed domain constant)");
    println!("C_Q (public)  = 0x{}", field_to_hex(&c_q_public));
    println!("version (public) = {}", version_public);
    println!(
        "ground-truth aggregate (private, for cross-check only): c_E={} c_D={} c_R={} B={}",
        truth.c_e, truth.c_d, truth.c_r, truth.b
    );

    let d_q = d_aggregate();
    let v = F::from(version_public);

    // Full naive enumeration: 17^3 * 101 = 496,213 candidates.
    let t0 = Instant::now();
    let mut attempts = 0u64;
    let mut recovered: Option<(u64, u64, u64, u64)> = None;
    'search: for c_e in 0..=16u64 {
        for c_d in 0..=16u64 {
            for c_r in 0..=16u64 {
                for b in 0..=100u64 {
                    attempts += 1;
                    let h = poseidon::<6>([
                        d_q,
                        F::from(c_e),
                        F::from(c_d),
                        F::from(c_r),
                        F::from(b),
                        v,
                    ]);
                    if h == c_q_public {
                        recovered = Some((c_e, c_d, c_r, b));
                        break 'search;
                    }
                }
            }
        }
    }
    let elapsed_ms = t0.elapsed().as_millis();

    match recovered {
        Some((c_e, c_d, c_r, b)) => {
            println!(
                "RECOVERED aggregate: c_E={} c_D={} c_R={} B={}",
                c_e, c_d, c_r, b
            );
            assert_eq!(
                (c_e, c_d, c_r, b),
                (truth.c_e, truth.c_d, truth.c_r, truth.b),
                "recovered tuple must equal the real aggregate"
            );
            println!("cross-check: recovered == real aggregate: YES");
        }
        None => panic!("enumeration failed to recover C_Q; attack did not reproduce"),
    }
    println!("enumeration attempts = {}", attempts);
    println!("enumeration upper bound = 17^3 * 101 = 496213");
    println!("elapsed_ms = {}", elapsed_ms);

    // Policy-pruned enumeration: c_E * c_D = 0 shrinks the space to
    // (16+16+1) * 17 * 101 = 56,661 candidates.
    let t1 = Instant::now();
    let mut attempts_pruned = 0u64;
    let mut recovered_pruned: Option<(u64, u64, u64, u64)> = None;
    'pruned: for c_e in 0..=16u64 {
        for c_d in 0..=16u64 {
            if c_e != 0 && c_d != 0 {
                continue; // policy Phi: EXPORT and DELETE are mutually exclusive
            }
            for c_r in 0..=16u64 {
                for b in 0..=100u64 {
                    attempts_pruned += 1;
                    let h = poseidon::<6>([
                        d_q,
                        F::from(c_e),
                        F::from(c_d),
                        F::from(c_r),
                        F::from(b),
                        v,
                    ]);
                    if h == c_q_public {
                        recovered_pruned = Some((c_e, c_d, c_r, b));
                        break 'pruned;
                    }
                }
            }
        }
    }
    let elapsed_pruned_ms = t1.elapsed().as_millis();
    println!(
        "policy-pruned attempts = {} (bound 33 * 17 * 101 = 56661)",
        attempts_pruned
    );
    println!("policy-pruned elapsed_ms = {}", elapsed_pruned_ms);
    assert!(
        recovered_pruned.is_some(),
        "pruned enumeration must also succeed"
    );

    println!("VERDICT: aggregate values are NOT hidden under the current construction.");
    println!("This attack requires NO Poseidon collision and NO Halo2 proof break.");
    println!("It only evaluates the public hash on candidate inputs using public C_Q/version.");
    println!("=== END ===");
}

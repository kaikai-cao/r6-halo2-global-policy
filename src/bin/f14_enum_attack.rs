//! F1.4: re-run the F1.3 enumeration attack against the randomized C_Q.
//!
//! The public information is unchanged: C_Q and version are still public
//! instance elements, and D_Q is a fixed public constant. The old attack
//! assumes C_Q = H(D_Q, c_E, c_D, c_R, B, version). After the fix that
//! assumption is false; this binary checks that the same enumeration no
//! longer recovers the aggregate tuple, while the persisted secret blinding
//! still opens the commitment correctly.

use std::time::Instant;

use pasta_curves::pallas::Base as F;

use r6f_halo2_state_transition::f12::{apply_event, build_witness_for_step};
use r6f_halo2_state_transition::field::{d_aggregate, field_to_hex, poseidon};
use r6f_halo2_state_transition::model::{reg_event, Oracle, ACTION_EXPORT};

fn main() {
    let mut oracle = Oracle::new();
    let genesis = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
    oracle.register(&genesis, genesis.digest()).unwrap();
    let tag = F::from(7u64);
    let state = oracle.agent(&tag).unwrap().clone();
    let c_q_public = oracle.commitment_of(tag);
    let version_public = state.version;
    let truth = oracle.recompute_aggregate(&tag);

    // Confirm the attack still has exactly the public inputs it had in F1.3.
    let before = oracle.clone();
    let next = reg_event(2, 11, 7, ACTION_EXPORT, 10, 1);
    apply_event(&mut oracle, &next).unwrap();
    let witness = build_witness_for_step(&before, &oracle, &next);
    let instance = witness.instance();
    assert_eq!(instance.len(), 7);
    assert_eq!(instance[3], F::from(version_public), "version still public");
    assert_eq!(instance[5], c_q_public, "C_Q_old still public");

    println!("=== F1.4 ENUMERATION ATTACK RETEST (RANDOMIZED C_Q) ===");
    println!("construction now: C_Q = H(D_Q, c_E, c_D, c_R, B, rho_Q)");
    println!("public inputs still available: C_Q (instance[5]), version (instance[3]), D_Q");
    println!("C_Q (public)  = 0x{}", field_to_hex(&c_q_public));
    println!("version (public) = {}", version_public);
    println!(
        "real aggregate (private): c_E={} c_D={} c_R={} B={}",
        truth.c_e, truth.c_d, truth.c_r, truth.b
    );
    println!(
        "correct blinding opens C_Q: {}",
        state.aggregate.commitment(state.aggregate_blinding) == c_q_public
    );

    // Old attack: enumerate the aggregate tuple with version as the blinding.
    let d_q = d_aggregate();
    let v = F::from(version_public);
    let upper = 17u64 * 17 * 17 * 101;
    let t0 = Instant::now();
    let mut attempts = 0u64;
    let mut recovered = None;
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
    println!("candidate space = 17^3 * 101 = {}", upper);
    println!("attempts = {}", attempts);
    println!("elapsed_ms = {}", elapsed_ms);
    match recovered {
        Some(t) => panic!(
            "old enumeration unexpectedly recovered {:?}; randomization failed",
            t
        ),
        None => println!("RECOVERY FAILED (expected): no candidate matches public C_Q"),
    }
    println!("rho_Q is a 254-bit secret field element; enumeration over rho_Q is infeasible.");
    println!("VERDICT: F1.3 attack no longer works; aggregate values are not recoverable by version enumeration.");
    println!("=== END ===");
}

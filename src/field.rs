//! Domain tags and off-circuit Poseidon helpers over pallas::Base.
//!
//! Domain separation is by distinct field elements derived from fixed ASCII
//! labels via BLAKE2b-256 (first 16 bytes, big-endian u128, reduced mod p).
//! The same helper is used off-circuit and (as constants) inside the circuit.

use blake2b_simd::Params as Blake2bParams;
use ff::PrimeField;
use halo2_poseidon::{ConstantLength, Hash, P128Pow5T3};
use pasta_curves::pallas::Base as F;

pub fn label_to_field(label: &str) -> F {
    let digest = Blake2bParams::new()
        .hash_length(32)
        .personal(b"R6F-field-v1")
        .hash(label.as_bytes());
    let bytes = digest.as_bytes();
    let mut value = 0u128;
    for byte in &bytes[..16] {
        value = (value << 8) | u128::from(*byte);
    }
    F::from_u128(value)
}

/// Off-circuit Poseidon, identical parameters to the in-circuit Pow5Chip.
pub fn poseidon<const L: usize>(inputs: [F; L]) -> F {
    Hash::<F, P128Pow5T3, ConstantLength<L>, 3, 2>::init().hash(inputs)
}

pub fn field_to_hex(value: &F) -> String {
    let repr = value.to_repr();
    repr.as_ref().iter().map(|b| format!("{:02x}", b)).collect()
}

// Domain tags used across the model, SMT and circuit.
pub fn d_record() -> F {
    label_to_field("R6F-D-RECORD-v1")
}
pub fn d_aggregate() -> F {
    label_to_field("R6F-D-AGG-v1")
}
pub fn d_node() -> F {
    label_to_field("R6F-D-NODE-v1")
}
pub fn d_event() -> F {
    label_to_field("R6F-D-EVENT-v1")
}
/// R6.3-D: domain tag for aggregate-authenticated SMT internal nodes.
/// Distinct from `d_node()` so the frozen hash-only trees are unaffected.
pub fn d_aasmt_node() -> F {
    label_to_field("R6F-D-AASMTNODE-v1")
}

/// R6.5-B: domain tag for the v2 Agent leaf. Distinct from the legacy
/// `R6F-D-AGENTLEAF-v1` tag in `smt::agent_leaf_tag()` so the v1 leaf cannot be
/// reused as a v2 leaf. The v2 leaf additionally binds the Agent's local
/// version: `AgentLeaf = Poseidon<4>(D_AGENT_V2, R_AASMT, C_Q, v_A)`.
pub fn d_agent_v2() -> F {
    label_to_field("R6F-D-AGENTLEAF-V2")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn domain_tags_are_distinct() {
        let tags = [
            d_record(),
            d_aggregate(),
            d_node(),
            d_event(),
            d_aasmt_node(),
            d_agent_v2(),
        ];
        for i in 0..tags.len() {
            for j in (i + 1)..tags.len() {
                assert_ne!(tags[i], tags[j]);
            }
        }
    }
}

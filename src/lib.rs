//! R6-F1: single-step Halo2 authorization state-transition prototype.
//!
//! Scope (frozen): prove that, given a certified old state, one REGISTER/REVOKE
//! event updates the two-level SMT and the hidden aggregate consistently, while
//! binding the certified event digest, old/new roots and version. No recursion;
//! issuer signatures are verified outside the circuit by the Registry.

pub mod aasmt;
pub mod aasmt_circuit;
pub mod agg_circuit;
pub mod chain;
pub mod f12;
pub mod field;
pub mod full_circuit;
pub mod full_key_circuit;
pub mod model;
pub mod path_circuit;
pub mod smt;
pub mod state;
pub mod transition_circuit;

#[cfg(test)]
pub mod stage_a;

//! Stage B: pure-Rust reference state machine (off-circuit Oracle).
//!
//! This module is deliberately independent of the Halo2 circuit. It defines the
//! frozen data model, event digest binding, incremental aggregate transitions
//! and the policy Phi. The circuit in later stages must match these semantics.
//!
//! Trust boundary: Registry verifies issuer signatures off-circuit and supplies
//! a certified event digest C_event. Here we only check that the event fields
//! recompute to the supplied digest; we never claim in-circuit signature checks.

use std::collections::HashMap;
use std::fmt;

use ff::Field;
use pasta_curves::pallas::Base as F;
use rand::rngs::SysRng;

use crate::field::{d_aggregate, d_event, d_record, field_to_hex, poseidon};

pub const ACTION_EXPORT: u64 = 1;
pub const ACTION_DELETE: u64 = 2;
pub const STATUS_ACTIVE: u64 = 1;
pub const STATUS_REVOKED: u64 = 2;
pub const BUDGET_MAX: u64 = 100;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GrantRecord {
    pub id: F,
    pub issuer: F,
    pub tag: F,
    pub action: u64,
    pub budget: u64,
    pub epoch: u64,
    pub status: u64,
}

impl GrantRecord {
    /// H(D_g, id, issuer, tag, action, budget, epoch, status).
    pub fn commitment(&self) -> F {
        poseidon::<8>([
            d_record(),
            self.id,
            self.issuer,
            self.tag,
            F::from(self.action),
            F::from(self.budget),
            F::from(self.epoch),
            F::from(self.status),
        ])
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Aggregate {
    pub c_e: u64, // ACTIVE EXPORT count
    pub c_d: u64, // ACTIVE DELETE count
    pub c_r: u64, // REVOKED (tombstone) count
    pub b: u64,   // ACTIVE budget sum
}

impl Aggregate {
    /// C_Q = Poseidon(D_Q, c_E, c_D, c_R, B, r_Q).
    pub fn commitment(&self, r_q: F) -> F {
        poseidon::<6>([
            d_aggregate(),
            F::from(self.c_e),
            F::from(self.c_d),
            F::from(self.c_r),
            F::from(self.b),
            r_q,
        ])
    }

    /// Frozen policy Phi = (n_E = 0 or n_D = 0) and B <= 100.
    pub fn policy_holds(&self) -> bool {
        (self.c_e == 0 || self.c_d == 0) && self.b <= BUDGET_MAX
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EventKind {
    Register,
    Revoke,
}

impl EventKind {
    fn field(self) -> F {
        match self {
            EventKind::Register => F::ONE,
            EventKind::Revoke => F::from(2u64),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegistryEvent {
    pub kind: EventKind,
    pub id: F,
    pub issuer: F,
    pub tag: F,
    pub action: u64,
    pub budget: u64,
    /// epoch of the event; == version of the state it applies to.
    pub epoch: u64,
}

impl RegistryEvent {
    /// C_event = H(D_e, Encode(e)) recomputed by the circuit from private inputs.
    pub fn digest(&self) -> F {
        poseidon::<8>([
            d_event(),
            self.kind.field(),
            self.id,
            self.issuer,
            self.tag,
            F::from(self.action),
            F::from(self.budget),
            F::from(self.epoch),
        ])
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct AgentState {
    pub tag: F,
    pub records: Vec<GrantRecord>,
    pub aggregate: Aggregate,
    pub version: u64,
    /// Secret blinding for the aggregate commitment. Persisted as part of the
    /// state; never public and never re-sampled during rebuild.
    ///
    /// F1.4.1: deliberately NOT printed by `Debug`. Deriving `Debug` here would
    /// leak this secret through any `println!("{:?}", state)` or nested log.
    pub aggregate_blinding: F,
}

/// Marker emitted in place of any redacted secret field. Tests assert on this
/// exact token so redaction is provable without relying on random values.
pub const REDACTED: &str = "<redacted>";

impl fmt::Debug for AgentState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Print only non-secret fields. `aggregate_blinding` is intentionally
        // omitted; its value must never appear in any Debug rendering.
        f.debug_struct("AgentState")
            .field("tag", &field_to_hex(&self.tag))
            .field("version", &self.version)
            .field("aggregate", &self.aggregate)
            .field("records", &self.records.len())
            .field("aggregate_blinding", &REDACTED)
            .finish()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelError {
    pub reason: String,
}

impl ModelError {
    fn new(reason: &str) -> Self {
        Self {
            reason: reason.to_string(),
        }
    }
}

/// Pure-Rust Oracle: owns all agents' states keyed by tag field hex.
#[derive(Clone, Default)]
pub struct Oracle {
    pub agents: HashMap<String, AgentState>,
}

impl fmt::Debug for Oracle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // F1.4.1: do not derive Debug. A derived impl would recurse into each
        // AgentState; although AgentState's own Debug is now redacted, we also
        // avoid dumping full record vectors here. Only list the non-secret tag
        // keys together with each state's (already redacted) Debug summary.
        let mut keys: Vec<&String> = self.agents.keys().collect();
        keys.sort();
        f.debug_struct("Oracle")
            .field("agent_count", &self.agents.len())
            .field("agent_tags", &keys)
            .field("agents", &self.agents)
            .finish()
    }
}

impl Oracle {
    pub fn new() -> Self {
        Self::default()
    }

    /// Fresh cryptographically secure aggregate blinding. Production path must
    /// use an OS CSPRNG; deterministic tests may override state fields directly.
    fn fresh_blinding() -> F {
        F::try_random(&mut SysRng).expect("OS CSPRNG must provide randomness")
    }

    fn key(tag: &F) -> String {
        field_to_hex(tag)
    }

    pub fn agent(&self, tag: &F) -> Option<&AgentState> {
        self.agents.get(&Self::key(tag))
    }

    /// Apply a REGISTER event certified by Registry (digest supplied externally).
    pub fn register(
        &mut self,
        event: &RegistryEvent,
        certified_digest: F,
    ) -> Result<F, ModelError> {
        if event.kind != EventKind::Register {
            return Err(ModelError::new("EVENT_KIND"));
        }
        if event.digest() != certified_digest {
            return Err(ModelError::new("EVENT_DIGEST_MISMATCH"));
        }
        if event.budget > BUDGET_MAX {
            return Err(ModelError::new("BUDGET_OUT_OF_RANGE"));
        }
        if event.action != ACTION_EXPORT && event.action != ACTION_DELETE {
            return Err(ModelError::new("INVALID_ACTION"));
        }

        let key = Self::key(&event.tag);
        let state = self.agents.entry(key).or_insert_with(|| AgentState {
            tag: event.tag,
            records: Vec::new(),
            aggregate: Aggregate::default(),
            version: 0,
            aggregate_blinding: Self::fresh_blinding(),
        });

        if state.version != event.epoch {
            return Err(ModelError::new("VERSION_MISMATCH"));
        }
        if state
            .records
            .iter()
            .any(|r| r.id == event.id && r.tag == event.tag)
        {
            return Err(ModelError::new("DUPLICATE_GRANT_ID"));
        }

        // Accepted transition: post-state gets a fresh independent blinding.
        let new_blinding = Self::fresh_blinding();
        let mut agg = state.aggregate;
        if event.action == ACTION_EXPORT {
            agg.c_e = agg
                .c_e
                .checked_add(1)
                .ok_or_else(|| ModelError::new("OVERFLOW"))?;
        } else {
            agg.c_d = agg
                .c_d
                .checked_add(1)
                .ok_or_else(|| ModelError::new("OVERFLOW"))?;
        }
        agg.b = agg
            .b
            .checked_add(event.budget)
            .ok_or_else(|| ModelError::new("OVERFLOW"))?;
        if !agg.policy_holds() {
            return Err(ModelError::new("POLICY_VIOLATION"));
        }

        state.records.push(GrantRecord {
            id: event.id,
            issuer: event.issuer,
            tag: event.tag,
            action: event.action,
            budget: event.budget,
            epoch: state.version + 1,
            status: STATUS_ACTIVE,
        });
        state.aggregate = agg;
        state.version += 1;
        state.aggregate_blinding = new_blinding;
        Ok(self.commitment_of(event.tag))
    }

    /// Apply a REVOKE event; `expected_old_leaf` binds the exact old record.
    pub fn revoke(
        &mut self,
        event: &RegistryEvent,
        certified_digest: F,
        expected_old_leaf: F,
    ) -> Result<F, ModelError> {
        if event.kind != EventKind::Revoke {
            return Err(ModelError::new("EVENT_KIND"));
        }
        if event.digest() != certified_digest {
            return Err(ModelError::new("EVENT_DIGEST_MISMATCH"));
        }
        if event.budget > BUDGET_MAX {
            return Err(ModelError::new("BUDGET_OUT_OF_RANGE"));
        }

        let key = Self::key(&event.tag);
        let state = self
            .agents
            .get_mut(&key)
            .ok_or_else(|| ModelError::new("AGENT_NOT_FOUND"))?;
        if state.version != event.epoch {
            return Err(ModelError::new("VERSION_MISMATCH"));
        }

        let pos = state
            .records
            .iter()
            .position(|r| r.id == event.id && r.tag == event.tag)
            .ok_or_else(|| ModelError::new("GRANT_NOT_FOUND"))?;
        let old = state.records[pos].clone();
        if old.status != STATUS_ACTIVE {
            return Err(ModelError::new("ALREADY_REVOKED"));
        }
        if old.commitment() != expected_old_leaf {
            return Err(ModelError::new("OLD_LEAF_MISMATCH"));
        }
        // Revoke fields must equal the stored record: no caller-supplied budget/action drift.
        if old.issuer != event.issuer || old.action != event.action || old.budget != event.budget {
            return Err(ModelError::new("EVENT_RECORD_MISMATCH"));
        }

        // Accepted transition: post-state gets a fresh independent blinding.
        let new_blinding = Self::fresh_blinding();
        let mut agg = state.aggregate;
        if old.action == ACTION_EXPORT {
            agg.c_e = agg
                .c_e
                .checked_sub(1)
                .ok_or_else(|| ModelError::new("UNDERFLOW"))?;
        } else {
            agg.c_d = agg
                .c_d
                .checked_sub(1)
                .ok_or_else(|| ModelError::new("UNDERFLOW"))?;
        }
        agg.b = agg
            .b
            .checked_sub(old.budget)
            .ok_or_else(|| ModelError::new("UNDERFLOW"))?;
        agg.c_r = agg
            .c_r
            .checked_add(1)
            .ok_or_else(|| ModelError::new("OVERFLOW"))?;
        if !agg.policy_holds() {
            return Err(ModelError::new("POLICY_VIOLATION"));
        }

        state.records[pos] = GrantRecord {
            epoch: state.version + 1,
            status: STATUS_REVOKED,
            ..old
        };
        state.aggregate = agg;
        state.version += 1;
        state.aggregate_blinding = new_blinding;
        Ok(self.commitment_of(event.tag))
    }

    /// Aggregate commitment C_Q with the state's persisted secret blinding.
    /// `version` is a separate public field and is never used as r_Q.
    pub fn commitment_of(&self, tag: F) -> F {
        let state = self.agent(&tag).expect("agent exists");
        state.aggregate.commitment(state.aggregate_blinding)
    }

    pub fn active_records(&self, tag: &F) -> Vec<GrantRecord> {
        self.agent(tag)
            .map(|s| {
                s.records
                    .iter()
                    .filter(|r| r.status == STATUS_ACTIVE)
                    .cloned()
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Independent full recomputation of the aggregate (Oracle cross-check).
    pub fn recompute_aggregate(&self, tag: &F) -> Aggregate {
        let mut agg = Aggregate::default();
        for r in self.active_records(tag) {
            if r.action == ACTION_EXPORT {
                agg.c_e += 1;
            } else if r.action == ACTION_DELETE {
                agg.c_d += 1;
            }
            agg.b += r.budget;
            agg.c_r += 1; // placeholder: not used, overwritten below
        }
        agg.c_r = self
            .agent(tag)
            .map(|s| {
                s.records
                    .iter()
                    .filter(|r| r.status == STATUS_REVOKED)
                    .count() as u64
            })
            .unwrap_or(0);
        agg
    }
}

pub fn reg_event(
    id: u64,
    issuer: u64,
    tag: u64,
    action: u64,
    budget: u64,
    epoch: u64,
) -> RegistryEvent {
    RegistryEvent {
        kind: EventKind::Register,
        id: F::from(id),
        issuer: F::from(issuer),
        tag: F::from(tag),
        action,
        budget,
        epoch,
    }
}

pub fn revoke_event(
    id: u64,
    issuer: u64,
    tag: u64,
    action: u64,
    budget: u64,
    epoch: u64,
) -> RegistryEvent {
    RegistryEvent {
        kind: EventKind::Revoke,
        ..reg_event(id, issuer, tag, action, budget, epoch)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn apply_register(o: &mut Oracle, e: &RegistryEvent) -> Result<F, ModelError> {
        let d = e.digest();
        o.register(e, d)
    }
    fn apply_revoke(o: &mut Oracle, e: &RegistryEvent, old: F) -> Result<F, ModelError> {
        let d = e.digest();
        o.revoke(e, d, old)
    }

    #[test]
    fn b_two_issuers_export_and_delete_mutually_exclusive() {
        let mut o = Oracle::new();
        let a = reg_event(1, 10, 7, ACTION_EXPORT, 10, 0);
        let b = reg_event(2, 11, 7, ACTION_DELETE, 10, 1);
        assert!(apply_register(&mut o, &a).is_ok());
        let err = apply_register(&mut o, &b).unwrap_err();
        assert_eq!(err.reason, "POLICY_VIOLATION");
    }

    #[test]
    fn b_two_budgets_30_aggregate_60() {
        let mut o = Oracle::new();
        apply_register(&mut o, &reg_event(1, 10, 7, ACTION_EXPORT, 30, 0)).unwrap();
        apply_register(&mut o, &reg_event(2, 11, 7, ACTION_EXPORT, 30, 1)).unwrap();
        let st = o.agent(&F::from(7u64)).unwrap();
        assert_eq!(
            st.aggregate,
            Aggregate {
                c_e: 2,
                c_d: 0,
                c_r: 0,
                b: 60
            }
        );
        assert_eq!(st.aggregate, o.recompute_aggregate(&F::from(7u64)));
    }

    #[test]
    fn b_two_budgets_60_second_rejected() {
        let mut o = Oracle::new();
        apply_register(&mut o, &reg_event(1, 10, 7, ACTION_EXPORT, 60, 0)).unwrap();
        let err = apply_register(&mut o, &reg_event(2, 11, 7, ACTION_EXPORT, 60, 1)).unwrap_err();
        assert_eq!(err.reason, "POLICY_VIOLATION");
    }

    #[test]
    fn b_duplicate_grant_id_rejected_including_tombstone() {
        let mut o = Oracle::new();
        let e = reg_event(1, 10, 7, ACTION_EXPORT, 10, 0);
        apply_register(&mut o, &e).unwrap();
        assert_eq!(
            apply_register(&mut o, &reg_event(1, 12, 7, ACTION_EXPORT, 5, 1))
                .unwrap_err()
                .reason,
            "DUPLICATE_GRANT_ID"
        );
        let old = o.agent(&F::from(7u64)).unwrap().records[0].commitment();
        let rev = revoke_event(1, 10, 7, ACTION_EXPORT, 10, 1);
        apply_revoke(&mut o, &rev, old).unwrap();
        // tombstone still occupies the id
        assert_eq!(
            apply_register(&mut o, &reg_event(1, 13, 7, ACTION_EXPORT, 5, 2))
                .unwrap_err()
                .reason,
            "DUPLICATE_GRANT_ID"
        );
    }

    #[test]
    fn b_revoke_binds_old_leaf_and_updates_aggregate() {
        let mut o = Oracle::new();
        apply_register(&mut o, &reg_event(1, 10, 7, ACTION_EXPORT, 30, 0)).unwrap();
        let old = o.agent(&F::from(7u64)).unwrap().records[0].commitment();
        let rev = revoke_event(1, 10, 7, ACTION_EXPORT, 30, 1);

        // wrong old leaf must be rejected
        assert_eq!(
            apply_revoke(&mut o, &rev, old + F::ONE).unwrap_err().reason,
            "OLD_LEAF_MISMATCH"
        );
        apply_revoke(&mut o, &rev, old).unwrap();
        let st = o.agent(&F::from(7u64)).unwrap();
        assert_eq!(
            st.aggregate,
            Aggregate {
                c_e: 0,
                c_d: 0,
                c_r: 1,
                b: 0
            }
        );
        assert_eq!(st.records[0].status, STATUS_REVOKED);
    }

    #[test]
    fn b_tampered_budget_with_original_digest_rejected() {
        let mut o = Oracle::new();
        let e = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
        let digest = e.digest();
        let mut tampered = e.clone();
        tampered.budget = 1;
        assert_eq!(
            o.register(&tampered, digest).unwrap_err().reason,
            "EVENT_DIGEST_MISMATCH"
        );
    }

    #[test]
    fn b_unauthorized_revoke_rejected() {
        let mut o = Oracle::new();
        apply_register(&mut o, &reg_event(1, 10, 7, ACTION_EXPORT, 10, 0)).unwrap();
        let rev = revoke_event(999, 10, 7, ACTION_EXPORT, 10, 1);
        assert_eq!(
            apply_revoke(&mut o, &rev, F::ONE).unwrap_err().reason,
            "GRANT_NOT_FOUND"
        );
    }

    #[test]
    fn b_commitments_bind_all_fields() {
        let r1 = GrantRecord {
            id: F::from(1u64),
            issuer: F::from(2u64),
            tag: F::from(3u64),
            action: ACTION_EXPORT,
            budget: 10,
            epoch: 1,
            status: STATUS_ACTIVE,
        };
        let mut r2 = r1.clone();
        r2.budget = 11;
        assert_ne!(r1.commitment(), r2.commitment());
        let a1 = Aggregate {
            c_e: 1,
            c_d: 0,
            c_r: 0,
            b: 10,
        };
        let a2 = Aggregate {
            c_e: 1,
            c_d: 0,
            c_r: 0,
            b: 11,
        };
        assert_ne!(a1.commitment(F::ONE), a2.commitment(F::ONE));
        assert_ne!(a1.commitment(F::ONE), a1.commitment(F::from(2u64)));
    }

    #[test]
    fn f14_same_aggregate_different_blinding_commitments_differ() {
        let agg = Aggregate {
            c_e: 1,
            c_d: 0,
            c_r: 0,
            b: 30,
        };
        let r1 = F::from(12345u64);
        let r2 = F::from(67890u64);
        assert_ne!(r1, r2);
        assert_ne!(agg.commitment(r1), agg.commitment(r2));
    }

    #[test]
    fn f14_transition_separates_old_and_new_blinding() {
        let mut o0 = Oracle::new();
        let e1 = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
        apply_register(&mut o0, &e1).unwrap();
        let t = F::from(7u64);
        let old_r = o0.agent(&t).unwrap().aggregate_blinding;
        let old_cq = o0.commitment_of(t);
        assert_ne!(old_r, F::from(o0.agent(&t).unwrap().version));

        let mut o1 = o0.clone();
        let e2 = reg_event(2, 11, 7, ACTION_EXPORT, 30, 1);
        apply_register(&mut o1, &e2).unwrap();
        let new_r = o1.agent(&t).unwrap().aggregate_blinding;
        assert_ne!(old_r, new_r, "accepted transition must rotate blinding");
        assert_ne!(old_cq, o1.commitment_of(t));
        // The old snapshot keeps its own blinding and commitment.
        assert_eq!(o0.agent(&t).unwrap().aggregate_blinding, old_r);
        assert_eq!(o0.commitment_of(t), old_cq);
    }

    // ---- F1.4.1: secret blinding must not leak through Debug output ----

    /// Helper: a rendered Debug string must not contain any encoding of the
    /// secret blinding, must carry the redaction marker, and must still expose
    /// the listed non-sensitive tokens.
    fn assert_redacted(rendered: &str, secret: &F, must_have: &[&str]) {
        let secret_hex = field_to_hex(secret);
        let secret_debug = format!("{:?}", secret);
        assert!(
            !rendered.contains(&secret_hex),
            "blinding hex {} leaked in Debug output: {}",
            secret_hex,
            rendered
        );
        assert!(
            !rendered.contains(&secret_debug),
            "blinding Debug form {:?} leaked in output: {}",
            secret,
            rendered
        );
        assert!(
            rendered.contains(REDACTED),
            "redaction marker missing in output: {}",
            rendered
        );
        for token in must_have {
            assert!(
                rendered.contains(token),
                "non-sensitive token '{}' missing in output: {}",
                token,
                rendered
            );
        }
    }

    #[test]
    fn f14_1_agent_state_debug_redacts_blinding_keeps_fields() {
        // Fixed test blinding: deterministic, no RNG, no probability.
        let secret = F::from(123456789u64);
        let state = AgentState {
            tag: F::from(7u64),
            records: vec![GrantRecord {
                id: F::from(1u64),
                issuer: F::from(10u64),
                tag: F::from(7u64),
                action: ACTION_EXPORT,
                budget: 30,
                epoch: 1,
                status: STATUS_ACTIVE,
            }],
            aggregate: Aggregate {
                c_e: 1,
                c_d: 0,
                c_r: 0,
                b: 30,
            },
            version: 5,
            aggregate_blinding: secret,
        };
        let dbg = format!("{:?}", state);
        let pretty = format!("{:#?}", state);
        for rendered in [&dbg, &pretty] {
            assert_redacted(
                rendered,
                &secret,
                &["AgentState", "version", "5", "aggregate", "records"],
            );
        }
    }

    #[test]
    fn f14_1_oracle_nested_debug_redacts_agent_blinding() {
        let secret = F::from(987654321u64);
        let mut o = Oracle::new();
        let e = reg_event(1, 10, 7, ACTION_EXPORT, 30, 0);
        apply_register(&mut o, &e).unwrap();
        // Pin the blinding to a known fixed value for a deterministic assertion.
        let key = field_to_hex(&F::from(7u64));
        o.agents.get_mut(&key).unwrap().aggregate_blinding = secret;

        let dbg = format!("{:?}", o);
        let pretty = format!("{:#?}", o);
        for rendered in [&dbg, &pretty] {
            assert_redacted(
                rendered,
                &secret,
                &["Oracle", "agent_count", "1", "agent_tags", "AgentState"],
            );
        }
    }
}

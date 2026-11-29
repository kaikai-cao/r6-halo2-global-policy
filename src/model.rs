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

use crate::aasmt::AasmtTree;
use crate::field::{d_aggregate, d_event, d_record, field_to_hex, poseidon};

pub const ACTION_EXPORT: u64 = 1;
pub const ACTION_DELETE: u64 = 2;
pub const STATUS_ACTIVE: u64 = 1;
pub const STATUS_REVOKED: u64 = 2;
pub const BUDGET_MAX: u64 = 100;

#[derive(Clone, PartialEq, Eq)]
pub struct GrantRecord {
    pub id: F,
    pub issuer: F,
    pub tag: F,
    pub action: u64,
    pub budget: u64,
    pub epoch: u64,
    pub status: u64,
}

// F1.4.1-R2: every field of a grant record is private authorization data.
// A derived Debug would let callers bypass AgentState's redaction by printing
// `agent_state.records` directly (all fields are `pub`). Emit field names and
// the redaction marker only; no field VALUE is ever rendered.
impl fmt::Debug for GrantRecord {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GrantRecord")
            .field("id", &REDACTED)
            .field("issuer", &REDACTED)
            .field("tag", &REDACTED)
            .field("action", &REDACTED)
            .field("budget", &REDACTED)
            .field("epoch", &REDACTED)
            .field("status", &REDACTED)
            .finish()
    }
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

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Aggregate {
    pub c_e: u64, // ACTIVE EXPORT count
    pub c_d: u64, // ACTIVE DELETE count
    pub c_r: u64, // REVOKED (tombstone) count
    pub b: u64,   // ACTIVE budget sum
}

// F1.4.1-R2: (c_E, c_D, c_R, B) is the hidden aggregate the commitment is
// designed to conceal. A derived Debug would bypass AgentState's redaction via
// `agent_state.aggregate`. Render field names and redaction markers only.
impl fmt::Debug for Aggregate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Aggregate")
            .field("c_e", &REDACTED)
            .field("c_d", &REDACTED)
            .field("c_r", &REDACTED)
            .field("b", &REDACTED)
            .finish()
    }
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

#[derive(Clone, PartialEq, Eq)]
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

// F1.4.1-R2: a registry event carries the same private authorization fields as
// a grant record (id/issuer/tag/action/budget/epoch). Redact every value so an
// event object cannot leak them through ordinary Debug formatting.
impl fmt::Debug for RegistryEvent {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RegistryEvent")
            .field("kind", &REDACTED)
            .field("id", &REDACTED)
            .field("issuer", &REDACTED)
            .field("tag", &REDACTED)
            .field("action", &REDACTED)
            .field("budget", &REDACTED)
            .field("epoch", &REDACTED)
            .finish()
    }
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

/// Marker emitted in place of any redacted private field. Tests assert on this
/// exact token so redaction is provable without relying on random values.
pub const REDACTED: &str = "<redacted>";

impl fmt::Debug for AgentState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // F1.4.1-R1: the aggregate tuple (c_E, c_D, c_R, B), the agent tag and
        // the blinding are all private authorization data. Emit only the public
        // `version` and a structural record count. No field VALUE is printed.
        f.debug_struct("AgentState")
            .field("tag", &REDACTED)
            .field("version", &self.version)
            .field("records_len", &self.records.len())
            .field("aggregate", &REDACTED)
            .field("aggregate_blinding", &REDACTED)
            .finish()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelError {
    pub reason: String,
}

impl ModelError {
    /// Construct a model error. R6.5-B.1 makes this public so host/witness
    /// builders can return checkable errors instead of panicking on invalid
    /// R6.5-B state boundaries.
    pub fn new(reason: &str) -> Self {
        Self {
            reason: reason.to_string(),
        }
    }
}

/// Pure-Rust Oracle: owns all agents' states keyed by tag field hex.
///
/// R6.5-B: `global_version` is a REAL field of the global state, not an
/// external number passed to the circuit. It advances by exactly one on every
/// accepted REGISTER/REVOKE regardless of which Agent is the target, so a
/// cross-Agent interleaved sequence forms one continuous chain. The Agent's
/// own `version` remains a separate per-Agent local version.
///
/// R6.5-B.1.1 API boundary: `agents` and `global_version` are crate-visible
/// only. External callers cannot mutate the roster or the global version
/// directly; they must use the sealed-Genesis V2 transition API.
///
/// ```compile_fail
/// use r6f_halo2_state_transition::model::Oracle;
/// let mut o = Oracle::new();
/// o.agents.clear();
/// ```
///
/// ```compile_fail
/// use r6f_halo2_state_transition::model::Oracle;
/// let mut o = Oracle::new();
/// o.global_version = 99;
/// ```
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Oracle {
    pub(crate) agents: HashMap<String, AgentState>,
    /// System-wide monotonic version. 0 at Genesis; +1 per accepted update.
    pub(crate) global_version: u64,
    /// R6.5-B.1: explicit Genesis boundary. Once sealed, the roster is fixed
    /// and only the strict V2 update API may advance this Oracle.
    genesis_sealed: bool,
}

impl fmt::Debug for Oracle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // F1.4.1-R1: an Oracle owns every agent's private authorization state.
        // Emit only the agent count. Do NOT print tag keys (they identify the
        // hidden agents) nor any inner AgentState content.
        f.debug_struct("Oracle")
            .field("agent_count", &self.agents.len())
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

    pub fn global_version(&self) -> u64 {
        self.global_version
    }

    /// R6.5-B.1.1 diagnostic-only blinding override for legacy benchmarks.
    ///
    /// This is NOT a state transition. It rejects once Genesis is sealed,
    /// returns no mutable reference, and cannot change the roster, records,
    /// aggregate, local version or global version. It exists solely so
    /// external diagnostic binaries can pin an unsealed legacy Oracle's
    /// aggregate blinding without reaching into `Oracle` fields directly.
    pub fn set_diagnostic_blinding(&mut self, tag: F, value: F) -> Result<(), ModelError> {
        if self.genesis_sealed {
            return Err(ModelError::new("LEGACY_UPDATE_DISABLED_AFTER_SEAL"));
        }
        let state = self
            .agents
            .get_mut(&Self::key(&tag))
            .ok_or_else(|| ModelError::new("AGENT_NOT_FOUND"))?;
        state.aggregate_blinding = value;
        Ok(())
    }

    /// R6.5-B.1: whether the trusted Genesis roster has been sealed.
    pub fn genesis_sealed(&self) -> bool {
        self.genesis_sealed
    }

    fn validate_genesis_record(record: &GrantRecord, state: &AgentState) -> Result<(), ModelError> {
        if record.tag != state.tag {
            return Err(ModelError::new("GENESIS_RECORD_TAG_MISMATCH"));
        }
        if record.action != ACTION_EXPORT && record.action != ACTION_DELETE {
            return Err(ModelError::new("GENESIS_INVALID_ACTION"));
        }
        if record.status != STATUS_ACTIVE && record.status != STATUS_REVOKED {
            return Err(ModelError::new("GENESIS_INVALID_STATUS"));
        }
        if record.budget > BUDGET_MAX {
            return Err(ModelError::new("GENESIS_BUDGET_OUT_OF_RANGE"));
        }
        if record.epoch == 0 {
            return Err(ModelError::new("GENESIS_INVALID_EPOCH"));
        }
        Ok(())
    }

    /// R6.5-B Genesis helper: pre-enrol an Agent with an EMPTY authorization
    /// set at local version 0. Agent enrolment is a trusted initialization
    /// boundary, NOT a circuit-proven transition. R6.5-B.1 closes this helper:
    /// it is unavailable once Genesis is sealed or global version has moved.
    pub fn enroll_agent(&mut self, tag: F) -> Result<(), ModelError> {
        if self.genesis_sealed {
            return Err(ModelError::new("GENESIS_ALREADY_SEALED"));
        }
        if self.global_version != 0 {
            return Err(ModelError::new("GENESIS_NOT_INITIAL"));
        }
        let key = Self::key(&tag);
        if self.agents.contains_key(&key) {
            return Err(ModelError::new("AGENT_ALREADY_ENROLLED"));
        }
        self.agents.insert(
            key,
            AgentState {
                tag,
                records: Vec::new(),
                aggregate: Aggregate::default(),
                version: 0,
                aggregate_blinding: Self::fresh_blinding(),
            },
        );
        Ok(())
    }

    /// R6.5-B.1: validate the fixed empty-roster Genesis model, then seal it.
    /// This is a host/Genesis boundary check, not an in-circuit proof.
    pub fn seal_genesis(&mut self) -> Result<(), ModelError> {
        if self.genesis_sealed {
            return Err(ModelError::new("GENESIS_ALREADY_SEALED"));
        }
        self.validate_genesis()?;
        self.genesis_sealed = true;
        Ok(())
    }

    fn require_sealed_genesis(&self) -> Result<(), ModelError> {
        if !self.genesis_sealed {
            return Err(ModelError::new("GENESIS_NOT_SEALED"));
        }
        Ok(())
    }

    /// R6.5-B.1 Genesis validation for the fixed empty-roster model: every
    /// enrolled Agent has no records, local version 0, zero aggregate, a tag
    /// consistent with its HashMap key, and an AASMT root summary equal to
    /// the model aggregate. Malformed records are rejected before the
    /// non-empty check so callers get a precise boundary error.
    pub fn validate_genesis(&self) -> Result<(), ModelError> {
        if self.global_version != 0 {
            return Err(ModelError::new("GENESIS_GLOBAL_VERSION_NOT_ZERO"));
        }
        if self.agents.is_empty() {
            return Err(ModelError::new("GENESIS_NO_AGENTS"));
        }
        for (key, state) in &self.agents {
            if key != &Self::key(&state.tag) {
                return Err(ModelError::new("GENESIS_TAG_KEY_MISMATCH"));
            }
            if state.version != 0 {
                return Err(ModelError::new("GENESIS_LOCAL_VERSION_NOT_ZERO"));
            }
            let mut seen_ids: Vec<F> = Vec::new();
            for record in &state.records {
                Self::validate_genesis_record(record, state)?;
                if seen_ids.contains(&record.id) {
                    return Err(ModelError::new("GENESIS_DUPLICATE_RECORD_ID"));
                }
                seen_ids.push(record.id);
            }
            if !state.records.is_empty() {
                return Err(ModelError::new("GENESIS_RECORDS_NOT_EMPTY"));
            }
            if state.aggregate != Aggregate::default() {
                return Err(ModelError::new("GENESIS_AGGREGATE_NOT_ZERO"));
            }
            if state.aggregate != self.recompute_aggregate(&state.tag) {
                return Err(ModelError::new("GENESIS_AGGREGATE_MISMATCH"));
            }
            let (_, aasmt_summary) = AasmtTree::of_agent(state).root();
            let expected_summary = [
                F::from(state.aggregate.c_e),
                F::from(state.aggregate.c_d),
                F::from(state.aggregate.c_r),
                F::from(state.aggregate.b),
            ];
            if aasmt_summary != expected_summary {
                return Err(ModelError::new("GENESIS_AASMT_SUMMARY_MISMATCH"));
            }
            if !state.aggregate.policy_holds() {
                return Err(ModelError::new("GENESIS_POLICY_VIOLATION"));
            }
        }
        Ok(())
    }

    /// Strict R6.5-B.1 read helper for the exact stored record commitment.
    pub fn record_commitment(&self, tag: &F, id: &F) -> Result<F, ModelError> {
        let state = self
            .agent(tag)
            .ok_or_else(|| ModelError::new("AGENT_NOT_FOUND"))?;
        state
            .records
            .iter()
            .find(|r| r.id == *id && r.tag == *tag)
            .map(|r| r.commitment())
            .ok_or_else(|| ModelError::new("GRANT_NOT_FOUND"))
    }

    /// Apply a REGISTER event certified by Registry (digest supplied externally).
    pub fn register(
        &mut self,
        event: &RegistryEvent,
        certified_digest: F,
    ) -> Result<F, ModelError> {
        // R6.5-B.1.1: Legacy updates are disabled once Genesis is sealed.
        // This check MUST precede every business check and every mutation,
        // including the historical auto-create path below.
        if self.genesis_sealed {
            return Err(ModelError::new("LEGACY_UPDATE_DISABLED_AFTER_SEAL"));
        }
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

        // R6.5-B note: this method retains its historical auto-create
        // behaviour so F1/F2/legacy tests are unaffected. The R6.5-B
        // fixed-Agent boundary is enforced at the WITNESS layer:
        // `build_aasmt_witness` requires the target Agent to already exist in
        // the `before` snapshot, so a first-enrolment REGISTER can never
        // become a proven transition. R6.5-B scenarios call `enroll_agent`
        // explicitly at Genesis.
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

        // R6.5-B atomicity: compute BOTH version increments with checked_add
        // BEFORE mutating any record, aggregate or version. Any overflow or
        // policy failure returns early leaving the Oracle unchanged.
        let new_local_version = state
            .version
            .checked_add(1)
            .ok_or_else(|| ModelError::new("LOCAL_VERSION_OVERFLOW"))?;
        let new_global_version = self
            .global_version
            .checked_add(1)
            .ok_or_else(|| ModelError::new("GLOBAL_VERSION_OVERFLOW"))?;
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

        // Commit point: no fallible operation past here.
        state.records.push(GrantRecord {
            id: event.id,
            issuer: event.issuer,
            tag: event.tag,
            action: event.action,
            budget: event.budget,
            epoch: new_local_version,
            status: STATUS_ACTIVE,
        });
        state.aggregate = agg;
        state.version = new_local_version;
        state.aggregate_blinding = new_blinding;
        self.global_version = new_global_version;
        Ok(self.commitment_of(event.tag))
    }

    /// Apply a REVOKE event; `expected_old_leaf` binds the exact old record.
    pub fn revoke(
        &mut self,
        event: &RegistryEvent,
        certified_digest: F,
        expected_old_leaf: F,
    ) -> Result<F, ModelError> {
        // R6.5-B.1.1: same sealed-Genesis gate as `register`, checked before
        // any lookup, aggregate change, blinding refresh or version advance.
        if self.genesis_sealed {
            return Err(ModelError::new("LEGACY_UPDATE_DISABLED_AFTER_SEAL"));
        }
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

        // R6.5-B atomicity: compute BOTH version increments with checked_add
        // BEFORE mutating the record, aggregate or versions.
        let new_local_version = state
            .version
            .checked_add(1)
            .ok_or_else(|| ModelError::new("LOCAL_VERSION_OVERFLOW"))?;
        let new_global_version = self
            .global_version
            .checked_add(1)
            .ok_or_else(|| ModelError::new("GLOBAL_VERSION_OVERFLOW"))?;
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

        // Commit point: no fallible operation past here.
        state.records[pos] = GrantRecord {
            epoch: new_local_version,
            status: STATUS_REVOKED,
            ..old
        };
        state.aggregate = agg;
        state.version = new_local_version;
        state.aggregate_blinding = new_blinding;
        self.global_version = new_global_version;
        Ok(self.commitment_of(event.tag))
    }

    /// Strict R6.5-B.1 REGISTER entry. Requires a sealed Genesis roster and
    /// NEVER auto-creates an Agent. All fallible checks happen before any
    /// mutation, so a rejected event leaves the whole Oracle byte-equivalent.
    pub fn register_v2(
        &mut self,
        event: &RegistryEvent,
        certified_digest: F,
    ) -> Result<F, ModelError> {
        self.require_sealed_genesis()?;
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
        let state = self
            .agents
            .get_mut(&key)
            .ok_or_else(|| ModelError::new("AGENT_NOT_ENROLLED"))?;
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

        let new_local_version = state
            .version
            .checked_add(1)
            .ok_or_else(|| ModelError::new("LOCAL_VERSION_OVERFLOW"))?;
        let new_global_version = self
            .global_version
            .checked_add(1)
            .ok_or_else(|| ModelError::new("GLOBAL_VERSION_OVERFLOW"))?;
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
            epoch: new_local_version,
            status: STATUS_ACTIVE,
        });
        state.aggregate = agg;
        state.version = new_local_version;
        state.aggregate_blinding = new_blinding;
        self.global_version = new_global_version;
        Ok(self.commitment_of(event.tag))
    }

    /// Strict R6.5-B.1 REVOKE entry. Shares the sealed-Genesis and no-create
    /// boundary with `register_v2`; all errors precede the commit point.
    pub fn revoke_v2(
        &mut self,
        event: &RegistryEvent,
        certified_digest: F,
        expected_old_leaf: F,
    ) -> Result<F, ModelError> {
        self.require_sealed_genesis()?;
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
            .ok_or_else(|| ModelError::new("AGENT_NOT_ENROLLED"))?;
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
        if old.issuer != event.issuer || old.action != event.action || old.budget != event.budget {
            return Err(ModelError::new("EVENT_RECORD_MISMATCH"));
        }

        let new_local_version = state
            .version
            .checked_add(1)
            .ok_or_else(|| ModelError::new("LOCAL_VERSION_OVERFLOW"))?;
        let new_global_version = self
            .global_version
            .checked_add(1)
            .ok_or_else(|| ModelError::new("GLOBAL_VERSION_OVERFLOW"))?;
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
            epoch: new_local_version,
            status: STATUS_REVOKED,
            ..old
        };
        state.aggregate = agg;
        state.version = new_local_version;
        state.aggregate_blinding = new_blinding;
        self.global_version = new_global_version;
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

    // ---- F1.4.1-R1: Debug must not leak ANY private authorization field ----

    /// Assert a rendered Debug string contains none of the given field values
    /// (hex / Debug / plain-decimal encodings), carries the redaction marker,
    /// and still exposes the listed non-sensitive structural tokens.
    fn assert_fields_hidden(
        rendered: &str,
        f_secrets: &[F],
        u64_secrets: &[u64],
        must_have: &[&str],
    ) {
        for secret in f_secrets {
            let secret_hex = field_to_hex(secret);
            let secret_debug = format!("{:?}", secret);
            assert!(
                !rendered.contains(&secret_hex),
                "private field hex {} leaked in Debug: {}",
                secret_hex,
                rendered
            );
            assert!(
                !rendered.contains(&secret_debug),
                "private field Debug form {:?} leaked: {}",
                secret,
                rendered
            );
        }
        for value in u64_secrets {
            let needle = value.to_string();
            assert!(
                !rendered.contains(&needle),
                "private field value {} leaked in Debug: {}",
                needle,
                rendered
            );
        }
        assert!(
            rendered.contains(REDACTED),
            "redaction marker missing in output: {}",
            rendered
        );
        for token in must_have {
            assert!(
                rendered.contains(token),
                "structural token '{}' missing in output: {}",
                token,
                rendered
            );
        }
    }

    #[test]
    fn f14_1_r1_agent_state_debug_hides_all_private_fields() {
        // Fixed, distinctive values so every negative assertion is exact.
        let tag = F::from(201_001u64);
        let blinding = F::from(202_002u64);
        let state = AgentState {
            tag,
            records: vec![GrantRecord {
                id: F::from(203_003u64),
                issuer: F::from(204_004u64),
                tag,
                action: ACTION_EXPORT,
                budget: 205_005,
                epoch: 206_006,
                status: STATUS_ACTIVE,
            }],
            aggregate: Aggregate {
                c_e: 207_007,
                c_d: 208_008,
                c_r: 209_009,
                b: 210_010,
            },
            version: 5,
            aggregate_blinding: blinding,
        };
        let f_secrets = vec![tag, blinding, F::from(203_003u64), F::from(204_004u64)];
        // action/status are small constants (=1); checking their decimal value
        // would collide with the structural records_len: 1. Assert their FIELD
        // NAMES are absent instead; large values are checked by value below.
        let u64_secrets = vec![205_005, 206_006, 207_007, 208_008, 209_009, 210_010];
        let dbg = format!("{:?}", state);
        let pretty = format!("{:#?}", state);
        for rendered in [&dbg, &pretty] {
            assert_fields_hidden(
                rendered,
                &f_secrets,
                &u64_secrets,
                &[
                    "AgentState",
                    "version",
                    "5",
                    "records_len",
                    "aggregate",
                    REDACTED,
                ],
            );
            for field_name in ["action", "issuer", "status", "budget", "epoch"] {
                assert!(
                    !rendered.contains(field_name),
                    "private field name '{}' present in Debug: {}",
                    field_name,
                    rendered
                );
            }
        }
    }

    #[test]
    fn f14_1_r1_oracle_debug_hides_tags_and_internal_states() {
        let mut o = Oracle::new();
        // Two agents with distinctive fixed tags/blindings/aggregates.
        for (id, tag_val, blind) in [(1u64, 211_011u64, 212_012u64), (2, 213_013, 214_014)] {
            let e = reg_event(id, 10 + id, tag_val, ACTION_EXPORT, 30, 0);
            apply_register(&mut o, &e).unwrap();
            let key = field_to_hex(&F::from(tag_val));
            o.agents.get_mut(&key).unwrap().aggregate_blinding = F::from(blind);
            o.agents.get_mut(&key).unwrap().aggregate = Aggregate {
                c_e: 216_016,
                c_d: 217_017,
                c_r: 218_018,
                b: 219_019,
            };
        }
        let f_secrets = vec![
            F::from(211_011u64),
            F::from(212_012u64),
            F::from(213_013u64),
            F::from(214_014u64),
        ];
        let u64_secrets = vec![
            211_011, 212_012, 213_013, 214_014, 216_016, 217_017, 218_018, 219_019,
        ];
        let dbg = format!("{:?}", o);
        let pretty = format!("{:#?}", o);
        for rendered in [&dbg, &pretty] {
            // Oracle emits ONLY agent_count: no tag keys, no AgentState content,
            // hence no redaction marker is expected from this type.
            for secret in &f_secrets {
                assert!(
                    !rendered.contains(&field_to_hex(secret)),
                    "agent tag/blinding hex leaked: {}",
                    rendered
                );
                assert!(
                    !rendered.contains(&format!("{:?}", secret)),
                    "agent tag/blinding Debug leaked: {}",
                    rendered
                );
            }
            for value in &u64_secrets {
                assert!(
                    !rendered.contains(&value.to_string()),
                    "agent aggregate value {} leaked: {}",
                    value,
                    rendered
                );
            }
            assert!(rendered.contains("Oracle"), "type name missing");
            assert!(rendered.contains("agent_count"), "count field missing");
            assert!(rendered.contains("2"), "agent count value missing");
            assert!(
                !rendered.contains("agent_tags"),
                "tag list must not be printed: {}",
                rendered
            );
            assert!(
                !rendered.contains("AgentState"),
                "inner state must not be printed: {}",
                rendered
            );
        }
    }

    // ---- F1.4.1-R2: no public authorization type may leak via plain Debug ----

    #[test]
    fn f14_1_r2_grant_record_debug_hides_all_field_values() {
        let record = GrantRecord {
            id: F::from(301_003u64),
            issuer: F::from(302_004u64),
            tag: F::from(303_005u64),
            action: ACTION_EXPORT,
            budget: 304_006,
            epoch: 305_007,
            status: STATUS_ACTIVE,
        };
        let f_secrets = vec![record.id, record.issuer, record.tag];
        // action/status are small constants; assert their field names carry a
        // redaction marker rather than checking the decimal value "1".
        let u64_secrets = vec![304_006, 305_007];
        let dbg = format!("{:?}", record);
        let pretty = format!("{:#?}", record);
        for rendered in [&dbg, &pretty] {
            assert_fields_hidden(
                rendered,
                &f_secrets,
                &u64_secrets,
                &[
                    "GrantRecord",
                    "id",
                    "issuer",
                    "tag",
                    "action",
                    "budget",
                    "epoch",
                    "status",
                ],
            );
            for field_name in ["action", "budget", "epoch", "status"] {
                let marker = format!("{}: \"{}\"", field_name, REDACTED);
                let marker_pretty = format!("{}: \"{}\"", field_name, REDACTED);
                assert!(
                    rendered.contains(&marker) || rendered.contains(&marker_pretty),
                    "field '{}' must be explicitly redacted: {}",
                    field_name,
                    rendered
                );
            }
        }
    }

    #[test]
    fn f14_1_r2_aggregate_debug_hides_all_values() {
        let agg = Aggregate {
            c_e: 306_008,
            c_d: 307_009,
            c_r: 308_010,
            b: 309_011,
        };
        let dbg = format!("{:?}", agg);
        let pretty = format!("{:#?}", agg);
        for rendered in [&dbg, &pretty] {
            assert_fields_hidden(
                rendered,
                &[],
                &[306_008, 307_009, 308_010, 309_011],
                &["Aggregate", "c_e", "c_d", "c_r", "b"],
            );
        }
    }

    #[test]
    fn f14_1_r2_registry_event_debug_hides_all_auth_fields() {
        let event = RegistryEvent {
            kind: EventKind::Register,
            id: F::from(310_012u64),
            issuer: F::from(311_013u64),
            tag: F::from(312_014u64),
            action: ACTION_DELETE,
            budget: 313_015,
            epoch: 314_016,
        };
        let f_secrets = vec![event.id, event.issuer, event.tag];
        let u64_secrets = vec![313_015, 314_016];
        let dbg = format!("{:?}", event);
        let pretty = format!("{:#?}", event);
        for rendered in [&dbg, &pretty] {
            assert_fields_hidden(
                rendered,
                &f_secrets,
                &u64_secrets,
                &[
                    "RegistryEvent",
                    "kind",
                    "id",
                    "issuer",
                    "tag",
                    "action",
                    "budget",
                    "epoch",
                ],
            );
            // `kind` is redacted too: no enum variant name may escape.
            assert!(
                !rendered.contains("Register") && !rendered.contains("Revoke"),
                "event kind leaked in Debug: {}",
                rendered
            );
        }
    }

    #[test]
    fn f14_1_r2_pub_field_bypass_still_hides_secrets() {
        // Even though AgentState.records / AgentState.aggregate are `pub`,
        // direct Debug on them must not bypass the redaction boundary.
        let state = AgentState {
            tag: F::from(315_017u64),
            records: vec![GrantRecord {
                id: F::from(316_018u64),
                issuer: F::from(317_019u64),
                tag: F::from(315_017u64),
                action: ACTION_EXPORT,
                budget: 318_020,
                epoch: 319_021,
                status: STATUS_ACTIVE,
            }],
            aggregate: Aggregate {
                c_e: 320_022,
                c_d: 321_023,
                c_r: 322_024,
                b: 323_025,
            },
            version: 9,
            aggregate_blinding: F::from(324_026u64),
        };
        let f_secrets = vec![
            state.tag,
            state.records[0].id,
            state.records[0].issuer,
            state.aggregate_blinding,
        ];
        let u64_secrets = vec![318_020, 319_021, 320_022, 321_023, 322_024, 323_025];
        for rendered in [
            format!("{:?}", state.records),
            format!("{:#?}", state.records),
            format!("{:?}", state.aggregate),
            format!("{:#?}", state.aggregate),
        ] {
            assert_fields_hidden(rendered.as_str(), &f_secrets, &u64_secrets, &[REDACTED]);
        }
    }
}

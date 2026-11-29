//! R6.5-H — B2 full-step real K18 proof feasibility.
//!
//! This driver intentionally performs every heavy step in ONE serial process:
//!   shape comparison (witnessless vs filled REGISTER vs filled REVOKE)
//!   -> one Params(K=18)
//!   -> one keygen_vk
//!   -> one keygen_pk
//!   -> REGISTER create_proof / verify_proof / anchor check
//!   -> REVOKE   create_proof / verify_proof / anchor check / continuity
//!
//! No production circuit or API is modified. No K17/K19 or concurrent proof.

mod full_step;
mod host;
mod roster;

use std::collections::hash_map::DefaultHasher;
use std::fs::File;
use std::hash::{Hash, Hasher};
use std::io::Write;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use ff::Field;
use halo2_proofs::plonk::{
    create_proof, keygen_pk, keygen_vk, verify_proof, SingleVerifier, VerifyingKey,
};
use halo2_proofs::poly::commitment::Params;
use halo2_proofs::transcript::{Blake2bRead, Blake2bWrite};
use pasta_curves::{pallas::Base as F, vesta};
use rand::rngs::StdRng;
use rand::SeedableRng;

use crate::full_step::GStepCircuit;
use crate::host::{b2_global_tree, build_step, register_step, revoke_step, sealed_genesis, tag_at};
use crate::roster::{build_full_roster, verify_with_anchor};

const K: u32 = 18;
const N: usize = 8;
const ROSTER_VERSION: u64 = 1;

fn flush_line(s: &str) {
    println!("{s}");
    let _ = std::io::stdout().flush();
}

fn now_ms() -> u128 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system clock after epoch")
        .as_millis()
}

fn stage_begin(name: &str) -> Instant {
    flush_line(&format!("STAGE_BEGIN,{name},ts_ms={}", now_ms()));
    Instant::now()
}

fn stage_end(name: &str, started: Instant) {
    flush_line(&format!(
        "STAGE_END,{name},ms={},ts_ms={}",
        started.elapsed().as_millis(),
        now_ms()
    ));
}

fn vk_fingerprint(vk: &VerifyingKey<vesta::Affine>) -> u64 {
    let repr = format!("{vk:?}");
    let mut h = DefaultHasher::new();
    repr.hash(&mut h);
    h.finish()
}

fn write_bytes(path: &str, bytes: &[u8]) {
    let mut f = File::create(path).unwrap_or_else(|e| panic!("create {path}: {e}"));
    f.write_all(bytes)
        .unwrap_or_else(|e| panic!("write {path}: {e}"));
    flush_line(&format!("ARTIFACT,path={path},bytes={}", bytes.len()));
}

fn main() {
    flush_line(&format!("PID,{}", std::process::id()));

    // ---------- Task 3: fixed Genesis and two consecutive events ----------
    let t = stage_begin("scenario_build");
    let genesis = sealed_genesis(N);
    let tags: Vec<_> = (0..N).map(tag_at).collect();
    let roster = build_full_roster(N, &tags).expect("full roster");
    let (reg_ev, after_reg) = register_step(&genesis, 0, 100, 50);
    let (rev_ev, after_rev) = revoke_step(&after_reg, 0, 100);
    let reg = build_step(&genesis, &after_reg, &reg_ev, &roster, ROSTER_VERSION);
    let rev = build_step(&after_reg, &after_rev, &rev_ev, &roster, ROSTER_VERSION);

    assert_eq!(reg.instance.len(), 8);
    assert_eq!(rev.instance.len(), 8);
    assert_eq!(reg.depth, 3);
    assert_eq!(rev.depth, 3);
    assert_eq!(reg.anchor.roster_root, rev.anchor.roster_root);
    assert_eq!(reg.instance[7], rev.instance[7]);
    assert_eq!(after_reg.global_version(), 1);
    assert_eq!(after_rev.global_version(), 2);
    assert_eq!(after_reg.agent(&tag_at(0)).unwrap().version, 1);
    assert_eq!(after_rev.agent(&tag_at(0)).unwrap().version, 2);
    assert_eq!(reg.instance[1], rev.instance[0]);
    assert_eq!(reg.instance[4], rev.instance[3]);
    assert_ne!(reg.instance[2], rev.instance[2]);

    let g0 = b2_global_tree(&genesis, &roster);
    let g1 = b2_global_tree(&after_reg, &roster);
    let g2 = b2_global_tree(&after_rev, &roster);
    for i in 1..N {
        assert_eq!(g0.get(i), g1.get(i), "agent {i} changed on REGISTER");
        assert_eq!(g1.get(i), g2.get(i), "agent {i} changed on REVOKE");
    }
    flush_line(&format!(
        "SCENARIO,N={N},roster_depth={},gv=0->1->2,local_v=0->1->2,checkpoint_root_eq=true,checkpoint_gv_eq=true,other_agents_unchanged=true,c_event_distinct=true",
        reg.depth
    ));
    stage_end("scenario_build", t);

    // ---------- Task 2: witnessless full layout ----------
    let t = stage_begin("params_k18");
    let params = Params::<vesta::Affine>::new(K);
    let mut pf = File::create("results/R6.5-H-params-k18.bin").expect("create R6.5-H params cache");
    params.write(&mut pf).expect("write params cache");
    flush_line(&format!(
        "PARAMS,K={K},curve=vesta::Affine,scalar=pallas::Base"
    ));
    stage_end("params_k18", t);

    let t = stage_begin("witnessless_full_layout_check");
    let shape = GStepCircuit {
        witness: None,
        roster_depth: reg.depth,
    };
    let reg_circuit = GStepCircuit {
        witness: Some(reg.witness.clone()),
        roster_depth: reg.depth,
    };
    let rev_circuit = GStepCircuit {
        witness: Some(rev.witness.clone()),
        roster_depth: rev.depth,
    };
    let vk_wl = keygen_vk(&params, &shape).expect("witnessless keygen_vk");
    let vk_reg = keygen_vk(&params, &reg_circuit).expect("filled REGISTER keygen_vk");
    let vk_rev = keygen_vk(&params, &rev_circuit).expect("filled REVOKE keygen_vk");
    let fp_wl = vk_fingerprint(&vk_wl);
    let fp_reg = vk_fingerprint(&vk_reg);
    let fp_rev = vk_fingerprint(&vk_rev);
    assert_eq!(fp_wl, fp_reg, "witnessless and REGISTER shape differ");
    assert_eq!(fp_wl, fp_rev, "witnessless and REVOKE shape differ");
    flush_line(&format!(
        "SHAPE,witnessless=ok,filled_register=ok,filled_revoke=ok,fingerprint={fp_wl},equal_wl_reg=true,equal_wl_rev=true,dynamic_advice=unknown,fixed_and_tables=known"
    ));
    stage_end("witnessless_full_layout_check", t);

    // ---------- Task 4: exactly one K18 keygen ----------
    let t = stage_begin("keygen_vk");
    let vk = keygen_vk(&params, &shape).expect("single keygen_vk");
    flush_line(&format!(
        "KEYGEN_VK,ok=true,fingerprint={}",
        vk_fingerprint(&vk)
    ));
    stage_end("keygen_vk", t);

    let t = stage_begin("keygen_pk");
    let pk = keygen_pk(&params, vk, &shape).expect("single keygen_pk");
    flush_line("KEYGEN_PK,ok=true,reused_for_register_and_revoke=pending");
    stage_end("keygen_pk", t);

    // ---------- Task 5: REGISTER proof with the SAME VK/PK ----------
    let t = stage_begin("register_prove");
    let inst_refs: Vec<&[F]> = vec![&reg.instance];
    let all_reg: Vec<&[&[F]]> = vec![&inst_refs];
    let proof_reg = {
        let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
        create_proof(
            &params,
            &pk,
            &[reg_circuit],
            &all_reg,
            StdRng::seed_from_u64(20261129_1),
            &mut transcript,
        )
        .expect("REGISTER create_proof");
        transcript.finalize()
    };
    write_bytes("results/R6.5-H-register-proof.bin", &proof_reg);
    flush_line(&format!(
        "PROOF,event=REGISTER,bytes={},same_pk=true,transcript=fresh,rng=seed_20261129_1",
        proof_reg.len()
    ));
    stage_end("register_prove", t);

    let t = stage_begin("register_verify");
    {
        let mut reader = Blake2bRead::init(&proof_reg[..]);
        verify_proof(
            &params,
            pk.get_vk(),
            SingleVerifier::new(&params),
            &all_reg,
            &mut reader,
        )
        .expect("REGISTER verify_proof");
    }
    verify_with_anchor(&reg.instance, &reg.anchor, N, ROSTER_VERSION)
        .expect("REGISTER trusted anchor");
    let mut tampered = reg.instance.clone();
    tampered[7] = F::ONE;
    assert!(verify_with_anchor(&tampered, &reg.anchor, N, ROSTER_VERSION).is_err());
    flush_line("VERIFY,event=REGISTER,halo2=true,anchor=true,anchor_tamper_rejected=true");
    stage_end("register_verify", t);

    // ---------- Task 6: REVOKE proof with the SAME VK/PK ----------
    let t = stage_begin("revoke_prove");
    let inst_refs_rev: Vec<&[F]> = vec![&rev.instance];
    let all_rev: Vec<&[&[F]]> = vec![&inst_refs_rev];
    let proof_rev = {
        let mut transcript = Blake2bWrite::<_, vesta::Affine, _>::init(vec![]);
        create_proof(
            &params,
            &pk,
            &[rev_circuit],
            &all_rev,
            StdRng::seed_from_u64(20261129_2),
            &mut transcript,
        )
        .expect("REVOKE create_proof");
        transcript.finalize()
    };
    write_bytes("results/R6.5-H-revoke-proof.bin", &proof_rev);
    flush_line(&format!(
        "PROOF,event=REVOKE,bytes={},same_pk=true,transcript=fresh,rng=seed_20261129_2",
        proof_rev.len()
    ));
    stage_end("revoke_prove", t);

    let t = stage_begin("revoke_verify");
    {
        let mut reader = Blake2bRead::init(&proof_rev[..]);
        verify_proof(
            &params,
            pk.get_vk(),
            SingleVerifier::new(&params),
            &all_rev,
            &mut reader,
        )
        .expect("REVOKE verify_proof");
    }
    verify_with_anchor(&rev.instance, &rev.anchor, N, ROSTER_VERSION)
        .expect("REVOKE trusted anchor");
    let mut tampered_rev = rev.instance.clone();
    tampered_rev[7] = F::ONE;
    assert!(verify_with_anchor(&tampered_rev, &rev.anchor, N, ROSTER_VERSION).is_err());
    assert_eq!(reg.instance[1], rev.instance[0]);
    assert_eq!(reg.instance[4], rev.instance[3]);
    flush_line(
        "VERIFY,event=REVOKE,halo2=true,anchor=true,anchor_tamper_rejected=true,checkpoint=true",
    );
    stage_end("revoke_verify", t);

    flush_line("RESULT,GO_H=true,keygen=ONE,params=ONE,vkpk=SHARED,register_revoke=REAL_PROOF");
}

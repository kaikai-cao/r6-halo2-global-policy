//! R6.5-F diagnostic binary. Runs E1/E2/E3 for the isolated outer-path
//! comparators. No real Halo2 proof is generated.

mod comparator;

use std::time::{Duration, Instant};

use pasta_curves::pallas::Base as F;

use comparator::*;

const B1_K: u32 = 18;
const B2_K: u32 = 12;

fn ms(d: Duration) -> u128 {
    d.as_millis()
}

fn check(name: &str, ok: bool, expected: bool) {
    let pass = ok == expected;
    println!(
        "CHECK,name={},condition_met={},expected={},pass={}",
        name, ok, expected, pass
    );
    assert!(pass, "check failed: {name}");
}

fn main() {
    println!("SCENARIO,R6.5-F,comparator_only=true,real_proof=false,K17_K18_K19=false");

    // E1 / B1
    let b1_honest = b1_scenario(F::from(7u64), F::from(8u64), false, false);
    let b1_tampered = b1_scenario(F::from(7u64), F::from(8u64), true, true);
    let start = Instant::now();
    check("B1_honest", run_b1(&b1_honest, B1_K).is_ok(), true);
    let b1_prover_ms = ms(start.elapsed());
    check(
        "B1_real_b_subtree_change",
        run_b1(&b1_tampered, B1_K).is_err(),
        true,
    );
    println!(
        "E1,scheme=B1,k={},mockprover_honest_ms={}",
        B1_K, b1_prover_ms
    );

    // E1 / B2, divergence at different levels.
    for (ia, ib) in [(0usize, 4usize), (0, 2), (0, 1)] {
        let divergence = (ia ^ ib).trailing_zeros() as usize;
        let honest = b2_scenario(B2ScenarioOptions {
            n: 8,
            index_a: ia,
            index_b: ib,
            ..Default::default()
        });
        let tampered = b2_scenario(B2ScenarioOptions {
            n: 8,
            index_a: ia,
            index_b: ib,
            b_tampered: true,
            ..Default::default()
        });
        let start = Instant::now();
        check(
            &format!("B2_honest_div{divergence}"),
            run_b2_for_depth(&honest, B2_K).is_ok(),
            true,
        );
        let prover_ms = ms(start.elapsed());
        check(
            &format!("B2_real_b_subtree_change_div{divergence}"),
            run_b2_for_depth(&tampered, B2_K).is_err(),
            true,
        );
        println!(
            "E1,scheme=B2,index_a={},index_b={},divergence_level={},k={},mockprover_honest_ms={}",
            ia, ib, divergence, B2_K, prover_ms
        );
    }

    // E3 / B2 negative checks.
    let cases = [
        (
            "B2_event_tag_mismatch",
            B2ScenarioOptions {
                event_tag_mismatch: true,
                ..B2ScenarioOptions::default()
            },
        ),
        (
            "B2_leaf_tag_mismatch",
            B2ScenarioOptions {
                leaf_tag_mismatch: true,
                ..B2ScenarioOptions::default()
            },
        ),
        (
            "B2_index_mismatch",
            B2ScenarioOptions {
                index_mismatch: true,
                ..B2ScenarioOptions::default()
            },
        ),
        (
            "B2_index_out_of_range",
            B2ScenarioOptions {
                index_out_of_range: true,
                ..B2ScenarioOptions::default()
            },
        ),
        (
            "B2_new_index_bits_mismatch",
            B2ScenarioOptions {
                new_bits_mismatch: true,
                ..B2ScenarioOptions::default()
            },
        ),
        (
            "B2_old_root_mismatch",
            B2ScenarioOptions {
                old_root_mismatch: true,
                ..B2ScenarioOptions::default()
            },
        ),
        (
            "B2_index_reorder",
            B2ScenarioOptions {
                index_reorder: true,
                ..B2ScenarioOptions::default()
            },
        ),
    ];
    for (name, opts) in cases {
        let s = b2_scenario(opts);
        check(name, run_b2_for_depth(&s, B2_K).is_err(), true);
    }

    let dup_index =
        build_roster_tree(3, &[(0, F::from(101u64)), (0, F::from(201u64))]).unwrap_err();
    check(
        "B2_duplicate_index_genesis",
        dup_index.starts_with("DUPLICATE_INDEX"),
        true,
    );
    let dup_tag = build_roster_tree(3, &[(0, F::from(101u64)), (4, F::from(101u64))]).unwrap_err();
    check("B2_duplicate_tag_genesis", dup_tag == "DUPLICATE_TAG", true);

    // E2 / structural metrics.
    let b1_meta = comparator_metadata::<B1Circuit<B1_OUTER_DEPTH>>();
    println!(
        "E2,scheme=B1,N=NA,outer_depth={},inner_aasmt_depth={},outer_poseidon_nodes={},key_bits={},sibling_eq={},leaf_hash_width=4,index_tag_binding=0,public_inputs=2,minimum_rows={},advice_columns={},fixed_columns={},instance_columns={},selectors={},witness_ms={},mockprover_ms={},keygen=NOT_RUN,prove=NOT_RUN,verify=NOT_RUN,proof_bytes=NOT_RUN,peak_ws=NOT_RUN,peak_private=NOT_RUN",
        B1_OUTER_DEPTH,
        INNER_AASMT_LEVELS,
        2 * B1_OUTER_DEPTH,
        B1_OUTER_DEPTH,
        B1_OUTER_DEPTH,
        b1_meta.minimum_rows,
        b1_meta.advice_columns,
        b1_meta.fixed_columns,
        b1_meta.instance_columns,
        b1_meta.selectors,
        ms(time_b1_witness()),
        b1_prover_ms
    );

    for n in [2usize, 4, 8, 16, 64] {
        let depth = n.trailing_zeros() as usize;
        let meta = match depth {
            1 => comparator_metadata::<B2Circuit<1>>(),
            2 => comparator_metadata::<B2Circuit<2>>(),
            3 => comparator_metadata::<B2Circuit<3>>(),
            4 => comparator_metadata::<B2Circuit<4>>(),
            6 => comparator_metadata::<B2Circuit<6>>(),
            d => panic!("unsupported depth {d}"),
        };
        let s = b2_scenario(B2ScenarioOptions {
            n,
            index_a: 0,
            index_b: n / 2,
            ..Default::default()
        });
        let start = Instant::now();
        assert!(run_b2_for_depth(&s, B2_K).is_ok());
        let prover_ms = ms(start.elapsed());
        println!(
            "E2,scheme=B2,N={},outer_depth={},inner_aasmt_depth={},outer_poseidon_nodes={},index_bits={},sibling_eq={},leaf_hash_width=6,roster_leaf_width=3,index_tag_binding_gates=3,public_inputs=3,minimum_rows={},advice_columns={},fixed_columns={},instance_columns={},selectors={},witness_ms={},mockprover_ms={},keygen=NOT_RUN,prove=NOT_RUN,verify=NOT_RUN,proof_bytes=NOT_RUN,peak_ws=NOT_RUN,peak_private=NOT_RUN",
            n,
            depth,
            INNER_AASMT_LEVELS,
            3 * depth,
            depth,
            depth,
            meta.minimum_rows,
            meta.advice_columns,
            meta.fixed_columns,
            meta.instance_columns,
            meta.selectors,
            ms(time_b2_witness(n)),
            prover_ms
        );
    }

    println!("RESULT,all_checks_passed=true,real_proof=false");
}

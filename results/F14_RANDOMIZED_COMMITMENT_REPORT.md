# R6-F1.4 随机化聚合承诺修复报告

固定基线：`2ebfd020a9f6f87f45f65ba6b967ba70b499a8ae`（F1.3）
修复分支：`r6-f1-4-randomized-aggregate-commitment`（不合并 main/F1.1/F1.2/F1.3）
目标：修掉 F1.3 实证的 `C_Q = H(D_Q, c_E, c_D, c_R, B, version)` 枚举泄露，同时保持状态转换证明语义不变。

---

## 1. 数据流与最小修改方案

修复前完整追踪到的承诺生成路径：

| 位置 | 修复前 | 修复后 |
|---|---|---|
| `Aggregate::commitment(r_q)` | 接受任意 r_Q | 不变 |
| `Oracle::commitment_of()` | `F::from(state.version)` | `state.aggregate_blinding` |
| `state::rebuild()` | `F::from(agent.version)` | `agent.aggregate_blinding` |
| `f12::outer_tree_of()` | `F::from(agent.version)` | `agent.aggregate_blinding` |
| `FullWitness::c_q()` | 第六参数 `F::from(v)` | 第六参数 `r_q: F` |
| `FullWitness::c_q_old/new()` | 传 `version_old/new` | 传 `r_q_old/r_q_new` |
| `full_circuit` C_Q Poseidon 输入 | `Word::Copy(&vo/vn)` | `Word::Copy(&rqo/rqn)` |
| `version_old/new` | 公开实例 + 算术 gate + C_Q | 仍公开、仍 `vn - vo - 1`，**不再进入 C_Q** |

关键结构变更：

- `AgentState` 新增 `aggregate_blinding: F`，由 OS CSPRNG（`rand::rngs::SysRng`）在状态创建与每次被接受的状态转换时生成，并随状态持久化。
- `FullWitness` 新增 `r_q_old` / `r_q_new`，取自转换前后 Oracle 中持久化盲因子。
- 电路新增两条私有 advice 列 `r_q_old` / `r_q_new`，permutation-copy 到旧/新聚合承诺的 Poseidon 第六输入；公开实例仍为 7 个元素，不含 ρ。
- `f12::build_witness_for_step()` 改为接收 `(before, after, event)`：原实现内部二次应用事件，会在随机化后产生与真实后状态不同的盲因子；现在事件只应用一次，避免 witness 与重建状态脱钩。
- `bench_f12.rs` 同样先应用一次事件再构造 witness。随机数不进入 CSV、日志或公开报告。

未修改：策略定义、SMT 深度、递归（仍未实现）、Pedersen（仍未实现）、大规模性能实验。

---

## 2. 枚举攻击复测

入口：`src/bin/f14_enum_attack.rs`
原始输出：`results/f14_attack_output.txt`；退出码：`results/f14_attack_exit_code.txt`

| 项目 | F1.3 基线 | F1.4 复测 |
|---|---:|---:|
| 构造 | `H(...,version)` | `H(...,rho_Q)` |
| 公开 C_Q / version / D_Q 仍可获得 | 是 | 是（已断言 instance[3]/[5] 与状态一致） |
| 候选空间 | 17³×101 = 496,213 | 496,213 |
| 实际枚举次数 | 29,220（提前命中） | 496,213（全空间） |
| 耗时 | 2,913 ms | 78,270 ms（release） |
| 恢复聚合值 | `(1,0,0,30)` | **未恢复任何候选** |
| 正确 ρ 打开承诺 | 不适用 | true |

结论：旧攻击依赖“r_Q = 公开 version”这一实现事实；修复后该事实不再成立。攻击失败不是因为脚本无法解析新格式——脚本仍使用相同公开输入与相同哈希求值流程，且已验证 C_Q/version 仍是公开实例元素。

安全边界：ρ_Q 是 254-bit 秘密域元素，本轮未枚举 ρ；方案 A 的隐藏性仍依赖随机预言机假设与 ρ 保密，不声称形式化完美隐藏。

---

## 3. 生命周期与电路约束测试

新增测试（全部通过）：

- `f14_same_aggregate_different_blinding_commitments_differ`：同一聚合值、不同 ρ → 不同承诺。
- `f14_transition_separates_old_and_new_blinding`：接受转换后新旧 ρ 分离；旧快照仍保留旧 ρ 与旧承诺。
- `f14_rebuild_reuses_persisted_blinding`：同一状态两次 `state::rebuild()` 承诺与全局根完全一致；ρ 不被重采样。
- `f14_blinding_not_in_public_instance_but_version_is`：公开实例长度仍 7；version 在 instance[3]/[4]，ρ 不在任何实例元素中。
- `f14_wrong_old_blinding_rejected_by_circuit`：保持原公开实例、篡改 `r_q_old` → MockProver 拒绝（命中 instance/advice permutation）。
- `f14_wrong_new_blinding_rejected_by_circuit`：同上篡改 `r_q_new` → 拒绝。

保留并继续通过的 F1.3/F1.2 测试：

- `f13_policy_cross_issuer_export_delete_conflict_rejected_by_circuit`
- `f13_policy_budget_overflow_rejected_by_circuit`
- 全部 F1.1 soundness 负例与 F1.2 增量一致性测试。

电路自身只能保证 C_Q 绑定到 witness 中给出的 ρ；ρ 是否等于“可信状态中保存的 ρ”由公开 C_Q 与可信检查点/验证器在外部保证。本轮不声称电路内验证状态持久化。

---

## 4. 状态转换与多步证明链

- REGISTER / REVOKE：原有真实证明测试与 MockProver 测试在随机化承诺下继续通过。
- 跨发行者、EXPORT+DELETE 冲突、预算超限：Oracle 层与电路层测试均保留并通过（见 §3）。
- 21 步增量 vs 完整重建一致性：重跑后 21/21 全一致（见 `results/f12_sequence_results.csv`）。
- 多步真实证明链（重跑 `f12_chain`，`results/f12_chain_output.txt`，exit 0）：21 步序列一致性 `all_consistency_ok=true`；4 步真实 `create_proof`/`verify_proof` 链（含 step=4 REVOKE）+ standalone REVOKE 全部 `VERIFY_OK`；每步 `old_root==prev_new_root`、`old_C_Q==prev_new_C_Q`、`version_old==prev_version_new` 断言通过。keygen 45,873ms；每步 proof 9,792 字节（比 F1.2 的 9,472 多 320 字节，来自两条新增私有盲因子列）；prove 16,902–21,101ms，verify 241–315ms（release）。`results/f12_sequence_results.csv` 已按本次随机化承诺数据重生成，21/21 `all_ok=true`。**仍是单步证明靠公共输入链接，不是递归 SNARK。**

---

## 5. 回归与证据

- `cargo fmt --check`：exit 0（`results/f14_fmt_check.txt`、`results/f14_fmt_check_exit_code.txt`）
- `cargo test -- --nocapture`：exit 0，**68 passed / 0 failed**，466.60s（F1.3 的 62 项 + 本轮新增 6 项全部通过）。完整输出：`results/f14_test_output.txt`；退出码：`results/f14_test_exit_code.txt`。
- `cargo test --release -- --nocapture`：exit 0，**68 passed / 0 failed**，61.86s；输出：`results/f14_release_test_output.txt`。
- 首次 debug 全量运行曾出现 2 条失败：`d_t01_valid_instance_passes` 与 `d_full_off_circuit_roots_match_rebuild`。原因是旧测试夹具多次独立构造 witness，而生产路径改为 OS CSPRNG 后每次盲因子不同；已仅在测试夹具中注入固定种子（111/222），生产路径仍用 OS CSPRNG。修正后 debug/release 全量均通过，失败与修复过程如实记录在本节与 `f14_test_summary.csv`。
- 攻击复测：`results/f14_attack_output.txt`、`results/f14_attack_exit_code.txt`
- 测试摘要：`results/f14_test_summary.csv`
- 修改文件：`src/model.rs`、`src/state.rs`、`src/f12.rs`、`src/full_circuit.rs`、`src/bin/bench.rs`、`src/bin/bench_f12.rs`、`src/bin/f14_enum_attack.rs`
- 报告：`results/F14_RANDOMIZED_COMMITMENT_REPORT.md`

---

## 6. 边界与未解决项

- 电路仍为深度 4（16 槽），未实现递归证明、Pedersen、签名/共识/检查点认证；未做形式化安全证明。
- `results/f12_benchmark.csv` / `f12_benchmark_raw.txt` 是 F1.2 版本数据（version 当 r_Q），**已 stale**，不描述本修复后成本；本轮按要求未重跑大规模性能实验。
- Halo2 零知识性不隐藏公开输入；本修复通过承诺本身隐藏聚合值，ρ 必须保密并持久化。
- 早期阶段电路 `agg_circuit.rs` / `transition_circuit.rs` 是冻结的阶段原型，保留其阶段语义；最终单步转换证明使用 `full_circuit.rs`，后者已完整修复。

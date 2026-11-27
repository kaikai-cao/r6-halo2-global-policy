# R6-F1.4.1 秘密盲因子输出防护报告

- 仓库：`kaikai-cao/r6-halo2-global-policy`
- 固定基线：`365e083c9487ad35f68ebc326ccc572074d7f0fd`（F1.4）
- 新分支：`r6-f1-4-1-blinding-output-hardening`（父 = F1.4 基线）
- 任务性质：安全加固，**不改电路语义**
- 日期：2026-11-27

> **验收状态更正（R1，2026-11-27）**：本报告记录的初版实现仅遮蔽了盲因子，仍以明文 /
> hex 输出了聚合值 `(c_E,c_D,c_R,B)` 与授权字段（`id/issuer/tag/action/budget/epoch`），
> 因此 §3「保留非敏感调试信息」的判断不成立，F1.4.1 初版**未通过验收**。
> 已在同分支追加定向修正提交，把全部私有授权字段纳入脱敏范围。修正详情、新的测试与
> 最终判定见 `results/F14_1_R1_OUTPUT_SCOPE_CORRECTION.md`。本文件保留为初版历史记录，
> 不再作为验收依据。

---

## 0. 门禁与结论

执行前门禁全部通过：HEAD == `365e083c`；工作区 clean；远端
`r6-f1-4-randomized-aggregate-commitment` 仍指向 `365e083c`；新分支不存在。
全程只在独立新分支上修改，`main` / F1.1 / F1.2 / F1.3 / F1.4 未动、未合并。

**本阶段唯一问题：秘密盲因子是否会通过常规调试输出泄露？**

结论：**修复前会，修复后不会（就已覆盖的常规 Debug 路径而言）。**
`AgentState`、`FullWitness`、`Oracle` 原先全部派生 `Debug`，任何
`println!("{:?}", ...)` / `{:#?}` / 断言失败消息 / 嵌套日志都会把
`aggregate_blinding`、`r_q_old`、`r_q_new` 的完整字段值打印出来。现已改为手写
脱敏 `Debug`，盲因子固定以 `<redacted>` 代替，非敏感调试信息保留。

---

## 1. 原先存在的 Debug 泄露路径（审查结果）

对全部 `src/**/*.rs` 搜索 `derive(...Debug)`、`impl Debug`、`dbg!`、`{:?}`、
`{:#?}` 后的逐项判定：

| 对象 | 位置 | 原状态 | 泄露判定 |
| --- | --- | --- | --- |
| `AgentState` | `model.rs` | `#[derive(Debug)]`，含 `aggregate_blinding: F` | **直接泄露**：任何 `{:?}` 打印全部字段，含秘密 ρ |
| `FullWitness` | `full_circuit.rs` | `#[derive(Debug)]`，含 `r_q_old` / `r_q_new` | **直接泄露**：打印新旧盲因子 |
| `Oracle` | `model.rs` | `#[derive(Debug)]`，含 `HashMap<String, AgentState>` | **嵌套泄露**：递归进入每个 `AgentState`，间接打印 ρ |
| `FullCircuit` | `full_circuit.rs` | `#[derive(Debug)]`，含 `witness: Option<FullWitness>` | **嵌套泄露**：经 witness 打印 ρ |
| `SeqStep` | `f12.rs` | `#[derive(Debug)]`，含 `witness: FullWitness` | 随 `FullWitness` 脱敏后自动安全（见 §4） |

其余 `{:?}` / `{:#?}` 使用点核对后均为**非敏感**，无需改动：

- `full_circuit.rs`：`errs` / `err`（MockProver 错误，形如 gate 名与 cell 坐标）、
  `instance.iter().map(to_repr_u64)`（公开实例）。其中 B2/C2 打印的是重算后的
  **公开输入**，不含私有 witness 值。
- `f12.rs`：`ConsistencyCheck`（全 bool）、`tags`（`Vec<u64>`）。
- `bench_f12.rs`：`ConsistencyCheck`、`pk.get_vk().pinned()`（VK pinning 摘要）。
- `bench.rs`：`pk.get_vk().pinned()`。
- `f14_enum_attack.rs:86`：恢复出的聚合元组 `t`，仅在"攻击意外成功"时打印，
  属于公开可枚举的聚合计数，非盲因子，且该分支不会在正常路径触发。
- 未发现任何 `dbg!` 调用。

---

## 2. 修改了哪些 Debug

| 对象 | 修改 | 输出内容 |
| --- | --- | --- |
| `AgentState` | 移除 `Debug` derive，手写 `impl fmt::Debug` | `tag`(hex)、`version`、`aggregate`、记录数、`aggregate_blinding: <redacted>` |
| `Oracle` | 移除 `Debug` derive，手写 `impl fmt::Debug` | `agent_count`、`agent_tags`(排序后的 tag hex key)、`agents`(复用脱敏后的 `AgentState::fmt`) |
| `FullWitness` | 移除 `Debug` derive，手写 `impl fmt::Debug` | `kind`/`action`/`budget`/`epoch`、聚合计数、版本、路径长度、override 标志；公开域字段用 hex 显示；`r_q_old` / `r_q_new` = `<redacted>` |

新增公开常量 `REDACTED: &str = "<redacted>"`，供实现与测试共用，使"已脱敏"可被精确断言，
而不是依赖随机字符串或肉眼判断。字段用 `field_to_hex`（确定性 32 字节 hex）显示而非
`F` 自带 Debug，输出稳定、可审计。

设计取舍：**没有删除有用的调试信息**——事件类型、版本、聚合计数、根路径长度等全部保留，
只遮蔽三个秘密字段。

---

## 3. 测试如何证明盲因子不出现在输出中

新增 4 个测试，并用明确的字符串包含 / 不包含辅助断言
（`assert_redacted`、`assert_witness_redacted`）：

| 测试 | 覆盖 |
| --- | --- |
| `f14_1_agent_state_debug_redacts_blinding_keeps_fields` | `AgentState` 的 `{:?}` 与 `{:#?}` |
| `f14_1_oracle_nested_debug_redacts_agent_blinding` | `Oracle` 嵌套 `{:?}` / `{:#?}` |
| `f14_1_full_witness_debug_redacts_blindings_keeps_fields` | `FullWitness` 的 `{:?}` / `{:#?}` |
| `f14_1_full_circuit_nested_debug_redacts_witness_blindings` | `FullCircuit` 内嵌 witness 的 `{:?}` / `{:#?}` |

每个辅助断言对渲染字符串做三类检查（全部使用**固定测试盲因子**，无 RNG、无概率判断）：

1. **不包含**盲因子的 `field_to_hex` 十六进制值；
2. **不包含**盲因子的 `format!("{:?}", secret)` 形式（防止未来有人改回派生 Debug 时漏检）；
3. **包含** `<redacted>` 标记，**包含**列出的非敏感字段 token（如 `version`、`agent_count`、
   `inner_path_len`），证明脱敏不是靠删空输出蒙混过关。

`AgentState` / `Oracle` 用固定盲因子 `123456789` / `987654321`；`FullWitness` 用固定
`13579` / `24680` 覆盖 OS 采样值。断言同时作用于单行 `{:?}` 与多行 `{:#?}` 两种格式。

---

## 4. 其余未逐一改写但已确认安全的对象

- `FullCircuit`（`full_circuit.rs`）：保留派生 `Debug`，但其唯一敏感内容是
  `witness: Option<FullWitness>`；`FullWitness` 已手写脱敏实现，递归调用必然安全。
  已由 `f14_1_full_circuit_nested_debug_redacts_witness_blindings` 实测确认。
- `SeqStep`（`f12.rs`，`build_f12_sequence` / `f12_chain` / `bench_f12` 使用）：同理，
  其 `witness: FullWitness` 会调用脱敏实现；本阶段未改动其派生，安全性由 `FullWitness` 保证。
- `Aggregate` / `GrantRecord` / `RegistryEvent` / `ConsistencyCheck`：仅含公开计数、ID、
  tag、bool，无秘密字段，保留派生 `Debug`。

---

## 5. 是否改变电路 / 承诺语义

**没有。** 改动仅限 `Debug` 实现、必要的 `use` 导入、注释与新增测试：

- Poseidon 输入未变：`C_Q = H(D_Q, c_E, c_D, c_R, B, ρ_Q)` 六个字未改；
  `Aggregate::commitment`、`FullWitness::c_q` 未改。
- 公开实例结构未变：`instance()` 仍为 7 项
  `[old_root, new_root, C_event, version_old, version_new, C_Q_old, C_Q_new]`，顺序与内容未改。
- 电路约束未改：`configure` / `synthesize` 未触碰；`q_arith` / `q_policy` / `q_range` /
  `q_old_leaf` / `q_bitdec` 等门未改。
- 状态转换与随机数语义未变：`Oracle::register` / `revoke`、`fresh_blinding()`（OS CSPRNG）、
  `build_witness_for_step` 的 before/after 双 Oracle 逻辑未改。

`git diff --stat`：仅 `src/full_circuit.rs` 与 `src/model.rs` 两个文件变更；
逐 hunk 复核确认上述语义项零改动。

---

## 6. 回归结果

| 检查 | 结果 |
| --- | --- |
| `cargo fmt --check` | exit 0，无输出 |
| `cargo test`（debug） | **72 passed / 0 failed**（F1.4 为 68 + 新增 4） |
| `cargo test --release` | **72 passed / 0 failed** |
| F1.3 两条策略负例 | 仍存在且通过：`f13_policy_cross_issuer_export_delete_conflict_rejected_by_circuit`、`f13_policy_budget_overflow_rejected_by_circuit` |
| F1.4 六条生命周期测试 | 仍存在且通过：公开实例不含盲因子、错误旧/新盲因子被拒、同聚合不同盲因子承诺不同、转换轮换盲因子、rebuild 复用持久盲因子 |
| F1.4 枚举攻击入口 | `src/bin/f14_enum_attack.rs` 未删除、未弱化；原证据 `f14_attack_output.txt` 仍为 496,213 次全空间零匹配、正确 ρ 可打开承诺 |

原始日志 / 退出码见同目录：
`f14_1_test_output.txt`、`f14_1_test_exit_code.txt`、`f14_1_release_test_output.txt`、
`f14_1_release_test_exit_code.txt`、`f14_1_fmt_check.txt`、`f14_1_fmt_check_exit_code.txt`。

---

## 7. 仍然未覆盖 / 不在本轮范围

- 本轮只针对**常规 Rust `Debug` 输出路径**。以下不属于 Debug 派生，未在本轮处理：
  - 显式 `println!`/`eprintln!` 中直接手写打印 `state.aggregate_blinding` 或 `w.to_repr()`：
    当前代码未发现此类调用；未来新增代码需人工遵守。
  - panic 消息中若第三方库或其自身把 witness 值拼进字符串（非本项目 `Debug` 实现）。
  - 序列化（serde）、tracing 结构化日志、core dump / 内存转储、供应链日志：
    本仓库未使用这些通道。
- 明确**不在本轮范围**（留待后续系统信任模型讨论）：存储加密、密钥恢复 / 轮换协议、
  检查点认证与共识、递归证明、Pedersen 承诺、电路深度扩展、性能重跑。
- 不声称：形式化隐藏性证明、完美前向保密、或"所有可能日志通道均无泄露"。
  结论限定为"已覆盖的常规 `Debug` 路径不再泄露盲因子"。

---

## 8. 通过标准对照

- [x] 门禁通过，独立分支，父提交 = 固定基线 `365e083c`
- [x] `AgentState` / `FullWitness` / `Oracle` 不再泄露盲因子
- [x] 明确的正向（保留非敏感字段）/ 负向（不含盲因子 hex 与 Debug 形式）Debug 测试
- [x] 电路、承诺、公开实例语义不变
- [x] Debug 与 Release 测试均通过（72/72）
- [x] 报告、原始日志、退出码齐全
- [x] 提交并推送，远端 SHA 一致，工作区 clean（见提交记录）

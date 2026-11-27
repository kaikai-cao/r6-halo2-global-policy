# R6-F1.4.1-R1 输出脱敏范围修正报告

> **验收更正（2026-11-27）：** 本报告 §8「判定：F1.4.1 修正后关闭」已被后续核查推翻。
> 核查发现 `GrantRecord` / `Aggregate` / `RegistryEvent` 等类型仍派生 `Debug`，
> 且 `AgentState.records` / `AgentState.aggregate` 是 `pub`，调用方可直接
> `println!("{:?}", state.records)` 绕过本报告的脱敏。R1 的"关闭"判定不再作为验收依据；
> 以 `F14_1_R2_REMAINING_DEBUG_BYPASS_FIX.md` 为准。本报告保留原文作历史记录。

- 仓库：`kaikai-cao/r6-halo2-global-policy`
- 分支：`r6-f1-4-1-blinding-output-hardening`（同一分支追加修正提交，不重开阶段）
- 初版提交：`500f8546c240bed59cba2edc0c1ff19f421f55ff`
- 任务性质：定向修正，**不改电路语义 / Poseidon 输入 / 公开实例 / 状态转换**
- 日期：2026-11-27

---

## 1. 为什么要修正

初版 F1.4.1 把盲因子（`aggregate_blinding`、`r_q_old`、`r_q_new`）改成了 `<redacted>`，
但把其余字段改成了**明文十进制或 field hex** 输出：

| 对象 | 初版 Debug 输出 | 问题 |
| --- | --- | --- |
| `AgentState` | `tag`(hex)、`aggregate`(=c_E,c_D,c_R,B)、`version`、`records` 数 | 暴露了研究要隐藏的聚合值与 agent tag |
| `Oracle` | `agent_tags`(排序 tag hex 列表)、`agents`(逐 AgentState) | 间接暴露全部 agent tag 与聚合值 |
| `FullWitness` | `id`/`issuer`/`tag`/`action`/`budget`/`epoch`、`aggregate_old`/`aggregate_new`、`version`、path 长度 | `FullWitness` 是私有 witness 容器；字段由秘密改为 hex 明文不等于脱敏 |

初版新增的 4 个测试只验证了"盲因子未输出"，没有验证其他私有字段未输出。
因此初版报告 §3「保留非敏感调试信息」的判断不成立，**F1.4.1 初版未通过验收**。
本次修正只回答一个问题：**私有授权状态是否会通过常规 Debug 输出泄露？**——现在答案必须为否。

---

## 2. 修正后的 Debug 输出

| 对象 | 修正后输出 | 依据 |
| --- | --- | --- |
| `AgentState` | `tag: <redacted>`、`version: n`（公开实例字段）、`records_len: n`（数量）、`aggregate: <redacted>`、`aggregate_blinding: <redacted>` | 聚合值 `(c_E,c_D,c_R,B)`、tag、记录内容、盲因子全为私有，不打印值；仅保留公开 version 与结构数量 |
| `Oracle` | `agent_count: n` | agent tag 标识被隐藏的 agent，内部状态全私有；只保留数量 |
| `FullWitness` | `inner_path_len`、`outer_path_len`、`old_leaf_override_present` | 该结构是私有 witness 容器；所有字段值（事件字段、新旧聚合、版本、记录 epoch、盲因子、SMT sibling）均不打印，只保留路径长度与 override 是否存在 |

`FullCircuit` 仍派生 `Debug`，其 `witness: Option<FullWitness>` 递归到已脱敏的
`FullWitness::fmt`，由嵌套测试实测确认安全。`SeqStep`（`f12.rs`）同理。

不再有任何对象把私有字段的 hex 当作「安全的调试信息」输出。`REDACTED` 常量保留，
用于可精确断言的脱敏标记；`field_to_hex` 仍用于测试中的负向断言（不再用于生产 Debug 输出私有字段）。

---

## 3. 测试：完整秘密字段负向断言

初版 4 个测试被替换为 4 个 R1 测试，全部使用**固定、可辨识**的测试值（无 RNG、无概率判断），
同时覆盖 `{:?}`、`{:#?}` 与嵌套对象：

| 测试 | 覆盖 |
| --- | --- |
| `f14_1_r1_agent_state_debug_hides_all_private_fields` | `AgentState` 单行 / 多行 Debug |
| `f14_1_r1_oracle_debug_hides_tags_and_internal_states` | `Oracle` 单行 / 多行 Debug |
| `f14_1_r1_full_witness_debug_hides_all_private_fields` | `FullWitness` 单行 / 多行 Debug |
| `f14_1_r1_full_circuit_nested_debug_hides_all_private_fields` | `FullCircuit` 嵌套 witness 的单行 / 多行 Debug |

断言方式（辅助函数 `assert_fields_hidden` / `assert_private_fields_hidden`）：

1. 对每个 F 类型私有字段（tag、blinding、record id/issuer、SMT sibling path），断言渲染串既不含其
   `field_to_hex` 十六进制值，也不含其 `format!("{:?}", ·)` 形式。
2. 对每个 u64 私有字段（budget、epoch、各 c_E/c_D/c_R/B、version、record_epoch、kind/action），
   断言渲染串不含其十进制值字符串。`action`/`status` 因取值 1 会与结构字段 `records_len: 1` 冲突，
   改为断言其**字段名**不出现。
3. 断言结构 token 仍存在（`AgentState`/`version`/`records_len`、`Oracle`/`agent_count`、
   `FullWitness`/`inner_path_len`/`outer_path_len`/`old_leaf_override_present`），
   证明脱敏不是靠删空输出实现。
4. 对 `Oracle` 额外断言输出中不含 `agent_tags` 与 `AgentState` 字符串（tag 列表与内部状态不得打印）。

`FullWitness` 的 pinned 夹具把所有字段设为互不相同的固定值（id=101001、issuer=102002、
tag=103003、budget=104004、r_q_old=116016、r_q_new=117017、override=120020 等），
因此任何字段值若被打印都会被对应断言精确捕获，不依赖随机碰撞。

> 修正过程中两个测试首次失败并由测试设计问题定位（非实现缺陷）：小常量 1 与 `records_len: 1`
>  collide 造成误报；`Oracle` 夹具 budget 超过 `BUDGET_MAX=100` 被状态机拒绝。均已修正。

---

## 4. 语义未变（逐 hunk 核对）

本次修正仅涉及 `src/model.rs` 与 `src/full_circuit.rs` 的 `Debug` 实现、相关 `use` 与测试：

- Poseidon 承诺输入未变：`C_Q = H(D_Q, c_E, c_D, c_R, B, ρ_Q)` 六字输入未改；
  `Aggregate::commitment`、`FullWitness::c_q` 未改。
- 公开实例结构未变：`instance()` 仍为 7 项
  `[old_root, new_root, C_event, version_old, version_new, C_Q_old, C_Q_new]`。
- 电路约束未变：`configure` / `synthesize` 与各 gate 未触碰。
- 状态转换 / 随机数语义未变：`register` / `revoke` / `fresh_blinding()` / `build_witness_for_step` 未改。
- F1.3 策略负例、F1.4 六条生命周期测试、F1.4 枚举攻击入口均未删除或弱化。

`git diff` 复核：改动仅为 Debug impl / 导入 / 测试 / 报告，无电路或承诺语义变更。

---

## 5. 回归结果

| 检查 | 结果 |
| --- | --- |
| `cargo fmt --check` | exit 0 |
| `cargo test`（debug） | **72 passed / 0 failed** |
| `cargo test --release` | **72 passed / 0 failed** |
| 4 个 R1 新测试 | 全部通过（含嵌套与 `{:#?}`） |
| F1.3 两条策略负例 | 仍存在、通过 |
| F1.4 六条生命周期测试 | 仍存在、通过 |
| F1.4 枚举攻击入口 | `src/bin/f14_enum_attack.rs` 未删除、未弱化 |

原始日志 / 退出码：同目录 `f14_1_test_output.txt`、`f14_1_test_exit_code.txt`、
`f14_1_release_test_output.txt`、`f14_1_release_test_exit_code.txt`、
`f14_1_fmt_check.txt`、`f14_1_fmt_check_exit_code.txt`（本次修正后重跑覆盖）。

---

## 6. 边界与判定

- 本阶段**不是**新增密码学安全性证明，也不是电路/承诺构造的改动；它是对输出隐私边界定义
  不完整的一次定向修正。
- 覆盖范围仍限于**常规 Rust `Debug` 路径**：显式手写 `println!` 打印字段值、serde、tracing
  结构化日志、core dump / 内存转储不在本轮范围，当前代码未发现此类泄露调用。
- 不声称形式化隐藏性，不声称"所有日志通道无泄露"。
- 明确不扩展到：存储加密、密钥恢复 / 轮换、检查点认证与共识、递归证明、Pedersen、深度扩展、
  性能重跑。

**判定：F1.4.1 修正后关闭。** 私有授权状态不再通过常规 Debug 输出泄露，且电路、承诺、
公开实例与状态转换语义未变。下一步进入 F1.5，集中评估研究贡献、最接近相关工作与真实性能成本。

# F1.5-B 现有实验真实性能审计

- 基线：`b13f24d`（R6-F1.4.1-R2）
- 分支：`r6-f1-5-research-evaluation`
- 性质：**不跑新实验**，只审计已有 CSV / 日志 / benchmark 源码
- 证据逐项出处见 `PERFORMANCE_DATA_INDEX.md`
- 日期：2026-11-27

约定：**[原始]** = CSV/日志/源码直接可读；**[报告]** = 既有报告转述；**[推断]** = 审计推论。
本文不把"单步证明链"写成递归证明，不把 host 侧一致性测试写成电路层证明，不把工程原型写成部署系统。

---

## 1. 成本分解表

| 成本项 | 已有数据 | 测量是否稳定/口径 | 结论 |
|---|---|---|---|
| Keygen | F1.2: 38,925 ms；F1.4: 45,873 ms | 各仅 1 次测量；电路结构不同（advice 44→46） | 只能说明量级 ~40 s；**无方差数据**，不可声称稳定或可复现 [原始+推断] |
| Witness construction | 1–8 ms（N=2..16，REGISTER/REVOKE） | release；含从 `before`/`after` 重建 inner+outer SMT 并取路径 | 包含完整状态查询与路径生成，但**不是增量缓存路径**（见问题1）[原始] |
| State update (Oracle) | **无独立计时数据** | benchmark 中 `after.register/revoke` 在计时块之外（`src/bin/bench_f12.rs:82-98`） | **未测量** Oracle 更新耗时；这是证据缺口 [原始] |
| Full rebuild | 1–4 ms（N=2..16） | release；`rebuild(&after)` 完整重建双层 SMT | 确实重建全部 agent 和 record [原始] |
| Prove | F1.2: 15,186–16,724 ms；F1.4: 16,902–21,101 ms | 单一 release build；`create_proof` 单次调用计时 | debug/release 未混用（正式数据均 release）；F1.4 后**未重跑 N 扫描** [原始+报告] |
| Verify | F1.2: 238–247 ms；F1.4: 241–315 ms | 单次 `verify_proof`、`SingleVerifier`；单步证明 | 单步，非多步/聚合验证 [原始] |
| Proof size | F1.2: 9,472 B；F1.4: 9,792 B | 每样本 `proof.len()`，`distinct_proof_sizes=1` | 固定电路下与 N 无关（F1.2 数据）；F1.4 增 320 B 来自两条私有盲因子列；证明字节即 transcript finalize 的全部数据 [原始] |
| Multi-step | 4 步链，keygen 一次；prove 16.9–21.1 s/步 | 4 个独立 proof + host 侧公开输入衔接断言 | **多个独立证明，非递归 SNARK** [原始] |

**总时间口径**：`T_chain(n) = Σᵢ(T_prove,i + T_verify,i)`，不含 keygen（一次性）。以 F1.4 四步为例，prove+verify 合计约 4×(17–21 s + 0.24–0.32 s) ≈ 69–85 s；加 keygen 45.9 s 则首次约 115–131 s。[推断，基于 `results/f12_chain_output.txt:27-35`]

---

## 2. 三个必答问题

### 问题 1：当前所谓"增量更新"究竟增量在哪里？

结论：**"增量"只存在于电路的证明对象与算术更新规则层面；host 侧的数据结构和 witness 生成没有任何增量缓存，完整重建同时进行。**

逐项区分：

- **电路只处理单次局部转换**：是。`FullCircuit` 接收一个 `FullWitness`，证明一条 REGISTER/REVOKE 事件下 old→new 的承诺衔接；不是对 n 步历史的单次证明。[原始 `src/full_circuit.rs`、`src/bin/f12_chain.rs:5-7`]
- **witness 生成是否使用局部更新**：否。路径来自 `inner_tree_of(st0)` 与 `outer_tree_of(before)`，前者遍历该 agent 的**全部 records** 重建 inner SMT，后者遍历**全部 agents** 并各自重建 inner SMT 后才取 outer 路径。[原始 `src/f12.rs:28-46, 89-92`]
- **SMT 是否缓存中间节点**：否。`SparseMerkleTree` 只存 `leaves: HashMap` 与空子树哈希数组；`root()`/`path()` 每次递归调用 `root_subtree` 重算，`set()` 只插入叶。[原始 `src/smt.rs:54-139`]
- **Oracle 是否仍需完整遍历**：是。`state::rebuild()` 对每个 agent 新建 inner SMT、遍历其全部 records。[原始 `src/state.rs:41-69`]
- **完整重建 vs 局部更新的实际复杂度**：benchmark 中 witness 1–8 ms、rebuild 1–4 ms，两者都随 N 缓慢增长；在当前 N≤16、深度 4 规模下差异在毫秒级，不构成可宣称的渐近优势。电路侧证明成本（16–21 s）比两者高 3–4 个数量级，是总成本的绝对主导。[原始 CSV + 推断]

**判定**：现有实验能证明"电路只证明单步转换且 witness/rebuild 可分别计时"，**不能证明"系统实现了增量 SMT 更新"或"证明成本随 N 次线性增长优于全量重建"**。论文中若用"incremental"，必须限定为"per-step circuit transition + host-side full recomputation for witness"，不能写成增量数据结构。[原始+推断]

### 问题 2：证明链的成本是多少？

设第 i 步证明耗时 `T_prove,i`、验证耗时 `T_verify,i`，则

```
T_chain(n) = Σ_{i=1}^{n} (T_prove,i + T_verify,i)
```

keygen 为一次性前置成本 `T_keygen`，不计入每步。

- F1.4 实测 4 步：prove = 21,101 / 18,959 / 16,980 / 16,902 ms，verify = 283 / 315 / 247 / 241 ms，proof 各 9,792 B，keygen 45,873 ms。[原始 `results/f12_chain_output.txt:27-35`]
- 4 步 `Σ(prove+verify)` ≈ 74.0 s；含 keygen ≈ 119.9 s。[推断，对上列数字直接求和]
- 复杂度：证明数与步数线性，验证者需保存并逐条验证 n 个证明；**没有证明大小聚合或递归折叠**，故 `T_chain` 随 n 线性增长，验证者存储也为 O(n) 个 proof。[原始+推断]

**验证者如何检查相邻步骤公开输入连续性**：`src/bin/f12_chain.rs:82-105` 在每一步证明前断言三项——
1. `w.global_root_old() == prev_new_root`
2. `w.c_q_old() == prev_new_C_Q`
3. `w.version_old == prev_version_new`

这三项都是**公开实例**值（`src/full_circuit.rs:203-211` 的 7 项中的 1/6/4 项），因此外部验证者可核对而无需私有 witness。但当前实现里这个检查是 `src/bin/f12_chain.rs` 中的 host 代码 `assert_eq!`，**不是验证器库自动强制、也不是电路约束**；若移植到真实系统，需由验证方独立实现该衔接检查，否则单独验证每步证明并不保证它们构成合法链。[原始+推断]

### 问题 3：随机化承诺的实际收益和代价是什么？

**攻击输入（F1.3 与 F1.4 相同）**：公开 C_Q（instance[5]）、公开 version（instance[3]）、固定域常数 D_Q。不需要 Poseidon 碰撞、不需要攻破 Halo2。[原始 `src/bin/f13_enum_attack.rs`、`src/bin/f14_enum_attack.rs:28-36`、`results/f13_attack_output.txt:15-16`]

**枚举空间**：c_E, c_D, c_R ∈ 0..=16，B ∈ 0..=100，上界 17³×101 = 496,213。[原始 `src/bin/f14_enum_attack.rs:55-79`]

**修复前后差异**：

| | F1.3（version 当 r_Q） | F1.4（秘密 ρ_Q） |
|---|---|---|
| 构造 | C_Q = H(D_Q, c_E, c_D, c_R, B, version) | C_Q = H(D_Q, c_E, c_D, c_R, B, ρ_Q) |
| 尝试次数 | 29,220（policy-pruned） | 496,213（全空间） |
| 耗时 | 2,913 ms | 78,270 ms |
| 结果 | 恢复 (1,0,0,30)，与真值一致 | 零匹配；正确 ρ 可打开承诺 |

[原始 `results/f13_attack_output.txt`、`results/f14_attack_output.txt`]

**随机数生成与生命周期**：生产路径由 OS CSPRNG 生成（`SysRng`，`src/model.rs:191-195`），作为 `AgentState.aggregate_blinding` 持久化；rebuild 复用而不重采样（`src/state.rs:54-56`）；witness 从 before/after 两个快照分别取 r_q_old/r_q_new（`src/f12.rs:128-129`）；电路新增两条私有 advice 列绑定 ρ，公开实例仍 7 项且不含 ρ。[原始]

**现有实验能证明什么**：
- 能证明：在**给定的小范围枚举空间**内，旧构造可被公开信息恢复真值，新构造的同一种枚举不再命中；电路拒绝错误的 ρ；正确 ρ 能打开承诺。[原始]
- 不能证明：ρ 的密码学隐藏性（无形式化论证或标准假设下的证明）；对**其他攻击**（侧信道、内存、状态维护者泄露、非枚举式反演）的抵抗；ρ 在真实多进程/持久化/备份/恢复场景的生命周期正确性（只有单进程与测试固定种子）；"78.27 秒未命中"只是**这一次枚举的失败**，不是隐藏性证明。[原始+推断]

**代价**：证明大小 +320 B（9,472→9,792）、电路多两条 advice 列、keygen 从 38,925→45,873 ms（但两次数值跨版本，不可严格归因）、prove 中位从 ~15–16 s 到 ~17–21 s（同样跨版本、未受控对比）。**未做同电路受控 A/B 性能实验**，故成本差异的量级可信、精确归因不可信。[原始+推断]

---

## 3. 审计结论

1. 现有证据支持"单步电路转换证明 + host 侧可分别计时的 witness/rebuild"，**不支持**"增量 SMT 数据结构"或"证明成本与 N 无关的端到端系统"。
2. 证明链是 n 个独立证明，成本线性累加；连续性靠外部 host 断言检查，不是电路/递归强制。
3. 随机化承诺修复了一个已实证的枚举泄露，代价是 modest 的证明大小与电路规模增长；但隐藏性无形式化保证，攻击复测仅在受限枚举空间内有说服力。
4. 最大的性能证据缺口：F1.4 随机化后**未重跑正式 benchmark**，所以"成本随 N 的变化"只有旧构造数据；Oracle 状态更新耗时从未单独测量。任何论文性能表必须重跑并明确版本。

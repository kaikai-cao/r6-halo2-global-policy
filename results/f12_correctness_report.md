# R6-F1.2 增量状态正确性与修复后成本评估报告

- 阶段：R6-F1.2（在 F1.1 soundness 修复之上，不动 `main`，不递归，不扩电路规模）
- 仓库：`kaikai-cao/r6-halo2-global-policy`
- 固定基线：`1ed923e18ce4f8ffe9c341c0c1a9813254f6b0d5`（F1.1 修复提交，`r6-f1-soundness-fix`）
- 目标分支：`r6-f1-incremental-evaluation`
- 评估日期：2026-11-27
- 电路：Halo2 0.4 / Pallas / Poseidon，深度 Inner=4、Outer=4（各 16 槽），K=14

---

## 0. 本轮回答的两个问题

1. 多发行者对同一 Agent 连续 REGISTER/REVOKE 后，增量状态转换结果是否始终与完整状态重建一致？——**是**：21 步连续转换，每步 8 项一致性全通过。
2. 固定深度 Halo2 电路中，授权集合规模 N 对 witness 构造、keygen、prove、verify、proof size 的影响？——见 §6：**证明成本（proof size / prove / verify / 电路结构）基本不随 N 变化**；**witness 与 rebuild 宿主成本随 N 增长**。

本轮**不**宣称：递归 SNARK、生产级全局授权注册表、相对已有 ZK set-update 方案的性能优势、256 槽覆盖。

---

## 1. 三个必须遵守的研究边界（用户强调）

1. **单步证明，不是递归证明。** 电路只证明单个 REGISTER/REVOKE 转换。连续证明链通过**公共输入衔接**（`new_global_root`/`C_Q_new`/`version_new` → 下一步对应 old 值）逐步链接，依赖外部验证器/Registry 逐步验证。本轮**未实现**递归 SNARK，链的正确性依赖外部执行者。
2. **Genesis 是系统假设。** Oracle 在第一次注册时创建 Agent；电路更新的是**已存在 Agent 状态中的一个授权叶**。因此链与基准场景均以"host 侧显式初始化的 Agent"为起点（至少一次 register 已落地），该初始化**未经电路证明**，不计入 ZK 转换。见 §5。
3. **固定电路成本 ≠ 端到端成本。** `SparseMerkleTree` 用 leaves map，`root_subtree()` 递归扫描子树；它不是持久化缓存节点树。本轮把三类成本**分开报告**：Halo2 证明成本、witness/path 构造成本、`state::rebuild()` 完整重建成本（§6）。**不**把路径 fold 哈希次数等同于端到端状态维护时间，**不**因约束数固定就宣称系统整体成本与 N 无关。

---

## 2. 固定参数与实验对象

| 参数 | 值 |
|---|---|
| 基线 commit | `1ed923e` |
| 目标分支 | `r6-f1-incremental-evaluation` |
| Inner / Outer 深度 | 4 / 4（各 16 槽） |
| K / domain | 14 / 16384 |
| 域 | Pallas Base，Poseidon，域分离标签 |
| 事件类型 | REGISTER / REVOKE（电路 kind=1/2） |
| 策略 Φ | EXPORT 与 DELETE 互斥，且预算总和 ≤ 100 |
| 公开输入（7 域元） | old_global_root, new_global_root, C_event, version_old, version_new, C_Q_old, C_Q_new |
| 索引规则 | `index_of(id)` = 规范字节低 4 位 = `id mod 16`；方向位 = `(index>>level)&1`，电路内 64-bit 分解绑定 |

---

## 3. 阶段 A：多发行者状态序列（A1 / A2 / A4）

### 3.1 序列设计
- Agent tag 固定 = 7；issuer ∈ {10, 11, 12}（3 个发行者）。
- 初始授权全为 EXPORT，budget=5；grant_id 取 1..16，低 4 位索引 1..15 与 0 全部唯一（深度 4 无碰撞）。
- Genesis（host 侧初始化）：register id=1（issuer 10），不证明。
- 其后 21 步被接受转换：多次 REGISTER → REVOKE → 再 REGISTER → 再 REVOKE；每步 version+1。

### 3.2 每步检查项
version 递增、active EXPORT/DELETE 计数、revoked tombstone 计数、active 预算总和、`grant_id` 不重复（含 tombstone）、策略恒成立、聚合与独立重算一致，以及 8 项增量 vs 重建根一致性：
`inner_root(old/new)`、`aggregate C_Q(old/new)`、`agent_leaf(old/new)`、`global_root(old/new)`。

**结果：21/21 步全部通过。** 原始逐行数据：`results/f12_sequence_results.csv`。末尾摘要：
`SEQUENCE_SUMMARY steps=21 all_consistency_ok=true all_policy_agg_ok=true`。

示例（step 20、21 的增量根 == 重建根）：

| step | 类型 | id | version | c_e | c_r | b | incremental_inner_new == rebuilt_inner_new | incremental_global_new == rebuilt_global_new |
|---:|---|---:|---:|---:|---:|---:|:---:|:---:|
| 20 | REGISTER | 16 | 20→21 | 11 | 5 | 55 | ✓ (`0x0aaa…c61`) | ✓ (`0x3466…0ac`) |
| 21 | REVOKE | 1 | 21→22 | 10 | 6 | 50 | ✓ (`0x2a40…9a4`) | ✓ (`0x19fa…37f`) |

撤销一个 issuer 的授权不会错误清除其他 issuer 的同类计数：c_e 按 ACTIVE EXPORT 实际计数递减，c_r 单调递增（tombstone 保留）；聚合由 `recompute_aggregate()` 独立重算逐位相等。

### 3.3 A2 策略边界（保留错误原因）
| 场景 | 结果 | 错误原因 |
|---|---|---|
| EXPORT 与 DELETE 互斥 | 拒绝 | `POLICY_VIOLATION` |
| 预算总和恰好 = 100 | 接受 | — |
| 预算总和 > 100 | 拒绝 | `POLICY_VIOLATION` |
| 撤销后预算正确减少 | 通过（50→20） | — |
| 撤销后 tombstone 仍占 grant_id | 拒绝复用 | `DUPLICATE_GRANT_ID` |
| Agent 间状态独立 | 通过（2/4 Agent 场景逐轮验证） | — |

---

## 4. 阶段 A：多 Agent 场景（A3）

- 构造 2 Agent（tag 7、8）与 4 Agent（tag 7、8、9、10）；不同 tag，各 Agent 授权集合独立，tag 低 4 位索引互不冲突。
- 每个 Agent 也用多个 issuer（10+j）。
- 逐轮对 Agent 更新，每步检查：8 项增量 vs 重建一致性、global root 与完整重建相等、其他 Agent 聚合不变。
- **结果：2 Agent 与 4 Agent 全部通过**；tag 索引唯一性断言通过。

---

## 5. 阶段 B：连续真实证明链

### 5.1 真实 proof 链（一条 4 步链，含 REGISTER 与 REVOKE）
- 一次 keygen，4 步各自真实 `create_proof` → `verify_proof`，全部 `VERIFY_OK`。
- 公共状态衔接逐步断言：上一步 `new_global_root ==` 下一步 `old_global_root`；`C_Q_new == C_Q_old`；`version_new == version_old`。
- 每步 proof = 9472 bytes；release prove 15.8–16.0s，verify 226–243ms，keygen 38461ms。

| 链步骤(全局 step) | 类型 | id | version | proof | prove | verify | 衔接 |
|---:|---|---:|---:|---:|---:|---:|:---:|
| 2 | REGISTER | 3 | 2→3 | 9472B | 15963ms | 243ms | ✓ |
| 3 | REGISTER | 4 | 3→4 | 9472B | 15953ms | 226ms | ✓ |
| 4 | REVOKE | 2 | 4→5 | 9472B | 15848ms | 239ms | ✓ |
| 5 | REGISTER | 5 | 5→6 | 9472B | 15973ms | 242ms | ✓ |

- 额外 standalone REVOKE proof：`REVOKE_STANDALONE step=4 proof_bytes=9472 VERIFY_OK`（F1.1 回归对等）。
- 原始日志：`results/f12_chain_output.txt`；摘要 `CHAIN_SUMMARY steps=4 proofs_verified=4 RESULT=PASS`。
- **说明**：这是 4 份独立单步证明，靠公共输入链接，不是递归证明。外部验证器必须逐步验证，链才成立。

### 5.2 Genesis 边界记录
- 起点：tag=7 上已由 host 注册 id=1（version=1，初始 inner root/C_Q/global root 见 CSV step 1 的 old 状态）。
- 该初始化**未生成电路证明**，是明确的系统假设；电路只证明其后的转换（step 2 起）。
- 当前电路无法表示"新 Agent 首次注册 / 空状态初始化"作为 ZK 转换；本轮**记录为协议边界，未擅自扩展电路**。

---

## 6. 阶段 C：修复后性能基准（Release）

### 6.1 规模与操作
- REGISTER：state 已有 N-1 个 active，新增至 N；N ∈ {2,4,8,12,16}。
- REVOKE：state 已有 N 个 active，撤销其一；N ∈ {1,4,8,12,16}。
- 每规模 3 个确定性 seed（20261130/31/32），共 30 份有效证明样本，全部 verify 成功，0 失败。
- grant_id 低 4 位无冲突；预算合法（全 EXPORT、每笔 5，16 笔=80≤100）。

### 6.2 汇总表（中位数；最小–最大见 CSV）
| 操作 | N | witness ms | rebuild ms | prove ms | verify ms | proof B |
|---|---:|---:|---:|---:|---:|---:|
| REGISTER | 2 | 1 | 1 | 15682 | 245 | 9472 |
| REGISTER | 4 | 2 | 1 | 16053 | 246 | 9472 |
| REGISTER | 8 | 3 | 2 | 15926 | 241 | 9472 |
| REGISTER | 12 | 5 | 3 | 15186 | 238 | 9472 |
| REGISTER | 16 | 6 | 3 | 15979 | 239 | 9472 |
| REVOKE | 1 | 2 | 1 | 16542 | 238 | 9472 |
| REVOKE | 4 | 3 | 1 | 16724 | 238 | 9472 |
| REVOKE | 8 | 2 | 1 | 15610 | 238 | 9472 |
| REVOKE | 12 | 5 | 3 | 16317 | 241 | 9472 |
| REVOKE | 16 | 7 | 3 | 15961 | 247 | 9472 |

完整 min/max/中位数：`results/f12_benchmark.csv`；每样本原始行：`results/f12_benchmark_raw.txt`。

### 6.3 电路结构元数据（pinned VK 解析，修复后）
- K=14，domain=16384
- num_fixed_columns=14，num_advice_columns=44，num_instance_columns=1，num_selectors=12
- 相比基线 `022ef5e`（fixed=12/advice=41/selectors=11）增加，来自 F1.1 旧叶绑定 gate 与 64-bit 分解列。
- keygen 只执行一次（38925ms），**未**重复计入每次 prove。

### 6.4 结论（严格限定）
- **固定深度下**：proof size 恒 9472B，prove 中位数约 15.2–16.7s，verify 约 238–247ms，gate 结构固定 —— 电路证明成本在该原型范围内**基本不随 N 变化**。
- **宿主侧**：witness 构造从 1ms（N=2）增至 6–7ms（N=16），rebuild 从 1ms 增至 3ms；随 N 增长趋势存在，但当前 `SparseMerkleTree` 非持久化缓存节点树，该数字仅反映本原型的递归扫描实现。
- **不宣称**端到端成本与 N 无关；**不宣称**相对全量重建后一次性证明的优劣（本轮未做该对比实验）。
- REGISTER vs REVOKE：prove/verify 差异在噪声范围内；REVOKE witness 需额外读取旧叶 commitment，witness 构造略高。

### 6.5 Release 环境
见 `results/f12_environment.txt`：Rust 1.98.1，stable-x86_64-pc-windows-gnu，Intel i7-14700，32GB RAM，opt-level=3，`RAYON_NUM_THREADS` 未设置（默认）。依赖：halo2_proofs 0.4.0 / gadgets 0.6.0 / poseidon 0.2.0 / pasta_curves 0.6.0 / ff 0.14.0 / group 0.14.0 / rand 0.10.4。

---

## 7. 回归与产物
- `cargo fmt --check`：exit 0。
- `cargo test -- --nocapture`：**60 passed / 0 failed**（F1.1 的 55 项全部保留 + 新增 5 项），退出码 0。
- `git diff --check`：见提交前核验。
- 新增测试：`f12_a1_a4_sequence_consistency`、`f12_a2_policy_boundaries`、`f12_a3_multi_agent_consistency`、`f12_b_chain_witness_linkage_and_mockprover`、`f12_genesis_boundary_is_explicit`。

## 8. 尚未解决的问题（不隐藏）
1. **递归证明未实现**：连续链依赖外部逐步验证，无递归 SNARK；累计成本 vs 全量重建后一次性证明的对比**未做**。
2. **Genesis 非电路证明**：新 Agent 首次注册/空状态初始化仍为系统假设，当前电路无法表示。
3. **规模限制**：深度固定 4（16 槽），未覆盖 256 槽；多 Agent 与多 grant 均受 16 唯一索引约束。
4. **宿主树非持久化**：`root_subtree()` 递归扫描 leaves map，witness/rebuild 成本数字只反映原型实现，不代表优化后的状态维护成本。
5. **无正式 soundness 证明**：本轮承接 F1.1 的约束层 + 负向测试证据，不构成形式化安全证明。
6. **电路内 Ed25519 / 共识 / 检查点认证 / 任意 255 位 witness 分解**均未实现（延续 F1.1 边界）。

---

## 9. 最终判定
- 正确性门槛（A–D）：**通过**（21 步一致性、多发行者语义、2/4 Agent、4 步真实证明链含 REVOKE）。
- 性能门槛（E–F）：**通过**（REGISTER/REVOKE 5 档规模、每档 3 seed、30 份有效证明全 verify）。
- 回归门槛（G–H）：**通过**（60/60，原始数据/环境/失败记录齐全，本轮 0 失败样本）。
- **F1.2 完成。** 本阶段只回答"当前原型的多步一致性与修复后成本"，不证明论文创新性，不扩大电路规模；为下一阶段与已有动态集合/ZK set-update 方案的公平比较提供基线数据。

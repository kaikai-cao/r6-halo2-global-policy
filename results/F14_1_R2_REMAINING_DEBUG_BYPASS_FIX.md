# R6-F1.4.1-R2 剩余 Debug 绕过路径修正报告

- 仓库：`kaikai-cao/r6-halo2-global-policy`
- 分支：`r6-f1-4-1-blinding-output-hardening`（同一分支追加修正提交，不重开阶段）
- 基线：`56bb1fc4d04d88080cb9752eb1b2f52b90405b8e`（R1）
- 任务性质：定向修正，**不改电路语义 / Poseidon 输入 / 公开实例 / 承诺计算 / 状态转换**
- 日期：2026-11-27

---

## 1. 为什么要再修正

R1（`56bb1fc`）已把 `AgentState`、`Oracle`、`FullWitness` 改为手写脱敏 `Debug`。
但用户核查发现同类绕过路径仍然存在：`AgentState.records` 与 `AgentState.aggregate`
是 `pub`，而它们的值类型 `GrantRecord`、`Aggregate`（以及 `RegistryEvent`）仍派生 `Debug`。
因此下列调用会绕过 R1 的脱敏：

```rust
println!("{:?}", agent_state.records);   // 直接打印 Vec<GrantRecord>，含 id/issuer/tag/action/budget/epoch/status
println!("{:?}", agent_state.aggregate); // 直接打印 Aggregate，含 c_E/c_D/c_R/B
println!("{:?}", registry_event);        // 事件对象含 id/issuer/tag/action/budget/kind
```

用户给出的验收标准：**任何一个公开可访问的授权状态数据结构，都不能因为调用普通 `Debug` 就泄露私有字段。**

## 2. 修正范围（全部是 Debug 实现，不动语义）

按上述标准对全仓 `pub` 数据结构做了一次彻底核对，把**所有**持有私有授权字段
却仍派生 `Debug` 的类型一并改为手写脱敏实现。除用户点名的三个类型外，
核对中另外发现六个同类 pub 容器（witness / 树 / 承诺结构），按同一规则处理。

| 类型 | 所在文件 | 修正前 | 修正后 Debug 输出 |
|---|---|---|---|
| `GrantRecord` | `model.rs` | 派生（泄露 7 个字段） | 全字段 `<redacted>` |
| `Aggregate` | `model.rs` | 派生（泄露 4 个聚合值） | 全字段 `<redacted>` |
| `RegistryEvent` | `model.rs` | 派生（泄露 id/issuer/tag/action/budget/kind） | 全字段 `<redacted>` |
| `AggWitness` | `agg_circuit.rs` | 派生（泄露 11 个私有值） | 全字段 `<redacted>` |
| `StepWitness` | `transition_circuit.rs` | 派生（泄露 20 个私有字段） | 全字段 `<redacted>` |
| `SeqStep` | `f12.rs` | 派生（泄露授权字段 + 根 + witness） | 保留 step 序号、3 个 bool 检查结果、consistency 摘要；其余全 `<redacted>` |
| `PathCircuit` | `path_circuit.rs` | 派生（泄露 leaf + sibling 路径） | 保留 path_len、expected_root_is_some；leaf/路径全 `<redacted>` |
| `StateCommitments` | `state.rs` | 派生（泄露 tag / inner_root / C_Q / global_root） | 保留两个向量长度；所有值 `<redacted>` |
| `SparseMerkleTree` | `smt.rs` | 派生（泄露全部叶承诺与内部哈希） | 保留 depth/slots/leaves_len/empty_len；所有哈希 `<redacted>` |

`FullCircuit` / `StepCircuit` / `AggCircuit` 仍派生 `Debug`，但它们内嵌的 witness
容器已脱敏，递归调用的是上述脱敏实现，已在测试中验证不泄露。

### 保持派生的类型（经核对不含私有授权字段，明确不改）

- `EventKind`：仅公开枚举名 `Register` / `Revoke`，无授权字段。
- `ModelError`：`reason: String` 错误码。
- `ConsistencyCheck`：8 个 bool 检查结果。
- `AggConfig` / `FullConfig` / `StepConfig` / `PathConfig` / `PoseidonConfig`：只含 Halo2 `Column` / `Selector` / `TableColumn`。
- `stage_a::PoseidonCircuit`：非 pub 的玩具测试电路，仅含两个 `Value<F>` 测试输入，不是公开可访问的授权状态结构。

## 3. 测试如何证明不泄露

新增 10 个 `f14_1_r2_*` 测试（lib 测试从 72 → 82），全部用**固定值**做确定性断言，
不依赖随机数或概率：

- 三个用户点名类型各自 `{:?}` 与 `{:#?}` 负向断言：F 字段断言 field hex 与 `{:?}` 形式均不出现；u64 字段断言十进制值不出现；断言 `<redacted>` 标记存在。
- `f14_1_r2_pub_field_bypass_still_hides_secrets`：直接对 `state.records` 与 `state.aggregate` 做 `{:?}` / `{:#?}`，证明 R1 的 pub 字段绕过路径已封闭。
- 六个额外容器各一条负向测试；`AggWitness` / `StepWitness` 另断言 `AggCircuit` / `StepCircuit` 的嵌套派生 Debug 不泄露。
- `SeqStep` 测试遍历 `build_f12_sequence()` 产生的全部真实步骤，逐字段断言所需的 `<redacted>` 标记存在，且 `r_q_old` / `inner_path_len` 等 witness 内部串不出现。
- 正向断言保留：类型名、结构摘要字段（如 `path_len`、`leaves_len`、`step`、bool 检查结果）仍在输出中——没有靠删空输出蒙混。

## 4. 回归结果

| 检查 | 结果 |
|---|---|
| `cargo fmt --check` | exit 0 |
| `cargo test`（debug） | **82 passed / 0 failed**（469.71s） |
| `cargo test --release` | **82 passed / 0 failed**（55.94s） |
| 10 个 `f14_1_r2_*` 测试在两份日志中 | 均出现且通过 |
| F1.3 两条策略负例 / F1.4 生命周期测试 / F1.4.1-R1 测试 | 全部保留并通过 |

原始输出与退出码见 `results/f14_1_{test,release_test}_output.txt`、
`results/f14_1_{test,release_test,fmt_check}_exit_code.txt`、`results/f14_1_fmt_check.txt`。

## 5. 语义未变核对

对 `git diff -- src/*.rs` 逐 hunk 检查：改动仅为 `#[derive(Debug)]` → 手写 `impl fmt::Debug`
及新增测试函数。未出现 Poseidon 输入、domain tag、电路门、lookup、公开实例结构、
`commitment()` / `c_q()` 计算、`register` / `revoke` / `build_witness_for_step` 逻辑的任何改动。

## 6. 剩余边界（如实说明）

- 本轮只覆盖**标准 `Debug` trait**（`{:?}` / `{:#?}` 及其嵌套）。不覆盖手写 `println!` 直接拼接私有字段、serde / tracing / log 等其他序列化或日志通道、core dump 或进程内存。
- 不声称形式化隐藏性、完美前向安全或"所有输出通道无泄露"。
- 未扩展到存储加密、密钥恢复、检查点共识、递归证明、Pedersen——这些不在 F1.4.1 范围。

## 7. 判定

F1.4.1 的验收问题——**秘密盲因子与私有授权状态是否会通过常规 Debug 输出泄露**——
在 R1 + R2 两轮修正后答案为否：所有公开可访问的授权状态/witness 数据结构均不再通过
普通 `Debug` 输出私有字段；有明确的固定值正/负向测试；电路、承诺、公开实例与状态转换
语义零改动；debug 与 release 全量测试通过。本阶段关闭，进入 F1.5。

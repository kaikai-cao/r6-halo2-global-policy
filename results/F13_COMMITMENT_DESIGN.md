# F1.3 随机化聚合承诺设计（方案 A 最小修复候选，尚未实现）

## 0. 现状缺陷（已由枚举攻击实证）

当前所有链路都把 `version` 当作承诺盲因子：

- `Aggregate::commitment(r_q)` 接口允许任意 `r_q`，但
- `Oracle::commitment_of()` 传入 `F::from(state.version)`，
- `state::rebuild()` 传入 `F::from(agent.version)`，
- `FullWitness::c_q()` 第六个 Poseidon 输入是 `F::from(v)`（调用处传 `version_old/version_new`），
- 电路把 `version_old/version_new` 直接送进 `C_Q_old/C_Q_new` 的 Poseidon。

`C_Q` 与 `version` 都是公开实例元素，域分离常量 `D_Q` 是固定公开值。因此任何观察者都能枚举低熵聚合元组并恢复它（本轮攻击在 29220 次枚举、2.9 秒内恢复 `(c_E,c_D,c_R,B)=(1,0,0,30)`）。这不需要 Poseidon 碰撞，也不需要破解 Halo2 证明。

**结论：当前构造不隐藏聚合值。Halo2 的零知识性不隐藏公开输入；必须先让承诺本身具备隐藏性。**

---

## 1. 方案比较与选择

| | 方案 A：随机化 Poseidon 承诺 | 方案 B：Pedersen 承诺 |
|---|---|---|
| 构造 | `C_Q = H(D_Q, c_E, c_D, c_R, B, ρ_Q)` | `C_Q = g·B_Q + h·ρ_Q`（群元素） |
| 隐藏性依据 | 把 `H` 建模为随机预言机时，均匀秘密 ρ_Q 使 C_Q 对聚合值隐藏；**不能仅凭 Poseidon 抗碰撞性宣称隐藏** | 标准完美隐藏（信息论，离散对数关系未知） |
| 绑定性依据 | 哈希抗碰撞/抗第二原像 | 离散对数假设下计算绑定 |
| 电路改动 | 复用现有 Poseidon chip，仅把第六个输入从 `version` 换成私有 witness 列 | 需曲线点承诺与标量乘约束，约束成本明显更高 |
| 结论 | **最小修复候选** | 安全假设与成本对照，本轮不实现 |

选择 A 是工程最小路线，不等于已经获得形式化安全证明。后续若要求标准模型隐藏性，应重新评估 B。

---

## 2. 随机数生命周期（六个必答问题）

### (1) 随机数由谁生成、何时生成、如何保密？

- 生成者：持有该 Agent 私有状态的实体（生产环境中即 Registry/状态所有者），在**状态初始化（Genesis）**与**每一次被接受的状态转换**时生成。
- 随机源：操作系统 CSPRNG（如 `getrandom`/`OsRng`），采样 32 字节，高两位清零后映射到域内（32 字节 → 254-bit 空间），避免模 p 偏置；不得用 `version`、计数器、时间戳或可预测 PRNG。
- 保密：ρ_Q 只存在于状态所有者的私有状态存储与当步 prover witness 中。不得写入公开实例、日志、CSV、报告、错误回显或 git 仓库。测试可使用固定种子以便复现，但生产路径必须 CSPRNG。

### (2) 每个 Agent 的旧状态和新状态分别保存哪个随机数？

每个 Agent 状态持有**自己的**盲因子：

- 旧状态：`ρ_Q_old`，对应 `C_Q_old = H(D_Q, c_E_old, c_D_old, c_R_old, B_old, ρ_Q_old)`
- 新状态：`ρ_Q_new`（转换时新采样，独立于旧值），对应 `C_Q_new = H(D_Q, c_E_new, c_D_new, c_R_new, B_new, ρ_Q_new)`

每次转换重新随机化可避免等值关系泄露（例如同一聚合值跨版本产生相同 C_Q）。

### (3) 下一步转换如何取得上一状态的随机数？

- prover 从持久化状态读取 `ρ_Q_old` 作为私有 witness 输入；新的 `ρ_Q_new` 在转换时采样并写入新状态。
- 电路内：`C_Q_old` 与 `C_Q_new` 的 Poseidon 第六输入分别来自私有 witness 列 `r_q_old` / `r_q_new`，与聚合值列一起 permutation-copy 到 Poseidon 输入，确保承诺绑定的是同一组聚合值与盲因子。
- 验证者只见公开 `C_Q_old/C_Q_new`，不见 ρ。

### (4) 随机数是否会在日志、CSV、公开实例或错误信息中泄露？

不允许。具体禁止清单：

- instance vector（当前 7 个公开元素中只允许出现 C_Q，不出现 ρ）
- `results/*.csv`、benchmark 原始输出、proof bytes 与计时记录
- 测试日志中的生产态 witness dump（测试固定种子可以，但必须标注为测试专用）
- MockProver/verify 失败信息、panic message
- 仓库提交与审计报告

### (5) `version` 如何与承诺随机数彻底分离？

必须全链路一致地替换，而不是只改一个哈希调用：

1. `AgentState` 增加 `aggregate_blinding: F` 字段；
2. `Oracle::commitment_of()` 改为 `state.aggregate.commitment(state.aggregate_blinding)`；
3. `state::rebuild()` 从 `agent.aggregate_blinding` 读取，而不是 `F::from(version)`；
4. `FullWitness` 增加 `r_q_old: F` / `r_q_new: F`；`c_q()` 第六参数使用这两个值；
5. `full_circuit.rs` 的 `c_q_old/c_q_new` Poseidon 输入 witness 列从 `version_old/version_new` 改为 `r_q_old/r_q_new`；
6. `f12.rs`、`f12_chain.rs`、`bench_f12.rs` 的 witness 构造同步携带 blinding；
7. `version_old/version_new` 保留为独立公开实例元素 `[3]/[4]`，仍由 `vn - vo - 1` gate 保证递增；**不再进入 C_Q 的 Poseidon**。

任何一处遗漏都会导致：同一状态重建根不一致、真实 proof 验证失败，或版本仍可枚举。必须用 F1.1/F1.2 全部回归 + 新枚举攻击复测（攻击应失败）作为修复验收。

### (6) Registry 重启、状态恢复、备份恢复时如何保证随机数不丢失？

- ρ_Q 必须与 Agent 状态**原子持久化**（同一记录/事务/加密存储），备份包含 ρ_Q；恢复时直接读取，禁止重新采样。
- 丢失 ρ_Q 等同于丢失该状态的承诺 openings：无法重建相同 C_Q/global root，也无法生成合法转换证明。这是硬故障，必须报错，不能静默生成新随机值。
- 历史 proof 的验证可能需要旧状态 blinding 以重建根，因此 blinding 的保留期应覆盖证明留存期；灾备演练需验证“恢复后重建根 == 恢复前根”。

---

## 3. 目标接口与承诺关系（接口方向，本轮不实现）

```rust
pub struct AgentState {
    pub tag: F,
    pub records: Vec<GrantRecord>,
    pub aggregate: Aggregate,
    pub version: u64,
    pub aggregate_blinding: F,   // 新增：秘密随机盲因子，状态的一部分
}
```

```
C_Q = poseidon([
    d_aggregate(),
    F::from(c_e),
    F::from(c_d),
    F::from(c_r),
    F::from(b),
    aggregate_blinding,          // 不再是 version
]);
```

电路侧必须把私有 `r_q_old/r_q_new` 与对应聚合值一起 permutation-copy 到 Poseidon 输入列，并由公开实例只暴露 `C_Q_old/C_Q_new`。版本递增继续由独立 gate 约束。

---

## 4. 本阶段不实现的内容与下一步验收

本阶段只做攻击证据、电路策略反例证据和修复设计，不改电路。后续实施随机化承诺修复时必须同时满足：

1. 枚举攻击二进制对修复后的 C_Q 不再能恢复聚合值（在同样 496213 上界内）；
2. 同一状态经 `state::rebuild()` 得到与增量视图完全相同的根（blinding 持久化、不重采样）；
3. `version_old/version_new` 仍公开且递增约束通过；
4. F1.1 的 55 项与 F1.2 的 5 项测试无回归；
5. 修复后重新测量成本（本轮不重跑 30 组性能实验）。

安全声明边界：方案 A 的隐藏性依赖随机预言机假设与 ρ 的保密性，不声称形式化证明；方案 B 的完美隐藏/计算绑定是对比基线，尚未实现。

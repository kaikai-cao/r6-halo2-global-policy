# R6-F1.3 隐私承诺审计与电路策略约束验证报告

固定基线：`f87ee69512d551aa45b0d824e1e8d966d516627d`（F1.2）
审计分支：`r6-f1-3-privacy-audit`（不合并 main/F1.1/F1.2）
范围：聚合承诺低熵枚举攻击、两条电路层策略负向测试、随机化承诺修复设计。**本轮不改电路语义，不实现随机化承诺，不重跑性能实验。**

---

## 1. 执行摘要

1. **隐私缺陷确认**：当前 `C_Q` 用公开 `version` 作为唯一 blinding，公开 `C_Q`/`version`/`D_Q` 足以让任何观察者通过低熵枚举恢复真实聚合值 `(c_E,c_D,c_R,B)`。攻击在 29,220 次枚举、约 2.9 秒（release）内成功，不需要 Poseidon 碰撞，也不需要破解 Halo2 证明。
2. **电路策略约束证据**：新增两条电路层 `MockProver` 负向测试，分别针对跨发行者 `EXPORT+DELETE` 冲突与预算 `B > 100`。结果见 §3，具体失败信息保留在 `f13_test_output.txt`。
3. **修复设计**：`F13_COMMITMENT_DESIGN.md` 给出随机化 Poseidon 承诺（方案 A）的完整生命周期设计与 Pedersen（方案 B）对照。**本轮未实现**，避免承诺方案未定稿时引入难以归因的电路变更。
4. **边界**：Halo2 零知识性不隐藏公开输入；方案 A 的隐藏性依赖随机预言机假设与 ρ 保密，不声称形式化安全；当前 `cargo test` 与 `fmt` 结果见 §5。

---

## 2. 枚举攻击（A）

程序：`src/bin/f13_enum_attack.rs`（独立二进制，不改电路）
原始输出：`results/f13_attack_output.txt`，退出码：`results/f13_attack_exit_code.txt`（`run_exit=0`）

### 2.1 攻击者掌握的信息

- 公开实例中的 `C_Q`（hex `0xeb92f416b3e31de2b6dcfa396ea5626f8fe341321643f36add2be48a8164c300`）
- 公开实例中的 `version = 1`
- 固定公开域分离常量 `D_Q = d_aggregate()`

### 2.2 攻击方法

对候选 `(c_E,c_D,c_R,B)` 直接计算 `H(D_Q, c_E, c_D, c_R, B, version)` 并与公开 `C_Q` 比较。这是诚实哈希求值，不是密码分析：

- 不需要 Poseidon 碰撞或原像攻击；
- 不需要观察 witness，不需要破解 Halo2 证明；
- 只依赖“blinding 是公开可预测的 version”这一实现事实。

### 2.3 实测结果

| 项目 | 值 |
|---|---:|
| 真实聚合值（仅作交叉核对） | `c_E=1 c_D=0 c_R=0 B=30` |
| 恢复出的聚合值 | `c_E=1 c_D=0 c_R=0 B=30` |
| 恢复是否正确 | YES（与真实值一致） |
| 朴素枚举上界 | `17^3 × 101 = 496,213` |
| 实际朴素枚举次数 | 29,220 |
| 朴素枚举耗时 | 2,913 ms（release） |
| 策略剪枝上界 | `33 × 17 × 101 = 56,661` |
| 策略剪枝实际次数 | 29,220 |
| 策略剪枝耗时 | 2,932 ms（release） |

说明：本样例命中点位于 `c_E=1,c_D=0,c_R=0,B=30`，两种遍历都在同一位置命中，因此剪枝版**实际次数未下降**（上界仍缩小）。这不是策略约束无效，而是命中顺序所致。

**判定：攻击成功，当前构造不隐藏聚合值。**

---

## 3. 电路层策略负向测试（B）

测试位置：`src/full_circuit.rs` 的 `policy_circuit_tests` 模块。
不同于 Oracle 层的 `f12_a2_policy_boundaries`，这里直接构造 `FullWitness`，用 `FullWitness::instance()` 从被篡改的 witness 重算全部公开输入（事件摘要、记录承诺、根、C_Q、版本），再运行 `MockProver`，因此不是“只改实例保留旧承诺”的假攻击。

| 编号 | 场景 | 构造方式 | 预期 | 实际 |
|---|---|---|---|---|
| 1 | 跨发行者 EXPORT + DELETE | 基于合法 REGISTER witness：旧 `c_E=1,c_D=0`（issuer 10 ACTIVE EXPORT），把新事件改为 issuer 11 的 DELETE；算术 gate 满足 `c_E_new=1,c_D_new=1`，命中 `policy c_e*c_d=0` | 拒绝 | **拒绝，通过** |
| 2 | 预算超过 100 | 旧预算 30，新 REGISTER budget=80，`b_new=110`；算术 gate 满足 `110-30-80=0`，命中 `0..=100` range lookup | 拒绝 | **拒绝，通过** |

实际失败信息（原文）：

- 测试 1：`ConstraintNotSatisfied { gate: "policy c_e*c_d=0", cell_values: [Advice@4="1", Advice@5="1"] }`，即两个聚合值均为 1，违反互斥策略。
- 测试 2：`Lookup { lookup_index: 2, location: InRegion { region: "arithmetic" } }`，即 `b_new=110` 不在 `0..=100` 查找表中。

两条测试在 `cargo test --lib policy_circuit_tests -- --nocapture` 中 2 passed / 0 failed，完整 `VerifyFailure` 原文保存在 `results/f13_test_output.txt`，未裁剪。

---

## 4. 随机化承诺设计（C）

见 `results/F13_COMMITMENT_DESIGN.md`。要点：

- 目标 `C_Q = poseidon([D_Q, c_E, c_D, c_R, B, ρ_Q])`，ρ_Q 是安全随机源生成的秘密域元素，**不再使用 version**；
- `AgentState` 增加 `aggregate_blinding`，旧/新状态分别持有 ρ_Q_old / ρ_Q_new，每次转换重新随机化；
- 必须同步修改 `Oracle::commitment_of()`、`state::rebuild()`、`FullWitness::c_q()`、电路 Poseidon 输入列、`f12`/`f12_chain`/`bench_f12` 的 witness 构造器，否则重建根不一致；
- ρ_Q 必须与状态原子持久化，重启/备份恢复时直接读取，禁止重新采样；
- version 保留为独立公开实例元素，仍由 `vn - vo - 1` gate 保证递增；
- 方案 A 隐藏性依赖随机预言机假设与 ρ 保密；Pedersen（方案 B）作为完美隐藏 / 计算绑定的对照，尚未实现。

---

## 5. 回归与交付

- `cargo fmt --check`：exit 0（`results/f13_fmt_check.txt`、`results/f13_fmt_check_exit_code.txt`）
- `cargo test -- --nocapture`：exit 0，**62 passed / 0 failed**（F1.1 的 55 项 + F1.2 的 5 项全部保留 + 本轮新增 2 项电路策略负向测试），运行时间 485.35s；无 FAILED/panicked。完整输出见 `results/f13_test_output.txt`，退出码见 `results/f13_test_exit_code.txt`。
- `cargo test --lib policy_circuit_tests -- --nocapture`：2 passed / 0 failed（诊断阶段的单独运行，输出保存在仓库外的工作目录；两条拒绝的完整 `VerifyFailure` 原文也包含在最终全量 `f13_test_output.txt` 中，以全量日志为准）。
- 原始日志：`results/f13_attack_output.txt`、`results/f13_test_output.txt`
- 退出码：`results/f13_attack_exit_code.txt`、`results/f13_test_exit_code.txt`
- 格式检查：`results/f13_fmt_check.txt`
- 设计文档：`results/F13_COMMITMENT_DESIGN.md`

---

## 6. 未解决问题（不隐藏）

- 本轮**没有**修改 Poseidon 电路、没有实现随机化承诺，因此聚合值当前仍可被枚举恢复；修复属于下一阶段。
- 电路层对 `B > 100` 的拒绝依赖 range lookup 表（`0..=100`），不是一条名为“policy B<=100”的显式 gate；证据见 §3 的真实失败信息。
- 方案 A 不是形式化安全证明；Pedersen 方案的成本与约束未在电路中实测。
- 未重跑 30 组性能实验，未扩展 SMT 深度，未实现递归证明。
- 枚举攻击只针对当前单 Agent 场景；多 Agent 场景同样暴露 `C_Q`，修复后需复测。

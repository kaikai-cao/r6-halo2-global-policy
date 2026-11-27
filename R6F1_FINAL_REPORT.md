# R6-F1 单步 Halo2 状态转换原型——最终报告

## 0. 结论摘要

已完成一个**能生成并验证真实 Halo2 proof** 的单步授权状态转换原型：给定一个经 Registry 认证的旧状态，一条 REGISTER/REVOKE 事件的 7 个公开承诺里，电路绑定了认证事件摘要、私有授权记录、双层 SMT 状态树更新、聚合摘要增量、全局策略互斥与预算上限，以及旧/新根和版本连续性。

- 全套测试 **44/44 通过**（含两次真实 `create_proof`/`verify_proof` 往返）。
- 阶段 A 最小 Poseidon chip + MockProver + 真实 proof：**通过**。
- 8 项篡改攻击（旧/新根、事件摘要、版本、聚合承诺、内层方向位、外层 sibling）全部被电路拒绝。
- 规模：单次叶子更新，Inner/Outer SMT 各 4 层（16 槽），即任务止损条件 2 的「16 条记录最小电路」级别。
- **裁决：构造可实现性 = YES；不宣称论文创新成立；Halo2 全面立项仍需独立研究价值审查。**

---

## 1. 依赖版本与编译记录

冻结基线全部命中（详见 `results/environment_r6f.txt`、`Cargo.lock`）：

| 组件 | 冻结要求 | 实测锁定 |
|---|---|---|
| Rust | 1.88+ | rustc 1.98.1 / cargo 1.98.1 |
| halo2_proofs | 0.4 | 0.4.0 |
| halo2_gadgets | 0.6 | 0.6.0 |
| halo2_poseidon | 0.2 | 0.2.0 |
| pasta_curves | 0.6 | 0.6.0 |
| ff / group | — | 0.14.0 / 0.14.0 |

编译记录：
- `cargo build --release --bin bench`：Finished release profile in 47.88s（首次全量编译）。
- `cargo test`（debug）：44 passed，其中真实 proof 往返测试单次约 499s。
- `results/stage_a_test_output.txt`：阶段 A 的 Poseidon chip/MockProver/真实 proof 原始输出。

未复制 Orchard 电路代码，仅参考其 halo2 0.4 API 用法与已验证版本组合。

---

## 2. 实际实现的系统边界

**Registry（电路外，信任根）**：验证发行者 Ed25519 签名、检查授权归属 agent tag、生成认证事件摘要 `C_event`。本原型**不实现**该签名验证，只把 `C_event` 当作外部_certified_输入。

**Halo2 单步电路**（`src/full_circuit.rs`）：
- 私有 witness：事件字段、REGISTER/REVOKE 与 EXPORT/DELETE 布尔选择、聚合增量、旧/新记录承诺、两条 SMT 路径。
- 公开 instance（7 个域元素）：`[0] old_global_root [1] new_global_root [2] C_event [3] version_old [4] version_new [5] C_Q_old [6] C_Q_new`。

**明确不在本轮范围**：电路内 Ed25519、分布式 CAS/共识、检查点认证/透明日志、递归、Gateway 完整实现、Sybil 抵抗（T10 属系统层假设）。

---

## 3. 冻结数学细节的落实

1. **有界整数**：`budget`、`B_old`、`B_new`、`c_e/c_d/c_r` 均通过 0..100 lookup 表约束（Halo2 0.4 的 `Lookup` + `TableColumn`，6 个单列独立 lookup），防止域模回绕。
2. **撤销绑定旧叶子**：REVOKE 的旧记录承诺由 `H(D_g, id, issuer, tag, action, budget, epoch_old, ACTIVE)` 在电路内计算，并作为内层 SMT 旧叶；篡改 `record_epoch_old` 会破坏旧内根绑定（测试 `d_revoke_wrong_old_leaf_rejected`）。
3. **事件摘要绑定**：`C_event = H(D_e, kind, id, issuer, tag, action, budget, epoch)` 在电路内重算并约束到公开 instance；所有喂给 Poseidon 的字段经 permutation 从算术列复制，保证「策略检查的聚合」与「被承诺的聚合」是同一份值。

---

## 4. 分阶段验证路径

按「先验证最小组件，再组合」顺序推进，每步独立通过后才进入下一步：

| 阶段 | 模块 | 验证内容 | 结果 |
|---|---|---|---|
| A | `stage_a.rs` | Poseidon chip 编译、MockProver、真实 proof 往返 | 通过 |
| B | `model.rs` | 纯 Rust Oracle：多发行者、重复预算、互斥、撤销、tombstone | 8/8 通过 |
| C | `smt.rs`/`state.rs` | 域分离双层 SMT、Oracle vs SMT 根一致 | 通过 |
| D1a | `agg_circuit.rs` | 增量算术、kind/action 布尔、lookup 范围、策略、版本 | 9/9 通过 |
| D1b | `transition_circuit.rs` | in-circuit Poseidon 承诺 == off-circuit | 2/2 通过 |
| D2 | `path_circuit.rs` | 4 层路径折叠 == off-circuit SMT 根 | 3/3 通过 |
| D | `full_circuit.rs` | 完整单步电路 MockProver + 真实 proof | 通过 |
| E | `full_circuit.rs` | 8 项篡改攻击 + REVOKE 攻击 | 全部拒绝 |

---

## 5. 测试输出（真实结果）

完整输出保存在 `results/test_output_r6f.txt`：

```
running 44 tests
... 44 passed; 0 failed ...
test result: ok.
```

关键测试：
- `d_full_real_proof_roundtrip ... ok`：真实 `create_proof`/`verify_proof`，合法 proof 通过验证。
- `stage_a_real_proof_roundtrip ... ok`：阶段 A 真实 proof 往返。
- `d_full_register_mockprover_passes ... ok`：REGISTER 完整电路。
- `d_revoke_mockprover_passes ... ok`：REVOKE 完整电路。
- 8 项 `d_t0x_*` 攻击测试：篡改 instance 根/摘要/版本/承诺、翻转内层方向位、篡改外层 sibling，全部 `ok`（即按设计拒绝）。

---

## 6. 阶段 E 基准（真实数据）

原始数据：`results/benchmark_r6f.txt` 与 `results/benchmark_r6f.csv`（release 构建，opt-level=3）。

| 指标 | 值 |
|---|---|
| 电路 | 单步 REGISTER，Inner/Outer 各 4 层（16 槽） |
| K / 域大小 | 14 / 16,384 行 |
| gate polynomials（近似） | 24 |
| advice / fixed / selector 列 | 41 / 12 / 11 |
| 公开 instance 元素 | 7 |
| keygen | 41,144 ms |
| prove（单次真实 proof） | 17,532 ms |
| verify（单次真实 proof） | 296 ms |
| proof 大小 | 8,928 字节 |

说明：
- gate polynomials = 数 24 由 `VerifyingKey::pinned()` 的 Debug 输出解析得到，是近似统计；确切权威数字应以电路 configure 的约束定义为准。
- 时间来自单进程 Rust release 构建，未做多核/批量优化，不得外推为生产系统成本。
- 这组成本针对**单步叶子更新 + 双层 4 层路径**，不是 16 条记录全量重建，也不是 ZKP 生产部署成本。

---

## 7. 与 Oracle 的比较

- 阶段 B/C：`model.rs` 的纯 Rust Oracle 与 `smt.rs` 的双层 SMT 根在 REGISTER/REVOKE 各步一致（`state.rs` 测试）。
- 阶段 D：`full_circuit.rs` 的公开 instance `new_global_root` 由电路内 Poseidon 路径折叠重建，MockProver 验证其与 Oracle 重建根一致（`d_full_off_circuit_roots_match_rebuild`）。
- 两条代码路径独立：Oracle 用 Rust `poseidon()` off-circuit helper，电路用 `halo2_gadgets` Pow5Chip，二者参数一致且经阶段 A 交叉验证。

---

## 8. 未实现功能与已知限制

1. **电路内签名验证未实现**：issuer Ed25519 在 Registry 外验证；`C_event` 是外部输入，电路只绑定它，不证明其来源真实性。
2. **检查点认证/共识未实现**：old/new root 与 version 作为公开 instance，但谁提供可信旧状态、如何达成共识不在本轮。
3. **无递归**：仅单步转换。
4. **规模有限**：Inner/Outer 深度 4（16 槽）。止损条件 3 的 256 条规模未测；按止损条件 2，16 槽最小电路已稳定生成验证 proof，未扩展规模。
5. **字段值假设**：`id/issuer/tag` 以小整数（`F::from(u64)`）测试；witness 转 u64 的辅助函数对小值成立，未对任意 255 位域元素做完整位分解。
6. **gate polynomials 计数为近似**：见 §6 说明。
7. **不是密码学安全证明**：MockProver 与真实 proof 只证明「约束被满足」，不构成对方案安全性/可靠性的形式化证明。

---

## 9. 发现的安全问题 / 本轮修正

- **D1b soundness 修正**：初版把承诺字段直接用 `Value::known` 赋值，与算术 witness 列无绑定，理论上可让「策略检查的聚合」与「被承诺的聚合」脱钩。已改为所有字段经 `copy_advice` permutation 从算术列复制。
- **domain tag / status 常量约束**：初版用 simple selector + 统一 gate 查询 `wa[0]`，导致 D_NODE 等常量在错误列触发 `CellNotAssigned` 且存在约束错位。已改用 `Region::constrain_constant` 直接绑定每个常量域元素，消除 selector 复用冲突。
- **old leaf 绑定（基线表述已更正）**：REGISTER 时旧叶强制为 0；但基线 022ef5e 中 REVOKE 的 `_old_rec_hash` 虽被计算，未与宿主侧 `old_leaf_cell` 建立约束。该缺口已在 F1.1 修复，见 §11。
- 基线 8 项攻击全部按预期拒绝；其中路径方向位当时来自路径 witness，未绑定规范键索引，因此不能据此声称 grant_id/tag 与 Merkle 路径已绑定。该缺口已在 F1.1 修复，见 §11。

---

## 10. 最终裁决

- **R6-F1 构造可实现性：通过**。能在真实 Halo2（0.4）中生成并验证单步状态转换 proof，绑定认证事件、隐藏授权记录、双层 SMT 更新、聚合增量与策略、根与版本。
- **阶段 A–E 全部完成**；44/44 测试通过；真实 proof 往返成功。
- **不宣称**论文创新成立、不宣称 Halo2 全面立项通过、不宣称形式化安全证明。
- 按止损条件，未扩展到 256 条规模。若推进，下一决策点应是**独立研究价值审查**：相对 EMILIA / zk-ESA / Merkle-sum 等已有机制，本构造的额外价值（隐藏授权集合下的完整性 + 增量转换正确性 + 策略恒成立）是否成立；以及 256 条规模的成本是否可接受。

---

## 11. R6-F1.1 Soundness Errata（2026-11-27）

基线 commit `022ef5e1e7325fbf68756c4740b0cd8c8208bc40` 作为 R6-F1 实验快照保留不变。用户审查发现两处 soundness 缺口，已在本轮独立分支 `r6-f1-soundness-fix` 修复，不合并 main、不重写历史：

1. **REVOKE 旧叶未与电路内记录 commitment 绑定**：基线 `_old_rec_hash` 仅被计算；旧叶使用宿主侧 `w.old_record_commitment()`。F1.1 新增 `old leaf binding` gate：`old_leaf = (kind - 1) * old_rec_hash`，其中 `old_rec_hash` 是电路内 Poseidon 计算结果；REGISTER（kind=1）强制 old_leaf=0，REVOKE（kind=2）强制 old_leaf=hash。
2. **Inner/Outer 路径方向位未绑定规范键索引**：基线仅证明方向位为布尔且使用 host 路径。F1.1 新增 id/tag 的 64-bit little-endian 分解与重组合相等约束，并把每层 `sel_bit` 从分解出的索引 bit 复制进电路；depth=4 时 index = key mod 16，level i 方向位 = `(index >> i) & 1`。

F1.1 的详细代码位置、六类攻击结果、REGISTER/REVOKE 真实证明、全量回归与未解决问题见 `results/F1_1_SOUNDNESS_REPORT.md` 与 `results/f11_test_output.txt`。注意：本轮未重跑性能实验；`results/benchmark_r6f.csv` 是基线 022ef5e 的原始成本数据，不再描述已增加约束后的 F1.1 电路。

# R6-F1: Single-step Halo2 Authorization State Transition Prototype

独立实验原型：验证给定已认证旧状态，一条 REGISTER/REVOKE 事件能否用一个 Halo2 证明绑定
（1）Registry 认证事件摘要、（2）授权记录承诺、（3）双层 SMT 状态树更新、（4）聚合摘要
增量、（5）全局策略，（6）旧/新根与版本；且不公开具体授权与聚合值。

## 技术栈（冻结）
- Rust 1.88+（实测 1.98.1）
- halo2_proofs 0.4.0 / halo2_gadgets 0.6.0 / halo2_poseidon 0.2.0 / pasta_curves 0.6.0
- Pallas Base 域，Poseidon (P128Pow5T3, rate=2)，域分离标签

## 信任边界
- Registry（电路外）：验证发行者 Ed25519 签名、检查 agent tag、生成认证事件摘要 C_event。
- 电路：绑定 C_event 与私有授权记录；证明 SMT 更新、聚合增量、策略、根/版本连续性。
- 不实现：电路内签名验证、分布式共识/检查点认证、递归、真实 Gateway。
- `issuer_id`/`tag` 只是域内标签；不证明 Sybil 抵抗（T10 属系统层假设）。
- 本原型不是密码学安全证明；MockProver 与真实 proof 只证明约束满足。

## 模块
- `src/field.rs` 域分离标签 + off-circuit Poseidon
- `src/model.rs` 阶段 B 纯 Rust Oracle（独立参考状态机）
- `src/smt.rs` 阶段 C 域分离双层 Poseidon SMT
- `src/state.rs` Oracle 与 SMT 的一致性
- `src/stage_a.rs` 依赖基线：Poseidon chip + MockProver + 真实 proof 往返
- `src/agg_circuit.rs` D1a 聚合算术电路（中间验证）
- `src/transition_circuit.rs` D1b 承诺电路（中间验证）
- `src/path_circuit.rs` D2 路径 gadget（中间验证）
- `src/full_circuit.rs` 完整单步电路 + 攻击测试 + 真实 proof
- `src/bin/bench.rs` 阶段 E 基准

## 运行
```bash
cargo test                          # 全套（含真实 proof，debug 约 9 分钟）
cargo test --release                # release 更快
cargo run --release --bin bench     # 基准数据
```

## 公开输入（instance）
`[0] old_global_root [1] new_global_root [2] C_event [3] version_old [4] version_new [5] C_Q_old [6] C_Q_new`

## 裁决
见 `R6F1_FINAL_REPORT.md`。本阶段只验证构造可实现性，不宣称论文创新成立。

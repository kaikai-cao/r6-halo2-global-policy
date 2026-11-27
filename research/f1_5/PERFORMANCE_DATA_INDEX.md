# F1.5-B 性能证据索引

- 基线：`b13f24d`（R6-F1.4.1-R2）
- 分支：`r6-f1-5-research-evaluation`
- 性质：**只读审计**——本文件只索引已存在的原始证据，不产生新测量
- 日期：2026-11-27

本索引把"结论"与"原始出处"一一对应。所有路径均相对仓库根。审计中区分三类陈述：
**[原始]** 直接来自 CSV / 日志 / 源码；**[报告]** 来自既有报告转述；**[推断]** 审计者的推论。

---

## 1. 测试环境

| 项 | 值 | 出处 |
|---|---|---|
| rustc | 1.98.1 (48a229cea 2026-09-01) | `results/f12_environment.txt:3`、`results/environment.txt:4` [原始] |
| cargo | 1.98.1 (797e8a9bc 2026-08-05) | 同上 [原始] |
| toolchain | stable-x86_64-pc-windows-gnu | `results/f12_environment.txt:7` [原始] |
| OS | MINGW64_NT-10.0-26320 … x86_64 Msys | `results/f12_environment.txt:9` [原始] |
| CPU | Intel(R) Core(TM) i7-14700 | `results/f12_environment.txt:11` [原始] |
| Memory | 33233716 kB (~31.7 GiB) | `results/f12_environment.txt:13` [原始] |
| RAYON_NUM_THREADS | unset（默认） | `results/f12_environment.txt:15` [原始] |
| halo2_proofs | 0.4.0 | `results/f12_environment.txt:22`、`Cargo.lock` [原始] |
| halo2_gadgets / halo2_poseidon | 0.6.0 / 0.2.0 | 同上 [原始] |
| pasta_curves / ff / rand | 0.6.0 / 0.14.0 / 0.10.4 | `results/f12_environment.txt:20-24` [原始] |
| release profile | opt-level = 3 | `results/f12_environment.txt:27-28` [原始] |
| 电路参数 | K=14，domain=16384，Inner/Outer 各深 4（16 槽） | `src/bin/bench_f12.rs:32`、`results/f12_benchmark_raw.txt:1` [原始] |

**注意**：这是单台 Windows 桌机、单一 CPU 型号的测量；无跨机器复现数据。[推断]

## 2. 成本数据主表

| 数据集 | 版本 | 原始文件 | 采样数 | 说明 |
|---|---|---|---|---|
| 基线 benchmark | F1.1 时代 | `results/benchmark_r6f.csv`、`results/benchmark_r6f.txt` | 见文件 | 早期单步测量 |
| 正式 benchmark（F1.2） | version 当 r_Q，proof=9472B | `results/f12_benchmark_raw.txt`（逐样本）、`results/f12_benchmark.csv`（中位数汇总） | 30 | 已由 F1.4 报告标记为 stale |
| 多步证明链（F1.4 重跑） | 随机化 ρ_Q，proof=9792B | `results/f12_chain_output.txt` | 4 步 proof + 1 standalone REVOKE | F1.4 后生成，与 `f12_sequence_results.csv` 一致 |
| 序列一致性（F1.4 重生成） | 随机化后 | `results/f12_sequence_results.csv` | 21 步 | 每步 8 项一致性 all_ok=true |
| 枚举攻击 F1.3 | version 当 r_Q | `results/f13_attack_output.txt` | 29,220 次（policy-pruned） | 成功恢复聚合元组 |
| 枚举攻击 F1.4 | 随机化 ρ_Q | `results/f14_attack_output.txt` | 496,213 次（全空间） | 未命中 |
| 测试摘要 | F1.4 | `results/f14_test_summary.csv` | — | 68/68 等回归汇总 |

## 3. 关键数字出处（逐项可追溯）

### 3.1 Keygen
- F1.2 benchmark：`results/f12_benchmark_raw.txt:33` `keygen_ms=38925`，结构 `num_fixed_columns=14,num_advice_columns=44,num_instance_columns=1,num_selectors=12` [原始]
- F1.4 链：`results/f12_chain_output.txt:27` `keygen_ms=45873` [原始]
- 两者不同是**因为电路结构变了**（F1.4 加两条私有 advice 列），不是同一电路的测量波动 [报告 `F14_RANDOMIZED_COMMITMENT_REPORT.md:28` + 推断]
- **每组数据只有一次 keygen 测量**，无重复采样 → 无法从现有数据判断 keygen 的方差/稳定性 [原始 + 推断]

### 3.2 Witness construction / Full rebuild
- 位置：`results/f12_benchmark_raw.txt` 每行第 4、5 列（witness_ms、rebuild_ms）[原始]
- 范围：REGISTER witness 1–6 ms、rebuild 1–3 ms；REVOKE witness 2–8 ms、rebuild 1–4 ms（N=2..16）[原始]
- 实现：`src/bin/bench_f12.rs:100-108`，分别计时 `build_witness_for_step` 与 `rebuild(&after)` [原始]
- witness 是否含完整状态查询：`src/f12.rs:81-135` 从 `before`/`after` 读聚合与路径，路径来自 `inner_tree_of`（全部 records 重建）与 `outer_tree_of`（全部 agents 重建）[原始] → 见 PERFORMANCE_AUDIT.md 问题 1
- rebuild 是否真重建双层 SMT：`src/state.rs:41-69`，对每个 agent 新建 inner SMT、遍历其全部 records、再建 outer SMT [原始] → 是

### 3.3 Prove / Verify / Proof size
- F1.2 benchmark：`results/f12_benchmark.csv:2-11`，prove 中位 15,186–16,724 ms、verify 中位 238–247 ms、proof 恒 9,472 B、`distinct_proof_sizes=1` [原始]
- F1.4 链：`results/f12_chain_output.txt:28-35`，prove 16,902–21,101 ms、verify 241–315 ms、proof 9,792 B [原始]
- 9,792 − 9,472 = 320 B，报告归因于两条新增私有盲因子列 [报告 `F14_RANDOMIZED_COMMITMENT_REPORT.md:83`]
- 计时口径：`src/bin/bench_f12.rs:117-143`、`src/bin/f12_chain.rs:107-128`，均为 `create_proof` / `verify_proof` 单次调用前后 `Instant::now()` 包裹 [原始]
- debug/release：正式 benchmark 与 chain 均以 `cargo run --release` 运行（`src/bin/bench_f12.rs:1-4`、`src/bin/f12_chain.rs:3`）[原始]；测试日志中 debug 全量 466.60s / release 61.86s 是**测试套件**时间，不是 prove 时间，不可混用 [原始 `results/f14_test_summary.csv:3-4`]
- Verify 粒度：每次 `verify_proof` 只验证一个单步证明（`SingleVerifier`），非多步聚合 [原始 `src/bin/f12_chain.rs:123-128`]
- 公开实例：`src/full_circuit.rs:203-211`，7 项 = [old_root, new_root, event_digest, version_old, version_new, C_Q_old, C_Q_new] [原始]

### 3.4 Multi-step
- `results/f12_chain_output.txt:26-36`：4 个独立 proof，逐项 `VERIFY_OK`，验证者为 host 侧 `assert_eq!` 检查三项衔接 [原始]
- 衔接逻辑源码：`src/bin/f12_chain.rs:82-105`（old_root==prev_new_root、old_C_Q==prev_new_C_Q、version_old==prev_version_new）[原始]
- 明确标注非递归：`src/bin/f12_chain.rs:5-7`、`results/F14_RANDOMIZED_COMMITMENT_REPORT.md:83` [原始/报告]

### 3.5 枚举攻击
- F1.3：`results/f13_attack_output.txt`，输入 = 公开 C_Q + version + 固定 D_Q；枚举上界 17³×101=496,213，policy-pruned 29,220 次、2,913 ms，恢复 (c_E,c_D,c_R,B)=(1,0,0,30) [原始]
- F1.4：`results/f14_attack_output.txt`，同样公开输入，全空间 496,213 次、78,270 ms，零匹配；正确 ρ 可打开承诺 [原始]
- 枚举空间定义：`src/bin/f14_enum_attack.rs:55-79`（c_e,c_d,c_r ∈ 0..=16，b ∈ 0..=100）[原始]

## 4. 证据缺口（现有数据无法回答）

| 缺口 | 原因 |
|---|---|
| F1.4 随机化后完整的 prove/verify 随 N 变化曲线 | 报告明确未重跑 benchmark（`F14_RANDOMIZED_COMMITMENT_REPORT.md:103`） |
| keygen 稳定性/方差 | 每组只有一次 keygen 测量 |
| 跨机器/跨线程数复现 | 单一机器、RAYON 默认 |
| 递归证明或累计验证成本 | 未实现，仅有 4 个独立证明 |
| >16 槽（深度 >4）的电路成本 | 未实现 |
| ρ 生命周期的真实系统级保证 | 只有单进程 OS CSPRNG 与测试固定种子，无持久化/恢复/多进程实证 |

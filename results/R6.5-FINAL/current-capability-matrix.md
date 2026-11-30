# R6.5-FINAL — 当前系统真实能力清单

> 依据：生产源码 `src/chain.rs`、`src/aasmt_circuit.rs`、`src/model.rs` 的直接核验；K.2/K.3/K.3.1/K.4 原始日志与外部哈希复算。
> 三类能力严格分开：**A 有实验证据支持** / **B 有部分机制但依赖信任假设，不可扩大解释** / **C 尚未实现或尚未验证**。

---

## A. 已有实验证据支持的能力

| # | 能力 | 源码位置 | 实验依据 | 证据强度 |
|---|---|---|---|---|
| A1 | Halo2 0.4 / K18 真实 proof 生成与验证（Pallas 基域 / Vesta affine） | `src/bin/r6_5_j4/main.rs`、`src/bin/r6_5_k2_generate/main.rs` | `[L]` J.4、K.2 真实 `create_proof`/`verify_proof` 成功，proof 16,512 B；`[H]` proof 文件哈希复算一致 | 强（真实证明，非 MockProver） |
| A2 | B1 跨 epoch 状态转换（同 VK/PK 覆盖两个连续 REGISTER epoch，GV 0→1→2） | `src/aasmt_circuit.rs:958` epoch binding gate、`:1410` `Word::Copy(&ren)` | `[L]` J.1 同一 PK 双 proof verify 成功；`[H]` J.1 manifest 6/6 | 强 |
| A3 | witnessless keygen 与 filled 布局 pinned representation 逐字节一致 | `src/aasmt_circuit.rs:1208-1220`（`for_unknown_layout`/`witness_value`）、`:151`、`:296` | `[L]` J.3 `vk-comparison.txt` 78,069 B 同 SHA、首差 none；J.4 witnessless keygen 真实证明 | 中（结构比较，非密码学等价） |
| A4 | 内层 AASMT + 外层 V2 树状态承诺，7 项 public instance 固定编码 | `src/aasmt_circuit.rs`（inner/outer tree、domain separator） | `[L]` J.2/J.3 pinned 对比固定列 22；`[L]` K.3/K.3.1 `INSTANCE_LEN=7` 长度守卫拒绝 6 项实例；`[H]` K.2 instance 240 B 复算一致 | 中（结构 + 守卫证据） |
| A5 | 多步链连续性验证（root + global_version 成对比较，版本严格 +1） | `src/chain.rs:163-174` checkpoint_from_instance、`:177-188` compare_checkpoints、`:227-234` checked_add(1) | `[L]` K.2 正向 4 步验证成功、GV=2；`[L]` K.3.1 N6 `[T0,T1,T1]` → `ContinuityMismatch{index:2,field:"root"}`；`[S]` :181 root 优先 | 强 |
| A6 | 跨进程 proof+instance 持久化验证（Process A 生成封存，Process B 磁盘读取验证） | `src/bin/r6_5_k2_generate/main.rs`、`src/bin/r6_5_k2_verify/main.rs` | `[L]` K.2 两独立 PID 34300/41468，正向 `verify_chain=true`；`[H]` manifest 26/26 | 强 |
| A7 | 生产验证入口对具体恶意输入的拒绝行为 | `src/chain.rs:204-209`（长度守卫）、`:211-213`（InvalidProof）、`:217-223`（Genesis/Continuity） | `[L]` K.3 P0/N1–N5 全 PASS；K.3.1 N6/N7 PASS；N7 elapsed 0 ms（守卫前置） | 强（限于已测输入） |
| A8 | 非目标 Agent 子树绑定（B1.5/B1 路径绑定） | `src/aasmt_circuit.rs` outer path binding | `[R]` 历史阶段 R6.4-B.1.1 真实 Agent B 子树攻击回归通过（`GO-B.1.1`）；本 FINAL 未重跑该实验，仅引用历史结论与提交存在性 | 中（历史结论，本审计未重放） |
| A9 | 同进程与跨进程重放行为一致（checkpoint 可被重复产生） | `src/chain.rs:201/236/238`（局部 current，返回即结束） | `[L]` K.4 E0/E1/E2 全 OK，PID 38548/43236/26824 互异、checkpoint 全等 | 强（边界实证） |

---

## B. 已有部分机制，但不能扩大解释的能力

| # | 能力 | 实际机制 | 依赖信任假设 | 未覆盖场景 |
|---|---|---|---|---|
| B1 | Genesis anchor 校验 | `verify_chain` 接受 `anchor` 参数，第一步比较 `current=anchor` 与 T0 的 old checkpoint（`:201`、`:217-220`） | anchor 由验证者作为可信配置提供；`:246-248` 注释明确 `params/vk/anchor` 是 trusted verifier configuration | 不证明 anchor 来源真实；不防止验证者被诱导使用旧/错 anchor；不等于"读取系统当前最新 checkpoint" |
| B2 | 单链内版本连续性 | `checked_add(1)` 与 `new.global_version == expected_version`（`:227-234`） | 单条 proof 列表内部连续 | 不跨调用、不跨进程；旧链可从 Genesis 重新验证成功（K.4 E1/E2） |
| B3 | Agent 之间状态隔离 | AASMT inner root 按 Agent 分叶；非目标 Agent 子树绑定 | 以 witness 构造与电路约束正确为前提 | 未证明任意 Agent 组合的通用隔离性；未证明运行时权限边界 |
| B4 | Poseidon 状态承诺 / 公共 event commitment | 电路内 Poseidon 哈希、instance[2] event commitment | Poseidon 参数与域分隔符固定；攻击者不能伪造 preimage | 本审计未做密码学分析；不声称碰撞/原像安全的独立证明；N2 仅证明"改动 event commitment 会使 proof 失效" |
| B5 | 随机 blinding 的聚合承诺 | `src/model.rs:273-274` `F::try_random(&mut SysRng)`，每次转移轮换（`:508`、`:605` 等） | OS CSPRNG 可用且不可预测 | 不证明匿名性/不可链接性；K.1 正说明 blinding 使实例无法重建——同一机制既是隐私来源也是复验障碍 |
| B6 | `verify_chain` 的外部不可 mock 性 | `StepVerifier`/`Halo2StepVerifier` crate-private，公开入口固定（`:241-249`） | 调用方在 crate 外无法注入 mock | 仓库内无生产调用方；接口设计上的隔离不等于部署时的信任边界 |

---

## C. 尚未实现或尚未验证的能力

| # | 能力 | 状态 | 依据 |
|---|---|---|---|
| C1 | 持久化 anti-rollback checkpoint | **NOT_FOUND** | `[S]` `current` 为局部变量，返回即丢弃；`[L]` K.4 `source-audit.txt` A/B/D/E 全 NOT_FOUND |
| C2 | 原子 compare-and-update / CAS / 事务 / 锁 | **NOT_FOUND** | `[L]` K.4 审计无 CAS/事务/持久化锁；Grep 命中的 `Mutex`/`AtomicBool` 属资源采样器 |
| C3 | 多验证者状态一致性、共识与 finality | **NOT_IMPLEMENTED** | 无任何网络/共识代码；报告明确边界 |
| C4 | Genesis anchor 外部可信来源 | **NOT_ESTABLISHED** | anchor 是传入参数；无签名/证书链/可信启动流程 |
| C5 | 运行时 tool execution binding（request/schema/context/nonce/expiry/回执） | **NOT_IMPLEMENTED** | 仓库无 tool 运行时模块；proof 与执行请求之间无绑定 |
| C6 | Agent 身份与执行环境的完整信任链 | **NOT_ESTABLISHED** | 仅有电路内 tag/Agent 索引；无外部身份认证与执行环境证明 |
| C7 | 可证明的匿名性 / 不可链接性 | **NOT_PROVEN** | blinding 是工程随机化，未做形式化隐私证明 |
| C8 | 形式化 soundness / zero-knowledge 性质 | **NOT_PROVEN** | 所有阶段为工程原型 + 实测拒绝行为，无形式化安全论证 |
| C9 | 生产部署安全性 / 性能优势 | **NOT_CLAIMED** | 报告均显式排除；K18 昂贵证明未做优化对比 |
| C10 | 递归 SNARK / proof aggregation / 多步 proof 压缩 | **NOT_IMPLEMENTED** | K.2 明确为独立单步 proof + 逐步验证 |

---

## 能力边界一句话总结

当前系统可证明的是：**"在可信 VK/anchor 配置下，一组真实 K18 单步 proof 及其配套公开实例满足链内 root/version 连续性，且对一组已测恶意输入会被生产验证入口拒绝"**。
当前系统**不能**证明：**"状态不会被旧 checkpoint 回滚、多验证者状态一致、授权绑定到真实 tool 执行、或具备可证明隐私/形式化 soundness"**。

两者之间的差距不是措辞问题，而是 K.4 用三个独立 PID 的重放实验和源码审计实证出来的真实边界。

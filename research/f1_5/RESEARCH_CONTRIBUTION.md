# F1.5-C 研究贡献声明

- 基线：`b13f24d`（R6-F1.4.1-R2）
- 分支：`r6-f1-5-research-evaluation`
- 性质：只做证据审计与研究判断，不改任何电路/状态机/构造
- 日期：2026-11-27

约定：**[已证]** = 代码 + 测试/日志直接支撑；**[部分]** = 有实现但有明确边界；**[未证]** = 无证据或明确未实现。
本文严格区分：模型层正确性测试 ≠ 电路层证明；工程原型 ≠ 部署系统；单步证明链 ≠ 递归证明。

---

## 1. 当前真正实现的贡献

以下每项标注证据与限制，均基于本仓库当前分支的可核查文件。

### (1) 双层授权状态承诺结构 [已证，限规模]
- 内容：`GrantRecord` 承诺 → 内层 SMT（按 grant_id，depth 4/16 槽）→ `agent_leaf(inner_root, C_Q)` → 外层 SMT（按 tag）→ 全局根。[源码 `src/state.rs:41-69`、`src/smt.rs:106-139`]
- 证据：21 步多发行者序列每步 8 项增量 vs 全量重建一致性全 true（`results/f12_sequence_results.csv`）；真实 proof 链逐步公开根衔接（`results/f12_chain_output.txt:29-34`）。
- 限制：深度固定 4，最多 16 槽；无大于 16 的实验；witness/rebuild 都从叶集合全量重算（见 PERFORMANCE_AUDIT 问题 1）。**不声称可扩展到大规模集合。**

### (2) 多发行者授权状态聚合 [部分]
- 内容：不同 issuer 的 REGISTER 事件聚合到同一 tag=7 的 Agent 状态，聚合量为 (c_E, c_D, c_R, B)，`(c_E==0 or c_D==0) and B<=100` 策略在电路内强制。[源码 `src/f12.rs:288-345`、`src/full_circuit.rs:632-637, 669-671`]
- 证据：21 步序列含 issuer ∈ {10,11,12}，policy_ok 全 true；跨发行者 EXPORT+DELETE 冲突被 MockProver 拒绝（F1.3 策略负例，82 项测试中保留）。
- 限制：issuer 只是事件字段，参与 Poseidon 事件摘要绑定；**没有签名验证、没有 issuer 身份权威、没有持有者身份绑定**（`src/model.rs:7-9` 明示信任边界：Registry 在电路外验证签名）。"多发行者绑定同一主体"实际靠共享 tag 字段这一系统约定，不是密码学绑定。[推断]

### (3) 单步状态转换 ZK 证明 [已证，限单步]
- 内容：`FullCircuit` 对一条 REGISTER/REVOKE 事件证明 old→new 全局根、C_Q、version 的衔接；含 aggregate arithmetic、kind/action boolean、policy、epoch binding、old-leaf binding、u64 位分解、range lookup 等约束。[源码 `src/full_circuit.rs:593-682`]
- 证据：4 步真实 `create_proof`/`verify_proof` 全 VERIFY_OK + standalone REVOKE VERIFY_OK（`results/f12_chain_output.txt:26-36`）；过去旧叶攻击、跨发行者冲突、预算超限被拒（F1.1/F1.3 负例）。
- 限制：**每步一个独立证明，非递归 SNARK**；`src/bin/f12_chain.rs:5-7` 明确声明。链连续性靠 host 侧 `assert_eq!` 检查公开输入，非验证器库自动强制、非电路约束。

### (4) 全局策略约束 [已证]
- 内容：EXPORT 与 DELETE 互斥（`c_e*c_d=0`）、预算和 B ≤ 100（range lookup），且策略在电路内检查而非只在 Oracle 层。[源码 `src/full_circuit.rs:632-637, 669-671`]
- 证据：F1.3 两条 MockProver 负例（b_new=110 命中 lookup；跨发行者 EXPORT+DELETE 命中 policy gate），在 F1.4/F1.4.1 回归中保留。
- 限制：策略本身很简单（一个乘积 + 一个上界）；"全局"指单个 Agent 的聚合视图，不是跨 Agent 的全局策略。

### (5) 随机化聚合承诺 [部分]
- 内容：C_Q = H(D_Q, c_E, c_D, c_R, B, ρ_Q)，ρ_Q 为 OS CSPRNG 生成的 254-bit 秘密域元素，持久化于 AgentState，rebuild 复用不重采样；电路新增两条私有 advice 列绑定 ρ，公开实例仍 7 项且不含 ρ。[源码 `src/model.rs:191-195`、`src/state.rs:54-56`、`src/full_circuit.rs:155`]
- 证据：F1.3 枚举攻击在旧构造下 29,220 次恢复真值 (1,0,0,30)；F1.4 新构造下 496,213 次全空间零匹配，正确 ρ 可打开承诺（`results/f13_attack_output.txt`、`results/f14_attack_output.txt`）；错误 ρ 被电路拒绝。
- 限制：**不是形式化隐藏性证明**；只证明特定枚举攻击失败。ρ 的真实系统级生命周期（多进程、持久化、备份恢复、状态维护者）未实现。证明大小 +320 B，keygen/prove 有增长（见 PERFORMANCE_AUDIT）。

### (6) 撤销对聚合状态的影响 [已证]
- 内容：REVOKE 把记录从 ACTIVE 变 tombstone，c_r 增加、c_E/c_B 相应变化，旧叶承诺在电路内绑定为 ACTIVE record commitment（F1.1 soundness 修复）。[源码 `src/full_circuit.rs:648` old leaf binding gate]
- 证据：21 步序列含 5 次 REVOKE，撤销后聚合重算与电路证明一致；F1.1 六类旧叶攻击全拒；standalone REVOKE proof VERIFY_OK。
- 限制：撤销语义绑定于"可信事件摘要 + 外部提供的旧叶承诺"，不验证撤销权限或撤销理由。

### (7) 输出防护（F1.4.1 系列）[已证，限 Debug 通道]
- 内容：所有公开可访问的授权状态/witness 容器均以手写脱敏 `Debug` 输出，盲因子与私有授权字段不出现在 `{:?}` / `{:#?}` 及其嵌套中。[源码各 `impl fmt::Debug`]
- 证据：10 个 `f14_1_r2_*` 固定值正/负向测试，debug/release 82/82。
- 限制：仅覆盖标准 Debug trait；不覆盖手写拼接、serde/tracing、core dump；不声称形式化隐藏性。

**小结**：R6 真正稳固的资产是 (1)(3)(4)(6) 的**工程可验证性**——一个自洽的、带真实 Halo2 证明的单步授权状态转换原型，附带可审计的 privacy bug→fix 记录。(2)(5) 有明确但狭窄的边界，(7) 是安全加固不是新增密码学性质。

---

## 2. 与相关工作的差异

> 逐项来源与证据见 `RELATED_WORK_COMPARISON.md`、`RELATED_WORK_SOURCES.md`。
> 核心原则：使用 Halo2、Poseidon、SMT、随机化哈希承诺、ZKP、增量更新**单独都不算创新**；
> 必须说明组合后解决了哪个已有方案没解决好的具体问题。

### 2.1 不能算创新的部分（逐项排除）

| 机制 | R6 用法 | 已有工作 |
|---|---|---|
| 随机化哈希承诺隐藏统计 | C_Q = H(D_Q, c_E, c_D, c_R, B, ρ_Q)，ρ 秘密 | zk-ESA（EuroS&P 2017）§4.2 随机化指数 + Theorem 2 perfect ZK；§4.7 刷新摘要隐藏被更新集合【原文已读】 |
| 隐藏集合统计 + 动态更新 | 聚合 COUNT/SUM 随 REGISTER/REVOKE 变化 | zk-ESA §2.2/§3 ADD/REMOVE + COUNT/SUM；ZK Accumulators and Set Algebra（ASIACRYPT 2016）【原文/摘要】 |
| 简洁 ZK 证明集合状态更新 | 单步 old→new 根衔接 | CCS'22 INS-ARiSA 证明 `S'=S\{x}∪{x'}`【摘要】；ZKM 通用执行【原文片段】 |
| 多发行者匿名聚合 + 持有者绑定 | 多 issuer 聚合到同一 tag | Aggregate Anonymous Credentials（ACNS 2026）§1：RA 绑 upk 到唯一 tag、tag-based aggregate signatures、ZK 中 tag 不泄露【原文已读】；AnonCreds link secret aggregate proof【仓库】 |
| 授权额度 + 策略 + 撤销 + 并发 | 预算上界、互斥策略、tombstone | EMILIA（2026 IETF draft）：reserve-execute-commit、原子扣减、并发栅栏、冻结撤销、Tamarin 20 lemmas【仓库】 |
| Halo2 / Poseidon / SMT | 实现工具 | 标准现成工具 |

**结论**：R6 使用的每一项机制都已有成熟先例；"用了 ZK + 用了随机化承诺 + 用了 SMT"不构成贡献。

### 2.2 组合后可能成立的具体差异

把上述工作叠加后，R6 唯一没有被单一已有工作直接覆盖的交集是：

> **把 tag 绑定到"可变授权状态 commitment"（而非静态身份公钥），并按 grant_id 建立内层聚合、按 tag 建立外层聚合；在隐藏聚合统计的同时，由电路对完整有效授权集合强制执行策略（EXPORT/DELETE 互斥 + 预算上界），并证明 old→new 状态转换，同时保留撤销对聚合的影响。**

- 相对 **Aggregate AC 2026**：其 tag 绑定静态 upk、无可变状态、无策略、无撤销聚合；R6 的 tag 绑定 `agent_leaf(inner_root, C_Q)` 且随事件变化。这是结构差异，但仍是"绑定对象"的不同，不是新密码学机制。
- 相对 **zk-ESA**：R6 多了授权策略语义与撤销对聚合的影响；但 zk-ESA 的 hidden update、perfect ZK、540 B proof、O(1) update 在理论性质上更强——R6 无形式化隐私定义、证明大 18 倍、host 全量重算。
- 相对 **EMILIA**：R6 多了隐藏状态与 ZK 证明；EMILIA 在系统完整性与形式化验证上更强。

### 2.3 诚实评估

这个交集是**工程组合层面的窄差异**，不是新原语、不是新安全模型、不是可证效率优势。当前**没有**受控实验说明"该组合相对 Aggregate AC + ZK accumulator 或通用 zkVM 编码同样策略"的额外价值——这是 F1.5 要求回答却尚无数据支撑的核心问题。因此本文不把它写成"创新"，只写成"待验证的窄差异"。

---

## 3. 尚未解决的关键问题

### (1) Genesis 状态如何建立和证明 [未证]
首个 Agent 的创建是 host 侧初始化（`src/f12.rs:79-80` 注释、`src/bin/f12_chain.rs:5-7`），**不是电路证明的转换**。系统起点依赖外部信任，无 Genesis 正确性证明。

### (2) 状态分叉与回滚如何防止 [未证]
链连续性只在 `f12_chain.rs` 的 host `assert_eq!` 中检查；没有共识、没有检查点认证、没有防回滚机制。两个验证者对"当前状态根"可能不一致。

### (3) 多发行者身份如何可靠绑定 [未证]
issuer 仅作为事件字段进入 Poseidon 摘要；无签名验证、无 issuer 注册/撤销、无持有者 tag 与真实身份的密码学绑定。Registry 的"certified digest"是外部假设（`src/model.rs:7-9`）。

### (4) Registry 信任边界 [部分]
电路假设 Registry 已在链下验证签名并给出正确事件摘要；因此"签名有效≠事件真实"的鸿沟仍在信任边界内，不在证明系统内。这与冻结研究链 D3 系列的结论一致。

### (5) 证明链长期增长的成本 [未证]
n 个独立证明线性累加，验证者需存 n 个 proof 并逐条验证；无递归折叠。深度 4、16 槽限制未突破。

### (6) 随机化承诺的安全假设 [部分]
隐藏性依赖 Poseidon 建模为随机预言机 + ρ 保密；无形式化论证；枚举攻击复测仅在受限空间（c_E/c_D/c_R≤16, B≤100）内。ρ 生命周期无系统级实证。

### (7) 性能证据版本一致性 [缺口]
F1.2 benchmark CSV（9,472 B）已 stale，F1.4 随机化后未重跑正式 N 扫描；Oracle 状态更新耗时从未单独测量。任何论文性能表必须重跑并标注版本。

---

## 4. 研究决策

（待 F1.5-A 完成后，与 `FINAL_DECISION.md` 一并给出。）

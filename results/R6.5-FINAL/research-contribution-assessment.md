# R6.5-FINAL — 研究贡献评估

> 原则：不为证明过去投入值得而夸大。所有"候选方向"均不预先认定创新性。凡未检索核实的文献一律标记 `LITERATURE_REVIEW_PENDING`，不编造论文、作者、年份或性能数字。

---

## 6.1 工程贡献评估

### 6.1.1 已经形成的可复现工程资产

| 资产 | 说明 | 已有原语组合 vs 项目自身设计 |
|---|---|---|
| 可复现的 Halo2 Agent 授权状态转换原型 | B1 `AasmtCircuit`：内层 AASMT + 外层 SMT/V2 树 + Poseidon 承诺 + 7 项 public instance，K18 真实证明生成与验证 | **组合**：Halo2 0.4、Poseidon、Poseidon-based AASMT 均为已有原语；**自身设计**：把授权状态建模为带全局版本 GV 的增量状态树，并以 inner/outer 双树绑定非目标 Agent 子树 |
| B1 状态承诺结构 | `AasmtTree`/`IndexedTree` + old/new root + global_version 成对 checkpoint | **组合**：认证数据结构是成熟的；**自身设计**：把 `(R_global, GV)` 作为链单元 checkpoint 并显式绑进 public instance |
| 跨 epoch 正式密钥复用 | J.1 修复后同一 VK/PK 覆盖两个连续 REGISTER epoch；J.4 witnessless keygen 同一 PK 双 proof | **自身设计成分较高**：`Word::Const`→`Word::Copy(&ren)` 的定位与修复、witnessless 完整布局保留，属于对本电路的具体工程贡献；但这不是新的密码学构造 |
| witnessless 布局修复 | `AasmtWitness::for_unknown_layout` + `witness_value` 使 `without_witnesses()` 保持完整布局，pinned 逐字节一致 | **自身工程修复**：解决了一个具体的 Halo2 keygen 陷阱；可写成技术经验，但不足以单独构成研究贡献 |
| 跨进程 proof/instance 持久化与链验证 | K.2 在 `create_proof` 同点封存实际实例，Process B 独立磁盘加载验证 | **自身工程贡献**：识别"OS CSPRNG blinding 导致实例不可重建"这一真实复验障碍，并给出可复核的封存方案；属于证据工程，不是密码学创新 |
| 对抗性验证与安全边界审计 | K.3/K.3.1 八类恶意输入拒绝、K.4 重放与回滚边界实证 | **自身贡献**：诚实的边界刻画本身有方法论价值（区分 proof validity / continuity / anchor trust / anti-rollback / consensus）；但测试的是自己写的验证器，不是新机制 |

### 6.1.2 工程贡献的诚实上限

这些工作合起来构成 **"一个可复现、可复核、边界清楚的 Halo2 状态化授权工程原型"**。可以在技术报告或工程论文中作为系统实现贡献呈现，但：

- 没有提出新的密码学原语、新的安全性定义或新的复杂度改进；
- 没有与已有 ZK access control / verifiable revocation 系统做实验对比（`LITERATURE_REVIEW_PENDING`）；
- 所有"安全性"结论都是"在给定具体输入下未被拒绝/被正确拒绝"的工程命题，不是定理；
- 没有测量证明规模/验证时间相对基线的优势——早期 I 阶段的速度结论已被 J 阶段收紧为"VK 绑定具体 witness"的限定条件，不能外推为普遍性能优势。

**结论**：工程贡献真实、扎实，但属于"已有密码学原语的工程组合 + 严谨的证据闭环"，不构成独立的理论创新。

---

## 6.2 六个候选研究方向的冷静评估

对每个方向给出：已有基础 / 缺什么 / 需补相关工作 / 最可能的研究问题 / 可验证指标 / 主要失败风险。

### 方向 1：面向 Agent 的密码学授权状态转换
- **已有基础**：B1/B2 状态树、跨 epoch VK/PK 复用、真实 K18 证明、链连续性验证。
- **当前缺少**：形式化状态机语义与安全性定义（什么算"合法状态转换"）、与 capability-based security 的严格比较、对任意策略的表达力论证。
- **需补相关工作**：Stateful authorization、capability-based security、attribute-based access control 的形式化模型 —— `LITERATURE_REVIEW_PENDING`。
- **最可能的研究问题**：能否在隐藏授权状态细节的同时，公开证明一次状态转换满足给定策略且版本单调？
- **可验证指标**：约束数/proof size/verify time 随 Agent 数 N、策略复杂度的增长率；相对明文基线的额外开销。
- **失败风险**：存在既有的 ZK access control 工作已覆盖类似命题；本原型只是把 Merkle 状态机搬进 Halo2，无新机制。

### 方向 2：多 Agent 状态隔离和状态绑定
- **已有基础**：inner/outer 双树、非目标 Agent 子树绑定的历史攻击回归（R6.4-B.1.1）。
- **当前缺少**：通用隔离性定义（对任意 Agent 集合与任意更新序列）、独立性证明或强经验证据、与多租户状态机的比较。
- **需补相关工作**：Authenticated data structures、multi-tenant state isolation、private information retrieval 中的状态隔离 —— `LITERATURE_REVIEW_PENDING`。
- **最可能的研究问题**：在共享承诺下，能否证明一次更新只影响目标 Agent 子树而不泄露其他 Agent 的状态？
- **可验证指标**：被触碰子树节点数、proof size 随 Agent 数的增长、非目标 Agent 状态变化的检测率。
- **失败风险**：标准 Merkle 已提供子树绑定；若不能指出 ZK 带来的额外性质（如隐藏非目标子树），容易被归为工程实现。

### 方向 3：隐私保护的授权状态验证
- **已有基础**：随机 blinding、C_Q 聚合承诺、7 项 public instance 的固定编码。
- **当前缺少**：明确的泄露模型（谁能看到什么：验证者、其他 Agent、外部观察者）、不可链接性的形式化定义、对 blinding 是否足够的可证明分析。
- **需补相关工作**：Zero-knowledge access control、privacy-preserving policy evaluation、commitment-based privacy proofs —— `LITERATURE_REVIEW_PENDING`。
- **最可能的研究问题**：授权查询/验证过程中，公开实例泄露了多少关于策略、额度、状态更新轨迹的信息？能否在合理开销下消除？
- **可验证指标**：公开实例的字符串数/位数、跨会话可链接性实验的成功率、隐私开销比（proof size/time）。
- **失败风险**：blinding 可能不足以实现不可链接性；若泄露模型定义不严谨，审稿人会质疑隐私声明的意义。

### 方向 4：防回滚和撤销状态管理
- **已有基础**：K.4 精确刻画了缺口（无持久化 checkpoint、无 CAS、无生产调用方）；历史 R5-A 有增量auth state研究积累。
- **当前缺少**：任何实际 guard 实现；对"密码学机制是否不可替代"的论证——如果只是数据库 CAS，就不是研究贡献。
- **需补相关工作**：Verifiable revocation、replay protection、stateful blockchain / forward-secure signatures —— `LITERATURE_REVIEW_PENDING`。
- **最可能的研究问题**：在不可信存储上，能否用密码学承诺而非可信数据库实现可验证的单调状态前进？
- **可验证指标**：抗回滚检测率、状态更新延迟、存储开销、并发冲突处理成功率。
- **失败风险**：**最高**。若方案退化为"可信服务器保存最新 root + 比较"，则属于常规工程；必须找到密码学不可替代的部分才有价值。

### 方向 5：Agent tool execution 与密码学授权证明绑定
- **已有基础**：目前**几乎没有**——proof 与 tool request/schema/context/nonce/expiry/回执之间没有任何绑定代码。
- **当前缺少**：完整的问题定义（binding 到什么粒度：请求字节、schema 哈希、上下文摘要、时间窗口、执行结果）、与现有签名授权的比较基线、威胁模型。
- **需补相关工作**：Capability-based security、macaroon / macaroon-like attenuation、signed grants、agent tool sandbox、tool-use authorization —— `LITERATURE_REVIEW_PENDING`。
- **最可能的研究问题**：能否构造一个 ZKP，证明"授权有效且本次 tool call 符合策略约束"而不泄露策略细节或长期授权凭证？
- **可验证指标**：绑定字段覆盖度、策略隐藏程度、verify time、与 Ed25519 grant 基线的功能/开销对比。
- **失败风险**：高。若只是把 Ed25519 grant 包装成"密码学创新"，会被审稿人直接否定；必须与 capability security 做实质比较。

### 方向 6：Agent 授权状态查询中的访问模式泄露
- **已有基础**：最弱——目前只有状态承诺与 blinding，没有查询协议、没有访问模式保护。
- **当前缺少**：查询场景定义（谁查询谁的授权状态、查询频率、观察者能力）、泄露模型、任何 ORAM/PIR 集成。
- **需补相关工作**：ORAM、PIR、private access control、searchable encryption —— `LITERATURE_REVIEW_PENDING`。
- **最可能的研究问题**：授权状态查询的访问模式泄露了什么？在 ZK/承诺结构下能否以低于完整 ORAM 的成本保护它？
- **可验证指标**：访问模式泄露的信息量、查询延迟、带宽开销、相对 ORAM 基线的改进。
- **失败风险**：高。需要重密码学工具与严谨泄露模型；与成熟 ORAM/PIR 文献正面竞争，短期难出结果。

---

## 6.3 相关工作检查（本阶段只列主题，不编造结论）

以下主题全部标记 `LITERATURE_REVIEW_PENDING`——本阶段未检索、未核实任何具体论文：

| 建议主题 | 建议检索关键词 | 状态 |
|---|---|---|
| Zero-Knowledge Access Control | "zero-knowledge access control", "ZK policy proof" | LITERATURE_REVIEW_PENDING |
| Capability-Based Security | "capability-based security", "object capability", "macaroon attenuation" | LITERATURE_REVIEW_PENDING |
| Stateful Authorization | "stateful authorization", "stateful access control" | LITERATURE_REVIEW_PENDING |
| Verifiable Revocation | "verifiable revocation", "dynamic accumulator revocation" | LITERATURE_REVIEW_PENDING |
| Agent Tool Security | "LLM agent tool security", "tool use authorization", "agent permission" | LITERATURE_REVIEW_PENDING |
| Authenticated Data Structures | "authenticated data structure", "Merkle accumulator", "sparse Merkle tree" | LITERATURE_REVIEW_PENDING |
| Privacy-Preserving Policy Evaluation | "privacy-preserving policy evaluation", "hidden policy ZK" | LITERATURE_REVIEW_PENDING |
| Replay Protection and Rollback Resistance | "rollback resistance", "replay protection", "forward secure state" | LITERATURE_REVIEW_PENDING |

**明确声明**：以上主题没有任何论文、作者、年份或性能数字被本审计引用或断言。任何后续论文写作必须另行完成文献检索与核实。

---

## 6.4 总体判断

| 维度 | 判断 |
|---|---|
| 是否已有可发表的理论创新 | **否（当前证据下）**。工程原型扎实，但缺形式化定义、缺与相关工作对比、缺可证明新性质。 |
| 是否已有值得发表的系统/工程经验 | **可能**。witnessless keygen 陷阱、proof-instance 成对封存的必要性、重放边界的诚实刻画，可作为 systems/benchmark 类贡献的素材，但需与文献对比后判断。 |
| 是否值得继续投入现有电路做"再优化" | **不建议**。继续增加 K18 证明轮次或电路功能不会自动产生研究贡献；K.4 已说明边界不在密码学验证本身。 |
| 最应该补的是什么 | **问题定义 + 文献定位**。先把研究问题和泄露/威胁模型写清楚，再做最小实验；不要反过来。 |

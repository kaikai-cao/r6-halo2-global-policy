# F1.5-A 相关工作对照

- 基线：`b13f24d` · 分支：`r6-f1-5-research-evaluation`
- 日期：2026-11-27
- 逐项来源、年份、链接、核查深度见 `RELATED_WORK_SOURCES.md`
- 标记：**【原文】** = 实际读到论文正文/官方规范的具体机制（含章节/定理/表格）；**【仓库】** = 官方 README/草案；**【摘要】** = 仅摘要；**【推断】** = 判断；**未读** = 未定位，不等于不存在

---

## 1. 八维度对照表

| 工作 / 维度 | Multi-issuer | Global policy | Hidden state | Incremental update | Transition proof | Revocation | State trust | Proof cost |
|---|---|---|---|---|---|---|---|---|
| **R6（本原型）** | 部分：多 issuer 字段聚合到同一 tag，无密码学持有者绑定 [源码] | 是：电路内 `(cE==0 or cD==0) & B<=100`，限单 Agent [源码] | 部分：聚合元组由随机化 C_Q 隐藏；记录承诺/根公开；枚举攻击未命中 [实验] | 否（host）：SMT 无缓存，witness/rebuild 全量重算；电路只证明单步 [源码] | 是（单步）：old→new 根/C_Q/version 衔接；非递归 [源码] | 是：tombstone 影响聚合，旧叶电路绑定 [源码] | 是：依赖 Registry 链下验证签名并提供摘要 [源码] | prove 16.9–21.1 s、verify 0.24–0.32 s、proof 9,792 B、keygen 45.9 s（F1.4 链，单次） |
| **zk-ESA（EuroS&P 2017）** | 否【原文 §2.2 单 owner】 | 否【原文：SUM/COUNT 是查询，无策略】 | **是**【原文 Theorem 2 perfect ZK；§4.2 随机化指数；§4.7 刷新所有摘要隐藏被更新集合】 | **是**【原文 §2.2 `update` ADD/REMOVE；客户端 O(1) 乘除；Table 2 update 2.4×10⁻⁶ s】 | 部分【原文 §4.7 用 ZK 成员查询检验更新前置条件 + 新摘要正确性，非带策略的状态转换】 | 否（REMOVE=集合删除，非凭证撤销）【原文】 | 部分【原文：公开可验证/可更新；owner/server 分工，隐藏性依赖该设置】 | **有数据**【原文 Table 2：n=1000 prover 3.6 s/verify 9 ms/proof 540 B；n=10⁴ prover 360 s；渐近 prover 二次】 |
| **CCS'22 HARiSA/INS-ARiSA** | 否【原文】 | 部分【原文：CP-SNARK 可组合证明谓词 P(u₁..u_m)，非授权全集策略】 | **是**【原文 Theorem 2：ZK under DDH-II；§V 更新集合 U 仅以承诺 c_U 出现、witness 随机化】 | 是【原文 §V：批量插入/更新，常量大小证明】 | **是**【原文 §V：证明 `acc′=Acc.Ins(pp,acc,U)` 且 U 隐藏】 | 否【原文：集合删除≠凭证撤销】 | 部分【原文 §V：初始 acc 被假定 trusted，仅证明 acc′ 正确】 | 部分【原文 §1.1：prover 比 Merkle 快数量级；完整 benchmark 表未读】 |
| **ZKM / zkMIPS** | 否 | 否 | 否（针对授权状态） | 部分（VM continuation） | 部分（通用执行有效性，非授权状态转换） | 否 | 否（不维护授权状态） | 仅 zkVM 工程数字（11.89 KHz），与 R6 不可比【原文片段】 |
| **AnonCreds v1** | **是**【仓库：同一 link secret 绑定多凭证 + aggregate proof】 | 否（谓词证明 ≠ 全集策略）【推断】 | 部分【仓库：盲签名/选择性披露/unlinkability；无聚合统计隐藏】 | 部分【原文（第三方§7）：撤销累加器可更新】 | 否（证明签名与谓词，非状态转换）【推断】 | **是**【原文§7：accumulator-based non-revocation ZKP，不影响全局策略】 | **是**【仓库/原文：ledger accumulator + Revocation Manager + Witness Server】 | 部分/未知【官方 wart：RSA-2048、撤销扩展性差；无统一 proof 数字】 |
| **Aggregate AC（ACNS 2026）** | **是**【原文 §1：多 issuer 独立签署→单紧凑凭证；RA 绑 upk 到唯一 tag】 | 否【原文：无策略语言】 | 部分【原文：tag/upk/未披露属性在 ZK 中不泄露；无聚合统计随机化隐藏】 | 否【推断：静态凭证一次性非交互聚合】 | 否【原文：证明持有 + tag 相等，非状态转换】 | 未知（§1/附录未提，正文未读） | 部分【原文：可信 RA 注册绑定，无持续状态维护者】 | 部分【摘要称有 benchmark，数字未读】 |
| **EMILIA（2026 IETF draft）** | 否（单 issuer pinned key；parent capability ≠ 多发行者聚合）【原文 §3/§4.1】 | 部分【原文 §9.1：`total-consumed-reserved` 预算约束 + scope 前置；但策略各依赖方本地配置，非密码学全集策略】 | **否**【原文 §15："does not provide … a zero-knowledge receipt"；§16："Hashing a low-entropy scope or identifier does not make it confidential"，明确承认暴露额度/角色/对手方/时间】 | **是**【原文 §9.1/§9.3：reserve/commit 原子增量记账、fencing 并发、不可猜预留令牌】 | **否**【原文 §3/§15：依赖可信事务状态机 + Ed25519 证据，无 ZK 前后状态证明】 | 部分【原文 §9.1 拒绝 revoked capability；§1.2 明确撤销分发不在范围内】 | **是**【原文 §3：capability store 与 effect adapter 明确可信】 | 不适用（无 ZK 证明；成本为数据库事务+签名） |

---

## 2. 每项工作的实质覆盖与差异

### 2.1 zk-ESA（EuroS&P 2017）—— 对"隐藏聚合统计"主张最致命的对照

**已支持**【原文全文已读】：
- 动态集合 ADD/REMOVE 的 O(1) 更新（§2.2、§3，Table 2 实测 2.4×10⁻⁶ s）。
- SUM/COUNT/MIN/MAX/RANGE/交并差及任意嵌套的简洁证明（§3、§4）。
- **零知识扩展 Theorem 2：perfect ZK**；§4.2 随机化指数 `r1..r4`；§4.5 COUNT 证明用随机项 `r5` 使模拟器可无集合生成同分布证明。
- §4.7 原文："the identity of the updated set is leaked during the update … easily hided by rerandomizing and refreshing the digests of all sets during each update"——**隐藏"哪个集合被更新"已有先例**。
- 性能：n=1000 prover 3.6 s / verify 9 ms / proof **540 B**；n=10⁴ prover 360 s；prover 二次时间、验证/证明大小渐近最优。

**未覆盖**【原文】：单 owner/服务器模型，无 issuer/持有者绑定，无授权策略（SUM/COUNT 是查询而非策略），无凭证撤销语义。

**与 R6 的实质差异**：R6 的 (c_E,c_D,c_R,B) 聚合本质是对授权记录集合做 COUNT/SUM 并附加策略与撤销；zk-ESA 在原语层已提供 SUM/COUNT + perfect ZK + 动态更新 + 公开可验证更新，且证明大小 540 B、更新微秒级，远优于 R6 的 9,792 B / 16–21 s / host 全量重算。

**对创新性的影响**【推断】：**"随机化隐藏聚合统计 + 动态更新 + 简洁证明"单独不构成创新**——zk-ESA 2017 已覆盖且理论更强（perfect ZK，有 Theorem）。R6 只能把贡献收窄到"特定授权语义 + 具体工程实例"，不能声称新的隐藏集合统计原语。R6 的随机化 C_Q 与 zk-ESA §4.2/§4.7 同构，是**已知技术的工程实例化**。

### 2.2 CCS'22 HARiSA/INS-ARiSA

**已支持**【原文片段 §1.1 / Theorem 2 / §V】：
- HARiSA：Theorem 2（Fig.2）明确 "secure CP-SNARK: succinct, knowledge-sound under the adaptive root assumption, and **zero-knowledge under the DDH-II assumption**"；关键技术是"randomization method for RSA accumulator witnesses"。
- B-INS-ARiSA：**精确证明隐藏更新**——`acc′=Acc.Ins(pp,acc,U)`，"the set of elements added U is not publicly provided, but instead a succinct commitment of it c_U"。这是**隐藏集合的增量状态转换 ZK 证明**，与 R6 单步转换证明同一抽象层级。
- 成本论述：§1.1 朴素编码 RSA 验证 ≈1.8·m M constraints、Ozdemir 固定 5 M constraints，批次优势阈值 2²⁰ 元素集/≈1300 值；prover 比 Merkle 快数量级。

**未覆盖**【原文】：发行者/主体绑定、授权策略、撤销语义、grant_id 内层结构。

**关键差异（对 R6 有利）**【原文 §V】：CCS'22 明确假设 **"The accumulator acc is assumed to be trusted"**——只证明 acc′ 相对 acc 正确，不证明初始状态可信。R6 同样有 Genesis host 初始化假设，因此两者在"初始状态可信"上处境相似，R6 不能据此声称优势；但 CCS'22 依赖 RSA + DDH-II 假设，R6 依赖 Poseidon 随机预言机假设——**假设类型不同，不构成强弱关系**，无权声称更安全。

**影响**【推断】：确认"隐藏更新的增量状态转换 ZK 证明"在 2022 年已有严格方案（有定理、有 ZK 假设）；R6 不能声称"首次证明集合状态更新"。R6 相对它的真实差异只在语义层（授权策略/撤销/grant_id），不是证明机制层。正式论文若要断言边界，需补读完整 benchmark 表。

### 2.3 ZKM / zkMIPS

**已支持**【原文片段】：通用 ZK 执行（ANSI C / MIPS 程序）、ZK RAM（BubbleCache O(log n)）。

**未覆盖**【否定性检索】：无授权额度、撤销、策略语义；"资源约束"指证明系统内存/分段/GPU 工程约束，非授权配额。

**影响**【推断】：R6 不能声称"首次用 ZK 证明有状态转换"——通用 ZK 执行早已覆盖。ZKM 是 R6 可复用的执行层，不是授权语义现有技术；R6 与它没有公平的成本对比数据。

### 2.4 AnonCreds

**已支持**【仓库+原文片段】：同一 link secret 绑定多凭证；"Aggregate proof that same linked secret used in all source verifiable credentials"；predicate proofs；选择性披露；accumulator-based non-revocation ZKP；发布到 VDR。

**未覆盖**【推断】：无"对主体全部有效授权的集合级统计（COUNT/SUM）作隐藏并施加全局策略"；无增量状态根转换证明。

**差异**：AnonCreds 强在持有者绑定 + 撤销 + 成熟标准；R6 强在隐藏统计 + 策略 + 转换证明，弱在身份绑定（issuer/tag 无密码学绑定，依赖外部 Registry）。

**影响**【推断】：**"多发行者凭证绑定同一主体 + 撤销"已被 AnonCreds 以更成熟方式解决**。R6 宣称"多发行者授权聚合"会被直接对比；可辩护差异只剩"隐藏聚合统计 + 策略 + 状态转换证明"的组合。

### 2.5 Aggregate Anonymous Credentials（ACNS 2026）—— 与 R6 结构上最接近

**已支持**【原文 §1+附录】：多发行者独立为同一用户签署不同属性→组合成单个紧凑凭证；RA 把用户公钥绑到唯一 tag（对 (public key, tag) 签名）；`tag-based aggregate signatures`；只有同 tag 凭证可聚合，防止跨身份组合伪造；ZK show 证明"知道注册密钥 + 持有有效聚合凭证 + tag 相等"，**tag 与公钥全程不泄露**。

**未覆盖**【原文/推断】：无策略语言、无 grant_id 内层、无累积可变状态、无撤销对聚合的影响、无随机化聚合统计隐藏、无状态转换证明。

**与 R6 的关键差异边界**：Aggregate AC 的 tag 绑定的是**静态身份公钥**，不是**可变 Agent 状态 commitment**。R6 的外层按 tag 绑定的是会随事件变化的 `agent_leaf(inner_root, C_Q)`，内层按 grant_id 累积授权记录、支持撤销 tombstone。**"把 tag 绑定到可变状态并证明其转换"是 R6 与该工作的结构差异。**

**影响**【推断】：R6 不能声称"多发行者匿名聚合 + tag 绑定"创新（已被此工作覆盖），但可主张"tag 绑定到可变授权状态 + 转换证明"这一更窄的差异——需补读其 §2–§6 与撤销/成本部分后确认。

### 2.6 EMILIA（2026 IETF draft）

**已支持**【草案正文逐节读取】：bounded capability receipt（§4.1：authorization+SHA-256 digest、scope、budget amount/unit/scale、holder commitment、parent digest+delegation evidence、not_before/expires_at）；§9.1 Reserve 在**单一可序列化事务**中拒绝 expired/revoked/已见 operation ID、强制 `amount ≤ total-consumed-reserved`、生成不可猜预留令牌；§9.3 Commit 原子地把 reserved 转 consumed；§10 narrowing-only delegation（子凭证不得超期、超额、改单位、扩范围）；§3 明确 capability store 与 effect adapter 可信；官方 README 称 Tamarin 20 lemmas、35 项安全声明、264 个证据文件（【仓库】级证据，未逐条复核）。

**未覆盖**【原文明确，关键】：§15 "It does not provide a post-quantum signature profile or **a zero-knowledge receipt**"；§16 "Capability receipts and operation records can reveal spending limits, organizational roles, intended action classes, counterparties, and timing … **Hashing a low-entropy scope or identifier does not make it confidential**"；§1.2 明确 revocation distribution 不在范围内。即**无 ZK、不隐藏状态、明确承认哈希不保密**；§9.1 的 revoked 拒绝只是本地策略检查，不是密码学撤销证明。

**差异**：EMILIA 在**系统层**（预算守恒、并发栅栏、撤销拒绝、事务语义）远超 R6；R6 在**密码学层**（隐藏聚合统计、ZK 状态转换证明）是 EMILIA 明确放弃的能力。两者都依赖可信状态维护者（EMILIA 的 capability store §3；R6 的 Registry）。**诚实结论**：EMILIA 不是 R6 的"技术落后版本"，而是不同信任模型下的工程方案；把 R6 包装成"EMILIA 的 ZK 升级版"需要补做隐藏状态与 ZK 收据的完整设计，当前不具备。

**影响**【推断】：**"授权额度 + 撤销 + 并发状态更新 + 策略强制"作为系统问题已被 EMILIA 以更完整、有形式化证据的方式解决**。R6 不能把这些当研究空白；唯一可能的问题空间是"隐藏授权状态下是否仍能高效证明这些约束"——而这又回到 zk-ESA / Aggregate AC 的覆盖，形成夹击。

---

## 3. 贡献边界综合判断【推断】

| R6 声称的能力 | 已被谁覆盖 |
|---|---|
| 隐藏聚合统计（SUM/COUNT）+ 动态更新 + 随机化隐藏被更新对象 | **zk-ESA 2017（原文，perfect ZK，540 B proof，O(1) update）** |
| 多发行者绑定到同一主体 + 匿名聚合 + tag 隐藏 | **Aggregate AC 2026（原文 §1）**、AnonCreds |
| 授权额度 + 策略 + 并发状态 + 撤销 + 形式化验证 | **EMILIA 2026（Tamarin 20 lemmas）** |
| 用 ZK 证明集合/状态更新 | CCS'22 INS-ARiSA、ZKM 通用执行 |
| Halo2 / Poseidon / SMT / 随机化承诺 | 标准工具，非贡献 |

**R6 可能成立的、尚未被单一上述工作直接覆盖的交集**【推断】：
> 对"同一主体下、多发行者的授权记录集合"，在**隐藏聚合统计**的同时，**由电路强制这些统计上的授权策略（互斥 + 预算上界）并证明状态转换**，同时保留撤销对聚合的影响与按 grant_id 的内层结构。

该交集确实存在：zk-ESA 不处理授权策略语义；Aggregate AC/AnonCreds 不做隐藏集合统计与可变状态转换；EMILIA 不隐藏状态也不做 ZK 状态证明。但它是**多个成熟能力的工程组合**，不是新原语。

**成立所需条件（当前均未满足）**：
1. 把交集成清晰问题陈述，而非功能清单；
2. 提供受控对比（相对"通用 zkVM 编码同样策略"或"Aggregate AC + ZK accumulator 组合"）说明额外价值——当前无此类数据；
3. 补齐形式化隐私定义、Genesis、身份绑定与真实成本数据——当前均缺失。

**最终判断倾向**【推断】：现有证据不足以支撑"新原语/首次"级论文主张；最多支撑一篇**系统/应用类**短文，且必须诚实定位为"已知密码学组件在授权状态转换上的工程组合 + 一个 privacy bug→fix 的可审计案例"。详见 `FINAL_DECISION.md`。

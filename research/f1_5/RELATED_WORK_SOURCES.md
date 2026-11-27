# F1.5-A 相关工作来源清单

- 基线：`b13f24d` · 分支：`r6-f1-5-research-evaluation`
- 日期：2026-11-27
- 原则：**不凭摘要下结论**；每项标注实际核查到的位置与核查深度。

核查深度标记：
- **【原文】** = 实际读取论文正文/官方规范的具体机制段落（含章节/定理/表格）
- **【仓库】** = 官方 repo README / 草案页面的原文片段
- **【摘要】** = 仅读到摘要或搜索结果转录，正文未读（明确标注）
- **【推断】** = 基于已读内容的判断
- **身份待确认** = 无法可靠定位唯一工作；列出候选并说明

> 核查由两条独立路径完成并交叉验证：主执行者定向检索 + 独立核查 agent 的原文读取。agent 成功下载并读取了 zk-ESA 全文 PDF 与 Aggregate AC 的 §1/附录转录。凡两路结论冲突，以读到原文者为准。

---

## 1. zk-ESA

**准确身份**：Yupeng Zhang, Jonathan Katz, Charalampos Papamanthou,
*"An Expressive (Zero-Knowledge) Set Accumulator"*, IEEE EuroS&P 2017, pp. 158–173,
DOI 10.1109/EuroSP.2017.35。
**zk-ESA 是该文第 4 节的零知识扩展，不是独立命名的论文。**

来源：
- 原文 PDF（已下载并提取全文）：https://www.cs.yale.edu/homes/cpap/published/accumEUROSP2017.pdf
- IEEE 元数据：https://ieeexplore.ieee.org/document/7961978
- 机构条目（完整摘要）：https://experts.illinois.edu/en/publications/an-expressive-zero-knowledge-set-accumulator

核查深度：**【原文】** §2.2、§3（COUNT/SUM 段）、§4.1–4.7、Table 2、Theorem 1/2。

原文关键位置：
- §3 **Theorem 1**：correct + sound under Assumptions 1–3。
- §4.1 **Theorem 2**：correct + sound + **perfect ZK**（对无界敌手）。
- §4.2：随机化指数 `r1,r2,r3,r4`，`aux_A=(r1,r2,r3,r4)` 交给 prover。
- §4.5：COUNT 证明 `π1=g^{q1(s,t)+r5 t}`、`π2=g^{q2(t)-r5(s-1)}`，模拟器可无集合生成同分布证明。
- §4.7 原文关键句："the identity of the updated set is leaked during the update … However, this information can be easily hided by rerandomizing and refreshing the digests of all sets during each update."
- §2.2：`update(d_A,upd,pk)`，UPD={(ADD,x),(REMOVE,x)}；§3 客户端 O(1) 乘除更新。
- Table 2（n=1000）：prover 3.6 s、verify 9 ms、proof **540 Bytes**、update 2.4×10⁻⁶ s、server storage 60 MB；n=10⁴ prover 360 s。

同方向更早工作（用于判断覆盖广度）：
- Ghosh, Ohrimenko, Papadopoulos, Tamassia, Triandopoulos, *"Zero-Knowledge Accumulators and Set Algebra"*, ASIACRYPT 2016, LNCS 10032, pp. 67–100, DOI 10.1007/978-3-662-53890-6_3。来源：https://dl.acm.org/doi/abs/10.1007/978-3-662-53890-6_3 。核查深度：**【摘要】**。摘要明确 hiding："leak nothing about a dynamic set that evolves via element insertions/deletions"，并给出 real-ideal 形式化隐私定义与 perfect ZK 动态通用累加器。

## 2. CCS 2022 动态累加器

**准确身份**：Campanelli, Fiore, Han, Kim, Kolonelos, Oh,
*"Succinct Zero-Knowledge Batch Proofs for Set Accumulators"*, CCS '22, pp. 455–469；
ePrint 2021/1672；方案 **HARiSA / INS-ARiSA（B-INS-ARiSA）**。

来源：
- https://eprint.iacr.org/2021/1672.pdf
- https://doi.org/10.1145/3548606.3560677

核查深度：**【原文片段】**（ePrint abs 页 + 搜索引擎索引的 PDF 正文片段 §1.1、Fig.2/Theorem 2、§V；CORE 镜像下载被反爬拦截，未获完整 PDF）。

正文关键句【原文明确】：
- §1.1："a new **randomization method for RSA accumulator witnesses** (needed to obtain zero-knowledge) and a new way to prove the accumulator verification in zero-knowledge in a SNARK **without encoding RSA group operations in the constraint system**."
- Theorem 2（Fig.2 HARiSA）："The construction in fig. 2 for the relation R̃_mem is a secure CP-SNARK: succinct, knowledge-sound under the adaptive root assumption, and **zero-knowledge under the DDH-II assumption**."
- §V（B-INS-ARiSA）："For set-insertion we need to prove that Acc.Ins(pp,acc,U)=acc′, where acc and acc′ are public but **the set of elements added U is not publicly provided**, but instead a succinct commitment of it c_U. The accumulator acc is assumed to be **trusted** … however for acc′ we do not make this assumption."
- §1.1：朴素编码 RSA 验证 ≈1.8·m millions constraints；Ozdemir 方案固定成本 5 millions constraints，批次优势阈值 2²⁰ 元素集/≈1300 值。

**限制**：具体 benchmark 表未完整读取；成本比较停留在原文论述层。"未读到"≠"不存在"。

## 3. ZKM（身份歧义，任务描述与可靠来源不符）

两种候选：
- 候选 A（学术）：David Heath, Yibin Yang, David Devecsery, Vladimir Kolesnikov,
  *"Zero Knowledge for Everything and Everyone: Fast ZK Processor with Cached RAM for ANSI C Programs"*, ePrint 2022/810。文中自称 "ZKM: ZK machine"。来源：https://eprint.iacr.org/2022/810.pdf 。核查深度：**【原文片段】**（Introduction/Notation/§9 转录）：§9 实测 11.89 KHz，约 5.5× 优于 [HK20a]；编译器≈6 KLOC、ZK machine≈3 KLOC。
- 候选 B（项目）：**zkm.io / ProjectZKM 的 zkMIPS** 通用 zkVM，MIPS32r2 + Plonky3/Koala，STARK→Groth16/PLONK，Entangled Rollups 递归跨链；zkMIPS 1.0（2025-05）。来源：https://www.zkm.io/whitepaper/zkmips-v2 。核查深度：**【摘要/二手】**，官方白皮书正文未读。

**关键结论**：任务包中"ZKM 覆盖授权额度、撤销、状态历史、资源约束"的描述**无法与任一可靠原文对应**。对两类候选的检索均为**否定性结论**：它们没有授权额度/配额模型、没有撤销语义；"资源约束"指证明系统的内存/分段/并行/GPU 工程约束，非授权额度。ZKM 应视为**可被 R6 复用的通用执行层**，而非授权语义现有技术。

## 4. AnonCreds

**身份**：Hyperledger / AnonCreds 项目，v1.0（CL Signatures）/ v2.0（BBS+ 等，草案）。

来源：
- 官方规范仓库 README（原文）：https://raw.githubusercontent.com/anoncreds/anoncreds-spec/main/README.md
- 规范渲染入口：https://anoncreds.github.io/anoncreds-spec/
- 实现仓库：https://github.com/anoncreds/anoncreds-rs
- 官方演示（IIW35, 2022-11-15）：https://docs.google.com/presentation/d/1L7y_XMo_1Gc2-xAPZAZDBq745kZ8VZl_YrOj8A9FF9Q/htmlpresent
- 第三方技术分析 PDF §7（签发/撤销累加器的机制转录）：由核查 agent 读取；具体 URL 未固化，故本清单不把它作为主引用。
- Credo 文档格式对比（实现层佐证）：https://credo.js.org/guides/next/credential-formats

核查深度：**【原文】官方规范逐字段落 + 独立数学分析 PDF 全文读取（2181 行，§6/§7/§7.2.3）+ 官方 README/演示**。

官方规范逐字关键句【原文明确】：
- §Introduction："By using the same link secret for every Credential that is issued to the Holder, the Holder can **prove the affiliation of multiple Credentials at presentation time**."
- §Holder Create and Store Link Secret："This allows for verifiers to verify that all of the credentials used in generating a presentation with attributes from multiple credentials were all issued to the same Holder without requiring the Holder to disclose the unique identifier (link secret)."
- §Generating a Credential Definition With Revocation Support："The revocation scheme uses a pairing-based dynamic accumulator defined as a variant of the CKS scheme but with a Type 3 elliptic curve pairing instead of a Type 1 pairing."

独立数学分析（https://raw.githubusercontent.com/My-DIGI-ID/eesdi-docs/main/anoncreds%20analysis/Anonymous_Credential_protocol_in_Indy-5.pdf）逐字关键句【原文明确，第三方意见】：
- §6："a long-term private ID is inserted into every credential as value m1 … setting the random value m1^e … to the same value for all credentials."
- §7：issuer 发布 `acc_V=∏_{j∈V} g'_{L+1-j}`，holder 用 witness w 证明 `e(g_i,acc_V)=z·e(g,w)`；撤销即从 V 删除索引并更新累加器（§7.3/Table 11）。
- 该分析 2025 版指出 holder 无法向 verifier 证明 CNR 确属 Cp，"rendering him unable to securely check the revocation status of credentials at all"——**第三方分析意见，非官方规范**，写入论文须标注并核对 v2.0 草案。

WG 笔记（https://lf-hyperledger.atlassian.net/wiki/spaces/ANONCREDS/pages/50331649）【原文明确】：10000 deltas≈500 ms，每 delta 48 字节。

旧版核查的官方 README/演示逐字关键句（保留）：

官方 README 逐字关键句：
- "Holder binding based on the use of unrevealed identifiers to prevent correlation based a holder identifier."
- "The use of predicate proofs to reduce the sharing of PII …"
- "A revocation scheme that proves a presentation is based on credentials that have not been revoked by the issuers without revealing correlatable revocation identifiers."
- "presentations sourced from multiple credentials"

官方演示逐字关键句：
- "Presentation derived from multiple source verifiable credentials with same linked secret"
- "Aggregate proof that same linked secret used in all source verifiable credentials"
- "Linked Secret Pederson Commitment to the link secret …"
- "Revocation Accumulator-based proof of non-revocation ZKP"
- 官方列出的 wart："Revocation works but lacks scaling"、"CL-Signatures uses RSA, and currently 2048 bit keys"

## 5. Aggregate Anonymous Credentials

**准确身份**：Mercer, El Khiyaoui, De Caro, Androulaki（IBM Research Zurich）,
*"Efficient Aggregate Anonymous Credentials for Decentralized Identity"*, ACNS 2026, pp. 247–275；
ePrint 2025/1724（2025-09-22 收到，11-25 修订）；DOI 10.1007/978-3-032-32575-4_10。

来源：
- https://eprint.iacr.org/2025/1724
- https://doi.org/10.1007/978-3-032-32575-4_10

核查深度：**【原文】§1 Introduction（PDF 转录）+ 附录 A Game 0–4 片段**；§2–§6 正文未读。

§1 逐字关键句：
- "multiple issuers may independently certify different attribute values for the same user … credentials received from different issuers to be combined into a single and compact credential"
- "a trusted registration authority (RA) registers users' public keys … RA … binds the user's public key to a unique tag, by producing a signature over the pair (public key, tag), which later serves as a proof of registration"
- "issuer then uses tag-based aggregate signatures to sign the user's attribute value together with the user's tag"
- "only attribute credentials associated with the same tag can be aggregated, which prevents … combining credentials across identities and forging new ones"
- ZK show 语句："(1) she knows the secret key of a registered public key; (2) she holds a valid aggregate credential …; (3) the tag associated with the registered public key is the same as the tag associated with the aggregated credentials. At no point … is the tag or the public key revealed"
- 附录 A Game 3：`ψ ← DS.Sign(sk, upk || τ)`，RA "register users only once and reject duplicate requests"；Game 0–8 证明 Theorem 1（real/ideal）。
- 实例化：BLS tags + AGHO structure-preserving signatures + Schnorr/Sigma protocols of knowledge；有 benchmark 但数字未读。

**这是与 R6 "按 tag 绑定 + 多发行者聚合"结构上最接近的工作。**

## 6. EMILIA

**身份**：EMILIA Protocol（2026 年 AI agent 授权控制面 / 行动后果防火墙），非学术论文。

来源：
- IETF Internet-Draft `draft-schrock-ep-bounded-capability-receipts-00`（I. Schrock, EMILIA Protocol, Inc., 2026-07-19，expire 2027-01-20）：https://auth.ietf.org/doc/draft-schrock-ep-bounded-capability-receipts/00
- 官方仓库：https://github.com/emiliaprotocol/emilia-protocol
- 项目说明镜像（含 README 转录）：https://mcpservers.org/zh-CN/servers/emiliaprotocol/emilia-protocol

核查深度：**【原文】IETF 草案纯文本已逐节读取**（§1、§1.2、§3 Trust Model、§4/§4.1、§9.1 Reserve、§9.3 Commit、§10 Narrowing Delegation、§15 Cryptographic scope、§16 Privacy）；纯文本链接 https://www.ietf.org/archive/id/draft-schrock-ep-bounded-capability-receipts-00.txt 。

草案正文逐字关键句【原文明确】：
- §9.1 Reserve："In one serializable transaction … the store MUST: … **reject an unknown, not-yet-valid, expired, or revoked capability**; … reject any already-seen operation ID …; verify that the amount is positive and **no greater than total - consumed - reserved**; increase reserved by the amount; create an operation in state reserved with an **unguessable reservation token** …"
- §9.3 Commit："decrease reserved, increase consumed by the same amount, and make the operation terminal"；§9.4：不能证明未跨越 effect boundary 则 MUST commit indeterminate 并计费。
- §10 Narrowing Delegation："A child capability MUST NOT outlive its parent, exceed the authenticated amount delegated from the parent, change unit or scale, or broaden the parent's scope."
- §3："The **capability store is trusted to serialize state transitions** and retain committed operation records. The effect adapter is trusted …"
- §15（关键）："This version uses SHA-256 and Ed25519. **It does not provide a post-quantum signature profile or a zero-knowledge receipt.**"
- §16（关键）："Capability receipts and operation records can reveal spending limits, organizational roles, intended action classes, counterparties, and timing … **Hashing a low-entropy scope or identifier does not make it confidential.**"
- §1.2：revocation distribution 明确不在范围内（"does not define … revocation distribution"）。

draft 摘要逐字关键句：
- "A signed token alone cannot enforce a shared budget across replicas, survive retries safely …"
- "The receipt binds an issuance authorization, a closed action scope, a budget with explicit units, a holder proof, an expiry, and any parent capability."
- "The state protocol atomically refuses overspend and replay, fences concurrent owners, and charges an indeterminate operation when an external effect may have occurred."
- "It also defines narrowing-only delegation and evidence interfaces."
- 限制（原文）："does not make a bearer token into human approval, does not provide offline global double-spend prevention …"

目录：§4 Receipt（4.1 Required Fields / 4.2 Signature Input and Receipt Digest / 4.3 Verification）、§5 Issuance Authorization、§7 Holder Proof and Threshold Custody、§9 Reserve/Execute/Commit（9.1 Reserve / 9.2 Effect Boundary）。

官方 README 片段：Authority program = "finite authorization, explicit scope, budget or units, expiry, delegation and usage rules"；CAID 精确动作标识；AEC 结果 SATISFIED/UNSATISFIED/INDETERMINATE；Gate 在执行边界验证并一次性消费；证据 EP-RECEIPT-v1（Ed25519 内联公钥）；形式化证据 TLA+/Tamarin/Alloy；生产依赖 durable provenance ledger + shared atomic consumption store + pinned keys。
【原文片段】"resolves 35 security claims over 264 hashed evidence files, verifies 20 Tamarin lemmas across two composed Dolev-Yao models — 17 all-traces obligations and 3 exists-trace reachability witnesses"。

---

## 来源可信度与局限（诚实边界）

- **读到达原文核心机制的只有两项**：zk-ESA（全文，Theorem 1/2 + §4 + Table 2）与 Aggregate AC（§1 + 附录 A）。这两项的结论最硬。
- **CCS'22 只读到摘要**、**AnonCreds 未读官方 spec 正文**、**EMILIA 未读 draft 逐节与源码**、**ZKM 官方白皮书正文未读**。"未读到"不等于"不存在"。
- 若把 R6 的某项边界写成"首次/唯一"，正式投稿前必须补读 Aggregate AC 的 §2–§6、CCS'22 的 INS-ARiSA 构造与隐私定义、AnonCreds 官方 spec 正文。
- 本清单不把 zk-ESA 拆成独立论文、不虚构 CCS 2022 论文标题、不把任务包中无法对应的 ZKM 描述当成事实。

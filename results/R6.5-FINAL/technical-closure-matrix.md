# R6.5-FINAL — 关键技术问题闭环矩阵

> 证据类型标注：`[S]` 生产源码核验（本审计直接用 Read/Grep 读取固定源码）；`[L]` 原始实验日志/结果文件（非报告转述）；`[H]` 外部 Python 对原始字节的 SHA256 复算；`[R]` 阶段报告正文（作者陈述，需与其他证据交叉）。
> 本矩阵不把 `[R]` 单独作为闭环依据。每个"已修复/已验证"结论至少有一个 `[S]`/`[L]`/`[H]` 支撑。

---

## 1. J → J.1：动态 epoch 绑定导致跨 epoch VK/PK 不可复用

| 项 | 内容 |
|---|---|
| 原始问题是否真实 | 是。`[R]` J 报告 NO-GO-J：T0 在同一 VK/PK 下 verify 成功，T1 合法 witness 在同一 PK 下 create_proof 成功（16,512 B）但 verify 失败 `ConstraintSystemFailure`。`[L]` J 报告记录了唯一随事件改变且进入固定列的诚实 witness 字段是 `record_epoch_new`。 |
| `Word::Const` 为何造成跨 epoch 固定值约束 | `[S]` `src/aasmt_circuit.rs` 中 `Word::Const(v)` 经 `config.words()` 进入 advice 并 `region.constrain_constant(...)`，写入 Halo2 固定列，成为 VK 固定承诺一部分。J 报告 `:1314` 处 `Word::Const(F::from(b.record_epoch_new))` 把 T0 的 `record_epoch_new=1` 固化进 VK；T1 合法值为 2，导致约束系统失败。 |
| J.1 是否改为动态 advice cell | 是。`[S]` 当前源码 `:1410` 为 `Word::Copy(&ren)`，不再是 `Word::Const`；`ren` 来自 `config.record_epoch_new` 的 advice assignment（`:1290-1291`，经 `wv(F::from(b.record_epoch_new))`），并在 `:958` 保留 `epoch binding` gate `g(record_epoch_new) - g(version_new)`。`[R]` J.1 报告记为 4 处改动，未增 gate/advice cell。 |
| T0/T1 是否在同一正式 PK 下完成真实证明 | 是。`[L]` J.1 日志：`keygen_vk=1`、`keygen_pk=1`（T0 filled）、`create_proof=2`、`verify_proof=2`，两次 verify 用 `pk.get_vk()`，同一 `&pk`。`[R]` T0/T1 proof 各 16,512 B 且均 verify 成功；EPOCH_NEG MockProver FAIL(3 failures，首项 gate index 6 `epoch binding`)。 |
| 三类证据分层 | 源码修复 `[S]`；MockProver 负例 `[L]`；真实 K18 proof verify `[L]`。三者均存在，不能互相替代。 |
| 闭环判定 | **问题已修复，且经真实证明验证**。证据强度：源码 + 原始日志 + 报告一致。 |
| 未解决/边界 | 仅覆盖"一套 VK/PK 跨两个连续 REGISTER epoch 复用"这一具体场景；不证明所有 epoch/事件/Agent；不证明 soundness/ZK/匿名性；J.1 不修复 witnessless 布局（见下）。 |

---

## 2. J.2 → J.3 → J.4：witnessless 布局不完整

| 项 | 内容 |
|---|---|
| J.2 是否提前返回 | 是。`[R]` J.2 报告：`src/aasmt_circuit.rs:1146-1149` 原 `None => return Ok(())` 在两张查找表分配后立即返回，跳过 key_source/inner/outer/cq/agent/7 项 instance 全部布局。 |
| 是否因此漏掉实际电路布局 | 是。`[L]` J.2 `vk-comparison.txt`：filled pinned 78,069 B / SHA `5e78f5be…`，witnessless 86,415 B / SHA `a55d13b7…`，逐字节相等 `false`，首差偏移 375（`num_fixed_columns: 22` vs `18`）。 |
| J.3 是否保留完整结构、configure 是否不变 | 是。`[S]` 当前源码 `:1208-1220`：删除提前返回，改为 `if self.witness.is_none() { Some(AasmtWitness::for_unknown_layout()) }`，再 `(w, known) = match ...` 走同一 synthesize 图；`:151` `for_unknown_layout()`、`:296` `witness_value<T>(known, value)` 存在；`configure()`（`:808` 起，含 `config.record_epoch_new` advice column）未被 J.3 改动。`[R]` J.3 报告明确 `configure()` 不变、gate/advice 数量不变（fixed=22/advice=87/instance=1/selectors=19）。 |
| filled/witnessless pinned 是否一致 | 是。`[L]` J.3 `vk-comparison.txt`：两者均 78,069 B、SHA 均 `5e78f5be…`、逐字节相等 `true`、首差 `none`。 |
| 7 个 public instance 约束是否保留 | 是。`[S]` 当前源码 `verify_chain_internal` 使用 `INSTANCE_LEN` 长度守卫（`src/chain.rs:204`），且 J.3/J.4 报告记录 instance 数为 7；`[L]` J.3 报告 18 单元测试含 instance 相关断言。 |
| J.4 是否真用 witnessless circuit 生成 VK/PK | 是。`[L]` J.4 日志 `KEYGEN_CALL_COUNTS,vk=1,pk=1,fallback_calls=0`，`vk_source=pk.get_vk()`，`fallback=NOT_USED`；`[R]` 数据流 `filled_t0.without_witnesses()` → 断言 `witness.is_none()` → keygen。 |
| 闭环判定 | **问题已修复，且经 witnessless keygen + 真实证明验证**。证据：源码 + pinned 字节比对 + 原始日志。 |
| 未解决/边界 | pinned representation Debug 结构一致是结构比较，不是密码学等价证明；J.3 本身未跑真实 proof（由 J.4 补）；不声称 soundness/ZK/性能。 |

---

## 3. J.4：真实跨 epoch 证明

| 项 | 内容 |
|---|---|
| 是否只有一次 keygen_vk/keygen_pk | 是。`[L]` `KEYGEN_CALL_COUNTS,vk=1,pk=1,fallback_calls=0`。 |
| T0/T1 是否同一正式 PK | 是。`[L]` 两次 `create_proof` 接收同一 `&pk`，verify 用 `pk.get_vk()`。 |
| 是否真实 create_proof | 是。`[L]` J.4 `main.txt` 记录 `create_proof` 两次成功；`[H]` `results/R6.5-J.4/sha256.txt` 中两份 proof 文件哈希被本审计外部复算一致（12/12 文件）。 |
| 是否成功 verify | 是。`[L]` `RESULT,decision=GO-J.4,t0_create_verify=true,t1_create_verify=true`。 |
| proof 文件是否存在、独立哈希复核 | 是。`[H]` `t0-witnessless-keygen-proof.bin`、`t1-witnessless-keygen-proof.bin` 在 manifest 中且复算一致。 |
| 资源数据是否支持内存结论 | `[R]` J.4 报告记录 create_proof 峰值 private 约 34.4 GB（K18 B1），与 I/J 阶段同量级；本审计未重跑资源测量，仅确认记录存在（`resource-summary.csv` 在 manifest 中且 `[H]` 复算一致）。 |
| 闭环判定 | **闭环成立**（witnessless keygen → 同一 PK → 真实 proof ×2 → verify ×2）。 |
| 未解决/边界 | J.4 proof 未持久化完整公开实例（见 K.1）；不声称 soundness/ZK/生产/性能优势；未做 B1/B2 比较。 |

---

## 4. K.1 → K.2：证明实例持久化

| 项 | 内容 |
|---|---|
| K.1 为什么失败 | `[L]` `CHAIN_HONEST,verify_chain=false,error=InvalidProof{index:0}`；第 0 步 Halo2 proof 验证即失败，未进入 anchor 比对。 |
| 失败来自 verifier 还是重建实例不同 | 来自实例不可复验，非 verifier 逻辑错误。`[S]` `src/model.rs:273-274` `fresh_blinding()` 使用 `F::try_random(&mut SysRng)`（OS CSPRNG）；`:354` enroll、`:508` 及 `:605` 等每次转移轮换 blinding；blinding 进入 C_Q 与全局根实例。`[R]` K.1 `instance-nondeterminism.txt`：两次重建 root 每次不同、event 摘要一致。`[S]` `src/chain.rs:211-213` verify 失败统一映射为 `InvalidProof{index:i}`——即底层 proof 验证失败，符合"实例不匹配"表现。 |
| K.2 是否保存 create_proof 用原始 instances | 是。`[R]` K.2 在 `create_proof` 同一调用点从同一 `&[F]` slice 序列化 7 项实例（格式 `R6K2INS1`，240 B）与 Genesis anchor（`R6K2ANC1`，52 B）；`[H]` K.2 manifest 26 文件外部复算一致，含两份 proof、两份 instance、anchor。 |
| Process B 是否从磁盘加载而非重建 | 是。`[R]` K.2 Process B 无 Oracle/无 witness builder/无 `keygen_pk`/无 `create_proof`，从磁盘读 proof+instance+anchor；`[L]` K.2 `verify-main.txt` 记录 `verify_steps=4`、`verify_chain=2`。 |
| 两个独立进程是否完成真实链验证 | 是。`[R]` Process A pid 34300、Process B pid 41468，两条独立命令；正向 `verify_chain=true`，final root `0x1aa20a41…f8a2`、GV=2。 |
| `[T0,T0]` 是否按预期被拒绝 | 是。`[L]` K.2 负向 `ContinuityMismatch { index: 1, field: "root" }`。`[S]` 与 `compare_checkpoints()` 先比 root（`:181`）一致。 |
| 闭环判定 | **K.1 失败原因已定位并修复（K.2）**。注意 K.2 是新 proof，不是让 J.4 旧 proof 通过。 |
| 未解决/边界 | 非递归 SNARK/proof 压缩；不声称 anti-rollback/fork/共识/Genesis 真实性/形式化 soundness。 |

---

## 5. K.3 → K.3.1：对抗性验证与任务设计错误

> **重要口径**：K.3 的 N6 预期字段写错是**任务包设计问题**，不是生产代码缺陷。生产 `compare_checkpoints()` 先比 root 后比 version，行为正确。不得把 N6 记录成"验证器 bug"。

| 用例 | 输入变化 | 预期 | 实际 `[L]` | 结论 |
|---|---|---|---|---|
| P0 | `[T0,T1]` 原始 | 成功，GV=2 | `OK(final_root=0x1aa20a41…f8a2, final_gv=2)` | PASS |
| N1 | T0 proof + T1 instance | `InvalidProof{index:0}` | `InvalidProof { index: 0 }` | PASS |
| N2 | T0 instance 改 instance[2] event commitment | `InvalidProof{index:0}` | `InvalidProof { index: 0 }` | PASS |
| N3 | T0 proof 翻转一位 | `InvalidProof{index:0}` | `InvalidProof { index: 0 }` | PASS |
| N4 | anchor root+1 | `GenesisMismatch{field:"root"}` | `GenesisMismatch { field: "root" }` | PASS |
| N5 | `[T1,T0]` 逆序 | `GenesisMismatch{field:"root"}` | `GenesisMismatch { field: "root" }` | PASS |
| N6（K.3 原始） | `[T0,T1,T1]` | 任务包误写 `field:"version"` | `ContinuityMismatch { index: 2, field: "root" }` | FAIL（预期错误） |
| N7（K.3 原始） | T0 proof + 6 项 instance | `MalformedInstance{index:0,len:6}` | NOT_RUN（N6 fail-fast 后停止） | NOT_RUN |
| N6（K.3.1 修正） | `[T0,T1,T1]` 原始字节 | `ContinuityMismatch{index:2,field:"root"}` | `ContinuityMismatch { index: 2, field: "root" }` | PASS |
| N7（K.3.1 补跑） | T0 proof + 6 项 instance | `MalformedInstance{index:0,len:6}` | `MalformedInstance { index: 0, len: 6 }`（elapsed 0 ms） | PASS |

`[S]` 支撑：`src/chain.rs:177-188` `compare_checkpoints()` 先比 `global_root` 再比 `global_version`（解释 N6 为何是 root）；`:204-209` 长度守卫在 `verify` 之前（解释 N7 为 0 ms 且发生在 proof verification 前）；`:211-213` verify 失败映射 `InvalidProof`；`:217-223` Genesis/Continuity 分支。

K.3 判定 `NO-GO-K.3` 保留为历史事实（含退出码 101 的 `assert_eq!(chain_calls,8)` 二次 panic，驱动控制流缺陷）；K.3.1 以 `RECORDED_NOT_PANIC` 修正计数策略，判定 `GO-K.3.1`，三项全 PASS、调用次数 3/3。

闭环判定：**生产验证器的对抗拒绝行为已验证；K.3 N6 预期错误已由 K.3.1 纠正，历史记录未改写**。
边界：仅覆盖上述具体对抗输入；不声称形式化 soundness、所有恶意输入覆盖、anti-rollback/anti-fork/共识、生产标准。

---

## 6. K.4：重放与回滚边界

| 项 | 内容 |
|---|---|
| E0 正向链 | `[L]` `result=OK`，final GV=2，root 与 K.2 T1 instance[1] 一致。 |
| E1 同进程重复 | `[L]` 第二次调用仍 `OK`，checkpoint 与 E0 完全一致；同进程 PID 38548，`verify_chain=2`。 |
| E2 跨进程重复 | `[L]` Process A PID 43236、Process B PID 26824，三条独立 `cargo run`；均 `OK`、checkpoint 相同；`[L]` `cross-process-check.txt`：`PIDS_ALL_DISTINCT=True`、`CHECKPOINTS_ALL_EQUAL=True`、`ROOT_MATCHES_K2_T1_INSTANCE1_BE=True`、`GV_ALL_TWO=True`。 |
| 同一份 K.2 原始数据 | `[H]` K.4 manifest 21 文件外部复算一致；`[S]/[R]` 驱动只读磁盘 K.2 proof/instance/anchor。 |
| 是否存在持久化 checkpoint | 否。`[S]` `src/chain.rs:201` `current = anchor.clone()`、`:236` `current = new` 均为函数内局部变量；`:238` `Ok(current)` 返回后不写任何存储；`:249` 起 `verify_chain` 仅接收 `params/vk/anchor` 作为参数，无 DB/KV/文件读写。 |
| 是否存在真实生产调用方 | 否。`[L]` K.4 `source-audit.txt`：`NO_PRODUCTION_CALLER_FOUND_IN_REPOSITORY`；`A/B/C/D/E` 全 `NOT_FOUND`；G=`NOT_FOUND_IN_REPOSITORY_BUT_API_PERMITS_EXTERNAL_MISHANDLING`。本审计用 Grep 复核 `verify_chain\\s*\\(`：所有调用点为链内测试与 k1/k2-verify/k3/k3.1/k4 实验驱动。 |
| CAS/事务/锁 | 无。`[L]` K.4 审计：无 compare-and-swap、事务、持久化锁；命中 `Mutex`/`AtomicBool` 均为资源采样器而非验证器状态。 |
| 闭环判定 | **边界已充分刻画**（`GO-K.4`）。`verify_chain()` 的单次链验证能力 ≠ 完整系统持久化 anti-rollback 能力。 |
| 未解决/边界 | 重放成功是设计边界，不是密码学失效；不实现 guard；不声称 anti-rollback/anti-fork/共识/finality。 |

---

## 7. 跨阶段问题—修复—证据总表

| 问题 | 提出阶段 | 修复阶段 | 源码证据 | 实验证据 | 哈希证据 | 状态 |
|---|---|---|---|---|---|---|
| 动态 epoch 常量固化进 VK | J（NO-GO） | J.1（GO） | `[S]` :1410 `Word::Copy(&ren)` | `[L]` 同一 PK 双 proof verify 成功、EPOCH_NEG FAIL | `[H]` J.1 6/6 | 已闭环 |
| J.1 日志措辞不准（进程内哈希） | J.1.1 | J.1.1（GO） | — | `[R]` 外部 Python 重算 Params 本体 | `[H]` 6/6 | 已闭环（口径修正，不改历史） |
| witnessless 提前返回漏布局 | J.2（CONFIRMED-INCOMPLETE） | J.3（GO） | `[S]` :1208-1220 占位 + 无提前返回 | `[L]` pinned 78,069 B 逐字节相等 | `[H]` J.3 4/4 | 已闭环 |
| witnessless keygen 未经真实证明 | J.3 | J.4（GO） | `[S]` J.4 未改电路 | `[L]` vk=1/pk=1/create=2/verify=2 | `[H]` J.4 12/12 | 已闭环 |
| K.1 proof 无法接入生产链验证器 | K.1（NO-GO） | K.2（GO） | `[S]` model.rs:273 OS CSPRNG | `[L]` 实例重建不确定；K.2 两进程验证 | `[H]` K.1 12/12、K.2 26/26 | 已定位并修复 |
| N6 预期字段写错 + N7 未跑 | K.3（NO-GO） | K.3.1（GO） | `[S]` chain.rs:181 root 优先 | `[L]` N6 root、N7 MalformedInstance | `[H]` K.3 11/11、K.3.1 11/11 | 已闭环（任务口径修正） |
| 重放/回滚边界未知 | K.4（GO，边界刻画） | 不修复（本阶段定位） | `[S]` `current` 局部变量、无持久化 | `[L]` E0/E1/E2 全 OK、PID 互异 | `[H]` K.4 21/21 | 已刻画，机制未实现 |

---

## 8. 明确未闭环项（不得写成已解决）

1. 持久化 anti-rollback checkpoint：未实现（`NOT_FOUND`）。
2. 原子 compare-and-update / CAS / 事务：未实现。
3. 跨验证者状态一致性、共识与 finality：未实现。
4. Genesis anchor 的外部可信来源：未建立；anchor 是验证者信任配置参数。
5. 运行时 tool execution binding（tool request/schema/context/nonce/expiry/回执）：未实现。
6. Agent 身份与执行环境的完整信任链：未建立。
7. 完整匿名性/不可链接性：未证明；blinding 是工程随机化，不是可证明隐私性质。
8. 形式化 soundness / ZK：未证明；所有阶段均为工程原型验证。
9. K.2 `[T0,T0]` 拒绝字段为 `root`（不是 `version`）——这是 `compare_checkpoints()` 顺序的必然结果，不需要修复。

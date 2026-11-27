# R6-F1.1 Soundness 修复报告

## 0. 基线、范围与判定

- 固定基线：`022ef5e1e7325fbf68756c4740b0cd8c8208bc40`（保留不变，未 squash/未重写）
- 修复分支：`r6-f1-soundness-fix`（不合并 main）
- 修复 SHA：本分支 HEAD（提交后以 `git rev-parse HEAD` 与远端 `refs/heads/r6-f1-soundness-fix` 核验）
- 本轮范围：REVOKE 旧叶绑定、Inner/Outer 路径索引绑定、针对性负向测试、回归测试与真实证明
- 本轮不扩范围：不改研究模型、不新增功能、不做性能优化、不重跑 benchmark
- 最终判定：PASS（F1.1 通过；不等同于形式化安全证明或论文创新判定）

## 1. 修改文件清单与原因

- `src/full_circuit.rs`：新增 `old leaf binding` gate、id/tag 的 64-bit little-endian 分解与重组合约束、把 Inner/Outer 路径方向位改为从电路内索引 bit 复制；新增 test helpers、六类 soundness 负向测试与 REVOKE 真实 proof 测试。
- `src/smt.rs`：补充 `index_of()` 规范索引规则文档，新增 `index_bit()` 并让 `path()` 使用它；新增顺序一致性测试。
- `src/bin/bench.rs`：因 `FullWitness` 增加测试用 `old_leaf_override` 字段而同步构造；并接受 rustfmt 格式调整。
- `R6F1_FINAL_REPORT.md`：更正基线报告中“REVOKE 已由电路内记录承诺绑定”和“路径方向位已绑定”的过度表述，新增 §11 errata。
- `results/F1_1_SOUNDNESS_REPORT.md`：本报告。
- `results/f11_test_output.txt`、`results/f11_test_exit_code.txt`：完整测试原始输出与退出码。
- `results/f11_fmt_check.txt`、`results/f11_fmt_check_exit_code.txt`：`cargo fmt --check` 原始输出与退出码。
- 其他 Rust 源文件：仅因 `cargo fmt --check` 由基线失败改为通过而接受 rustfmt 格式调整，**无语义修改**。

## 2. 修复 A：REVOKE 旧叶绑定

- 问题：基线中 `_old_rec_hash` 被计算但未参与旧叶约束；`old_leaf_cell` 来自宿主侧值。
- 修复 gate：`src/full_circuit.rs` 的 `old leaf binding`（当前行约 614）。
- 约束：`old_leaf = (kind - 1) * old_rec_hash`。REGISTER（kind=1）⇒ old_leaf=0；REVOKE（kind=2）⇒ old_leaf=电路内 ACTIVE record commitment。
- 绑定区域：`old_leaf_binding`（当前行约 849）把 `kind_cell`、`old_leaf_cell` 与电路内 `old_rec_hash` 复制到同一 gate 行。
- `FullWitness::old_leaf_override` 仅供 A2 测试注入不一致旧叶；诚实 witness 必须为 `None`，gate 仍独立拒绝不一致值。

## 3. 修复 B/C：Inner/Outer 路径索引绑定

- 规范索引：`SparseMerkleTree::index_of()` 取字段 canonical bytes 的低 `depth` bit（little-endian byte order）；depth=4 时 `index = key mod 16`。`path()` level i 方向位 = `(index >> i) & 1`。
- 电路分解：`FullConfig::decompose_u64()`（当前行约 370）对 id/tag 各做 64-bit little-endian 位分解，使用 `u64 bit decomposition` gate（当前行约 623）约束每 bit 布尔及累加器正确；最终累加器与源 cell 做 permutation 相等，禁止 2^64 以上值悄悄截断。
- Inner 绑定：`walk()` 中 `sel_bit` 从 `id_bits[i].copy_advice()` 得到（当前行约 326）；调用点使用 `&id_bits[..INNER_DEPTH]`（当前行约 920/927）。
- Outer 绑定：同上，调用点使用 `&tag_bits[..OUTER_DEPTH]`（当前行约 960/967）。
- 路径 tuple 中的 host bool 不再作为电路方向位来源；它仅保留给宿主侧 `instance()` 构造与负向测试对照。

## 4. 六类针对性负向测试

测试代码位置：`src/full_circuit.rs` 的 `mod soundness_tests`（当前行约 1630 起）。

| 编号 | 测试 | 构造方式 | 实际结果 |
|---|---|---|---|
| A1 | `f11_a1_revoke_old_record_field_mismatch_rejected` | REVOKE 旧记录 epoch +1，保持原公开输入 | PASS：拒绝；instance row0/state permutation 失败 |
| A2 | `f11_a2_old_leaf_not_equal_to_in_circuit_record_hash_rejected` | `old_leaf_override = record_hash + 1`，保持原公开输入；断言失败包含 `old leaf binding` | PASS：拒绝；明确命中 `old leaf binding` gate |
| B1 | `f11_b1_grant_id_path_index_mismatch_rejected` | grant_id 2→3，保留原路径与原公开输入 | PASS：拒绝 |
| B2 | `f11_b2_self_consistent_wrong_id_wrong_path_rejected` | grant_id 2→3，重算 C_event/相关树根/全部公开输入，但仍用错误路径 | PASS：拒绝；重算后的 C_event 与 instance[2] 一致仍失败 |
| C1 | `f11_c1_tag_path_index_mismatch_rejected` | tag 7→8，保留原路径与原公开输入 | PASS：拒绝 |
| C2 | `f11_c2_self_consistent_wrong_tag_wrong_path_rejected` | tag 7→8，重算 C_event/相关树根/全部公开输入，但仍用错误路径 | PASS：拒绝；重算后的 C_event 与 instance[2] 一致仍失败 |

额外测试：`f11_u64_range_check_kept_for_key_witnesses` 用 2^64 字段值确认不会静默截断；`f11_index_rule_matches_circuit_bit_order` 核对 host 路径位与规范索引位；`f11_honest_register_and_revoke_still_pass` 防止修复破坏诚实 witness。

## 5. 真实证明与全量回归

- `cargo fmt --check`：exit 0，无输出。
- `cargo test -- --nocapture`：exit 0；**55 passed，0 failed，0 ignored，0 measured**；耗时 475.59s（lib 单测），bin/doc 各 0 tests。
- REGISTER 真实证明：`d_full_real_proof_roundtrip ... ok`，`create_proof` → `verify_proof` 成功，proof = **9472 bytes**。
- REVOKE 真实证明：`d_revoke_real_proof_roundtrip ... ok`，`create_proof` → `verify_proof` 成功，proof = **9472 bytes**；keygen = 335663 ms，prove = 137755 ms，verify = 2135 ms（debug 构建）。
- 六类攻击均通过“应拒绝”断言，具体错误串已保留在 `results/f11_test_output.txt`；A2 明确命中 `old leaf binding` gate。
- 原有 44 项测试全部保留；新增 11 项（六类攻击 + u64 范围 + 索引规则 + 诚实 REGISTER/REVOKE + REVOKE 真实 proof），共 55 项。

**判定：F1.1 通过。** 本轮满足：旧叶绑定电路内 ACTIVE commitment、Inner/Outer 方向位由规范键索引位决定、六类攻击全部拒绝、REGISTER/REVOKE 均完成真实证明与验证、原测试无回归、修复报告与实际电路一致。

## 6. 原始日志与数据路径

- `results/f11_test_output.txt`：完整 `cargo test -- --nocapture` 输出，含六类攻击的具体失败错误串。
- `results/f11_test_exit_code.txt`：测试退出码。
- `results/f11_fmt_check.txt`、`results/f11_fmt_check_exit_code.txt`：`cargo fmt --check` 输出与退出码。
- `results/f11_test_summary.csv`：本轮测试摘要。
- `results/benchmark_r6f.csv`：基线 022ef5e 原始 benchmark；**F1.1 未重跑性能实验，该 CSV 不描述修复后电路成本**。

## 7. 尚未解决的问题 / 明确边界

- 本轮没有证明“对任意 witness 的 soundness”；证据仅为约束层面 + 六类负向测试 + 真实 proof 往返，不构成形式化安全证明。
- 仍未实现电路内 Ed25519、分布式共识、检查点认证、递归、256 槽规模与任意 255 位 witness 分解。
- 基线 benchmark 已过时；F1.1 成本未测，不做性能外推。
- 为使 `cargo fmt --check` 从基线失败变为通过，多个无关源文件接受了 rustfmt 格式化；无语义改动，但 diff 较大。

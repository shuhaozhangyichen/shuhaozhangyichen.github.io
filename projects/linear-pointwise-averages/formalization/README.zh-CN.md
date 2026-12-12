# 点态遍历论文的 Lean 形式化证书

**状态：完整主定理和弱混合极限公式，已在明确登记的已发表外部输入下完成形式化验证。**
最终命令 `python3 tools/verify_full.py` 的退出码为 **0**，状态为
`complete_relative_to_published_inputs`。

论文作者：Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao, and Shuhao Zhang。

## 已证明的精确目标

证明入口是 [`MainTheorem.lean`](LinearPointwiseFull/MainTheorem.lean)。
原始 [`MainStatement.lean`](LinearPointwiseFull/MainStatement.lean) 的锁定内容未改动。

| 定理 | 验收类型 |
|---|---|
| `LinearPointwiseFull.mainTheorem` | 任意可测空间 `X` 上的 `FullPointwiseStatement X` |
| `LinearPointwiseFull.weakMixingLimit` | 任意可测空间 `X` 上的 `WeakMixingLimitStatement X` |

对于任意概率空间、同一可逆双可测保测变换 $T$、任意有限整数斜率组
$a_1,\ldots,a_d$ 及复值 $L^\infty$ 输入，平均

\[
\frac1N\sum_{n=1}^N\prod_{j=1}^d f_j(T^{a_jn}x)
\]

沿全部正整数 $N$ 几乎处处收敛。包括空输入组、重复斜率、零斜率及负斜率；
原概率空间不需要标准性、遍历性或混合性。零测集可依赖所固定的函数和斜率。
当 $T$ 弱混合且斜率互异、非零时，极限为 $\prod_j\int f_j\,d\mu$。
弱混合使用笛卡尔平方遍历的原始定义。

两个最终定理没有附加“复制律成立”“存在升级证人”“条件独立性成立”或
“中心化平均已经收敛”等未完成证明的前提。

## 验收记录

本次统一检查包含 **228 个工程模块**（另有总入口）、
**1992 个公开具名声明**以及 **1993 项公理依赖检查**。
全部工程模块构建通过，公开声明审计覆盖无缺项，未发现未经登记的公理。
源码禁用项扫描没有 `sorry`、`admit`、`sorryAx` 或 `native_decide`。

- [完整验收报告](checks/verification_status.json)：精确目标、全部源码哈希、工具链及依赖版本。
- [最终目标证书输出](checks/full_certificate.log)：两个定理实际使用的传递公理。
- [全工程审计报告](checks/auxiliary_status.json)：构建、覆盖检查及全部 1993 项依赖结果。
- [审计命令清单](checks/VerifiedModules.lean)：保留原有检查并补齐全部新公开声明。

统一验收启动时间（UTC）：`2026-12-12T04:10:35.084097+00:00`。当前完成状态以完整验收报告为准；
较早的局部检查点保留其对应阶段的信息。

## 公理边界

主定理依赖 **12 项**已明确登记的经典输入；弱混合极限识别另用 Bergelson 的
$L^2$ 极限定理，合计 **13 项**。完整登记见
[`EXTERNAL_INPUTS.json`](EXTERNAL_INPUTS.json)，实际依赖列表见
[依赖审查](audit/dependency_audit_20261212.md)。

这些已经发表的外部结果仍是显式数学公理，其证明本身尚未在本工程重建。
通往两个目标的新增论证已经以 Lean 证明接通。其余逻辑公理仅为
`propext`、`Classical.choice`、`Quot.sound`。

外部输入包括经典谱与 Bessel 结果、Jackson 逼近、遍历分解、Furstenberg–Zimmer
结构定理、distal 系统点态定理、相对弱混合的 $L^2$ 定理及 distal joining 的
经典因子结论。每项的精确前提、原文位置、特化方式和声明指纹均有记录。
两项最新来源审查见 [distal 闭包](checks/DISTAL_CLOSURE_SOURCE_REVIEW.md) 与
[distal joining](checks/DISTAL_DISJOINTNESS_SOURCE_REVIEW.md)。

## 本轮闭合的主链

实际条件平方与谱分解给出条件 Bessel 逼近；秩估计与可测低秩逼近接入实际选择测度，
得到完整输出复制律。单坐标、同槽与异槽的条件分布被提升到完整参数数组，
从而给实际新系统填满全部原系统律。新参数的 distality、两次选择同一原始长度
子列的组合以及保持支撑、增加一个输出的证人构造都有证明。

极端证人的全输出端点和单初始项端点被消去，其余情形与输出数极大性矛盾。
真实非收敛事件又会产生同一类 dyadic-grid 证人，因此中心化平均必须几乎处处趋零。
最后通过条件均值分解、distal 点态收敛及已验证的标准空间、遍历、实复输入归约，
得到完整主定理，并用 $L^2$ 极限唯一性识别弱混合极限。

## 复现

使用 Lean **4.35.0**，保留 `lake-manifest.json` 固定版本：

```sh
lake exe cache get
python3 tools/sync_auxiliary.py --check
python3 tools/verify_auxiliary.py
python3 tools/verify_full.py
```

`--foundational` 模式会额外拒绝全部登记的外部数学公理；本次完成的是用户授权的
相对形式化证书。后续可逐项用同类型的 Lean 定理替换这些外部公理。

已导入的双交换点态定理保留 Floris van Doorn、Polona Durcik、Joris Roos、
Lenka Slavikova、Christoph Thiele 的来源与归属，并以其固定版本的已有 Lean
证明参与核查。论文及本形式化工程使用了 AI 辅助。

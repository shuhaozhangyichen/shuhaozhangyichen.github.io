# Lean 验证结果

[论文](https://shuhaozhangyichen.github.io/papers/linear-pointwise-averages.pdf) · [中文说明](README.zh-CN.md) · [English](README.md) · [最终验证报告](checks/verification_status.json)

2026 年 12 月 12 日的验证记录显示，Lean 4.35.0 在已登记的外部数学公理下通过了以下两项检查。两项均假定 $T$ 可逆、双可测且保测，$f_j\in L^\infty(\mu)$。

| 结论 | 假设 | 证明及外部公理 |
|---|---|---|
| 定理 1.1 的几乎处处收敛 | 任意有限组整数指数 | [`mainTheorem`](LinearPointwiseFull/MainTheorem.lean#L26-L29) · [12 项](checks/full_certificate.log#L1-L15) |
| 公式 (1.2) 的积分乘积极限 | 另假设弱混合，指数互异且均非零 | [`weakMixingLimit`](LinearPointwiseFull/MainTheorem.lean#L33-L34) · [13 项](checks/full_certificate.log#L16-L31) |

第 13 项是 Bergelson 的弱混合 $L^2$ 收敛定理。各项已发表结果的陈述、出处和使用方式见[登记表](EXTERNAL_INPUTS.json)。Lean 验证了从这些假设到上述结论的推导，外部数学公理本身的证明未在本工程中重建。

一般 $L^{p_i}$ 输入及不可逆变换的推广未纳入上述检查。定理 1.2 中的[中心化论证](LinearPointwiseFull/CenteredPointwise.lean#L23-L39)用于证明收敛，定理 1.2 的完整表述没有单独列为验证目标。

[最终检查](checks/FullCertificate.lean#L11-L20)核对了两个命题的类型并输出公理依赖。最终状态为 `complete_relative_to_published_inputs`。源码与公开声明的覆盖情况另见[辅助报告](checks/auxiliary_status.json)。

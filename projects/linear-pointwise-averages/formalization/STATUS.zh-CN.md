# Lean 验证结果

[论文](https://shuhaozhangyichen.github.io/papers/linear-pointwise-averages.pdf) · [中文说明](README.zh-CN.md) · [English](README.md) · [最终验证报告](checks/verification_status.json)

Lean 4.35.0 已在[登记的外部数学公理](EXTERNAL_INPUTS.json)下核对下列声明。均假定 $T$ 可逆、双可测且保测，输入为复值本质有界函数。

| 结论 | 假设 | 证明 | 所用外部输入 |
|---|---|---|---|
| 定理 1.1 的几乎处处收敛 | 任意概率空间及任意有限组整数指数 | [`mainTheorem`](LinearPointwiseFull/MainTheorem.lean) | 11 项 |
| 公式 (1.2) 的积分乘积极限 | 弱混合，指数互异且非零 | [`weakMixingLimit`](LinearPointwiseFull/MainTheorem.lean) | 9 项 |
| 公式 (1.3) 的远因子归约 | 标准 Borel 遍历系统，指数互异且非零 | [`distalCharacteristicFactor`](LinearPointwiseFull/DistalCharacteristic.lean) | 9 项 |

[最终检查](checks/FullCertificate.lean)还核对了远因子的极大性。[证明项记录](checks/proof_route.log)显示两个主结论都使用有限最大值、抽样误差和剩余类分解。选长极限和扩张仍用悬挂流。[证明索引](../MANUSCRIPT_MAPPING.md)列出了与论文的对应及差别。

最终状态为 `complete_relative_to_published_inputs`。外部数学公理本身的证明尚未重建，一般 $L^{p_i}$ 输入和不可逆情形也在验证范围之外。详见[公理清单](checks/full_certificate.log)、[依赖表](audit/dependency_audit_20261212.md)和[辅助报告](checks/auxiliary_status.json)。

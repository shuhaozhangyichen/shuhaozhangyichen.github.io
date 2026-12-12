# 论文与 Lean 证明的对应

[论文](../../papers/linear-pointwise-averages.pdf)的两个有界输入结论都由定理 1.2 推出。[最终声明](formalization/LinearPointwiseFull/MainTheorem.lean)在同一处调用 `distalCharacteristicFactor`，随后分别应用 Donoso–Sun 定理和弱混合系统的远因子平凡性。[证明项检查](formalization/checks/proof_route.log)记录这些调用及两条证明共同经过的关键引理。

## 已验证的命题

| 论文 | Lean 声明及假设 |
|---|---|
| 定理 1.1 的收敛结论 | [`mainTheorem`](formalization/LinearPointwiseFull/MainTheorem.lean) 允许任意概率空间、可逆双可测保测变换、任意有限组整数指数和复值本质有界输入。 |
| 公式 (1.2) | [`weakMixingLimit`](formalization/LinearPointwiseFull/MainTheorem.lean) 另假设弱混合，指数互异且非零。 |
| 定理 1.2 的公式 (1.3) | [`distalCharacteristicFactor`](formalization/LinearPointwiseFull/DistalCharacteristic.lean) 在标准 Borel 遍历系统上先选定一个远因子，再量化维数、互异非零指数和复值本质有界输入。例外零测集可依赖这些选择。 |
| 远因子的极大性 | 同文件的 `distalFactor_maximal` 证明每个远因子上的实值 $L^2$ 函数都在该因子上模零可测。`distalCharacteristic` 对任意满足所列结构条件的因子给出 (1.3)。 |

[验收文件](formalization/checks/FullCertificate.lean)分别核对上述命题。定理 1.1 的一般 $L^{p_i}$ 推广和不可逆情形仍在形式化范围之外。

## 从正文到证明项

| 正文 | 对应证明 |
|---|---|
| 第 2–3 节 | `DistalModel` 定义远因子和相对弱混合。条件平方、谱估计及 Bessel 逼近见 `ActualFilledSquare`、`RelativeJoiningSpectral`、`ConditionalSquareLemma` 和 `ComplementaryBesselFromSquare`。 |
| 第 4 节 | [`DiscreteCube`](formalization/LinearPointwiseFull/DiscreteCube.lean) 把实单位立方体上的最大值化到有限符号矩阵。[`DiscreteMaximal`](formalization/LinearPointwiseFull/DiscreteMaximal.lean) 给出 `weighted_maximal`。主证明调用其允许多个观测及固定偏移的版本 `integral_signMax_tendsto_zero`。每次差分将条件秩上界平方，因而 $s$ 次差分只要求 $r_N^{2^s}=o(N)$。基步使用有限维正交投影。 |
| 第 5–6 节 | [`DiscreteSampling`](formalization/LinearPointwiseFull/DiscreteSampling.lean) 给出选长事件上的界 $p_N C_N+1/(r_N+1)$。[`DiscreteEnvelope`](formalization/LinearPointwiseFull/DiscreteEnvelope.lean) 取 $r_N=\lceil(1+\log N)^2\rceil$。[`SelectedIntegralConvergence`](formalization/LinearPointwiseFull/SelectedIntegralConvergence.lean) 对实际使用的二进长度族求和。`SelectedCopyTheorem` 将估计用于相对独立性。 |
| 第 7 节的第二个平均 | [`DiscreteResidues`](formalization/LinearPointwiseFull/DiscreteResidues.lean) 对 $B=\lvert a_b\rvert$ 按 $Bn+t$ 分解，处理指数符号和条件期望。纯离散引理 `extract_positive_residue` 在共同子列上提取正相关的剩余类，单次末段误差至多 $2B/K_\ell$。 |
| 第 7 节的极值论证 | [`ResidueSquare`](formalization/LinearPointwiseFull/ResidueSquare.lean) 调用 `ResiduePhase.finite_identity` 和 `ResidueBlocks.tendsto_sub_of_residues`。它在每个相位调用离散恒等式，积分后两次截断合计至多 $4B/K_\ell$。[`SelectedWitnessUpgrade`](formalization/LinearPointwiseFull/SelectedWitnessUpgrade.lean) 将所得正相关用于极值矛盾。 |
| 第 7 节的结论 | [`DistalCharacteristic`](formalization/LinearPointwiseFull/DistalCharacteristic.lean) 从中心化实函数推出复值公式 (1.3)。[`PaperConclusion`](formalization/LinearPointwiseFull/PaperConclusion.lean) 处理一般空间、重复及零指数和遍历分解。[`WeakMixingDistal`](formalization/LinearPointwiseFull/WeakMixingDistal.lean) 证明弱混合时条件期望等于积分。 |

## 尚有的区别

正文全程使用整数时间。Lean 在第 4 节以条件秩控制有限族。第 5–6 节仍用[悬挂流](formalization/LinearPointwiseFull/InitialSuspension.lean)构造选长极限和扩张，证明覆盖主定理需要的长度族。第 7 节主证明对相位积分，直接使用离散有限恒等式，独立的纯离散正剩余类提取定理尚未用于扩张。因而现有检查不能证明正文每个中间命题的全部一般性。

[原版本](https://github.com/shuhaozhangyichen/shuhaozhangyichen.github.io/tree/e6bebe2b0e7385e5e5c096a1e46d18c38ed1430c/projects/linear-pointwise-averages/formalization)的阈值谱投影估计和通过 $L^2$ 极限识别弱混合极限的引理仍可独立检查。[当前依赖表](formalization/audit/dependency_audit_20261212.md)列出两个最终证明和公式 (1.3) 各自使用的外部输入。

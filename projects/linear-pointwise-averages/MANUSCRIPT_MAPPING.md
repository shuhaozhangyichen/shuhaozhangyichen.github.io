# 文稿与 Lean 证明的对应

[论文](../../papers/linear-pointwise-averages.pdf)的定理 1.1 在 $T$ 可逆、$f_i\in L^\infty(\mu)$ 时的点态收敛结论及弱混合极限公式 (1.2) 是本工程的两个验证目标。正文第 7 节还证明了 $\sum_i1/p_i\le1$ 时的推广，以及各指数非负时不可逆变换的情形。这两项推广未纳入 Lean 的验证目标。

## 两个验证目标

[`MainTheorem.lean`](formalization/LinearPointwiseFull/MainTheorem.lean) 给出 `LinearPointwiseFull.mainTheorem` 与 `LinearPointwiseFull.weakMixingLimit`。二者分别具有 `FullPointwiseStatement X` 与 `WeakMixingLimitStatement X` 的类型。精确定义和公理依赖见[验收报告](formalization/checks/verification_status.json)及[证书输出](formalization/checks/full_certificate.log)。

定理 1.2 对应的[中心化命题](formalization/LinearPointwiseFull/CenteredPointwise.lean#L23-L39)与[条件期望归约](formalization/LinearPointwiseFull/CenteredPointwiseReduction.lean#L76-L100)用于证明定理 1.1。最终核对的两个命题见 [FullCertificate.lean](formalization/checks/FullCertificate.lean#L11-L20)。[中文说明](formalization/README.zh-CN.md)列出了每个命题的假设、证明入口和外部公理。

| 证明环节 | 主要模块 |
|---|---|
| 任意可测空间、有界代表元、实复输入及遍历归约 | `OrbitFactor`、`BoundedRepresentatives`、`AverageAlgebra`、`RealReduction`、`ErgodicReduction` |
| 条件平方、谱分解与条件 Bessel 逼近 | `ActualFilledSquare`、`JoiningComponentMixture`、`RelativeJoiningSpectral`、`ConditionalSquareLemma`、`ComplementaryBesselFromSquare` |
| 重复观察的秩估计、可测正交化与低秩逼近 | `RepeatedObservationRank`、`ConditionalGramSchmidt`、`ConditionalClipping`、`PolynomialRank`、`LowRankProjection` |
| 可测谱投影及纤维代表元 | `RealSpectralFamily`、`ConditionalSpectralFamily` |
| 选择测度、给定全部参数的条件分布及输出乘积分布 | `SelectedLaw`、`SelectedFullParameterLaws`、`SelectedCopyBessel`、`SelectedCopyTheorem` |
| 可容许扩张与极端见证矛盾 | `AnalyticWitnessExtension`、`AnalyticWitnessDistal`、`AnalyticWitnessLaws`、`AnalyticWitnessElimination` |
| 从实际非收敛事件构造见证并推出中心化收敛 | `InitialAnalyticWitnessPublished`、`GridWitnessReduction`、`CenteredPointwise` |
| 对有界函数证明点态收敛并识别弱混合极限 | `CenteredPointwiseReduction`、`MainTheorem`、`WeakMixingIdentification` |

模块位于 [`formalization/LinearPointwiseFull/`](formalization/LinearPointwiseFull/)。

## 正文的离散证明与 Lean 的证明

正文第 4 节的命题 4.1 估计有限族加权平均的最大值。第 6 节取 $r_N=\lceil(1+\log N)^2\rceil$，由此证明命题 6.1 的相对独立性。第 7 节按剩余类分解平均。Lean 在相应论证中使用有限秩投影和悬挂流。上表按证明环节列出模块，两个最终声明的类型由 `MainStatement.lean` 给出。

### Lean 中的阈值谱投影

`RealSpectralFamily` 使用阈值谱投影。对 $m,r>0$，设

$$
\Gamma(z)_{ij}=\int u_i u_j\,d\mu_z,\qquad
\Gamma(z)\ge 0,\qquad \operatorname{tr}\Gamma(z)\le m.
$$

定义

$$
c=\frac mr,\qquad P(z)=\mathbf1_{(c,\infty)}(\Gamma(z)),\qquad
v_j=\sum_iP(z)_{ij}u_i,\qquad w_j=u_j-v_j.
$$

`spectralPart_eq_starProjection` 把 $v_j$ 识别为到所生成子空间的真正正交投影。`finrank_span_spectralPart_le` 与 `gram_spectralRemainder_bound` 给出

$$
\dim\operatorname{span}\{v_j\}\le r,\qquad
0\le\operatorname{Gram}(w)
=(I-P)\Gamma(I-P)\le\frac mr I.
$$

投影的可测性由 `measurable_spectralProjection_of_entries` 给出。`ConditionalSpectralFamily.conditionalSpectralRepresentative_ae_fibre` 与 `conditionalSpectralRepresentative_toLp` 将有限和代表元识别为实际纤维 $L^2(\mu_z)$ 中的谱投影向量。`LowRankProjection` 使用上述秩界与余项估计。

## 验证范围

当前检查覆盖 228 个模块及一个总入口，共 229 个 Lean 源文件、1992 个公开具名声明与 1993 项公理依赖检查。主定理使用 12 项登记的已发表输入，弱混合极限公式使用 13 项。新增论证有 Lean 证明，外部经典结果的证明本身尚未在本工程重建。登记见 [`EXTERNAL_INPUTS.json`](formalization/EXTERNAL_INPUTS.json)。

复现命令与逐次 GitHub Actions 结果入口见[形式化状态](FORMALIZATION_STATUS.md)。

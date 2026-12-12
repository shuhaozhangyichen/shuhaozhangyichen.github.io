# 文稿与本次集成模块的对应

对应文稿为 `papers/linear-pointwise-averages.tex`（仓库根目录相对路径）。本次仅把六个已有模块及其 81 个已有公理检查端口接入统一入口；不新增数学公理，不改变主定理类型。以下对应关系说明已实现的局部步骤，不表示正文各引理已全部形式化。

| 模块 | 文稿中的对应步骤 | 当前范围 |
| --- | --- | --- |
| `ErgodicReduction` | 预备部分中标准系统、遍历系统及有界实函数的归约 | 从遍历标准系统上互异非零斜率的实函数收敛命题推出总目标；该核心收敛命题仍作为假设。 |
| `ConditionalBessel` | 条件 Bessel 定义、有限对偶估计、条件中心化及闭包 | 已有有限序列估计、条件期望为零与闭包性质。 |
| `ConditionalBesselTransfer` | 引理 `square` 中 Markov 核积分与变系数 Bessel 估计 | 已有序列层面的传递；本次集成不包含动力系统包装，也不声称整个 `square` 已完成。 |
| `RealSpectralFamily` | 公式 `pm` 前的有限 Gram 矩阵、谱截断与余项控制 | 采用下述阈值谱投影，证明正交投影、秩界及余项 Gram 界。 |
| `ConditionalSpectralFamily` | 同一处条件测度上的可测投影代表元 | 把实际条件积分 Gram 矩阵与纤维上的实 Hilbert 空间向量及可测代表元对应起来。 |
| `ProductGram` | “The selected integral” 中乘积测度上的 Gram 迹恒等式与带权估计 | 证明有限平均的平方积分恒等式及加权 Cauchy–Schwarz 推论；不包含所需 joining 的构造。 |

## 阈值谱投影的准确含义

正文先按大小排列协方差算子的特征值，再取前 $r_m$ 个特征方向，并给出可测特征向量的选取。Lean 的 `RealSpectralFamily` 使用不同构造。对 $m,r>0$、

\[
 \Gamma(z)_{ij}=\int u_i u_j\,d\mu_z,\qquad
 \Gamma(z)\ge0,\qquad \operatorname{tr}\Gamma(z)\le m,
\]

定义

\[
 c=\frac mr,\qquad P(z)=\mathbf1_{(c,\infty)}(\Gamma(z)),\qquad
 v_j=\sum_i P(z)_{ij}u_i,\qquad w_j=u_j-v_j.
\]

已有声明 `spectralPart_eq_starProjection` 把 $v_j$ 识别为到所生成子空间的真正正交投影；`finrank_span_spectralPart_le` 与 `gram_spectralRemainder_bound` 给出

\[
 \dim\operatorname{span}\{v_j\}\le r,\qquad
 0\le\operatorname{Gram}(w)
   =(I-P)\Gamma(I-P)\le\frac mr I.
\]

投影的可测性由 `measurable_spectralProjection_of_entries` 给出；`ConditionalSpectralFamily.conditionalSpectralRepresentative_ae_fibre` 和 `conditionalSpectralRepresentative_toLp` 将有限和代表元识别为实际纤维 $L^2(\mu_z)$ 中的谱投影向量。取 $r=r_m$，此构造满足正文引理 `rank` 对任意可测有限秩正交投影要求的秩界，并满足后续乘积 Gram 估计所用的余项界。

因此，这里是对后续论证所需结论的等价实现；阈值投影一般不等于正文的前 $r_m$ 个特征方向投影。本次没有逐字验证正文的可测特征向量选取，也没有由上述局部声明推出引理 `rank` 本身。

## 验证状态

本次已静态核对新增声明名称、项目内导入依赖和原检查清单的保留；尚未在本机重新运行 Lean，合并后的编译与公理输出须由固定版本的 GitHub Actions 核验。`mainTheorem` 与 `weakMixingLimit` 仍未声明或证明；`checks/FullCertificate.lean`、`tools/verify_full.py`、主目标源文件及已发表输入登记均不在本次修改范围内，完整证书检查必须继续失败。新增的 `ConditionalBesselDynamics` 及其检查由独立补丁交付，应另行合并，未纳入此六模块补丁。

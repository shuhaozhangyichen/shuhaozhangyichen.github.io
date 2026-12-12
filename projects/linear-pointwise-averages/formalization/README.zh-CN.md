# Lean 4 形式化验证

**[单一变换下线性多重遍历平均的点态收敛](https://shuhaozhangyichen.github.io/papers/linear-pointwise-averages.pdf)**

Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao, Shuhao Zhang

[English](README.md) · [证明入口](LinearPointwiseFull/MainTheorem.lean#L26-L34) · [公理依赖清单](checks/full_certificate.log) · [最终验证报告](checks/verification_status.json) · [源代码](LinearPointwiseFull/)

**Lean 4.35.0 验证了定理 1.1 在变换可逆、函数本质有界时的两项结论。** 证明将已发表的数学结果按所用形式登记为外部公理。点态收敛依赖其中 12 项，弱混合极限公式还用到 Bergelson 的 $L^2$ 定理，共 13 项。各项的假设、结论和文献出处见[外部公理登记表](EXTERNAL_INPUTS.json)。

| 论文中的结论 | Lean 中的命题 | Lean 中的证明 |
|---|---|---|
| 定理 1.1 的几乎处处收敛 | [`FullPointwiseStatement`](LinearPointwiseFull/MainStatement.lean#L75-L79) | [`mainTheorem`](LinearPointwiseFull/MainTheorem.lean#L26-L29) |
| 公式 (1.2) 的弱混合极限 | [`WeakMixingLimitStatement`](LinearPointwiseFull/MainStatement.lean#L88-L95) | [`weakMixingLimit`](LinearPointwiseFull/MainTheorem.lean#L33-L34) |

论文还证明了满足 $\sum_i 1/p_i\le 1$ 的一般 $L^{p_i}$ 情形，以及各指数均非负时的不可逆情形。这两项推广尚未纳入 Lean 验证。

## 验证的数学命题

设 $(X,\mathcal B,\mu)$ 为任意概率空间，$T$ 为可逆保测变换，且 $T^{-1}$ 可测。固定整数 $a_1,\ldots,a_d$ 和复值函数 $f_j\in L^\infty(\mu)$。[Lean 中定义的平均](LinearPointwiseFull/MainStatement.lean#L57-L61)为

$$
A_N(x)=\frac{1}{N}\sum_{n=1}^{N}\prod_{j=1}^{d} f_j(T^{a_j n}x).
$$

**点态收敛。** 当 $N$ 沿全体正整数趋于无穷时，$A_N(x)$ 对 $\mu$ 几乎处处的 $x$ 收敛。允许指数为负、为零或重复，形式化命题还允许空乘积。此处无需假设概率空间具有标准性，也无需假设 $T$ 遍历。例外零测集可以依赖于所选的函数和指数。

**弱混合极限。** 若 $T\times T$ 关于 $\mu\otimes\mu$ 遍历，且 $a_j$ 两两不同、均非零，则

$$
\lim_{N\to\infty} A_N(x)=\prod_{j=1}^{d}\int_X f_j\,d\mu
\qquad\mu\text{-a.e.}
$$

额外使用的第 13 项是 [Bergelson 的弱混合收敛定理](LinearPointwiseFull/ExternalPublished.lean#L134)。[极限识别的证明](LinearPointwiseFull/WeakMixingIdentification.lean#L24-L55)由 $L^2$ 收敛提取一个几乎处处收敛到积分乘积的子列。`mainTheorem` 已给出全序列几乎处处收敛，故两者极限相同。

## 与定理 1.2 的关系

定理 1.2 中向远因子的归约出现在点态收敛的证明中。在标准遍历系统上，设 $\mathcal D$ 为[远因子](LinearPointwiseFull/DistalModel.lean#L119-L134)，且原系统在该因子上相对弱混合。若整数 $a_j$ 两两不同、均非零，实值可测函数满足 $|r_j|\le 1$，则 [`centeredUnitZero`](LinearPointwiseFull/CenteredPointwise.lean#L23-L39) 给出

$$
\exists j,\ \mathbb E(r_j\mid\mathcal D)=0
\quad\Longrightarrow\quad
A_N(r_1,\ldots,r_d)\longrightarrow 0\quad\mu\text{-a.e.}
$$

再由[多线性展开](LinearPointwiseFull/CenteredPointwiseReduction.lean#L76-L100)得到公式 (1.3) 在上述条件下的结论，具体应用见[条件期望归约](LinearPointwiseFull/CenteredPointwiseReduction.lean#L131-L144)。最终检查的两个命题均来自定理 1.1，未单独对定理 1.2 的完整表述出具验证结果。

正文第 4–7 节采用有限族加权平均的最大值估计和剩余类分解。Lean 证明采用[有限秩投影](LinearPointwiseFull/LowRankProjection.lean)和[悬挂流](LinearPointwiseFull/InitialSuspension.lean)。各论证与源文件的对应关系见[证明索引](../MANUSCRIPT_MAPPING.md)。

## 如何核对验证结果

1. [`MainStatement.lean`](LinearPointwiseFull/MainStatement.lean) 固定了两个命题的精确定义，其中的注释记录了提出目标时的状态。两个命题的证明见 [`MainTheorem.lean` 第 26–34 行](LinearPointwiseFull/MainTheorem.lean#L26-L34)。
2. [`FullCertificate.lean`](checks/FullCertificate.lean#L11-L20) 核对两个证明的类型与原命题是否一致，再用 `#print axioms` 列出所有直接或间接依赖的公理。由[实际输出](checks/full_certificate.log)可见，除已登记的数学公理外，仅有 `propext`、`Classical.choice` 和 `Quot.sound`。
3. 2026 年 12 月 12 日的[最终报告](checks/verification_status.json)记录的状态为 `complete_relative_to_published_inputs`。Lean 检查了从[外部公理](LinearPointwiseFull/ExternalPublished.lean)到两个结论的推导。外部定理本身的证明，以及登记的命题与原文是否相符，需另行核实。[依赖对照表](audit/dependency_audit_20261212.md)逐项列出两个结论所用的数学公理。另附[远扩张和连接](checks/DISTAL_DISJOINTNESS_SOURCE_REVIEW.md)以及[非遍历远系统](checks/DISTAL_CLOSURE_SOURCE_REVIEW.md)的文献核对记录。

[辅助检查报告](checks/auxiliary_status.json)覆盖 228 个模块、1,992 个公开具名声明和 1,993 项公理依赖检查。其中的 `main_theorem_claimed: false` 只说明该步骤负责辅助检查。两个目标的验证结果记录在上面的最终报告中。源码检查未发现 `sorry`、`admit`、`sorryAx`、`native_decide` 或未经登记的公理。

Floris van Doorn、Polona Durcik、Joris Roos、Lenka Slavíková 和 Christoph Thiele 关于两个交换变换的点态定理已有 [Lean 证明](https://github.com/roos-j/lean-twocommuting/blob/2c01a4079a79bf59dd7c32906d2544c63aef011e/TwoCommuting/Theorems.lean)。本工程直接导入该证明，其[公理清单](checks/twocommuting_axioms.log)只含上述三项逻辑公理。

## 复现方法

按[环境说明](ENVIRONMENT.md)安装固定版本的工具链，保留 `lake-manifest.json`。在仓库根目录运行

```sh
cd projects/linear-pointwise-averages/formalization
lake exe cache get
python3 tools/sync_auxiliary.py --check
python3 tools/verify_auxiliary.py
python3 tools/verify_full.py
```

最后一条命令的预期退出码为 `0`，状态为 `complete_relative_to_published_inputs`。另加 `--foundational` 会排除全部外部数学公理，包括本工程登记的 13 项。各次在线检查的结果见 [GitHub Actions](https://github.com/shuhaozhangyichen/shuhaozhangyichen.github.io/actions/workflows/linear-pointwise-formalization.yml)。

形式化工作使用了 AI 辅助。

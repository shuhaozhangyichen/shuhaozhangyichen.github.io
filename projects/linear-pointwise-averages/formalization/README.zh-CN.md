# Lean 4 形式化验证

**[单一变换下线性多重遍历平均的点态收敛](https://shuhaozhangyichen.github.io/papers/linear-pointwise-averages.pdf)**

Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao, Shuhao Zhang

[English](README.md) · [证明入口](LinearPointwiseFull/MainTheorem.lean) · [公理依赖清单](checks/full_certificate.log) · [最终验证报告](checks/verification_status.json) · [源代码](LinearPointwiseFull/)

**Lean 4.35.0 已核验定理 1.1 在可逆变换和本质有界输入下的两个结论，以及定理 1.2 的公式 (1.3)。** 三项结果都相对于[已登记的外部公理](EXTERNAL_INPUTS.json)成立。主定理用到其中 11 项，弱混合极限和公式 (1.3) 各用到 9 项。

| 论文中的结论 | Lean 中的命题 | Lean 中的证明 |
|---|---|---|
| 定理 1.1 的几乎处处收敛 | [`FullPointwiseStatement`](LinearPointwiseFull/MainStatement.lean#L75-L79) | [`mainTheorem`](LinearPointwiseFull/MainTheorem.lean) |
| 公式 (1.2) 的弱混合极限 | [`WeakMixingLimitStatement`](LinearPointwiseFull/MainStatement.lean#L88-L95) | [`weakMixingLimit`](LinearPointwiseFull/MainTheorem.lean) |
| 定理 1.2 的公式 (1.3) | [远因子及其极大性](checks/FullCertificate.lean) | [`distalCharacteristicFactor`](LinearPointwiseFull/DistalCharacteristic.lean) |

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

## 定理 1.2 与主证明

在标准 Borel 遍历系统上，[公式 (1.3) 的证明](LinearPointwiseFull/DistalCharacteristic.lean)先选定一个远因子 $\mathcal D$，再对任意有限组互异非零指数和复值本质有界函数证明

$$
 A_N(f_1,\ldots,f_d)-A_N(\mathbb E(f_1\mid\mathcal D),\ldots,\mathbb E(f_d\mid\mathcal D))
 \longrightarrow 0\quad\mu\text{-a.e.}
$$

同文件中的 `distalFactor_maximal` 从实值 $L^2$ 函数的模零可测性说明该因子的极大性。[主证明](LinearPointwiseFull/MainTheorem.lean)对远因子应用 Donoso–Sun 定理得到收敛。弱混合时，[远因子上的条件期望等于积分](LinearPointwiseFull/WeakMixingDistal.lean)，直接得到 (1.2)。

两个证明都使用第 4 节的有限最大值估计、第 6 节的抽样误差界和第 7 节的剩余类分解。Lean 用条件秩归纳，仍以悬挂流构造选长极限，并按相位积分。[证明索引](../MANUSCRIPT_MAPPING.md)说明与正文纯离散证明的差别。

## 如何核对验证结果

[验收文件](checks/FullCertificate.lean)核对[两个原始命题](LinearPointwiseFull/MainStatement.lean)、公式 (1.3) 和极大性。[证明项检查](checks/ProofRoute.lean)沿编译后的证明引用追踪实际调用，结果见[调用记录](checks/proof_route.log)。两条主证明均已去掉 Jackson 逼近定理及 Bergelson 弱混合 $L^2$ 定理的依赖。

[最终报告](checks/verification_status.json)的状态为 `complete_relative_to_published_inputs`。[依赖对照表](audit/dependency_audit_20261212.md)和[公理输出](checks/full_certificate.log)列出各个结论使用的公理。外部命题本身的证明及其与文献的对应仍需另行核实，参见[远扩张和连接](checks/DISTAL_DISJOINTNESS_SOURCE_REVIEW.md)与[非遍历远系统](checks/DISTAL_CLOSURE_SOURCE_REVIEW.md)的文献核对记录。

[辅助检查报告](checks/auxiliary_status.json)覆盖 240 个模块、2,085 个公开具名声明和 2,086 项公理依赖检查。源码检查未发现 `sorry`、`admit`、`sorryAx`、`native_decide` 或未经登记的公理。除已登记的数学公理外，依赖限于 `propext`、`Classical.choice` 和 `Quot.sound`。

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

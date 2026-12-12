# 可复用形式化资源核查（私有，2026-12-12）

本报告只研究公开原始源码及依赖配置；没有修改 release，没有发布、注册或提交任何内容。主工程作者元数据仍为 Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao, and Shuhao Zhang（郭卓文、胡宗锐、万仁辉、肖荣忠、张书豪）。研究范围为当前手稿所需的 Birkhoff、条件期望、遍历分解、Furstenberg–Zimmer、谱测度、Host 单函数 joining、Donoso–Sun 以及 bilinear 点态输入。

## 结论

已经找到真正可复用的 **双变换全序列 a.e. 收敛定理**、**ergodic Birkhoff** 和 **一般有限测度 Birkhoff 到条件期望的定理源码**；其中前两项可以统一到 Lean 4.35.0 / mathlib 56a0058… 的配置。条件期望、L² 投影、标准 Borel 条件分布及解体、Lebesgue 分解等底层工具已经在 mathlib 中。

但本次没有找到可直接导入的 **一般遍历分解成品、Furstenberg–Zimmer 最大 distal 因子结构定理、Host 单函数谱 joining 定理、Donoso–Sun 任意阶 distal 点态定理**，也没有找到本文所需的完整 unitary scalar spectral measure → ac/singular/pure-point Hilbert 子空间分解接口。因此现成资料不能立即闭合全文证明。把上述结果写成 axiom，或把它们作为未实现的 theorem 参数，只能得到条件性形式化，不能称为用户要求的全套形式化。

本轮对外部项目的核查为**实际源码与依赖闭包审读**；本报告作者没有本地构建这些外部闭包。实际 lake build、#print axioms 及主定理与论文的逐项对照由工程代理执行。以下“无 sorry/axiom”均明确是源码扫描结果，不偷换成已经重放过的 kernel verdict。

## 1. 版本基线

| 来源 | 检索时版本 / commit | Lean / mathlib 配置 | 意义 |
|---|---|---|---|
| mathlib v4.24.0 | f897ebcf72cd16f89ab4577d0c826cd14afaafc7 | Lean 4.24.0 | 与原最小检查工程兼容 |
| mathlib v4.35.0 | 56a005855ea17e0b0958f73ec801ae140b0a1679 | Lean 4.35.0 | roos-j 和下述 Atlas 单文件共同采用的可复用基线 |
| mathlib master | 871701f332a5026610d2548b3c615e97cc427c7e | Lean 4.37.0-rc2 | 2026-12-12 检索到的当前源码；不能直接视为 4.24/4.35 兼容 |
| roos-j/lean-twocommuting master | 2c01a4079a79bf59dd7c32906d2544c63aef011e | Lean 4.35.0；mathlib 56a0058… | 双线性点态成品 |
| Deicyde/atlas-lean，wiki/autoform-blueprint | bbef716f89863df0205ca6a4cbb8512e5c894d09 | Lean 4.35.0；mathlib 56a0058… | 单文件 ergodic Birkhoff |
| marcmorningstar/lean4-ergodic-theory main | ae16fa3851e3ff46b64d05e3a2639662ece39863 | Lean 4.36.0；mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 | 一般 Birkhoff，移植 4.35 需要验证 |
| roos-j/lean-nct master | 412a206c3d6254058d78c0805dabefa735502af0 | Lean 4.33.0-rc2；mathlib 51e6992efd06126df61a496bebf8f49482a4e129 | norm convergence / norm variation；不是任意阶点态输入 |

版本原始依据：

- [mathlib v4.24.0 tag API](https://api.github.com/repos/leanprover-community/mathlib4/git/ref/tags/v4.24.0)；[该版 toolchain](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/lean-toolchain)。
- [mathlib 4.35 toolchain](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/lean-toolchain)。
- [mathlib 当前固定 commit](https://github.com/leanprover-community/mathlib4/commit/871701f332a5026610d2548b3c615e97cc427c7e)；[toolchain](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/lean-toolchain)。
- [TwoCommuting manifest](https://github.com/roos-j/lean-twocommuting/blob/2c01a4079a79bf59dd7c32906d2544c63aef011e/lake-manifest.json)。
- [Atlas manifest](https://github.com/Deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/lake-manifest.json)。
- [Morgenstern manifest](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/lake-manifest.json)。
- [NCT manifest](https://github.com/roos-j/lean-nct/blob/412a206c3d6254058d78c0805dabefa735502af0/lake-manifest.json)。

## 2. 直接可用的 bilinear 点态接口

项目：[roos-j/lean-twocommuting](https://github.com/roos-j/lean-twocommuting)。入口：

- import TwoCommuting.Theorems
- 全局符号 pointwise_convergence_two_commuting
- [固定版本 Theorems.lean](https://github.com/roos-j/lean-twocommuting/blob/2c01a4079a79bf59dd7c32906d2544c63aef011e/TwoCommuting/Theorems.lean)

准确形式为：

~~~lean
theorem pointwise_convergence_two_commuting {T S : X → X}
    (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S μ μ)
    (hTS : T ∘ S = S ∘ T)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : p⁻¹ + q⁻¹ ≤ 1) {f g : X → ℂ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    ∀ᵐ x ∂μ, ∃ L, Tendsto
      (fun N : ℕ ↦
        (N : ℂ)⁻¹ * ∑ n ∈ range N,
          f (T^[n] x) * g (S^[n] x))
      atTop (𝓝 L)
~~~

环境假设为 X 可测、μ 是概率测度。不要求遍历或可逆，不要求 mixing，不要求 T ≠ S。N 是全部自然数向无穷趋近，不是某子序列；结论是真正 a.e. 收敛，不是 L² 范数收敛。

**用于本文：**

- 令两个变换为原可逆保测变换的整数幂，即可得到任意带符号整数斜率的双线性输入。需要实际证明幂的保测性、交换性、迭代与整数乘法指数的重写。
- 取 g ≡ 1、p = 1、q = ∞，可得到一般 Birkhoff 平均的 a.e. **存在极限**。该特化本身没有标识极限为条件期望；若后续要用明确的条件期望值，需另行证明或导入下一节的一般 Birkhoff。
- 原入口从 n=0 起算。本文从 n=1 起算时，需使用有界输入的端点误差或把输入预先平移；不能只在注释里宣布两个 Lean 表达式相同。

**闭包审读：** 已实际取到固定 commit 的全部 11 个 Lean 文件：两个入口，加 Auto/Sec2ElementaryPreparation、Sec3MatrixInequalities、Sec4GaussianEnergies、Sec5OutputDependentIntervals、Sec6EuclideanCounting、Sec7FlowTransference、Sec8GaussianPrimitives、Sec9DiscreteTransformations、Sec10IntegrableExtension。所有自有 import 均位于此闭包，外部 import 为 Mathlib。逐文件搜索未见 sorry、admit、axiom、unsafe、native_decide。

值得特别区分：[Sec10IntegrableExtension.lean](https://github.com/roos-j/lean-twocommuting/blob/2c01a4079a79bf59dd7c32906d2544c63aef011e/TwoCommuting/Auto/Sec10IntegrableExtension.lean) 中间结果 Auto.commuting_ergodic_averages_converge 接受 H : BoundedCaseTheorem；但最终 Auto.commuting_ergodic_averages_converge_main 用已经证明的 Auto.bounded_case_theorem 消去这一参数。因此顶层入口没有把 bounded convergence 暗藏为额外假设。

README 链接 [PALOMAR-2026-10-18-000026](https://palomar-registry.org/entry?id=PALOMAR-2026-10-18-000026)。本轮能读取该页面与官方数据接口说明，但 web 读取该条的版本 JSON 返回错误，故本报告没有自行确认注册记录的精确 pinned commit 和 axioms 结果，也没有将 README 注册声明当作本地 kernel 重放。

项目为 Apache-2.0，摘取源码应保留原作者与许可。顶层 commit 的最后变更只添加 README 的 Palomar 链接；其父 commit 为 87d6c3a5af8eaf7aa646c3fabb45453bc845f3a4。为复现仍建议固定完整当前 SHA，而不是浮动 master。

## 3. 真正的 Birkhoff 资源与 mathlib 的边界

### 3.1 原生适配 4.35 的 ergodic Birkhoff 单文件

[Atlas 固定源码](https://github.com/Deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/MathlibExt/Dynamics/Ergodic/Birkhoff.lean)。

- 文件 MathlibExt/Dynamics/Ergodic/Birkhoff.lean，约 22 KB、532 行。
- import MathlibExt.Dynamics.Ergodic.Birkhoff
- 符号 MathlibExt.Dynamics.Ergodic.BirkhoffWanted.birkhoff_pointwise_ergodic。
- 假设 [IsProbabilityMeasure μ]、hT : Ergodic T μ、hg : Integrable g μ，g : α → ℝ。
- 结论：
  ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 (∫ y, g y ∂μ))。

该文件只导入 Mathlib，不导入其他 Atlas 文件；源码未见 sorry/axiom/admit/unsafe/native_decide。其内部还完整证明 maximal_ergodic，因此并不依赖 mathlib 较新的 Maximal.lean。无需下载整个 Atlas 仓库，那个仓库的 GitHub size 元数据很大；只取该文件和许可信息即可。

该固定 commit 的说明称分支与 facebookresearch/atlas-lean 的 upstream main 对齐；本报告直接核查的是上述明确可读的 Deicyde 固定 SHA。源码版权头为 Meta Platforms, Inc. and affiliates，引用根 LICENSE。LICENSE 是 Apache-2.0 正文，开头另有关于不用于训练、微调、蒸馏、评估或开发 ML 模型的文字；摘取时应完整保留许可与来源，不改署为本文作者。

### 3.2 一般有限测度 Birkhoff 到条件期望

[Morgenstern Birkhoff 固定源码](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Ergodic/Birkhoff.lean)，约 40 KB。实际结论：

~~~lean
theorem ErgodicTheory.tendsto_birkhoffAverage_ae
    [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {g : X → ℝ}
    (hg : Integrable g μ) :
    ∀ᵐ x ∂μ,
      Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop
        (𝓝 ((μ[g | MeasurableSpace.invariants T]) x))
~~~

另有 ErgodicTheory.tendsto_birkhoffAverage_ae_integral，要求概率测度与 Ergodic，极限为积分。支持接口还有：

- ErgodicTheory.condExp_invariants_comp
- ErgodicTheory.condExp_invariants_comp_self
- ErgodicTheory.ae_tendsto_orbit_div_atTop_zero

其唯一项目内 import 是 [ErgodicTheory/Ergodic/MaximalErgodic.lean](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Ergodic/MaximalErgodic.lean)；该文件进一步只导入 Mathlib.Dynamics.BirkhoffSum.Maximal。两项目文件源码未见上述占位/自设公理词。项目采用 Lean 4.36.0，**不能直接宣称已兼容 4.35**：4.35 的 mathlib 导入清单还没有 Maximal/Integrable 两模块，移植至少需要处理这个依赖差异。可以把它作为一般 Birkhoff 的可靠源码起点，但必须重新构建。

### 3.3 mathlib 本身的实际边界

已读取 v4.24.0、v4.35.0、当前 master 的完整 Mathlib.lean 导入清单，并对当前仓库做 Birkhoff 代码搜索、实读相关文件。未找到主库中的一般 Birkhoff pointwise 成品接口。

- [v4.24 NormedSpace.lean](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Dynamics/BirkhoffSum/NormedSpace.lean) 是平均的连续性、轨道差异等工具；文件说明其动机是 von Neumann mean ergodic theorem。不是 pointwise theorem。
- [v4.24 MeanErgodic.lean](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/InnerProductSpace/MeanErgodic.lean) 确有 ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection；这是 Hilbert 空间范数收敛。
- [当前 Maximal.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/Dynamics/BirkhoffSum/Maximal.lean) 确有 setIntegral_birkhoffSumSup_nonneg、mul_measureReal_lt_birkhoffAverageSup_le_integral、mul_measureReal_lt_birkhoffAverageSup_le_norm。它证明 maximal inequality，并非最终的 a.e. 收敛定理。
- Maximal.lean 和 Integrable.lean 在本次读取的 v4.24.0、v4.35.0 导入清单/目录里不存在，在当前 master 存在。

## 4. 条件期望、解体和谱论底层工具

以下是实际读取文件后确认的符号，不是按名称猜测；对 4.24 与 4.35 有差异的地方明确标出。

| 用途 | 可复用接口 | 原始源码 |
|---|---|---|
| 条件期望 | MeasureTheory.condExp；记号 μ[f \| m]；integrable_condExp、stronglyMeasurable_condExp、setIntegral_condExp、integral_condExp、condExp_congr_ae、ae_eq_condExp_of_forall_setIntegral_eq | [4.24 Basic](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean)；[4.35 Basic](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean) |
| 塔性质 | MeasureTheory.condExp_condExp_of_le | 同上 |
| L² 版本、投影与收缩 | MeasureTheory.condExpL2、norm_condExpL2_le_one、norm_condExpL2_le、inner_condExpL2_left_eq_right、MemLp.condExpL2_ae_eq_condExp | [4.24 CondexpL2](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Function/ConditionalExpectation/CondexpL2.lean)及 Basic |
| 条件期望 pull-out | MeasureTheory.condExp_bilin_of_aestronglyMeasurable_left、condExp_mul_of_aestronglyMeasurable_left 等 | [4.35 PullOut](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/ConditionalExpectation/PullOut.lean)；该独立模块不在4.24导入清单 |
| 独立 σ-代数 | MeasureTheory.condExp_indep_eq | [4.24 Probability/ConditionalExpectation](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Probability/ConditionalExpectation.lean) |
| 不变 σ-代数 | MeasurableSpace.invariants、invariants_le、le_invariants_iterate、comp_eq_of_measurable_invariants | [4.35 Invariants](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/MeasurableSpace/Invariants.lean) |
| 条件解体的判据 | MeasureTheory.Measure.IsCondKernel、MeasureTheory.Measure.disintegrate；ProbabilityTheory.Kernel.IsCondKernel、Kernel.disintegrate | [4.35 Disintegration/Basic](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Probability/Kernel/Disintegration/Basic.lean) |
| 标准 Borel 解体的构造 | MeasureTheory.Measure.condKernel；condKernel.instIsCondKernel；Kernel.condKernel 与相关实例 | [4.24 StandardBorel](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Probability/Kernel/Disintegration/StandardBorel.lean) |
| 解体后的 Fubini 型积分 | MeasureTheory.Measure.integral_condKernel、lintegral_condKernel 及相应 Kernel 版本 | [4.24 Disintegration/Integral](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Probability/Kernel/Disintegration/Integral.lean) |
| 概率条件分布 | ProbabilityTheory.condDistrib 及其积分/条件期望关联 | [4.24 CondDistrib](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Probability/Kernel/CondDistrib.lean) |
| 测度的 ac/singular 分解 | MeasureTheory.Measure.HaveLebesgueDecomposition、haveLebesgueDecomposition_of_sigmaFinite、singularPart、rnDeriv、singularPart_add_rnDeriv、mutuallySingular_singularPart | [4.24 Lebesgue](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean) |
| 由正泛函构造测度 | RealRMK.rieszMeasure、RealRMK.integral_rieszMeasure、RealRMK.rieszMeasure_integralPositiveLinearMap | [4.35 RieszMarkovKakutani/Real](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/RieszMarkovKakutani/Real.lean) |

版本小差异示例：4.24 的 condExp_finset_sum 在 4.35 为 condExp_finsetSum。不能按当前在线文档复制一串符号后就宣称适用于旧版。

condExp 在非可积、非子 σ-代数或不满足所需 σ-finiteness 的情形有总化约定；实际应用必须提供 integrability、m ≤ m₀ 等证明。有限概率空间使 trim 的 σ-finiteness 比一般情形容易，但不会自动证明任意被手写的因子表示都是正确的。

**谱论尤其要区分：** [4.24 InnerProductSpace/Spectrum](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/InnerProductSpace/Spectrum.lean) 提供一些一般对称算子的特征空间正交性质，主要对角化结果为有限维自伴谱定理；文件明确将紧/有界自伴谱理论列为 TODO。现有 CStarAlgebra continuous functional calculus 可以作为进一步建设的基础，但 [4.35 ContinuousFunctionalCalculus/Integral](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Integral.lean) 的 cfc_integral 是对参数积分与 CFC 交换，并不是本文所需的每个 Koopman 向量的 scalar spectral measure 定理。

## 5. 仍未找到直接成品的关键输入

| 手稿依赖 | 本次核查状态 | 真正还需补上的内容 |
|---|---|---|
| 一般保测变换的遍历分解 | mathlib 有 disintegration 与 invariant σ-algebra，但未找到产生 a.e. 遍历分量的完整接口 | 分量保测、a.e. 遍历性、统一可测版本、从分量回到原系统 |
| Furstenberg–Zimmer | 未找到最大 measure-distal 因子 / 其上 relative weak mixing 的成品 | 因子与模块定义、compact/RWM 二择、可数/超限塔、最大因子性质 |
| 相对不交、任意基 joining 的 RWM 条件乘积 | 条件期望与 kernels 可作底层，但未找到对应遍历论接口 | 任意基 joining、非遍历 base change、有限秩模块和塔论证的全部桥接 |
| 单函数谱测度及分解 | 已有测度 Lebesgue 分解、RMK、CFC；未找到完整 Koopman scalar spectral measure 与 Hilbert ac/singular 分解 | 相关系数表示、谱投影、Kronecker/纯点空间、奇异连续部分、bounded density 的 Bessel 估计 |
| Host–Assani 单函数 joining 定理 | 未找到可导入形式化 | 三个遍历系统、pairwise-independent joining、第一槽 L² 的奇异/纯点分解结论及完整证明 |
| Donoso–Sun 任意阶 distal a.e. | 未找到可导入形式化 | 有限交换群作用的 distal 构造和任意阶全序列点态定理；只形式化 signed-power / 常函数归约还不够 |
| Bourgain bilinear / 任意两个整数斜率 | 已有更强的 TwoCommuting 成品可特化 | 编译依赖闭包，证明 signed powers 和目标平均的接口等价 |

“未找到”严格限于此次对固定 mathlib 源码、下述已识别项目及定向检索的结果，不是证明任何地方绝不存在其他项目。

当前 mathlib 的代码搜索命中“ergodic decomposition”主要落在参考文献。[MarkovCategory/Positive.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/CategoryTheory/MarkovCategory/Positive.lean) 与 [Probability/Kernel/Deterministic.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/Probability/Kernel/Deterministic.lean) 确实引用 Moss–Perrone 的论文，但实际证明的是 positive Markov category / deterministic kernel 的性质，没有给出本文所需的一般 T 的遍历分解。不能以引文标题作为已形式化该定理的证据。

## 6. NCT 能复用什么，不能替代什么

已实读 [LeanNct/Defs.lean](https://github.com/roos-j/lean-nct/blob/412a206c3d6254058d78c0805dabefa735502af0/LeanNct/Defs.lean) 和 [LeanNct/Theorems.lean](https://github.com/roos-j/lean-nct/blob/412a206c3d6254058d78c0805dabefa735502af0/LeanNct/Theorems.lean)。

- nCT.multipleErgodicAverage：Fin n 个复函数和变换的多重平均定义。
- nCT.variationSeminorm：以一个给定 enorm 为底层范数的序列 variation。
- nCT.main_ergodic_theorem：variationSeminorm (eLpNorm · 2 μ) r (...) 的估计，即 Vʳ(L²)。
- nCT.tao_norm_convergence：存在 g，eLpNorm (average N − g) 2 μ → 0。

后两项都没有任意阶全序列 a.e. 结论。不能把 Vʳ(L²) 的有界性改读为每个 x 的 variation 可积，更不能据此直接补上 Donoso–Sun 或本文的最终点态结论。该项目可选复用多重平均定义、L² 收敛或部分分析工具，但其完整闭包很大，且有另一个工具链 pin；本轮没有下载或构建全部 NCT。

## 7. 实施选择与完成判据

建议全文新工程统一 Lean 4.35.0 + mathlib 56a0058…，先闭合 TwoCommuting 的双线性输入与 Atlas ergodic Birkhoff 单文件。若一般 Birkhoff 需要明确条件期望值，可移植 Morgenstern 的小闭包，或从已获得的点态存在极限加现有 mean ergodic/条件期望理论建立所需版本。不要同时无计划拉入多个浮动 mathlib 版本。

然后把上述尚缺的深层输入列为真实待证明模块。把数学参考文献准确陈述为 Lean theorem 的类型是必要工作，但它不产生证明；模块尚缺时应公开标记当前验证范围，不把现有有限组合 closure 文件升级描述为全文已验证。

至少分别验证：

~~~lean
import TwoCommuting.Theorems
import MathlibExt.Dynamics.Ergodic.Birkhoff

#check pointwise_convergence_two_commuting
#print axioms pointwise_convergence_two_commuting

#check MathlibExt.Dynamics.Ergodic.BirkhoffWanted.birkhoff_pointwise_ergodic
#print axioms MathlibExt.Dynamics.Ergodic.BirkhoffWanted.birkhoff_pointwise_ergodic
~~~

实际执行需要工程的 lake build 和 lake env lean 对上述检查文件成功退出。正常接受的基础公理来自 Lean 的标准逻辑基础；若出现 sorryAx、自定义数学 axioms 或其他非预期公理，需要查明并修复。最后必须对**本文完整最终主定理**执行同样的 axioms 检查，并检查其假设没有把 Host、DS、FZ 或主结论本身作为未消去参数。只有子引理编译成功不构成全文形式化。

## 检索记录与限制

此次用 GitHub 原始文件/API 固定 SHA 读取三个 mathlib 版本的 Mathlib.lean、相关模块和依赖配置；对 TwoCommuting 全部自有 Lean 文件作了源码闭包扫描。定向代码搜索包含 birkhoff、ergodic decomposition、ergodic_decomposition、Furstenberg、FurstenbergZimmer、relativeWeakMixing、weakly mixing、distal、spectralMeasure、spectral measure、Host、Kronecker、Donoso、Bourgain，并以近期 primary-repository web 检索补充。部分全站代码搜索返回错误，不作为否定证据。

没有构建整个外部库，没有读取不存在的完整 verification JSON 后再声称已见其内容，没有下载 Atlas 巨型 runtime，也没有修改或推送任何 release。


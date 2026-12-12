> 历史审查快照：本文描述用户允许已发表结果作为外部公理之前的状态。其外部输入政策和局部完成数量已由 published_inputs_policy.md、当前 dependency_audit_20261212.md 及实际 checks/verification_status.json 更新。

# 主定理完整形式化：依赖、量词与实现缺项审查

**私有工作记录，2026-12-12。所有发布及远端写入暂停。** 论文作者按姓氏字母序为 Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao, and Shuhao Zhang（郭卓文、胡宗锐、万仁辉、肖荣忠、张书豪）。本次没有执行远端修改，也没有将人工式复核或辅助引理的检查当成主定理的形式化证明。

## 当前结论

目前没有主定理的完整 Lean 证明。旧 `formalization/ExtremalClosure.lean` 只导入 `Std`，四个辅助定理证明整数指标的极值选择与矛盾；其中产生新见证的 `upgrade` 是假设。新工程已实际证明若干基础归约和有限矩阵不等式，并重放一个真实的双输入点态定理，但本文的相对结构、条件谱平方、选长和分析增广仍须真正证明，不能由 `upgrade` 假设代替。

新 `formalization_full/LinearPointwiseFull/MainStatement.lean` 已给出两个实际目标的定义：`FullPointwiseStatement` 包含真实概率测度、可逆双可测变换、带符号整数迭代、有界复函数以及沿全部长度的 a.e. 收敛；`WeakMixingLimitStatement` 另行要求弱混合情形下极限等于积分乘积。**定义命题并不证明命题。** 本次重新核对未发现这两个目标弱化了论文主定理；对应的 `mainTheorem` 与 `weakMixingLimit` 尚未给出。

本轮对 selected-law、纤维 Gram 投影和选长抽样的量词作了独立复算，没有据此发现可具体反驳正文的错误。但是发现若干不能在 Lean 中省略的实质桥梁，尤其是：同一子列仅对槽乘积测试有效；共同零集与统一 Bessel 常数；可测谱选择；量化的多项式次数；联合可测的事件密度。下文给出了错误加强的反例及适合形式化的精确替代。

### 当前已经核验的局部内容

本表根据本轮实际读取的 Lean 源码、`checks/project_build.log` 和 `checks/verified_module_axioms.log` 更新；不能用它把下方完整数学节点整体标为完成。统一工程构建日志显示 **9065 jobs 成功，exit 0**；19 个被打印的已证明入口仅依赖 `propext`、`Classical.choice`、`Quot.sound`，公理检查命令 exit 0。这些日志证明所列局部结果通过了内核检查，不证明两个主目标。

最终验收也已实际执行：`tools/verify_full.py` 返回 exit 2，`checks/verification_status.json` 记录 `status: blocked`，两个 `*_formalized` 字段及发布许可均为 false。`checks/FullCertificate.lean` 返回 exit 1，四条错误全部是 `mainTheorem` 与 `weakMixingLimit` 尚不存在，分别出现在两个目标检查和两条 `#print axioms` 中；日志未列出其他失败原因。**这是实际执行结果，不是预计会失败，也不是用缺声明之外的构建故障阻止验证。**

| 已闭合的具体内容 | 完整依赖图中的范围 | 仍未闭合的相邻内容 |
|---|---|---|
| `measurePreserving_integerIterate`；`SignedPowers.lean` 的 zpow 对应、加法律、交换律、迭代乘法律 | A01 的带符号群律及保测部分 | 因子交织、后续悬浮和因子构造；A01 不能整项标为完成 |
| `ae_all_integer_translates_eq`、`multipleAverage_ae_eq_all_lengths`、`convergesAE_congr` | A02 的共同零集及代表元更换不改变收敛部分 | 从 `MemLp ⊤` 实际选取处处有界可测版本；A02 不能整项标为完成 |
| `convergesAE_of_pointwise_difference` | 已知点态差趋零时传递收敛的通用引理 | 本文所需 distal 逼近的点态差趋零本身尚未证明 |
| 固定提交的 `pointwise_convergence_two_commuting` 源码完整重放；`signed_bilinear_convergence` 将其转为本文的整数斜率和 `1,...,N` 指标 | C01 的实际两输入点态结论，已接入并检查传递公理 | 仍只覆盖两个函数，不会直接给出任意阶结论，也不提供 C06 或 D03 |
| `signed_single_convergence` 取第二函数恒为 1 | C02 的离散单函数平均存在极限部分 | 连续时间分块、联合可测性、积分保持及不变条件期望识别 |
| `GramEstimate.lean` 的八个有限矩阵结论，包括 PSD trace 非负、Loewner 上界、对角线 trace 界和 `finite_gram_residual_bound` | R10 的有限 PSD/trace 比较部分 | 纤维 Gram 的可测构造、谱投影、张量平均等于 trace 的积分公式；R09 与 O05 尚未因此证明 |
| 四个极值组合引理已在新工具链中重编译 | E01 的有限整数选择与 E07 的抽象矛盾模板 | admissible 见证的实际定义、存在性与 E02–E06 的分析增广；`upgrade` 仍不能作为已证明分析输入 |
| 两个完整量词的目标定义；两目标 `FullCertificate.lean` 验收脚本 | T01、T02 的精确目标已固定 | 两个 theorem 均缺失，完整证书状态仍为 blocked |

**尚缺的不只是一个末端引理。** Furstenberg–Zimmer、Host–Assani、Donoso–Sun、非遍历基相对不交、一般酉谱表示，以及本稿依赖这些输入的 `square`、`rank`、selected-law、`copy` 和极值增广均未构成完整 Lean 证明闭包。把它们包装为 `axiom`、无证明的 typeclass 字段或正式定理的额外假设，不满足用户要求。

### 本次读取版本

- `paper/main.tex`：SHA-256 `e7749477042057643ce8a9d2c9d0bb7cc6be77ebad88b8001bfe257ea9fae72a`。
- 新 `MainStatement.lean`：SHA-256 `9e624c4ac0eb937e1a4377a2311aa5a36068d75123b621a89c3c61d9a767d06b`。
- 旧工程工具链：Lean 4.24.0；没有 Mathlib 依赖。
- 新工程已安装并实际编译的固定环境：Lean `v4.35.0`，Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`，`lean-twocommuting` `2c01a4079a79bf59dd7c32906d2544c63aef011e`。工具链与直接依赖见 `formalization_full/ENVIRONMENT.md`、`lakefile.toml`，传递依赖见 `lake-manifest.json`。
- 为查接口，实际只读取得 Mathlib 源码提交 [`871701f332a5026610d2548b3c615e97cc427c7e`](https://github.com/leanprover-community/mathlib4/commit/871701f332a5026610d2548b3c615e97cc427c7e)，其 `lean-toolchain` 为 `leanprover/lean4:v4.37.0-rc2`。这是接口调查的固定版本，**不是本工程已安装或编译通过的依赖**。
- 22 份被实际读取的官方源文件及总导入索引存放于本地临时目录 `formalization_dependency_sources_20261212/`，保留原版权头和提交说明。此目录不是完整 Mathlib checkout。

## 新目标定义的语义核对

`FullPointwiseStatement X` 的实际形式是

\[
\forall\mu\text{ probability},\ \forall T:X\simeq_m X\text{ preserving }\mu,
\ \forall d\in\mathbb N,\ \forall a:\mathrm{Fin}(d)\to\mathbb Z,
\ \forall f:\mathrm{Fin}(d)\to X\to\mathbb C,
\]
\[
\bigl(\forall j,\ f_j\in L^\infty(\mu)\bigr)
\Longrightarrow
\text{for a.e. }x\text{ there exists }L\in\mathbb C
\text{ with }A_N(x)\longrightarrow L.
\]

| 项目 | 实际语义 | 判定与必须补的桥 |
|---|---|---|
| `T : X ≃ᵐ X` | 真实双射及双向可测性；另加 `MeasurePreserving T μ μ` | 对应当前论文主定理写出的可逆双可测版本；不应暗中改成仅有限空间或标准空间 |
| `integerIterate` | 非负整数用正向迭代；`Int.negSucc n` 用逆映射迭代 `n+1` 次 | 符号正确。加法律、交换律、乘幂互换及逐幂保测已编译；因子交织仍须证明 |
| 求和 `n ∈ range N` 内的 `n+1` | 正好枚举 \(1,\ldots,N\) | 与论文一致；`N=0` 赋零不影响 `atTop` |
| `a j * (n+1 : ℕ)` | 右侧自然数被嵌入整数，与整数 \(a_j\) 相乘 | 不是自然数截断，负斜率不会丢失；应在 elaborated term / 简化引理中固定这一事实 |
| `d : ℕ` | 包含 \(d=0\) | 比论文的 \(d\ge1\) 多一个平凡情形，非弱化。正长度的空积平均为 1 |
| 整数斜率 | 包含零与重复 | 范围正确；核心不同非零斜率定理到该目标的合并/提出归约仍须证明 |
| `MemLp (f j) ⊤ μ` | a.e. 强可测且本质有界的实际函数 | 不能直接当成处处有界可测函数。有界可测版本的选取仍待实现；所有整数轨道上的共同 a.e. 相等及平均的 a.e. 同一已证明 |
| `∀ᵐ x, ∃ L, Tendsto ... atTop` | 固定函数和斜率后允许依赖它们的零测集；沿全部自然长度 | 正确。没有把 `∀ f` 放在同一 a.e. 集内，也没有只取子列 |
| 任意概率空间 | 没有 standardness、ergodicity、mixing 假设 | 正确；标准化及遍历分解必须在证明体内完成 |
| 弱混合时的极限 | 另设 `WeakMixingLimitStatement`；`WeaklyMixing` 定义为乘积变换对 `μ.prod μ` 遍历；明确不同非零斜率与极限 \(\prod_j\int f_j\,d\mu\) | 目标范围正确，仍未证明。不能用存在某个 a.e. 极限替代这个断言 |

代表元桥中现已证明的准确形式是：若有限个 \(f_j=g_j\) a.e.，则由所有 \(T^k\) 保测及 \(\mathbb Z\) 可数，存在一个全测集满足

\[
\forall j\ \forall k\in\mathbb Z,\quad f_j(T^kx)=g_j(T^kx).
\]

在这个集合上，所有 \(N\) 的多重平均逐项相等，这一部分已编译。仍须提供有界可测版本的存在性以及有界可测核心定理，才可返回 `MemLp ⊤` 的完整目标。可测发散集合也应通过可数 Cauchy 条件明确构造，供遍历分解使用。

弱混合极限的形式化可独立采用“弱混合的多重 \(L^2\) 极限＋本主定理的 a.e. 极限＋极限唯一性”，不必再用一句未经形式化的“最大 distal 因子显然平凡”。

## 完整依赖图

下图是证明内容之间的依赖，不表示其中各节点已经在 Lean 中完成。

```mermaid
flowchart TD
  F["FZ 结构与相对不交"] --> Q["条件谱平方 square"]
  H["Host 单函数谱定理"] --> Q
  M["条件分布与一般谱测度"] --> Q
  Q --> R["重复观测 rank 与低秩逼近"]
  B["带符号两输入点态定理"] --> S["selected law 与 small"]
  F --> S
  M --> S
  F --> L["distal L2 归约"]
  L --> I["失败导致非零 selected correlation"]
  S --> I
  S --> C["输出条件乘积 copy"]
  R --> C
  I --> E["可测增广与 cutoff 平方恒等式"]
  C --> E
  S --> E
  E --> A["条件中心化平均 a.e. 归零"]
  D["Donoso–Sun distal 点态定理"] --> T["真实 mainTheorem"]
  A --> T
  X["标准化、遍历分解、代表元归约"] --> T
```

### 必须有实际证明的定理清单

以下 **67 个 ID** 是建议的开发节点，不是声称已有 67 个 Lean declaration。局部完成状态以上表为准；A01、A02、C02、R10 等大节点均不可因其中一个子项已编译而整体标为完成。表中“依赖”只省略普通代数、Fubini、Cauchy–Schwarz 等 Mathlib 基础理论；这些基础理论的适用假设仍须逐次提供。

| ID | 精确定理内容 / 对应正文 | 关键依赖 |
|---|---|---|
| A01 | `integerIterate` 的加法律、逆元法则、保测与因子交织 | 可逆双可测映射 |
| A02 | `MemLp ⊤` 有界可测代表元；有限函数全部整数平移共同 a.e. 相等 | A01、可数零集 |
| A03 | 复实有限展开；中心化保持；重复斜率合并；零斜率提出；端点误差 | A02、有限代数 |
| A04 | 轨道名字映射落在可数紧积，保测因子及所有目标平均的拉回 | A01–A02 |
| A05 | 标准系统的遍历分解：条件测度 a.e. 保测且遍历，平均发散集合可测 | 标准 Borel 分解定理 |
| B01 | 任意明确标准因子的正规条件分布、支撑在纤维、条件积分公式 | condDistrib/condKernel 基础 |
| B02 | 条件测度的整数时间等变性；同一不变全测集容纳全部整数时间 | B01、唯一性、A01 |
| B03 | 相对独立乘积及重复复制的构造、边缘、保测性 | B01–B02 |
| B04 | RWM 条件相关定义传到所有非零整数幂 | 条件期望等变性 |
| B05 | 任意不变基 joining 上的条件乘积，以及条件独立换基保持 RWM | B03–B04、张量稠密 |
| B06 | RWM 与中心化有限秩不变基模块不存在的等价/所需方向 | 相对 Hilbert 模块理论 |
| B07 | RWM 扩张的不变函数与特征函数均来自基 | B04；截断与闭包 |
| B08 | 相对 compact、distal 塔和逆极限的定义，及标准空间实现 | 基模块、可数序数塔 |
| B09 | 每个遍历标准系统有最大 measure-distal 因子，扩张其上 RWM | Furstenberg–Zimmer |
| B10 | distal 系统在自身任意因子上相对 distal；有限 joining 与非零幂闭包 | B08、模块扩大系数 |
| B11 | 同一非遍历基上的 RWM 与相对 distal 扩张相对不交 | B05–B06、B08 的塔归纳 |
| B12 | 遍历 \(T\) 的 \(T^a\) 至多 \(|a|\) 个等质量循环分量，均属于 \(D\) | 特征空间一维、有限循环分解、B09 |
| C01 | 带符号两输入点态结论：任意系统、两个整数速度、有界输入；正文仅需不同非零速度 | 已由固定提交的 TwoCommuting 完整证明与 signed wrapper 接入 |
| C02 | 有界单函数流平均存在，积分等于原积分 | 可由 C01 取第二函数 1 后分块导出 |
| C03 | Hilbert 平均遍历的投影等于不变 sigma-algebra 条件期望 | MeanErgodic、Koopman 构造、条件期望 |
| C04 | Hilbert van der Corput 的有限窗口形式与固定窗口极限 | 有限求和和 Hilbert 不等式 |
| C05 | `prop:distal-characteristic-L2`：一个输入对 \(D\) 中心化时多重平均 \(L^2\to0\) | B04、B07、C03–C04、降阶归纳 |
| C06 | Donoso–Sun distal 点态定理及添加 \(T_D\)、常数 1 的有符号幂版本 | 外部深定理、B08–B10 |
| D01 | Koopman 酉算子、圆周标量谱测度、循环谱表示/所需 Borel 谱投影 | 一般无限维谱理论 |
| D02 | ac/singular/Kronecker 正交分解；reducing 子空间的投影交换；实子空间保持 | D01、测度 Lebesgue 分解 |
| D03 | Host–Assani 单函数三系统 joining 谱结论，含第一槽 \(L^2\) 版本 | 外部深定理、D01–D02 |
| D04 | 有界谱密度蕴含 Bessel 界；ac 向量可用此类向量逼近 | D01、Fourier 正交性 |
| D05 | 条件 Bessel 类是线性空间，闭包对 \(D\) 正交且对平移不变 | B02、统一常数与共同零集 |
| D06 | `fill` 是不变概率测度，保留指定三坐标边缘并补成独立基 | B03、RN 密度及边缘计算 |
| D07 | 有限分量上第二次复制的三个系统遍历且两两独立 | B07、B12、D06 |
| D08 | `square`：\(E(L\mid A)-E(L\mid z)\in\mathcal H_a\) | D03–D07、条件 Jensen、正交闭包 |
| R01 | 纤维有限秩的可测定义；平移、基系数和乘积的秩运算 | B01–B02、有限 Gram 矩阵 |
| R02 | 条件 Bessel 对秩 \(R\) 测试空间的投影平方和界 \(CR\) | D05、有限维 Bessel 对偶 |
| R03 | joining 的 \(K\) 交织关系与 \(L^1,L^2,L^\infty\) 收缩 | 条件期望及保测 |
| R04 | 共享条件观测的差分平方恒等式 `diff` | B01、R03、条件乘积；不能用独立的新观测替代 |
| R05 | 固定 \(H\) 后 \(m\to\infty\)，再 \(H\to\infty\) 的 `test` | R01–R04、B04、有限项归纳 |
| R06 | 可测有限 Gram–Schmidt；共同截除集与三项条件 \(L^1\) 误差 | B01、R01 |
| R07 | clip 的定量多项式逼近，次数 \(O_\delta(\sqrt r)\) | 明确 Fourier/Chebyshev 或 Jackson 证明 |
| R08 | \(r=(1+\log m)^{3/2}\) 时逼近测试秩为 \(m^{o(1)}\)，推出 `lowrank` | R05–R07、实渐近估计 |
| R09 | 可测 Gram 高谱投影、秩界和残差算子界 \(m/r_m\) | 有限谱定理加参数可测性，不只是 pointwise choice |
| R10 | 两个 Gram 矩阵的张量平均公式与 \(\operatorname{tr}(AB)\le\|A\|\operatorname{tr}B\) | 有限维 PSD 代数 |
| S01 | 从点态失败选正测集及可测二进网格长度 `select` | A03、可数枚举、长度比较 |
| S02 | 联合可测悬浮流，全部正负实时间的流律、保测和相位公式 | A01、floor/fractional part、Fubini |
| S03 | admissible 系统/参数/输出列表的精确定义及初始悬浮例子 | B01、B08–B10、S02 |
| S04 | 有限选长概率测度的 withDensity/pushforward 构造及一槽边缘收敛 | C02、S01–S03 |
| S05 | 标准 Borel 空间的紧度量嵌入及概率测度弱子列紧性 | Polish 嵌入、Prokhorov、概率测度拓扑 |
| S06 | 同一子列对所有有界可测**槽乘积**测试收敛 | S04–S05、统一有界连续 \(L^1\) 逼近 |
| S07 | selected law 的流不变性、边缘及保持原始点的因子推前 | S06、固定移时边界界 |
| S08 | 相位权产生 `first` 非零相关 | S01–S07、C05、正负斜率支撑计算 |
| S09 | 两槽连续时间平均的点态极限与积分投影公式 | C01、C03、分块/Fubini |
| S10 | `small` 自身基上的空间乘积，再到完整参数的条件乘积 | B05、B07、B10–B11、S07、S09 |
| S11 | `pairbound`：异槽两坐标对 \(\mu\otimes\mu\) 的有限密度界 | B12、S09、矩形测试唯一性 |
| O01 | 最小失败子列表与全部中心化张量的非零测试 | 有限列表、张量稠密、S10 |
| O02 | 每个 \(Y_\alpha,K_\alpha\) 符合 `props`，并逐次替换保持非零 | B05、D08、O01、S11 |
| O03 | 联合可测 \(\rho_E(P,\mathbf x)\in[0,1]\)，总质量 \(p_E\)，单输出边缘 \(p_E\mu_z\) | B01、RN/条件期望、admissible `out`/`initial` |
| O04 | `sampling`：用未选长的单输出密度消除 \(z\) 的非一致收敛速率 | admissible `dens`、R08–R09、O03 |
| O05 | 残差 \(\sqrt{p_E/r_m}\) 及无限长度事件求和趋零 | R09–R10、O03、\(\sum k^{-3/2}<\infty\) |
| O06 | `copy` 输出列表在完整参数上具有乘积 law | O01–O05、S06 |
| E01 | 将全部 admissible 见证放入固定 universe 的类型，选最小 \(k\)、最大 \(r\) | 真实见证定义；旧四个组合引理仅可从此处复用 |
| E02 | \(S_Z^t=(S^{jt/b})_j\)、因子 \(\rho_b\)、分母 \(|b|h\) 与参数 distal | S07、B10、流的时间缩放 |
| E03 | 新输出乘积由 \(k\) 最小、\(r\) 最大推出，处理空旧输出 | E01–E02、中心化展开 |
| E04 | 新原始点—输出配对和密度，证明新系统确实 admissible | B05、B11、S10–S11、E02–E03 |
| E05 | 带真实可变 cutoff 的条件期望平方恒等式 `identity` | S06–S07、E02–E04、Fubini、因子等变性 |
| E06 | 新相关准确有 \(k\) 个槽和 \(r+1\) 个输出选择 | E03–E05、条件中心化 |
| E07 | 由失败见证导致矛盾，得到中心化平均沿全部 \(N\) a.e. 归零 | S08、O06、E01–E06 |
| T01 | `mainTheorem : FullPointwiseStatement X`，无附加分析输入参数 | A01–A05、C06、E07 |
| T02 | 不同非零斜率的弱混合极限等于积分乘积 | T01 加弱混合 \(L^2\) 极限与唯一性，或证明 \(D\) 平凡 |

## 外部大定理：实际范围与不可省略的内容

| 外部输入 | 本文所需的真实形式 | 完整形式化的状态要求 |
|---|---|---|
| 两输入点态输入；正文文献采用 Bourgain / Zorin-Kranich | 任意可逆概率系统，两个不同非零整数速度，有界函数；无逐幂遍历假设 | 已改由固定提交的 `lean-twocommuting` 真正点态定理覆盖该输入，源码完整重放、实际 theorem 类型与公理均已核验；signed wrapper 允许任意整数斜率且按 `1,...,N` 求和。这只是两输入结论 |
| Donoso–Sun Theorem 1.3 | distal 的有限交换变换系统，**生成群作用**遍历；可添加 \(T_D\)、常数 1 来应用 | 整个外部证明或真正已核验的导入必须进入依赖闭包；不能作为新的 `axiom distal_pointwise` |
| Host–Assani，Assani 2000 Theorem 1 p.156 | 三个遍历系统的两两独立 joining；第一函数的奇异谱且正交 Kronecker 部分消失；第一槽可为 \(L^2\) | 不要求整个第一系统奇异谱，也不要求 joining 自身遍历。不能混用 Assani 后文另带 multiple recurrence 假设的定理；正式证明仍未在项目中提供 |
| Furstenberg–Zimmer | 遍历标准系统有最大 measure-distal 因子，其上 RWM | 需要定义及证明相对模块、compact/distal 塔、极大因子和稳定阶段；不是现有条件分布 API 自动给出的结论 |
| 相对不交 | 同一可能非遍历基上的 RWM 扩张与相对 distal 扩张仅有相对独立 joining | 正文给模块/塔论证，但 Lean 仍需 B06、B08、换基与极限阶段证明；不能只导入遍历基版本后省去条件 |
| 标准化与遍历分解 | 由任意原始概率空间的固定有限 tuple 归约到标准、再到遍历系统 | 固定目标不可通过添加 `[StandardBorelSpace X]` 或 `Ergodic T μ` 来绕过；`Ergodic.Extreme` 中极端点刻画也不等于测度分解定理 |
| 一般 Koopman 谱理论 | 酉算子的圆周谱测度、ac/singular 分解、Borel 截断、reducing 子空间兼容 | 已有有限矩阵谱定理和连续函数演算不足以直接覆盖这些要求；需实际构造其所用谱表示 |

外部文献的原文范围复核见同目录 `external_inputs_check_20261212.md`。该文档核对了引用适用性，**没有给出它们的 Lean 证明**。两输入定理的真实 Lean 导入和重放另见新工程日志。本次 Mathlib 接口调查没有找到其余所列大定理的匹配 declaration；这是本次已查范围的判断，不是关于所有公开 Lean 项目都不存在相关证明的断言。

## 已实际核对的 Mathlib 基础接口

下表链接均固定到所读的 v4.37.0-rc2 调查提交。现有名称可作为实现起点；“有基础接口”不表示当前具体数学应用已经 formalized，也不保证这些调查接口在已安装的 v4.35.0 中名称与类型完全相同。新工程真正编译的接口以其锁定提交和日志为准；旧 v4.24.0 的四个组合引理是又一个独立环境。

| 需要的基础件 | 实际源码与已确认 declaration | 仍需补的本稿接口 |
|---|---|---|
| 条件期望与 tower | [ConditionalExpectation/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean)：`condExp`、`condExp_condExp_of_le`、`ae_eq_condExp_of_forall_setIntegral_eq` | 子 sigma-algebra、trim 的适用条件；与不同底空间因子/条件分布的桥 |
| \(L^2\) 条件期望 | [CondexpL2.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/MeasureTheory/Function/ConditionalExpectation/CondexpL2.lean)：`condExpL2`、`norm_condExpL2_le` | K 算子、Koopman 交织、fibres 与全局 \(L^2\) 代表元转换 |
| 条件 Jensen | [CondJensen.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/MeasureTheory/Function/ConditionalExpectation/CondJensen.lean)：`ConvexOn.map_condExp_le_univ`、`Integrable.norm_condExp_rpow_le` | `square` 中带纤维变量和有限系数的适用性、可积性及统一零集 |
| 正规条件分布 | [CondDistrib.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/Probability/Kernel/CondDistrib.lean)：`condDistrib`、`compProd_map_condDistrib`、`condDistrib_ae_eq_iff_measure_eq_compProd`、`condDistrib_map` | joining、相对乘积、等变性、支撑在给定纤维及与参数数组的配接 |
| 分解测度存在与唯一 | [StandardBorel.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/Probability/Kernel/Disintegration/StandardBorel.lean)、[Unique.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/Probability/Kernel/Disintegration/Unique.lean)、[Integral.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/Probability/Kernel/Disintegration/Integral.lean) | 一般因子的标准 Borel 实现；整数族的共同等变版本。普通 disintegration 不自动带遍历性 |
| 平均遍历 | [MeanErgodic.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/Analysis/InnerProductSpace/MeanErgodic.lean)：`ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection` | Koopman contraction 和不动空间=不变条件期望；这不是点态定理 |
| 最大遍历不等式 | [BirkhoffSum/Maximal.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/Dynamics/BirkhoffSum/Maximal.lean) | 不能因该模块存在就认定有完整 Birkhoff 点态接口；本稿有界单函数需求可并入 C01 的推论 |
| 紧空间概率测度紧性 | [Prokhorov.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/MeasureTheory/Measure/Prokhorov.lean)：紧空间上 `CompactSpace (ProbabilityMeasure E)` | 序列子列、极限支持、边缘、槽乘积测试的桥；须同时提供概率测度拓扑的可度量/序列紧性条件 |
| 有界连续函数 \(L^1\) 稠密 | [ContinuousMapDense.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean)：`Integrable.exists_boundedContinuous_integral_sub_le` | 需要额外 clip 使所有近似保同一个 sup 界；不可只取任意有界近似 |
| 标准空间嵌入 | [Polish/EmbeddingReal.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/MeasureTheory/Constructions/Polish/EmbeddingReal.lean)：`exists_subset_real_measurableEquiv`、`exists_measurableEmbedding_real` | 从实数进一步嵌入紧区间的 Borel 子集；有限积及限制测度的传递 |
| Gram 与 PSD | [GramMatrix.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/Analysis/InnerProductSpace/GramMatrix.lean)：`Matrix.gram`、`Matrix.isHermitian_gram`、`Matrix.posSemidef_gram` | 有限矩阵的 trace 残差比较现已单独编译；纤维积分可测性、rank 的 a.e. 定义、谱投影与张量积分公式仍待实现 |
| 有限矩阵谱分解 | [Matrix/Spectrum.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/Analysis/Matrix/Spectrum.lean)：`Matrix.IsHermitian.eigenvalues₀_antitone`、`eigenvectorBasis`、`spectral_theorem` | `eigenvectorBasis` 是 noncomputable choice；本文件不提供其随矩阵参数的可测性。需要 R09 的独立证明 |
| 连续函数演算的参数连续性 | [ContinuousFunctionalCalculus/Continuity.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Continuity.lean)：`continuousOn_cfc` 等 | 可用于有限 Gram 谱截断的可测性路线；不直接给出一般酉算子的 Borel 谱测度 |

本次实际读到的 [InnerProductSpace/Spectrum.lean](https://github.com/leanprover-community/mathlib4/blob/871701f332a5026610d2548b3c615e97cc427c7e/Mathlib/Analysis/InnerProductSpace/Spectrum.lean)主要处理有限维及 compact 自伴算子，文件仍将一般 bounded self-adjoint spectral theory 列入 TODO。不能把该文件名当作 D01–D03 已被覆盖的证据。

## 最关键分析步骤的独立量词审查

以下 clip、槽测试和 Gram 投影采用正文复实有限展开后的实值记号；一般 Bessel 不等式仍允许复系数。若直接在复矩阵中实现谱投影，下文的转置应写成共轭转置。

### 1. Selected-law 的正确强度及错误加强的反例

需要证明的是：存在同一严格递增子列 \(l_j\) 与概率测度 \(\lambda\)，使得对**每一组**有界可测单槽函数 \((G_i)_{i\in I}\)，

\[
\int\prod_iG_i(y_i)\,d\lambda
=\lim_{j\to\infty}\int\prod_iG_i(y_i)\,d\lambda_{l_j}.
\]

`∃ subsequence, ∀ product tests` 是必需的量词顺序，因为 \(K_\alpha G_\alpha\) 和最终 \(g\) 会在知道 \(\lambda\) 后才定义。正文通过弱极限加一槽边缘收敛获得这个强度，不是对每个测试重选子列。

证明应明确构造有限测度

\[
d\eta_l(y,t)=\frac{\mathbf1_{[0,L_l(x_0(y))]}(t)}{L_l(x_0(y))}
\,dm_Y(y)\,dt,
\qquad \lambda_l=((S^{it}y)_{i\in I})_*\eta_l.
\]

它是概率测度。嵌入紧空间取得弱子列极限后，由已知一槽边缘得到极限仍支持于 \(Y^I\)。对归一化 \(|G_i|\le1\)，取连续近似并 clip 至 \([-1,1]\)，从而

\[
\left|\prod_iG_i-\prod_iH_i\right|\le\sum_i|G_i-H_i|.
\]

误差的有限测度边缘积分收敛，由此得到所有可测槽乘积测试沿同一子列收敛。仅有 `exists_boundedContinuous_integral_sub_le` 而无统一 sup 界，还不足以按这个估计直接完成证明。

**不能加强成任意联合可测测试的收敛。** 反例：在圆周上令

\[
\lambda_n=\mathcal L(U,U+1/(n+2)\bmod1),\qquad U\sim\mathrm{Haar}.
\]

两边缘恒为 Haar，\(\lambda_n\) 弱收敛到对角测度，且有界可测槽乘积测试收敛；但对角集合的指示函数积分在每个 \(\lambda_n\) 下为 0，在极限下为 1。故任意 joint-test 的 setwise 版本是错误命题。

当前正文在 `copy` 和极值平方前先把参数权取为单槽函数的乘积，`identity` 也是相应槽乘积测试，没有使用该错误加强。Lean 应将这个限制写在接口中，不能省略。

### 2. 条件 Bessel、秩界及共同零集

`cb` 必须是

\[
\exists C<\infty\quad\forall^{\nu\text{-a.e.}}z\quad
\forall c\in\mathbb C^{(\mathbb Z)},\qquad
\int\left|\sum_nc_nu(T^{an}x)\right|^2\,d\mu_z
\le C\sum_n|c_n|^2.
\]

它不是每条纤维各有一个无统一控制的 \(C(z)\)，也不能只写成每个 \(c\) 分别成立 a.e. 后未经证明就让 \(c\) 随纤维变化。可先对可数个有限支撑有理系数建立共同零集，再利用有限二次型的连续性扩张到所有系数。所有整数平移和所有自然长度也只需可数交。

`test` 中的 \(R_m=m^{o(1)}\) 是**确定性**秩上界序列，即

\[
\forall m,\quad\operatorname{rank}_{\mu_z}(F_{m,0},\ldots,F_{m,m-1})\le R_m
\text{ for a.e. }z,
\quad\frac{\log(1+R_m)}{\log m}\to0.
\]

不能将它弱化为每条纤维各有任意收敛速率的次幂秩。建议将纤维秩直接定义为有限 Gram 矩阵的 rank，避免先建设抽象可测 Hilbert 束；涉及 \(\mu_z\) 的函数可始终保留为公共底空间 \(X\) 上的代表元。

测试族还必须在所有 \(m,n\) 上有同一个 \(L^\infty\) 上界。极限次序须保留为：先固定条件 Bessel 近似向量而令 \(m\to\infty\)，再令近似误差趋零；差分窗口先固定 \(H\) 令 \(m\to\infty\)，再令 \(H\to\infty\)；低秩截除先固定 \(\delta\) 令 \(m\to\infty\)，再令 \(\delta\downarrow0\)。不能在缺少统一估计时将这些参数一次性随 \(m\) 改变。

差分平方中，各个 \(l,l'\) 必须使用同一个条件样本 \(y_j\)。否则
\(K_j((G_j\circ R_j^{c_jl})(G_j\circ R_j^{c_jl'}))\)
会错误变成两个条件期望的乘积，归纳与 RWM 的接口即失效。当前正文保留了共享样本。

### 3. 可测 Gram 投影与可行的无特征向量路线

“每个矩阵有一个正交特征基”不推出“随参数可测地选基”。对于连续矩阵族 \(A(t)=tI_2\)，可任意用一个非可测集合的指示函数选择旋转后的特征基，得到非可测选择。因此不能把 Mathlib 的 `noncomputable eigenvectorBasis` 自动当成可测函数。

正文的确定性重特征值/Gram–Schmidt 规则可以证明可测，但需要实际补齐排序特征值的可测性、重数分层、特征空间投影及有限首非零选择。另一条更适合 Lean 的路线如下，数学上已复算，但尚未编译成证明：

固定 \(m,r\ge1\)，令 \(\Gamma(z)\) 为 \((u_n)_{n<m}\) 的 Gram 矩阵，\(\tau=m/r\)。定义

\[
B(z)=\mathbf1_{(\tau,\infty)}(\Gamma(z)),\qquad
v_n=\sum_{j<m}B_{jn}(\pi x)u_j(x).
\]

用连续函数 \(c_k(t)=\min(1,k\max(t-\tau,0))\) 的矩阵函数演算。对每个固定矩阵，有限谱分解给 \(c_k(\Gamma)\to B\)；而每个 \(c_k(\Gamma(z))\) 可由连续函数演算证明可测。因此 \(B\) 可测，无须选择可测特征向量。

由 PSD 和 \(\operatorname{tr}\Gamma\le m\)，超过 \(\tau\) 的特征值个数小于或等于 \(r\)。又有

\[
B^2=B=B^{\mathsf T},\qquad B\Gamma=\Gamma B,
\quad \|(I-B)\Gamma(I-B)\|_{\rm op}\le m/r.
\]

所以 \((v_n)\) 的纤维秩至多 \(r\)，并且 \(u_n-v_n\perp v_n\)。这给出所需投影能量恒等式、\(\|v_n\|_2\le\|u_n\|_2\) 以及残差 Gram 界，足以替代正文选择“前 \(r\) 个特征向量”的实现。R06 中对有限 \((v_n)\) 的可测 Gram–Schmidt 仍须证明，但只涉及条件积分、有限选择和除以正范数。

### 4. 低秩近似真正需要的次数估计

必须证明对固定 \(0<\delta<1\)、\(r\ge1\)，存在实多项式 \(p\) 满足

\[
\deg p\le C_\delta\sqrt r,\qquad
\sup_{|t|\le\sqrt r/\delta}|p(t)-\operatorname{clip}_{[-\delta^{-1},\delta^{-1}]}(t)|\le\delta.
\]

普通 Stone–Weierstrass 只给存在性，不控制次数。直接使用一般 Bernstein 逼近的平方根误差可能需要次数 \(O_\delta(r)\)，将造成 \(\log R'_m\) 达到 \((\log m)^{3/2}\log\log m\)，不再是 \(o(\log m)\)。因此不能用这个较弱接口替代正文的定量估计。

可严格实现正文的余弦级数路线：对 \(\varphi(A\cos\theta)\) 按有限个 clip 断点分段积分两次，得到系数 \(O(A/k^2)\)，再对尾和估计并以 Chebyshev 多项式改写。这样可以避免先建设通用 BV Fourier 理论，但仍须提供实在的定量证明。

### 5. 选长密度与积分速率

对 \(E=\{L_l(x_0)=c2^k\}\)，应一次在完整联合空间上取

\[
\rho_E(P,\mathbf x)
=\frac{d\,(P,\mathbf x)_*(\mathbf1_E m_Y)}{d\,(P,\mathbf x)_*m_Y},
\]

或取 \(E(\mathbf1_E\mid P,\mathbf x)\) 的联合可测因子版本。由子测度不超过全测度得到 \(0\le\rho_E\le1\)，再分解到 a.e. \(P\) 的纤维。不能逐个 \(P\) 任取 RN 导数后直接假设其联合可测。

`initial` 的单输出条件独立给

\[
\int\rho_E\,d\kappa_P=p_E(P),\qquad
(\operatorname{pr}_\gamma)_*(\rho_E\kappa_P)=p_E(P)\mu_{z_\gamma}.
\]

选长投影项因此使用

\[
\int_E B_{m(E)}(\pi x_\gamma)\,dm_Y
\le C_Ym_Y(E)\int B_{m(E)}\,d\nu.
\]

这里 \(E\) 只依赖 \(x_0\)，且只调用 \((x_0,x_\gamma)\) 的密度界，未假定整个输出列表与选择器独立。对所有长度事件求和后是积分尾上确界趋零，不是 \(B_m(z)\) 的逐纤维一致收敛。

残差的 \(\sqrt{p_E/r_m}\) 来自 \(\|\rho_E\|_2^2\le p_E\)，然后先用有限部分和 Cauchy–Schwarz，再通过单调极限处理可数事件。它与 \(r_{\lfloor c2^k/h\rfloor}\gg_h k^{3/2}\) 一起给出可求和尾部。当前数学链没有把积分收敛非法提升为点态或一致收敛。

## 验证门槛与建议的实现次序

两个真实目标和共同 a.e. 归约现已固定；接下来可实现可单独检查的 S06、R09、R10 的张量积分桥、R06/R07 与 O03/O04。它们不是全部核心证明，但能及早验证最容易在量词、可测性或次幂秩上被误译的部分。C01 已由核验过的 TwoCommuting 接入；仍必须建设或导入可核验的 B09、B11、C06、D01–D03。没有这些外部输入的真实证明，完整主定理不会因基础模块数量增加而完成。

可以在开发中写有明确假设的中间条件性定理以检查接口，但最终合格证书必须满足：

1. 存在实际 `mainTheorem : FullPointwiseStatement X` 以及 `weakMixingLimit : WeakMixingLimitStatement X`，对任意 `X` 和其可测结构成立；检查**完整展开类型，包括所有隐式与 instance 参数**，不得新增 standardness、ergodicity、`AnalyticInputs`、`Fact` 形式的未证明前提。现有 `checks/FullCertificate.lean` 同时要求这两个真实目标，二者缺一即不通过。
2. `FullPointwiseStatement` 的定义保持本报告核对的真实量词，不能在最后改成有限模型、子列结论或关于证明见证的抽象命题。
3. 打印实际 `mainTheorem` 和 `weakMixingLimit` 的传递公理依赖；没有 `sorryAx`、自定义分析公理或导入未证明目标的常量。仅打印已完成辅助引理和两输入定理的公理列表不满足任意阶主定理的要求。
4. 所有外部 proof dependency 固定提交与工具链，并实际 clean build；新工程已编译的 v4.35.0、仅供接口调查的 v4.37.0-rc2 源码，以及旧 v4.24.0 结果须分开记载。
5. 当前用户要求的完整验证包括上述两个目标；若开发中只完成某个断言，应明确局部范围，并继续保持完整证书 blocked，不能据此启动公开发布。
6. 保留源码、目标定义 hash、依赖锁、实际命令、退出码、编译日志与公理输出。定义文件通过编译、人工审查通过、数值或有限模型测试均不能替代这些证据。

**本轮最终判定：完整形式化尚未完成，两个主目标对应的 theorem 均缺失，完整证书已实际执行并返回 blocked。当前可复用的实际内核验证内容包括带符号群律与保测、共同 a.e. 代表元归约、真实的两输入点态输入及单输入推论、有限 PSD/trace 比较和四个末端组合引理；这远未覆盖完整分析证明。67 节点清单中的重大外部理论和本稿核心条件分析仍须提供真正证明，不能改列为可接受公理。未发现新的正文反例；已给出错误形式化加强的明确反例或失败原因。全部发布继续暂停，直到两个真实目标及其完整依赖闭包满足上述验证门槛。**

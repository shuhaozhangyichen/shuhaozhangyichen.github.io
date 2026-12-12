# 完整目标的依赖审查

本表来自已通过的 `checks/verification_status.json`，不是计划使用的依赖。
最终验收状态为 `complete_relative_to_published_inputs`，两个目标均无额外数学前提。
作者：Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao, and Shuhao Zhang。

Lean 内核检查本工程的证明项；以下已发表输入仍为明确登记的外部数学公理。
每项原文位置、特化方式及 SHA-256 声明指纹见 `EXTERNAL_INPUTS.json`。

| 登记号 | 主定理 | 弱混合公式 | 已发表来源 |
|---|---|---|---|
| `HA2000` | 是 | 是 | Idris Assani, Multiple return times theorems for weakly mixing systems, Ann. Inst. H. Poincare Probab. Statist. 36(2) (2000), 153–165. |
| `J1912` | 是 | 是 | Dunham Jackson, On Approximation by Trigonometric Sums and Polynomials, Trans. Amer. Math. Soc. 13(4) (1912), 491–515. |
| `V1963` | 是 | 是 | V. S. Varadarajan, Groups of Automorphisms of Borel Spaces, Trans. Amer. Math. Soc. 109 (1963), 191–220. |
| `B1987` | 否 | 是 | Vitaly Bergelson, Weakly mixing PET, Ergodic Theory and Dynamical Systems 7(3) (1987), 337–349. DOI:10.1017/S0143385700004090. |
| `P2017-CYCLIC` | 是 | 是 | Friedrich Philipp, Bessel orbits of normal operators, J. Math. Anal. Appl. 448 (2017), 767–785. |
| `P2017-BESSEL` | 是 | 是 | Friedrich Philipp, Bessel orbits of normal operators, J. Math. Anal. Appl. 448 (2017), 767–785. |
| `FZ2023` | 是 | 是 | Asgar Jamneshan, An uncountable Furstenberg–Zimmer structure theory, Ergodic Theory Dynam. Systems 43 (2023), 2404–2436. DOI:10.1017/etds.2022.43. With Corrigendum, Ergodic Theory Dynam. Systems 46(1) (2026), 211–217, DOI:10.1017/etds.2025.10214 (online 2025-09-09). |
| `DS2018` | 是 | 是 | Sebastián Donoso and Wenbo Sun, Pointwise convergence of some multiple ergodic averages, Advances in Mathematics 330 (2018), 946–996. DOI:10.1016/j.aim.2018.03.022. |
| `K2018` | 是 | 是 | Yuri Kifer, Ergodic theorems for nonconventional arrays and an extension of the Szemeredi theorem, Discrete and Continuous Dynamical Systems 38(6) (2018), 2687–2716. DOI:10.3934/dcds.2018113. |
| `KKLR2023-FINITE` | 是 | 是 | Adam Kanigowski, Joanna Kułaga-Przymus, Mariusz Lemańczyk, Thierry de la Rue, On arithmetic functions orthogonal to deterministic sequences, Advances in Mathematics 428 (2023), 109138. DOI:10.1016/j.aim.2023.109138. |
| `KKLR2023-BINARY` | 是 | 是 | Adam Kanigowski, Joanna Kułaga-Przymus, Mariusz Lemańczyk, Thierry de la Rue, On arithmetic functions orthogonal to deterministic sequences, Advances in Mathematics 428 (2023), 109138. DOI:10.1016/j.aim.2023.109138. |
| `F2004-MINIMAL` | 是 | 是 | Nikos Frantzikinakis, The structure of strongly stationary systems, Journal d’Analyse Mathématique 93 (2004), 359–388. DOI:10.1007/BF02789313. |
| `KKLR2023-OBSERVATIONS` | 是 | 是 | Adam Kanigowski, Joanna Kułaga-Przymus, Mariusz Lemańczyk, Thierry de la Rue, On arithmetic functions orthogonal to deterministic sequences, Advances in Mathematics 428 (2023), 109138. DOI:10.1016/j.aim.2023.109138. |

主定理使用 12 项，弱混合公式使用 13 项。两者其余
逻辑公理仅为 `propext`、`Classical.choice` 和 `Quot.sound`。
`pointwise_convergence_two_commuting` 通过固定版本的上游 Lean 证明导入，
不作为外部公理登记；也纳入统一的 1993 项依赖检查。

原精确目标文件、源码哈希与所有命令的退出码均记录在完整验收报告。
公理审计的 unexpected-axioms 字段为空。源码禁用项扫描与公开声明覆盖检查通过。

两个最新 distal 因子输入的数学范围已另行检查，详见
`checks/DISTAL_DISJOINTNESS_SOURCE_REVIEW.md`；其非遍历 joining 闭包范围见
`checks/DISTAL_CLOSURE_SOURCE_REVIEW.md`。原文位置准确标明作者版本与期刊版本的区别。

本文所需的条件平方、Bessel 桥、输出复制、真实系统 admissibility、证人升级及
极端反证均是证明，不在此公理表中。新系统构造的四项原系统律及参数 distality
都有对应的实际证明，最终定理不携带这些结论作为未填前提。

# 已发表输入的依赖核对

本表按[验收结果](../checks/verification_status.json)中三个声明的传递公理清单生成。每一行对应一个登记声明，同一文献可能提供多个声明。出处、采用的特化及声明指纹见[外部输入登记表](../EXTERNAL_INPUTS.json)。

| 登记号 | 定理 1.1 收敛 | 公式 (1.2) | 公式 (1.3) 含因子选取 | 已发表来源 |
|---|---|---|---|---|
| `HA2000` | 是 | 是 | 是 | Idris Assani, Multiple return times theorems for weakly mixing systems, Ann. Inst. H. Poincare Probab. Statist. 36(2) (2000), 153–165. |
| `J1912` | 否 | 否 | 否 | Dunham Jackson, On Approximation by Trigonometric Sums and Polynomials, Trans. Amer. Math. Soc. 13(4) (1912), 491–515. |
| `V1963` | 是 | 否 | 否 | V. S. Varadarajan, Groups of Automorphisms of Borel Spaces, Trans. Amer. Math. Soc. 109 (1963), 191–220. |
| `B1987` | 否 | 否 | 否 | Vitaly Bergelson, Weakly mixing PET, Ergodic Theory and Dynamical Systems 7(3) (1987), 337–349. DOI:10.1017/S0143385700004090. |
| `P2017-CYCLIC` | 是 | 是 | 是 | Friedrich Philipp, Bessel orbits of normal operators, J. Math. Anal. Appl. 448 (2017), 767–785. |
| `P2017-BESSEL` | 是 | 是 | 是 | Friedrich Philipp, Bessel orbits of normal operators, J. Math. Anal. Appl. 448 (2017), 767–785. |
| `FZ2023` | 是 | 是 | 是 | Asgar Jamneshan, An uncountable Furstenberg–Zimmer structure theory, Ergodic Theory Dynam. Systems 43 (2023), 2404–2436. DOI:10.1017/etds.2022.43. With Corrigendum, Ergodic Theory Dynam. Systems 46(1) (2026), 211–217, DOI:10.1017/etds.2025.10214 (online 2025-09-09). |
| `DS2018` | 是 | 否 | 否 | Sebastián Donoso and Wenbo Sun, Pointwise convergence of some multiple ergodic averages, Advances in Mathematics 330 (2018), 946–996. DOI:10.1016/j.aim.2018.03.022. |
| `K2018` | 是 | 是 | 是 | Yuri Kifer, Ergodic theorems for nonconventional arrays and an extension of the Szemeredi theorem, Discrete and Continuous Dynamical Systems 38(6) (2018), 2687–2716. DOI:10.3934/dcds.2018113. |
| `KKLR2023-FINITE` | 是 | 是 | 是 | Adam Kanigowski, Joanna Kułaga-Przymus, Mariusz Lemańczyk, Thierry de la Rue, On arithmetic functions orthogonal to deterministic sequences, Advances in Mathematics 428 (2023), 109138. DOI:10.1016/j.aim.2023.109138. |
| `KKLR2023-BINARY` | 是 | 是 | 是 | Adam Kanigowski, Joanna Kułaga-Przymus, Mariusz Lemańczyk, Thierry de la Rue, On arithmetic functions orthogonal to deterministic sequences, Advances in Mathematics 428 (2023), 109138. DOI:10.1016/j.aim.2023.109138. |
| `F2004-MINIMAL` | 是 | 是 | 是 | Nikos Frantzikinakis, The structure of strongly stationary systems, Journal d’Analyse Mathématique 93 (2004), 359–388. DOI:10.1007/BF02789313. |
| `KKLR2023-OBSERVATIONS` | 是 | 是 | 是 | Adam Kanigowski, Joanna Kułaga-Przymus, Mariusz Lemańczyk, Thierry de la Rue, On arithmetic functions orthogonal to deterministic sequences, Advances in Mathematics 428 (2023), 109138. DOI:10.1016/j.aim.2023.109138. |

收敛结论使用 11 项，弱混合极限和公式 (1.3) 各使用 9 项。Jackson 和 Bergelson 的结果仍供独立的辅助引理使用。[证明项检查](../checks/proof_route.log)和[最终公理清单](../checks/full_certificate.log)分别核对实际引用和公理依赖。

其余逻辑公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。两个交换变换的点态收敛定理通过固定版本的上游 Lean 证明导入，也纳入 2,086 项依赖检查。外部输入本身的证明未在本工程内重建。

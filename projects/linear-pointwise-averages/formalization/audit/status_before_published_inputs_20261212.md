# 旧版集成检查（当前范围以 STATUS.zh-CN.md 为准）

# 形式化验证状态与交接：2026 年 12 月 12 日

作者按姓氏字母排序：**Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao, and Shuhao Zhang（郭卓文、胡宗锐、万仁辉、肖荣忠、张书豪）**。

**当前结论：可复现的 Lean 开发环境已经搭建，已有部分证明通过核验；整篇任意阶主定理的形式化验证尚未完成。完整证书检查为 `blocked`。没有向 GitHub 写入、没有更新线上个人主页，也没有提交预印本。**

## 实际检查结果

| 检查 | 实测结果 | 能证明的范围 |
|---|---|---|
| Lean 编译器 | 4.35.0，官方安装包校验通过 | 工具链版本确定 |
| 项目构建 | `lake build` 退出码 0，9065 jobs 完成 | 当前已实现的模块及导入证明能编译 |
| 入口公理检查 | 19 个入口全部检查通过 | 所列入口只依赖 `propext`、`Classical.choice`、`Quot.sound` |
| 完整主证书 | Lean 退出码 1 | `mainTheorem` 与 `weakMixingLimit` 尚未实现 |
| 整体验收脚本 | 退出码 2，`status: blocked` | 当前不能宣称完整形式化验证通过 |

`FullCertificate.lean` 同时要求两个真实主声明具有与论文对应的完整类型。检查中的四条报错分别来自这两个声明在类型检查和 `#print axioms` 中缺失。没有通过删去目标、补入公理或将核心证明写成假设来使检查变绿。

## 已写入 Lean 的完整目标

第一个目标是：对任意概率空间、任意可逆双可测保测变换 T、任意有限整数斜率组和本质有界复函数组，

\[
\forall^{\mu\text{-a.e.}}x\;\exists L\in\mathbb C,\qquad
\lim_{N\to\infty}\frac1N\sum_{n=1}^{N}\prod_{j=1}^{d}f_j(T^{a_jn}x)=L.
\]

这里量词保留任意有限 d、全部整数斜率、任意概率空间和沿全体正整数的极限；异常零集可以依赖固定的函数及斜率。第二个目标在 T 弱混合且各斜率非零互异时，要求极限等于

\[
\prod_{j=1}^{d}\int_X f_j\,d\mu.
\]

弱混合用平方系统的遍历性定义。两个目标目前是命题定义，不是已获证明的定理。准确源文件为 `LinearPointwiseFull/MainStatement.lean`。

## 本轮已经机器核验的实质内容

- 带符号整数迭代确实保持测度，与置换群中的整数幂一致，并满足加法、交换及再次迭代的等式。
- 有限函数在几乎处处意义下相等时，存在同时容纳所有整数平移的共同全测集；所有平均长度在这个全测集上逐项相等。因此结论对 L∞ 代表元的选择不变。
- 固定版本的已有双交换点态定理完整源码已本地构建并核对公理；已证明把它转成同一 T 的任意带符号幂、从 1 到 N 求和的双输入版本，以及单输入推论。这些是既有结果的精确接入，不能归为新的任意阶结论。
- 真实复正半定矩阵的 trace 估计已经证明。特别是对 m,r>0，

\[
B\succeq0,\quad\frac mr I-A\succeq0,\quad
\operatorname{Re}\operatorname{tr}B\le m
\quad\Longrightarrow\quad
\frac{\operatorname{Re}\operatorname{tr}(AB)}{m^2}\le\frac1r.
\]

  证明使用正半定分解与 trace 循环性，未假设该不等式本身。这里仍不包含纤维矩阵的可测构造。
- 此前的四个极值组合引理已迁移并核验。最后一个引理中的分析增广 `upgrade` 仍是显式假设，不计作已证明的条件分析构造。

## 仍需完成的证明链

独立依赖审查列出了 67 个节点。未完成内容包括一般遍历分解、Furstenberg–Zimmer 结构、相对不交、Host 单函数谱 joining 输入、Donoso–Sun 任意阶 distal 点态输入，以及本文的条件谱估计、重复观测、可测谱投影、带次数控制的多项式截断、selected-law、输出条件乘积和最后的分析增广。还有将这些内容连接到两条完整目标的归约。

这些缺项不是多跑一次编译就能消除的检查问题。每个实际使用的定理都需要有可导入的证明或在工程中给出证明。本文的数学审查暂未发现可反驳正文的新反例；这不能替代尚缺的 Lean 证明。

依赖报告尤其保留了四项不能弱化的要求：

1. 条件 Bessel 常数必须统一，并在同一个全测集合上对所有有限系数成立。
2. selected-law 的收敛接口只覆盖所证明的可测槽乘积测试，不能扩大到所有联合可测测试。
3. 逐个矩阵存在特征基不等于该特征基随参数可测。
4. 截断多项式必须保留所需的次数界，定性逼近不足以保证次幂秩控制。

## 可复现项目

工程采用 Lean 4.35.0。依赖固定为：

- mathlib：`56a005855ea17e0b0958f73ec801ae140b0a1679`。
- lean-twocommuting：`2c01a4079a79bf59dd7c32906d2544c63aef011e`。

在安装好 `lean-toolchain` 指定的版本后，从工程根目录运行：

```sh
lake exe cache get
python3 tools/verify_full.py
```

现阶段复跑应得到 `blocked`。工程内保留真实源码、依赖锁文件、构建与公理日志、精确目标检查和完整依赖审查。压缩包不包含可重新取得的工具链、Mathlib 编译缓存或临时安装文件。

已有双交换定理的作者是 Floris van Doorn、Polona Durcik、Joris Roos、Lenka Slavikova、Christoph Thiele；[固定版本的定理入口](https://github.com/roos-j/lean-twocommuting/blob/2c01a4079a79bf59dd7c32906d2544c63aef011e/TwoCommuting/Theorems.lean) 保留来源与许可。当前工程不把该定理的核验扩大解释为本稿任意阶主定理的核验。

主目标源文件 SHA-256：`9e624c4ac0eb937e1a4377a2311aa5a36068d75123b621a89c3c61d9a767d06b`。

# Formalization status

Updated: 12 December 2026.

**The formalization is incomplete.** Working source may be uploaded to this
repository. No completed-formalization announcement, verified release or complete
badge will be made before the exact full certificate succeeds.

## Actual integrated checks

The current checked snapshot has **73 Lean source files and 875 explicitly
audited declarations**. The auxiliary build and dependency audit both succeeded;
`formalization/checks/auxiliary_status.json` reports `verified_auxiliary_only`
and no unexpected axioms. Its source hashes identify exactly what was checked.
These counts are not a percentage of completion of the manuscript.

The complete-target check was also actually run. It returned **exit code 2,
status `blocked`**: `LinearPointwiseFull.mainTheorem` and
`LinearPointwiseFull.weakMixingLimit` are still missing. Their exact target
statements and the full-certificate gate have not been weakened.

## Newly checked proof chain

The repeated-observation rank-test induction now covers arbitrary finite
families of distinct nonzero signed slopes, with at least one centered input,
under actual conditional Bessel and relative-mixing hypotheses. Its conclusion
has no remaining induction hypothesis. Shared-sample differencing, exact
changes of variables, rank multiplication and the correlation-limit estimate
have actual Lean proofs.

Measurable Gram–Schmidt representatives, their fibrewise L² identification,
the frame-energy estimate, bounded polynomial clipping with L¹ error at most
3δ, and the actual masked-polynomial span-rank estimate are proved. Their
composition into the full low-rank projection statement is still in progress.

Actual selected measures now yield a common subsequence for all bounded
measurable slot-product tests, correct marginals and real-flow invariance.
The real-time one- and two-function averages and the two-slot invariant
conditional-expectation formula are proved. An actual finite and limiting
selected-measure row/column square identity is also proved.

The cyclic spectral model is used to construct the singular/ac split,
Radon–Nikodym truncations and ordinary Bessel approximants. The conditional
spectral estimate on an ergodic component is proved with actual kernel and
marginal hypotheses. Assembly from the original relatively weakly mixing
systems and the complete filled-square argument remain to be completed.

## Published inputs

Six accurately stated published results are registered in
`formalization/EXTERNAL_INPUTS.json`: HA2000 (Host–Assani), J1912 (Jackson),
V1963 (Varadarajan), B1987 (Bergelson L² weak-mixing limit), P2017-CYCLIC and
P2017-BESSEL (Philipp). These are explicit mathematical axioms whose own
proofs are not yet checked by this development. The new arguments of the
manuscript must have actual Lean proofs. No pointwise main theorem is an axiom.

## Remaining main proof chain

The remaining work includes the precise published structural interfaces,
component assembly for the full conditional square, the complete low-rank
projection composition, the conditional output-product proposition with its
actual selected-event densities, the admissible extension and analytic witness
upgrade, and composition into the two original full targets.

GitHub Actions has separate auxiliary and full-certificate jobs. An auxiliary
success does not imply a full-certificate success. Current complete-target
failure is expected until both target proofs exist.

## Reproduce

From `formalization/`, use the pinned Lean 4.35.0 toolchain and committed
`lake-manifest.json`:

```sh
lake exe cache get
python3 tools/verify_auxiliary.py
python3 tools/verify_full.py
```

The last command currently exits 2. Its `--foundational` mode additionally
rejects the registered external mathematical axioms.

## 中文说明

当前只保存“进行中”的形式化工作代码，不宣称整篇已验证。统一构建与
875 个声明的依赖检查已通过，但完整主定理与弱混合极限公式仍未完成。
完整验收通过后才发布完成声明。详细中文范围见
[当前检查点](formalization/STATUS.zh-CN.md)。

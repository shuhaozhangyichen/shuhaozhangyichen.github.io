# Formalization status

[Paper](https://shuhaozhangyichen.github.io/papers/linear-pointwise-averages.pdf) · [English guide](formalization/README.md) · [中文说明](formalization/README.zh-CN.md) · [Verification report](formalization/checks/verification_status.json)

**Lean 4.35.0 checked the convergence assertion in Theorem 1.1 and the weak-mixing limit (1.2) for invertible transformations and essentially bounded functions.** The recorded result is *complete_relative_to_published_inputs*. Published statements are explicit axioms in these proofs.

The general $L^{p_i}$ extension and the noninvertible case are outside the checked statements. Both proofs now apply the separately checked characteristic factor formula (1.3) of Theorem 1.2.

## Exact targets

The proofs are in [MainTheorem.lean](formalization/LinearPointwiseFull/MainTheorem.lean) and [DistalCharacteristic.lean](formalization/LinearPointwiseFull/DistalCharacteristic.lean).

| Declaration | Exact type |
|---|---|
| `LinearPointwiseFull.mainTheorem` | `FullPointwiseStatement X`, for every measurable space `X` |
| `LinearPointwiseFull.weakMixingLimit` | `WeakMixingLimitStatement X`, for every measurable space `X` |
| `LinearPointwiseFull.distalCharacteristicFactor` | Formula (1.3) for one factor chosen simultaneously for all tuples of distinct nonzero powers and complex essentially bounded inputs on an ergodic standard Borel system |
| `LinearPointwiseFull.distalFactor_maximal` | Every real square-integrable function on any distal factor is measurable modulo null sets on the chosen factor |

The two original definitions in [`MainStatement.lean`](formalization/LinearPointwiseFull/MainStatement.lean) retain their original locked fingerprint. They use the actual multiple averages along all positive integer lengths. The main statement concerns arbitrary finite integer powers of one invertible probability-preserving transformation and complex essentially bounded inputs. The weak-mixing statement identifies the limit with the product of integrals for distinct nonzero powers.

[FullCertificate.lean](formalization/checks/FullCertificate.lean) checks the exact types and prints the transitive axiom lists. [ProofRoute.lean](formalization/checks/ProofRoute.lean) checks references in compiled proof bodies. The [auxiliary report](formalization/checks/auxiliary_status.json) covers a separate check of the modules and public declarations.

## Verification evidence

| Check | Recorded result |
|---|---|
| Source coverage | 240 modules plus one aggregate entry point, totaling 241 Lean source files |
| Named public declarations | 2085 |
| Transitive axiom checks | 2086, including the imported two-commuting theorem |
| Complete build, exact types and compiled proof references | Passed |
| Unregistered mathematical axioms | None |
| `sorry`, `admit`, `sorryAx`, `native_decide` | None in the checked source |
| Published inputs used by the main theorem | 11 |
| Published inputs used by the weak-mixing formula | 9 |
| Published inputs used by (1.3) with the choice of factor | 9 |

The [full acceptance report](formalization/checks/verification_status.json) records the source hashes, pinned dependencies, successful commands and final axiom lists. The [final certificate output](formalization/checks/full_certificate.log) displays the dependencies of each statement. The [whole-project report](formalization/checks/auxiliary_status.json) records build and declaration coverage.

## Published-input boundary

All external mathematical inputs are explicitly registered in [`EXTERNAL_INPUTS.json`](formalization/EXTERNAL_INPUTS.json), with their exact signatures, published sources, theorem locations and declaration fingerprints. The [compiled proof references](formalization/checks/proof_route.log) confirm that both results use (1.3), finite maxima, conditional sampling and the finite residue identity. The proofs retain finite-dimensional orthogonal projections in the Bessel estimate and a suspension flow for the selected laws. The earlier threshold projection estimate and Bergelson’s norm-limit theorem are no longer used by either final proof.

The remaining logical axioms are `propext`, `Classical.choice`, and `Quot.sound`. See the [dependency audit](formalization/audit/dependency_audit_20261212.md) and the [current proof mapping](MANUSCRIPT_MAPPING.md).

## Reproduce and inspect CI

With Lean **4.35.0** on `PATH`, retain `lake-manifest.json` and run the following from the repository root:

```sh
cd projects/linear-pointwise-averages/formalization
lake exe cache get
python3 tools/sync_auxiliary.py --check
python3 tools/verify_auxiliary.py
python3 tools/verify_full.py
```

The last command checks the complete relative certificate. Its optional `--foundational` mode additionally rejects all registered external mathematical axioms.

The [GitHub Actions workflow](https://github.com/shuhaozhangyichen/shuhaozhangyichen.github.io/actions/workflows/linear-pointwise-formalization.yml) reports the result for each tested commit, with separate auxiliary and full-certificate jobs. The reports linked above document the source files identified by their recorded hashes.

## 中文说明

Lean 已在明确登记的外部数学公理下验证定理 1.1 中可逆变换、有界函数的点态收敛，以及公式 (1.2) 的弱混合极限。一般 $L^{p_i}$ 输入和不可逆变换的推广尚未纳入验证。定理 1.2 的公式 (1.3) 已单独核验，用于上述两个结论。选长构造仍使用悬挂流。详见[证明入口和验证范围](formalization/README.zh-CN.md)及[核验结果](formalization/STATUS.zh-CN.md)。

# Formalization status

[Paper](https://shuhaozhangyichen.github.io/papers/linear-pointwise-averages.pdf) · [English guide](formalization/README.md) · [中文说明](formalization/README.zh-CN.md) · [Verification report](formalization/checks/verification_status.json)

**Lean 4.35.0 checked the convergence assertion in Theorem 1.1 and the weak-mixing limit (1.2) for invertible transformations and essentially bounded functions.** The recorded result is *complete_relative_to_published_inputs*. Published statements are explicit axioms in these proofs.

The general $L^{p_i}$ extension and the noninvertible case are outside the checked statements. The proof uses the centered reduction in Theorem 1.2. Both final checks concern Theorem 1.1.

## Exact targets

[`MainTheorem.lean`](formalization/LinearPointwiseFull/MainTheorem.lean) proves:

| Declaration | Exact type |
|---|---|
| `LinearPointwiseFull.mainTheorem` | `FullPointwiseStatement X`, for every measurable space `X` |
| `LinearPointwiseFull.weakMixingLimit` | `WeakMixingLimitStatement X`, for every measurable space `X` |

The definitions in [`MainStatement.lean`](formalization/LinearPointwiseFull/MainStatement.lean) retain their original locked fingerprint. They use the actual multiple averages along all positive integer lengths. The main statement concerns arbitrary finite integer powers of one invertible probability-preserving transformation and complex essentially bounded inputs. The weak-mixing statement identifies the limit with the product of integrals for distinct nonzero powers.

[FullCertificate.lean](formalization/checks/FullCertificate.lean#L11-L20) checks the exact types and prints both transitive axiom lists. The [auxiliary report](formalization/checks/auxiliary_status.json) covers a separate check of the modules and public declarations.

## Verification evidence

| Check | Recorded result |
|---|---|
| Source coverage | 228 modules plus one aggregate entry point, totaling 229 Lean source files |
| Named public declarations | 1992 |
| Transitive axiom checks | 1993, including the imported two-commuting theorem |
| Complete build and both exact targets | Passed |
| Unregistered mathematical axioms | None |
| `sorry`, `admit`, `sorryAx`, `native_decide` | None in the checked source |
| Published inputs used by the main theorem | 12 |
| Published inputs used by the weak-mixing formula | 13 |

The [full acceptance report](formalization/checks/verification_status.json) records the source hashes, pinned dependencies, successful commands and final axiom lists. The [final certificate output](formalization/checks/full_certificate.log) displays both target declarations' dependencies. The [whole-project report](formalization/checks/auxiliary_status.json) records build and declaration coverage; its auxiliary-only scope is supplemented by the separate full certificate.

## Published-input boundary

All external mathematical inputs are explicitly registered in [`EXTERNAL_INPUTS.json`](formalization/EXTERNAL_INPUTS.json), with their exact signatures, published sources, theorem locations and declaration fingerprints. Convergence uses 12 such inputs. Identification of the weak-mixing limit also uses Bergelson's L² theorem. These external proofs remain to be replaced by same-type Lean theorems in any future foundational formalization. The new argument leading to the two targets is already proved from them.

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

Lean 已在明确登记的外部数学公理下验证定理 1.1 中可逆变换、有界函数的点态收敛，以及公式 (1.2) 的弱混合极限。一般 $L^{p_i}$ 输入和不可逆变换的推广尚未纳入验证。定理 1.2 的中心化论证用于证明收敛。详见[证明入口和验证范围](formalization/README.zh-CN.md)及[核验结果](formalization/STATUS.zh-CN.md)。

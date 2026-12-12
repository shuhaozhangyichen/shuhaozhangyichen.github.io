# Formalization status

**Complete relative to the explicitly registered published inputs.** Both original target declarations have passed the recorded Lean kernel check and transitive axiom audit. The full acceptance command returned **exit code `0`**, with status `complete_relative_to_published_inputs`.

## Exact targets

[`MainTheorem.lean`](formalization/LinearPointwiseFull/MainTheorem.lean) proves:

| Declaration | Exact type |
|---|---|
| `LinearPointwiseFull.mainTheorem` | `FullPointwiseStatement X`, for every measurable space `X` |
| `LinearPointwiseFull.weakMixingLimit` | `WeakMixingLimitStatement X`, for every measurable space `X` |

The definitions in [`MainStatement.lean`](formalization/LinearPointwiseFull/MainStatement.lean) retain their original locked fingerprint. They use the actual multiple averages along all positive integer lengths. The main statement concerns arbitrary finite integer powers of one invertible probability-preserving transformation and complex essentially bounded inputs. The weak-mixing statement identifies the limit with the product of integrals for distinct nonzero powers.

The final declarations have no additional copy-law, Bessel, witness-existence or centered-convergence premise.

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

All external mathematical inputs are explicitly registered in [`EXTERNAL_INPUTS.json`](formalization/EXTERNAL_INPUTS.json), with their exact signatures, published sources, theorem locations and declaration fingerprints. The main theorem uses 12 such inputs; weak-mixing limit identification additionally uses Bergelson's L² theorem. These external proofs remain to be replaced by same-type Lean theorems in any future foundational formalization. The new argument leading to the two targets is already proved from them.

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

The [GitHub Actions workflow](https://github.com/shuhaozhangyichen/shuhaozhangyichen.github.io/actions/workflows/linear-pointwise-formalization.yml) reports the result for each tested commit, with separate auxiliary and full-certificate jobs. The records linked above establish the checked source snapshot; they do not substitute for the status of a particular GitHub-hosted run. Earlier scoped logs retain their historical results.

## 中文说明

完整主定理与弱混合极限公式，已经在明确登记的已发表外部输入下通过 Lean 验证和传递公理审计。本文新增论证已接通；已登记的经典外部结果本身仍作为公理，其证明尚未在本工程重建。当前完整验收状态为 `complete_relative_to_published_inputs`，退出码为 `0`。详见[中文说明](formalization/README.zh-CN.md)与[当前检查点](formalization/STATUS.zh-CN.md)。

# Pointwise convergence of linear multiple ergodic averages for one transformation

**Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao, and Shuhao Zhang**

**Lean verifies Theorem 1.1 for invertible transformations and essentially bounded inputs, including the weak-mixing limit (1.2), and the characteristic factor formula (1.3) of Theorem 1.2, relative to the registered published theorems.** The paper also proves the extension to the stated $L^{p_i}$ range and the noninvertible case for nonnegative powers. These extensions are outside the Lean targets.

[Read the PDF](../../papers/linear-pointwise-averages.pdf) · [TeX](../../papers/linear-pointwise-averages.tex) · [Lean verification](formalization/README.md) · [中文验证说明](formalization/README.zh-CN.md) · [Source](formalization/LinearPointwiseFull/) · [Axiom lists](formalization/checks/full_certificate.log)

## Verified statements

[MainStatement.lean](formalization/LinearPointwiseFull/MainStatement.lean#L75-L95) defines the two original targets of Theorem 1.1. Both proofs use the characteristic factor theorem below.

| Declaration | Conclusion |
|---|---|
| [mainTheorem](formalization/LinearPointwiseFull/MainTheorem.lean) | Almost-everywhere convergence along all positive integer lengths for any finite tuple of integer powers of one invertible probability-preserving transformation, with complex essentially bounded inputs. |
| [weakMixingLimit](formalization/LinearPointwiseFull/MainTheorem.lean) | Under weak mixing and distinct nonzero integer powers, the limit is the product of the integrals of the inputs. |
| [distalCharacteristicFactor](formalization/LinearPointwiseFull/DistalCharacteristic.lean) | On an ergodic standard Borel system a single distal factor works in (1.3) for all distinct nonzero powers and complex essentially bounded inputs. Maximality modulo null sets is checked separately. |

The main statement allows arbitrary measurable probability spaces, nonergodic systems, repeated or zero powers, negative powers, and the empty tuple. The exceptional null set may depend on the fixed powers and functions.

The [final check](formalization/checks/FullCertificate.lean) verifies the exact statements. The [compiled proof references](formalization/checks/proof_route.log) show how both conclusions use the finite maximum estimate, the sampling bound and the residue decomposition. The construction of selected laws still uses a suspension flow. See the [proof guide](MANUSCRIPT_MAPPING.md) for the differences from the paper.

## Certificate and scope

The checked source contains **240 modules plus one aggregate entry point (241 Lean source files)**, with **2085 named public declarations** and **2086 axiom-dependency checks**. The full build and audit passed. No `sorry`, `admit`, `sorryAx`, `native_decide`, or unregistered mathematical axiom was found.

The convergence proof uses **11 registered mathematical axioms**. The weak-mixing formula and the characteristic factor formula each use **9**. The [registry](formalization/EXTERNAL_INPUTS.json) records the exact statements, sources and fingerprints of the external inputs. Their proofs are outside this project.

The reproducible records are the [full acceptance report](formalization/checks/verification_status.json), [final target and axiom output](formalization/checks/full_certificate.log), and [whole-project build and audit](formalization/checks/auxiliary_status.json). The [proof mapping](MANUSCRIPT_MAPPING.md) explains the main modules and the differences between the discrete proof and the Lean argument.

## Reproduce

Use the pinned Lean **4.35.0** toolchain and retain the committed `lake-manifest.json`. From the repository root, run:

```sh
cd projects/linear-pointwise-averages/formalization
lake exe cache get
python3 tools/sync_auxiliary.py --check
python3 tools/verify_auxiliary.py
python3 tools/verify_full.py
```

The final command checks the exact target types, compiled proof references and transitive axioms. Its optional `--foundational` mode rejects the registered external mathematical axioms.

GitHub-hosted results for each commit are reported by the [Linear pointwise Lean checks workflow](https://github.com/shuhaozhangyichen/shuhaozhangyichen.github.io/actions/workflows/linear-pointwise-formalization.yml), which separates the whole-project auxiliary audit from the complete main-theorem certificate. The recorded results above describe the checked source snapshot. Consult the workflow for the outcome of an individual CI run.

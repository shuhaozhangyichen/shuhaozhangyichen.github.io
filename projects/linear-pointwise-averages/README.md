# Pointwise convergence of linear multiple ergodic averages for one transformation

**Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao, and Shuhao Zhang**

**Lean verifies Theorem 1.1 for invertible transformations and essentially bounded inputs, including the weak-mixing limit (1.2), relative to the registered published theorems.** The paper also proves the extension to the stated $L^{p_i}$ range and the noninvertible case for nonnegative powers. These extensions are outside the two Lean targets.

[Read the PDF](../../papers/linear-pointwise-averages.pdf) · [TeX](../../papers/linear-pointwise-averages.tex) · [Lean verification](formalization/README.md) · [中文验证说明](formalization/README.zh-CN.md) · [Source](formalization/LinearPointwiseFull/) · [Axiom lists](formalization/checks/full_certificate.log)

## Verified statements

[MainStatement.lean](formalization/LinearPointwiseFull/MainStatement.lean#L75-L95) defines both propositions. The links below open their proofs in [MainTheorem.lean](formalization/LinearPointwiseFull/MainTheorem.lean#L26-L34).

| Declaration | Conclusion |
|---|---|
| [mainTheorem](formalization/LinearPointwiseFull/MainTheorem.lean#L26-L29) | Almost-everywhere convergence along all positive integer lengths for any finite tuple of integer powers of one invertible probability-preserving transformation, with complex essentially bounded inputs. |
| [weakMixingLimit](formalization/LinearPointwiseFull/MainTheorem.lean#L33-L34) | Under weak mixing and distinct nonzero integer powers, the limit is the product of the integrals of the inputs. |

The main statement allows arbitrary measurable probability spaces, nonergodic systems, repeated or zero powers, negative powers, and the empty tuple. The exceptional null set may depend on the fixed powers and functions.

The proof uses the [centered case](formalization/LinearPointwiseFull/CenteredPointwise.lean#L23-L39) of the reduction in Theorem 1.2. The [final check](formalization/checks/FullCertificate.lean#L11-L20) tests the two conclusions in the table. See the [verification summary](FORMALIZATION_STATUS.md) for the scope of these checks.

## Certificate and scope

The checked source contains **228 modules plus one aggregate entry point: 229 Lean source files**, with **1992 named public declarations** and **1993 axiom-dependency checks**. The full build and audit passed. No `sorry`, `admit`, `sorryAx`, `native_decide`, or unregistered mathematical axiom was found.

The convergence proof uses **12 registered mathematical axioms**. The weak-mixing formula uses **13**, including Bergelson's published L² limit theorem. These external proofs are not reconstructed in this project. Their exact statements, sources, theorem locations and fingerprints are recorded in [`EXTERNAL_INPUTS.json`](formalization/EXTERNAL_INPUTS.json). The new argument connecting them to the two targets is proved in Lean.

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

The final command checks both exact target types and their transitive axioms. Its optional `--foundational` mode rejects the registered external mathematical axioms; the certificate described here is relative to those inputs.

GitHub-hosted results for each commit are reported by the [Linear pointwise Lean checks workflow](https://github.com/shuhaozhangyichen/shuhaozhangyichen.github.io/actions/workflows/linear-pointwise-formalization.yml), which separates the whole-project auxiliary audit from the complete main-theorem certificate. The recorded results above describe the checked source snapshot; consult the workflow for the outcome of an individual CI run.

# Pointwise convergence of linear multiple ergodic averages for one transformation

**Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao, and Shuhao Zhang**  

This directory contains the ongoing Lean formalization.

[Read the PDF](../../papers/linear-pointwise-averages.pdf) · [TeX](../../papers/linear-pointwise-averages.tex) ·
[Formalization status](FORMALIZATION_STATUS.md) ·
[Lean source](formalization/)

## Formalization status

**In progress. The full pointwise convergence theorem and the weak-mixing
limit formula have not yet been formally proved in this project.**

The working development contains proved auxiliary modules and earlier
compilation and axiom-audit logs. The latest saved integrated status is
`integration_pending`; those earlier checks do not certify the complete
manuscript. Current targets, missing proof steps, and reproducible commands
are documented in [FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md).

Accurately stated results from published papers may be admitted only as
explicitly registered external inputs. Their statements, sources, theorem
numbers, and uses are recorded in
[`formalization/EXTERNAL_INPUTS.json`](formalization/EXTERNAL_INPUTS.json).
This policy does not permit replacing the manuscript's new arguments with
axioms. The new arguments must be proved, and the final certificate must
prove the exact main targets.

## Automated checks

The `Linear pointwise Lean checks` workflow builds the pinned Lean sources
and audits their transitive axioms. Its auxiliary job and complete
main-theorem job report separately; the complete certificate remains
unproved. New implementations are reported as pending until the current
workflow logs show successful checking.

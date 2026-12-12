# Linear pointwise averages: Lean certificate

**Status: complete relative to the explicitly registered published inputs.**
Both exact target declarations have passed Lean's kernel and the full
transitive axiom audit. The acceptance command `python3 tools/verify_full.py`
returned exit code **0**, with status `complete_relative_to_published_inputs`.

This project accompanies the manuscript by **Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao, and Shuhao Zhang**. The declared scope of
the certificate is the two mathematical statements below. Results registered
in `EXTERNAL_INPUTS.json` remain explicit mathematical axioms; their proofs
have not been formalized in this project. The new proof leading to the two
targets is checked from these inputs and Lean's standard logical foundation.

## Exact statements proved

The proof entry point is [`MainTheorem.lean`](LinearPointwiseFull/MainTheorem.lean).
The original definitions in [`MainStatement.lean`](LinearPointwiseFull/MainStatement.lean)
retain their locked SHA-256 fingerprint.

| Declaration | Exact conclusion |
|---|---|
| `LinearPointwiseFull.mainTheorem` | `FullPointwiseStatement X`, for every measurable space `X` |
| `LinearPointwiseFull.weakMixingLimit` | `WeakMixingLimitStatement X`, for every measurable space `X` |

For any probability measure, invertible bimeasurable measure-preserving `T`,
finite integer tuple `a`, and complex essentially bounded inputs, the actual
averages

\[
\frac1N\sum_{n=1}^{N}\prod_{j=1}^{d}f_j(T^{a_jn}x)
\]

converge almost everywhere along all positive integers. The theorem includes
the empty tuple, repeated slopes, zero slopes and negative slopes. The null
set may depend on the fixed slopes and input functions. No standard Borel,
ergodicity or mixing assumption is added to this statement.

Under weak mixing, defined by ergodicity of the Cartesian square, and distinct
nonzero slopes, the pointwise limit is

\[
\prod_{j=1}^{d}\int f_j\,d\mu.
\]

The two proofs have no additional copy-law, Bessel, witness-existence,
conditional-independence or centered-convergence assumptions.

## Verification evidence

The current checked source contains **228 modules**, plus the aggregate
entry point, and **1992 named public declarations**. The unified audit
contains **1993 checks**, including the imported two-commuting theorem.

- [`checks/verification_status.json`](checks/verification_status.json): full
  target acceptance, source hashes, compiler/dependency pins and exact axioms.
- [`checks/full_certificate.log`](checks/full_certificate.log): successful
  exact-target checks and the transitive axioms of both final theorems.
- [`checks/auxiliary_status.json`](checks/auxiliary_status.json): whole-source
  build, public-declaration coverage and all 1993 axiom reports.
- [`checks/VerifiedModules.lean`](checks/VerifiedModules.lean): explicit audit
  commands, including all previously checked declarations.

The source scan found no `sorry`, `admit`, `sorryAx`, `native_decide` or
unregistered axiom. No unexpected axiom occurs in the audited declarations.
The main theorem uses **12** registered published inputs; weak-mixing limit
identification additionally uses Bergelson's published L2 limit theorem,
giving **13**. The remaining logical axioms are exactly `propext`,
`Classical.choice` and `Quot.sound`.

Checked at **2026-12-12T04:10:35.084097+00:00**. The authoritative completion result is the full
verification status above; older scoped checkpoints record their own earlier
stage of the development.

## Proved proof chain

| Part | Main modules |
|---|---|
| Arbitrary-space, complex-input and ergodic reductions | `OrbitFactor`, `BoundedRepresentatives`, `AverageAlgebra`, `RealReduction`, `ErgodicReduction` |
| Actual conditional square, spectral decomposition and Bessel approximation | `ActualFilledSquare`, `JoiningComponentMixture`, `RelativeJoiningSpectral`, `ConditionalSquareLemma`, `ComplementaryBesselFromSquare` |
| Repeated-observation rank estimates and measurable low-rank approximation | `RepeatedObservationRank`, `ConditionalGramSchmidt`, `ConditionalClipping`, `PolynomialRank`, `LowRankProjection` |
| Actual selected laws, full-parameter conditional laws and complete output copy law | `SelectedLaw`, `SelectedFullParameterLaws`, `SelectedCopyBessel`, `SelectedCopyTheorem` |
| Admissible extension and global extremal contradiction | `AnalyticWitnessExtension`, `AnalyticWitnessDistal`, `AnalyticWitnessLaws`, `AnalyticWitnessElimination` |
| Actual nonconvergence witness and centered pointwise conclusion | `InitialAnalyticWitnessPublished`, `GridWitnessReduction`, `CenteredPointwise` |
| Exact final statements | `CenteredPointwiseReduction`, `MainTheorem`, `WeakMixingIdentification` |

The extension uses the actual conditional distributions, finite pair-density
bounds and distal parameter law. Its two selected limits use a composition of
subsequences of one original length selector. The witness contradiction
constructs a new witness of unchanged support and one more output; it does
not assume the existence of this upgrade.

## Published inputs and reproducibility

[`EXTERNAL_INPUTS.json`](EXTERNAL_INPUTS.json) records all 13 exact signatures,
declaration fingerprints, published sources, theorem locations and
specializations. [`audit/dependency_audit_20261212.md`](audit/dependency_audit_20261212.md)
lists their actual use in the two final statements. The source reviews for
the nonergodic distal joining inputs are in
[`DISTAL_CLOSURE_SOURCE_REVIEW.md`](checks/DISTAL_CLOSURE_SOURCE_REVIEW.md) and
[`DISTAL_DISJOINTNESS_SOURCE_REVIEW.md`](checks/DISTAL_DISJOINTNESS_SOURCE_REVIEW.md).

Use Lean **4.35.0** and retain `lake-manifest.json`. The immutable dependency
revisions are mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and
lean-twocommuting `2c01a4079a79bf59dd7c32906d2544c63aef011e`.

```sh
lake exe cache get
python3 tools/sync_auxiliary.py --check
python3 tools/verify_auxiliary.py
python3 tools/verify_full.py
```

`verify_full.py` checks the original exact target types and rejects proof
escapes, changed statements, unregistered inputs and unexpected transitive
axioms. Its `--foundational` mode intentionally rejects the registered
external mathematical axioms; this is a relative certificate, not a claim
that those external proofs have been reconstructed in Lean. Each external
input can be replaced later by a theorem of the identical type.

## Attribution

The imported two-commuting pointwise theorem is the proved work of Floris
van Doorn, Polona Durcik, Joris Roos, Lenka Slavikova, and Christoph Thiele.
See the [pinned upstream source](https://github.com/roos-j/lean-twocommuting/blob/2c01a4079a79bf59dd7c32906d2544c63aef011e/TwoCommuting/Theorems.lean).
Its source retains its own license and attribution. It is replayed as a
proved dependency rather than declared as an external axiom.

The manuscript and this formalization were developed with AI assistance.
The scope of machine verification is determined by the exact statements,
proof terms and disclosed axiom dependencies above.

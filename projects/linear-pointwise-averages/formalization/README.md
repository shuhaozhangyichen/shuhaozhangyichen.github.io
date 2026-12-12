# Linear pointwise averages: full-formalization workspace

**Status: incomplete. The arbitrary-order pointwise theorem and the weak-mixing limit formula have not been formally proved in this project. This is a public work in progress.**

This working project accompanies the proposed manuscript by **Zhuowen Guo, Zongrui Hu, Renhui Wan, Rongzhong Xiao, and Shuhao Zhang**, in alphabetical order by surname. It replaces the earlier
four-lemma, `Std`-only verification as the workspace for further formalization;
it does not retroactively turn that earlier verification into a proof of the
manuscript.

The authors have authorized treating accurately stated results from already
published papers as explicit external axioms. The current development therefore
checks the new arguments **relative to the registered published inputs**.
`EXTERNAL_INPUTS.json` records each statement fingerprint, source, theorem
number, specialization, and proof status. This policy does not authorize an
axiom for any new argument in this manuscript. The full relative certificate
is still incomplete.

## Exact mathematical targets

`LinearPointwiseFull/MainStatement.lean` defines, but does not prove, two targets.
The first quantifies over every probability space, every invertible bimeasurable
measure-preserving transformation, every natural number `d`, every integer
tuple `a : Fin d → ℤ`, and every tuple of complex `MemLp · ⊤ μ` functions. The
conclusion is

\[
\forall^{\mu\text{-a.e.}}x\;\exists L\in\mathbb C,\qquad
\lim_{N\to\infty}\frac1N\sum_{n=1}^N
  \prod_{j=1}^d f_j(T^{a_jn}x)=L.
\]

The exceptional null set is inside the quantifiers for the functions and
slopes. Convergence uses `Filter.atTop` on all natural lengths. No finite-space,
standard-space, mixing, ergodicity, or subsequence assumption is inserted. The
definition at length zero is irrelevant to this limit. The second target adds
weak mixing (defined by ergodicity of the square), injectivity of the slope
tuple, and nonzero slopes, and identifies the limit with the product of the
integrals.

Defining these propositions and compiling their definitions is not proving them.
The required theorem names are `LinearPointwiseFull.mainTheorem` and
`LinearPointwiseFull.weakMixingLimit`. They are intentionally **not** declared
by axioms or unfinished proofs.

## Current integration update

The 2026-12-12 integrated snapshot contains **73 Lean source files** and
**875 explicitly audited declarations**. Its actual auxiliary build and axiom
audit succeeded: `checks/auxiliary_status.json` reports
`verified_auxiliary_only` and no unexpected axioms. Source hashes, the exact
compiler version, and individual command exit codes are included in that file.
These counts describe the checked snapshot, not a percentage of the full proof.

The repeated-observation rank-testing induction is now proved for arbitrary
finite distinct nonzero signed slopes under the actual conditional Bessel and
relative-mixing hypotheses. Its final statement has no remaining induction
hypothesis. Measurable Gram–Schmidt representatives, their fibrewise L²
identification, the frame-energy bound, bounded clipping with L¹ error at most
`3 * δ`, and the polynomial span-rank estimate are also proved. Their composition
into the full low-rank projection conclusion is still being completed.

The selected-law construction now supplies a common subsequence for all bounded
measurable slot-product tests, correct marginals, and real-flow invariance.
One- and two-function real-time averages and the two-slot conditional-expectation
formula are derived from the replayed two-commuting result. The actual finite
selected measures and their row/column square identity are constructed.

The spectral part now constructs the singular component and the ordinary Bessel
approximants from the registered classical cyclic model. On an ergodic component,
the conditional spectral estimate is proved using actual kernels and marginal
laws. The passage from the original relatively weakly mixing systems to those
components, and the complete filled-square argument, remain separate obligations.

Working source may be uploaded to the repository with this incomplete status.
**No completed-formalization announcement, verified release, or complete badge is
permitted before the exact full-target check succeeds.**

## Current modules

| File | Mathematical role | Scope limitation |
|---|---|---|
| `MainStatement.lean` | Exact target statements; signed iterates preserve the measure | Both main statements remain unproved |
| `Reductions.lean` | One conull set for all integer translates and all averaging lengths; invariance under a.e. representative changes; transfer from a vanishing pointwise error | Does not prove the distal approximation has a vanishing pointwise error |
| `SignedPowers.lean` | Signed iterates agree with permutation-group powers, commute, and iterate correctly | Algebraic bridge only |
| `BilinearInput.lean` | Specializes an existing proved two-commuting theorem to signed powers and summation from 1 to N, including the one-function specialization | At most two functions; credit remains with the upstream authors |
| `BoundedRepresentatives.lean` | Measurable, everywhere bounded representatives of a finite tuple of essentially bounded inputs; convergence transfer | Used before coding the standard factor |
| `AverageAlgebra.lean` | Merges repeated slopes, removes zero slopes, proves the empty-tuple case | Exact identities for every averaging length |
| `OrbitFactor.lean` | Actual standard Borel countable orbit-name factor, invertible shift, pushforward measure, signed intertwining and exact pullback | Reduces the original arbitrary-space target to a standard-space target |
| `RealReduction.lean` | Actual finite real/imaginary expansion, common conull set and convergence transfer | Reduces complex inputs to real bounded inputs |
| `ErgodicReduction.lean` | Measurable convergence events, kernel-barycentre transfer and reduction to ergodic standard systems with bounded real inputs and distinct nonzero slopes | The ergodic convergence statement remains a hypothesis; uses the registered ergodic-decomposition input |
| `ConditionalJoinings.lean` | Actual disintegration, fibre support, relative product, conditional-expectation formulas, equivariance and measure preservation | Two-factor construction; higher selected-law arguments remain separate |
| `ConditionalBessel.lean` | Finite Bessel duality, conditional centering, closure and signed-iterate invariance | Establishes the conditional Bessel interface, not the full conditional spectral square |
| `ConditionalBesselTransfer.lean` | Markov-kernel L2 contraction and Bessel transfer with bounded moving coefficients | Sequence-level estimate under actual product reconstruction |
| `ConditionalBesselDynamics.lean` | Integer-orbit kernel averages as conditional Bessel vectors, using product reconstruction and kernel covariance | Compiled and included in the integrated audit; the complete filled-square construction remains separate |
| `GramEstimate.lean` | Complex positive-semidefinite trace comparison and normalized finite Gram residual bound | Finite-dimensional inequality |
| `ProductGram.lean` | Product-measure square-integral and Gram-trace identities, with weighted Cauchy–Schwarz bounds | Requires the product measure and weight hypotheses; does not construct the selected event density |
| `MeasurableSpectralProjection.lean` | Measurable strict spectral cutoff, rank bound and residual Loewner bound | Constructs the projection by continuous scalar ramps on finite spectra |
| `SpectralFamily.lean` | Actual finite-sum projected vectors, Gram identities, orthogonal projection, rank and norm bounds | Complex Hilbert-space interface; real and conditional-L2 bridges are separate |
| `RealSpectralFamily.lean` | Real Hilbert-space spectral projection, measurable representatives, rank and residual Gram bounds | Threshold cutoff satisfies the required estimates; it is not the manuscript's literal leading-eigenvector construction |
| `ConditionalSpectralFamily.lean` | Actual conditional-integral Gram matrices and measurable representatives identified with fibrewise L2 spectral vectors | Supplies the real conditional-L2 bridge; composition with the low-rank and selected-joining arguments remains |
| `QuantitativeClipping.lean` | Clipping errors, integer degree choice, degree O_delta(sqrt r), subpolynomial monomial count | Only the polynomial approximation input uses the registered Jackson axiom |
| `SelectedSampling.lean` | Actual joint-density sampling bounds, countable-event control, dyadic inverse-rank summability and vanishing residual tails | Does not itself construct the selected joining or its event density |
| `ExternalPublished.lean` | Explicit, source-audited published inputs | These declarations are axioms, not proved theorems |
| `ExtremalClosure.lean` | The earlier four extremal integer-index lemmas | Producing an upgraded witness is still an explicit assumption |
| `RankBessel`, `ConditionalRankTest`, `ConditionalRankAlgebra`, `ConditionalRankStability`, `RankTestFamily` | Actual fibre-L² Bessel duality, finite-span ranks, translation/reindexing/product stability | Used with genuine rank bounds |
| `SharedObservation`, `TimeShiftAveraging`, `KernelObservationDynamics`, `RankDifferencing`, `DifferencedRank` | Shared conditional sample, exact time/spatial change of variables, boundary error and squared rank | No independently resampled square |
| `CenteredKernelInputs`, `ObservationSystem`, `ObservationAverages`, `DifferencingSlopes`, `QuadraticLimit`, `ObservationInductionStep`, `RepeatedObservationRank` | Complete finite-slot centered rank-test induction | Conditional Bessel and relative mixing hypotheses remain explicit |
| `MixingCorrelationAverage`, `ConditionalCorrelation` | Actual conditional correlation L²-to-L¹ estimates and vanishing double averages | Uses integrated mixing, with no uniform fibrewise rate |
| `ConditionalGramSchmidt`, `ConditionalClipping`, `PolynomialRank` | Measurable zero-retaining Gram–Schmidt, frame energy, bounded polynomial tests, L¹ error and span dimension | Full low-rank projection composition remains to be completed |
| `FilledJoining`, `KernelSquare`, `HostJoining`, `SquarePairwise`, `SpectralSquareSingular`, `KernelBesselClosure`, `JoiningDisintegration`, `ConditionalSquareTransfer` | Actual filling, relative-square marginal computations, Host transfer, disintegration and closure steps | Original-system component assembly remains |
| `SpectralModel`, `PublishedSpectral`, `CyclicSpectral`, `RadonNikodymTruncation`, `SpectralDecomposition`, `CyclicOrthogonality`, `ComplexSpectralSquare`, `RealPartBessel`, `ErgodicConditionalSpectral` | Actual cyclic vectors, singular/ac split, RN truncation, Bessel approximation and ergodic conditional transfer | Only the precisely registered classical spectral inputs are axioms |
| `SelectedLaw`, `SelectedMeasures`, `SelectedLength`, `SelectedMarginals`, `SelectedBoundary`, `FlowAverages`, `FlowMean` | Actual length-selected measures, common slot-product limits, real-time convergence and invariant conditional means | Does not yet prove the output-product proposition |
| `SelectedExtension`, `SelectedTensor` | Actual conditional factor average, positive square correlation, finite and limiting selected-measure square identity | Does not yet construct the full admissible witness upgrade |
| `WeakMixingIdentification` | Identifies an existing a.e. pointwise limit using the published L² theorem | Requires the full pointwise theorem; is not the final weak-mixing target |


The actual compilation and axiom-audit results are in `checks/`. A source file
being present, a cached dependency, or the absence of the word `sorry` is not by
itself a verification result.

The finite Gram module proves, in particular,

\[
B\succeq0,\quad (m/r)I-A\succeq0,\quad
\operatorname{Re}\operatorname{tr}B\le m,\quad m,r>0
\quad\Longrightarrow\quad
\frac{\operatorname{Re}\operatorname{tr}(AB)}{m^2}\le\frac1r.
\]

The first trace inequality is proved using a positive-semidefinite factorization
and cyclicity of the trace; it is not assumed. Supplying the particular
measurable matrices arising in the manuscript is still a separate task.

## Reproduce the checks

Use the exact toolchain in `lean-toolchain` and keep `lake-manifest.json`.
The direct dependencies are fixed to immutable commits:

* Lean **4.35.0**.
* mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
* `roos-j/lean-twocommuting`: `2c01a4079a79bf59dd7c32906d2544c63aef011e`.

From this directory, with the pinned Lean toolchain on `PATH`:

```sh
lake exe cache get
python3 tools/verify_full.py
```

The script checks the compiler and dependency pins, builds the project, prints
the axiom dependencies of the checked modules, and then compiles
`checks/FullCertificate.lean`. That file requires proofs of the **exact two full
targets**, with no additional mathematical assumptions. The allowed axiom set
contains Lean's standard logical foundation (`propext`, `Classical.choice`, and
`Quot.sound`) and the precisely registered published inputs. `sorryAx`, an
unregistered mathematical axiom, and native computation axioms do not pass.
The script verifies declaration fingerprints and prints the external inputs
actually used by each checked theorem. The registered inputs currently are:

* **HA2000:** Assani's published single-function formulation of Host's singular
  spectral joining theorem, specialized to a singular Kronecker-orthogonal
  first function.
* **J1912:** Jackson's Lipschitz polynomial approximation theorem with an
  unspecified universal constant.
* **V1963:** Varadarajan's ergodic decomposition, represented by a Markov kernel
  whose barycentre is the original invariant probability measure.
* **B1987:** Bergelson's signed linear weak-mixing L² limit theorem. No
  almost-everywhere conclusion is included in this external input.
* **P2017-CYCLIC:** Philipp's classical cyclic unitary spectral model, specialized
  to the actual Koopman operator.
* **P2017-BESSEL:** Philipp's ordinary bilateral Bessel bound from domination of
  the Fourier-correlation spectral measure by a constant times normalized Haar
  measure. No conditional or joining conclusion is assumed.

See `audit/published_inputs_policy.md` for source checks and precise boundaries.
The stronger command `python3 tools/verify_full.py --foundational` rejects even
these registered mathematical axioms. Future formal proofs can replace each
axiom with a theorem of the same type.

**At the current unfinished state, the full check must return exit code 2 and
write `status: blocked` to `checks/verification_status.json`.** This is the
correct result while the main proofs are missing. `lake build` alone can pass
for the currently proved modules; it is not the full acceptance check.
Once both complete target proofs exist, a successful relative certificate will
say `complete_relative_to_published_inputs`; it will not claim that the external
inputs have themselves been formally proved.

The script performs no GitHub writes, uploads, submissions, or website updates.

## Outstanding proof chain

The exact two main declarations remain absent. The remaining work includes the
published structural interfaces in their precise original scope; the component
assembly and final original-system conditional-square statement; composition of
the bounded polynomial rank tests into the low-rank projection conclusion; the
conditional output-product proposition with its actual selected-event densities;
the construction of the full admissible extension; and the analytic witness
upgrade. These must then be connected to the standard-space, ergodic and real-input
reductions and to the exact weak-mixing target.

The slot-product convergence theorem cannot be strengthened silently to setwise
convergence for arbitrary joint measurable tests. The analytic upgrade cannot be
replaced by the already checked extremal-index contradiction. All exceptional
sets, deterministic rank budgets, uniform function bounds and actual conditional
marginals must be supplied by the composed proofs.

## Attribution

The imported pointwise theorem for two commuting transformations is the work of
Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavikova, and Christoph Thiele.
See the [fixed upstream entry point](https://github.com/roos-j/lean-twocommuting/blob/2c01a4079a79bf59dd7c32906d2544c63aef011e/TwoCommuting/Theorems.lean).
The upstream source retains its own license and attribution. Its theorem and
our wrapper must not be represented as a new arbitrary-order result.

The manuscript and the new working formalization were developed with AI
assistance. The compiled modules and their precise claims, rather than the
origin of the code, determine the extent of the present machine checks.

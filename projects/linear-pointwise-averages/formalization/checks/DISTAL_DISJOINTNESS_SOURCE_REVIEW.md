# Static source and witness-closure review

Reviewed the frozen declarations and registry, the primary texts below,
`AnalyticWitnessLaws.lean`, `AnalyticWitnessElimination.lean`,
`AnalyticWitnessExtension.lean`, and the actual full-parameter lift.
No additional build or axiom-audit process was started for this review.

## New external inputs

**F2004-MINIMAL.** Frantzikinakis, *The structure of strongly stationary
systems*, J. Analyse Math. 93 (2004), 359–388,
https://doi.org/10.1007/BF02789313.
The publisher identifies the published article; the exact mathematical
passage was read in the author's public manuscript
https://arxiv.org/pdf/math/0403453, Section 2.2, pp.3–4, immediately after
Theorem 2.1. Section 2.1 permits arbitrary Lebesgue systems. Its relative
weak mixing definition uses **relative ergodicity over the common base**
of the actual relative square. The minimality assertion is explicit and
is not inferred from the mere existence of a distal factor.

The registered signature retains a direct specialization of that
minimality: the real L² space of any actual distal factor is contained in
the real L² space of any relative weak mixing base. The source's maximal
distal factor contains the first factor and is contained in the second.
The input is written as descent of all strongly measurable complex
invariants on the constructed relative square. It does not assume
absolute ergodicity, and the project's correlation-energy predicate is
converted to that input by a proved theorem.

**KKLR2023-OBSERVATIONS.** Kanigowski, Kułaga-Przymus, Lemańczyk and
de la Rue, *On arithmetic functions orthogonal to deterministic
sequences*, Adv. Math. 428 (2023), 109138,
https://doi.org/10.1016/j.aim.2023.109138.
The checked author version is https://arxiv.org/pdf/2105.11737v3,
Section 2.1, Proposition 2.1, Proposition 2.2 and (19), p.16, followed by
the DIST example on pp.16–17. This text explicitly allows nonergodic
standard Borel systems and treats DIST as a characteristic class.

The source says that joining correlations vanish against every L² vector
orthogonal to the largest DIST factor. Equivalently, the joining Markov
operator has its range in that factor's closed L² space. The registered
statement retains only real unit-bounded observables and forgets
maximality. Its single returned factor works for all these observables,
as the source's largest factor does. It has no common-base or relative
mixing premise and asserts no conditional-product conclusion.

**Distal semantics and realization.** The corrected Jamneshan
corrigendum, Theorem 2.5(ii) prime,
https://doi.org/10.1017/etds.2025.10214, was rechecked. It uses the L²
closure of the union of invariant algebraically finitely generated
L-infinity modules; it removes the former closedness requirement on each
module. `DistalModel.RelativelyCompact` matches this criterion. Allowing
approximants in each module's L² closure gives the same outer density
condition, and no individual algebraic module is required closed.
The countable successor/limit tower matches the standard Borel DIST
definition in KKLR.

`DistalFactorMap` includes ordinary standard Borel realization of a
factor: its true pushforward probability, an invertible measurable
factor action, and only a.e. equivariance. This is the usual realization
of a factor modulo null sets on a standard probability space, not a
new manuscript conclusion. Completion of Lebesgue spaces does not alter
the L²/AEStronglyMeasurable statements. No strict everywhere factor
equation, extra mixing property, chosen joining law, or pointwise claim
is inserted into this data.

The registry distinguishes author-version locations from final journal
pagination; publisher full text was not independently available. This
bibliographic qualification is retained rather than claiming that the
author manuscript is the final typeset article. No mathematical scope
enlargement was found in the two signatures. Neither the general
`DistalOverFactorPrinciple` nor the general relative-distal disjointness
interface is asserted or used by this route.

## Actual witness admissibility

`OriginalLaws` has four clauses. For the constructed extension they are
all supplied as follows:

| Clause | Actual proof supplied |
|---|---|
| Joint output conditional product | `SelectedExtensionOutputLaw.outputs_of_extremal`, with global extremality restricted through `withCorrelation` |
| Initial coordinate law | `extension_initial_law`, using `single_spatial_full_law` and the proved absolute-distal disjointness inhabitant |
| Initial/output pair laws | `extension_initial_output_law`: retained outputs use the original same-slot pair law; added outputs use the proved different-slot selected pair law and the same selected subsequence |
| Finite pair-density bound | `SelectedExtensionDensity.initial_output_density`, using the actual selected limit and the old actual density bound |

The additional parameter distality is supplied by
`extensionGeometry_parameter_distal`: its actual parameter law is an
invariant finite joining of the correct signed powers. The new selected
law is obtained by `exists_selectedData`. `composeSelector` composes its
subsequence with the original selected subsequence, and `hold` restricts
the old limit to precisely that composition. Thus the two square limits
retain one original length selector.

`AnalyticWitnessLaws.extension_original_laws` fills the two formerly open
conditional-law arguments of `Witness.extensionOriginalLaws`.
`AnalyticWitnessElimination.not_nonempty_witness` then fills both
`hnew` and parameter distality when applying the actual upgrade theorem.
Its all-output endpoint gets the proved copy law; its singleton initial
endpoint gets the true full-parameter marginal law. No copy law, Bessel
property, relative-disjointness principle, new witness existence, or new
system admissibility conclusion remains as an extra premise of that
elimination theorem. Only the original ergodic system, its factor/mixing
data, distinct nonzero slopes, and actual grid-selector data remain.

Static review found no substantive semantic or hidden-assumption defect
in these two closing files. This conclusion is a source/code review;
the final whole-project kernel certificate and transitive audit remain
the responsibility of the separate unified verification run.

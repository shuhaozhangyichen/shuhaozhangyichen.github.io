# Nonergodic distal closure: source review

Reviewed for the actual propositions in `LinearPointwiseFull/DistalClassicalInterfaces.lean`.

## Verified published work and accessible author text

Adam Kanigowski, Joanna Kułaga-Przymus, Mariusz Lemańczyk, Thierry de la Rue,
*On arithmetic functions orthogonal to deterministic sequences*,
Advances in Mathematics **428** (2023), article 109138.
DOI: https://doi.org/10.1016/j.aim.2023.109138

Publication metadata verified on the publisher preview and the author's publication list:

- https://www.sciencedirect.com/science/article/pii/S0001870823002815
- https://delarue.perso.math.cnrs.fr/publications.html

The author links this work to the public manuscript:
https://arxiv.org/pdf/2105.11737v3

The following page references are **author-manuscript page numbers**, not asserted final journal page numbers. The publisher full-text endpoint was unavailable to the search tool; the public HAL landing page returned an access-denied response. No access controls were bypassed.

## Exact closure statement

Section 1, first paragraph (author PDF p.2): systems are arbitrary invertible probability-preserving automorphisms of standard Borel probability spaces. There is no standing ergodicity assumption.

Section 2.1, the DIST item in the examples of characteristic classes (author PDF pp.16–17), defines distal automorphisms by a countable ordinal tower of relatively discrete spectrum extensions and inverse limits, and explicitly states:

> hence DIST is closed under countable joinings.

The same item proves closure under factors by combining the ergodic factor theorem with the ergodic-component characterization. Section 2.3.2, Lemma 2.15 (author PDF p.26) states that distality is equivalent to almost-everywhere distality of the ergodic components.

These statements directly support the precise finite-product and binary-product specializations:

- `FiniteJoiningDistalityPrinciple J X`: a finite invariant joining of arbitrary distal standard Borel probability systems is distal, including nonergodic marginals and a nonergodic joining.
- `BinaryJoiningDistalityPrinciple X Y`: the same assertion on the literal product `X × Y`.

The finite coordinates may be different standard Borel spaces; the published class is closed under joinings of arbitrary systems, not only self-joinings. The empty finite product is a one-point system and is covered by the directly proved elementary identity-action theorem.

## Match with the Lean definition

`DistalModel.RelativelyCompact` uses density of finite generated invariant algebraic `L∞(base)` modules in the upper `L²` space. Each generator belongs to the upper factor, and the algebraic module is required invariant under all signed Koopman iterates. Only the union/span is closed in `L²`; the individual algebraic module is not assumed closed.

This is the corrected finite-module form of relative discrete spectrum / relative compactness, as in Jamneshan, *An uncountable Furstenberg–Zimmer structure theory*, with the published 2026 corrigendum, Theorem 2.5(ii) prime. The superseded closed-module assertion in the original Theorem 4.1 is not used. The countable ordinal `DistalTower` successor and limit conditions then express the same standard distal tower.

The cited DIST item has an apparent reference-number mismatch in this author version: its Theorem 6.17/page 139 citation points at [22], while the bibliography's [22] is a 49-page Furstenberg paper and [23] is the recurrence book. Therefore the audited citation should be to the DIST statement in this 2023 paper itself, not an unverified reconstruction of the chained book citation.

## Statements NOT supplied by this source

No exact nonergodic `RelativeDisjointnessPrinciple` or `DistalOverFactorPrinciple` was located in this paper. The countable-joining and factor-closure assertions must not be substituted for either of those separate statements.

Glasner–Weiss, *Quasi-factors of zero-entropy systems*, Theorem 1.5, has ergodic systems in its definition of relatively distal extensions. Its proof also uses ergodicity of the relatively independent joining. It does not by itself justify the currently stronger nonergodic Lean interface.

## Registration status

The parent independently checked the source and authorized registration. `ExternalPublished.lean` now contains `Published.kklr_distal_finite_joining` and `Published.kklr_distal_binary_joining`, with separate same-source entries KKLR2023-FINITE and KKLR2023-BINARY in `EXTERNAL_INPUTS.json`. All nine previously registered axiom fingerprints are unchanged. Both new declarations and their four adapters in `DistalJoiningClosure.lean` compile. They assert only the exact classical joining closure; no unproved manuscript step is encoded here.

## Verified alternative for the actual joining application

The construction needs the second system to be **absolutely distal**, which
is stronger than relative distality over an arbitrary common factor.  A
separate precise route avoids assuming either of the two unresolved general
interfaces above.

Nikos Frantzikinakis, *The structure of strongly stationary systems*, Journal
d’Analyse Mathématique **93** (2004), 359–388,
https://doi.org/10.1007/BF02789313, is verified by the publisher:
https://link.springer.com/article/10.1007/BF02789313.
The checked author text is https://arxiv.org/pdf/math/0403453
(arXiv:math/0403453v1), also linked in the author's publication list at
https://users.math.uoc.gr/~frantzikinakis/publications.html.

Section 2.1 (author p.3) sets arbitrary Lebesgue measure-preserving systems,
without an ergodicity restriction. Section 2.2 (pp.3–4) defines relative
weak mixing by **relative ergodicity of the actual relative square**. The
assertion immediately following Theorem 2.1 states minimality: the distal
factor is the smallest factor over which the extension is relatively
weakly mixing. Since the distal factor is maximal among distal factors,
every actual distal factor has its real `L²` space contained in that of
every relative weak mixing base.

This is registered as F2004-MINIMAL,
`Published.frantzikinakis_distal_factor_below_rwm_base`. Its premise is
written out as descent of **all actual strongly measurable complex
invariant functions on the constructed relative square**. It does not
assume that square is absolutely ergodic and does not replace the source
condition with the project's correlation-energy predicate. The latter
implication is proved separately using the existing invariant-descent
density argument.

KKLR Section 2.1, Proposition 2.1 and Proposition 2.2, equation (19)
(author p.16), supply the largest characteristic-class factor and
orthogonality of any joining with a member of that class against all
vectors centered on that factor. Specializing to `DIST` gives the
equivalent Markov-operator statement: the actual conditional expectation
of an observable on the distal side, given the other coordinate, belongs
to the `L²` space of that coordinate's largest distal factor. We retain
only real measurable unit-bounded observables and forget maximality.

This is registered as KKLR2023-OBSERVATIONS,
`Published.kklr_distal_joining_observations`. It returns an actual
`DistalFactorMap`, with its true marginal, probability law, dynamics,
a.e. equivariance and compact-module tower. It does not assume a common
factor or relative weak mixing, and does not assert a conditional-product
conclusion.

The parent independently checked both passages. Both declarations compile
in `ExternalPublished.lean` (`checks/distal_observations_external_build.log`,
exit 0). The registry now contains 13 explicit inputs; all eleven previous
declaration fingerprints were checked unchanged. The proposed composition
is implemented in separate Lean modules: actual correlation decay implies
relative-square invariant descent; KKLR supplies a distal factor supporting
the joining observations; F2004 descends those observations to the given
base; ordinary conditional-expectation and measure uniqueness give the
relative independent joining. None of those composition steps is an axiom.

For comparison, the author-shared updated text of Glasner's *Ergodic Theory
via Joinings* was also read. Chapter 9 assumes an ergodic base at its start;
Theorem 10.18 and Theorem 10.19(2) retain explicit ergodicity hypotheses.
Those statements were therefore **not** used to register a nonergodic
relative-distal theorem. The generic `RelativeDisjointnessPrinciple` and
`DistalOverFactorPrinciple` remain only uninhabited definitions, and the
actual application instead uses `AbsoluteDistalDisjointnessPrinciple`.

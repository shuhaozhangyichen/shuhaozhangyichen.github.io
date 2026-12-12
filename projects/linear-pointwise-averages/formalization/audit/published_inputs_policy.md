# Published external inputs

The authors authorized a relative formalization on 12 December 2026: results
from already published papers may be used as explicit mathematical axioms,
provided their statements, hypotheses, sources, and actual uses are disclosed.
This changes the treatment of external inputs; it does not change the two main
target statements or permit assumptions of the manuscript's new arguments.

## Meaning of the certificate

The successful **relative** certificate means that Lean's kernel checks the
new proof from the published inputs listed in `EXTERNAL_INPUTS.json`, together
with the standard logical axioms of mathlib. It does not mean that the listed
published inputs have themselves been formally proved. The exact transitive
axiom dependencies of each checked theorem are printed in `checks/`.

The foundational check has the stronger requirement of no mathematical axioms
beyond the three standard logical axioms. Each external input can later be
replaced by a theorem of the same type, without changing downstream proofs.

## HA2000: single-function singular spectral joining theorem

**Published source.** Idris Assani, *Multiple return times theorems for weakly
mixing systems*, Annales de l'Institut Henri Poincare, Probabilites et
Statistiques **36** (2000), no. 2, 153–165. Theorem 1, printed page 156.

- Journal article: <https://www.numdam.org/item/AIHPB_2000__36_2_153_0/>
- Original article PDF: <https://www.numdam.org/item/AIHPB_2000__36_2_153_0.pdf>
- Underlying theorem: Bernard Host, *Mixing of all orders and pairwise
  independent joinings of systems with singular spectrum*, Israel Journal of
  Mathematics **76** (1991), 289–298.

The formal axiom is the singular, Kronecker-orthogonal specialization of
Assani's Theorem 1. It takes three ergodic standard probability systems, a
probability measure on their threefold product invariant under the product
transformation, and three actual pairwise-product pushforwards. The first
function is in L2, the other two are essentially bounded. The first function
has a positive finite spectral measure singular to Haar, whose Fourier
coefficients equal its actual Koopman correlations, and is orthogonal to
every L2 eigenfunction. The conclusion is the vanishing triple integral.

The joining itself need not be ergodic. The assumption in Assani's Theorem 2
about multiple recurrence is not part of this input. No assumption about the
spectrum of the entire first system is inserted. These distinctions are
essential for the conditional spectral argument in the manuscript.

**Not supplied by this axiom:** constructing the filled joining, proving
pairwise independence of its three factors, reducing signed powers to their
ergodic components, and obtaining the manuscript's conditional Bessel estimate.

## J1912: Jackson polynomial approximation

**Published source.** Dunham Jackson, *On Approximation by Trigonometric Sums
and Polynomials*, Transactions of the American Mathematical Society **13**
(1912), no. 4, 491–515. Theorem II, pp. 495–496.

- DOI: <https://doi.org/10.1090/S0002-9947-1912-1500930-2>
- Journal record: <https://www.jstor.org/stable/1988583>
- Primary article text consulted: <https://paperzz.com/doc/9235281/full-text-pdf>

The published theorem bounds the uniform polynomial approximation error of a
Lipschitz function on a closed interval by an absolute constant times the
Lipschitz constant and interval length divided by the degree. The formal
specialization uses the interval [-A,A] and absorbs the factor 2 into a single
universal constant C. The additional requirements C >= 1 and global Lipschitz
continuity only strengthen the available hypotheses/enlarge the permissible
constant. No numerical value of the optimal constant is asserted.

**Not supplied by this axiom:** the clipping inequalities, the integer degree
choice, its O_delta(sqrt r) bound, or the subpolynomial monomial-count limit.
Those are proved in `QuantitativeClipping.lean`.

## V1963: ergodic decomposition

**Published source.** V. S. Varadarajan, *Groups of Automorphisms of Borel
Spaces*, Transactions of the American Mathematical Society **109** (1963),
191–220. Theorems 4.2 and 4.4; decomposition-map definition and formula (D),
pp. 203–204.

- DOI: <https://doi.org/10.1090/S0002-9947-1963-0159923-5>
- Primary article text consulted:
  <https://www.researchgate.net/publication/243771684_Groups_of_Automorphisms_of_Borel_Spaces>

Specialize the group to the discrete integers acting through a bimeasurable
invertible transformation. The supplied invariant probability measure ensures
the nonemptiness required in Theorem 4.2. The measurable map to ergodic
probability measures is represented by a Markov kernel on the original
standard Borel space. Formula (D) is its barycentre identity. The formal input
retains only this identity, probability of the component measures, and their
almost-everywhere ergodicity. It does not assert convergence of the manuscript's
averages. Measurability of their convergence event and its transfer through the
mixture must be proved separately.

## B1987: weak-mixing L² convergence

The signed, distinct, nonzero linear specialization of Bergelson (1987),
*Weakly mixing PET*, Theorem 1.2 and statement (i), p.340, is now explicitly
registered. It supplies L² convergence of the same actual averages to the
product of integrals. `WeakMixingIdentification.lean` proves identification
of an already existing a.e. limit using convergence in measure. The input
asserts no almost-everywhere convergence. See `weak_mixing_input_20261212.md`.

## P2017: classical cyclic representation and ordinary Bessel criterion

Two precise statements from Philipp (2017), *Bessel orbits of normal
operators*, are registered: the cyclic unitary representation from Lemmas
7.4 and 7.5(ii), and the bilateral Bessel estimate from Theorem 3.2 (iii)⇒(ii)
and Proposition 2.1. These are actual Koopman and Fourier-correlation
statements. The singular/ac split, Radon–Nikodym cutoffs, cyclic orthogonality,
complex-to-real passage and conditional joining consequences are proved in
separate modules. See `spectral_inputs_20261212.md`.

## Controls

Only declarations enumerated in `EXTERNAL_INPUTS.json`, with matching
declaration fingerprints and inside `ExternalPublished.lean`, are permitted
as mathematical axioms in relative mode. `sorry`, `admit`, `sorryAx`, and
`native_decide` remain disallowed. An unregistered axiom is a failed check.

No input equivalent to the new arbitrary-order pointwise theorem, conditional
spectral lemma, repeated-observation lemma, selected-law construction,
output-product proposition, or analytic witness upgrade is authorized here.
An unpublished preprint is not an already published external input under this
policy. Source presence, source compilation, and successful auxiliary checks
do not replace the exact main-theorem certificate.

The complete relative certificate has now passed. The exact current dependency
table is in `audit/dependency_audit_20261212.md`; the final machine record is
`checks/verification_status.json`. All 13 registered inputs are disclosed there,
including the published structural, distal and relative-L2 inputs added after
the initial spectral and approximation stage. No foundational-only certificate
is claimed.

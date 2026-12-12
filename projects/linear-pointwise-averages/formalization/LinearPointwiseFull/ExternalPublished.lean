module

public import LinearPointwiseFull.MainStatement
public import LinearPointwiseFull.SpectralModel
public import LinearPointwiseFull.DistalModel
public import LinearPointwiseFull.DistalJoiningSemantics
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Explicit inputs from published papers

The user authorized treating precisely documented, already published external
results as axioms while the manuscript's new arguments are formalized. Such
axioms are named below and recorded in `EXTERNAL_INPUTS.json`. Their proofs are
NOT kernel checked by this project. They must remain visible in the printed
axiom dependencies of every theorem using them.

No new conditional-spectral, selected-law, output-product or witness-upgrade
result from the accompanying manuscript may be declared here.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal NNReal ProbabilityTheory

namespace LinearPointwiseFull

variable {X : Type*} [MeasurableSpace X]

/-- A concrete singular spectral-measure condition. Its Fourier coefficients
are the actual Koopman correlations of the given function. The convention
uses exp(2 pi i n t); reflection of the circle changes the sign convention
without changing singularity. -/
def SingularSpectralVector (μ : Measure X) (T : X ≃ᵐ X) (f : X → ℂ) : Prop :=
  ∃ σ : Measure (AddCircle (1 : ℝ)), IsFiniteMeasure σ ∧
    σ.MutuallySingular (AddCircle.haarAddCircle (T := (1 : ℝ))) ∧
      ∀ n : ℤ,
        (∫ t, fourier (T := (1 : ℝ)) n t ∂σ) =
          ∫ x, f (integerIterate T n x) * star (f x) ∂μ

/-- Orthogonality to all L2 eigenfunctions, hence to their closed linear span.
The equality in the eigenfunction hypothesis is an actual a.e. equality. -/
def OrthogonalToEigenfunctions (μ : Measure X) (T : X ≃ᵐ X) (f : X → ℂ) : Prop :=
  ∀ (ζ : ℂ) (g : X → ℂ), ‖ζ‖ = 1 → MemLp g 2 μ →
    (∀ᵐ x ∂μ, g (T x) = ζ * g x) →
      (∫ x, f x * star (g x) ∂μ) = 0

end LinearPointwiseFull

/-- Published input HA2000: the singular, Kronecker-orthogonal specialization
of Theorem 1, p.156, in Idris Assani, *Multiple return times theorems for weakly
mixing systems*, Ann. Inst. H. Poincare Probab. Statist. 36 (2000), 153-165.
That theorem reformulates Host, Israel J. Math. 76 (1991), 289-298.

This assumes three ergodic marginal systems and actual pairwise-product
marginals. It does not assume that the joining itself is ergodic, that the
entire first system has singular spectrum, or the additional multiple
recurrence hypothesis of Assani's different Theorem 2.
-/
axiom LinearPointwiseFull.Published.host_assani_singular_joining
    {X₁ X₂ X₃ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
    [StandardBorelSpace X₁] [StandardBorelSpace X₂] [StandardBorelSpace X₃]
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) (μ₃ : Measure X₃)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    (T₁ : X₁ ≃ᵐ X₁) (T₂ : X₂ ≃ᵐ X₂) (T₃ : X₃ ≃ᵐ X₃)
    (hT₁ : Ergodic T₁ μ₁) (hT₂ : Ergodic T₂ μ₂) (hT₃ : Ergodic T₃ μ₃)
    (ω : Measure (X₁ × X₂ × X₃)) [IsProbabilityMeasure ω]
    (hω : MeasurePreserving (fun v : X₁ × X₂ × X₃ =>
      (T₁ v.1, T₂ v.2.1, T₃ v.2.2)) ω ω)
    (h₁₂ : ω.map (fun v : X₁ × X₂ × X₃ => (v.1, v.2.1)) = μ₁.prod μ₂)
    (h₁₃ : ω.map (fun v : X₁ × X₂ × X₃ => (v.1, v.2.2)) = μ₁.prod μ₃)
    (h₂₃ : ω.map (fun v : X₁ × X₂ × X₃ => (v.2.1, v.2.2)) = μ₂.prod μ₃)
    (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ) (f₃ : X₃ → ℂ)
    (hf₁ : MemLp f₁ 2 μ₁) (hf₂ : MemLp f₂ ⊤ μ₂) (hf₃ : MemLp f₃ ⊤ μ₃)
    (hs : LinearPointwiseFull.SingularSpectralVector μ₁ T₁ f₁)
    (hk : LinearPointwiseFull.OrthogonalToEigenfunctions μ₁ T₁ f₁) :
    (∫ v, f₁ v.1 * f₂ v.2.1 * f₃ v.2.2 ∂ω) = 0

/-- Published input J1912: Jackson's Theorem II, pp.495-496, in
*On Approximation by Trigonometric Sums and Polynomials*, Trans. Amer. Math.
Soc. 13(4) (1912), 491-515, DOI 10.1090/S0002-9947-1912-1500930-2.

This is its Lipschitz specialization on [-A,A], with the interval-length
factor 2 absorbed into one universal constant. Requiring global Lipschitz
continuity is stronger than the interval hypothesis in the published theorem.
Only this external approximation theorem is assumed; choosing the degree,
applying it to clipping, and obtaining the required subpolynomial rank bound
must be proved in the manuscript-specific modules.
-/
axiom LinearPointwiseFull.Published.jackson_lipschitz_polynomial :
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (A : ℝ), 0 < A →
      ∀ (L : ℝ≥0) (f : ℝ → ℝ), LipschitzWith L f →
        ∀ (n : ℕ), 1 ≤ n →
          ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧
            ∀ x : ℝ, |x| ≤ A → |f x - p.eval x| ≤ C * (L : ℝ) * A / (n : ℝ)

/-- Published input V1963: the probability-preserving Z-action specialization
of Varadarajan, *Groups of Automorphisms of Borel Spaces*, Trans. Amer. Math.
Soc. 109 (1963), 191-220, Theorems 4.2 and 4.4, with the definition of a
decomposition map and formula (D) on pp.203-204.

The Borel map to ergodic probability measures is expressed as a Markov kernel.
Only existence, the barycentre identity, and a.e. ergodicity are retained here.
No convergence of multiple averages is asserted. Passing a measurable
convergence set from the component measures to the original measure is a
separate formally proved step.
-/
axiom LinearPointwiseFull.Published.varadarajan_ergodic_decomposition
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) :
    ∃ κ : Kernel X X, IsMarkovKernel κ ∧ κ ∘ₘ μ = μ ∧
      ∀ᵐ x ∂μ, Ergodic T (κ x)

/-- Published input B1987: the signed, distinct, nonzero linear specialization
of Bergelson, *Weakly mixing PET*, Ergodic Theory Dynam. Systems 7 (1987),
337-349, Theorem 1.2 and the explicit statement (i), p.340 (see also (3.1)_k).

Only L2 convergence is asserted here. The norm is written as Mathlib's extended
L2 seminorm of the actual function difference. The average starts at 1, exactly
as in the source. The empty product is handled separately in proved code.
Weak mixing is expressed by ergodicity of the Cartesian square. The familiar
equivalent correlation definition in the paper does not impose a stronger
mixing hypothesis. No almost-everywhere convergence is part of this input.
-/
axiom LinearPointwiseFull.Published.bergelson_weak_mixing_linear_L2
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (hwm : LinearPointwiseFull.WeaklyMixing μ T)
    (d : ℕ) (hd : 0 < d) (a : Fin d → ℤ) (f : Fin d → X → ℂ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hf : ∀ j, MemLp (f j) ⊤ μ) :
    Tendsto (fun N : ℕ => eLpNorm
      (fun x => LinearPointwiseFull.multipleAverage T a f N x -
        ∏ j : Fin d, ∫ y, f j y ∂μ) 2 μ) atTop (𝓝 0)

/-- P2017-CYCLIC: the unitary specialization of the classical cyclic spectral
representation described in Philipp, Lemmas 7.4 and 7.5(ii). -/
axiom LinearPointwiseFull.Published.philipp_cyclic_koopman_representation
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (R : X ≃ᵐ X) (hR : MeasurePreserving R μ μ) (f : Lp ℂ 2 μ) :
    Nonempty (LinearPointwiseFull.SpectralModel.CyclicKoopmanModel μ R hR f)

/-- P2017-BESSEL: Theorem 3.2 (iii) implies (ii), expressed by the
finite-synthesis inequality of Proposition 2.1, with its original constant. -/
axiom LinearPointwiseFull.Published.philipp_bilateral_bessel_of_spectral_domination
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (R : X ≃ᵐ X) (hR : MeasurePreserving R μ μ)
    (f : X → ℂ) (hf : MemLp f 2 μ)
    (σ : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure σ]
    (hσ : LinearPointwiseFull.SpectralModel.HasSpectralMeasure μ R f σ)
    (C : ℝ) (hC : 0 < C)
    (hdom : σ ≤ ENNReal.ofReal C • AddCircle.haarAddCircle (T := (1 : ℝ))) :
    LinearPointwiseFull.SpectralModel.ComplexSequenceBesselBound μ
      (fun n x => f (integerIterate R n x)) C

/-- FZ2023: the standard Borel, integer-action specialization of the
Furstenberg--Zimmer structure theorem. Jamneshan (2023), Theorem 1.1 and
Remark 5.6, together with the corrected module criterion in the published
corrigendum (2026), Theorem 2.5(ii)', supply the countable compact-module tower.
Definition 6.1 and Remark 6.3 give the usual relative weak mixing condition,
here in its positive Cesaro conditional self-correlation formulation.

The factor is realized as a standard Borel system. A common invariant conull
set gives strict equivariance; a null fixed point accommodates its complement.
This standard realization is included in the documented external input.
No selected law, conditional Bessel bound, or pointwise assertion is assumed.
-/
axiom LinearPointwiseFull.Published.furstenberg_zimmer_distal_factor
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : Ergodic T μ) :
    Nonempty (LinearPointwiseFull.DistalModel.DistalFactor μ T)

/-- DS2018: the signed-power specialization of Donoso--Sun, Advances in
Mathematics 330 (2018), 946--996, Theorem 1.3. The system must be ergodic
and distal; `Distal` is an actual countable tower of compact modules.
Jamneshan, Theorem 5.3 with the correction in the 2026 corrigendum, identifies
its ergodic successor extensions with
the isometric extensions in Donoso--Sun, Definition 6.9.

Adding T with the constant function one, when necessary, makes the generated
action ergodic. Omitting this dummy factor leaves the averages unchanged.
The difference between sums starting at zero and one tends to zero for
bounded inputs. These elementary specializations are part of this external
statement. The main pointwise theorem for arbitrary systems is not assumed.
-/
axiom LinearPointwiseFull.Published.donoso_sun_distal_pointwise
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : Ergodic T μ)
    (hDistal : LinearPointwiseFull.DistalModel.Distal μ T hT.toMeasurePreserving)
    (d : ℕ) (hd : 0 < d) (a : Fin d → ℤ) (f : Fin d → X → ℂ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hf : ∀ j, MemLp (f j) ⊤ μ) :
    LinearPointwiseFull.ConvergesAE μ T a f

/-- K2018: the q_j = 0, centered-input specialization of Yuri Kifer,
*Ergodic theorems for nonconventional arrays and an extension of the
Szemeredi theorem*, Discrete Contin. Dyn. Syst. 38(6) (2018), 2687--2716,
Proposition 3.1, equation (3.3), with the distinct nonzero signed slopes of
Theorem 2.2. The author's arXiv version states (3.3) on printed p.11.

Relative weak mixing is supplied in the source's actual relative-square
ERGODICITY form, not merely assumed from a named predicate. The standard
Borel factor is represented by its true conditional joining. The centered
factor average is its conditional expectation; setting one such input to
zero eliminates the conditional-mean product in (3.3). We retain only real,
measurable, everywhere unit-bounded inputs, which are a subclass of the
source's L-infinity inputs. The average starts at 1 exactly as in the source.
This asserts L2 convergence only. All selected-length and pointwise arguments
remain separate Lean proofs.
-/
axiom LinearPointwiseFull.Published.kifer_relative_weak_mixing_centered_linear_L2
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    (hsquare : Ergodic (T.prodCongr T)
      (LinearPointwiseFull.ConditionalJoinings.relativeJoining μ μ π π))
    (d : ℕ) (hd : 0 < d) (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (hcenter : ∃ j, LinearPointwiseFull.SelectedExtension.factorAverage μ π (r j)
      =ᵐ[μ.map π] 0) :
    Tendsto (fun N : ℕ => eLpNorm (fun x => (N : ℝ)⁻¹ *
      ∑ n ∈ Finset.range N, ∏ j : Fin d,
        r j (LinearPointwiseFull.integerIterate T (a j * (n + 1 : ℕ)) x)) 2 μ)
      atTop (𝓝 0)


/-- KKLR2023-FINITE: finite-joining specialization of the countable-joining
closure of the class DIST in Kanigowski, Kulaga-Przymus, Lemanczyk and
 de la Rue, *On arithmetic functions orthogonal to deterministic sequences*,
Adv. Math. 428 (2023), 109138, Section 2.1, the DIST example.

The checked author version is arXiv:2105.11737v3, printed pp.16--17.
Section 1 defines arbitrary standard Borel probability automorphisms; neither
the marginal systems nor their joining are assumed ergodic. Distality there
is a countable tower of relative discrete spectrum and inverse limits.
The algebraic finite-module criterion in the published Jamneshan corrigendum,
Theorem 2.5(ii)', matches the concrete tower used here.

This is only a classical closure property of an actual invariant joining.
No selected law, conditional independence, or new pointwise conclusion is
included. The distinct binary-space specialization is registered separately
because the project represents those spaces by literal products.
-/
axiom LinearPointwiseFull.Published.kklr_distal_finite_joining
    {J : Type*} [Fintype J] {X : J → Type*}
    [∀ j, MeasurableSpace (X j)] [∀ j, StandardBorelSpace (X j)]
    [∀ j, Nonempty (X j)]
    (μ : ∀ j, Measure (X j)) (hμ : ∀ j, IsProbabilityMeasure (μ j))
    (T : ∀ j, X j ≃ᵐ X j)
    (hT : ∀ j, MeasurePreserving (T j) (μ j) (μ j))
    (hDistal : ∀ j, LinearPointwiseFull.DistalModel.Distal (μ j) (T j) (hT j))
    (ρ : Measure (∀ j, X j)) (hprob : IsProbabilityMeasure ρ)
    (hmarg : ∀ j, ρ.map (fun x => x j) = μ j)
    (hρ : MeasurePreserving (MeasurableEquiv.piCongrRight T) ρ ρ) :
    LinearPointwiseFull.DistalModel.Distal ρ (MeasurableEquiv.piCongrRight T) hρ

/-- KKLR2023-BINARY: the literal binary-product specialization of the same
published nonergodic countable-joining closure, Section 2.1 of Kanigowski,
Kulaga-Przymus, Lemanczyk and de la Rue (2023). The source and interpretation
are identical to `kklr_distal_finite_joining`; this declaration introduces
no stronger mathematical assertion. The actual two marginals and invariance
are supplied explicitly, and no ergodicity is presumed.
-/
axiom LinearPointwiseFull.Published.kklr_distal_binary_joining
    {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (T : X ≃ᵐ X) (S : Y ≃ᵐ Y)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hDistalT : LinearPointwiseFull.DistalModel.Distal μ T hT)
    (hDistalS : LinearPointwiseFull.DistalModel.Distal ν S hS)
    (ρ : Measure (X × Y)) (hprob : IsProbabilityMeasure ρ)
    (hfst : ρ.fst = μ) (hsnd : ρ.snd = ν)
    (hρ : MeasurePreserving (T.prodCongr S) ρ ρ) :
    LinearPointwiseFull.DistalModel.Distal ρ (T.prodCongr S) hρ

/-- F2004-MINIMAL: the smallest-factor assertion immediately following
Theorem 2.1 in Section 2.2 of Frantzikinakis, *The structure of strongly
stationary systems*, J. Analyse Math. 93 (2004), 359--388.  The checked
author version is arXiv:math/0403453v1, printed pp.3--4.

That section defines arbitrary Lebesgue probability systems and defines
relative weak mixing by relative ergodicity of the actual relative square.
The hypothesis below is exactly its invariant-function formulation: every
measurable invariant on that square is a function of the common base. It
does not substitute a correlation condition for this source hypothesis.

The maximal distal factor is the smallest factor over which the extension
is relatively weakly mixing. Hence every actual distal factor has its L2
space contained in the L2 space of such a base. The real L2 containment
form is retained here. No joining-independence conclusion is included.
-/
axiom LinearPointwiseFull.Published.frantzikinakis_distal_factor_below_rwm_base
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (π : X → Z) (hπ : Measurable π)
    (hfactor : (π ∘ T) =ᵐ[μ] (R ∘ π))
    (hsquare : ∀ F : X × X → ℂ, StronglyMeasurable F →
      (∀ᵐ xy ∂LinearPointwiseFull.ConditionalJoinings.relativeJoining μ μ π π,
        F (T xy.1, T xy.2) = F xy) →
      ∃ h : Z → ℂ, StronglyMeasurable h ∧
        (∀ᵐ xy ∂LinearPointwiseFull.ConditionalJoinings.relativeJoining μ μ π π,
          F xy = h (π xy.1)))
    (D : LinearPointwiseFull.DistalModel.DistalFactorMap μ T)
    (f : X → ℝ) (hf : MemLp f 2 μ)
    (hD : AEStronglyMeasurable[D.measurableZ.comap D.factor] f μ) :
    AEStronglyMeasurable[(inferInstance : MeasurableSpace Z).comap π] f μ

/-- KKLR2023-OBSERVATIONS: Proposition 2.1 and Proposition 2.2, equation
(19), specialized to the characteristic class DIST, in Kanigowski,
Kulaga-Przymus, Lemanczyk and de la Rue (2023), Section 2.1. The checked
author version arXiv:2105.11737v3 prints these statements on p.16 and the
DIST example on pp.16--17 (the final journal numbering differs).

The joining's Markov operator takes L2 functions on a distal system into
the L2 space of the other system's largest distal factor.  We retain only
real measurable unit-bounded functions and forget maximality of that
factor. The returned factor has its actual law, dynamics, equivariance,
and concrete distal tower. No common factor, relative weak mixing, or
conditional-product conclusion is assumed or returned by this input.
-/
axiom LinearPointwiseFull.Published.kklr_distal_joining_observations
    {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace B] [Nonempty B]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure B) [IsProbabilityMeasure η]
    (T : X ≃ᵐ X) (S : B ≃ᵐ B)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S η η)
    (hDistal : LinearPointwiseFull.DistalModel.Distal η S hS)
    (ρ : Measure (X × B)) [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = μ) (hsnd : ρ.snd = η)
    (hρ : MeasurePreserving (T.prodCongr S) ρ ρ) :
    ∃ D : LinearPointwiseFull.DistalModel.DistalFactorMap μ T,
      ∀ (g : B → ℝ), Measurable g → (∀ y, ‖g y‖ ≤ 1) →
        AEStronglyMeasurable[D.measurableZ.comap D.factor]
          (LinearPointwiseFull.SelectedExtension.factorAverage ρ Prod.fst
            (fun xb : X × B => g xb.2)) μ

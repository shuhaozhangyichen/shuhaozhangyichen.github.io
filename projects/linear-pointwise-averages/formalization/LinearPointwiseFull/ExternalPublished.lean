module

public import LinearPointwiseFull.MainStatement
public import LinearPointwiseFull.SpectralModel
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

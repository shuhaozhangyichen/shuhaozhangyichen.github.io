module

public import LinearPointwiseFull.ConditionalBesselTransfer
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Actual dynamical kernel averages are conditional Bessel vectors

This connects the proved moving-coefficient estimate to the manuscript's
actual integer-orbit definition of a conditional Bessel vector. The function
in the conclusion is the integral of f x' * v w against a specified Markov
kernel, not an unspecified sequence assumed to satisfy the conclusion.

The hypotheses are equalities of actual measures: the global product
reconstruction, its fibrewise version, and covariance of the kernel under
the actual signed iterates. The orbit formula follows by change of variables;
the uniform fibrewise Bessel constant is C * M ^ 2.

No assumption that T preserves μ is needed here. In the application on a
cyclic component, only the relevant power of T preserves that component.
Neither the construction of the filled joining nor the Host application is
proved by this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal ProbabilityTheory
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer

namespace LinearPointwiseFull.ConditionalBesselDynamics

section Congruence

variable {A : Type*} [MeasurableSpace A]

/-- Bessel bounds are unchanged by almost-everywhere equality of every
integer-indexed function. The countable intersection is taken before the
finite coefficient family is chosen. -/
theorem sequenceBesselBound_congr_ae
    {ρ : Measure A} {F G : ℤ → A → ℝ} {C : ℝ}
    (hF : SequenceBesselBound ρ F C)
    (hFG : ∀ n : ℤ, F n =ᵐ[ρ] G n) :
    SequenceBesselBound ρ G C := by
  have hall : ∀ᵐ x ∂ρ, ∀ n : ℤ, F n x = G n x := by
    rw [ae_all_iff]
    exact hFG
  intro s c
  have hsum : finiteCombination F s c =ᵐ[ρ] finiteCombination G s c := by
    filter_upwards [hall] with x hx
    unfold finiteCombination
    apply Finset.sum_congr rfl
    intro n hn
    rw [hx n]
  refine ⟨(memLp_congr_ae hsum).mp (hF s c).1, ?_⟩
  calc
    (∫ x, (finiteCombination G s c x) ^ 2 ∂ρ) =
        ∫ x, (finiteCombination F s c x) ^ 2 ∂ρ :=
      integral_congr_ae (hsum.symm.mono fun x hx => congrArg (fun t : ℝ => t ^ 2) hx)
    _ ≤ C * ∑ n ∈ s, (c n) ^ 2 := (hF s c).2

end Congruence

section Dynamics

variable {X Z W : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace W]

/-- The actual orbit formula, derived from kernel covariance and the
Bochner change-of-variables theorem. The exceptional set is independent
of the integer time. -/
theorem kernelAverage_orbit_ae
    (μ : Measure X) (T : X ≃ᵐ X) (a : ℤ) (R : W ≃ᵐ W)
    (K : Kernel X (X × W))
    {f : X → ℝ} {v : W → ℝ}
    (hf : StronglyMeasurable f) (hv : StronglyMeasurable v)
    (hcov : ∀ n : ℤ, ∀ᵐ x ∂μ,
      K (integerIterate T (a * n) x) =
        (K x).map (Prod.map (integerIterate T (a * n)) (integerIterate R n))) :
    ∀ᵐ x ∂μ, ∀ n : ℤ,
      orbitSequence T a (kernelAverage K (fun xw : X × W => f xw.1 * v xw.2)) n x =
        kernelAverage K
          (productSequence (orbitSequence T a f) (orbitSequence R 1 v) n) x := by
  have hall : ∀ᵐ x ∂μ, ∀ n : ℤ,
      K (integerIterate T (a * n) x) =
        (K x).map (Prod.map (integerIterate T (a * n)) (integerIterate R n)) := by
    rw [ae_all_iff]
    exact hcov
  have hprod : StronglyMeasurable (fun xw : X × W => f xw.1 * v xw.2) :=
    (hf.comp_measurable measurable_fst).mul (hv.comp_measurable measurable_snd)
  filter_upwards [hall] with x hx
  intro n
  change (∫ xw, f xw.1 * v xw.2 ∂K (integerIterate T (a * n) x)) =
    ∫ xw, f (integerIterate T (a * n) xw.1) *
      v (integerIterate R (1 * n) xw.2) ∂K x
  rw [one_mul, hx n]
  exact integral_map
    ((measurable_integerIterate T (a * n)).prodMap
      (measurable_integerIterate R n)).aemeasurable
    hprod.aestronglyMeasurable

variable [StandardBorelSpace X] [Nonempty X]

/-- Fibrewise product reconstruction and actual kernel covariance imply
the uniform Bessel bound for the orbit of the actual kernel average.
All finite coefficient families use the same conull base set. -/
theorem conditionalKernelAverage_sequenceBesselBound
    (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ) (R : W ≃ᵐ W)
    (η : Measure W) [IsProbabilityMeasure η]
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (hfibre : ∀ᵐ z ∂μ.map π,
      K ∘ₘ (ConditionalJoinings.conditionalLaw μ π z) =
        (ConditionalJoinings.conditionalLaw μ π z).prod η)
    {f : X → ℝ} {v : W → ℝ}
    (hf : StronglyMeasurable f) (hv : StronglyMeasurable v)
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖f x‖ ≤ M)
    (hV : SequenceBesselBound η (orbitSequence R 1 v) C)
    (hcov : ∀ n : ℤ, ∀ᵐ x ∂μ,
      K (integerIterate T (a * n) x) =
        (K x).map (Prod.map (integerIterate T (a * n)) (integerIterate R n))) :
    ∀ᵐ z ∂μ.map π,
      SequenceBesselBound (ConditionalJoinings.conditionalLaw μ π z)
        (orbitSequence T a (kernelAverage K (fun xw : X × W => f xw.1 * v xw.2)))
        (C * M ^ 2) := by
  have horbit := kernelAverage_orbit_ae μ T a R K hf hv hcov
  have hlocal : ∀ᵐ z ∂μ.map π,
      ∀ᵐ x ∂ConditionalJoinings.conditionalLaw μ π z, ∀ n : ℤ,
        orbitSequence T a
            (kernelAverage K (fun xw : X × W => f xw.1 * v xw.2)) n x =
          kernelAverage K
            (productSequence (orbitSequence T a f) (orbitSequence R 1 v) n) x := by
    rw [← ConditionalJoinings.conditionalLaw_comp μ π hπ] at horbit
    exact Measure.ae_ae_of_ae_comp horbit
  have hfn : ∀ n : ℤ, StronglyMeasurable (orbitSequence T a f n) := by
    intro n
    exact hf.comp_measurable (measurable_integerIterate T (a * n))
  have hvn : ∀ n : ℤ, StronglyMeasurable (orbitSequence R 1 v n) := by
    intro n
    exact hv.comp_measurable (measurable_integerIterate R (1 * n))
  have hfnBound : ∀ n x, ‖orbitSequence T a f n x‖ ≤ M := by
    intro n x
    exact hbound (integerIterate T (a * n) x)
  filter_upwards [hfibre, hlocal] with z hzrec hzeq
  have hb := movingCoefficients_besselBound
    (ConditionalJoinings.conditionalLaw μ π z)
    (ConditionalJoinings.conditionalLaw μ π z) η K hzrec
    hfn hvn hM hC hfnBound hV
  apply sequenceBesselBound_congr_ae hb
  intro n
  exact hzeq.mono fun x hx => (hx n).symm

/-- The dynamical transfer into the actual IsConditionalBessel structure.
Global L² integrability is proved using the specified global product
reconstruction. The conditional estimate is proved using its fibrewise
counterpart; neither property of the conclusion is an extra hypothesis. -/
theorem isConditionalBessel_kernelAverage
    (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ) (R : W ≃ᵐ W)
    (η : Measure W) [IsProbabilityMeasure η]
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (hglob : K ∘ₘ μ = μ.prod η)
    (hfibre : ∀ᵐ z ∂μ.map π,
      K ∘ₘ (ConditionalJoinings.conditionalLaw μ π z) =
        (ConditionalJoinings.conditionalLaw μ π z).prod η)
    {f : X → ℝ} {v : W → ℝ}
    (hf : StronglyMeasurable f) (hv : StronglyMeasurable v)
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖f x‖ ≤ M)
    (hV : SequenceBesselBound η (orbitSequence R 1 v) C)
    (hcov : ∀ n : ℤ, ∀ᵐ x ∂μ,
      K (integerIterate T (a * n) x) =
        (K x).map (Prod.map (integerIterate T (a * n)) (integerIterate R n))) :
    IsConditionalBessel μ π T a
      (kernelAverage K (fun xw : X × W => f xw.1 * v xw.2)) := by
  have hvLp : MemLp v 2 η := by
    have hv0 := hV.memLp (0 : ℤ)
    have horbit0 : orbitSequence R 1 v (0 : ℤ) = v := by
      funext w
      change v (integerIterate R (1 * (0 : ℤ)) w) = v w
      rw [mul_zero, integerIterate_zero]
    rw [horbit0] at hv0
    exact hv0
  have hprodSm : StronglyMeasurable (fun xw : X × W => f xw.1 * v xw.2) :=
    (hf.comp_measurable measurable_fst).mul (hv.comp_measurable measurable_snd)
  have hprodLp : MemLp (fun xw : X × W => f xw.1 * v xw.2) 2 (K ∘ₘ μ) := by
    rw [hglob]
    exact productSequence_memLp_two μ η hf hv hbound hvLp
  have hqLp := (kernelAverage_memLp_two μ K hprodSm hprodLp).1
  refine ⟨stronglyMeasurable_kernelAverage K hprodSm, hqLp,
    C * M ^ 2, mul_nonneg hC (sq_nonneg M), ?_⟩
  exact conditionalKernelAverage_sequenceBesselBound
    μ π hπ T a R η K hfibre hf hv hM hC hbound hV hcov

end Dynamics

end LinearPointwiseFull.ConditionalBesselDynamics

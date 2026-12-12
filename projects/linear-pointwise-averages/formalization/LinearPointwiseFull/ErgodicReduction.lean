module

public import LinearPointwiseFull.RealReduction
public import LinearPointwiseFull.AverageAlgebra
public import LinearPointwiseFull.ExternalPublished

@[expose] public section

/-!
# Reduction to ergodic standard Borel systems

Convergence of the genuine multiple averages is a measurable event, by the
countable Cauchy criterion in a complete metric space. Consequently a Markov
kernel barycentre passes componentwise almost-everywhere convergence back to
the original measure. Those statements are proved without an ergodic
decomposition assumption.

The final reductions use exactly the separately registered, published
Varadarajan ergodic-decomposition input. The analytic convergence statement
on ergodic systems remains an explicit hypothesis; this file does not prove
or postulate that statement. All inputs are measurable and bounded at every
point, so the same input hypotheses hold on component measures even when
these measures are singular with respect to the original measure.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory

namespace LinearPointwiseFull

variable {X : Type*} [MeasurableSpace X]

theorem measurable_integerIterate (T : X ≃ᵐ X) (k : ℤ) :
    Measurable (integerIterate T k) := by
  cases k with
  | ofNat n => exact T.measurable.iterate n
  | negSucc n => exact T.symm.measurable.iterate (n + 1)

theorem measurable_multipleAverage (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (f : Fin d → X → ℂ)
    (hf : ∀ j, Measurable (f j)) (N : ℕ) :
    Measurable (multipleAverage T a f N) := by
  change Measurable (fun x => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
    ∏ j : Fin d, f j (integerIterate T (a j * (n + 1 : ℕ)) x))
  apply measurable_const.mul
  apply Finset.measurable_fun_sum
  intro n _
  apply Finset.measurable_fun_prod
  intro j _
  exact (hf j).comp (measurable_integerIterate T _)

theorem measurable_realMultipleAverage (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (hr : ∀ j, Measurable (r j)) (N : ℕ) :
    Measurable (realMultipleAverage T a r N) := by
  change Measurable (fun x => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
    ∏ j : Fin d, r j (integerIterate T (a j * (n + 1 : ℕ)) x))
  apply measurable_const.mul
  apply Finset.measurable_fun_sum
  intro n _
  apply Finset.measurable_fun_prod
  intro j _
  exact (hr j).comp (measurable_integerIterate T _)

theorem measurableSet_multipleAverage_converges (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (f : Fin d → X → ℂ) (hf : ∀ j, Measurable (f j)) :
    MeasurableSet {x | ∃ L : ℂ,
      Tendsto (fun N : ℕ => multipleAverage T a f N x) atTop (𝓝 L)} :=
  MeasureTheory.measurableSet_exists_tendsto (measurable_multipleAverage T a f hf)

theorem measurableSet_realMultipleAverage_converges (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j)) :
    MeasurableSet {x | ∃ L : ℝ,
      Tendsto (fun N : ℕ => realMultipleAverage T a r N x) atTop (𝓝 L)} :=
  MeasureTheory.measurableSet_exists_tendsto (measurable_realMultipleAverage T a r hr)

/-- Disintegration of the actual measurable convergence event. No Markov or
ergodicity assumptions are needed for this kernel identity. -/
theorem convergesAE_kernel_iff {Z : Type*} [MeasurableSpace Z]
    (κ : Kernel Z X) (ρ : Measure Z) (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (f : Fin d → X → ℂ) (hf : ∀ j, Measurable (f j)) :
    ConvergesAE (κ ∘ₘ ρ) T a f ↔ ∀ᵐ z ∂ρ, ConvergesAE (κ z) T a f :=
  Measure.ae_comp_iff (measurableSet_multipleAverage_converges T a f hf)

theorem realConvergesAE_kernel_iff {Z : Type*} [MeasurableSpace Z]
    (κ : Kernel Z X) (ρ : Measure Z) (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j)) :
    RealConvergesAE (κ ∘ₘ ρ) T a r ↔ ∀ᵐ z ∂ρ, RealConvergesAE (κ z) T a r :=
  Measure.ae_comp_iff (measurableSet_realMultipleAverage_converges T a r hr)

theorem convergesAE_of_kernel_barycentre {Z : Type*} [MeasurableSpace Z]
    (κ : Kernel Z X) (ρ : Measure Z) {μ : Measure X} (hμ : κ ∘ₘ ρ = μ)
    (T : X ≃ᵐ X) {d : ℕ} (a : Fin d → ℤ) (f : Fin d → X → ℂ)
    (hf : ∀ j, Measurable (f j)) (h : ∀ᵐ z ∂ρ, ConvergesAE (κ z) T a f) :
    ConvergesAE μ T a f := by
  rw [← hμ]
  exact (convergesAE_kernel_iff κ ρ T a f hf).mpr h

theorem realConvergesAE_of_kernel_barycentre {Z : Type*} [MeasurableSpace Z]
    (κ : Kernel Z X) (ρ : Measure Z) {μ : Measure X} (hμ : κ ∘ₘ ρ = μ)
    (T : X ≃ᵐ X) {d : ℕ} (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (hr : ∀ j, Measurable (r j)) (h : ∀ᵐ z ∂ρ, RealConvergesAE (κ z) T a r) :
    RealConvergesAE μ T a r := by
  rw [← hμ]
  exact (realConvergesAE_kernel_iff κ ρ T a r hr).mpr h

/-- The remaining analytic convergence problem restricted to ergodic systems.
This is a proposition used as an explicit hypothesis, not an axiom or a theorem. -/
def ErgodicBoundedRealPointwiseStatement (X : Type*) [MeasurableSpace X] : Prop :=
  ∀ (μ : Measure X), IsProbabilityMeasure μ →
    ∀ (T : X ≃ᵐ X), Ergodic T μ →
      ∀ (d : ℕ) (a : Fin d → ℤ) (r : Fin d → X → ℝ) (C : NNReal),
        (∀ j, Measurable (r j)) → (∀ j x, ‖r j x‖ ≤ (C : ℝ)) →
          RealConvergesAE μ T a r

/-- A further reduced analytic core, containing only positive-length tuples
of pairwise distinct nonzero integer slopes. It remains an explicit premise. -/
def ErgodicDistinctBoundedRealPointwiseStatement (X : Type*) [MeasurableSpace X] : Prop :=
  ∀ (μ : Measure X), IsProbabilityMeasure μ →
    ∀ (T : X ≃ᵐ X), Ergodic T μ →
      ∀ (d : ℕ) (a : Fin d → ℤ) (r : Fin d → X → ℝ) (C : NNReal),
        0 < d → Function.Injective a → (∀ j, a j ≠ 0) →
          (∀ j, Measurable (r j)) → (∀ j x, ‖r j x‖ ≤ (C : ℝ)) →
            RealConvergesAE μ T a r

/-- The already proved finite slope grouping and real-input expansion reduce
the ergodic core to distinct nonzero slopes. No decomposition input is used
in this algebraic reduction. -/
theorem ergodicBoundedRealPointwiseStatement_of_distinct
    (hcore : ErgodicDistinctBoundedRealPointwiseStatement X) :
    ErgodicBoundedRealPointwiseStatement X := by
  intro μ hprob T hT d a r C hr hbound
  apply (realConvergesAE_iff T a r).mpr
  apply convergesAE_of_distinct_nonzero_slopes T ?_ a (fun j x => (r j x : ℂ)) ?_
  · intro m b g hm hbinj hnonzero hg
    apply convergesAE_of_bounded_measurable_inputs T hT.toMeasurePreserving b ?_ g hg
    intro f D hf hfbound
    apply convergesAE_of_realInputs T b f
    intro ε
    apply hcore μ hprob T hT m b (realInputs f ε) D hm hbinj hnonzero
      (measurable_realInputs f hf ε)
    intro j x
    exact (norm_realInputs_le f ε j x).trans (hfbound j x)
  · intro j
    apply memLp_top_of_bound
      (Complex.continuous_ofReal.measurable.comp (hr j)).aestronglyMeasurable (C : ℝ)
    exact Eventually.of_forall (fun x => by
      simpa only [Function.comp_apply, Complex.norm_real] using hbound j x)

/-- Varadarajan supplies the decomposition only. Convergence on its ergodic
components is the explicit hypothesis, and the passage to the barycentre is
the preceding proved measurable-event theorem. -/
theorem boundedRealPointwiseStatement_of_ergodic [StandardBorelSpace X]
    (hcore : ErgodicBoundedRealPointwiseStatement X) :
    BoundedRealPointwiseStatement X := by
  intro μ hprob T hT d a r C hr hbound
  let : IsProbabilityMeasure μ := hprob
  obtain ⟨κ, hMarkov, hbar, hErgodic⟩ :=
    Published.varadarajan_ergodic_decomposition μ T hT
  let : IsMarkovKernel κ := hMarkov
  apply realConvergesAE_of_kernel_barycentre κ μ hbar T a r hr
  filter_upwards [hErgodic] with z hz
  exact hcore (κ z) inferInstance T hz d a r C hr hbound

/-- The complete standardization, representative, real-input, and ergodic
reduction. The target still quantifies over arbitrary probability spaces,
complex `MemLp∞` inputs, and all integer slopes. -/
theorem fullPointwiseStatement_of_standard_ergodic_bounded_real
    (hcore : ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y],
      ErgodicBoundedRealPointwiseStatement Y) : FullPointwiseStatement X := by
  apply fullPointwiseStatement_of_standard_bounded_real
  intro Y _ _
  exact boundedRealPointwiseStatement_of_ergodic (hcore Y)

/-- The original arbitrary-space, arbitrary-slope complex target follows
from the explicitly stated standard Borel, ergodic, real bounded core for
distinct nonzero signed slopes. The order-zero case and all slope
normalization are proved by the imported algebraic reductions. -/
theorem fullPointwiseStatement_of_standard_ergodic_distinct_bounded_real
    (hcore : ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y],
      ErgodicDistinctBoundedRealPointwiseStatement Y) : FullPointwiseStatement X := by
  apply fullPointwiseStatement_of_standard_ergodic_bounded_real
  intro Y _ _
  exact ergodicBoundedRealPointwiseStatement_of_distinct (hcore Y)

end LinearPointwiseFull

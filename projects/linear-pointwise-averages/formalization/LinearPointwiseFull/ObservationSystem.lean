module

public import LinearPointwiseFull.CenteredKernelInputs
public import LinearPointwiseFull.ConditionalCorrelation
public import LinearPointwiseFull.DifferencedRank

/-!
# The actual systems entering the repeated-observation induction

These data contain the spaces, measures, factor maps and joining kernels
from the rank lemma. The two mathematical hypotheses are the conditional
Bessel-closure property for centered inputs and the relative mixing
correlation condition. No testing-average conclusion is a field.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators ProbabilityTheory Topology
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.SelectedExtension
open LinearPointwiseFull.ConditionalCorrelation
open LinearPointwiseFull.SharedObservation

namespace LinearPointwiseFull.RepeatedObservation

universe uX uZ uY uP

variable {X : Type uX} {Z : Type uZ} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X]

/-- The actual L² vector of a bounded kernel output. -/
theorem memLp_boundedKernelAverage (μ : Measure X) [IsProbabilityMeasure μ]
    {Y : Type*} [MeasurableSpace Y] (K : Kernel X Y) [IsMarkovKernel K]
    (g : Y → ℝ) (hg : Measurable g) (hgb : ∀ y, ‖g y‖ ≤ 1) :
    MemLp (kernelAverage K g) 2 μ :=
  MemLp.of_bound (stronglyMeasurable_kernelAverage K hg.stronglyMeasurable).aestronglyMeasurable
    1 (ae_of_all μ (norm_kernelAverage_le_one K g hgb))

structure ObservationSystem (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (T : X ≃ᵐ X) where
  Y : Type uY
  P : Type uP
  [measurableY : MeasurableSpace Y]
  [standardY : StandardBorelSpace Y]
  [nonemptyY : Nonempty Y]
  [measurableP : MeasurableSpace P]
  [standardP : StandardBorelSpace P]
  [nonemptyP : Nonempty P]
  slope : ℤ
  slope_ne_zero : slope ≠ 0
  mass : Measure Y
  [mass_probability : IsProbabilityMeasure mass]
  action : Y ≃ᵐ Y
  baseAction : P ≃ᵐ P
  factor : Y → P
  factor_measurable : Measurable factor
  action_preserving : MeasurePreserving action mass mass
  factor_semiconj : Function.Semiconj factor action baseAction
  kernel : Kernel X Y
  [kernel_markov : IsMarkovKernel kernel]
  kernel_marginal : kernel ∘ₘ μ = mass
  joining_preserving : MeasurePreserving (Prod.map (integerIterate T slope) action)
    (μ ⊗ₘ kernel) (μ ⊗ₘ kernel)
  centered_bessel : ∀ (g : Y → ℝ) (hg : Measurable g) (hgb : ∀ y, ‖g y‖ ≤ 1),
    factorAverage mass factor g =ᵐ[mass.map factor] 0 →
      (memLp_boundedKernelAverage μ kernel g hg hgb).toLp (kernelAverage kernel g) ∈
        besselClosure μ π T slope
  relative_mixing : ∀ (g : Y → ℝ) (hg : Measurable g) (hgb : ∀ y, ‖g y‖ ≤ 1),
    factorAverage mass factor g =ᵐ[mass.map factor] 0 →
      ∀ c : ℤ, c ≠ 0 →
        Tendsto (fun H => (∑ v ∈ Finset.range H,
          correlationSquare mass factor action g (c * (v + 1 : ℕ))) / (H : ℝ)) atTop (𝓝 0)

attribute [instance] ObservationSystem.measurableY ObservationSystem.standardY
  ObservationSystem.nonemptyY ObservationSystem.measurableP ObservationSystem.standardP
  ObservationSystem.nonemptyP ObservationSystem.mass_probability ObservationSystem.kernel_markov

end LinearPointwiseFull.RepeatedObservation

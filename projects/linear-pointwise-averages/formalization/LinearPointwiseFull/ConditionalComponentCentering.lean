module

public import LinearPointwiseFull.ConditionalComponents
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Conditional centering on a normalized base component

Restricting to a measurable base set and multiplying the measure by a finite
normalizing constant preserves the actual base conditional expectation.
The statements apply both to real and complex functions, and more generally
to functions with values in a complete real normed space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace LinearPointwiseFull.ConditionalComponentCentering

open ConditionalJoinings ConditionalComponents

variable {X Z E : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem condExp_scaled_restrict_eq
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (F : Set Z) (hF : MeasurableSet F) (c : ℝ≥0∞)
    [IsFiniteMeasure (c • μ.restrict (π ⁻¹' F))]
    (f : X → E) (hf : Integrable f μ) (hfc : Integrable f (c • μ.restrict (π ⁻¹' F))) :
    (c • μ.restrict (π ⁻¹' F))[f | (inferInstance : MeasurableSpace Z).comap π]
      =ᵐ[c • μ.restrict (π ⁻¹' F)] μ[f | (inferInstance : MeasurableSpace Z).comap π] := by
  let μc := c • μ.restrict (π ⁻¹' F)
  have hsmall : μc ≪ μ :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left c
  have hκ := conditionalLaw_scaled_restrict μ π hπ F hF c
  rw [← scaled_restrict_map_factor μ π hπ F hF c] at hκ
  have hκx := ae_of_ae_map hπ.aemeasurable hκ
  filter_upwards [conditionalLaw_condExp μc π hπ hfc,
    hsmall.ae_eq (conditionalLaw_condExp μ π hπ hf), hκx] with x hx hc hxκ
  rw [hx, hc, hxκ]

theorem condExp_scaled_restrict_eq_of_integrable
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (F : Set Z) (hF : MeasurableSet F) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (f : X → E) (hf : Integrable f μ) :
    (c • μ.restrict (π ⁻¹' F))[f | (inferInstance : MeasurableSpace Z).comap π]
      =ᵐ[c • μ.restrict (π ⁻¹' F)] μ[f | (inferInstance : MeasurableSpace Z).comap π] := by
  letI : IsFiniteMeasure (c • μ.restrict (π ⁻¹' F)) := Measure.smul_finite _ hc
  exact condExp_scaled_restrict_eq μ π hπ F hF c f hf (hf.restrict.smul_measure hc)

theorem condExp_scaled_restrict_eq_zero
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (F : Set Z) (hF : MeasurableSet F) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (f : X → E) (hf : Integrable f μ)
    (hzero : μ[f | (inferInstance : MeasurableSpace Z).comap π] =ᵐ[μ] 0) :
    (c • μ.restrict (π ⁻¹' F))[f | (inferInstance : MeasurableSpace Z).comap π]
      =ᵐ[c • μ.restrict (π ⁻¹' F)] 0 := by
  have hsmall : c • μ.restrict (π ⁻¹' F) ≪ μ :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left c
  exact (condExp_scaled_restrict_eq_of_integrable μ π hπ F hF c hc f hf).trans
    (hsmall.ae_eq hzero)

theorem condExp_scaled_restrict_eq_zero_of_memLp_two
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (F : Set Z) (hF : MeasurableSet F) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (f : X → E) (hf : MemLp f 2 μ)
    (hzero : μ[f | (inferInstance : MeasurableSpace Z).comap π] =ᵐ[μ] 0) :
    (c • μ.restrict (π ⁻¹' F))[f | (inferInstance : MeasurableSpace Z).comap π]
      =ᵐ[c • μ.restrict (π ⁻¹' F)] 0 :=
  condExp_scaled_restrict_eq_zero μ π hπ F hF c hc f (hf.integrable one_le_two) hzero

end LinearPointwiseFull.ConditionalComponentCentering

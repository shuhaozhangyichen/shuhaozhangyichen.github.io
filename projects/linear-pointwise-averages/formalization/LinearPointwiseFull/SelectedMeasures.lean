module

public import LinearPointwiseFull.SelectedExtension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Actual weighted measures used for selected laws

The weight may depend measurably on the initial point.  Normalization is
required separately at each initial point.  The resulting measure, its mass,
and its test integrals are constructed here from the weighted product measure.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace LinearPointwiseFull.SelectedMeasures

variable {Time Y X : Type*} [MeasurableSpace Time] [MeasurableSpace Y]
  [MeasurableSpace X]

noncomputable def weightedMeasure (τ : Measure Time) (μ : Measure Y)
    (w : Time × Y → ℝ≥0) : Measure (Time × Y) :=
  (τ.prod μ).withDensity (fun ty => (w ty : ℝ≥0∞))

noncomputable def selectedMeasure (τ : Measure Time) (μ : Measure Y)
    (w : Time × Y → ℝ≥0) (sample : Time × Y → X) : Measure X :=
  (weightedMeasure τ μ w).map sample

theorem weightedMeasure_isProbabilityMeasure
    (τ : Measure Time) [SFinite τ] (μ : Measure Y) [IsProbabilityMeasure μ]
    (w : Time × Y → ℝ≥0) (hw : Measurable w)
    (hnorm : ∀ y, (∫⁻ t, (w (t, y) : ℝ≥0∞) ∂τ) = 1) :
    IsProbabilityMeasure (weightedMeasure τ μ w) := by
  constructor
  rw [weightedMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_prod_symm _ hw.coe_nnreal_ennreal.aemeasurable]
  simp_rw [hnorm]
  simp

theorem selectedMeasure_isProbabilityMeasure
    (τ : Measure Time) [SFinite τ] (μ : Measure Y) [IsProbabilityMeasure μ]
    (w : Time × Y → ℝ≥0) (hw : Measurable w)
    (hnorm : ∀ y, (∫⁻ t, (w (t, y) : ℝ≥0∞) ∂τ) = 1)
    (sample : Time × Y → X) (hsample : Measurable sample) :
    IsProbabilityMeasure (selectedMeasure τ μ w sample) := by
  let : IsProbabilityMeasure (weightedMeasure τ μ w) :=
    weightedMeasure_isProbabilityMeasure τ μ w hw hnorm
  unfold selectedMeasure
  infer_instance

/-- The finite selected integral in the order used in the manuscript.
Integrability follows from the normalized weight and the bounded test. -/
theorem integral_selectedMeasure
    (τ : Measure Time) [SFinite τ] (μ : Measure Y) [IsProbabilityMeasure μ]
    (w : Time × Y → ℝ≥0) (hw : Measurable w)
    (hnorm : ∀ y, (∫⁻ t, (w (t, y) : ℝ≥0∞) ∂τ) = 1)
    (sample : Time × Y → X) (hsample : Measurable sample)
    (F : X → ℝ) (hF : Measurable F) {C : ℝ} (hFb : ∀ x, ‖F x‖ ≤ C) :
    (∫ x, F x ∂selectedMeasure τ μ w sample) =
      ∫ t, ∫ y, (w (t, y) : ℝ) * F (sample (t, y)) ∂μ ∂τ := by
  let : IsProbabilityMeasure (weightedMeasure τ μ w) :=
    weightedMeasure_isProbabilityMeasure τ μ w hw hnorm
  have hFi : Integrable (F ∘ sample) (weightedMeasure τ μ w) :=
    Integrable.of_bound (hF.comp hsample).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ty => hFb (sample ty))
  have hwi : Integrable (fun ty => (w ty : ℝ) * F (sample ty)) (τ.prod μ) := by
    simpa only [NNReal.smul_def, smul_eq_mul, Function.comp_apply] using
      (integrable_withDensity_iff_integrable_smul hw).mp hFi
  rw [selectedMeasure, integral_map hsample.aemeasurable hF.aestronglyMeasurable]
  change (∫ ty, F (sample ty) ∂(τ.prod μ).withDensity (fun ty => (w ty : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul hw]
  simpa only [NNReal.smul_def, smul_eq_mul] using integral_prod _ hwi

/-- Mapping an actual selected measure commutes with a measurable factor. -/
theorem map_selectedMeasure {Z : Type*} [MeasurableSpace Z]
    (τ : Measure Time) (μ : Measure Y) (w : Time × Y → ℝ≥0)
    (sample : Time × Y → X) (hsample : Measurable sample)
    (p : X → Z) (hp : Measurable p) :
    (selectedMeasure τ μ w sample).map p =
      selectedMeasure τ μ w (p ∘ sample) := by
  exact Measure.map_map hp hsample

end LinearPointwiseFull.SelectedMeasures

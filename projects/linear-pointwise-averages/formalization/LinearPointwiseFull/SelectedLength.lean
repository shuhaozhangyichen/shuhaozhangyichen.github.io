module

public import LinearPointwiseFull.SelectedMeasures
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace LinearPointwiseFull.SelectedMeasures

variable {Y : Type*} [MeasurableSpace Y]

/-- The manuscript's exact initial-point dependent averaging weight. -/
noncomputable def lengthWeight (L : Y → ℝ≥0) (ty : ℝ × Y) : ℝ≥0 :=
  if 0 ≤ ty.1 ∧ ty.1 ≤ (L ty.2 : ℝ) then (L ty.2)⁻¹ else 0

theorem measurable_lengthWeight (L : Y → ℝ≥0) (hL : Measurable L) :
    Measurable (lengthWeight L) := by
  exact ((hL.comp measurable_snd).inv).ite
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst ((hL.comp measurable_snd).coe_nnreal_real)))
    measurable_const

theorem lintegral_lengthWeight (L : Y → ℝ≥0) (hL : ∀ y, L y ≠ 0) (y : Y) :
    (∫⁻ t, (lengthWeight L (t, y) : ℝ≥0∞)) = 1 := by
  have heq : (fun t => (lengthWeight L (t, y) : ℝ≥0∞)) =
      (Set.Icc (0 : ℝ) (L y : ℝ)).indicator
        (fun _ => (((L y)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
    funext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) (L y : ℝ)
    · simp [lengthWeight, Set.mem_Icc.mp ht, ht]
    · have ht' : ¬ (0 ≤ t ∧ t ≤ (L y : ℝ)) := ht
      simp only [lengthWeight, if_neg ht', Set.indicator_of_notMem ht, ENNReal.coe_zero]
  rw [heq, lintegral_indicator measurableSet_Icc, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ]
  simp only [Set.univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.coe_mul, inv_mul_cancel₀ (hL y)]
  rfl

theorem lengthSelectedMeasure_isProbabilityMeasure
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (L : Y → ℝ≥0) (hL : Measurable L) (hLpos : ∀ y, L y ≠ 0)
    {X : Type*} [MeasurableSpace X]
    (sample : ℝ × Y → X) (hsample : Measurable sample) :
    IsProbabilityMeasure (selectedMeasure volume μ (lengthWeight L) sample) :=
  selectedMeasure_isProbabilityMeasure volume μ (lengthWeight L)
    (measurable_lengthWeight L hL) (lintegral_lengthWeight L hLpos) sample hsample

end LinearPointwiseFull.SelectedMeasures

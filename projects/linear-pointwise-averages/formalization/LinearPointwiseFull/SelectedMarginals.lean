module

public import LinearPointwiseFull.SelectedMeasures
public import LinearPointwiseFull.SelectedLength
public import LinearPointwiseFull.SelectedLaw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Marginals of actual selected measures

The initial-point dependent weight is retained throughout the integral. The
dominating bound is derived from its pointwise normalization.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace LinearPointwiseFull.SelectedMarginals

open SelectedMeasures

variable {Time Y X : Type*} [MeasurableSpace Time] [MeasurableSpace Y]
  [MeasurableSpace X]

noncomputable def weightedTimeAverage (τ : Measure Time) (w : Time × Y → ℝ≥0)
    (sample : Time × Y → X) (F : X → ℝ) (y : Y) : ℝ :=
  ∫ t, (w (t, y) : ℝ) * F (sample (t, y)) ∂τ

theorem stronglyMeasurable_weightedTimeAverage
    (τ : Measure Time) [SFinite τ] (w : Time × Y → ℝ≥0) (hw : Measurable w)
    (sample : Time × Y → X) (hsample : Measurable sample)
    (F : X → ℝ) (hF : Measurable F) :
    StronglyMeasurable (weightedTimeAverage τ w sample F) := by
  have hm : Measurable (fun ty => (w ty : ℝ) * F (sample ty)) :=
    hw.coe_nnreal_real.mul (hF.comp hsample)
  exact hm.stronglyMeasurable.integral_prod_left'

theorem norm_weightedTimeAverage_le
    (τ : Measure Time) (w : Time × Y → ℝ≥0) (hw : Measurable w)
    (hnorm : ∀ y, (∫⁻ t, (w (t, y) : ℝ≥0∞) ∂τ) = 1)
    (sample : Time × Y → X) (_hsample : Measurable sample)
    (F : X → ℝ) (_hF : Measurable F) {C : ℝ} (hFb : ∀ x, ‖F x‖ ≤ C) (y : Y) :
    ‖weightedTimeAverage τ w sample F y‖ ≤ C := by
  let κ : Measure Time := τ.withDensity (fun t => (w (t, y) : ℝ≥0∞))
  have hwy : Measurable (fun t => w (t, y)) := hw.comp measurable_prodMk_right
  let : IsProbabilityMeasure κ := by
    constructor
    change (τ.withDensity (fun t => (w (t, y) : ℝ≥0∞))) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hnorm y
  have heq : (∫ t, F (sample (t, y)) ∂κ) = weightedTimeAverage τ w sample F y := by
    change (∫ t, F (sample (t, y)) ∂τ.withDensity (fun t => (w (t, y) : ℝ≥0∞))) = _
    rw [integral_withDensity_eq_integral_smul hwy]
    rfl
  rw [← heq]
  simpa using norm_integral_le_of_norm_le_const
    (μ := κ) (Filter.Eventually.of_forall (fun t => hFb (sample (t, y))))

theorem integral_selectedMeasure_symm
    (τ : Measure Time) [SFinite τ] (μ : Measure Y) [IsProbabilityMeasure μ]
    (w : Time × Y → ℝ≥0) (hw : Measurable w)
    (hnorm : ∀ y, (∫⁻ t, (w (t, y) : ℝ≥0∞) ∂τ) = 1)
    (sample : Time × Y → X) (hsample : Measurable sample)
    (F : X → ℝ) (hF : Measurable F) {C : ℝ} (hFb : ∀ x, ‖F x‖ ≤ C) :
    (∫ x, F x ∂selectedMeasure τ μ w sample) =
      ∫ y, weightedTimeAverage τ w sample F y ∂μ := by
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
  simpa only [NNReal.smul_def, smul_eq_mul, weightedTimeAverage] using integral_prod_symm _ hwi

/-- Actual selected measures inherit a one-function pointwise time-average
limit, even when each normalized time weight depends on the initial point. -/
theorem tendsto_integral_selectedMeasure
    (τ : Measure Time) [SFinite τ] (μ : Measure Y) [IsProbabilityMeasure μ]
    (w : ℕ → Time × Y → ℝ≥0) (hw : ∀ n, Measurable (w n))
    (hnorm : ∀ n y, (∫⁻ t, (w n (t, y) : ℝ≥0∞) ∂τ) = 1)
    (sample : Time × Y → X) (hsample : Measurable sample)
    (F : X → ℝ) (hF : Measurable F) {C : ℝ} (hFb : ∀ x, ‖F x‖ ≤ C)
    (g : Y → ℝ)
    (havg : ∀ᵐ y ∂μ, Tendsto (fun n => weightedTimeAverage τ (w n) sample F y)
      atTop (𝓝 (g y))) :
    Tendsto (fun n => ∫ x, F x ∂selectedMeasure τ μ (w n) sample) atTop (𝓝 (∫ y, g y ∂μ)) := by
  have heq (n : ℕ) := integral_selectedMeasure_symm τ μ (w n) (hw n) (hnorm n)
    sample hsample F hF hFb
  simp_rw [heq]
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (stronglyMeasurable_weightedTimeAverage τ (w n) (hw n) sample hsample F hF).aestronglyMeasurable)
    (integrable_const C) ?_ havg
  intro n
  exact Filter.Eventually.of_forall (fun y => norm_weightedTimeAverage_le τ (w n) (hw n)
    (hnorm n) sample hsample F hF hFb y)

/-- The ordinary one-function real-time average, before selecting its length. -/
noncomputable def timeAverage (sample : ℝ × Y → X) (F : X → ℝ)
    (a : ℝ≥0) (y : Y) : ℝ :=
  (a : ℝ)⁻¹ * ∫ t in Set.Icc (0 : ℝ) (a : ℝ), F (sample (t, y))

omit [MeasurableSpace Y] [MeasurableSpace X] in
/-- The concrete density used by the selected measure is exactly the ordinary
time average evaluated at the initial-point dependent length. -/
theorem weightedTimeAverage_lengthWeight
    (L : Y → ℝ≥0) (sample : ℝ × Y → X) (F : X → ℝ) (y : Y) :
    weightedTimeAverage volume (lengthWeight L) sample F y =
      timeAverage sample F (L y) y := by
  have heq : (fun t : ℝ => (lengthWeight L (t, y) : ℝ) * F (sample (t, y))) =
      fun t => (L y : ℝ)⁻¹ * (Set.Icc (0 : ℝ) (L y : ℝ)).indicator
        (fun t => F (sample (t, y))) t := by
    funext t
    by_cases ht : 0 ≤ t ∧ t ≤ (L y : ℝ)
    · simp [lengthWeight, ht, Set.mem_Icc]
    · simp [lengthWeight, ht, Set.mem_Icc]
  unfold weightedTimeAverage
  rw [heq, integral_const_mul, integral_indicator measurableSet_Icc]
  rfl

/-- A full-length single-function ergodic limit remains valid for measurable
lengths depending on the initial point, after integrating the actual selected
measure. The single-function limit, not a selected-law limit, is the input. -/
theorem tendsto_integral_lengthSelectedMeasure_of_timeAverage
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂μ, Tendsto (fun n => L n y) atTop atTop)
    (sample : ℝ × Y → X) (hsample : Measurable sample)
    (F : X → ℝ) (hF : Measurable F) {C : ℝ} (hFb : ∀ x, ‖F x‖ ≤ C)
    (g : Y → ℝ)
    (htime : ∀ᵐ y ∂μ, Tendsto (fun a : ℝ≥0 => timeAverage sample F a y)
      atTop (𝓝 (g y))) :
    Tendsto (fun n => ∫ x, F x ∂selectedMeasure volume μ (lengthWeight (L n)) sample)
      atTop (𝓝 (∫ y, g y ∂μ)) := by
  apply tendsto_integral_selectedMeasure volume μ (fun n => lengthWeight (L n))
    (fun n => measurable_lengthWeight _ (hLm n))
    (fun n => lintegral_lengthWeight _ (hLp n)) sample hsample F hF hFb g
  filter_upwards [hLinf, htime] with y hLy hty
  simpa only [weightedTimeAverage_lengthWeight, Function.comp_def] using hty.comp hLy

/-- Construction of the manuscript's actual selected law from the ordinary
single-function time-average theorem for each coordinate. The input includes
the correct integral of that one-function limit. -/
theorem exists_lengthSelected_law
    {ι : Type*} [Fintype ι] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂μ, Tendsto (fun n => L n y) atTop atTop)
    (sample : ℝ × Y → (ι → X)) (hsample : Measurable sample)
    (ν : ι → ProbabilityMeasure X)
    (htime : ∀ (i : ι) (u : X → ℝ), Measurable u →
      (∃ C : ℝ, ∀ x, |u x| ≤ C) →
      ∃ g : Y → ℝ,
        (∀ᵐ y ∂μ, Tendsto (fun a : ℝ≥0 => timeAverage sample (fun x => u (x i)) a y)
          atTop (𝓝 (g y))) ∧ (∫ y, g y ∂μ) = ∫ x, u x ∂(ν i : Measure X)) :
    ∃ (φ : ℕ → ℕ) (νlim : ProbabilityMeasure (ι → X)), StrictMono φ ∧
      (∀ i, (νlim : Measure (ι → X)).map (fun x => x i) = (ν i : Measure X)) ∧
      ∀ (f : ι → X → ℝ), (∀ i, Measurable (f i)) →
        (∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) →
        Tendsto (fun n => ∫ x, SelectedLaw.slotProduct f x
          ∂selectedMeasure volume μ (lengthWeight (L (φ n))) sample) atTop
          (𝓝 (∫ x, SelectedLaw.slotProduct f x ∂(νlim : Measure (ι → X)))) := by
  let μs : ℕ → ProbabilityMeasure (ι → X) := fun n =>
    ⟨selectedMeasure volume μ (lengthWeight (L n)) sample,
      lengthSelectedMeasure_isProbabilityMeasure μ (L n) (hLm n) (hLp n) sample hsample⟩
  have hmarg : ∀ (i : ι) (u : X → ℝ), Measurable u →
      (∃ C : ℝ, ∀ x, |u x| ≤ C) →
      Tendsto (fun n => ∫ x, u (x i) ∂(μs n : Measure (ι → X))) atTop
        (𝓝 (∫ x, u x ∂(ν i : Measure X))) := by
    intro i u hu hb
    obtain ⟨g, hg, hgint⟩ := htime i u hu hb
    obtain ⟨C, hC⟩ := hb
    have ht := tendsto_integral_lengthSelectedMeasure_of_timeAverage μ L hLm hLp hLinf
      sample hsample (fun x => u (x i)) (hu.comp (measurable_pi_apply i))
      (fun x => by simpa only [Real.norm_eq_abs] using hC (x i)) g hg
    simpa [μs, hgint] using ht
  exact SelectedLaw.exists_selected_law μs ν hmarg

end LinearPointwiseFull.SelectedMarginals

module

public import LinearPointwiseFull.SelectedMarginals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# The actual interval-translation estimate for selected measures

The selected length is held fixed at the initial point while the integration
interval is translated. The resulting boundary error therefore applies to
lengths depending measurably on that point.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace LinearPointwiseFull.SelectedBoundary

open SelectedMeasures SelectedMarginals SelectedLaw

theorem intervalIntegrable_of_unit_bound (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ t, |f t| ≤ 1) (a b : ℝ) : IntervalIntegrable f volume a b := by
  have hi : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b := intervalIntegrable_const
  exact hi.mono_fun' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => by simpa only [Real.norm_eq_abs] using hb t))

/-- Translating a finite interval changes a unit-bounded average by at most
the two endpoint pieces, regardless of the sign or size of the translation. -/
theorem abs_interval_shift_sub_le
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ t, |f t| ≤ 1) (a s : ℝ) :
    |(∫ t in (0 : ℝ)..a, f (t + s)) - ∫ t in (0 : ℝ)..a, f t| ≤ 2 * |s| := by
  have hInt := intervalIntegrable_of_unit_bound f hf hb
  rw [intervalIntegral.integral_comp_add_right, zero_add,
    intervalIntegral.integral_interval_sub_interval_comm' (hInt s (a + s)) (hInt 0 a) (hInt s 0)]
  have h₁ : |∫ t in a..a + s, f t| ≤ |s| := by
    simpa only [Real.norm_eq_abs, one_mul, add_sub_cancel_left] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := f) (C := 1) (a := a) (b := a + s)
        (fun t ht => by simpa only [Real.norm_eq_abs] using hb t))
  have h₂ : |∫ t in (0 : ℝ)..s, f t| ≤ |s| := by
    simpa only [Real.norm_eq_abs, one_mul, sub_zero] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := f) (C := 1) (a := 0) (b := s)
        (fun t ht => by simpa only [Real.norm_eq_abs] using hb t))
  have ht : |(∫ t in a..a + s, f t) - ∫ t in (0 : ℝ)..s, f t| ≤
      |∫ t in a..a + s, f t| + |∫ t in (0 : ℝ)..s, f t| := by
    simpa using abs_sub_le (∫ t in a..a + s, f t) 0 (∫ t in (0 : ℝ)..s, f t)
  linarith

theorem timeAverage_eq_intervalIntegral
    {Y X : Type*} (sample : ℝ × Y → X) (F : X → ℝ) (a : ℝ≥0) (y : Y) :
    timeAverage sample F a y =
      (a : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(a : ℝ), F (sample (t, y)) := by
  rw [timeAverage, intervalIntegral.integral_of_le a.coe_nonneg, integral_Icc_eq_integral_Ioc]

theorem abs_timeAverage_shift_sub_le
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (sample : ℝ × Y → X) (hsample : Measurable sample)
    (F : X → ℝ) (hF : Measurable F) (hb : ∀ x, |F x| ≤ 1)
    (a : ℝ≥0) (y : Y) (s : ℝ) :
    |timeAverage (fun ty => sample (ty.1 + s, ty.2)) F a y - timeAverage sample F a y| ≤
      2 * |s| / (a : ℝ) := by
  have hf : Measurable (fun t : ℝ => F (sample (t, y))) :=
    hF.comp (hsample.comp measurable_prodMk_right)
  rw [timeAverage_eq_intervalIntegral, timeAverage_eq_intervalIntegral,
    ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr a.coe_nonneg)]
  calc
    _ ≤ (a : ℝ)⁻¹ * (2 * |s|) := mul_le_mul_of_nonneg_left
      (abs_interval_shift_sub_le (fun t => F (sample (t, y))) hf
        (fun t => hb (sample (t, y))) (a : ℝ) s) (inv_nonneg.mpr a.coe_nonneg)
    _ = _ := by ring

theorem abs_timeAverage_action_sub_le
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (sample : ℝ × Y → X) (hsample : Measurable sample)
    (R : X → X) (s : ℝ)
    (hequiv : ∀ t y, sample (t + s, y) = R (sample (t, y)))
    (F : X → ℝ) (hF : Measurable F) (hb : ∀ x, |F x| ≤ 1)
    (a : ℝ≥0) (y : Y) :
    |timeAverage sample (F ∘ R) a y - timeAverage sample F a y| ≤ 2 * |s| / (a : ℝ) := by
  have heq : timeAverage sample (F ∘ R) a y =
      timeAverage (fun ty => sample (ty.1 + s, ty.2)) F a y := by
    unfold timeAverage
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => by simp only [Function.comp_apply, hequiv])
  rw [heq]
  exact abs_timeAverage_shift_sub_le sample hsample F hF hb a y s

/-- The exact selected density satisfies the finite flow-translation estimate.
The lower length bound is uniform; the selected length itself need not be. -/
theorem abs_integral_lengthSelectedMeasure_action_sub_le
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (L : Y → ℝ≥0) (hLm : Measurable L) (hLp : ∀ y, L y ≠ 0)
    (M : ℝ) (hM : 0 < M) (hML : ∀ y, M ≤ (L y : ℝ))
    (sample : ℝ × Y → X) (hsample : Measurable sample)
    (R : X → X) (hR : Measurable R) (s : ℝ)
    (hequiv : ∀ t y, sample (t + s, y) = R (sample (t, y)))
    (F : X → ℝ) (hF : Measurable F) (hb : ∀ x, |F x| ≤ 1) :
    |(∫ x, F (R x) ∂selectedMeasure volume μ (lengthWeight L) sample) -
      ∫ x, F x ∂selectedMeasure volume μ (lengthWeight L) sample| ≤ 2 * |s| / M := by
  have hw := measurable_lengthWeight L hLm
  have hn := lintegral_lengthWeight L hLp
  have hFb : ∀ x, ‖F x‖ ≤ 1 := fun x => by simpa only [Real.norm_eq_abs] using hb x
  have hFRb : ∀ x, ‖(F ∘ R) x‖ ≤ 1 := fun x => hFb (R x)
  have heqA := integral_selectedMeasure_symm volume μ (lengthWeight L) hw hn sample hsample
    (F ∘ R) (hF.comp hR) hFRb
  simp only [Function.comp_apply] at heqA
  rw [heqA, integral_selectedMeasure_symm volume μ (lengthWeight L) hw hn sample hsample F hF hFb]
  have hA : Integrable (weightedTimeAverage volume (lengthWeight L) sample (F ∘ R)) μ :=
    Integrable.of_bound
      (stronglyMeasurable_weightedTimeAverage volume _ hw sample hsample _ (hF.comp hR)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => norm_weightedTimeAverage_le volume _ hw hn
        sample hsample _ (hF.comp hR) hFRb y)
  have hB : Integrable (weightedTimeAverage volume (lengthWeight L) sample F) μ :=
    Integrable.of_bound
      (stronglyMeasurable_weightedTimeAverage volume _ hw sample hsample F hF).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => norm_weightedTimeAverage_le volume _ hw hn
        sample hsample F hF hFb y)
  rw [← integral_sub hA hB]
  have hp (y : Y) :
      ‖weightedTimeAverage volume (lengthWeight L) sample (F ∘ R) y -
        weightedTimeAverage volume (lengthWeight L) sample F y‖ ≤ 2 * |s| / M := by
    rw [Real.norm_eq_abs, weightedTimeAverage_lengthWeight, weightedTimeAverage_lengthWeight]
    apply (abs_timeAverage_action_sub_le sample hsample R s hequiv F hF hb (L y) y).trans
    exact div_le_div_of_nonneg_left (by positivity) hM (hML y)
  simpa [Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hp)

/-- Invariance of a genuine selected limit follows from the flow sampling
identity and a growing uniform lower bound for the selected lengths. -/
theorem measurePreserving_lengthSelectedLimit
    {ι Y X : Type*} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace X]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (M : ℕ → ℝ) (hM : ∀ n, 0 < M n) (hMinf : Tendsto M atTop atTop)
    (hML : ∀ n y, M n ≤ (L n y : ℝ))
    (sample : ℝ × Y → (ι → X)) (hsample : Measurable sample)
    (νlim : Measure (ι → X)) [IsFiniteMeasure νlim]
    (hlim : ∀ (f : ι → X → ℝ), (∀ i, Measurable (f i)) → (∀ i x, |f i x| ≤ 1) →
      Tendsto (fun n => ∫ x, slotProduct f x
        ∂selectedMeasure volume μ (lengthWeight (L n)) sample) atTop
        (𝓝 (∫ x, slotProduct f x ∂νlim)))
    (S : ι → X → X) (hS : ∀ i, Measurable (S i)) (s : ℝ)
    (hequiv : ∀ t y, sample (t + s, y) = coordinateAction S (sample (t, y))) :
    MeasurePreserving (coordinateAction S) νlim νlim := by
  apply measurePreserving_of_selected_limits
    (fun n => selectedMeasure volume μ (lengthWeight (L n)) sample) νlim hlim S hS
    (fun n => 2 * |s| / M n) (hMinf.const_div_atTop (2 * |s|))
  intro f hf hb n
  exact abs_integral_lengthSelectedMeasure_action_sub_le μ (L n) (hLm n) (hLp n)
    (M n) (hM n) (hML n) sample hsample (coordinateAction S)
    (measurable_coordinateAction S hS) s hequiv (slotProduct f) (measurable_slotProduct f hf)
    (abs_slotProduct_le_one f hb)

/-- Full selected-law construction for real-time samples: the finite measures
are the actual length-selected densities, one subsequence serves every bounded
measurable slot product, and its law is invariant for every real flow time.
Only the ordinary one-function time-average theorem is taken as an input. -/
theorem exists_flow_invariant_lengthSelected_law
    {ι Y X : Type*} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n))
    (M : ℕ → ℝ) (hM : ∀ n, 0 < M n) (hMinf : Tendsto M atTop atTop)
    (hML : ∀ n y, M n ≤ (L n y : ℝ))
    (sample : ℝ × Y → (ι → X)) (hsample : Measurable sample)
    (ν : ι → ProbabilityMeasure X)
    (htime : ∀ (i : ι) (u : X → ℝ), Measurable u →
      (∃ C : ℝ, ∀ x, |u x| ≤ C) →
      ∃ g : Y → ℝ,
        (∀ᵐ y ∂μ, Tendsto (fun a : ℝ≥0 => timeAverage sample (fun x => u (x i)) a y)
          atTop (𝓝 (g y))) ∧ (∫ y, g y ∂μ) = ∫ x, u x ∂(ν i : Measure X))
    (S : ℝ → ι → X → X) (hS : ∀ s i, Measurable (S s i))
    (hequiv : ∀ s t y, sample (t + s, y) = coordinateAction (S s) (sample (t, y))) :
    ∃ (φ : ℕ → ℕ) (νlim : ProbabilityMeasure (ι → X)), StrictMono φ ∧
      (∀ i, (νlim : Measure (ι → X)).map (fun x => x i) = (ν i : Measure X)) ∧
      (∀ s, MeasurePreserving (coordinateAction (S s))
        (νlim : Measure (ι → X)) (νlim : Measure (ι → X))) ∧
      ∀ (f : ι → X → ℝ), (∀ i, Measurable (f i)) →
        (∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) →
        Tendsto (fun n => ∫ x, slotProduct f x
          ∂selectedMeasure volume μ (lengthWeight (L (φ n))) sample) atTop
          (𝓝 (∫ x, slotProduct f x ∂(νlim : Measure (ι → X)))) := by
  have hLp (n : ℕ) (y : Y) : L n y ≠ 0 := by
    intro heq
    have h := (hM n).trans_le (hML n y)
    simp [heq] at h
  have hLinf : ∀ᵐ y ∂μ, Tendsto (fun n => L n y) atTop atTop := by
    apply Filter.Eventually.of_forall
    intro y
    exact NNReal.tendsto_coe_atTop.mp (tendsto_atTop_mono (fun n => hML n y) hMinf)
  obtain ⟨φ, νlim, hφ, hm, hlim⟩ :=
    exists_lengthSelected_law μ L hLm hLp hLinf sample hsample ν htime
  refine ⟨φ, νlim, hφ, hm, ?_, hlim⟩
  intro s
  apply measurePreserving_lengthSelectedLimit μ (fun n => L (φ n))
    (fun n => hLm (φ n)) (fun n => hLp (φ n)) (M ∘ φ)
    (fun n => hM (φ n)) (hMinf.comp hφ.tendsto_atTop)
    (fun n => hML (φ n)) sample hsample (νlim : Measure (ι → X))
    (fun f hf hb => hlim f hf (fun i => ⟨1, hb i⟩)) (S s) (hS s) s (hequiv s)

end LinearPointwiseFull.SelectedBoundary

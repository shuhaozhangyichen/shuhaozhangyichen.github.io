module

public import LinearPointwiseFull.SelectedBlocks

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace LinearPointwiseFull.SelectedBlockIntegration

open FlowAverages SelectedBlocks SelectedMeasures SelectedMarginals SelectedBoundary

variable {Y : Type*} [MeasurableSpace Y]

noncomputable def phaseIntegral (h : ℝ) (F : ℝ × Y → ℝ) (y : Y) : ℝ :=
  h⁻¹ * ∫ s in (0 : ℝ)..h, F (s, y)

theorem measurable_phaseIntegral (h : ℝ) (hh : 0 ≤ h)
    (F : ℝ × Y → ℝ) (hF : Measurable F) : Measurable (phaseIntegral h F) := by
  change Measurable (fun y => h⁻¹ * ∫ s in (0 : ℝ)..h, F (s, y))
  simp only [intervalIntegral.integral_of_le hh]
  exact measurable_const.mul hF.stronglyMeasurable.integral_prod_left'.measurable

theorem norm_phaseIntegral_le_one (h : ℝ) (hh : 0 < h)
    (F : ℝ × Y → ℝ) (hF : ∀ sy, ‖F sy‖ ≤ 1) (y : Y) :
    ‖phaseIntegral h F y‖ ≤ 1 := by
  rw [phaseIntegral, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
  calc
    _ ≤ h⁻¹ * (1 * |h - 0|) := mul_le_mul_of_nonneg_left
      (by
        simpa only [Real.norm_eq_abs] using
          (abs_intervalIntegral_le (fun s => F (s, y))
            (fun s => by simpa only [Real.norm_eq_abs] using hF (s, y)) 0 h))
      (inv_nonneg.mpr hh.le)
    _ = 1 := by simp [abs_of_pos hh, ne_of_gt hh]

theorem integral_phaseIntegral_eq (μ : Measure Y) [IsProbabilityMeasure μ]
    (h : ℝ) (hh : 0 ≤ h) (F : ℝ × Y → ℝ) (hF : Measurable F)
    (hb : ∀ sy, ‖F sy‖ ≤ 1) :
    (∫ y, phaseIntegral h F y ∂μ) =
      h⁻¹ * ∫ s in (0 : ℝ)..h, ∫ y, F (s, y) ∂μ := by
  have hi : Integrable F ((volume.restrict (Set.Ioc (0 : ℝ) h)).prod μ) :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ hb)
  simp only [phaseIntegral, integral_const_mul, intervalIntegral.integral_of_le hh]
  congr 1
  exact (integral_integral_swap (f := fun s y => F (s, y)) hi).symm

/-- Phasewise convergence of the genuine block integrals can be integrated
over a whole phase interval. Joint measurability and the unit bound supply
both Fubini and dominated convergence. -/
theorem tendsto_integral_phaseIntegral_zero (μ : Measure Y) [IsProbabilityMeasure μ]
    (h : ℝ) (hh : 0 < h) (F : ℕ → ℝ × Y → ℝ)
    (hF : ∀ l, Measurable (F l)) (hb : ∀ l sy, ‖F l sy‖ ≤ 1)
    (ht : ∀ s ∈ Set.Icc (0 : ℝ) h,
      Tendsto (fun l => ∫ y, F l (s, y) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun l => ∫ y, phaseIntegral h (F l) y ∂μ) atTop (𝓝 0) := by
  have ht' : Tendsto
      (fun l => ∫ s in Set.Ioc (0 : ℝ) h, ∫ y, F l (s, y) ∂μ) atTop (𝓝 0) := by
    have hlim : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) h),
        Tendsto (fun l => ∫ y, F l (s, y) ∂μ) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact ht s ⟨hs.1.le, hs.2⟩
    have hv := tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
      (fun l => (hF l).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      (integrable_const 1) (fun l => ae_of_all _ (fun s => by
        simpa using norm_integral_le_of_norm_le_const (μ := μ)
          (ae_of_all μ (fun y => hb l (s, y))))) hlim
    simpa only [integral_zero] using hv
  have hv := ht'.const_mul h⁻¹
  simpa only [mul_zero, integral_phaseIntegral_eq μ h hh.le _ (hF _) (hb _),
    intervalIntegral.integral_of_le hh.le] using hv

/-- Continuous selected averages inherit vanishing from complete blocks.
The length is allowed to depend measurably on the initial point; the only
size input is the uniform lower bound `M l → ∞`. -/
theorem tendsto_selectedAverage_zero_of_blocks
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (H : ℝ × Y → ℝ) (hH : Measurable H) (hHb : ∀ ty, ‖H ty‖ ≤ 1)
    (h : ℝ) (hh : 0 < h)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ l, Measurable (L l))
    (M : ℕ → ℝ) (hM : ∀ l, 0 < M l) (hMinf : Tendsto M atTop atTop)
    (hML : ∀ l y, M l ≤ (L l y : ℝ))
    (F : ℕ → ℝ × Y → ℝ) (hF : ∀ l, Measurable (F l))
    (hFb : ∀ l sy, ‖F l sy‖ ≤ 1)
    (heq : ∀ l y, phaseIntegral h (F l) y =
      blockAverage (fun t => H (t, y)) h ⌊(L l y : ℝ) / h⌋₊)
    (ht : ∀ s ∈ Set.Icc (0 : ℝ) h,
      Tendsto (fun l => ∫ y, F l (s, y) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun l => ∫ y,
      weightedTimeAverage volume (lengthWeight (L l)) id H y ∂μ) atTop (𝓝 0) := by
  have hLp (l : ℕ) (y : Y) : L l y ≠ 0 := by
    have hp : (0 : ℝ) < L l y := (hM l).trans_le (hML l y)
    exact_mod_cast ne_of_gt hp
  let A : ℕ → Y → ℝ := fun l =>
    weightedTimeAverage volume (lengthWeight (L l)) id H
  let B : ℕ → Y → ℝ := fun l => phaseIntegral h (F l)
  have hAi (l : ℕ) : Integrable (A l) μ :=
    Integrable.of_bound
      (stronglyMeasurable_weightedTimeAverage volume _
        (measurable_lengthWeight (L l) (hLm l)) id measurable_id H hH).aestronglyMeasurable 1
      (ae_of_all μ (fun y => norm_weightedTimeAverage_le volume _
        (measurable_lengthWeight (L l) (hLm l)) (lintegral_lengthWeight (L l) (hLp l))
        id measurable_id H hH hHb y))
  have hBi (l : ℕ) : Integrable (B l) μ :=
    Integrable.of_bound (measurable_phaseIntegral h hh.le (F l) (hF l)).aestronglyMeasurable
      1 (ae_of_all μ (norm_phaseIntegral_le_one h hh (F l) (hFb l)))
  have herr : ∀ᶠ l in atTop, ‖(∫ y, A l y ∂μ) - ∫ y, B l y ∂μ‖ ≤ 2 * h / M l := by
    filter_upwards [hMinf.eventually (eventually_ge_atTop h)] with l hl
    rw [← integral_sub (hAi l) (hBi l)]
    have hp (y : Y) : ‖A l y - B l y‖ ≤ 2 * h / M l := by
      have hLpos : (0 : ℝ) < L l y := (hM l).trans_le (hML l y)
      have hm : 0 < ⌊(L l y : ℝ) / h⌋₊ := Nat.floor_pos.mpr
        ((one_le_div hh).mpr (hl.trans (hML l y)))
      dsimp only [A, B]
      rw [weightedTimeAverage_lengthWeight, timeAverage_eq_intervalIntegral, heq,
        Real.norm_eq_abs]
      have hv := abs_intervalAverage_sub_blockAverage_le (fun t => H (t, y))
        (hH.comp measurable_prodMk_right)
        (fun t => by simpa only [Real.norm_eq_abs] using hHb (t, y))
        h (L l y : ℝ) hh hLpos hm
      simp only [id_eq] at *
      convert hv.trans (div_le_div_of_nonneg_left (by positivity) (hM l) (hML l y)) using 1
      congr 2
      ring
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ hp)
  have hdiff : Tendsto (fun l => (∫ y, A l y ∂μ) - ∫ y, B l y ∂μ)
      atTop (𝓝 0) :=
    squeeze_zero_norm' herr (hMinf.const_div_atTop (2 * h))
  have hB := tendsto_integral_phaseIntegral_zero μ h hh F hF hFb ht
  have hv := hdiff.add hB
  simpa only [A, B, sub_add_cancel, add_zero] using hv

end LinearPointwiseFull.SelectedBlockIntegration

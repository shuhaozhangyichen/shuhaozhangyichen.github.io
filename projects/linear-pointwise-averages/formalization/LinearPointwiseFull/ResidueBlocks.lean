module

public import LinearPointwiseFull.DiscreteResidues
public import LinearPointwiseFull.SelectedBlockIntegration
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Passing from residue identities to selected interval averages

A selected interval is cut at its last multiple of the common denominator B.
On each complete block, its integral is the phase integral of the discrete
sum of the B residue classes. This comparison uses a uniform lower bound on
the selected lengths and allows them to vary measurably with the anchor.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace LinearPointwiseFull.ResidueBlocks

open DiscreteResidues SelectedBlockIntegration SelectedBlocks SelectedMeasures
  SelectedMarginals SelectedBoundary

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

private noncomputable def strip (H : ℝ × Y → ℝ) (B : ℕ) (M : Y → ℕ) (sy : ℝ × Y) : ℝ :=
  avg (B * M sy.2) fun j => H ((j : ℝ) + sy.1, sy.2)

private theorem measurable_strip (H : ℝ × Y → ℝ) (hH : Measurable H)
    (B : ℕ) (M : Y → ℕ) (hM : Measurable M) : Measurable (strip H B M) :=
  measurable_avg (fun sy : ℝ × Y => B * M sy.2) (measurable_const.mul (hM.comp measurable_snd))
    (fun j sy => H ((j : ℝ) + sy.1, sy.2))
    (fun _ => hH.comp ((measurable_const.add measurable_fst).prodMk measurable_snd))

omit [MeasurableSpace Y] in
private theorem norm_strip (H : ℝ × Y → ℝ) (hHb : ∀ ty, ‖H ty‖ ≤ 1)
    (B : ℕ) (M : Y → ℕ) (sy : ℝ × Y) : ‖strip H B M sy‖ ≤ 1 :=
  norm_avg_le _ _ (fun _ => hHb _)

private theorem strip_eq_block (H : ℝ × Y → ℝ) (hH : Measurable H) (hHb : ∀ ty, ‖H ty‖ ≤ 1)
    (B : ℕ) (M : Y → ℕ) (y : Y) :
    phaseIntegral 1 (strip H B M) y = blockAverage (fun t => H (t,y)) B (M y) := by
  let f : ℝ → ℝ := fun t => H (t,y)
  have hf : Measurable f := hH.comp measurable_prodMk_right
  have hb (t : ℝ) : |f t| ≤ 1 := by simpa only [Real.norm_eq_abs] using hHb (t,y)
  have he : phaseIntegral 1 (strip H B M) y = blockAverage f 1 (B * M y) := by
    simp only [phaseIntegral, strip, avg, blockAverage, f, mul_one]
  rw [he, blockAverage_eq f hf hb, blockAverage_eq f hf hb, Nat.cast_mul, mul_one, mul_comm]

private theorem integral_strip (μ : Measure Y) [IsProbabilityMeasure μ]
    (H : ℝ × Y → ℝ) (hH : Measurable H) (hHb : ∀ ty, ‖H ty‖ ≤ 1)
    (B : ℕ) (M : Y → ℕ) (hM : Measurable M) (s : ℝ) :
    (∫ y, strip H B M (s,y) ∂μ) =
      avg B (fun t => ∫ y, avg (M y) (fun n => H (((B*n+t : ℕ) : ℝ)+s,y)) ∂μ) := by
  let u (t n : ℕ) (y : Y) := H (((B*n+t : ℕ) : ℝ)+s,y)
  have hi (t : ℕ) : Integrable (fun y => avg (M y) (fun n => u t n y)) μ :=
    integrable_avg μ M hM (u t) (fun n => hH.comp measurable_prodMk_left)
      (fun n y => hHb _)
  rw [← integral_avg μ B (fun t y => avg (M y) (fun n => u t n y)) hi]
  apply integral_congr_ae
  exact ae_of_all _ fun y => (avg_residues B (M y) (fun j => H ((j : ℝ)+s,y))).symm

/-- The same missing terminal interval estimate applies to both sides of
the residue identity, including the change of normalizing factor. -/
private theorem cut_bound (μ : Measure Y) [IsProbabilityMeasure μ]
    (H : ℝ × Y → ℝ) (hH : Measurable H) (hHb : ∀ ty, ‖H ty‖ ≤ 1)
    (L : Y → ℝ≥0) (hL : Measurable L) (K : ℝ) (hmin : ∀ y, K ≤ (L y : ℝ))
    (B : ℕ) (hB : 0 < B) (hBK : (B : ℝ) ≤ K) :
    ‖(∫ y, weightedTimeAverage volume (lengthWeight L) id H y ∂μ) -
      ∫ y, phaseIntegral 1 (strip H B (fun v => ⌊(L v : ℝ) / B⌋₊)) y ∂μ‖ ≤ 2 * B / K := by
  let M (y : Y) := ⌊(L y : ℝ) / B⌋₊
  have hM : Measurable M := (hL.coe_nnreal_real.div_const (B : ℝ)).nat_floor
  have hBr : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hK : 0 < K := hBr.trans_le hBK
  have hLp (y : Y) : L y ≠ 0 := by
    have ha : (0 : ℝ) < L y := hK.trans_le (hmin y)
    exact_mod_cast ha.ne'
  have hi : Integrable (weightedTimeAverage volume (lengthWeight L) id H) μ :=
    Integrable.of_bound (stronglyMeasurable_weightedTimeAverage volume _
      (measurable_lengthWeight L hL) id measurable_id H hH).aestronglyMeasurable 1
      (ae_of_all μ (norm_weightedTimeAverage_le volume _
        (measurable_lengthWeight L hL) (lintegral_lengthWeight L hLp) id measurable_id H hH hHb))
  have hj : Integrable (phaseIntegral 1 (strip H B M)) μ :=
    Integrable.of_bound (measurable_phaseIntegral 1 zero_le_one _
      (measurable_strip H hH B M hM)).aestronglyMeasurable 1
      (ae_of_all μ (norm_phaseIntegral_le_one 1 zero_lt_one _ (norm_strip H hHb B M)))
  rw [← integral_sub hi hj]
  have hp (y : Y) : ‖weightedTimeAverage volume (lengthWeight L) id H y -
      phaseIntegral 1 (strip H B M) y‖ ≤ 2 * B / K := by
    have hm : 0 < ⌊(L y : ℝ) / B⌋₊ := Nat.floor_pos.mpr
      ((one_le_div hBr).mpr (hBK.trans (hmin y)))
    rw [weightedTimeAverage_lengthWeight, timeAverage_eq_intervalIntegral,
      strip_eq_block H hH hHb, Real.norm_eq_abs, ← div_eq_inv_mul]
    exact (abs_intervalAverage_sub_blockAverage_le (fun t => H (t, y))
      (hH.comp measurable_prodMk_right)
      (fun t => by simpa only [Real.norm_eq_abs] using hHb (t, y)) (B : ℝ)
      (L y : ℝ) hBr (hK.trans_le (hmin y)) hm).trans
      (div_le_div_of_nonneg_left (by positivity) hK (hmin y))
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ hp)

/-- At a fixed phase, combine equalities of the selected discrete averages
over all residue classes. Integration over one unit interval recovers the
complete blocks. The two omitted tails contribute at most 4B/K. -/
theorem tendsto_sub_of_residues
    (μ : Measure Y) [IsProbabilityMeasure μ] (ρ : Measure Z) [IsProbabilityMeasure ρ]
    (p : Z → Y) (hp : Measurable p)
    (H : ℝ × Y → ℝ) (hH : Measurable H) (hHb : ∀ ty, ‖H ty‖ ≤ 1)
    (V : ℝ × Z → ℝ) (hV : Measurable V) (hVb : ∀ tz, ‖V tz‖ ≤ 1)
    (L : ℕ → Y → ℝ≥0) (hL : ∀ l, Measurable (L l))
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hmin : ∀ l y, K l ≤ (L l y : ℝ))
    (B : ℕ) (hB : 0 < B)
    (hres : ∀ (M : Y → ℕ), Measurable M → ∀ (s : ℝ) (t : ℕ),
      (∫ z, avg (M (p z)) (fun n => V (((B*n+t : ℕ) : ℝ)+s,z)) ∂ρ) =
        ∫ y, avg (M y) (fun n => H (((B*n+t : ℕ) : ℝ)+s,y)) ∂μ) :
    Tendsto (fun l =>
      (∫ z, weightedTimeAverage volume (lengthWeight (L l ∘ p)) id V z ∂ρ) -
        ∫ y, weightedTimeAverage volume (lengthWeight (L l)) id H y ∂μ) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (hK.const_div_atTop (4 * (B : ℝ)))
  filter_upwards [hK.eventually_ge_atTop (B : ℝ)] with l hl
  let M (y : Y) := ⌊(L l y : ℝ) / B⌋₊
  have hM : Measurable M := ((hL l).coe_nnreal_real.div_const (B : ℝ)).nat_floor
  have he (s : ℝ) : (∫ z, strip V B (M ∘ p) (s,z) ∂ρ) =
      ∫ y, strip H B M (s,y) ∂μ := by
    rw [integral_strip ρ V hV hVb B _ (hM.comp hp), integral_strip μ H hH hHb B M hM]
    exact congrArg (avg B) (funext (hres M hM s))
  have heq : (∫ z, phaseIntegral 1 (strip V B (M ∘ p)) z ∂ρ) =
      ∫ y, phaseIntegral 1 (strip H B M) y ∂μ := by
    rw [integral_phaseIntegral_eq ρ 1 zero_le_one _
      (measurable_strip V hV B _ (hM.comp hp)) (norm_strip V hVb B _),
      integral_phaseIntegral_eq μ 1 zero_le_one _
      (measurable_strip H hH B M hM) (norm_strip H hHb B M)]
    simp_rw [he]
  have hv := cut_bound ρ V hV hVb (L l ∘ p) ((hL l).comp hp)
    (K l) (fun z => hmin l (p z)) B hB hl
  have hh := cut_bound μ H hH hHb (L l) (hL l) (K l) (hmin l) B hB hl
  change ‖_ - ∫ z, phaseIntegral 1 (strip V B (M ∘ p)) z ∂ρ‖ ≤ _ at hv
  rw [heq] at hv
  have hsum := add_le_add hv hh
  have hd := (norm_sub_le _ _).trans hsum
  rw [sub_sub_sub_cancel_right] at hd
  exact hd.trans_eq (by ring)

end LinearPointwiseFull.ResidueBlocks

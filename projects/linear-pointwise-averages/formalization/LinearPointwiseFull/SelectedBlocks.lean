module

public import LinearPointwiseFull.FlowAverages
public import LinearPointwiseFull.SelectedSampling

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology

namespace LinearPointwiseFull.SelectedBlocks

open FlowAverages SelectedSampling

noncomputable def blockAverage (f : ℝ → ℝ) (h : ℝ) (m : ℕ) : ℝ :=
  h⁻¹ * ∫ s in (0 : ℝ)..h,
    (m : ℝ)⁻¹ * ∑ n ∈ Finset.range m, f ((n : ℝ) * h + s)

theorem blockAverage_eq (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ t, |f t| ≤ 1) (h : ℝ) (m : ℕ) :
    blockAverage f h m = (∫ t in (0 : ℝ)..((m : ℝ) * h), f t) / ((m : ℝ) * h) := by
  have hi := intervalIntegrable_of_bound f hf hb
  unfold blockAverage
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum (s := Finset.range m)
    (f := fun n : ℕ => fun s : ℝ => f ((n : ℝ) * h + s))
    (fun n _ => intervalIntegrable_of_bound _
      (hf.comp (measurable_const.add measurable_id)) (fun s => hb _) 0 h)]
  have hs (n : ℕ) : (∫ s in (0 : ℝ)..h, f ((n : ℝ) * h + s)) =
      ∫ t in ((n : ℝ) * h)..(((n + 1 : ℕ) : ℝ) * h), f t := by
    rw [show (fun s : ℝ => f ((n : ℝ) * h + s)) =
      (fun s => f (s + (n : ℝ) * h)) by ext s; rw [add_comm]]
    rw [intervalIntegral.integral_comp_add_right f ((n : ℝ) * h)]
    congr 1 <;> push_cast <;> ring
  simp_rw [hs]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun n : ℕ => (n : ℝ) * h) (n := m)
    (fun n _ => hi ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h))
  simp only [Nat.cast_zero, zero_mul] at hsum
  rw [hsum]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem abs_normalized_integral_sub_le (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ t, |f t| ≤ 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |(∫ t in (0 : ℝ)..b, f t) / b - (∫ t in (0 : ℝ)..a, f t) / a| ≤
      2 * (b - a) / b := by
  have hbpos : 0 < b := ha.trans_le hab
  have hi := intervalIntegrable_of_bound f hf hb
  let A := ∫ t in (0 : ℝ)..a, f t
  let B := ∫ t in (0 : ℝ)..b, f t
  have hA : |A| ≤ a := by
    simpa only [sub_zero, abs_of_pos ha, one_mul] using abs_intervalIntegral_le f hb 0 a
  have hdiff : |B - A| ≤ b - a := by
    dsimp [A, B]
    rw [intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)]
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab), one_mul] using
      abs_intervalIntegral_le f hb a b
  have hdiv : |A / a| ≤ 1 := by
    rw [abs_div, abs_of_pos ha]
    exact (div_le_one ha).mpr hA
  have hcoef : |a / b - 1| = (b - a) / b := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hbpos).mpr hab))]
    field_simp
    ring
  change |B / b - A / a| ≤ _
  calc
    _ = |(B - A) / b + (a / b - 1) * (A / a)| := by
      congr 1
      field_simp
      ring
    _ ≤ |(B - A) / b| + |(a / b - 1) * (A / a)| := abs_add_le _ _
    _ = |B - A| / b + ((b - a) / b) * |A / a| := by
      rw [abs_div, abs_of_pos hbpos, abs_mul, hcoef]
    _ ≤ (b - a) / b + ((b - a) / b) * 1 := by
      gcongr
    _ = _ := by ring

/-- Replacing a selected interval by all of its complete h-blocks, including
the normalization change, has the actual boundary error 2h/L. -/
theorem abs_intervalAverage_sub_blockAverage_le
    (f : ℝ → ℝ) (hf : Measurable f) (hb : ∀ t, |f t| ≤ 1)
    (h L : ℝ) (hh : 0 < h) (hL : 0 < L) (hm : 0 < ⌊L / h⌋₊) :
    |(∫ t in (0 : ℝ)..L, f t) / L - blockAverage f h ⌊L / h⌋₊| ≤ 2 * h / L := by
  have hmreal : (0 : ℝ) < ⌊L / h⌋₊ := by exact_mod_cast hm
  have hfloor : (⌊L / h⌋₊ : ℝ) * h ≤ L :=
    (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hL.le hh.le))
  have hnext : L < ((⌊L / h⌋₊ : ℝ) + 1) * h :=
    (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (L / h))
  rw [blockAverage_eq f hf hb]
  exact (abs_normalized_integral_sub_le f hf hb (mul_pos hmreal hh) hfloor).trans
    (by gcongr; linarith)

theorem dyadicBlockLength_lower (c h : ℝ) (hc : 1 ≤ c) (hh : 0 < h)
    (k l : ℕ) : dyadicBlockLength 1 h l ≤ dyadicBlockLength c h (k + l) := by
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ hh.le
  have hp : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ (k + l) := by
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left l k)
  calc
    1 * (2 : ℝ) ^ l = (2 : ℝ) ^ l := one_mul _
    _ ≤ (2 : ℝ) ^ (k + l) := hp
    _ ≤ c * (2 : ℝ) ^ (k + l) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k + l)]

theorem dyadicBlockLength_tendsto_atTop (h : ℝ) (hh : 0 < h) :
    Tendsto (dyadicBlockLength 1 h) atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  simpa only [one_mul, div_eq_mul_inv] using
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      (inv_pos.mpr hh)

end LinearPointwiseFull.SelectedBlocks

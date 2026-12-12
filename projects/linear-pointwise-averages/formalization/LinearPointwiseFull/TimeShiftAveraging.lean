module

public import LinearPointwiseFull.ConditionalRankTest
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Exact boundary estimates for zero-extended averages

Positive shifts lose only the initial interval. All estimates have explicit
constants, so the fixed-shift error can be removed before the auxiliary
averaging length tends to infinity.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology
open LinearPointwiseFull.ConditionalRankTest

namespace LinearPointwiseFull.TimeShiftAveraging

/-- Switching between the natural and signed indexing of the same average. -/
theorem sum_integerInterval_eq_sum_range {A : Type*} [AddCommMonoid A]
    (m : ℕ) (f : ℤ → A) :
    (∑ n ∈ integerInterval m, f n) = ∑ n ∈ Finset.range m, f (n : ℤ) := by
  symm
  refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [integerInterval, Finset.mem_Ico, Finset.mem_range] at *
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast hn⟩
  · intro n hn k hk heq
    exact_mod_cast heq
  · intro z hz
    have hz' := Finset.mem_Ico.mp hz
    refine ⟨z.toNat, ?_, Int.toNat_of_nonneg hz'.1⟩
    simp only [Finset.mem_range]
    omega
  · intro n hn
    rfl

/-- Exact lost-boundary identity, including shifts longer than the window. -/
theorem sum_range_sub_sum_shift (m k : ℕ) (f : ℕ → ℝ)
    (hzero : ∀ n, m ≤ n → f n = 0) :
    (∑ n ∈ Finset.range m, f n) - (∑ n ∈ Finset.range m, f (n + k)) =
      ∑ n ∈ Finset.range k, f n := by
  have htail : (∑ n ∈ Finset.range k, f (m + n)) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    exact hzero _ (Nat.le_add_right _ _)
  have hmk := Finset.sum_range_add f m k
  have hkm := Finset.sum_range_add f k m
  rw [htail, add_zero] at hmk
  rw [Nat.add_comm k m, hmk] at hkm
  have hshift : (∑ n ∈ Finset.range m, f (k + n)) =
      ∑ n ∈ Finset.range m, f (n + k) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.add_comm k n]
  rw [hshift] at hkm
  linarith

/-- A normalized window shifted by `k` has error at most `k / m`. -/
theorem norm_average_sub_shift_le (m k : ℕ) (f : ℕ → ℝ)
    (hzero : ∀ n, m ≤ n → f n = 0) (hbound : ∀ n, ‖f n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.range m, f n) / (m : ℝ) -
      (∑ n ∈ Finset.range m, f (n + k)) / (m : ℝ)‖ ≤ (k : ℝ) / m := by
  rw [← sub_div, sum_range_sub_sum_shift m k f hzero, norm_div,
    Real.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    ‖∑ n ∈ Finset.range k, f n‖ ≤ ∑ n ∈ Finset.range k, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.range k, (1 : ℝ) :=
      Finset.sum_le_sum fun n hn => hbound n
    _ = k := by simp

/-- The signed-time version used for zero-extended rank tests. -/
theorem norm_integer_average_sub_shift_le (m k : ℕ) (f : ℤ → ℝ)
    (hzero : ∀ n : ℤ, (m : ℤ) ≤ n → f n = 0) (hbound : ∀ n, ‖f n‖ ≤ 1) :
    ‖(∑ n ∈ integerInterval m, f n) / (m : ℝ) -
      (∑ n ∈ integerInterval m, f (n + k)) / (m : ℝ)‖ ≤ (k : ℝ) / m := by
  rw [sum_integerInterval_eq_sum_range, sum_integerInterval_eq_sum_range]
  simpa only [Nat.cast_add] using norm_average_sub_shift_le m k
    (fun n => f (n : ℤ)) (fun n hn => hzero _ (by exact_mod_cast hn))
    (fun n => hbound _)

/-- Averaging the first `H` positive multiples of `q` gives the paper's
explicit `q H / m` boundary error. -/
theorem norm_average_sub_average_shifts_le (m q H : ℕ) (hH : 0 < H)
    (f : ℤ → ℝ) (hzero : ∀ n : ℤ, (m : ℤ) ≤ n → f n = 0)
    (hbound : ∀ n, ‖f n‖ ≤ 1) :
    ‖(∑ n ∈ integerInterval m, f n) / (m : ℝ) -
      (∑ l ∈ Finset.range H,
        (∑ n ∈ integerInterval m, f (n + q * (l + 1))) / (m : ℝ)) / (H : ℝ)‖ ≤
        ((q * H : ℕ) : ℝ) / m := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  let A := (∑ n ∈ integerInterval m, f n) / (m : ℝ)
  let B : ℕ → ℝ := fun l =>
    (∑ n ∈ integerInterval m, f (n + q * (l + 1))) / (m : ℝ)
  have heq : A - (∑ l ∈ Finset.range H, B l) / (H : ℝ) =
      (∑ l ∈ Finset.range H, (A - B l)) / (H : ℝ) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  change ‖A - (∑ l ∈ Finset.range H, B l) / (H : ℝ)‖ ≤ _
  rw [heq, norm_div, Real.norm_natCast]
  calc
    _ ≤ (∑ l ∈ Finset.range H, ‖A - B l‖) / (H : ℝ) :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hHR.le
    _ ≤ (∑ _l ∈ Finset.range H, ((q * H : ℕ) : ℝ) / m) / (H : ℝ) := by
      apply div_le_div_of_nonneg_right _ hHR.le
      apply Finset.sum_le_sum
      intro l hl
      have hlH : l + 1 ≤ H := Finset.mem_range.mp hl
      have hq : ((q * (l + 1) : ℕ) : ℝ) ≤ ((q * H : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left q hlH
      exact (norm_integer_average_sub_shift_le m (q * (l + 1)) f hzero hbound).trans
        (div_le_div_of_nonneg_right hq (Nat.cast_nonneg _))
    _ = ((q * H : ℕ) : ℝ) / m := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp


/-- A finite family of positive shifts, in the same finite-type indexing as
the shared-sample inequality. -/
theorem norm_average_sub_finite_shifts_le {L : Type*} [Fintype L]
    (m B : ℕ) (hL : 0 < Fintype.card L) (k : L → ℕ) (hk : ∀ l, k l ≤ B)
    (f : ℤ → ℝ) (hzero : ∀ n : ℤ, (m : ℤ) ≤ n → f n = 0)
    (hbound : ∀ n, ‖f n‖ ≤ 1) :
    ‖(∑ n ∈ integerInterval m, f n) / (m : ℝ) -
      (∑ l, (∑ n ∈ integerInterval m, f (n + k l)) / (m : ℝ)) /
        (Fintype.card L : ℝ)‖ ≤ (B : ℝ) / m := by
  have hLR : (0 : ℝ) < Fintype.card L := by exact_mod_cast hL
  let A := (∑ n ∈ integerInterval m, f n) / (m : ℝ)
  let D : L → ℝ := fun l => (∑ n ∈ integerInterval m, f (n + k l)) / (m : ℝ)
  have heq : A - (∑ l, D l) / (Fintype.card L : ℝ) =
      (∑ l, (A - D l)) / (Fintype.card L : ℝ) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  change ‖A - (∑ l, D l) / (Fintype.card L : ℝ)‖ ≤ _
  rw [heq, norm_div, Real.norm_natCast]
  calc
    _ ≤ (∑ l, ‖A - D l‖) / (Fintype.card L : ℝ) :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hLR.le
    _ ≤ (∑ _l : L, (B : ℝ) / m) / (Fintype.card L : ℝ) := by
      apply div_le_div_of_nonneg_right _ hLR.le
      apply Finset.sum_le_sum
      intro l hl
      exact (norm_integer_average_sub_shift_le m (k l) f hzero hbound).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hk l) (Nat.cast_nonneg _))
    _ = (B : ℝ) / m := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

/-- Squaring two averages bounded by one costs at most twice their error. -/
theorem sq_le_sq_add_twice_error {A B e : ℝ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (he : ‖A - B‖ ≤ e) :
    A ^ 2 ≤ B ^ 2 + 2 * e := by
  have hp : ‖A + B‖ ≤ 2 := (norm_add_le A B).trans (by linarith)
  have hs : ‖A ^ 2 - B ^ 2‖ ≤ 2 * e := by
    rw [show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring, norm_mul]
    calc
      _ ≤ ‖A - B‖ * 2 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ e * 2 := mul_le_mul_of_nonneg_right he (by norm_num)
      _ = 2 * e := mul_comm _ _
  have hab := (le_abs_self (A ^ 2 - B ^ 2)).trans hs
  linarith

/-- The boundary error tends to zero with the main averaging length,
while the number of shared observations is held fixed. -/
theorem fixed_shift_error_tendsto_zero (C : ℝ) :
    Tendsto (fun m : ℕ => C / (m : ℝ)) atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.const_div_atTop C

end LinearPointwiseFull.TimeShiftAveraging

module

public import Mathlib.Data.Nat.Dist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Finite double correlations from a Cesaro square bound

Each distance occurs at most twice in a fixed row. This gives a direct bound
for the actual double average, including its diagonal, and the diagonal is
then removed by a vanishing 1/H term. No rate of mixing is assumed.
-/

open Filter
open scoped Topology BigOperators

namespace LinearPointwiseFull.MixingCorrelationAverage

theorem sum_dist_row_le (H : ℕ) (i : Fin H) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    (∑ j : Fin H, a (Nat.dist i j)) ≤ 2 * ∑ v ∈ Finset.range H, a v := by
  classical
  let e : Fin H → Bool × Fin H := fun j =>
    (decide (j.val ≤ i.val), ⟨Nat.dist i j, by
      have hi := i.isLt
      have hj := j.isLt
      unfold Nat.dist
      omega⟩)
  have he : Function.Injective e := by
    intro j k h
    have hs := congrArg Prod.fst h
    have hd := congrArg (fun p : Bool × Fin H => p.2.val) h
    dsimp [e] at hs hd
    apply Fin.ext
    unfold Nat.dist at hd
    by_cases hj : j.val ≤ i.val <;> by_cases hk : k.val ≤ i.val
    · omega
    · simp [hj, hk] at hs
    · simp [hj, hk] at hs
    · omega
  calc
    _ ≤ ∑ p : Bool × Fin H, a p.2 := by
      apply Finset.sum_le_sum_of_injOn e he.injOn
        (Finset.subset_univ _)
      · intro j hj
        rfl
      · intro p hp hnot
        exact ha p.2
    _ = 2 * ∑ v : Fin H, a v := by
      rw [Fintype.sum_prod_type]
      simp
    _ = _ := by rw [Fin.sum_univ_eq_sum_range]

theorem sum_dist_pairs_le (H : ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    (∑ i : Fin H, ∑ j : Fin H, a (Nat.dist i j)) ≤
      (H : ℝ) * (2 * ∑ v ∈ Finset.range H, a v) := by
  calc
    _ ≤ ∑ _i : Fin H, (2 * ∑ v ∈ Finset.range H, a v) :=
      Finset.sum_le_sum fun i hi => sum_dist_row_le H i a ha
    _ = _ := by simp

theorem average_dist_pairs_le_sqrt (H : ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    (∑ i : Fin H, ∑ j : Fin H, a (Nat.dist i j)) / (H : ℝ) ^ 2 ≤
      2 * Real.sqrt ((∑ v ∈ Finset.range H, (a v) ^ 2) / (H : ℝ)) := by
  by_cases hH : H = 0
  · subst H
    simp
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH)
  have hCS : (∑ v ∈ Finset.range H, a v) ^ 2 ≤
      (∑ v ∈ Finset.range H, (a v) ^ 2) * (H : ℝ) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range H) a (fun _ => (1 : ℝ))
  have hAsq : ((∑ v ∈ Finset.range H, a v) / (H : ℝ)) ^ 2 ≤
      (∑ v ∈ Finset.range H, (a v) ^ 2) / (H : ℝ) := by
    rw [div_pow]
    apply (div_le_div_of_nonneg_right hCS (sq_nonneg (H : ℝ))).trans_eq
    field_simp
  have hS : 0 ≤ (∑ v ∈ Finset.range H, (a v) ^ 2) / (H : ℝ) := by positivity
  have hsqrt := Real.sq_sqrt hS
  have hsnonneg := Real.sqrt_nonneg ((∑ v ∈ Finset.range H, (a v) ^ 2) / (H : ℝ))
  have hAle : (∑ v ∈ Finset.range H, a v) / (H : ℝ) ≤
      Real.sqrt ((∑ v ∈ Finset.range H, (a v) ^ 2) / (H : ℝ)) := by
    nlinarith
  calc
    _ ≤ ((H : ℝ) * (2 * ∑ v ∈ Finset.range H, a v)) / (H : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (sum_dist_pairs_le H a ha) (sq_nonneg _)
    _ = 2 * ((∑ v ∈ Finset.range H, a v) / (H : ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hAle (by norm_num)

theorem tendsto_cesaro_zero_of_succ {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun H => (∑ v ∈ Finset.range H, a (v + 1)) / (H : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun H => (∑ v ∈ Finset.range H, a v) / (H : ℝ)) atTop (𝓝 0) := by
  have hconst : Tendsto (fun H : ℕ => a 0 / (H : ℝ)) atTop (𝓝 0) := by
    exact tendsto_const_div_atTop_nhds_zero_nat (a 0)
  apply squeeze_zero (fun H => div_nonneg
    (Finset.sum_nonneg fun v hv => ha v) (Nat.cast_nonneg H))
  · intro H
    have hs : (∑ v ∈ Finset.range H, a v) ≤ a 0 + ∑ v ∈ Finset.range H, a (v + 1) := by
      calc
        _ ≤ ∑ v ∈ Finset.range (H + 1), a v :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_succ H)) (fun v hv hv' => ha v)
        _ = _ := by rw [Finset.sum_range_succ']; ring
    simpa only [add_div] using div_le_div_of_nonneg_right hs (Nat.cast_nonneg H)
  · simpa using hconst.add h

/-- The unweighted double average needed after differencing tends to zero
from exactly the positive-time Cesaro square hypothesis. -/
theorem tendsto_average_dist_pairs_zero {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun H => (∑ v ∈ Finset.range H, (a (v + 1)) ^ 2) / (H : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun H => (∑ i : Fin H, ∑ j : Fin H, a (Nat.dist i j)) / (H : ℝ) ^ 2)
      atTop (𝓝 0) := by
  have hs := tendsto_cesaro_zero_of_succ (fun v => sq_nonneg (a v)) h
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hs
  rw [Real.sqrt_zero] at hsqrt
  apply squeeze_zero (fun H : ℕ => div_nonneg
    (Finset.sum_nonneg fun (i : Fin H) hi =>
      Finset.sum_nonneg fun (j : Fin H) hj => ha (Nat.dist i j))
    (sq_nonneg (H : ℝ))) (fun H => average_dist_pairs_le_sqrt H a ha)
  simpa using hsqrt.const_mul 2

end LinearPointwiseFull.MixingCorrelationAverage

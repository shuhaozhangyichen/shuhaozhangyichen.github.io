module

public import LinearPointwiseFull.DistalModel
public import LinearPointwiseFull.KernelObservationDynamics

/-!
# Relative conditional mixing along all nonzero integer multiples

Nonnegative Cesaro energy along a fixed positive arithmetic subsequence is
bounded by the original Cesaro energy. Negative times are handled by the
actual disintegration equivariance and preservation of the base measure.
No mixing rate or additional published axiom is assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalCorrelation
open LinearPointwiseFull.SelectedExtension
open LinearPointwiseFull.KernelObservationDynamics

namespace LinearPointwiseFull.RelativeMixingPowers

/-- A positive arithmetic sublist of the first qN positive times. -/
theorem sum_positive_multiples_le (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (q : ℕ) (hq : 0 < q) (N : ℕ) :
    (∑ n ∈ Finset.range N, a (q * (n + 1))) ≤
      ∑ n ∈ Finset.range (q * N), a (n + 1) := by
  let e : ℕ → ℕ := fun n => q * (n + 1) - 1
  have he (n : ℕ) : e n + 1 = q * (n + 1) := by
    dsimp [e]
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq.ne' (Nat.succ_ne_zero n)))
  apply Finset.sum_le_sum_of_injOn e
  · intro n hn n' hn' heq
    have h := congrArg (fun k : ℕ => k + 1) heq
    rw [he, he] at h
    have h' := Nat.eq_of_mul_eq_mul_left hq h
    omega
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    have hn' := Finset.mem_range.mp hn
    have hle := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hn')
    change q * (n + 1) ≤ q * N at hle
    have heq := he n
    apply Finset.mem_range.mpr
    omega
  · intro n hn
    exact le_of_eq (congrArg a (he n).symm)
  · intro n hn hnot
    exact ha (n + 1)

/-- Cesaro convergence of a nonnegative sequence passes to every fixed
positive arithmetic progression of positive multiples. -/
theorem tendsto_cesaro_positive_multiples_zero (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hmix : Tendsto (fun N => (∑ n ∈ Finset.range N, a (n + 1)) / (N : ℝ)) atTop (𝓝 0))
    (q : ℕ) (hq : 0 < q) :
    Tendsto (fun N => (∑ n ∈ Finset.range N, a (q * (n + 1))) / (N : ℝ)) atTop (𝓝 0) := by
  have hqtop : Tendsto (fun N : ℕ => q * N) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [eventually_ge_atTop B] with N hN
    exact hN.trans (Nat.le_mul_of_pos_left N hq)
  have hmajor : Tendsto (fun N => (q : ℝ) *
      ((∑ n ∈ Finset.range (q * N), a (n + 1)) / (q * N : ℕ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (hmix.comp hqtop).const_mul (q : ℝ)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun N =>
    div_nonneg (Finset.sum_nonneg (fun n _ => ha _)) (Nat.cast_nonneg N))) ?_ hmajor
  apply Filter.Eventually.of_forall
  intro N
  by_cases hN : N = 0
  · subst N
    simp
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  calc
    _ ≤ (∑ n ∈ Finset.range (q * N), a (n + 1)) / (N : ℝ) :=
      div_le_div_of_nonneg_right (sum_positive_multiples_le a ha q hq N) (Nat.cast_nonneg N)
    _ = _ := by push_cast; field_simp

section Conditional

variable {Y P : Type*} [MeasurableSpace Y] [MeasurableSpace P]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace P] [Nonempty P]

/-- Moving both times back preserves the actual squared conditional
correlation energy, by base-preserving disintegration equivariance. -/
theorem integral_sq_doubleCorrelation_eq_lag
    (η : Measure Y) [IsProbabilityMeasure η] (π : Y → P) (hπ : Measurable π)
    (R : Y ≃ᵐ Y) (S : P ≃ᵐ P) (hR : MeasurePreserving R η η)
    (hfactor : Function.Semiconj π R S)
    {G : Y → ℝ} (hG : StronglyMeasurable G) (k l : ℤ) :
    (∫ p, (factorAverage η π
      (fun y => G (integerIterate R k y) * G (integerIterate R l y)) p) ^ 2 ∂η.map π) =
      correlationSquare η π R G (k - l) := by
  let Rl := integerMeasurableEquiv R l
  let Sl := integerMeasurableEquiv S l
  have hRl : MeasurePreserving Rl η η := by
    simpa only [Rl, coe_integerMeasurableEquiv] using measurePreserving_integerIterate R hR l
  have hS := ConditionalJoinings.factor_measurePreserving η π hπ R S hR
    (Filter.Eventually.of_forall hfactor)
  have hSl : MeasurePreserving Sl (η.map π) (η.map π) := by
    simpa only [Sl, coe_integerMeasurableEquiv] using measurePreserving_integerIterate S hS l
  have hFl : ((fun y => G (integerIterate R (k - l) y) * G y) ∘ Rl) =
      (fun y => G (integerIterate R k y) * G (integerIterate R l y)) := by
    funext y
    simp only [Function.comp_apply, Rl, coe_integerMeasurableEquiv]
    rw [← integerIterate_add, sub_add_cancel]
  have hfl : ∀ᵐ y ∂η, π (Rl y) = Sl (π y) := by
    apply Filter.Eventually.of_forall
    intro y
    simpa only [Rl, Sl, coe_integerMeasurableEquiv] using factor_semiconj_integer π R S hfactor l y
  have hc := factorAverage_comp η π hπ Rl Sl hRl hfl
    (Q := fun y => G (integerIterate R (k - l) y) * G y)
    ((hG.comp_measurable (measurable_integerIterate R (k - l))).mul hG)
  rw [hFl] at hc
  calc
    _ = ∫ p, (correlation η π R G (k - l) (Sl p)) ^ 2 ∂η.map π := by
      apply integral_congr_ae
      filter_upwards [hc] with p hp
      exact congrArg (fun t : ℝ => t ^ 2) hp
    _ = _ := hSl.integral_comp' (fun p => (correlation η π R G (k - l) p) ^ 2)

theorem correlationSquare_neg
    (η : Measure Y) [IsProbabilityMeasure η] (π : Y → P) (hπ : Measurable π)
    (R : Y ≃ᵐ Y) (S : P ≃ᵐ P) (hR : MeasurePreserving R η η)
    (hfactor : Function.Semiconj π R S)
    {G : Y → ℝ} (hG : StronglyMeasurable G) (k : ℤ) :
    correlationSquare η π R G (-k) = correlationSquare η π R G k := by
  have h := integral_sq_doubleCorrelation_eq_lag η π hπ R S hR hfactor hG 0 k
  simpa only [correlationSquare, correlation, integerIterate_zero, zero_sub, mul_comm] using h.symm

/-- Positive-time relative energy convergence implies the exact signed
multiple convergence used by ObservationSystem and the rank induction. -/
theorem tendsto_correlationSquare_integer_multiples_zero
    (η : Measure Y) [IsProbabilityMeasure η] (π : Y → P) (hπ : Measurable π)
    (R : Y ≃ᵐ Y) (S : P ≃ᵐ P) (hR : MeasurePreserving R η η)
    (hfactor : Function.Semiconj π R S)
    {G : Y → ℝ} (hG : Measurable G)
    (hmix : Tendsto (fun N => (∑ n ∈ Finset.range N,
      correlationSquare η π R G (n + 1 : ℕ)) / (N : ℝ)) atTop (𝓝 0))
    (c : ℤ) (hc : c ≠ 0) :
    Tendsto (fun N => (∑ n ∈ Finset.range N,
      correlationSquare η π R G (c * (n + 1 : ℕ))) / (N : ℝ)) atTop (𝓝 0) := by
  have hpos (q : ℕ) (hq : 0 < q) :
      Tendsto (fun N => (∑ n ∈ Finset.range N,
        correlationSquare η π R G ((q : ℤ) * (n + 1 : ℕ))) / (N : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_cesaro_positive_multiples_zero
      (fun n => correlationSquare η π R G (n : ℤ))
      (fun n => integral_nonneg (fun p => sq_nonneg _)) hmix q hq
    simpa only [Nat.cast_mul] using h
  cases c with
  | ofNat q => exact hpos q (Nat.pos_of_ne_zero (by intro hq; subst q; exact hc rfl))
  | negSucc q =>
    have h := hpos (q + 1) (Nat.succ_pos q)
    apply h.congr
    intro N
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have heq : (Int.negSucc q : ℤ) * (n + 1 : ℕ) = -(((q + 1 : ℕ) : ℤ) * (n + 1 : ℕ)) := by
      simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one, neg_mul]
    rw [heq]
    exact (correlationSquare_neg η π hπ R S hR hfactor hG.stronglyMeasurable _).symm

/-- The positive-time RWM predicate supplies all nonzero signed multiples. -/
theorem relativeWeaklyMixing_integer_multiples
    (η : Measure Y) [IsProbabilityMeasure η] (π : Y → P) (hπ : Measurable π)
    (R : Y ≃ᵐ Y) (S : P ≃ᵐ P) (hR : MeasurePreserving R η η)
    (hfactor : Function.Semiconj π R S)
    (hmix : DistalModel.RelativeWeaklyMixing η π R)
    (G : Y → ℝ) (hG : Measurable G) (hGb : ∀ y, ‖G y‖ ≤ 1)
    (hGc : factorAverage η π G =ᵐ[η.map π] 0) (c : ℤ) (hc : c ≠ 0) :
    Tendsto (fun N => (∑ n ∈ Finset.range N,
      correlationSquare η π R G (c * (n + 1 : ℕ))) / (N : ℝ)) atTop (𝓝 0) :=
  tendsto_correlationSquare_integer_multiples_zero η π hπ R S hR hfactor hG (hmix G hG hGb hGc) c hc

/-- The same actual factor extension is relatively weakly mixing under
any nonzero signed power of its transformation. -/
theorem relativeWeaklyMixing_integerPower
    (η : Measure Y) [IsProbabilityMeasure η] (π : Y → P) (hπ : Measurable π)
    (R : Y ≃ᵐ Y) (S : P ≃ᵐ P) (hR : MeasurePreserving R η η)
    (hfactor : Function.Semiconj π R S)
    (hmix : DistalModel.RelativeWeaklyMixing η π R) (c : ℤ) (hc : c ≠ 0) :
    DistalModel.RelativeWeaklyMixing η π (integerMeasurableEquiv R c) := by
  intro G hG hGb hGc
  have h := relativeWeaklyMixing_integer_multiples η π hπ R S hR hfactor hmix G hG hGb hGc c hc
  simpa only [correlationSquare, correlation, integerIterate_integerMeasurableEquiv] using h

end Conditional

end LinearPointwiseFull.RelativeMixingPowers

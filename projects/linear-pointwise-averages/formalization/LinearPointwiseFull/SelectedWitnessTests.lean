module

public import LinearPointwiseFull.SelectedExtensionSquare

@[expose] public section

/-!
# Concrete tests for the upgraded correlation

The row/column square is rewritten as a parameter test times a product with
the same active support. Only the anchor changes from an initial slot to an
output slot. This is an algebraic and measurable construction; conditional
centering remains a consequence to be proved from the new conditional laws.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace LinearPointwiseFull.SelectedWitnessTests

open AdmissibleGeometry SelectedExtensionFlow SelectedExtensionGeometry
  SelectedLaw SelectedMeasures FlowAverages SelectedTensor SelectedExtension

variable {J Y B : Type*} [Fintype J] [DecidableEq J]

/-- The single-slot factors of Q, with the anchor's centred test removed. -/
def qSlots (active : Finset J) (b : J) (P : Y → B)
    (φ : J → B → ℝ) (H : J → Y → ℝ) (j : J) (y : Y) : ℝ :=
  φ j (P y) * if j ∈ active.erase b then H j y else 1

/-- The parameter factor formed from column b and row b. -/
def upgradedParameter (b : J) (φ : J → B → ℝ) (z : J → J → B) : ℝ :=
  (∏ j, φ j (z j b)) * ∏ j, φ j (z b j)

/-- At the anchor use all added outputs; elsewhere retain the old chosen
initial/output test through the anchor factor. -/
def upgradedTest (active : Finset J) (b : J) (H : J → Y → ℝ)
    (j : J) (z : J → Y) : ℝ :=
  if j = b then ∏ i ∈ active.erase b, H i (z i) else H j (z b)

theorem slotProduct_qSlots (active : Finset J) (b : J) (P : Y → B)
    (φ : J → B → ℝ) (H : J → Y → ℝ) (y : J → Y) :
    slotProduct (qSlots active b P φ H) y =
      (∏ j, φ j (P (y j))) * ∏ j ∈ active.erase b, H j (y j) := by
  change (∏ j, φ j (P (y j)) * if j ∈ active.erase b then H j (y j) else 1) = _
  rw [Finset.prod_mul_distrib]
  congr 1
  exact Fintype.prod_ite_mem _ _

theorem old_correlation_integrand (active : Finset J) (b : J) (hb : b ∈ active)
    (P : Y → B) (φ : J → B → ℝ) (H : J → Y → ℝ) (y : J → Y) :
    H b (y b) * slotProduct (qSlots active b P φ H) y =
      (∏ j, φ j (P (y j))) * ∏ j ∈ active, H j (y j) := by
  rw [slotProduct_qSlots, ← Finset.mul_prod_erase active (fun j => H j (y j)) hb]
  ring

theorem prod_upgradedTest (active : Finset J) (b : J) (hb : b ∈ active)
    (H : J → Y → ℝ) (z : J → J → Y) :
    (∏ j ∈ active, upgradedTest active b H j (z j)) =
      (∏ j ∈ active.erase b, H j (z b j)) * ∏ j ∈ active.erase b, H j (z j b) := by
  rw [← Finset.mul_prod_erase active (fun j => upgradedTest active b H j (z j)) hb]
  simp only [upgradedTest, ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [ite_eq_right (Finset.ne_of_mem_erase hj)]

theorem upgraded_correlation_integrand (active : Finset J) (b : J) (hb : b ∈ active)
    (P : Y → B) (φ : J → B → ℝ) (H : J → Y → ℝ) (z : J → J → Y) :
    slotProduct (qSlots active b P φ H) (fun j => z j b) *
        slotProduct (qSlots active b P φ H) (z b) =
      upgradedParameter b φ (fun i j => P (z i j)) *
        ∏ j ∈ active, upgradedTest active b H j (z j) := by
  rw [slotProduct_qSlots, slotProduct_qSlots, prod_upgradedTest active b hb]
  dsimp [upgradedParameter]
  ring

section Measurable

variable [MeasurableSpace Y] [MeasurableSpace B]

theorem measurable_qSlots (active : Finset J) (b : J) (P : Y → B) (hP : Measurable P)
    (φ : J → B → ℝ) (hφ : ∀ j, Measurable (φ j))
    (H : J → Y → ℝ) (hH : ∀ j, Measurable (H j)) (j : J) :
    Measurable (qSlots active b P φ H j) := by
  change Measurable (fun y => φ j (P y) * if j ∈ active.erase b then H j y else 1)
  by_cases hj : j ∈ active.erase b
  · simp only [ite_eq_left hj]
    exact ((hφ j).comp hP).mul (hH j)
  · simp only [ite_eq_right hj, mul_one]
    exact (hφ j).comp hP

theorem measurable_upgradedParameter (b : J) (φ : J → B → ℝ)
    (hφ : ∀ j, Measurable (φ j)) : Measurable (upgradedParameter b φ) := by
  exact (Finset.measurable_prod Finset.univ fun j _ =>
    (hφ j).comp ((measurable_pi_apply b).comp (measurable_pi_apply j))).mul
      (Finset.measurable_prod Finset.univ fun j _ =>
        (hφ j).comp ((measurable_pi_apply j).comp (measurable_pi_apply b)))

theorem measurable_upgradedTest (active : Finset J) (b : J)
    (H : J → Y → ℝ) (hH : ∀ j, Measurable (H j)) (j : J) :
    Measurable (upgradedTest active b H j) := by
  change Measurable (fun z : J → Y =>
    if j = b then ∏ i ∈ active.erase b, H i (z i) else H j (z b))
  by_cases hj : j = b
  · simp only [ite_eq_left hj]
    exact Finset.measurable_prod (active.erase b) (fun i _ => (hH i).comp (measurable_pi_apply i))
  · simp only [ite_eq_right hj]
    exact (hH j).comp (measurable_pi_apply b)

end Measurable

theorem norm_qSlots_le_one (active : Finset J) (b : J) (P : Y → B)
    (φ : J → B → ℝ) (hφ : ∀ j z, ‖φ j z‖ ≤ 1)
    (H : J → Y → ℝ) (hH : ∀ j y, ‖H j y‖ ≤ 1) (j : J) (y : Y) :
    ‖qSlots active b P φ H j y‖ ≤ 1 := by
  by_cases hj : j ∈ active.erase b
  · simp only [qSlots, ite_eq_left hj, norm_mul]
    exact (mul_le_mul (hφ j _) (hH j y) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  · simpa only [qSlots, ite_eq_right hj, mul_one] using hφ j (P y)

theorem norm_upgradedParameter_le_one (b : J) (φ : J → B → ℝ)
    (hφ : ∀ j z, ‖φ j z‖ ≤ 1) (z : J → J → B) :
    ‖upgradedParameter b φ z‖ ≤ 1 := by
  change ‖(∏ j, φ j (z j b)) * (∏ j, φ j (z b j))‖ ≤ 1
  rw [norm_mul, norm_prod, norm_prod]
  have hcol : (∏ j, ‖φ j (z j b)‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hφ j _)
  have hrow : (∏ j, ‖φ j (z b j)‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hφ j _)
  exact (mul_le_mul hcol hrow (Finset.prod_nonneg fun j _ => norm_nonneg _) (by norm_num)).trans_eq
    (one_mul 1)

theorem norm_upgradedTest_le_one (active : Finset J) (b : J)
    (H : J → Y → ℝ) (hH : ∀ j y, ‖H j y‖ ≤ 1) (j : J) (z : J → Y) :
    ‖upgradedTest active b H j z‖ ≤ 1 := by
  by_cases hj : j = b
  · simp only [upgradedTest, ite_eq_left hj, norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hH i (z i))
  · simpa only [upgradedTest, ite_eq_right hj] using hH j (z b)

/-- Changing the original anchor to an output increases the output count by
exactly one and keeps the active support unchanged. -/
theorem output_count_update (active : Finset J) (b : J) (hb : b ∈ active)
    (kind : J → Bool) (hkind : kind b = false) :
    (active.filter (fun j => Function.update kind b true j = true)).card =
      (active.filter (fun j => kind j = true)).card + 1 := by
  have hnot : b ∉ active.filter (fun j => kind j = true) := by simp [hkind]
  have heq : active.filter (fun j => Function.update kind b true j = true) =
      insert b (active.filter (fun j => kind j = true)) := by
    ext j
    by_cases hj : j = b
    · subst j
      simp [hb]
    · simp [hj, Function.update_of_ne hj]
  rw [heq, Finset.card_insert_of_notMem hnot]

section PositiveCorrelation

variable [MeasurableSpace Y] [MeasurableSpace B] [StandardBorelSpace Y] [Nonempty Y]

/-- The actual copied selected law contains the upgraded positive correlation.
No assertion that its tests are conditionally centred is bundled into this
statement; that follows separately from the newly proved conditional laws. -/
theorem positive_upgraded_correlation
    (ν : Measure Y) (S : ProbabilityFlow Y ν)
    (a : J → ℤ) (b : J) (hb : a b ≠ 0)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ j, MeasurePreserving (fun x : J → Y => x j) ρ ν)
    (hinv : ∀ t, MeasurePreserving (diagonalAction S (fun j => (a j : ℝ)) t) ρ ρ)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLone : ∀ n y, 1 ≤ L n y)
    (σ : Measure (J → J → Y))
    (hρlimit : IsSlotLimit
      (fun n => selectedMeasure volume ν (lengthWeight (L n))
        (flowSample S.action (fun j => (a j : ℝ)))) ρ)
    (hσlimit : IsSlotLimit
      (fun n => selectedMeasure volume ρ (lengthWeight (fun z : J → Y => L n (z b)))
        (flowSample (rescaledFlow S a b ρ hinv).action (fun j => (a j : ℝ)))) σ)
    (active : Finset J) (hbactive : b ∈ active)
    (P : Y → B) (hP : Measurable P)
    (φ : J → B → ℝ) (hφ : ∀ j, Measurable (φ j)) (hφb : ∀ j v, ‖φ j v‖ ≤ 1)
    (H : J → Y → ℝ) (hH : ∀ j, Measurable (H j)) (hHb : ∀ j y, ‖H j y‖ ≤ 1)
    (hcorr : (∫ z, (∏ j, φ j (P (z j))) * ∏ j ∈ active, H j (z j) ∂ρ) ≠ 0) :
    0 < ∫ z, upgradedParameter b φ (fun i j => P (z i j)) *
      ∏ j ∈ active, upgradedTest active b H j (z j) ∂σ := by
  let f := qSlots active b P φ H
  have hf := measurable_qSlots active b P hP φ hφ H hH
  have hfb := norm_qSlots_le_one active b P φ hφb H hHb
  have hc : (∫ z, H b (z b) * slotProduct f z ∂ρ) ≠ 0 := by
    simpa only [f, old_correlation_integrand active b hbactive] using hcorr
  have hp := SelectedExtensionSquare.square_correlation_pos S a b hb ρ hmarg hinv
    L hLm hLone σ hρlimit hσlimit f hf hfb (H b) (hH b) (hHb b) hc
  simpa only [f, upgraded_correlation_integrand active b hbactive] using hp

end PositiveCorrelation

end LinearPointwiseFull.SelectedWitnessTests

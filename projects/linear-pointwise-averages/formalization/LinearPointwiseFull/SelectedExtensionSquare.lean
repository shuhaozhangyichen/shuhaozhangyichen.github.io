module

public import LinearPointwiseFull.SelectedExtensionGeometry
public import LinearPointwiseFull.SelectedTensor

@[expose] public section

/-!
# Squared conditional expectation in the actual copied flow

This file instantiates the finite selected-integral identity with the actual
rescaled flow used in the witness extension. The averaging length on the
extension is the old length evaluated at the anchor. Strict positivity is
derived from an old nonzero factor correlation, rather than postulated.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace LinearPointwiseFull.SelectedExtensionSquare

open AdmissibleGeometry SelectedExtensionFlow SelectedExtensionGeometry
  SelectedLaw SelectedMeasures FlowAverages SelectedTensor SelectedExtension

variable {Y : Type*} [MeasurableSpace Y]
  {ν : Measure Y} (S : ProbabilityFlow Y ν)
  {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def timeSlots (a : J → ℤ) (t : ℝ) (j : J) : Y ≃ᵐ Y :=
  S.timeEquiv ((a j : ℝ) * t)

theorem measurable_timeSlots (a : J → ℤ) (j : J) :
    Measurable (fun ty : ℝ × Y => timeSlots S a ty.1 j ty.2) :=
  S.jointly_measurable.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)

@[simp] theorem orbitSample_timeSlots (a : J → ℤ) :
    orbitSample (timeSlots S a) = flowSample S.action (fun j => (a j : ℝ)) := rfl

@[simp] theorem factorWeight_lengthWeight (L : Y → ℝ≥0) (b : J) :
    factorWeight (lengthWeight L) b = lengthWeight (fun z : J → Y => L (z b)) := rfl

theorem lengthWeight_le_one (L : Y → ℝ≥0) (hL : ∀ y, 1 ≤ L y) (t : ℝ) (y : Y) :
    (lengthWeight L (t, y) : ℝ) ≤ 1 := by
  dsimp [lengthWeight]
  split_ifs
  · exact_mod_cast inv_le_one_of_one_le₀ (hL y)
  · norm_num

section Copied

variable [StandardBorelSpace Y] [Nonempty Y]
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

include hb hmarg hinv hLm hLone hρlimit hσlimit

/-- The manuscript square identity, now for the actual rescaled flow,
actual anchor-dependent lengths, and actual one-slot selected limits. -/
theorem square_identity
    (f : J → Y → ℝ) (hf : ∀ j, Measurable (f j)) (hfb : ∀ j y, ‖f j y‖ ≤ 1) :
    (∫ z, slotProduct f (fun j => z j b) * slotProduct f (z b) ∂σ) =
      ∫ y, (factorAverage ρ (fun z => z b) (slotProduct f) y) ^ 2 ∂ν := by
  let R := rescaledFlow S a b ρ hinv
  have hfactor (t : ℝ) (j : J) (z : J → Y) :
      timeSlots R a t j z b = timeSlots S a t j (z b) :=
    anchor_semiconj S a b hb ((a j : ℝ) * t) z
  have hρlimit' : IsSlotLimit
      (fun n => selectedMeasure volume (ρ.map (fun z : J → Y => z b)) (lengthWeight (L n))
        (orbitSample (timeSlots S a))) ρ := by
    simpa only [(hmarg b).map_eq, orbitSample_timeSlots] using hρlimit
  have hσlimit' : IsSlotLimit
      (fun n => selectedMeasure volume ρ (factorWeight (lengthWeight (L n)) b)
        (orbitSample (timeSlots R a))) σ := by
    simpa only [factorWeight_lengthWeight, orbitSample_timeSlots] using hσlimit
  have heq := SelectedTensor.square_identity volume ρ σ b (timeSlots S a) (timeSlots R a)
    (measurable_timeSlots S a) (measurable_timeSlots R a)
    (fun t => R.preserving ((a b : ℝ) * t)) hfactor
    (fun n => lengthWeight (L n)) (fun n => measurable_lengthWeight (L n) (hLm n))
    (fun n => lintegral_lengthWeight (L n)
      (fun y => ne_of_gt (lt_of_lt_of_le zero_lt_one (hLone n y))))
    (fun n => lengthWeight_le_one (L n) (hLone n)) hρlimit' hσlimit' f hf hfb
  simpa only [(hmarg b).map_eq] using heq

/-- Nonzero old correlation gives strictly positive correlation between the
actual row and column in the new selected law. -/
theorem square_correlation_pos
    (f : J → Y → ℝ) (hf : ∀ j, Measurable (f j)) (hfb : ∀ j y, ‖f j y‖ ≤ 1)
    (A : Y → ℝ) (hA : Measurable A) {D : ℝ} (hAb : ∀ y, ‖A y‖ ≤ D)
    (hcorr : (∫ z, A (z b) * slotProduct f z ∂ρ) ≠ 0) :
    0 < ∫ z, slotProduct f (fun j => z j b) * slotProduct f (z b) ∂σ := by
  rw [square_identity S a b hb ρ hmarg hinv L hLm hLone σ hρlimit hσlimit f hf hfb]
  have hp := integral_factorAverage_sq_pos ρ (fun z : J → Y => z b) (measurable_pi_apply b)
    (measurable_slotProduct f hf).stronglyMeasurable hA.stronglyMeasurable
    (norm_slotProduct_le_one f hfb) hAb hcorr
  simpa only [(hmarg b).map_eq] using hp

end Copied

end LinearPointwiseFull.SelectedExtensionSquare

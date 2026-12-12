module

public import LinearPointwiseFull.AdmissibleGeometry

@[expose] public section

/-!
# The actual rescaled flow on a selected product space

From the selected measure's proved diagonal invariance and original
marginals, this file constructs the flow used in the witness extension.
The parameter-array action is shown to preserve its actual pushforward
measure. No new conditional-law or witness-upgrade conclusion is assumed.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace LinearPointwiseFull.SelectedExtensionFlow

open AdmissibleGeometry

noncomputable def diagonalAction
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (S : ProbabilityFlow Y ν) {J : Type*} (c : J → ℝ) (t : ℝ) (x : J → Y) : J → Y :=
  fun j => S.action (c j * t) (x j)

theorem diagonalAction_zero
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (S : ProbabilityFlow Y ν) {J : Type*} (c : J → ℝ) (x : J → Y) :
    diagonalAction S c 0 x = x := by
  funext j
  simp only [diagonalAction, mul_zero, S.zero]

theorem diagonalAction_add
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (S : ProbabilityFlow Y ν) {J : Type*} (c : J → ℝ) (s t : ℝ) (x : J → Y) :
    diagonalAction S c (s + t) x = diagonalAction S c s (diagonalAction S c t x) := by
  funext j
  simp only [diagonalAction, mul_add, S.add]

theorem diagonalAction_jointly_measurable
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (S : ProbabilityFlow Y ν) {J : Type*} (c : J → ℝ) :
    Measurable (fun tx : ℝ × (J → Y) => diagonalAction S c tx.1 tx.2) := by
  apply Measurable.of_eval
  intro j
  exact S.jointly_measurable.comp
    ((measurable_const.mul measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))

/-- Rescaling the diagonal action preserves the same selected measure. -/
theorem rescaled_preserving
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (S : ProbabilityFlow Y ν) {J : Type*} (a : J → ℤ) (b : J)
    (ρ : Measure (J → Y))
    (hinv : ∀ t, MeasurePreserving (diagonalAction S (fun j => (a j : ℝ)) t) ρ ρ) (t : ℝ) :
    MeasurePreserving (diagonalAction S (fun j => (a j : ℝ) / (a b : ℝ)) t) ρ ρ := by
  have heq : diagonalAction S (fun j => (a j : ℝ) / (a b : ℝ)) t =
      diagonalAction S (fun j => (a j : ℝ)) (t / (a b : ℝ)) := by
    funext x j
    unfold diagonalAction
    congr 1
    ring
  rw [heq]
  exact hinv _

noncomputable def rescaledFlow
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (S : ProbabilityFlow Y ν) {J : Type*} (a : J → ℤ) (b : J)
    (ρ : Measure (J → Y))
    (hinv : ∀ t, MeasurePreserving (diagonalAction S (fun j => (a j : ℝ)) t) ρ ρ) :
    ProbabilityFlow (J → Y) ρ where
  action := diagonalAction S (fun j => (a j : ℝ) / (a b : ℝ))
  zero := diagonalAction_zero S _
  add := diagonalAction_add S _
  jointly_measurable := diagonalAction_jointly_measurable S _
  preserving := rescaled_preserving S a b ρ hinv

theorem anchor_semiconj
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (S : ProbabilityFlow Y ν) {J : Type*} (a : J → ℤ) (b : J) (hb : a b ≠ 0) (t : ℝ) :
    Function.Semiconj (fun x : J → Y => x b)
      (diagonalAction S (fun j => (a j : ℝ) / (a b : ℝ)) t) (S.action t) := by
  intro x
  change S.action ((a b : ℝ) / (a b : ℝ) * t) (x b) = S.action t (x b)
  rw [div_self (by exact_mod_cast hb), one_mul]

def parameterArray {Y B J : Type*} (P : Y → B) (x : J → Y) : J → B := fun j => P (x j)

theorem measurable_parameterArray
    {Y B J : Type*} [MeasurableSpace Y] [MeasurableSpace B]
    (P : Y → B) (hP : Measurable P) : Measurable (parameterArray (J := J) P) :=
  Measurable.of_eval (fun j => hP.comp (measurable_pi_apply j))

theorem parameterArray_equivariant_ae
    {Y B J : Type*} [MeasurableSpace Y] [MeasurableSpace B] [Countable J]
    (ν : Measure Y) (η : Measure B) (S : ProbabilityFlow Y ν) (R : ProbabilityFlow B η)
    (P : Y → B) (hsem : ∀ t, (P ∘ S.action t) =ᵐ[ν] (R.action t ∘ P))
    (ρ : Measure (J → Y)) (hmarg : ∀ j, MeasurePreserving (fun x : J → Y => x j) ρ ν)
    (c : J → ℝ) (t : ℝ) :
    (parameterArray P ∘ diagonalAction S c t) =ᵐ[ρ]
      (diagonalAction R c t ∘ parameterArray P) := by
  have h : ∀ᵐ x ∂ρ, ∀ j, P (S.action (c j * t) (x j)) = R.action (c j * t) (P (x j)) :=
    ae_all_iff.mpr (fun j => (hmarg j).quasiMeasurePreserving.ae (hsem (c j * t)))
  filter_upwards [h] with x hx
  funext j
  exact hx j

theorem parameterArray_preserving
    {Y B J : Type*} [MeasurableSpace Y] [MeasurableSpace B] [Countable J]
    (ν : Measure Y) (η : Measure B) (S : ProbabilityFlow Y ν) (R : ProbabilityFlow B η)
    (P : Y → B) (hP : Measurable P)
    (hsem : ∀ t, (P ∘ S.action t) =ᵐ[ν] (R.action t ∘ P))
    (ρ : Measure (J → Y)) (hmarg : ∀ j, MeasurePreserving (fun x : J → Y => x j) ρ ν)
    (c : J → ℝ) (t : ℝ) (hinv : MeasurePreserving (diagonalAction S c t) ρ ρ) :
    MeasurePreserving (diagonalAction R c t) (ρ.map (parameterArray P)) (ρ.map (parameterArray P)) := by
  have hm : Measurable (diagonalAction R c t) :=
    (diagonalAction_jointly_measurable R c).comp (measurable_const.prodMk measurable_id)
  have heq := parameterArray_equivariant_ae ν η S R P hsem ρ hmarg c t
  constructor
  · exact hm
  · rw [Measure.map_map hm (measurable_parameterArray P hP), Measure.map_congr heq.symm,
      ← Measure.map_map (measurable_parameterArray P hP) hinv.measurable, hinv.map_eq]

end LinearPointwiseFull.SelectedExtensionFlow

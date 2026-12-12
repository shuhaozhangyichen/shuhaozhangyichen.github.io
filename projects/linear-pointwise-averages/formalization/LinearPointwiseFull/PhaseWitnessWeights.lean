module

public import LinearPointwiseFull.SuspensionWitness
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-!
# Continuous phase weights with positive mass

The continuous circle weights needed for the initial witness are constructed
using Mathlib's proved Urysohn lemma. Their numerical phase supports force
the zero floor offsets used in the exact suspension identity.
-/

open MeasureTheory Filter
open scoped Topology

namespace LinearPointwiseFull.PhaseWitnessWeights

open SuspensionFlow SuspensionWitness

/-- The canonical phase representative is continuous away from phase zero. -/
theorem continuousAt_phaseRep {u : UnitAddCircle} (hu : u ≠ 0) : ContinuousAt phaseRep u := by
  change ContinuousAt (fun v : UnitAddCircle =>
    ((AddCircle.equivIco (1 : ℝ) 0 v : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)) u
  exact continuous_subtype_val.continuousAt.comp
    (AddCircle.continuousAt_equivIco (1 : ℝ) (0 : ℝ) (by simpa using hu))

/-- An open phase interval avoiding the seam is open in the circle. -/
theorem isOpen_phaseInterval (a b : ℝ) (ha : 0 ≤ a) :
    IsOpen {u : UnitAddCircle | phaseRep u ∈ Set.Ioo a b} := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  change phaseRep u ∈ Set.Ioo a b at hu
  have hune : u ≠ 0 := by
    intro heq
    have hz : phaseRep (0 : UnitAddCircle) = 0 := by simpa using phaseRep_coe (0 : ℝ)
    rw [heq, hz] at hu
    linarith [hu.1]
  exact (continuousAt_phaseRep hune).eventually (isOpen_Ioo.mem_nhds hu)

/-- A nonnegative unit-bounded continuous phase weight with positive integral,
supported in any nonempty open subinterval of the unit phase interval. -/
theorem exists_phase_bump (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ f : C(UnitAddCircle, ℝ),
      (∀ u, f u ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ u, f u ≠ 0 → phaseRep u ∈ Set.Ioo a b) ∧
      0 < ∫ u, f u := by
  let t : ℝ := (a + b) / 2
  let u₀ : UnitAddCircle := (t : UnitAddCircle)
  let V : Set UnitAddCircle := {u | phaseRep u ∈ Set.Ioo a b}
  have ht : t ∈ Set.Ico (0 : ℝ) 1 := by
    dsimp only [t]
    constructor <;> linarith
  have hu₀ : u₀ ∈ V := by
    change phaseRep (t : UnitAddCircle) ∈ Set.Ioo a b
    rw [phaseRep_coe, Int.fract_eq_self.mpr ht]
    dsimp only [t]
    constructor <;> linarith
  have hV : IsOpen V := isOpen_phaseInterval a b ha
  have hd : Disjoint ({u₀} : Set UnitAddCircle) Vᶜ := by
    apply Set.disjoint_left.mpr
    intro u hu huv
    have heq : u = u₀ := Set.mem_singleton_iff.mp hu
    subst u
    exact huv hu₀
  obtain ⟨f, hf₁, hf₀, hfc, hfb⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton hV.isClosed_compl hd
  have hfu : f u₀ = 1 := by simpa using hf₁ (Set.mem_singleton u₀)
  refine ⟨f, hfb, ?_, ?_⟩
  · intro u hu
    by_contra hn
    exact hu (hf₀ hn)
  · exact f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hfc
      (fun u => (hfb u).1) (by rw [hfu]; exact one_ne_zero)

/-- Lebesgue mass of the time-phase lift is its Haar mass on the circle. -/
theorem integral_phase_lift (β : UnitAddCircle → ℝ) :
    (∫ s in Set.Icc (0 : ℝ) 1, β (s : UnitAddCircle)) = ∫ v, β v := by
  rw [integral_Icc_eq_integral_Ioc]
  simpa only [zero_add] using UnitAddCircle.integral_preimage (0 : ℝ) β

/-- Concrete continuous weights with the complete hypotheses of the finite
suspension-witness identity, for any finite list of signed integer slopes. -/
theorem exists_phase_weights {d : ℕ} (a : Fin d → ℤ) :
    ∃ α β : C(UnitAddCircle, ℝ),
      (∀ u, ‖α u‖ ≤ 1) ∧ (∀ u, ‖β u‖ ≤ 1) ∧
      (∀ u, 0 ≤ α u) ∧ (∀ u, 0 ≤ β u) ∧
      (0 < ∫ u, α u) ∧
      (0 < ∫ s in Set.Icc (0 : ℝ) 1, β (s : UnitAddCircle)) ∧
      ∀ (u : UnitAddCircle) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        α u ≠ 0 → β (s : UnitAddCircle) ≠ 0 →
        ∀ j, ⌊phaseRep u + (a j : ℝ) * s⌋ = (0 : ℤ) := by
  let M : ℝ := 1 + ∑ j, |(a j : ℝ)|
  have hM : 0 < M := by dsimp only [M]; positivity
  have haM : ∀ j, |(a j : ℝ)| ≤ M := by
    intro j
    have h := Finset.single_le_sum (fun k _ => abs_nonneg (a k : ℝ)) (Finset.mem_univ j)
    dsimp only [M]
    linarith
  let b : ℝ := min (1 / 2) (1 / (4 * M))
  have hb0 : 0 < b := lt_min (by norm_num) (by positivity)
  have hb1 : b ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨α, hαb, hαs, hαp⟩ := exists_phase_bump (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨β, hβb, hβs, hβp⟩ := exists_phase_bump 0 b le_rfl hb1 hb0
  refine ⟨α, β, ?_, ?_, (fun u => (hαb u).1), (fun u => (hβb u).1), hαp, ?_, ?_⟩
  · intro u
    simpa only [Real.norm_of_nonneg (hαb u).1] using (hαb u).2
  · intro u
    simpa only [Real.norm_of_nonneg (hβb u).1] using (hβb u).2
  · rw [integral_phase_lift]
    exact hβp
  · apply floor_offsets_of_phase_support a M hM haM α β hαs
    intro v hv
    obtain ⟨hv0, hvb⟩ := hβs v hv
    exact ⟨hv0, hvb.trans_le (min_le_right _ _)⟩

end LinearPointwiseFull.PhaseWitnessWeights

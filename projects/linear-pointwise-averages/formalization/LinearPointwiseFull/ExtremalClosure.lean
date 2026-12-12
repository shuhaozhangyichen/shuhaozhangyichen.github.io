module

public import Std

public section

/-!
# A bounded-index extremal argument

This file verifies only the final combinatorial closure used in the accompanying
draft. The witness type is arbitrary: no finiteness or countability assumption
is imposed on the class of systems/correlations. Only its natural-number indices
are bounded. The analytic construction of an upgraded witness is a hypothesis
of `noWitnessOfExtremalUpgrade`; it is NOT proved or formalized here.

This file does not state or prove a pointwise ergodic theorem. It contains no
`sorry`, `admit`, or new axioms. It uses Lean's standard classical logic.
-/

namespace LinearPointwise

universe u

/-- A nonempty natural-number predicate has a least element. -/
theorem existsLeastIndex (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsmaller : ∃ j, j < n ∧ P j
    · obtain ⟨j, hjn, hj⟩ := hsmaller
      exact ih j hjn hj
    · refine ⟨n, hn, ?_⟩
      intro j hj
      by_cases hjn : j < n
      · exact False.elim (hsmaller ⟨j, hjn, hj⟩)
      · omega

/-- A nonempty bounded natural-number predicate has a greatest element. -/
theorem existsGreatestBoundedIndex (P : Nat → Prop) (d : Nat)
    (hne : ∃ n, P n) (hbound : ∀ n, P n → n ≤ d) :
    ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  classical
  induction d with
  | zero =>
    obtain ⟨m, hm⟩ := hne
    refine ⟨m, hm, ?_⟩
    intro n hn
    have h := hbound n hn
    omega
  | succ d ih =>
    by_cases hd : P (d + 1)
    · exact ⟨d + 1, hd, hbound⟩
    · apply ih
      intro n hn
      have h := hbound n hn
      have hne_top : n ≠ d + 1 := by
        intro heq
        exact hd (heq ▸ hn)
      omega

/-- Select minimal support, then maximal output count, among arbitrary witnesses.
No finiteness of `Witness` is assumed. -/
theorem existsExtremalWitness {Witness : Type u}
    (valid : Witness → Prop) (support outputs : Witness → Nat)
    (hne : ∃ w, valid w)
    (hbound : ∀ w, valid w → outputs w ≤ support w) :
    ∃ w, valid w ∧
      (∀ v, valid v → support w ≤ support v) ∧
      (∀ v, valid v → support v = support w → outputs v ≤ outputs w) := by
  classical
  obtain ⟨w₀, hw₀⟩ := hne
  let P : Nat → Prop := fun n => ∃ w, valid w ∧ support w = n
  have hP : P (support w₀) := ⟨w₀, hw₀, rfl⟩
  obtain ⟨k, hk, hleast⟩ := existsLeastIndex P (support w₀) hP
  obtain ⟨w₁, hw₁, hkw₁⟩ := hk
  let Q : Nat → Prop := fun r => ∃ w, valid w ∧ support w = k ∧ outputs w = r
  have hQne : ∃ r, Q r := ⟨outputs w₁, w₁, hw₁, hkw₁, rfl⟩
  have hQbound : ∀ r, Q r → r ≤ k := by
    intro r hr
    obtain ⟨w, hw, hkw, hrw⟩ := hr
    have hb := hbound w hw
    omega
  obtain ⟨r, hr, hgreatest⟩ := existsGreatestBoundedIndex Q k hQne hQbound
  obtain ⟨w, hw, hkw, hrw⟩ := hr
  refine ⟨w, hw, ?_, ?_⟩
  · intro v hv
    have hk_le := hleast (support v) ⟨v, hv, rfl⟩
    omega
  · intro v hv hsv
    have hvk : support v = k := hsv.trans hkw
    have hr_le := hgreatest (outputs v) ⟨v, hv, hvk, rfl⟩
    omega

/-- If every extremal valid witness can be upgraded at the same support with
one additional output, and outputs never exceed support, then no valid witness
exists. Producing the upgrade is an explicit assumption, not a formalized
analytic construction. -/
theorem noWitnessOfExtremalUpgrade {Witness : Type u}
    (valid : Witness → Prop) (support outputs : Witness → Nat)
    (hbound : ∀ w, valid w → outputs w ≤ support w)
    (upgrade : ∀ w, valid w →
      (∀ v, valid v → support w ≤ support v) →
      (∀ v, valid v → support v = support w → outputs v ≤ outputs w) →
      ∃ v, valid v ∧ support v = support w ∧ outputs v = outputs w + 1) :
    ¬ ∃ w, valid w := by
  intro hne
  obtain ⟨w, hw, hleast, hgreatest⟩ :=
    existsExtremalWitness valid support outputs hne hbound
  obtain ⟨v, hv, hsupport, houtputs⟩ := upgrade w hw hleast hgreatest
  have hle := hgreatest v hv hsupport
  omega

#print axioms existsLeastIndex
#print axioms existsGreatestBoundedIndex
#print axioms existsExtremalWitness
#print axioms noWitnessOfExtremalUpgrade

end LinearPointwise

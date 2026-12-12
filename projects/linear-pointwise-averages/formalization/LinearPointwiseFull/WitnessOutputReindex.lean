module

public import LinearPointwiseFull.SelectedWitnessCoordinates
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Reindexing the exact witness output list into slot blocks

All retained anchor outputs and all added initial/output lists are covered
exactly once. Arbitrary tests on the concrete new output index set extend to
slot-coordinate tests without changing bounds or measurability.
-/

open MeasureTheory
open scoped BigOperators

namespace LinearPointwiseFull.WitnessOutputReindex

open SelectedExtensionGeometry

variable {J ι X : Type*} [Fintype J] [DecidableEq J] [Fintype ι]

abbrev BlockIndex (active : Finset J) (kind : J → Bool) :=
  {p : J × Option ι // p.1 ∈ active ∧ p.2.isSome = kind p.1}

def witnessToBlock (active : Finset J) (b : J) (hb : b ∈ active) (kind : J → Bool)
    (w : WitnessOutputIndex (ι := ι) active b kind) :
    BlockIndex (ι := ι) active (Function.update kind b true) := by
  refine ⟨witnessSelection active b kind w, ?_⟩
  cases w with
  | inl i => exact ⟨hb, by simp [witnessSelection]⟩
  | inr p =>
      refine ⟨p.property.1, ?_⟩
      simpa only [witnessSelection, Function.update_of_ne p.property.2.1] using p.property.2.2

theorem witnessToBlock_bijective (active : Finset J) (b : J) (hb : b ∈ active) (kind : J → Bool) :
    Function.Bijective (witnessToBlock (ι := ι) active b hb kind) := by
  constructor
  · intro u v huv
    apply witnessSelection_injective active b kind
    exact congrArg Subtype.val huv
  · rintro ⟨⟨j, δ⟩, hj, hδ⟩
    by_cases hjb : j = b
    · subst j
      cases δ with
      | none => simp at hδ
      | some i => exact ⟨Sum.inl i, Subtype.ext rfl⟩
    · refine ⟨Sum.inr ⟨(j, δ), hj, hjb, ?_⟩, Subtype.ext rfl⟩
      simpa only [Function.update_of_ne hjb] using hδ

noncomputable def witnessBlockEquiv (active : Finset J) (b : J) (hb : b ∈ active) (kind : J → Bool) :
    WitnessOutputIndex (ι := ι) active b kind ≃
      BlockIndex (ι := ι) active (Function.update kind b true) :=
  Equiv.ofBijective _ (witnessToBlock_bijective active b hb kind)

theorem prod_option_filter (c : Bool) (a : Option ι → ℝ) :
    (∏ δ ∈ Finset.univ.filter (fun δ : Option ι => δ.isSome = c), a δ) =
      if c = true then ∏ i, a (some i) else a none := by
  classical
  rw [Finset.prod_filter, Fintype.prod_option]
  cases c <;> simp

theorem prod_blockIndex (active : Finset J) (kind : J → Bool) (a : J × Option ι → ℝ) :
    (∏ w : BlockIndex (ι := ι) active kind, a w.val) =
      ∏ j ∈ active, if kind j = true then ∏ i, a (j, some i) else a (j, none) := by
  classical
  let s : Finset (J × Option ι) := Finset.univ.filter (fun p => p.1 ∈ active ∧ p.2.isSome = kind p.1)
  let t : J → Finset (Option ι) := fun j => Finset.univ.filter (fun δ => δ.isSome = kind j)
  calc
    _ = ∏ p ∈ s, a p := (Finset.prod_subtype s (fun p => by simp [s]) a).symm
    _ = ∏ j ∈ active, ∏ δ ∈ t j, a (j, δ) :=
      Finset.prod_finset_product s active t (by intro p; simp [s, t])
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j hj
      exact prod_option_filter (kind j) (fun δ => a (j, δ))

/-- The actual witness index product is exactly the product over the updated
initial/output slot blocks. -/
theorem prod_witness_eq_blocks (active : Finset J) (b : J) (hb : b ∈ active) (kind : J → Bool)
    (a : J × Option ι → ℝ) :
    (∏ w : WitnessOutputIndex (ι := ι) active b kind, a (witnessSelection active b kind w)) =
      ∏ j ∈ active, if Function.update kind b true j = true then
        ∏ i, a (j, some i) else a (j, none) := by
  classical
  calc
    _ = ∏ w : BlockIndex (ι := ι) active (Function.update kind b true), a w.val :=
      Fintype.prod_equiv (witnessBlockEquiv active b hb kind) _ _ (fun w => rfl)
    _ = _ := prod_blockIndex active (Function.update kind b true) a

noncomputable def extendWitnessTest (active : Finset J) (b : J) (kind : J → Bool)
    (f : WitnessOutputIndex (ι := ι) active b kind → X → ℝ) : (J × Option ι) → X → ℝ :=
  Function.extend (witnessSelection active b kind) f (fun _ _ => 1)

@[simp] theorem extendWitnessTest_selection (active : Finset J) (b : J) (kind : J → Bool)
    (f : WitnessOutputIndex (ι := ι) active b kind → X → ℝ)
    (w : WitnessOutputIndex (ι := ι) active b kind) :
    extendWitnessTest active b kind f (witnessSelection active b kind w) = f w :=
  (witnessSelection_injective active b kind).extend_apply _ _ _

theorem extendWitnessTest_property (active : Finset J) (b : J) (kind : J → Bool)
    (f : WitnessOutputIndex (ι := ι) active b kind → X → ℝ)
    (p : (X → ℝ) → Prop) (hf : ∀ w, p (f w)) (h1 : p (fun _ => 1)) (v : J × Option ι) :
    p (extendWitnessTest active b kind f v) := by
  classical
  by_cases hv : ∃ w, witnessSelection active b kind w = v
  · obtain ⟨w, rfl⟩ := hv
    rw [extendWitnessTest_selection]
    exact hf w
  · rw [extendWitnessTest, Function.extend_apply' _ _ _ hv]
    exact h1

theorem measurable_extendWitnessTest [MeasurableSpace X]
    (active : Finset J) (b : J) (kind : J → Bool)
    (f : WitnessOutputIndex (ι := ι) active b kind → X → ℝ)
    (hf : ∀ w, Measurable (f w)) (v : J × Option ι) :
    Measurable (extendWitnessTest active b kind f v) :=
  extendWitnessTest_property active b kind f Measurable hf measurable_const v

theorem norm_extendWitnessTest_le_one (active : Finset J) (b : J) (kind : J → Bool)
    (f : WitnessOutputIndex (ι := ι) active b kind → X → ℝ)
    (hf : ∀ w x, ‖f w x‖ ≤ 1) (v : J × Option ι) (x : X) :
    ‖extendWitnessTest active b kind f v x‖ ≤ 1 := by
  exact extendWitnessTest_property active b kind f (fun g => ∀ x, ‖g x‖ ≤ 1) hf
    (fun x => by norm_num) v x

end LinearPointwiseFull.WitnessOutputReindex

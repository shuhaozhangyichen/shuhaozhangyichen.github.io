module

public import LinearPointwiseFull.SelectedWitnessTests

@[expose] public section

/-!
# The upgraded tests use the genuine new spatial coordinates

The test at the anchor is explicitly a function of the added output array.
The old output tests at every other slot use the retained outputs at the
anchor; old initial tests use the new initial coordinate. This prevents the
formal witness construction from silently allowing arbitrary new-space tests.
-/

open MeasureTheory
open scoped BigOperators

namespace LinearPointwiseFull.SelectedWitnessCoordinates

open SelectedExtensionGeometry SelectedWitnessTests AdmissibleGeometry
  SelectedExtensionFlow

variable {J ι X Y : Type*} [Fintype J] [DecidableEq J] [Fintype ι]

/-- Initial or full-output test in an old slot. -/
def chosenTest (spatial : Option ι → Y → X) (kind : J → Bool)
    (f : J → X → ℝ) (F : J → (ι → X) → ℝ) (j : J) (y : Y) : ℝ :=
  if kind j = true then F j (fun i => spatial (some i) y) else f j (spatial none y)

def outputCoordinates (spatial : Option ι → Y → X)
    (active : Finset J) (b : J) (kind : J → Bool) (z : J → Y) :
    WitnessOutputIndex (ι := ι) active b kind → X :=
  fun k => spatial (witnessSelection active b kind k).2
    (z (witnessSelection active b kind k).1)

def addedInitialIndex (active : Finset J) (b : J) (kind : J → Bool)
    (j : J) (hj : j ∈ active) (hjb : j ≠ b) (hkind : kind j = false) :
    WitnessOutputIndex (ι := ι) active b kind :=
  Sum.inr ⟨(j, none), hj, hjb, hkind.symm⟩

def addedOutputIndex (active : Finset J) (b : J) (kind : J → Bool)
    (j : J) (hj : j ∈ active) (hjb : j ≠ b) (hkind : kind j = true) (i : ι) :
    WitnessOutputIndex (ι := ι) active b kind :=
  Sum.inr ⟨(j, some i), hj, hjb, hkind.symm⟩

/-- A test on one added list, as an actual function of the new output array. -/
def addedSlotTest (active : Finset J) (b : J) (kind : J → Bool)
    (f : J → X → ℝ) (F : J → (ι → X) → ℝ)
    (j : {j : J // j ∈ active.erase b})
    (v : WitnessOutputIndex (ι := ι) active b kind → X) : ℝ :=
  if h : kind j.val = true then
    F j.val (fun i => v (addedOutputIndex active b kind j.val
      (Finset.mem_of_mem_erase j.property) (Finset.ne_of_mem_erase j.property) h i))
  else
    f j.val (v (addedInitialIndex active b kind j.val
      (Finset.mem_of_mem_erase j.property) (Finset.ne_of_mem_erase j.property)
      (Bool.eq_false_of_not_eq_true h)))

def addedProductTest (active : Finset J) (b : J) (kind : J → Bool)
    (f : J → X → ℝ) (F : J → (ι → X) → ℝ)
    (v : WitnessOutputIndex (ι := ι) active b kind → X) : ℝ :=
  ∏ j ∈ (active.erase b).attach, addedSlotTest active b kind f F j v

theorem addedSlotTest_outputCoordinates (spatial : Option ι → Y → X)
    (active : Finset J) (b : J) (kind : J → Bool)
    (f : J → X → ℝ) (F : J → (ι → X) → ℝ)
    (j : {j : J // j ∈ active.erase b}) (z : J → Y) :
    addedSlotTest active b kind f F j (outputCoordinates spatial active b kind z) =
      chosenTest spatial kind f F j.val (z j.val) := by
  unfold addedSlotTest chosenTest
  split_ifs <;> rfl

theorem addedProductTest_outputCoordinates (spatial : Option ι → Y → X)
    (active : Finset J) (b : J) (kind : J → Bool)
    (f : J → X → ℝ) (F : J → (ι → X) → ℝ) (z : J → Y) :
    addedProductTest active b kind f F (outputCoordinates spatial active b kind z) =
      ∏ j ∈ active.erase b, chosenTest spatial kind f F j (z j) := by
  unfold addedProductTest
  simp_rw [addedSlotTest_outputCoordinates]
  exact Finset.prod_attach (active.erase b) (fun j => chosenTest spatial kind f F j (z j))

/-- The anchor test in the positive correlation is a genuine output test. -/
theorem upgraded_anchor_uses_outputs (spatial : Option ι → Y → X)
    (active : Finset J) (b : J) (kind : J → Bool)
    (f : J → X → ℝ) (F : J → (ι → X) → ℝ) (z : J → Y) :
    upgradedTest active b (chosenTest spatial kind f F) b z =
      addedProductTest active b kind f F (outputCoordinates spatial active b kind z) := by
  rw [addedProductTest_outputCoordinates]
  simp only [upgradedTest, ite_true]

/-- Other tests retain their initial/output choice through the anchor factor. -/
theorem upgraded_nonanchor_uses_retained (spatial : Option ι → Y → X)
    (active : Finset J) (b : J) (kind : J → Bool)
    (f : J → X → ℝ) (F : J → (ι → X) → ℝ) (j : J) (hjb : j ≠ b) (z : J → Y) :
    upgradedTest active b (chosenTest spatial kind f F) j z =
      if kind j = true then
        F j (fun i => outputCoordinates spatial active b kind z (Sum.inl i))
      else f j (spatial none (z b)) := by
  simp only [upgradedTest, ite_eq_right hjb, chosenTest]
  rfl

theorem norm_chosenTest_le_one (spatial : Option ι → Y → X) (kind : J → Bool)
    (f : J → X → ℝ) (hf : ∀ j x, ‖f j x‖ ≤ 1)
    (F : J → (ι → X) → ℝ) (hF : ∀ j x, ‖F j x‖ ≤ 1) (j : J) (y : Y) :
    ‖chosenTest spatial kind f F j y‖ ≤ 1 := by
  unfold chosenTest
  split_ifs
  · exact hF j _
  · exact hf j _

theorem norm_addedSlotTest_le_one (active : Finset J) (b : J) (kind : J → Bool)
    (f : J → X → ℝ) (hf : ∀ j x, ‖f j x‖ ≤ 1)
    (F : J → (ι → X) → ℝ) (hF : ∀ j x, ‖F j x‖ ≤ 1)
    (j : {j : J // j ∈ active.erase b})
    (v : WitnessOutputIndex (ι := ι) active b kind → X) :
    ‖addedSlotTest active b kind f F j v‖ ≤ 1 := by
  unfold addedSlotTest
  split_ifs
  · exact hF j.val _
  · exact hf j.val _

theorem norm_addedProductTest_le_one (active : Finset J) (b : J) (kind : J → Bool)
    (f : J → X → ℝ) (hf : ∀ j x, ‖f j x‖ ≤ 1)
    (F : J → (ι → X) → ℝ) (hF : ∀ j x, ‖F j x‖ ≤ 1)
    (v : WitnessOutputIndex (ι := ι) active b kind → X) :
    ‖addedProductTest active b kind f F v‖ ≤ 1 := by
  unfold addedProductTest
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _)
    (fun j _ => norm_addedSlotTest_le_one active b kind f hf F hF j v)

section Measurable

variable [MeasurableSpace X] [MeasurableSpace Y]

theorem measurable_chosenTest (spatial : Option ι → Y → X)
    (hspatial : ∀ i, Measurable (spatial i)) (kind : J → Bool)
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j))
    (F : J → (ι → X) → ℝ) (hF : ∀ j, Measurable (F j)) (j : J) :
    Measurable (chosenTest spatial kind f F j) := by
  change Measurable (fun y =>
    if kind j = true then F j (fun i => spatial (some i) y) else f j (spatial none y))
  by_cases h : kind j = true
  · simp only [ite_eq_left h]
    exact (hF j).comp (Measurable.of_eval fun i => hspatial (some i))
  · simp only [ite_eq_right h]
    exact (hf j).comp (hspatial none)

theorem measurable_addedSlotTest (active : Finset J) (b : J) (kind : J → Bool)
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j))
    (F : J → (ι → X) → ℝ) (hF : ∀ j, Measurable (F j))
    (j : {j : J // j ∈ active.erase b}) :
    Measurable (addedSlotTest active b kind f F j) := by
  unfold addedSlotTest
  split_ifs
  · exact (hF j.val).comp (Measurable.of_eval fun i => measurable_pi_apply _)
  · exact (hf j.val).comp (measurable_pi_apply _)

theorem measurable_addedProductTest (active : Finset J) (b : J) (kind : J → Bool)
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j))
    (F : J → (ι → X) → ℝ) (hF : ∀ j, Measurable (F j)) :
    Measurable (addedProductTest active b kind f F) := by
  exact Finset.measurable_prod (active.erase b).attach
    (fun j _ => measurable_addedSlotTest active b kind f hf F hF j)

end Measurable

section ActualGeometry

variable {Z B : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}
  (G : Geometry μ π T Y B ι)
  (a : J → ℤ) (ha : ∀ j, a j ≠ 0) (b : J)
  (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
  (hmarg : ∀ j, MeasurePreserving (fun x : J → Y => x j) ρ G.mass)
  (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun j => (a j : ℝ)) t) ρ ρ)
  (active : Finset J) (kind : J → Bool)

/-- The coordinate array used above is definitionally the array in the
actual constructed Geometry. -/
theorem outputCoordinates_eq_geometry (z : J → Y) :
    outputCoordinates G.spatial active b kind z =
      fun k => (geometry μ π T G a ha b ρ hmarg hinv
        (witnessSelection active b kind)).spatial (some k) z := rfl

end ActualGeometry

end LinearPointwiseFull.SelectedWitnessCoordinates

module

public import LinearPointwiseFull.SuspensionWitness
public import LinearPointwiseFull.ContinuousPhaseTests

@[expose] public section

/-!
# The finite distinct initial slope slots

Two phase coordinates at slopes one and two are adjoined to the original
slopes. The actual index is a finite set of integers, so no duplicate slope
is introduced. Every added spatial test is identically one.
-/

open MeasureTheory
open scoped Topology BigOperators

namespace LinearPointwiseFull.InitialSlopeSlots

open SelectedExtension SuspensionWitness ContinuousPhaseTests SelectedLaw

variable {d : ℕ}

def slopeSet (a : Fin d → ℤ) : Finset ℤ :=
  insert 1 (insert 2 (Finset.univ.image a))

abbrev Slot (a : Fin d → ℤ) := {b : ℤ // b ∈ slopeSet a}

def slope (a : Fin d → ℤ) (j : Slot a) : ℤ := j.val

def oneSlot (a : Fin d → ℤ) : Slot a := ⟨1, by simp [slopeSet]⟩

def twoSlot (a : Fin d → ℤ) : Slot a := ⟨2, by simp [slopeSet]⟩

def originalSlot (a : Fin d → ℤ) (j : Fin d) : Slot a :=
  ⟨a j, by
    simp only [slopeSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr ⟨j, rfl⟩)⟩

theorem originalSlot_injective (a : Fin d → ℤ) (ha : Function.Injective a) :
    Function.Injective (originalSlot a) := by
  intro i j hij
  exact ha (congrArg Subtype.val hij)

theorem slope_injective (a : Fin d → ℤ) : Function.Injective (slope a) := Subtype.val_injective

theorem slope_ne_zero (a : Fin d → ℤ) (ha0 : ∀ j, a j ≠ 0) (j : Slot a) : slope a j ≠ 0 := by
  have hj := j.property
  simp only [slopeSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hj
  rcases hj with h | h | ⟨i, hi⟩
  · simp only [slope, h]; norm_num
  · simp only [slope, h]; norm_num
  · change j.val ≠ 0
    exact hi ▸ ha0 i

variable {X : Type*}

noncomputable def liftedInput (a : Fin d → ℤ) (r : Fin d → X → ℝ) (j : Slot a) : X → ℝ :=
  if h : ∃ i, a i = j.val then r (Classical.choose h) else fun _ => 1

theorem liftedInput_original (a : Fin d → ℤ) (ha : Function.Injective a)
    (r : Fin d → X → ℝ) (j : Fin d) : liftedInput a r (originalSlot a j) = r j := by
  have hj : ∃ i, a i = (originalSlot a j).val := ⟨j, rfl⟩
  rw [liftedInput, dite_eq_left hj]
  exact congrArg r (ha (Classical.choose_spec hj))

theorem liftedInput_off (a : Fin d → ℤ) (r : Fin d → X → ℝ) (j : Slot a)
    (hj : j ∉ Finset.univ.image (originalSlot a)) : liftedInput a r j = fun _ => 1 := by
  apply dite_eq_right
  rintro ⟨i, hi⟩
  apply hj
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Subtype.ext hi⟩

theorem measurable_liftedInput [MeasurableSpace X]
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j))
    (j : Slot a) : Measurable (liftedInput a r j) := by
  unfold liftedInput
  split_ifs <;> first | exact hr _ | exact measurable_const

theorem norm_liftedInput_le_one
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (j : Slot a) (x : X) : ‖liftedInput a r j x‖ ≤ 1 := by
  unfold liftedInput
  split_ifs <;> first | exact hrb _ _ | norm_num

theorem prod_liftedInput (a : Fin d → ℤ) (ha : Function.Injective a)
    (r : Fin d → X → ℝ) (z : Slot a → X) :
    (∏ j, liftedInput a r j (z j)) = ∏ i, r i (z (originalSlot a i)) := by
  calc
    _ = ∏ j ∈ Finset.univ.image (originalSlot a), liftedInput a r j (z j) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j hj hjoff
      rw [liftedInput_off a r j hjoff]
    _ = ∏ i, liftedInput a r (originalSlot a i) (z (originalSlot a i)) :=
      Finset.prod_image (fun i _ j _ hij => originalSlot_injective a ha hij)
    _ = _ := by simp_rw [liftedInput_original a ha]

theorem liftedInput_centered [MeasurableSpace X]
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z)
    (a : Fin d → ℤ) (ha : Function.Injective a) (r : Fin d → X → ℝ)
    (hc : ∃ j, factorAverage μ π (r j) =ᵐ[μ.map π] 0) :
    ∃ j, factorAverage μ π (liftedInput a r j) =ᵐ[μ.map π] 0 := by
  obtain ⟨j, hj⟩ := hc
  exact ⟨originalSlot a j, by simpa only [liftedInput_original a ha] using hj⟩

noncomputable def phaseTest (a : Fin d → ℤ) (α β : C(UnitAddCircle, ℝ)) :
    C(Slot a → UnitAddCircle, ℝ) where
  toFun u := phaseWeight α β (u (oneSlot a)) (u (twoSlot a))
  continuous_toFun :=
    (α.continuous.comp (((continuous_apply (oneSlot a)).nsmul 2).sub
      (continuous_apply (twoSlot a)))).mul
    (β.continuous.comp ((continuous_apply (twoSlot a)).sub (continuous_apply (oneSlot a))))

theorem norm_phaseTest_le_one (a : Fin d → ℤ) (α β : C(UnitAddCircle, ℝ))
    (hα : ∀ u, ‖α u‖ ≤ 1) (hβ : ∀ u, ‖β u‖ ≤ 1) (u : Slot a → UnitAddCircle) :
    ‖phaseTest a α β u‖ ≤ 1 := by
  change ‖α _ * β _‖ ≤ 1
  rw [norm_mul]
  exact (mul_le_mul (hα _) (hβ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)

theorem weightedPhaseTest_flowSample [MeasurableSpace X]
    (T : X ≃ᵐ X) (a : Fin d → ℤ) (ha : Function.Injective a)
    (r : Fin d → X → ℝ) (α β : C(UnitAddCircle, ℝ)) (t : ℝ) (ux : UnitAddCircle × X) :
    weightedPhaseTest Prod.fst (fun j y => liftedInput a r j y.2) (phaseTest a α β)
      (FlowAverages.flowSample (SuspensionFlow.action T) (fun j => (slope a j : ℝ)) (t, ux)) =
      weightedProduct T a r α β (t, ux) := by
  rw [weightedProduct_eq_phaseWeight]
  change phaseWeight α β (SuspensionFlow.action T (((1 : ℤ) : ℝ) * t) ux).1
      (SuspensionFlow.action T (((2 : ℤ) : ℝ) * t) ux).1 *
      (∏ j, liftedInput a r j (SuspensionFlow.action T ((slope a j : ℝ) * t) ux).2) = _
  norm_num only [Int.cast_one, Int.cast_ofNat, one_mul]
  rw [prod_liftedInput a ha]
  rfl

end LinearPointwiseFull.InitialSlopeSlots

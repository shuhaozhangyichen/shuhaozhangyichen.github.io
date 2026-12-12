module

public import LinearPointwiseFull.SelectedCopyLaw
public import LinearPointwiseFull.ConditionalProductConditioning

@[expose] public section

/-!
# Reducing small copy laws to complete groups of original slots

The copy induction ranges over arbitrary injective output sublists. Its
small case is obtained by projecting the complete output groups in their
one or two occupied time slots. All laws keep the full parameter array.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace LinearPointwiseFull.SelectedSmallCopyReduction

open AdmissibleGeometry SelectedCopyData SelectedCopyLaw SelectedExtensionFlow
  ConditionalJoinings ConditionalProductConditioning

variable {X Z Y B ι I A D : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

theorem outputCopyLaw_reindex
    (G : Geometry μ π T Y B ι) (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (q : D → ι × I) (h : OutputCopyLaw G ρ q)
    (r : A → D) (hr : Function.Injective r) : OutputCopyLaw G ρ (q ∘ r) := by
  let F : (D → X) → A → X := fun x j => x (r j)
  have hF : Measurable F := Measurable.of_eval (fun j => measurable_pi_apply (r j))
  filter_upwards [h] with p hp
  calc
    _ = ((conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y j => coordinate G q j y)).map F := by
      rw [Measure.map_map hF (Measurable.of_eval (coordinate_measurable G q))]
      rfl
    _ = (Measure.pi (fun j => conditionalLaw μ π (label G q j p))).map F := by rw [hp]
    _ = _ := pi_map_reindex _ r hr

def completeSlotIndex (s : Finset I) (p : ι × s) : ι × I := (p.1, p.2.val)

theorem completeSlotIndex_injective (s : Finset I) :
    Function.Injective (completeSlotIndex (ι := ι) s) := by
  intro p q h
  change (p.1, p.2.val) = (q.1, q.2.val) at h
  apply Prod.ext
  · exact congrArg (fun v : ι × I => v.1) h
  · exact Subtype.ext (congrArg (fun v : ι × I => v.2) h)

theorem small_sublist_of_complete_slots
    (G : Geometry μ π T Y B ι) (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (hcomplete : ∀ s : Finset I, s.card ≤ 2 →
      OutputCopyLaw G ρ (completeSlotIndex (ι := ι) s))
    (q : A → ι × I) (hq : Function.Injective q)
    (hsmall : (Finset.univ.image (fun j => (q j).2)).card ≤ 2) :
    OutputCopyLaw G ρ q := by
  classical
  let s := Finset.univ.image (fun j => (q j).2)
  let r : A → ι × s := fun j => ((q j).1, ⟨(q j).2, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
  have hr : Function.Injective r := by
    intro j k hjk
    apply hq
    exact congrArg (completeSlotIndex s) hjk
  exact outputCopyLaw_reindex G ρ (completeSlotIndex s) (hcomplete s hsmall) r hr

/-- The small induction cases reduce to one full original output group,
or two distinct full groups, irrespective of the sublist indexing type. -/
theorem small_sublist_of_one_and_two_groups
    (G : Geometry μ π T Y B ι) (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (hone : ∀ i : I, OutputCopyLaw G ρ (fun l : ι => (l, i)))
    (htwo : ∀ i j : I, i ≠ j → OutputCopyLaw G ρ
      (Sum.elim (fun l : ι => (l, i)) (fun l : ι => (l, j))))
    (q : A → ι × I) (hq : Function.Injective q)
    (hsmall : (Finset.univ.image (fun j => (q j).2)).card ≤ 2) :
    OutputCopyLaw G ρ q := by
  classical
  let s := Finset.univ.image (fun j : A => (q j).2)
  have hmem (j : A) : (q j).2 ∈ s := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by
    change s.card ≤ 2 at hsmall
    omega
  rcases hcases with hzero | honecard | htwocard
  · have hs : s = ∅ := Finset.card_eq_zero.mp hzero
    haveI : IsEmpty A := ⟨fun j => by simpa only [hs, Finset.notMem_empty] using hmem j⟩
    filter_upwards [] with p
    let m := (conditionalLaw ρ (parameterArray G.parameter) p).map
      (fun y j => coordinate G q j y)
    letI : IsProbabilityMeasure m :=
      (Measure.isProbabilityMeasure_map_iff
        (Measurable.of_eval (coordinate_measurable G q)).aemeasurable).mpr inferInstance
    change m = _
    apply Measure.ext
    intro E hE
    rcases Set.eq_empty_or_nonempty E with hE0 | ⟨x, hx⟩
    · simp [hE0]
    · have hEu : E = Set.univ := Set.eq_univ_of_forall (fun y => by
        rw [Subsingleton.elim y x]
        exact hx)
      simp [hEu]
  · obtain ⟨i, hsi⟩ := Finset.card_eq_one.mp honecard
    have hall (j : A) : (q j).2 = i := by simpa only [hsi, Finset.mem_singleton] using hmem j
    let r : A → ι := fun j => (q j).1
    have heq : (fun l : ι => (l, i)) ∘ r = q := by
      funext j
      exact Prod.ext rfl (hall j).symm
    have hr : Function.Injective r := by
      intro j k hjk
      apply hq
      exact Prod.ext hjk ((hall j).trans (hall k).symm)
    rw [← heq]
    exact outputCopyLaw_reindex G ρ (fun l : ι => (l, i)) (hone i) r hr
  · obtain ⟨i, j, hij, hsij⟩ := Finset.card_eq_two.mp htwocard
    have hall (k : A) : (q k).2 = i ∨ (q k).2 = j := by
      simpa only [hsij, Finset.mem_insert, Finset.mem_singleton] using hmem k
    let t : ι ⊕ ι → ι × I := Sum.elim (fun l => (l, i)) (fun l => (l, j))
    let r : A → ι ⊕ ι := fun k => if (q k).2 = i then Sum.inl (q k).1 else Sum.inr (q k).1
    have heq : t ∘ r = q := by
      funext k
      by_cases hki : (q k).2 = i
      · simp only [Function.comp_apply, r, t, if_pos hki, Sum.elim_inl]
        exact Prod.ext rfl hki.symm
      · have hkj := (hall k).resolve_left hki
        simp only [Function.comp_apply, r, t, if_neg hki, Sum.elim_inr]
        exact Prod.ext rfl hkj.symm
    have hr : Function.Injective r := by
      intro k l hkl
      apply hq
      simpa only [Function.comp_def] using (congrFun heq k).symm.trans
        ((congrArg t hkl).trans (congrFun heq l))
    rw [← heq]
    exact outputCopyLaw_reindex G ρ t (htwo i j hij) r hr

end LinearPointwiseFull.SelectedSmallCopyReduction

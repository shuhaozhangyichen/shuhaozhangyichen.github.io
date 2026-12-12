module

public import LinearPointwiseFull.FlowMean
public import Mathlib.MeasureTheory.Measure.MeasuredSets

@[expose] public section

/-!
# Extending rectangle domination to the product sigma-algebra

Finite disjoint rectangle partitions give the inequality on their finite
unions. Approximation in the sum of the two finite measures then gives it on
every measurable set.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace LinearPointwiseFull.RectangleDomination

theorem measure_le_of_semiring
    {X : Type*} [mX : MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (C : Set (Set X)) (hC : IsSetSemiring C) (hCu : Set.univ ∈ C)
    (hgen : mX = MeasurableSpace.generateFrom C)
    (hle : ∀ s ∈ C, μ s ≤ ν s) : μ ≤ ν := by
  classical
  have hCm : ∀ s ∈ C, MeasurableSet s := fun s hs =>
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hs
  have hfinite : ∀ t ∈ supClosure C, μ t ≤ ν t := by
    intro t ht
    obtain ⟨P, hP⟩ := hC.mem_supClosure_iff.mp ht
    have hU : (⋃ s ∈ P.parts, s) = t := by
      simpa only [Finset.sup_set_eq_biUnion, id_eq] using P.sup_parts
    have hμU : μ (⋃ s ∈ P.parts, s) = ∑ s ∈ P.parts, μ s := by
      simpa only [id_eq] using measure_biUnion_finset (μ := μ) P.disjoint (fun s hs => hCm s (hP hs))
    have hνU : ν (⋃ s ∈ P.parts, s) = ∑ s ∈ P.parts, ν s := by
      simpa only [id_eq] using measure_biUnion_finset (μ := ν) P.disjoint (fun s hs => hCm s (hP hs))
    rw [← hU, hμU, hνU]
    exact Finset.sum_le_sum (fun s hs => hle s (hP hs))
  apply Measure.le_iff.mpr
  intro s hs
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨t, ht, herror⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
    (μ := μ + ν) hC ⟨{Set.univ}, Set.countable_singleton _, by simpa using hCu, by simp⟩
    hgen hs (show (0 : ℝ≥0∞) < ε by exact_mod_cast hε)
  have hμ : μ s ≤ μ t + μ (symmDiff t s) := by
    have hh := (tsub_le_iff_left.mp (le_measure_symmDiff (μ := μ) (s₁ := s) (s₂ := t)))
    simpa only [symmDiff_comm s t, add_comm] using hh
  have hν : ν t ≤ ν s + ν (symmDiff t s) := by
    have hh := (tsub_le_iff_left.mp (le_measure_symmDiff (μ := ν) (s₁ := t) (s₂ := s)))
    simpa only [add_comm] using hh
  calc
    μ s ≤ μ t + μ (symmDiff t s) := hμ
    _ ≤ ν t + μ (symmDiff t s) := add_le_add (hfinite t ht) le_rfl
    _ ≤ (ν s + ν (symmDiff t s)) + μ (symmDiff t s) := add_le_add hν le_rfl
    _ = ν s + (μ + ν) (symmDiff t s) := by rw [Measure.add_apply]; ac_rfl
    _ ≤ ν s + ε := add_le_add le_rfl herror.le

def measurableRectangles {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] :
    Set (Set (X × Y)) :=
  Set.image2 (· ×ˢ ·) {s : Set X | MeasurableSet s} {t : Set Y | MeasurableSet t}

theorem isSetSemiring_measurableRectangles
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] :
    IsSetSemiring (measurableRectangles (X := X) (Y := Y)) := by
  classical
  constructor
  · exact ⟨∅, MeasurableSet.empty, Set.univ, MeasurableSet.univ, by simp⟩
  · rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨u, hu, v, hv, rfl⟩
    exact ⟨s ∩ u, hs.inter hu, t ∩ v, ht.inter hv, by ext x; simp; tauto⟩
  · rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨u, hu, v, hv, rfl⟩
    let A : Set (X × Y) := (s \ u) ×ˢ t
    let B : Set (X × Y) := (s ∩ u) ×ˢ (t \ v)
    refine ⟨{A, B}, ?_, ?_, ?_⟩
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact ⟨s \ u, hs.diff hu, t, ht, rfl⟩
      · exact ⟨s ∩ u, hs.inter hu, t \ v, ht.diff hv, rfl⟩
    · have hd : Disjoint A B := by
        apply Set.disjoint_left.mpr
        intro x hxA hxB
        exact hxA.1.2 hxB.1.2
      intro r hr q hq hrq
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr hq
      rcases hr with rfl | rfl <;> rcases hq with rfl | rfl
      · exact False.elim (hrq rfl)
      · exact hd
      · exact hd.symm
      · exact False.elim (hrq rfl)
    · ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert, Set.sUnion_singleton,
        A, B, Set.mem_union, Set.mem_diff, Set.mem_prod, Set.mem_inter_iff]
      tauto

/-- Domination on all measurable rectangles is enough for domination of
finite measures on the whole product sigma-algebra. -/
theorem measure_le_of_rectangles
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ σ : Measure (X × Y)) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hrect : ∀ s : Set X, MeasurableSet s → ∀ t : Set Y, MeasurableSet t →
      ρ (s ×ˢ t) ≤ σ (s ×ˢ t)) : ρ ≤ σ := by
  apply measure_le_of_semiring ρ σ measurableRectangles isSetSemiring_measurableRectangles
    ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, by simp⟩
    generateFrom_prod.symm
  rintro _ ⟨s, hs, t, ht, rfl⟩
  exact hrect s hs t ht

end LinearPointwiseFull.RectangleDomination

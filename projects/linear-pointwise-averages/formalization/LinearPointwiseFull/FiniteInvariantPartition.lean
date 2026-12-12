module

public import LinearPointwiseFull.PowerDensity
public import Mathlib.Data.Nat.Find

/-! # Finite ergodic partitions from a uniform lower mass bound

The only input here is a positive lower bound for non-null strictly invariant
measurable sets. A maximal finite disjoint family is then an almost-everywhere
partition into invariant atoms. No decomposition theorem is assumed.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.FiniteInvariantPartition

variable {X : Type*} [MeasurableSpace X]

structure InvariantFamily (μ : Measure X) (R : X → X) (C : Finset (Set X)) : Prop where
  measurable : ∀ E ∈ C, MeasurableSet E
  invariant : ∀ E ∈ C, R ⁻¹' E = E
  nonnull : ∀ E ∈ C, μ E ≠ 0
  disjoint : Set.PairwiseDisjoint (C : Set (Set X)) id

theorem InvariantFamily.empty (μ : Measure X) (R : X → X) :
    InvariantFamily μ R ∅ := by
  constructor <;> simp

theorem InvariantFamily.erase {μ : Measure X} {R : X → X} {C : Finset (Set X)}
    (hC : InvariantFamily μ R C) (E : Set X) :
    InvariantFamily μ R (C.erase E) := by
  classical
  exact ⟨fun A hA => hC.measurable A (Finset.mem_of_mem_erase hA),
    fun A hA => hC.invariant A (Finset.mem_of_mem_erase hA),
    fun A hA => hC.nonnull A (Finset.mem_of_mem_erase hA),
    fun A hA B hB hAB => hC.disjoint (Finset.mem_of_mem_erase hA)
      (Finset.mem_of_mem_erase hB) hAB⟩

theorem InvariantFamily.insert {μ : Measure X} {R : X → X} {C : Finset (Set X)}
    (hC : InvariantFamily μ R C) (A : Set X)
    (hAm : MeasurableSet A) (hAi : R ⁻¹' A = A) (hAn : μ A ≠ 0)
    (hAd : ∀ E ∈ C, Disjoint A E) :
    InvariantFamily μ R (insert A C) ∧ (insert A C).card = C.card + 1 := by
  classical
  have hnot : A ∉ C := by
    intro hA
    have hz : A = ∅ := disjoint_self.mp (hAd A hA)
    exact hAn (hz ▸ measure_empty)
  constructor
  · constructor
    · intro E hE
      rcases Finset.mem_insert.mp hE with rfl | hE
      · exact hAm
      · exact hC.measurable E hE
    · intro E hE
      rcases Finset.mem_insert.mp hE with rfl | hE
      · exact hAi
      · exact hC.invariant E hE
    · intro E hE
      rcases Finset.mem_insert.mp hE with rfl | hE
      · exact hAn
      · exact hC.nonnull E hE
    · intro E hE F hF hEF
      rcases Finset.mem_insert.mp hE with hEA | hEC
      · subst E
        rcases Finset.mem_insert.mp hF with hFA | hFC
        · exact (hEF hFA.symm).elim
        · exact hAd F hFC
      · rcases Finset.mem_insert.mp hF with hFA | hFC
        · subst F
          exact (hAd E hEC).symm
        · exact hC.disjoint hEC hFC hEF
  · exact Finset.card_insert_of_notMem hnot

theorem InvariantFamily.card_le
    (μ : Measure X) [IsProbabilityMeasure μ] (R : X → X) (N : ℕ)
    (hbound : ∀ E : Set X, MeasurableSet E → R ⁻¹' E = E → μ E ≠ 0 →
      1 ≤ (N : ℝ) * μ.real E)
    {C : Finset (Set X)} (hC : InvariantFamily μ R C) : C.card ≤ N := by
  classical
  have hsum : (C.card : ℝ) ≤ ∑ E ∈ C, (N : ℝ) * μ.real E := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      (Finset.sum_le_sum fun E hE => hbound E (hC.measurable E hE)
        (hC.invariant E hE) (hC.nonnull E hE))
  have hunion : μ.real (⋃ E ∈ C, E) = ∑ E ∈ C, μ.real E := by
    simpa only [id_eq] using
      (measureReal_biUnion_finset (μ := μ) hC.disjoint hC.measurable)
  rw [← Finset.mul_sum, ← hunion] at hsum
  have hmass : μ.real (⋃ E ∈ C, E) ≤ 1 := by
    simpa using (measureReal_mono (subset_univ (⋃ E ∈ C, E)))
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hcard : (C.card : ℝ) ≤ N := hsum.trans (by nlinarith)
  exact_mod_cast hcard

theorem exists_maximal_invariantFamily
    (μ : Measure X) [IsProbabilityMeasure μ] (R : X → X) (N : ℕ)
    (hbound : ∀ E : Set X, MeasurableSet E → R ⁻¹' E = E → μ E ≠ 0 →
      1 ≤ (N : ℝ) * μ.real E) :
    ∃ C : Finset (Set X), InvariantFamily μ R C ∧
      ∀ D : Finset (Set X), InvariantFamily μ R D → D.card ≤ C.card := by
  classical
  let P : ℕ → Prop := fun n => ∃ C : Finset (Set X), InvariantFamily μ R C ∧ C.card = n
  have hzero : P 0 := ⟨∅, InvariantFamily.empty μ R, rfl⟩
  obtain ⟨C, hC, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le N) hzero
  refine ⟨C, hC, fun D hD => ?_⟩
  rw [hcard]
  exact Nat.le_findGreatest (hD.card_le μ R N hbound) ⟨D, hD, rfl⟩

theorem maximal_invariantFamily_covers
    (μ : Measure X) (R : X → X) {C : Finset (Set X)}
    (hC : InvariantFamily μ R C)
    (hmax : ∀ D : Finset (Set X), InvariantFamily μ R D → D.card ≤ C.card) :
    ∀ᵐ x ∂μ, ∃ E ∈ C, x ∈ E := by
  classical
  let U : Set X := ⋃ E ∈ C, E
  have hUm : MeasurableSet U := MeasurableSet.biUnion C.countable_toSet hC.measurable
  have hUi : R ⁻¹' U = U := by
    ext x
    simp only [U, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨E, hE, hx⟩
      refine ⟨E, hE, ?_⟩
      change x ∈ R ⁻¹' E at hx
      rwa [hC.invariant E hE] at hx
    · rintro ⟨E, hE, hx⟩
      refine ⟨E, hE, ?_⟩
      change x ∈ R ⁻¹' E
      rwa [hC.invariant E hE]
  have hnull : μ Uᶜ = 0 := by
    by_contra hnon
    have hnew := hC.insert Uᶜ hUm.compl (by rw [preimage_compl, hUi]) hnon (by
      intro E hE
      exact Set.disjoint_left.mpr (by
        intro x hx hxE
        exact hx (mem_iUnion.mpr ⟨E, mem_iUnion.mpr ⟨hE, hxE⟩⟩)))
    have := hmax (insert Uᶜ C) hnew.1
    rw [hnew.2] at this
    omega
  exact (show ∀ᵐ x ∂μ, x ∈ U from mem_ae_iff.mpr hnull).mono (by
    intro x hx
    obtain ⟨E, hxE⟩ := mem_iUnion.mp hx
    obtain ⟨hE, hxE⟩ := mem_iUnion.mp hxE
    exact ⟨E, hE, hxE⟩)

theorem maximal_invariantFamily_atom
    (μ : Measure X) (R : X → X) {C : Finset (Set X)}
    (hC : InvariantFamily μ R C)
    (hmax : ∀ D : Finset (Set X), InvariantFamily μ R D → D.card ≤ C.card)
    (E : Set X) (hE : E ∈ C) (A : Set X) (hAm : MeasurableSet A)
    (hAi : R ⁻¹' A = A) : μ (E ∩ A) = 0 ∨ μ (E \ A) = 0 := by
  classical
  by_contra hn
  push_neg at hn
  let D := C.erase E
  have hD : InvariantFamily μ R D := hC.erase E
  have hleft : ∀ F ∈ D, Disjoint (E ∩ A) F := by
    intro F hF
    exact (hC.disjoint hE (Finset.mem_of_mem_erase hF)
      (Ne.symm (Finset.ne_of_mem_erase hF))).mono_left inter_subset_left
  have hright : ∀ F ∈ D, Disjoint (E \ A) F := by
    intro F hF
    exact (hC.disjoint hE (Finset.mem_of_mem_erase hF)
      (Ne.symm (Finset.ne_of_mem_erase hF))).mono_left sdiff_subset
  obtain ⟨hD1, hcard1⟩ := hD.insert (E ∩ A) ((hC.measurable E hE).inter hAm)
    (by rw [preimage_inter, hC.invariant E hE, hAi]) hn.1 hleft
  obtain ⟨hD2, hcard2⟩ := hD1.insert (E \ A) ((hC.measurable E hE).diff hAm)
    (by rw [preimage_diff, hC.invariant E hE, hAi]) hn.2 (by
      intro F hF
      rcases Finset.mem_insert.mp hF with rfl | hF
      · exact Set.disjoint_left.mpr (by intro x hx hx'; exact hx.2 hx'.2)
      · exact hright F hF)
  have hcardD : D.card + 1 = C.card := Finset.card_erase_add_one hE
  have htoo := hmax (insert (E \ A) (insert (E ∩ A) D)) hD2
  omega

theorem invariantFamily_ae_unique
    (μ : Measure X) (R : X → X) {C : Finset (Set X)}
    (hC : InvariantFamily μ R C)
    (hcover : ∀ᵐ x ∂μ, ∃ E ∈ C, x ∈ E) :
    ∀ᵐ x ∂μ, ∃! i : (C : Set (Set X)), x ∈ (i : Set X) := by
  filter_upwards [hcover] with x hx
  obtain ⟨E, hE, hxE⟩ := hx
  refine ⟨⟨E, hE⟩, hxE, ?_⟩
  rintro ⟨F, hF⟩ hxF
  apply Subtype.ext
  by_contra hFE
  exact (Set.disjoint_left.mp (hC.disjoint hF hE hFE)) hxF hxE

/-- The uniform lower mass bound produces actual finitely many invariant atoms. -/
theorem exists_finite_invariant_atoms
    (μ : Measure X) [IsProbabilityMeasure μ] (R : X → X) (N : ℕ)
    (hbound : ∀ E : Set X, MeasurableSet E → R ⁻¹' E = E → μ E ≠ 0 →
      1 ≤ (N : ℝ) * μ.real E) :
    ∃ C : Finset (Set X), InvariantFamily μ R C ∧ C.card ≤ N ∧
      (∀ᵐ x ∂μ, ∃! i : (C : Set (Set X)), x ∈ (i : Set X)) ∧
      ∀ E ∈ C, ∀ A : Set X, MeasurableSet A → R ⁻¹' A = A →
        μ (E ∩ A) = 0 ∨ μ (E \ A) = 0 := by
  obtain ⟨C, hC, hmax⟩ := exists_maximal_invariantFamily μ R N hbound
  exact ⟨C, hC, hC.card_le μ R N hbound,
    invariantFamily_ae_unique μ R hC (maximal_invariantFamily_covers μ R hC hmax),
    fun E hE A hAm hAi => maximal_invariantFamily_atom μ R hC hmax E hE A hAm hAi⟩

end LinearPointwiseFull.FiniteInvariantPartition

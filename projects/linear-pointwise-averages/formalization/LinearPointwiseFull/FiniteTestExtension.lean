module

public import LinearPointwiseFull.BoundedRankNormalization

/-! Zero extension of actual finite testing families to the integer time window. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
open LinearPointwiseFull.ConditionalRankTest
open LinearPointwiseFull.ConditionalRankAlgebra
open LinearPointwiseFull.RankBessel

namespace LinearPointwiseFull.RepeatedObservation

variable {X : Type*} [MeasurableSpace X]

/-- The canonical finite index associated with an integer in `[0,m)`. -/
def intervalIndex (m : ℕ) (n : integerInterval m) : Fin m :=
  ⟨n.1.toNat, by have h := Finset.mem_Ico.mp n.2; omega⟩

@[simp] theorem intervalIndex_coe (m : ℕ) (n : integerInterval m) :
    ((intervalIndex m n : ℕ) : ℤ) = n.1 := by
  have h := Finset.mem_Ico.mp n.2
  simp only [intervalIndex]
  omega

/-- A finite function family is zero outside the actual averaging window. -/
noncomputable def finiteExtend {m : ℕ} (v : Fin m → X → ℝ) (n : ℤ) (x : X) : ℝ :=
  if h : n ∈ integerInterval m then v (intervalIndex m ⟨n, h⟩) x else 0

theorem finiteExtend_on {m : ℕ} (v : Fin m → X → ℝ) (i : Fin m) :
    finiteExtend v (i : ℤ) = v i := by
  have hi : (i : ℤ) ∈ integerInterval m := by
    apply Finset.mem_Ico.mpr
    constructor <;> omega
  unfold finiteExtend
  simp only [dif_pos hi]
  congr 1

 theorem measurable_finiteExtend {m : ℕ} (v : Fin m → X → ℝ)
    (hv : ∀ i, Measurable (v i)) (n : ℤ) : Measurable (finiteExtend v n) := by
  classical
  unfold finiteExtend
  split_ifs
  · exact hv _
  · exact measurable_const

theorem norm_finiteExtend_le {m : ℕ} (v : Fin m → X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ i x, ‖v i x‖ ≤ B) (n : ℤ) (x : X) : ‖finiteExtend v n x‖ ≤ B := by
  classical
  unfold finiteExtend
  split_ifs
  · exact hv _ x
  · simpa only [norm_zero] using hB

theorem sum_integerInterval_eq_sum_fin (m : ℕ) (F : ℤ → ℝ) :
    (∑ n ∈ integerInterval m, F n) = ∑ i : Fin m, F (i : ℤ) := by
  rw [TimeShiftAveraging.sum_integerInterval_eq_sum_range]
  exact (Fin.sum_univ_eq_sum_range (fun n => F (n : ℤ)) m).symm

/-- Zero extension introduces no additional vector into the finite conditional span. -/
theorem finrank_finiteExtend_le {m : ℕ} (ρ : Measure X) [IsProbabilityMeasure ρ]
    (v : Fin m → X → ℝ) (hv : ∀ i, Measurable (v i))
    (B : ℝ) (hB : 0 ≤ B) (hvb : ∀ i x, ‖v i x‖ ≤ B) :
    Module.finrank ℝ (finiteSpan (integerInterval m) (fun n =>
      (MemLp.of_bound (p := 2) (μ := ρ) (measurable_finiteExtend v hv n).aestronglyMeasurable B
        (ae_of_all _ (norm_finiteExtend_le v B hB hvb n))).toLp (finiteExtend v n))) ≤
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
      (MemLp.of_bound (p := 2) (μ := ρ) (hv i).aestronglyMeasurable B (ae_of_all _ (hvb i))).toLp (v i))) := by
  unfold finiteSpan
  rw [finrank_span_toLp_eq_germ, finrank_span_toLp_eq_germ]
  let W := Submodule.span ℝ (Set.range fun i => (v i : Germ (ae ρ) ℝ))
  letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  have heq : finiteExtend v n = v (intervalIndex m n) := by
    funext x
    exact dif_pos n.2
  change (finiteExtend v n : Germ (ae ρ) ℝ) ∈ W
  rw [heq]
  exact Submodule.subset_span ⟨intervalIndex m n, rfl⟩

end LinearPointwiseFull.RepeatedObservation

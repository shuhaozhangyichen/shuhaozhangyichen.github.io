module

public import LinearPointwiseFull.DiscreteMaximal
public import Mathlib.Analysis.Convex.Combination

/-!
# The real weight cube in the finite maximal estimate

On a fixed fibre the objective is convex in the entire array of weights.
Every point of the cube belongs to the convex hull of the sign arrays, so the
finite maximum used in the measurable selection is the exact real maximum.
-/

@[expose] public section

open MeasureTheory
open LinearPointwiseFull.ConditionalRankTest

namespace LinearPointwiseFull.DiscreteMaximal

variable {X : Type*} [MeasurableSpace X]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The maximum of finitely many absolute weighted averages is integrable. -/
theorem integrable_weightedMax (ρ : Measure X) (u : ℤ → X → ℝ)
    (hu : ∀ n, Measurable (u n)) (hui : ∀ n, Integrable (u n) ρ)
    (m : ℕ) (A : Cell ι m → ℝ) : Integrable (weightedMax u m A) ρ := by
  let v (i : ι) (x : X) := |(∑ n : ↥(integerInterval m), A (i, n) * u n x) / (m : ℝ)|
  have hv (i : ι) : Integrable (v i) ρ := by
    apply Integrable.abs
    apply Integrable.div_const
    exact integrable_finsetSum _ fun n _ => (hui n).const_mul (A (i, n))
  refine (integrable_finsetSum Finset.univ (fun i _ => hv i)).mono'
    (measurable_weightedMax u hu m A).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j => v j x)
  change ‖Finset.univ.sup' Finset.univ_nonempty (fun j => v j x)‖ ≤ ∑ j, v j x
  rw [hmax, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ v i x from abs_nonneg _)]
  exact Finset.single_le_sum (fun j _ => show 0 ≤ v j x from abs_nonneg _) hi

omit [MeasurableSpace X] in
/-- Convexity before integration, with one common pair of coefficients for all rows. -/
theorem weightedMax_convex_combination (u : ℤ → X → ℝ) (m : ℕ)
    (A B : Cell ι m → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : X) :
    weightedMax u m (a • A + b • B) x ≤
      a * weightedMax u m A x + b * weightedMax u m B x := by
  let value (D : Cell ι m → ℝ) (i : ι) :=
    (∑ n : ↥(integerInterval m), D (i, n) * u n x) / (m : ℝ)
  have hrow (D : Cell ι m → ℝ) (i : ι) : |value D i| ≤ weightedMax u m D x :=
    Finset.le_sup' (fun j => |value D j|) (Finset.mem_univ i)
  unfold weightedMax
  refine (Finset.sup'_le_iff _ _).mpr fun i _ => ?_
  have heq : value (a • A + b • B) i = a * value A i + b * value B i := by
    simp only [value, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  change |value (a • A + b • B) i| ≤ _
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (hrow A i) ha)
    (mul_le_mul_of_nonneg_left (hrow B i) hb)

/-- All real weight arrays bounded by one are dominated by the finite sign maximum. -/
theorem integral_weightedMax_le_signMax [DecidableEq ι] (ρ : Measure X) (u : ℤ → X → ℝ)
    (hu : ∀ n, Measurable (u n)) (hui : ∀ n, Integrable (u n) ρ)
    (m : ℕ) (A : Cell ι m → ℝ) (hA : ∀ c, |A c| ≤ 1) :
    (∫ x, weightedMax u m A x ∂ρ) ≤ signMax ρ u m ι := by
  classical
  let S : Set (Cell ι m → ℝ) := Set.univ.pi (fun _ => {(-1 : ℝ), 1})
  let D : Set (Cell ι m → ℝ) := {B | (∫ x, weightedMax u m B x ∂ρ) ≤ signMax ρ u m ι}
  have hS : S ⊆ D := by
    intro B hB
    let E : Cell ι m → Bool := fun c => decide (B c = 1)
    have hBE : B = signMatrix E := by
      funext c
      have hc : B c ∈ ({(-1 : ℝ), 1} : Set ℝ) := hB c (Set.mem_univ _)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with h | h <;> norm_num [signMatrix, E, h]
    rw [hBE]
    exact Finset.le_sup' (fun F : Cell ι m → Bool => ∫ x, weightedMax u m (signMatrix F) x ∂ρ)
      (Finset.mem_univ E)
  have hD : Convex ℝ D := by
    intro B hB C hC a b ha hb hab
    have hi := integrable_weightedMax (ι := ι) ρ u hu hui m
    have h' := (hi B).const_mul a
    have h'' := (hi C).const_mul b
    change (∫ x, weightedMax u m (a • B + b • C) x ∂ρ) ≤ _
    refine (integral_mono (hi _) (h'.add h'')
      (fun x => weightedMax_convex_combination u m B C ha hb x)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add h' h'', integral_const_mul, integral_const_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hB ha) (mul_le_mul_of_nonneg_left hC hb)).trans
      (by rw [← add_mul, hab, one_mul])
  have hc : A ∈ convexHull ℝ S := by
    apply mem_convexHull_pi
    intro c _
    rw [convexHull_pair, segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    exact abs_le.mp (hA c)
  exact convexHull_min hS hD hc

/-- The maximum in the real cube is attained, and its value is exactly the
finite maximum over sign arrays. This works for each individual fibre law. -/
theorem signMax_isGreatest (ρ : Measure X) (u : ℤ → X → ℝ)
    (hu : ∀ n, Measurable (u n)) (hui : ∀ n, Integrable (u n) ρ)
    (m : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    IsGreatest ((fun A : Cell ι m → ℝ => ∫ x, weightedMax u m A x ∂ρ) ''
      {A | ∀ c, |A c| ≤ 1}) (signMax ρ u m ι) := by
  constructor
  · obtain ⟨E, _, hE⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun E : Cell ι m → Bool => ∫ x, weightedMax u m (signMatrix E) x ∂ρ)
    refine ⟨signMatrix E, ?_, hE.symm⟩
    intro c
    simp only [signMatrix]
    split <;> simp
  · rintro _ ⟨A, hA, rfl⟩
    exact integral_weightedMax_le_signMax ρ u hu hui m A hA

/-- The finite formula for the cube maximum is measurable for a measurable
family of fibre measures. -/
theorem measurable_signMax {Z : Type*} [MeasurableSpace Z]
    (K : ProbabilityTheory.Kernel Z X) (u : ℤ → X → ℝ) (hu : ∀ n, Measurable (u n))
    (m : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    Measurable (fun z => signMax (K z) u m ι) := by
  let score (B : Cell ι m → Bool) (z : Z) :=
    ∫ x, weightedMax u m (signMatrix B) x ∂K z
  have hs (B : Cell ι m → Bool) : Measurable (score B) :=
    (measurable_weightedMax u hu m (signMatrix B)).stronglyMeasurable.integral_kernel.measurable
  have he : (fun z => signMax (K z) u m ι) =
      Finset.univ.sup' Finset.univ_nonempty score := by
    funext z
    simp only [Finset.sup'_apply]
    rfl
  rw [he]
  exact Finset.measurable_sup' Finset.univ_nonempty (fun B _ => hs B)

omit [MeasurableSpace X] in
theorem norm_weightedMax_le_one (u : ℤ → X → ℝ) (hub : ∀ n x, ‖u n x‖ ≤ 1)
    (m : ℕ) (A : Cell ι m → ℝ) (hA : ∀ c, |A c| ≤ 1) (x : X) :
    ‖weightedMax u m A x‖ ≤ 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : ι => |(∑ n : ↥(integerInterval m), A (i, n) * u n x) / (m : ℝ)|)
  rw [weightedMax, hi, Real.norm_eq_abs, abs_abs, abs_div, Nat.abs_cast]
  by_cases hm : m = 0
  · simp [hm]
  refine (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))).mpr ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n : ↥(integerInterval m), (1 : ℝ) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hA _)).trans
        (by simpa [Real.norm_eq_abs] using hub n x)
    _ = _ := by simp

/-- The fibre cost is uniformly bounded at every length, including length zero. -/
theorem abs_signMax_le_one (ρ : Measure X) [IsProbabilityMeasure ρ]
    (u : ℤ → X → ℝ) (hub : ∀ n x, ‖u n x‖ ≤ 1)
    (m : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    |signMax ρ u m ι| ≤ 1 := by
  obtain ⟨E, _, hE⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun E : Cell ι m → Bool => ∫ x, weightedMax u m (signMatrix E) x ∂ρ)
  rw [signMax, hE, ← Real.norm_eq_abs]
  have hb (c : Cell ι m) : |signMatrix E c| ≤ 1 := by
    simp only [signMatrix]
    split <;> simp
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (ae_of_all ρ (norm_weightedMax_le_one u hub m _ hb))

theorem signMax_nonneg (ρ : Measure X) (u : ℤ → X → ℝ)
    (m : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    0 ≤ signMax ρ u m ι := by
  obtain ⟨E, _, hE⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun E : Cell ι m → Bool => ∫ x, weightedMax u m (signMatrix E) x ∂ρ)
  rw [signMax, hE]
  refine integral_nonneg (fun x => ?_)
  exact Finset.le_sup'_of_le _ (Finset.mem_univ (Classical.arbitrary ι)) (abs_nonneg _)

end LinearPointwiseFull.DiscreteMaximal

module

public import LinearPointwiseFull.ObservationSystem

/-! Bounded tests of finite conditional rank and the depth-dependent growth condition of Section 4. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalRankTest
open LinearPointwiseFull.DifferencedRank
open LinearPointwiseFull.RankDifferencing
open LinearPointwiseFull.SharedObservation

namespace LinearPointwiseFull.RepeatedObservation

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X]

/-- With s other observations, s successive differences square the row
budget s times. Only the final budget has to be sublinear. -/
def RankGrowth (s : ℕ) (R : ℕ → ℕ) : Prop :=
  Tendsto (fun m => (R m : ℝ) ^ (2 ^ s : ℕ) / (m : ℝ)) atTop (𝓝 0)

theorem rankGrowth_of_subpolynomial {R : ℕ → ℕ} (hR : SubpolynomialGrowth R) (s : ℕ) :
    RankGrowth s R := by
  have hp : SubpolynomialGrowth (fun m => R m ^ (2 ^ s : ℕ)) := by
    induction s with
    | zero => simpa using hR
    | succ s ih => simpa only [pow_succ 2 s, pow_mul, pow_two] using ih.mul ih
  simpa only [RankGrowth, Nat.cast_pow] using hp.sublinear

theorem RankGrowth.square {R : ℕ → ℕ} {s : ℕ} (h : RankGrowth (s + 1) R) :
    RankGrowth s (fun m => R m ^ 2) := by
  simpa only [RankGrowth, pow_succ' 2 s, pow_mul, Nat.cast_pow] using h

structure RankTestFamily (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) where
  test : ℕ → ℤ → X → ℝ
  measurable : ∀ m n, Measurable (test m n)
  bounded : ∀ m n x, ‖test m n x‖ ≤ 1
  budget : ℕ → ℕ
  rank_le : ∀ m, ∀ᵐ z ∂μ.map π,
    conditionalTestRank μ π (integerInterval m) (test m) (measurable m) (bounded m) z ≤ budget m

variable (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)

noncomputable def RankTestFamily.difference [StandardBorelSpace Z] [Nonempty Z]
    (hπ : Measurable π) (T : X ≃ᵐ X) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T S)
    (F : RankTestFamily μ π) (b₀ q l l' : ℤ) : RankTestFamily μ π where
  test m n x := shiftedTest m (F.test m) T b₀ q l n x *
    shiftedTest m (F.test m) T b₀ q l' n x
  measurable m n := (measurable_shiftedTest m (F.test m) (F.measurable m) T b₀ q l n).mul
    (measurable_shiftedTest m (F.test m) (F.measurable m) T b₀ q l' n)
  bounded m n x := norm_mul_le_one
    (norm_shiftedTest_le_one m (F.test m) (F.bounded m) T b₀ q l n x)
    (norm_shiftedTest_le_one m (F.test m) (F.bounded m) T b₀ q l' n x)
  budget m := F.budget m ^ 2
  rank_le m := conditionalTestRank_differencedTest_le μ π hπ T S hT hfactor
    m (F.test m) (F.measurable m) (F.bounded m) (F.budget m) (F.rank_le m) b₀ q l l'

/-- At depth zero only sublinearity of the current rank is needed. -/
theorem rankTestFamily_one_input
    (hπ : Measurable π) (T : X ≃ᵐ X) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T S)
    (a p : ℤ) (F : RankTestFamily μ π) (hF : RankGrowth 0 F.budget)
    {u : X → ℝ} (hu : MemLp u 2 μ) (hclosure : hu.toLp u ∈ besselClosure μ π T a) :
    Tendsto (fun m => (∑ n ∈ integerInterval m,
      ∫ x, F.test m n x * u (integerIterate T (a * n + p) x) ∂μ) / (m : ℝ))
      atTop (𝓝 0) := by
  have hS := ConditionalJoinings.factor_measurePreserving μ π hπ T S hT (ae_of_all μ hfactor)
  have heq := equivariantConditionalLaw_of_factor μ π T hπ S hT hfactor
  have hpLp := hu.comp_measurePreserving (measurePreserving_integerIterate T hT p)
  have hshift : hpLp.toLp (u ∘ integerIterate T p) ∈ besselClosure μ π T a := by
    have h := besselClosure_comp_integer μ π T a S hT hS heq p hclosure
    rw [Lp.toLp_compMeasurePreserving] at h
    exact h
  have h := besselClosure_pairingAverage_tendsto_zero μ π hπ T a hT
    F.test F.measurable F.bounded F.budget F.rank_le (by simpa [RankGrowth] using hF) hpLp hshift
  apply h.congr
  intro m
  unfold pairingAverage
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change F.test m n x * u (integerIterate T p (integerIterate T (a * n) x)) = _
  rw [← integerIterate_add, add_comm p (a * n)]

end LinearPointwiseFull.RepeatedObservation

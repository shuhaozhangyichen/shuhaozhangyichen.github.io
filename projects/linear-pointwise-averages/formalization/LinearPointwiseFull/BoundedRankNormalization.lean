module

public import LinearPointwiseFull.RepeatedObservationRank

/-!
# Uniformly bounded tests without a unit-bound convention

Normalization is applied to the actual functions and actual conditional
L² spans. The fixed scalar is moved back outside the genuine integrals and
finite averages after the normalized rank theorem has been applied.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.ConditionalRankTest
open LinearPointwiseFull.ConditionalRankAlgebra
open LinearPointwiseFull.ConditionalRankStability
open LinearPointwiseFull.ConditionalSpectralFamily
open LinearPointwiseFull.RankBessel
open LinearPointwiseFull.SelectedExtension

namespace LinearPointwiseFull.RepeatedObservation

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X]

/-- Constant scalar multiplication of actual L² functions cannot increase
the dimension of their finite span. The constants may depend on the index. -/
theorem finrank_scaled_toLp_le {I : Type*} [Fintype I]
    (ρ : Measure X) (F : I → X → ℝ) (hF : ∀ i, MemLp (F i) 2 ρ) (c : I → ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
      ((hF i).const_mul (c i)).toLp (fun x => c i * F i x))) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (hF i).toLp (F i))) := by
  rw [finrank_span_toLp_eq_germ ρ _ (fun i => (hF i).const_mul (c i)),
    finrank_span_toLp_eq_germ ρ F hF]
  have heq : (fun i => ((fun x => c i * F i x) : Germ (ae ρ) ℝ)) =
      fun i => c i • (F i : Germ (ae ρ) ℝ) := by
    funext i
    exact Germ.coe_smul (c i) (F i)
  rw [heq]
  exact finrank_span_smul_le _ _

noncomputable def boundedFiberVector
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (B : ℝ) (hB : ∀ n x, ‖F n x‖ ≤ B) (z : Z) (n : ℤ) :
    Lp ℝ 2 (ConditionalJoinings.conditionalLaw μ π z) :=
  (MemLp.of_bound (hF n).aestronglyMeasurable B (ae_of_all _ (hB n))).toLp (F n)

noncomputable def boundedConditionalTestRank
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (s : Finset ℤ) (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (B : ℝ) (hB : ∀ n x, ‖F n x‖ ≤ B) (z : Z) : ℕ :=
  Module.finrank ℝ (finiteSpan s (boundedFiberVector μ π F hF B hB z))

theorem norm_normalized_le_one {B : ℝ} (hB : 0 < B) {x : ℝ} (hx : ‖x‖ ≤ B) :
    ‖x / B‖ ≤ 1 := by
  rw [norm_div, Real.norm_of_nonneg hB.le]
  exact (div_le_iff₀ hB).mpr (by simpa only [one_mul] using hx)

/-- The normalized conditional rank is bounded by the dimension of the
original, merely uniformly bounded, fibre family. -/
theorem conditionalTestRank_normalized_le
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (s : Finset ℤ) (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (B : ℝ) (hB : 0 < B) (hFb : ∀ n x, ‖F n x‖ ≤ B) (z : Z) :
    conditionalTestRank μ π s (fun n x => F n x / B)
      (fun n => (hF n).div_const B)
      (fun n x => norm_normalized_le_one hB (hFb n x)) z ≤
      boundedConditionalTestRank μ π s F hF B hFb z := by
  unfold conditionalTestRank boundedConditionalTestRank finiteSpan kernelVector boundedFiberVector
  rw [finrank_span_toLp_eq_germ, finrank_span_toLp_eq_germ]
  have heq : (fun n : s => ((fun x => F n x / B) : Germ (ae
      (ConditionalJoinings.conditionalLaw μ π z)) ℝ)) =
      fun n : s => B⁻¹ • (F n : Germ (ae
        (ConditionalJoinings.conditionalLaw μ π z)) ℝ) := by
    funext n
    rw [← Germ.coe_smul]
    congr 1
    funext x
    exact div_eq_inv_mul _ _
  rw [heq]
  exact finrank_span_smul_le _ _

variable [StandardBorelSpace Z] [Nonempty Z]

/-- The repeated-observation rank test with a fixed arbitrary bound on the
testing functions. The input observations remain in their unit normalization. -/
theorem repeated_observation_rank_test_bounded_tests
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    {J : Type*} [Fintype J] (sys : J → ObservationSystem μ π T) (p : J → ℤ)
    (hinj : Function.Injective (fun j => (sys j).slope))
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hcenter : ∃ i, factorAverage (sys i).mass (sys i).factor (g i)
      =ᵐ[(sys i).mass.map (sys i).factor] 0)
    (F : ℕ → ℤ → X → ℝ) (hF : ∀ m n, Measurable (F m n))
    (B : ℝ) (hB : 0 < B) (hFb : ∀ m n x, ‖F m n x‖ ≤ B) (R : ℕ → ℕ)
    (hRank : ∀ m, ∀ᵐ z ∂μ.map π,
      boundedConditionalTestRank μ π (integerInterval m) (F m) (hF m) B (hFb m) z ≤ R m)
    (hR : SubpolynomialGrowth R) :
    Tendsto (fun m => (∑ n ∈ integerInterval m, ∫ x, F m n x *
      ∏ j, kernelAverage (sys j).kernel (g j)
        (integerIterate T ((sys j).slope * n + p j) x) ∂μ) / (m : ℝ)) atTop (𝓝 0) := by
  let tests : RankTestFamily μ π := {
    test := fun m n x => F m n x / B
    measurable := fun m n => (hF m n).div_const B
    bounded := fun m n x => norm_normalized_le_one hB (hFb m n x)
    budget := R
    rank_le := fun m => (hRank m).mono fun z hz =>
      (conditionalTestRank_normalized_le μ π (integerInterval m) (F m) (hF m) B hB (hFb m) z).trans hz
    }
  have h := (centeredTesting_finite μ π T hπ S hT hfactor sys p hinj g hg hgb hcenter tests
    (rankGrowth_of_subpolynomial hR _)).const_mul B
  have hzero : Tendsto (fun m => B * systemAverage μ π T sys p g tests m) atTop (𝓝 0) := by
    simpa only [mul_zero] using h
  apply hzero.congr
  intro m
  unfold systemAverage
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change B * ((F m n x / B) * _) = F m n x * _
  rw [← mul_assoc, mul_div_cancel₀ _ hB.ne']
  rfl

end LinearPointwiseFull.RepeatedObservation

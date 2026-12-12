module

public import LinearPointwiseFull.RankDifferencing

/-!
# Conditional rank of the actual differenced coefficients

The two factors are zero-extended time shifts pulled back along the same
specified integer powers used in the integral identity. Their product rank
is proved in the genuine conditional L² spaces.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalRankTest
open LinearPointwiseFull.ConditionalRankStability
open LinearPointwiseFull.ConditionalRankAlgebra
open LinearPointwiseFull.ConditionalSpectralFamily
open LinearPointwiseFull.RankDifferencing
open LinearPointwiseFull.SharedObservation

namespace LinearPointwiseFull.DifferencedRank

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

/-- Multiplying two actual bounded test families multiplies their fibre
rank bounds. The vectors are identified by their genuine a.e. germs. -/
theorem conditionalTestRank_product_le
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (s : Finset ℤ) (F G : ℤ → X → ℝ)
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (hFb : ∀ n x, ‖F n x‖ ≤ 1) (hGb : ∀ n x, ‖G n x‖ ≤ 1) (z : Z) :
    conditionalTestRank μ π s (fun n x => F n x * G n x)
      (fun n => (hF n).mul (hG n))
      (fun n x => norm_mul_le_one (hFb n x) (hGb n x)) z ≤
      conditionalTestRank μ π s F hF hFb z * conditionalTestRank μ π s G hG hGb z := by
  let κ := ConditionalJoinings.conditionalLaw μ π
  exact finrank_span_product_toLp_le (κ z) (fun n : s => F n) (fun n : s => G n)
    (fun n => memLp_kernel_input κ F hF hFb z n)
    (fun n => memLp_kernel_input κ G hG hGb z n)
    (fun n => memLp_kernel_input κ (fun n x => F n x * G n x)
      (fun n => (hF n).mul (hG n))
      (fun n x => norm_mul_le_one (hFb n x) (hGb n x)) z n)

/-- The exact coefficient used by `RankDifferencing` preserves the essential
conditional rank after time masking and the spatial power. -/
theorem conditionalTestRank_shiftedTest_le
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    (m : ℕ) (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (hFb : ∀ n x, ‖F n x‖ ≤ 1) (B : ℕ)
    (hRank : ∀ᵐ z ∂μ.map π,
      conditionalTestRank μ π (integerInterval m) F hF hFb z ≤ B)
    (b₀ q l : ℤ) :
    ∀ᵐ z ∂μ.map π,
      conditionalTestRank μ π (integerInterval m) (shiftedTest m F T b₀ q l)
        (measurable_shiftedTest m F hF T b₀ q l)
        (norm_shiftedTest_le_one m F hFb T b₀ q l) z ≤ B := by
  have hpower : MeasurePreserving (integerMeasurableEquiv T (-b₀ * q * l)) μ μ := by
    simpa only [coe_integerMeasurableEquiv] using
      measurePreserving_integerIterate T hT (-b₀ * q * l)
  have hfac : ∀ᵐ x ∂μ,
      π (integerMeasurableEquiv T (-b₀ * q * l) x) =
        integerMeasurableEquiv S (-b₀ * q * l) (π x) := by
    apply ae_of_all
    intro x
    simpa only [coe_integerMeasurableEquiv] using
      factor_semiconj_integer π T S hfactor (-b₀ * q * l) x
  have h := conditionalTestRank_maskedReindex_comp_le μ π hπ
    (integerMeasurableEquiv T (-b₀ * q * l)) (integerMeasurableEquiv S (-b₀ * q * l))
    hpower hfac (integerInterval m) (integerInterval m) F (fun n => n + q * l)
    hF hFb B hRank
  have heq : (fun n => maskedReindex (integerInterval m) F (fun n => n + q * l) n ∘
      integerMeasurableEquiv T (-b₀ * q * l)) = shiftedTest m F T b₀ q l := by
    funext n x
    simp only [shiftedTest, zeroTest, maskedReindex, Function.comp_def, id_eq,
      coe_integerMeasurableEquiv]
  simpa only [heq] using h

/-- The complete product coefficient in each `(l,l')` correlation has
conditional rank at most `B²`, on one conull base set for that pair. -/
theorem conditionalTestRank_differencedTest_le
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    (m : ℕ) (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (hFb : ∀ n x, ‖F n x‖ ≤ 1) (B : ℕ)
    (hRank : ∀ᵐ z ∂μ.map π,
      conditionalTestRank μ π (integerInterval m) F hF hFb z ≤ B)
    (b₀ q l l' : ℤ) :
    ∀ᵐ z ∂μ.map π,
      conditionalTestRank μ π (integerInterval m)
        (fun n x => shiftedTest m F T b₀ q l n x * shiftedTest m F T b₀ q l' n x)
        (fun n => (measurable_shiftedTest m F hF T b₀ q l n).mul
          (measurable_shiftedTest m F hF T b₀ q l' n))
        (fun n x => norm_mul_le_one (norm_shiftedTest_le_one m F hFb T b₀ q l n x)
          (norm_shiftedTest_le_one m F hFb T b₀ q l' n x)) z ≤ B ^ 2 := by
  have h₁ := conditionalTestRank_shiftedTest_le μ π hπ T S hT hfactor m F hF hFb B hRank b₀ q l
  have h₂ := conditionalTestRank_shiftedTest_le μ π hπ T S hT hfactor m F hF hFb B hRank b₀ q l'
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  have hp := conditionalTestRank_product_le μ π (integerInterval m)
    (shiftedTest m F T b₀ q l) (shiftedTest m F T b₀ q l')
    (measurable_shiftedTest m F hF T b₀ q l) (measurable_shiftedTest m F hF T b₀ q l')
    (norm_shiftedTest_le_one m F hFb T b₀ q l) (norm_shiftedTest_le_one m F hFb T b₀ q l') z
  exact hp.trans (by simpa only [pow_two] using Nat.mul_le_mul hz₁ hz₂)

end LinearPointwiseFull.DifferencedRank

module

public import LinearPointwiseFull.ConditionalJoinings
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

@[expose] public section

/-!
# The conditional-expectation identity for the selected extension

The averaging weight in the manuscript depends on the original factor point.
The lemmas below work with actual conditional measures and preserving factor
maps. The finite weighted identity is proved, not supplied as a hypothesis.
The construction of an admissible extension and its selected limit is separate.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory Topology

namespace LinearPointwiseFull.SelectedExtension

variable {Z Y : Type*} [mZ : MeasurableSpace Z] [mY : MeasurableSpace Y]
  [StandardBorelSpace Z] [Nonempty Z]

/-- A fixed measurable representative of the expectation over a factor. -/
noncomputable def factorAverage (μ : Measure Z) [IsFiniteMeasure μ]
    (p : Z → Y) (Q : Z → ℝ) (y : Y) : ℝ :=
  ∫ z, Q z ∂ConditionalJoinings.conditionalLaw μ p y

theorem stronglyMeasurable_factorAverage
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z → Y) {Q : Z → ℝ}
    (hQ : StronglyMeasurable Q) : StronglyMeasurable (factorAverage μ p Q) :=
  ConditionalJoinings.stronglyMeasurable_conditionalLaw_integral μ p hQ

theorem factorAverage_condExp
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z → Y) (hp : Measurable p)
    {Q : Z → ℝ} (hQ : Integrable Q μ) :
    μ[Q | (inferInstance : MeasurableSpace Y).comap p] =ᵐ[μ]
      fun z => factorAverage μ p Q (p z) :=
  ConditionalJoinings.conditionalLaw_condExp μ p hp hQ

/-- Pull out a factor-measurable test and then integrate on the factor. -/
theorem weighted_factorAverage
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z → Y) (hp : Measurable p)
    {Q : Z → ℝ} {A : Y → ℝ}
    (hQ : StronglyMeasurable Q) (hQi : Integrable Q μ)
    (hA : StronglyMeasurable A)
    (hAQ : Integrable (fun z => A (p z) * Q z) μ) :
    (∫ z, A (p z) * Q z ∂μ) =
      ∫ y, A y * factorAverage μ p Q y ∂μ.map p := by
  have hm : mY.comap p ≤ mZ := hp.comap_le
  have hAp : StronglyMeasurable[mY.comap p] (fun z => A (p z)) :=
    hA.comp_measurable (Measurable.of_comap_le le_rfl)
  have he := factorAverage_condExp μ p hp hQi
  calc
    (∫ z, A (p z) * Q z ∂μ) =
        ∫ z, μ[(fun z => A (p z)) * Q | mY.comap p] z ∂μ :=
      (integral_condExp hm).symm
    _ = ∫ z, A (p z) * μ[Q | mY.comap p] z ∂μ :=
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hAp hAQ hQi)
    _ = ∫ z, A (p z) * factorAverage μ p Q (p z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [he] with z hz
      rw [hz]
    _ = ∫ y, A y * factorAverage μ p Q y ∂μ.map p :=
      (integral_map hp.aemeasurable
        (hA.mul (stronglyMeasurable_factorAverage μ p hQ)).aestronglyMeasurable).symm

/-- Covariance of the actual fibre integral under an invertible factor map. -/
theorem factorAverage_comp
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z → Y) (hp : Measurable p)
    (T : Z ≃ᵐ Z) (S : Y ≃ᵐ Y) (hT : MeasurePreserving T μ μ)
    (hfactor : ∀ᵐ z ∂μ, p (T z) = S (p z))
    {Q : Z → ℝ} (hQ : StronglyMeasurable Q) :
    factorAverage μ p (Q ∘ T) =ᵐ[μ.map p]
      fun y => factorAverage μ p Q (S y) := by
  filter_upwards [ConditionalJoinings.conditionalLaw_equivariant μ p hp T S hT hfactor]
    with y hy
  dsimp [factorAverage]
  rw [hy]
  exact (integral_map T.measurable.aemeasurable hQ.aestronglyMeasurable).symm

/-- This is the finite-time identity used before passing to selected laws.
The test A can contain both the point-dependent cutoff and all old slots. -/
theorem weighted_factorAverage_comp
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z → Y) (hp : Measurable p)
    (T : Z ≃ᵐ Z) (S : Y ≃ᵐ Y) (hT : MeasurePreserving T μ μ)
    (hfactor : ∀ᵐ z ∂μ, p (T z) = S (p z))
    {Q : Z → ℝ} {A : Y → ℝ}
    (hQ : StronglyMeasurable Q) (hQi : Integrable Q μ)
    (hA : StronglyMeasurable A)
    (hAQ : Integrable (fun z => A (p z) * Q (T z)) μ) :
    (∫ z, A (p z) * Q (T z) ∂μ) =
      ∫ y, A y * factorAverage μ p Q (S y) ∂μ.map p := by
  have hQT : Integrable (Q ∘ T) μ := hT.integrable_comp hQ.aestronglyMeasurable |>.mpr hQi
  change (∫ z, A (p z) * (Q ∘ T) z ∂μ) = _
  rw [weighted_factorAverage μ p hp (hQ.comp_measurable T.measurable) hQT hA hAQ]
  apply integral_congr_ae
  filter_upwards [factorAverage_comp μ p hp T S hT hfactor hQ] with y hy
  rw [hy]

/-- Conditional integration preserves an everywhere bound, including the
chosen representative at exceptional factor points. -/
theorem norm_factorAverage_le
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z → Y) {Q : Z → ℝ}
    {C : ℝ} (hQ : ∀ z, ‖Q z‖ ≤ C) (y : Y) :
    ‖factorAverage μ p Q y‖ ≤ C := by
  simpa [factorAverage] using
    (norm_integral_le_of_norm_le_const (μ := ConditionalJoinings.conditionalLaw μ p y)
      (Filter.Eventually.of_forall hQ))

/-- Bounded input data imply the integrability used in the finite-time identity. -/
theorem weighted_factorAverage_comp_of_bound
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z → Y) (hp : Measurable p)
    (T : Z ≃ᵐ Z) (S : Y ≃ᵐ Y) (hT : MeasurePreserving T μ μ)
    (hfactor : ∀ᵐ z ∂μ, p (T z) = S (p z))
    {Q : Z → ℝ} {A : Y → ℝ}
    (hQ : StronglyMeasurable Q) (hA : StronglyMeasurable A)
    {C D : ℝ} (hQb : ∀ z, ‖Q z‖ ≤ C) (hAb : ∀ y, ‖A y‖ ≤ D) :
    (∫ z, A (p z) * Q (T z) ∂μ) =
      ∫ y, A y * factorAverage μ p Q (S y) ∂μ.map p := by
  have hQi : Integrable Q μ :=
    Integrable.of_bound hQ.aestronglyMeasurable C (Filter.Eventually.of_forall hQb)
  have hQTi : Integrable (Q ∘ T) μ :=
    hT.integrable_comp_of_integrable hQi
  apply weighted_factorAverage_comp μ p hp T S hT hfactor hQ hQi hA
  exact hQTi.bdd_mul (hA.comp_measurable hp).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => hAb (p z))

/-- The square of the conditional expectation is obtained from actual
disintegration and the pull-out identity. -/
theorem integral_factorAverage_sq
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z → Y) (hp : Measurable p)
    {Q : Z → ℝ} (hQ : StronglyMeasurable Q)
    {C : ℝ} (hQb : ∀ z, ‖Q z‖ ≤ C) :
    (∫ z, Q z * factorAverage μ p Q (p z) ∂μ) =
      ∫ y, (factorAverage μ p Q y) ^ 2 ∂μ.map p := by
  have hQi : Integrable Q μ :=
    Integrable.of_bound hQ.aestronglyMeasurable C (Filter.Eventually.of_forall hQb)
  have hg := stronglyMeasurable_factorAverage μ p hQ
  have hi := hQi.bdd_mul (hg.comp_measurable hp).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => norm_factorAverage_le μ p hQb (p z))
  simpa only [pow_two, mul_comm] using weighted_factorAverage μ p hp hQ hQi hg hi

/-- A nonzero correlation with a factor test forces strictly positive
conditional-square energy. No positivity assumption on that energy is supplied. -/
theorem integral_factorAverage_sq_pos
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z → Y) (hp : Measurable p)
    {Q : Z → ℝ} {A : Y → ℝ}
    (hQ : StronglyMeasurable Q) (hA : StronglyMeasurable A)
    {C D : ℝ} (hQb : ∀ z, ‖Q z‖ ≤ C) (hAb : ∀ y, ‖A y‖ ≤ D)
    (hcorr : (∫ z, A (p z) * Q z ∂μ) ≠ 0) :
    0 < ∫ y, (factorAverage μ p Q y) ^ 2 ∂μ.map p := by
  have hQi : Integrable Q μ :=
    Integrable.of_bound hQ.aestronglyMeasurable C (Filter.Eventually.of_forall hQb)
  have hg := stronglyMeasurable_factorAverage μ p hQ
  have hgb := norm_factorAverage_le μ p hQb
  have hgi : Integrable (factorAverage μ p Q) (μ.map p) :=
    Integrable.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall hgb)
  have hgsqi : Integrable (fun y => (factorAverage μ p Q y) ^ 2) (μ.map p) := by
    simpa only [pow_two] using
      hgi.mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall hgb)
  by_contra hn
  have hz : (∫ y, (factorAverage μ p Q y) ^ 2 ∂μ.map p) = 0 :=
    le_antisymm (le_of_not_gt hn) (integral_nonneg fun y => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) hgsqi).mp hz
  have hgzero : factorAverage μ p Q =ᵐ[μ.map p] 0 := by
    filter_upwards [hae] with y hy
    exact (sq_eq_zero_iff).mp hy
  apply hcorr
  have hAQ := hQi.bdd_mul (hA.comp_measurable hp).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => hAb (p z))
  rw [weighted_factorAverage μ p hp hQ hQi hA hAQ]
  calc
    (∫ y, A y * factorAverage μ p Q y ∂μ.map p) = ∫ _ : Y, (0 : ℝ) ∂μ.map p := by
      apply integral_congr_ae
      filter_upwards [hgzero] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy, mul_zero]
    _ = 0 := integral_zero _ _

/-- The finite identity can be integrated over the time parameter. The factor
test may vary with time and may include a measurable, point-dependent cutoff. -/
theorem integrated_weighted_factorAverage_comp
    {Time : Type*} [MeasurableSpace Time] (τ : Measure Time)
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z → Y) (hp : Measurable p)
    (T : Time → Z ≃ᵐ Z) (S : Time → Y ≃ᵐ Y)
    (hT : ∀ t, MeasurePreserving (T t) μ μ)
    (hfactor : ∀ t, ∀ᵐ z ∂μ, p (T t z) = S t (p z))
    {Q : Z → ℝ} {A : Time → Y → ℝ}
    (hQ : StronglyMeasurable Q) (hA : ∀ t, StronglyMeasurable (A t))
    {C : ℝ} {D : Time → ℝ} (hQb : ∀ z, ‖Q z‖ ≤ C)
    (hAb : ∀ t y, ‖A t y‖ ≤ D t) :
    (∫ t, ∫ z, A t (p z) * Q (T t z) ∂μ ∂τ) =
      ∫ t, ∫ y, A t y * factorAverage μ p Q (S t y) ∂μ.map p ∂τ := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t =>
    weighted_factorAverage_comp_of_bound μ p hp (T t) (S t) (hT t) (hfactor t)
      hQ (hA t) hQb (hAb t)

/-- Pass the proved finite weighted identity to two actual selected limits.
The left limit is a product test on a joint law of two copies. The right
limit is the original selected law tested against Q and its factor average.
Only these two convergence statements are required; no setwise convergence
against arbitrary joint measurable tests is assumed. -/
theorem square_identity_of_selected_limits
    {Time : Type*} [MeasurableSpace Time] (τ : Measure Time)
    (μ : Measure Z) [IsFiniteMeasure μ] (p : Z → Y) (hp : Measurable p)
    (T : Time → Z ≃ᵐ Z) (S : Time → Y ≃ᵐ Y)
    (hT : ∀ t, MeasurePreserving (T t) μ μ)
    (hfactor : ∀ t, ∀ᵐ z ∂μ, p (T t z) = S t (p z))
    {Q : Z → ℝ} {A : ℕ → Time → Y → ℝ}
    (hQ : StronglyMeasurable Q) (hA : ∀ l t, StronglyMeasurable (A l t))
    {C : ℝ} {D : ℕ → Time → ℝ} (hQb : ∀ z, ‖Q z‖ ≤ C)
    (hAb : ∀ l t y, ‖A l t y‖ ≤ D l t)
    (ν : Measure (Z × Z))
    (hleft : Tendsto
      (fun l => ∫ t, ∫ z, A l t (p z) * Q (T t z) ∂μ ∂τ)
      atTop (𝓝 (∫ zz, Q zz.1 * Q zz.2 ∂ν)))
    (hright : Tendsto
      (fun l => ∫ t, ∫ y, A l t y * factorAverage μ p Q (S t y) ∂μ.map p ∂τ)
      atTop (𝓝 (∫ z, Q z * factorAverage μ p Q (p z) ∂μ))) :
    (∫ zz, Q zz.1 * Q zz.2 ∂ν) =
      ∫ y, (factorAverage μ p Q y) ^ 2 ∂μ.map p := by
  have heq :
      (fun l => ∫ t, ∫ z, A l t (p z) * Q (T t z) ∂μ ∂τ) =
      (fun l => ∫ t, ∫ y, A l t y * factorAverage μ p Q (S t y) ∂μ.map p ∂τ) := by
    funext l
    exact integrated_weighted_factorAverage_comp τ μ p hp T S hT hfactor
      hQ (hA l) hQb (hAb l)
  rw [heq] at hleft
  exact (tendsto_nhds_unique hleft hright).trans
    (integral_factorAverage_sq μ p hp hQ hQb)

end LinearPointwiseFull.SelectedExtension

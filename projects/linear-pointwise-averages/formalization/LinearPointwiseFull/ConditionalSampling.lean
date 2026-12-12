module

public import LinearPointwiseFull.ConditionalEventEstimate
public import LinearPointwiseFull.SelectedSampling

@[expose] public section

/-!
# From conditional event masses to the actual sampling estimate

Conditional event probabilities are not replaced by pointwise constants.
The reconstruction identity moves their weighted base integral back to the
original joint law of the initial and sampled coordinates. The previously
proved bounded-density sampling theorem then controls a countable family of
point-dependent lengths by the integrated tail of the projection error.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

namespace LinearPointwiseFull.ConditionalSampling

open ConditionalJoinings

variable {Ω Z A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace Ω] [Nonempty Ω]

/-- The exact weighted conditional-event identity, with no boundedness
assumption on the nonnegative parameter test. -/
theorem lintegral_conditional_event
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω → Z) (hP : Measurable P)
    (E : Set Ω) (hE : MeasurableSet E) (b : Z → ℝ≥0∞) (hb : Measurable b) :
    (∫⁻ z, conditionalLaw μ P z E * b z ∂μ.map P) =
      ∫⁻ y, E.indicator 1 y * b (P y) ∂μ := by
  have hF : Measurable (fun zy : Z × Ω => E.indicator (1 : Ω → ℝ≥0∞) zy.2 * b zy.1) :=
    ((measurable_one.indicator hE).comp measurable_snd).mul (hb.comp measurable_fst)
  calc
    _ = ∫⁻ z, ∫⁻ y, E.indicator (1 : Ω → ℝ≥0∞) y * b z
        ∂conditionalLaw μ P z ∂μ.map P := by
      apply lintegral_congr
      intro z
      rw [lintegral_mul_const _ (measurable_one.indicator hE), lintegral_indicator_one hE]
    _ = ∫⁻ zy : Z × Ω, E.indicator (1 : Ω → ℝ≥0∞) zy.2 * b zy.1
        ∂(μ.map P ⊗ₘ conditionalLaw μ P) := (Measure.lintegral_compProd hF).symm
    _ = _ := by
      rw [conditionalLaw_reconstruct μ P hP]
      exact lintegral_map hF
        (show Measurable (fun y => (P y, y)) from hP.prodMk measurable_id)

/-- The weighted conditional mass is exactly the integral against the
original two-coordinate joint measure used by the sampling bound. -/
theorem lintegral_conditional_event_eq_joint
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω → Z) (hP : Measurable P)
    (x₀ : Ω → A) (hx₀ : Measurable x₀) (x₁ : Ω → B) (hx₁ : Measurable x₁)
    (r : Z → B) (hr : Measurable r) (hfactor : ∀ y, r (P y) = x₁ y)
    (E : Set A) (hE : MeasurableSet E) (b : B → ℝ≥0∞) (hb : Measurable b) :
    (∫⁻ z, conditionalLaw μ P z (x₀ ⁻¹' E) * b (r z) ∂μ.map P) =
      ∫⁻ xy : A × B, E.indicator 1 xy.1 * b xy.2
        ∂μ.map (fun y => (x₀ y, x₁ y)) := by
  rw [lintegral_conditional_event μ P hP (x₀ ⁻¹' E) (hx₀ hE)
    (fun z => b (r z)) (hb.comp hr)]
  have hF : Measurable (fun xy : A × B => E.indicator (1 : A → ℝ≥0∞) xy.1 * b xy.2) :=
    ((measurable_one.indicator hE).comp measurable_fst).mul (hb.comp measurable_snd)
  rw [lintegral_map hF (hx₀.prodMk hx₁)]
  apply lintegral_congr
  intro y
  simp only [hfactor]
  congr 1

/-- A countable collection of conditional event integrals tends to zero
using only integrated projection decay and the original bounded joint law.
The selector partition and block length may change at every stage. -/
theorem tendsto_conditional_selected_event_tests_zero
    {ι : Type*} (μ : Measure Ω) [IsFiniteMeasure μ]
    (P : Ω → Z) (hP : Measurable P)
    (x₀ : Ω → A) (hx₀ : Measurable x₀) (x₁ : Ω → B) (hx₁ : Measurable x₁)
    (r : Z → B) (hr : Measurable r) (hfactor : ∀ y, r (P y) = x₁ y)
    (α : Measure A) (β : Measure B) [SFinite β]
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hjoint : μ.map (fun y => (x₀ y, x₁ y)) ≤ C • α.prod β)
    (E : ℕ → ι → Set A) (hE : ∀ l i, MeasurableSet (E l i))
    (hmass : ∀ l, ∑' i, α (E l i) ≤ 1)
    (b : ℕ → B → ℝ≥0∞) (hb : ∀ n, Measurable (b n))
    (hmean : Tendsto (fun n => ∫⁻ y, b n y ∂β) atTop (𝓝 0))
    (L : ℕ → ι → ℕ) (cutoff : ℕ → ℕ) (hcutoff : Tendsto cutoff atTop atTop)
    (hL : ∀ l i, cutoff l ≤ L l i) :
    Tendsto (fun l => ∑' i, ∫⁻ z,
      conditionalLaw μ P z (x₀ ⁻¹' E l i) * b (L l i) (r z) ∂μ.map P)
      atTop (𝓝 0) := by
  have h := SelectedSampling.tendsto_selected_event_tests_zero α β
    (μ.map (fun y => (x₀ y, x₁ y))) C hC hjoint E hE hmass b hb hmean L cutoff hcutoff hL
  apply h.congr
  intro l
  apply tsum_congr
  intro i
  exact (lintegral_conditional_event_eq_joint μ P hP x₀ hx₀ x₁ hx₁ r hr hfactor
    (E l i) (hE l i) (b (L l i)) (hb (L l i))).symm

/-- The reconstruction identity also holds for an almost-everywhere factor
diagram, as allowed by the original admissible geometry. -/
theorem lintegral_conditional_event_eq_joint_ae
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω → Z) (hP : Measurable P)
    (x₀ : Ω → A) (hx₀ : Measurable x₀) (x₁ : Ω → B) (hx₁ : Measurable x₁)
    (r : Z → B) (hr : Measurable r) (hfactor : ∀ᵐ y ∂μ, r (P y) = x₁ y)
    (E : Set A) (hE : MeasurableSet E) (b : B → ℝ≥0∞) (hb : Measurable b) :
    (∫⁻ z, conditionalLaw μ P z (x₀ ⁻¹' E) * b (r z) ∂μ.map P) =
      ∫⁻ xy : A × B, E.indicator 1 xy.1 * b xy.2
        ∂μ.map (fun y => (x₀ y, x₁ y)) := by
  rw [lintegral_conditional_event μ P hP (x₀ ⁻¹' E) (hx₀ hE)
    (fun z => b (r z)) (hb.comp hr)]
  have hF : Measurable (fun xy : A × B => E.indicator (1 : A → ℝ≥0∞) xy.1 * b xy.2) :=
    ((measurable_one.indicator hE).comp measurable_fst).mul (hb.comp measurable_snd)
  rw [lintegral_map hF (hx₀.prodMk hx₁)]
  apply lintegral_congr_ae
  filter_upwards [hfactor] with y hy
  simp only [hy]
  congr 1

/-- The countable sampling bound needs only the almost-everywhere parameter
diagram. It therefore applies directly to the phase-containing flow factors. -/
theorem tendsto_conditional_selected_event_tests_zero_ae
    {ι : Type*} (μ : Measure Ω) [IsFiniteMeasure μ]
    (P : Ω → Z) (hP : Measurable P)
    (x₀ : Ω → A) (hx₀ : Measurable x₀) (x₁ : Ω → B) (hx₁ : Measurable x₁)
    (r : Z → B) (hr : Measurable r) (hfactor : ∀ᵐ y ∂μ, r (P y) = x₁ y)
    (α : Measure A) (β : Measure B) [SFinite β]
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hjoint : μ.map (fun y => (x₀ y, x₁ y)) ≤ C • α.prod β)
    (E : ℕ → ι → Set A) (hE : ∀ l i, MeasurableSet (E l i))
    (hmass : ∀ l, ∑' i, α (E l i) ≤ 1)
    (b : ℕ → B → ℝ≥0∞) (hb : ∀ n, Measurable (b n))
    (hmean : Tendsto (fun n => ∫⁻ y, b n y ∂β) atTop (𝓝 0))
    (L : ℕ → ι → ℕ) (cutoff : ℕ → ℕ) (hcutoff : Tendsto cutoff atTop atTop)
    (hL : ∀ l i, cutoff l ≤ L l i) :
    Tendsto (fun l => ∑' i, ∫⁻ z,
      conditionalLaw μ P z (x₀ ⁻¹' E l i) * b (L l i) (r z) ∂μ.map P)
      atTop (𝓝 0) := by
  have h := SelectedSampling.tendsto_selected_event_tests_zero α β
    (μ.map (fun y => (x₀ y, x₁ y))) C hC hjoint E hE hmass b hb hmean L cutoff hcutoff hL
  apply h.congr
  intro l
  apply tsum_congr
  intro i
  exact (lintegral_conditional_event_eq_joint_ae μ P hP x₀ hx₀ x₁ hx₁ r hr hfactor
    (E l i) (hE l i) (b (L l i)) (hb (L l i))).symm

end LinearPointwiseFull.ConditionalSampling

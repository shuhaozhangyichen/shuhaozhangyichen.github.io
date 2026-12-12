module

public import LinearPointwiseFull.ConditionalEventIntegration
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

namespace LinearPointwiseFull.SelectedEventSum

open ConditionalJoinings ConditionalEventIntegration

variable {Y A : Type*} [MeasurableSpace Y] [Countable A]

/-- Countable event summation for the actual integrable function. The
extended nonnegative bound remains valid even if an early-stage bound is
infinite; the signed event integrals themselves have their genuine sum. -/
theorem ofReal_abs_integral_le_sum_event_bounds
    (μ : Measure Y) (f : Y → ℝ) (hf : Integrable f μ)
    (E : A → Set Y) (hE : ∀ a, MeasurableSet (E a))
    (hdisj : Pairwise (fun a b => Disjoint (E a) (E b))) (hcover : ⋃ a, E a = Set.univ)
    (b : A → ℝ≥0∞) (hb : ∀ a, ENNReal.ofReal |∫ y in E a, f y ∂μ| ≤ b a) :
    ENNReal.ofReal |∫ y, f y ∂μ| ≤ ∑' a, b a := by
  have hsum := hasSum_integral_iUnion hE hdisj hf.integrableOn
  rw [hcover, Measure.restrict_univ] at hsum
  rw [← Real.enorm_eq_ofReal_abs]
  exact hsum.enorm_le_of_bounded ENNReal.summable.hasSum
    (fun a => by simpa only [Real.enorm_eq_ofReal_abs] using hb a)

theorem tendsto_zero_of_ofReal_abs_bound (a : ℕ → ℝ) (b : ℕ → ℝ≥0∞)
    (hab : ∀ n, ENNReal.ofReal |a n| ≤ b n) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  have he : Tendsto (fun n => ENNReal.ofReal |a n|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun n => bot_le) hab
  have hr := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero,
    Real.norm_eq_abs] using hr

theorem tendsto_zero_of_ofReal_abs_bound_eventually (a : ℕ → ℝ) (b : ℕ → ℝ≥0∞)
    (hab : ∀ᶠ n in atTop, ENNReal.ofReal |a n| ≤ b n)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  have he : Tendsto (fun n => ENNReal.ofReal |a n|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall (fun n => bot_le)) hab
  have hr := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero,
    Real.norm_eq_abs] using hr

theorem tendsto_integral_zero_of_partition_bounds
    (μ : Measure Y) (f : ℕ → Y → ℝ) (hf : ∀ n, Integrable (f n) μ)
    (E : ℕ → A → Set Y) (hE : ∀ n a, MeasurableSet (E n a))
    (hdisj : ∀ n, Pairwise (fun a b => Disjoint (E n a) (E n b)))
    (hcover : ∀ n, ⋃ a, E n a = Set.univ)
    (b : ℕ → A → ℝ≥0∞)
    (hb : ∀ n a, ENNReal.ofReal |∫ y in E n a, f n y ∂μ| ≤ b n a)
    (hlim : Tendsto (fun n => ∑' a, b n a) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, f n y ∂μ) atTop (𝓝 0) := by
  exact tendsto_zero_of_ofReal_abs_bound _ _
    (fun n => ofReal_abs_integral_le_sum_event_bounds μ (f n) (hf n) (E n)
      (hE n) (hdisj n) (hcover n) (b n) (hb n)) hlim

section Conditional

variable {P : Type*} [MeasurableSpace P] [StandardBorelSpace Y] [Nonempty Y]

theorem ofReal_abs_integral_le_sum_conditional_ennreal_bounds
    (μ : Measure Y) [IsProbabilityMeasure μ] (p : Y → P) (hp : Measurable p)
    (f : Y → ℝ) (hf : Measurable f) (hfb : ∀ y, |f y| ≤ 1)
    (E : A → Set Y) (hE : ∀ a, MeasurableSet (E a))
    (hdisj : Pairwise (fun a b => Disjoint (E a) (E b))) (hcover : ⋃ a, E a = Set.univ)
    (b : A → P → ℝ≥0∞)
    (hbound : ∀ a, ∀ᵐ z ∂μ.map p,
      ENNReal.ofReal |∫ y in E a, f y ∂conditionalLaw μ p z| ≤ b a z) :
    ENNReal.ofReal |∫ y, f y ∂μ| ≤ ∑' a, ∫⁻ z, b a z ∂μ.map p := by
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs] using hfb y))
  apply ofReal_abs_integral_le_sum_event_bounds μ f hfi E hE hdisj hcover
  intro a
  exact ofReal_abs_integral_event_le_lintegral μ p hp (E a) (hE a)
    (fun zy => f zy.2) (hf.comp measurable_snd) (fun zy => hfb zy.2) (b a) (hbound a)

theorem tendsto_integral_zero_of_conditional_ennreal_partition_bounds
    (μ : Measure Y) [IsProbabilityMeasure μ] (p : Y → P) (hp : Measurable p)
    (f : ℕ → Y → ℝ) (hf : ∀ n, Measurable (f n)) (hfb : ∀ n y, |f n y| ≤ 1)
    (E : ℕ → A → Set Y) (hE : ∀ n a, MeasurableSet (E n a))
    (hdisj : ∀ n, Pairwise (fun a b => Disjoint (E n a) (E n b)))
    (hcover : ∀ n, ⋃ a, E n a = Set.univ)
    (b : ℕ → A → P → ℝ≥0∞)
    (hbound : ∀ n a, ∀ᵐ z ∂μ.map p,
      ENNReal.ofReal |∫ y in E n a, f n y ∂conditionalLaw μ p z| ≤ b n a z)
    (hlim : Tendsto (fun n => ∑' a, ∫⁻ z, b n a z ∂μ.map p) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, f n y ∂μ) atTop (𝓝 0) := by
  apply tendsto_zero_of_ofReal_abs_bound _ _ _ hlim
  intro n
  exact ofReal_abs_integral_le_sum_conditional_ennreal_bounds μ p hp (f n) (hf n)
    (hfb n) (E n) (hE n) (hdisj n) (hcover n) (b n) (hbound n)

theorem tendsto_integral_zero_of_conditional_ennreal_partition_bounds_eventually
    (μ : Measure Y) [IsProbabilityMeasure μ] (p : Y → P) (hp : Measurable p)
    (f : ℕ → Y → ℝ) (hf : ∀ n, Measurable (f n)) (hfb : ∀ n y, |f n y| ≤ 1)
    (E : ℕ → A → Set Y) (hE : ∀ n a, MeasurableSet (E n a))
    (hdisj : ∀ n, Pairwise (fun a b => Disjoint (E n a) (E n b)))
    (hcover : ∀ n, ⋃ a, E n a = Set.univ)
    (b : ℕ → A → P → ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop, ∀ a, ∀ᵐ z ∂μ.map p,
      ENNReal.ofReal |∫ y in E n a, f n y ∂conditionalLaw μ p z| ≤ b n a z)
    (hlim : Tendsto (fun n => ∑' a, ∫⁻ z, b n a z ∂μ.map p) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, f n y ∂μ) atTop (𝓝 0) := by
  apply tendsto_zero_of_ofReal_abs_bound_eventually _ _ _ hlim
  filter_upwards [hbound] with n hn
  exact ofReal_abs_integral_le_sum_conditional_ennreal_bounds μ p hp (f n) (hf n)
    (hfb n) (E n) (hE n) (hdisj n) (hcover n) (b n) hn

/-- Integrate each actual conditional-event bound, then sum over the true
partition. This is the passage from fibre estimates to the selected integral. -/
theorem ofReal_abs_integral_le_sum_conditional_bounds
    (μ : Measure Y) [IsProbabilityMeasure μ] (p : Y → P) (hp : Measurable p)
    (f : Y → ℝ) (hf : Measurable f) (hfb : ∀ y, |f y| ≤ 1)
    (E : A → Set Y) (hE : ∀ a, MeasurableSet (E a))
    (hdisj : Pairwise (fun a b => Disjoint (E a) (E b))) (hcover : ⋃ a, E a = Set.univ)
    (b : A → P → ℝ) (hbi : ∀ a, Integrable (b a) (μ.map p))
    (hbn : ∀ a z, 0 ≤ b a z)
    (hbound : ∀ a, ∀ᵐ z ∂μ.map p,
      |∫ y in E a, f y ∂conditionalLaw μ p z| ≤ b a z) :
    ENNReal.ofReal |∫ y, f y ∂μ| ≤ ∑' a, ∫⁻ z, ENNReal.ofReal (b a z) ∂μ.map p := by
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs] using hfb y))
  apply ofReal_abs_integral_le_sum_event_bounds μ f hfi E hE hdisj hcover
  intro a
  have h := abs_integral_event_le μ p hp (E a) (hE a) (fun zy => f zy.2)
    (hf.comp measurable_snd) (fun zy => hfb zy.2) (b a) (hbi a) (hbound a)
  exact (ENNReal.ofReal_le_ofReal h).trans_eq
    (ofReal_integral_eq_lintegral_ofReal (hbi a) (ae_of_all _ (hbn a)))

theorem tendsto_integral_zero_of_conditional_partition_bounds
    (μ : Measure Y) [IsProbabilityMeasure μ] (p : Y → P) (hp : Measurable p)
    (f : ℕ → Y → ℝ) (hf : ∀ n, Measurable (f n)) (hfb : ∀ n y, |f n y| ≤ 1)
    (E : ℕ → A → Set Y) (hE : ∀ n a, MeasurableSet (E n a))
    (hdisj : ∀ n, Pairwise (fun a b => Disjoint (E n a) (E n b)))
    (hcover : ∀ n, ⋃ a, E n a = Set.univ)
    (b : ℕ → A → P → ℝ) (hbi : ∀ n a, Integrable (b n a) (μ.map p))
    (hbn : ∀ n a z, 0 ≤ b n a z)
    (hbound : ∀ n a, ∀ᵐ z ∂μ.map p,
      |∫ y in E n a, f n y ∂conditionalLaw μ p z| ≤ b n a z)
    (hlim : Tendsto (fun n => ∑' a, ∫⁻ z, ENNReal.ofReal (b n a z) ∂μ.map p)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, f n y ∂μ) atTop (𝓝 0) := by
  apply tendsto_zero_of_ofReal_abs_bound _ _ _ hlim
  intro n
  exact ofReal_abs_integral_le_sum_conditional_bounds μ p hp (f n) (hf n) (hfb n)
    (E n) (hE n) (hdisj n) (hcover n) (b n) (hbi n) (hbn n) (hbound n)

end Conditional

end LinearPointwiseFull.SelectedEventSum

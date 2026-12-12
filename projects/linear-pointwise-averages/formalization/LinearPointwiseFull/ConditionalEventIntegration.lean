module

public import LinearPointwiseFull.ConditionalJoinings
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace LinearPointwiseFull.ConditionalEventIntegration

open ConditionalJoinings

variable {Y P : Type*} [MeasurableSpace Y] [MeasurableSpace P]
  [StandardBorelSpace Y] [Nonempty Y]

noncomputable def eventIntegral (K : Kernel P Y) (E : Set Y)
    (F : P × Y → ℝ) (b : P) : ℝ := ∫ y in E, F (b, y) ∂K b

theorem measurable_eventIntegral (K : Kernel P Y) [IsSFiniteKernel K] (E : Set Y)
    (hE : MeasurableSet E) (F : P × Y → ℝ) (hF : Measurable F) :
    Measurable (eventIntegral K E F) := by
  have hH : Measurable ((Prod.snd ⁻¹' E).indicator F) := hF.indicator (measurable_snd hE)
  have h := hH.stronglyMeasurable.integral_kernel_prod_right' (κ := K)
  have heq : (fun b => ∫ y, (Prod.snd ⁻¹' E).indicator F (b, y) ∂K b) =
      eventIntegral K E F := by
    funext b
    change (∫ y, E.indicator (fun y => F (b, y)) y ∂K b) = _
    rw [integral_indicator hE]
    rfl
  exact heq ▸ h.measurable

theorem abs_eventIntegral_le_one (K : Kernel P Y) [IsMarkovKernel K]
    (E : Set Y) (F : P × Y → ℝ) (hF : ∀ by_, |F by_| ≤ 1) (b : P) :
    |eventIntegral K E F b| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := (K b).restrict E)
    (f := fun y => F (b, y)) (C := (1 : ℝ))
    (Filter.Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using hF (b, y)))
  have hmass : ((K b).restrict E).real Set.univ ≤ 1 := by
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
      (by simpa using prob_le_one (μ := K b) (s := E))
  change ‖∫ y in E, F (b, y) ∂K b‖ ≤ _ at h
  simpa only [eventIntegral, Real.norm_eq_abs] using h.trans (by simpa using hmass)

theorem integrable_eventIntegral (ν : Measure P) [IsFiniteMeasure ν]
    (K : Kernel P Y) [IsMarkovKernel K] (E : Set Y) (hE : MeasurableSet E)
    (F : P × Y → ℝ) (hF : Measurable F) (hb : ∀ by_, |F by_| ≤ 1) :
    Integrable (eventIntegral K E F) ν := by
  exact Integrable.of_bound (measurable_eventIntegral K E hE F hF).aestronglyMeasurable 1
    (ae_of_all _ (fun b => by simpa only [Real.norm_eq_abs] using abs_eventIntegral_le_one K E F hb b))

/-- Reconstruction for a bounded test depending on both the full parameter
and the original point, restricted to the actual selected event. -/
theorem integral_eventIntegral_eq
    (μ : Measure Y) [IsProbabilityMeasure μ] (p : Y → P) (hp : Measurable p)
    (E : Set Y) (hE : MeasurableSet E) (F : P × Y → ℝ) (hF : Measurable F)
    (hb : ∀ by_, |F by_| ≤ 1) :
    (∫ b, eventIntegral (conditionalLaw μ p) E F b ∂μ.map p) =
      ∫ y in E, F (p y, y) ∂μ := by
  let H := (Prod.snd ⁻¹' E).indicator F
  have hH : Measurable H := hF.indicator (measurable_snd hE)
  have hHb (by_ : P × Y) : ‖H by_‖ ≤ 1 := by
    by_cases hy : by_.2 ∈ E
    · simpa only [H, Set.indicator_of_mem (show by_ ∈ Prod.snd ⁻¹' E from hy),
        Real.norm_eq_abs] using hb by_
    · simp only [H, Set.indicator_of_notMem (show by_ ∉ Prod.snd ⁻¹' E from hy), norm_zero,
        zero_le_one]
  have hHi : Integrable H (μ.map p ⊗ₘ conditionalLaw μ p) :=
    Integrable.of_bound hH.aestronglyMeasurable 1 (ae_of_all _ hHb)
  calc
    _ = ∫ b, ∫ y, H (b, y) ∂conditionalLaw μ p b ∂μ.map p := by
      apply integral_congr_ae
      apply ae_of_all
      intro b
      change (∫ y in E, F (b, y) ∂conditionalLaw μ p b) =
        ∫ y, E.indicator (fun y => F (b, y)) y ∂conditionalLaw μ p b
      exact (integral_indicator hE).symm
    _ = ∫ by_, H by_ ∂(μ.map p ⊗ₘ conditionalLaw μ p) :=
      (Measure.integral_compProd hHi).symm
    _ = ∫ y, H (p y, y) ∂μ := by
      rw [conditionalLaw_reconstruct μ p hp]
      exact integral_map (hp.prodMk measurable_id).aemeasurable hH.aestronglyMeasurable
    _ = _ := by
      change (∫ y, E.indicator (fun y => F (p y, y)) y ∂μ) = _
      rw [integral_indicator hE]

theorem abs_integral_event_le
    (μ : Measure Y) [IsProbabilityMeasure μ] (p : Y → P) (hp : Measurable p)
    (E : Set Y) (hE : MeasurableSet E) (F : P × Y → ℝ) (hF : Measurable F)
    (hb : ∀ by_, |F by_| ≤ 1)
    (b : P → ℝ) (hbi : Integrable b (μ.map p))
    (hbound : ∀ᵐ z ∂μ.map p, |eventIntegral (conditionalLaw μ p) E F z| ≤ b z) :
    |∫ y in E, F (p y, y) ∂μ| ≤ ∫ z, b z ∂μ.map p := by
  rw [← integral_eventIntegral_eq μ p hp E hE F hF hb]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae
    (integrable_eventIntegral (μ.map p) (conditionalLaw μ p) E hE F hF hb).abs hbi hbound)

/-- The nonnegative extended formulation needs no separate integrability
assumption on a majorant.  The integrable quantity is the actual bounded
conditional event integral. -/
theorem ofReal_abs_integral_event_le_lintegral
    (μ : Measure Y) [IsProbabilityMeasure μ] (p : Y → P) (hp : Measurable p)
    (E : Set Y) (hE : MeasurableSet E) (F : P × Y → ℝ) (hF : Measurable F)
    (hb : ∀ by_, |F by_| ≤ 1) (b : P → ℝ≥0∞)
    (hbound : ∀ᵐ z ∂μ.map p,
      ENNReal.ofReal |eventIntegral (conditionalLaw μ p) E F z| ≤ b z) :
    ENNReal.ofReal |∫ y in E, F (p y, y) ∂μ| ≤ ∫⁻ z, b z ∂μ.map p := by
  rw [← integral_eventIntegral_eq μ p hp E hE F hF hb]
  calc
    _ ≤ ENNReal.ofReal (∫ z, |eventIntegral (conditionalLaw μ p) E F z| ∂μ.map p) :=
      ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
    _ = ∫⁻ z, ENNReal.ofReal |eventIntegral (conditionalLaw μ p) E F z| ∂μ.map p :=
      ofReal_integral_eq_lintegral_ofReal
        (integrable_eventIntegral (μ.map p) (conditionalLaw μ p) E hE F hF hb).abs
        (ae_of_all _ (fun _ => abs_nonneg _))
    _ ≤ _ := lintegral_mono_ae hbound

end LinearPointwiseFull.ConditionalEventIntegration

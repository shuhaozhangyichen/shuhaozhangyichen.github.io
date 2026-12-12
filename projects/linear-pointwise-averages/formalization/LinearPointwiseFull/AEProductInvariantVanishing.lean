module
public import LinearPointwiseFull.ProductInvariantVanishing
public import LinearPointwiseFull.AEFactorDynamics
@[expose] public section

/-! Finite-tensor invariant vanishing with the original almost-everywhere
coordinate equations. Countability is used only for discrete iterates. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
namespace LinearPointwiseFull.AEProductInvariantVanishing
open ConditionalJoinings ConditionalCorrelation ConditionalBessel SelectedExtension
  InvariantVanishing FlowMean ProductInvariantVanishing AEFactorDynamics

theorem factorAverage_tensor_correlation_eq
    {ι X Z Y B : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Z) (P : Y → B) (hP : Measurable P) (p : ι → Y → X) (b : ι → B → Z)
    (hp : ∀ i, Measurable (p i))
    (hproduct : ∀ᵐ z ∂ν.map P,
      (conditionalLaw ν P z).map (fun y i => p i y) =
        Measure.pi (fun i => conditionalLaw μ π (b i z)))
    (R : Y → Y) (hR : MeasurePreserving R ν ν) (T : X ≃ᵐ X) (k : ι → ℤ)
    (hsem : ∀ i, (p i ∘ R) =ᵐ[ν] (integerIterate T (k i) ∘ p i))
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) (n : ℕ) :
    factorAverage ν P (fun y => tensor p f (R^[n] y) * tensor p f y) =ᵐ[ν.map P]
      fun z => ∏ i, correlation μ π T (f i) (k i * (n : ℤ)) (b i z) := by
  have horbit : ∀ᵐ y ∂ν, ∀ i, p i (R^[n] y) = integerIterate T (k i * (n : ℤ)) (p i y) := by
    apply ae_all_iff.mpr
    intro i
    have h := ae_semiconj_iterate ν R hR (integerIterate T (k i)) (p i) (hsem i) n
    change ∀ᵐ y ∂ν, p i (R^[n] y) = (integerIterate T (k i))^[n] (p i y) at h
    simpa only [iterate_integerIterate] using h
  have hfun : (fun y => tensor p f (R^[n] y) * tensor p f y) =ᵐ[ν]
      tensor p (fun i x => f i (integerIterate T (k i * (n : ℤ)) x) * f i x) := by
    filter_upwards [horbit] with y hy
    unfold tensor
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [hy i]
  exact (factorAverage_congr_ae ν P hP hfun).trans
    (factorAverage_tensor_eq μ ν π P p b hp hproduct _
      (fun i => ((hf i).comp (measurable_integerIterate T _)).mul (hf i)))

theorem tensor_correlation_sq_le_coordinate
    {ι X Z Y B : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Z) (P : Y → B) (hP : Measurable P)
    (p : ι → Y → X) (b : ι → B → Z)
    (hp : ∀ i, Measurable (p i))
    (hb : ∀ i, MeasurePreserving (b i) (ν.map P) (μ.map π))
    (hproduct : ∀ᵐ z ∂ν.map P,
      (conditionalLaw ν P z).map (fun y i => p i y) =
        Measure.pi (fun i => conditionalLaw μ π (b i z)))
    (R : Y → Y) (hR : MeasurePreserving R ν ν) (T : X ≃ᵐ X) (k : ι → ℤ)
    (hsem : ∀ i, (p i ∘ R) =ᵐ[ν] (integerIterate T (k i) ∘ p i))
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i x, ‖f i x‖ ≤ 1)
    (j : ι) (n : ℕ) :
    (∫ y, tensor p f y * tensor p f (R^[n] y) ∂ν) ^ 2 ≤
      correlationSquare μ π T (f j) (k j * (n : ℤ)) := by
  let F : Y → ℝ := tensor p f
  let Q : Y → ℝ := fun y => F (R^[n] y) * F y
  let A : B → ℝ := factorAverage ν P Q
  have hFm : Measurable F := measurable_tensor p f hp hf
  have hFb : ∀ y, ‖F y‖ ≤ 1 := norm_tensor_le_one p f hfb
  have hQm : StronglyMeasurable Q :=
    ((hFm.comp (hR.measurable.iterate n)).mul hFm).stronglyMeasurable
  have hQb : ∀ y, ‖Q y‖ ≤ 1 := fun y => by
    change ‖F (R^[n] y) * F y‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (hFb _) (hFb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hQi : Integrable Q ν :=
    Integrable.of_bound hQm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hQb)
  have hAm : StronglyMeasurable A := stronglyMeasurable_factorAverage ν P hQm
  have hAb : ∀ z, ‖A z‖ ≤ 1 := norm_factorAverage_le ν P hQb
  have hALp : MemLp A 2 (ν.map P) :=
    MemLp.of_bound hAm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hAb)
  have heq : (∫ y, tensor p f y * tensor p f (R^[n] y) ∂ν) = ∫ z, A z ∂ν.map P := by
    have h := weighted_factorAverage ν P hP hQm hQi (A := fun _ => (1 : ℝ))
      stronglyMeasurable_const (by simpa only [one_mul] using hQi)
    simpa only [one_mul, mul_one, Q, F, A, mul_comm] using h
  have hfac := factorAverage_tensor_correlation_eq μ ν π P hP p b hp hproduct R hR T k hsem f hf n
  have hpt : ∀ᵐ z ∂ν.map P, (A z) ^ 2 ≤
      (correlation μ π T (f j) (k j * (n : ℤ)) (b j z)) ^ 2 := by
    filter_upwards [hfac] with z hz
    change A z = _ at hz
    rw [hz]
    exact prod_sq_le_coordinate _ (fun i => norm_correlation_le_one μ π T (hfb i) _ _) j
  have hlefti : Integrable (fun z => (A z) ^ 2) (ν.map P) := by
    exact (memLp_two_iff_integrable_sq hAm.aestronglyMeasurable).mp hALp
  have hrightm : StronglyMeasurable (fun z =>
      (correlation μ π T (f j) (k j * (n : ℤ)) (b j z)) ^ 2) :=
    ((stronglyMeasurable_correlation μ π T (hf j).stronglyMeasurable _).comp_measurable
      (hb j).measurable).pow 2
  have hrighti : Integrable (fun z =>
      (correlation μ π T (f j) (k j * (n : ℤ)) (b j z)) ^ 2) (ν.map P) :=
    Integrable.of_bound hrightm.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun z => by
      have h := norm_correlation_le_one μ π T (hfb j) (k j * (n : ℤ)) (b j z)
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow 2)))
  have hmap : (∫ z, (correlation μ π T (f j) (k j * (n : ℤ)) (b j z)) ^ 2 ∂ν.map P) =
      correlationSquare μ π T (f j) (k j * (n : ℤ)) := by
    have hm := integral_map (μ := ν.map P)
      (f := fun z => (correlation μ π T (f j) (k j * (n : ℤ)) z) ^ 2)
      (hb j).measurable.aemeasurable
      ((stronglyMeasurable_correlation μ π T (hf j).stronglyMeasurable (k j * (n : ℤ))).pow 2).aestronglyMeasurable
    rw [(hb j).map_eq] at hm
    exact hm.symm
  rw [heq]
  exact (sq_integral_le_integral_sq (ν.map P) hALp).trans
    ((integral_mono_ae hlefti hrighti hpt).trans_eq hmap)

/-- Relative mixing of any one centred coordinate kills the invariant
conditional expectation of the whole finite tensor in the original system. -/
theorem condExp_tensor_eq_zero_of_coordinate_energy
    {ι X Z Y B : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Z) (P : Y → B) (hP : Measurable P)
    (p : ι → Y → X) (b : ι → B → Z)
    (hp : ∀ i, Measurable (p i))
    (hb : ∀ i, MeasurePreserving (b i) (ν.map P) (μ.map π))
    (hproduct : ∀ᵐ z ∂ν.map P,
      (conditionalLaw ν P z).map (fun y i => p i y) =
        Measure.pi (fun i => conditionalLaw μ π (b i z)))
    (R : Y → Y) (hR : MeasurePreserving R ν ν) (T : X ≃ᵐ X) (k : ι → ℤ)
    (hsem : ∀ i, (p i ∘ R) =ᵐ[ν] (integerIterate T (k i) ∘ p i))
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i x, ‖f i x‖ ≤ 1)
    (j : ι)
    (hmix : Tendsto (fun H => (∑ n ∈ Finset.range H,
      correlationSquare μ π T (f j) (k j * (n + 1 : ℕ))) / (H : ℝ)) atTop (𝓝 0)) :
    ν[tensor p f | invariantSigma R ν] =ᵐ[ν] 0 := by
  apply condExp_invariant_eq_zero_of_correlation_cesaro ν R hR (tensor p f)
    (measurable_tensor p f hp hf) zero_le_one
    (fun y => by simpa only [Real.norm_eq_abs] using norm_tensor_le_one p f hfb y)
  exact tendsto_cesaro_zero_of_square_majorant
    (fun n => ∫ y, tensor p f y * tensor p f (R^[n] y) ∂ν)
    (fun n => correlationSquare μ π T (f j) (k j * (n : ℤ)))
    (fun n => tensor_correlation_sq_le_coordinate μ ν π P hP p b hp hb hproduct R hR
      T k hsem f hf hfb j n) hmix


end LinearPointwiseFull.AEProductInvariantVanishing

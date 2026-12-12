module

public import LinearPointwiseFull.InvariantVanishing
public import LinearPointwiseFull.PowerDensity
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Finite conditionally independent lists have no centred invariant tensor

The input is the actual conditional product law of the coordinate list in
the original system. From this law the proof factors every conditional
self-correlation and bounds it by one centred coordinate's correlation
energy. Thus the invariant-conditional-mean conclusion is derived, rather
than placed among the hypotheses of an admissible model.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace LinearPointwiseFull.ProductInvariantVanishing

open ConditionalJoinings ConditionalCorrelation ConditionalBessel SelectedExtension
  InvariantVanishing FlowMean

noncomputable def tensor {ι X Y : Type*} [Fintype ι]
    (p : ι → Y → X) (f : ι → X → ℝ) : Y → ℝ :=
  fun y => ∏ i, f i (p i y)

theorem measurable_tensor {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    (p : ι → Y → X) (f : ι → X → ℝ)
    (hp : ∀ i, Measurable (p i)) (hf : ∀ i, Measurable (f i)) :
    Measurable (tensor p f) := by
  exact Finset.measurable_prod Finset.univ (fun i _ => (hf i).comp (hp i))

theorem norm_tensor_le_one {ι X Y : Type*} [Fintype ι]
    (p : ι → Y → X) (f : ι → X → ℝ) (hf : ∀ i x, ‖f i x‖ ≤ 1) (y : Y) :
    ‖tensor p f y‖ ≤ 1 := by
  unfold tensor
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hf i _)

/-- The actual conditional product law factors any tensor test. -/
theorem factorAverage_tensor_eq
    {ι X Z Y B : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Z) (P : Y → B) (p : ι → Y → X) (b : ι → B → Z)
    (hp : ∀ i, Measurable (p i))
    (hproduct : ∀ᵐ z ∂ν.map P,
      (conditionalLaw ν P z).map (fun y i => p i y) =
        Measure.pi (fun i => conditionalLaw μ π (b i z)))
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) :
    factorAverage ν P (tensor p f) =ᵐ[ν.map P]
      fun z => ∏ i, factorAverage μ π (f i) (b i z) := by
  have hcoords : Measurable (fun y i => p i y) := Measurable.of_eval hp
  have htest : Measurable (fun x : ι → X => ∏ i, f i (x i)) :=
    Finset.measurable_prod Finset.univ (fun i _ => (hf i).comp (measurable_pi_apply i))
  filter_upwards [hproduct] with z hz
  change (∫ y, ∏ i, f i (p i y) ∂conditionalLaw ν P z) = _
  calc
    _ = ∫ x : ι → X, ∏ i, f i (x i) ∂(conditionalLaw ν P z).map (fun y i => p i y) :=
      (integral_map hcoords.aemeasurable htest.aestronglyMeasurable).symm
    _ = ∫ x : ι → X, ∏ i, f i (x i) ∂Measure.pi (fun i => conditionalLaw μ π (b i z)) := by rw [hz]
    _ = ∏ i, ∫ x, f i x ∂conditionalLaw μ π (b i z) := integral_fintype_prod_eq_prod f
    _ = _ := rfl

/-- Passing from the underlying coordinate marginals to the base-coordinate
marginals uses only the actual commuting factor diagram. -/
theorem measurePreserving_baseCoordinate
    {X Z Y B : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
    (μ : Measure X) (ν : Measure Y) (π : X → Z) (P : Y → B)
    (hπ : Measurable π) (hP : Measurable P)
    (p : Y → X) (hp : MeasurePreserving p ν μ)
    (b : B → Z) (hb : Measurable b) (hcomm : ∀ y, b (P y) = π (p y)) :
    MeasurePreserving b (ν.map P) (μ.map π) := by
  constructor
  · exact hb
  · rw [Measure.map_map hb hP, show b ∘ P = π ∘ p by funext y; exact hcomm y,
      ← Measure.map_map hπ hp.measurable, hp.map_eq]

/-- Each conditional tensor correlation factors into its coordinate
correlations at the genuine signed powers. -/
theorem factorAverage_tensor_correlation_eq
    {ι X Z Y B : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Z) (P : Y → B) (p : ι → Y → X) (b : ι → B → Z)
    (hp : ∀ i, Measurable (p i))
    (hproduct : ∀ᵐ z ∂ν.map P,
      (conditionalLaw ν P z).map (fun y i => p i y) =
        Measure.pi (fun i => conditionalLaw μ π (b i z)))
    (R : Y → Y) (T : X ≃ᵐ X) (k : ι → ℤ)
    (hsem : ∀ i, Function.Semiconj (p i) R (integerIterate T (k i)))
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) (n : ℕ) :
    factorAverage ν P (fun y => tensor p f (R^[n] y) * tensor p f y) =ᵐ[ν.map P]
      fun z => ∏ i, correlation μ π T (f i) (k i * (n : ℤ)) (b i z) := by
  have hfun : (fun y => tensor p f (R^[n] y) * tensor p f y) =
      tensor p (fun i x => f i (integerIterate T (k i * (n : ℤ)) x) * f i x) := by
    funext y
    unfold tensor
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h := (hsem i).iterate_right n y
    rw [iterate_integerIterate] at h
    rw [h]
  rw [hfun]
  exact factorAverage_tensor_eq μ ν π P p b hp hproduct _
    (fun i => ((hf i).comp (measurable_integerIterate T _)).mul (hf i))

/-- A finite product of contractions has squared magnitude at most the
squared magnitude of any one specified coordinate. -/
theorem prod_sq_le_coordinate {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, ‖a i‖ ≤ 1) (j : ι) : (∏ i, a i) ^ 2 ≤ (a j) ^ 2 := by
  classical
  have hprod : ‖∏ i, a i‖ ≤ ‖a j‖ := by
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ j), norm_mul]
    have hrest : ‖∏ i ∈ Finset.univ.erase j, a i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => ha i)
    exact (mul_le_mul_of_nonneg_left hrest (norm_nonneg _)).trans_eq (mul_one _)
  have hsq := mul_le_mul hprod hprod (norm_nonneg _) (norm_nonneg _)
  simpa only [← pow_two, Real.norm_eq_abs, sq_abs] using hsq


/-- One coordinate controls the unconditional tensor self-correlation.
All other coordinates may be uncentred and their base coordinates may be
arbitrarily dependent. -/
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
    (R : Y → Y) (hR : Measurable R) (T : X ≃ᵐ X) (k : ι → ℤ)
    (hsem : ∀ i, Function.Semiconj (p i) R (integerIterate T (k i)))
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
    ((hFm.comp (hR.iterate n)).mul hFm).stronglyMeasurable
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
  have hfac := factorAverage_tensor_correlation_eq μ ν π P p b hp hproduct R T k hsem f hf n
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
    (hsem : ∀ i, Function.Semiconj (p i) R (integerIterate T (k i)))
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
    (fun n => tensor_correlation_sq_le_coordinate μ ν π P hP p b hp hb hproduct R hR.measurable
      T k hsem f hf hfb j n) hmix

end LinearPointwiseFull.ProductInvariantVanishing

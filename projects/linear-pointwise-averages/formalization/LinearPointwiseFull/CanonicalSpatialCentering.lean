module

public import LinearPointwiseFull.SelectedWitnessCoordinates
public import LinearPointwiseFull.AEFactorDynamics

@[expose] public section

/-!
# Canonical centred spatial tests in the original system

The residuals below are explicit functions of the initial point or the full
output list. Their old-system conditional mean is proved zero from the
original conditional laws and the spatial/parameter factor diagram. They
are not arbitrary centred functions added as assumptions.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.CanonicalSpatialCentering

open AdmissibleGeometry SelectedExtension ConditionalJoinings SelectedLaw
  ProductInvariantVanishing AEFactorDynamics

variable {A : Type*}

noncomputable def halfDifference (f m : A → ℝ) : A → ℝ := fun x => (f x - m x) / 2

theorem norm_halfDifference_le_one (f m : A → ℝ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hm : ∀ x, ‖m x‖ ≤ 1) (x : A) :
    ‖halfDifference f m x‖ ≤ 1 := by
  change ‖(f x - m x) / 2‖ ≤ 1
  rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have h := (norm_sub_le (f x) (m x)).trans (add_le_add (hf x) (hm x))
  linarith

theorem measurable_halfDifference [MeasurableSpace A] (f m : A → ℝ)
    (hf : Measurable f) (hm : Measurable m) : Measurable (halfDifference f m) :=
  (hf.sub hm).div_const 2

/-- The canonical residual about an actual conditional mean is centred. -/
theorem factorAverage_halfDifference_eq_zero
    {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B]
    [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]
    (ν : Measure Y) [IsProbabilityMeasure ν] (P : Y → B) (hP : Measurable P)
    (f : Y → ℝ) (hf : Measurable f) (hfb : ∀ y, ‖f y‖ ≤ 1)
    (M : B → ℝ) (hM : Measurable M) (hMb : ∀ b, ‖M b‖ ≤ 1)
    (hmean : factorAverage ν P f =ᵐ[ν.map P] M) :
    factorAverage ν P (halfDifference f (M ∘ P)) =ᵐ[ν.map P] 0 := by
  filter_upwards [hmean, conditionalLaw_ae_fibre ν P hP] with b hb hPb
  have hfi : Integrable f (conditionalLaw ν P b) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hfb)
  have hmi : Integrable (fun y => M (P y)) (conditionalLaw ν P b) :=
    Integrable.of_bound (hM.comp hP).aestronglyMeasurable 1 (ae_of_all _ (fun y => hMb (P y)))
  change (∫ y, (f y - M (P y)) / 2 ∂conditionalLaw ν P b) = 0
  rw [integral_div, integral_sub hfi hmi]
  have hm : (∫ y, M (P y) ∂conditionalLaw ν P b) = M b := by
    calc
      _ = ∫ _ : Y, M b ∂conditionalLaw ν P b := integral_congr_ae
        (hPb.mono fun y hy => congrArg M hy)
      _ = _ := by simp
  change (factorAverage ν P f b - (∫ y, M (P y) ∂conditionalLaw ν P b)) / 2 = 0
  rw [hb, hm, sub_self, zero_div]

section Original

variable {X Z Y B ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
  [StandardBorelSpace B] [Nonempty B]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
  {T : X ≃ᵐ X} (G : Geometry μ π T Y B ι)

noncomputable def singleSpatialMean (f : X → ℝ) : X → ℝ :=
  fun x => factorAverage μ π f (π x)

noncomputable def tensorSpatialMean (f : ι → X → ℝ) : (ι → X) → ℝ :=
  fun x => ∏ i, singleSpatialMean μ π (f i) (x i)

noncomputable def singleParameterMean (f : X → ℝ) : B → ℝ :=
  fun b => factorAverage μ π f (G.parameter_spatial none b)

noncomputable def tensorParameterMean (f : ι → X → ℝ) : B → ℝ :=
  fun b => ∏ i, factorAverage μ π (f i) (G.parameter_spatial (some i) b)

noncomputable def initialCenter (f : X → ℝ) : X → ℝ :=
  halfDifference f (singleSpatialMean μ π f)

noncomputable def outputCenter (f : ι → X → ℝ) : (ι → X) → ℝ :=
  halfDifference (slotProduct f) (tensorSpatialMean μ π f)

include hπ in
theorem measurable_singleSpatialMean (f : X → ℝ) (hf : Measurable f) :
    Measurable (singleSpatialMean μ π f) :=
  (stronglyMeasurable_factorAverage μ π hf.stronglyMeasurable).measurable.comp hπ

include hπ in
theorem measurable_tensorSpatialMean (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (tensorSpatialMean μ π f) :=
  Finset.measurable_prod Finset.univ (fun i _ =>
    (measurable_singleSpatialMean μ π hπ (f i) (hf i)).comp (measurable_pi_apply i))

theorem measurable_singleParameterMean (f : X → ℝ) (hf : Measurable f) :
    Measurable (singleParameterMean μ π G f) :=
  (stronglyMeasurable_factorAverage μ π hf.stronglyMeasurable).measurable.comp
    (G.parameter_spatial_measurable none)

theorem measurable_tensorParameterMean (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (tensorParameterMean μ π G f) :=
  Finset.measurable_prod Finset.univ (fun i _ =>
    (stronglyMeasurable_factorAverage μ π (hf i).stronglyMeasurable).measurable.comp
      (G.parameter_spatial_measurable (some i)))

theorem norm_singleSpatialMean_le_one (f : X → ℝ) (hf : ∀ x, ‖f x‖ ≤ 1) (x : X) :
    ‖singleSpatialMean μ π f x‖ ≤ 1 := norm_factorAverage_le μ π hf (π x)

theorem norm_tensorSpatialMean_le_one (f : ι → X → ℝ) (hf : ∀ i x, ‖f i x‖ ≤ 1) (x : ι → X) :
    ‖tensorSpatialMean μ π f x‖ ≤ 1 := by
  change ‖∏ i, singleSpatialMean μ π (f i) (x i)‖ ≤ 1
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => norm_singleSpatialMean_le_one μ π _ (hf i) _)

theorem norm_singleParameterMean_le_one (f : X → ℝ) (hf : ∀ x, ‖f x‖ ≤ 1) (b : B) :
    ‖singleParameterMean μ π G f b‖ ≤ 1 := norm_factorAverage_le μ π hf _

theorem norm_tensorParameterMean_le_one (f : ι → X → ℝ) (hf : ∀ i x, ‖f i x‖ ≤ 1) (b : B) :
    ‖tensorParameterMean μ π G f b‖ ≤ 1 := by
  change ‖∏ i, factorAverage μ π (f i) (G.parameter_spatial (some i) b)‖ ≤ 1
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => norm_factorAverage_le μ π (hf i) _)

include hπ in
theorem measurable_initialCenter (f : X → ℝ) (hf : Measurable f) :
    Measurable (initialCenter μ π f) :=
  measurable_halfDifference _ _ hf (measurable_singleSpatialMean μ π hπ f hf)

include hπ in
theorem measurable_outputCenter (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (outputCenter μ π f) :=
  measurable_halfDifference _ _ (measurable_slotProduct f hf)
    (measurable_tensorSpatialMean μ π hπ f hf)

theorem norm_initialCenter_le_one (f : X → ℝ) (hf : ∀ x, ‖f x‖ ≤ 1) (x : X) :
    ‖initialCenter μ π f x‖ ≤ 1 :=
  norm_halfDifference_le_one _ _ hf (norm_singleSpatialMean_le_one μ π f hf) x

theorem norm_outputCenter_le_one (f : ι → X → ℝ) (hf : ∀ i x, ‖f i x‖ ≤ 1) (x : ι → X) :
    ‖outputCenter μ π f x‖ ≤ 1 := by
  classical
  exact norm_halfDifference_le_one _ _ (SelectedTensor.norm_slotProduct_le_one f hf)
    (norm_tensorSpatialMean_le_one μ π f hf) x

theorem singleMean_pullback (f : X → ℝ) :
    (singleSpatialMean μ π f ∘ G.spatial none) =ᵐ[G.mass]
      (singleParameterMean μ π G f ∘ G.parameter) := by
  filter_upwards [G.parameter_spatial_eq none] with y hy
  exact congrArg (factorAverage μ π f) hy.symm

theorem tensorMean_pullback (f : ι → X → ℝ) :
    (fun y => tensorSpatialMean μ π f (fun i => G.spatial (some i) y)) =ᵐ[G.mass]
      (tensorParameterMean μ π G f ∘ G.parameter) := by
  have hall : ∀ᵐ y ∂G.mass, ∀ i, G.parameter_spatial (some i) (G.parameter y) =
      π (G.spatial (some i) y) := ae_all_iff.mpr (fun i => G.parameter_spatial_eq (some i))
  filter_upwards [hall] with y hy
  change (∏ i, factorAverage μ π (f i) (π (G.spatial (some i) y))) = _
  apply Finset.prod_congr rfl
  intro i hi
  exact congrArg (factorAverage μ π (f i)) (hy i).symm

theorem initial_raw_mean (hLaw : OriginalLaws μ π T G) (f : X → ℝ) (hf : Measurable f) :
    factorAverage G.mass G.parameter (f ∘ G.spatial none) =ᵐ[G.mass.map G.parameter]
      singleParameterMean μ π G f := by
  filter_upwards [hLaw.initial] with b hb
  change (∫ y, f (G.spatial none y) ∂conditionalLaw G.mass G.parameter b) = _
  rw [← integral_map (G.spatial_measurable none).aemeasurable hf.aestronglyMeasurable, hb]
  rfl

theorem output_raw_mean (hLaw : OriginalLaws μ π T G)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) :
    factorAverage G.mass G.parameter (fun y => slotProduct f (fun i => G.spatial (some i) y))
      =ᵐ[G.mass.map G.parameter] tensorParameterMean μ π G f :=
  factorAverage_tensor_eq μ G.mass π G.parameter (fun i => G.spatial (some i))
    (fun i => G.parameter_spatial (some i)) (fun i => G.spatial_measurable (some i)) hLaw.outputs f hf

theorem initialCenter_centered (hLaw : OriginalLaws μ π T G)
    (f : X → ℝ) (hf : Measurable f) (hfb : ∀ x, ‖f x‖ ≤ 1) :
    factorAverage G.mass G.parameter (initialCenter μ π f ∘ G.spatial none)
      =ᵐ[G.mass.map G.parameter] 0 := by
  have heq : (initialCenter μ π f ∘ G.spatial none) =ᵐ[G.mass]
      halfDifference (f ∘ G.spatial none) (singleParameterMean μ π G f ∘ G.parameter) := by
    filter_upwards [singleMean_pullback μ π G f] with y hy
    change singleSpatialMean μ π f (G.spatial none y) =
      singleParameterMean μ π G f (G.parameter y) at hy
    change (f (G.spatial none y) - singleSpatialMean μ π f (G.spatial none y)) / 2 = _
    rw [hy]
    rfl
  apply (factorAverage_congr_ae G.mass G.parameter G.parameter_measurable heq).trans
  exact factorAverage_halfDifference_eq_zero G.mass G.parameter G.parameter_measurable
    (f ∘ G.spatial none) (hf.comp (G.spatial_measurable none)) (fun y => hfb _)
    (singleParameterMean μ π G f) (measurable_singleParameterMean μ π G f hf)
    (norm_singleParameterMean_le_one μ π G f hfb) (initial_raw_mean μ π G hLaw f hf)

theorem outputCenter_centered (hLaw : OriginalLaws μ π T G)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i x, ‖f i x‖ ≤ 1) :
    factorAverage G.mass G.parameter (fun y => outputCenter μ π f (fun i => G.spatial (some i) y))
      =ᵐ[G.mass.map G.parameter] 0 := by
  classical
  let raw : Y → ℝ := fun y => slotProduct f (fun i => G.spatial (some i) y)
  have hraw : Measurable raw := (measurable_slotProduct f hf).comp
    (Measurable.of_eval fun i => G.spatial_measurable (some i))
  have hrawb : ∀ y, ‖raw y‖ ≤ 1 := fun y => SelectedTensor.norm_slotProduct_le_one f hfb _
  have heq : (fun y => outputCenter μ π f (fun i => G.spatial (some i) y)) =ᵐ[G.mass]
      halfDifference raw (tensorParameterMean μ π G f ∘ G.parameter) := by
    filter_upwards [tensorMean_pullback μ π G f] with y hy
    change (slotProduct f (fun i => G.spatial (some i) y) -
      tensorSpatialMean μ π f (fun i => G.spatial (some i) y)) / 2 = _
    rw [hy]
    rfl
  apply (factorAverage_congr_ae G.mass G.parameter G.parameter_measurable heq).trans
  exact factorAverage_halfDifference_eq_zero G.mass G.parameter G.parameter_measurable
    raw hraw hrawb (tensorParameterMean μ π G f) (measurable_tensorParameterMean μ π G f hf)
    (norm_tensorParameterMean_le_one μ π G f hfb) (output_raw_mean μ π G hLaw f hf)

end Original

end LinearPointwiseFull.CanonicalSpatialCentering

module

public import LinearPointwiseFull.WeightedProductMixing
public import LinearPointwiseFull.OriginalSystemConsequences
public import LinearPointwiseFull.CanonicalSpatialCentering
public import LinearPointwiseFull.RelativeMixingBridge

@[expose] public section

/-!
# Small selected marginals over their actual slot parameters

The phase-mean formula for the genuine selected law permits replacement of
a bounded spatial tensor by its true conditional product mean, even after
multiplication by a moving parameter test. The comparison is proved before
conditioning on any additional selected slots.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace LinearPointwiseFull.SelectedSmallMarginals

open ConditionalJoinings SelectedExtension ProductInvariantVanishing
  WeightedProductMixing FlowMean AdmissibleGeometry SelectedMeasures
  FlowAverages RelativeWeakMixingDescent RelativeMixingBridge

variable {X Z Y B D J : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]
  [Fintype D] [Fintype J]

noncomputable def productMean (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (b : D → B → Z) (u : D → X → ℝ) (z : B) : ℝ :=
  ∏ i, factorAverage μ π (u i) (b i z)

theorem measurable_productMean (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (b : D → B → Z) (hb : ∀ i, Measurable (b i))
    (u : D → X → ℝ) (hu : ∀ i, Measurable (u i)) :
    Measurable (productMean μ π b u) :=
  Finset.measurable_prod Finset.univ (fun i _ =>
    (stronglyMeasurable_factorAverage μ π (hu i).stronglyMeasurable).measurable.comp (hb i))

theorem norm_productMean_le_one (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (b : D → B → Z) (u : D → X → ℝ)
    (hub : ∀ i x, ‖u i x‖ ≤ 1) (z : B) : ‖productMean μ π b u z‖ ≤ 1 := by
  rw [productMean, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => norm_factorAverage_le μ π (hub i) _)

theorem condExp_weightedTensor_eq_productMean
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Z) (P : Y → B) (hP : Measurable P)
    (p : D → Y → X) (b : D → B → Z) (hp : ∀ i, Measurable (p i))
    (hb : ∀ i, Measurable (b i))
    (hproduct : ∀ᵐ z ∂ν.map P,
      (conditionalLaw ν P z).map (fun y i => p i y) =
        Measure.pi (fun i => conditionalLaw μ π (b i z)))
    (Φ : B → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ z, ‖Φ z‖ ≤ 1)
    (u : D → X → ℝ) (hu : ∀ i, Measurable (u i)) (hub : ∀ i x, ‖u i x‖ ≤ 1) :
    ν[weightedTensor P p Φ u | (inferInstance : MeasurableSpace B).comap P] =ᵐ[ν]
      fun y => Φ (P y) * productMean μ π b u (P y) := by
  have hti : Integrable (tensor p u) ν := Integrable.of_bound
    (measurable_tensor p u hp hu).aestronglyMeasurable 1
      (ae_of_all _ (norm_tensor_le_one p u hub))
  have hwi : Integrable (weightedTensor P p Φ u) ν := Integrable.of_bound
    (measurable_weightedTensor P p Φ u hP hp hΦ hu).aestronglyMeasurable 1
      (ae_of_all _ (norm_weightedTensor_le_one P p Φ u hΦb hub))
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (hΦ.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl) :
      StronglyMeasurable[(inferInstance : MeasurableSpace B).comap P] (Φ ∘ P)) hwi hti
  have hfac := ae_of_ae_map hP.aemeasurable
    (factorAverage_tensor_eq μ ν π P p b hp hproduct u hu)
  filter_upwards [hpull, factorAverage_condExp ν P hP hti, hfac] with y hy hy' hy''
  change ν[(Φ ∘ P) * tensor p u | (inferInstance : MeasurableSpace B).comap P] y = _
  rw [hy]
  change Φ (P y) * ν[tensor p u | (inferInstance : MeasurableSpace B).comap P] y = _
  rw [hy', hy'']
  rfl

/-- Replacement in one of two actual selected slots. The other slot test
is arbitrary. The parameter multiplier may move under the flow. -/
theorem selectedPair_weightedTensor_replacement
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Z) (hπ : Measurable π)
    (S : ProbabilityFlow Y ν) (P : Y → B) (hP : Measurable P)
    (p : D → Y → X) (b : D → B → Z) (hp : ∀ i, Measurable (p i))
    (hb : ∀ i, MeasurePreserving (b i) (ν.map P) (μ.map π))
    (hπp : ∀ i, π ∘ p i =ᵐ[ν] b i ∘ P)
    (hproduct : ∀ᵐ z ∂ν.map P,
      (conditionalLaw ν P z).map (fun y i => p i y) =
        Measure.pi (fun i => conditionalLaw μ π (b i z)))
    (a : J → ℝ) (i j : J) (h : ℝ≥0) (hh : 0 < h)
    (R : B → B) (hR : Measurable R)
    (hPR : P ∘ S.action ((h : ℝ) * (a j - a i)) =ᵐ[ν] R ∘ P)
    (T : X ≃ᵐ X) (k : D → ℤ)
    (hcoord : ∀ l, p l ∘ S.action ((h : ℝ) * (a j - a i)) =ᵐ[ν]
      integerIterate T (k l) ∘ p l)
    (hmix : ∀ l, HasRelativeCorrelationDecay μ π T (k l))
    (U : Y → ℝ) (hU : Measurable U) (hUb : ∀ y, ‖U y‖ ≤ 1)
    (Φ : B → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ z, ‖Φ z‖ ≤ 1)
    (u : D → X → ℝ) (hu : ∀ l, Measurable (u l))
    (hu01 : ∀ l x, u l x ∈ Icc (0 : ℝ) 1)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂ν, Tendsto (fun n => L n y) atTop atTop)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume ν (lengthWeight (L n)) (flowSample S.action a)) ρ) :
    (∫ y, U (y i) * weightedTensor P p Φ u (y j) ∂ρ) =
      ∫ y, U (y i) * (Φ (P (y j)) * productMean μ π b u (P (y j))) ∂ρ := by
  let W : Y → ℝ := weightedTensor P p Φ u
  let M : Y → ℝ := fun y => Φ (P y) * productMean μ π b u (P y)
  have hub : ∀ l x, ‖u l x‖ ≤ 1 := fun l x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu01 l x).1]
    exact (hu01 l x).2
  have hW : Measurable W := measurable_weightedTensor P p Φ u hP hp hΦ hu
  have hWb : ∀ y, ‖W y‖ ≤ 1 := norm_weightedTensor_le_one P p Φ u hΦb hub
  have hM : Measurable M := (hΦ.comp hP).mul
    ((measurable_productMean μ π b (fun l => (hb l).measurable) u hu).comp hP)
  have hMb : ∀ y, ‖M y‖ ≤ 1 := fun y => by
    rw [norm_mul]
    exact (mul_le_mul (hΦb _) (norm_productMean_le_one μ π b u hub _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hmean : ν[W | (inferInstance : MeasurableSpace B).comap P] =ᵐ[ν] M :=
    condExp_weightedTensor_eq_productMean μ ν π P hP p b hp (fun l => (hb l).measurable)
      hproduct Φ hΦ hΦb u hu hub
  have hzero : ν[W - M | invariantSigma (S.action ((h : ℝ) * (a j - a i))) ν] =ᵐ[ν] 0 := by
    apply (condExp_congr_ae (EventuallyEq.rfl.sub hmean.symm)).trans
    exact condExp_centered_weightedTensor_eq_zero μ ν π hπ P hP p b hp hb hπp hproduct
      (S.action _) (S.preserving _) R hR hPR T k hcoord hmix Φ hΦ hΦb u hu hu01
  have hD : ∀ y, ‖(W - M) y‖ ≤ 2 := fun y => by
    exact (norm_sub_le _ _).trans (by linarith [hWb y, hMb y])
  have hz := integral_selectedLaw_pair_eq_zero_of_centered ν S.action S.jointly_measurable
    S.zero S.add S.preserving a i j U (W - M) hU (hW.sub hM)
    zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
    (fun y => by simpa only [Real.norm_eq_abs] using hUb y)
    (fun y => by simpa only [Real.norm_eq_abs] using hD y)
    L hLm hLp hLinf ρ hslot h hh hzero
  have hIW : Integrable (fun y : J → Y => U (y i) * W (y j)) ρ :=
    Integrable.of_bound ((hU.comp (measurable_pi_apply i)).mul
      (hW.comp (measurable_pi_apply j))).aestronglyMeasurable 1 (ae_of_all _ (fun y => by
        rw [norm_mul]
        exact (mul_le_mul (hUb _) (hWb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  have hIM : Integrable (fun y : J → Y => U (y i) * M (y j)) ρ :=
    Integrable.of_bound ((hU.comp (measurable_pi_apply i)).mul
      (hM.comp (measurable_pi_apply j))).aestronglyMeasurable 1 (ae_of_all _ (fun y => by
        rw [norm_mul]
        exact (mul_le_mul (hUb _) (hMb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  have hdiff : (∫ y, U (y i) * (W - M) (y j) ∂ρ) =
      (∫ y, U (y i) * W (y j) ∂ρ) - ∫ y, U (y i) * M (y j) ∂ρ := by
    simp only [Pi.sub_apply, mul_sub]
    exact integral_sub hIW hIM
  exact sub_eq_zero.mp (hdiff.symm.trans hz)

section Geometry

variable {ι : Type*} [Fintype ι] {μ : Measure X} [IsProbabilityMeasure μ]
  {π : X → Z} {T : X ≃ᵐ X}

/-- The preceding replacement has all its dynamical premises discharged
for the true output coordinates of an admissible original system. -/
theorem selectedPair_output_replacement
    (G : Geometry μ π T Y B ι) (hπ : Measurable π) (laws : OriginalLaws μ π T G)
    (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T R)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (a : J → ℤ) (i j : J) (ha : a i ≠ a j)
    (U : Y → ℝ) (hU : Measurable U) (hUb : ∀ y, ‖U y‖ ≤ 1)
    (Φ : B → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ z, ‖Φ z‖ ≤ 1)
    (u : ι → X → ℝ) (hu : ∀ l, Measurable (u l))
    (hu01 : ∀ l x, u l x ∈ Icc (0 : ℝ) 1)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂G.mass, Tendsto (fun n => L n y) atTop atTop)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume G.mass (lengthWeight (L n))
        (flowSample G.flow.action (fun l => (a l : ℝ)))) ρ) :
    (∫ y, U (y i) * (Φ (G.parameter (y j)) *
      tensor (fun l => G.spatial (some l)) u (y j)) ∂ρ) =
      ∫ y, U (y i) * (Φ (G.parameter (y j)) *
        productMean μ π (fun l => G.parameter_spatial (some l)) u (G.parameter (y j))) ∂ρ := by
  have hh : (0 : ℝ≥0) < (G.timeStep : ℝ≥0) := by exact_mod_cast G.timeStep_positive
  apply selectedPair_weightedTensor_replacement μ G.mass π hπ G.flow G.parameter
    G.parameter_measurable (fun l => G.spatial (some l))
    (fun l => G.parameter_spatial (some l))
    (fun l => G.spatial_measurable (some l))
    (fun l => G.parameter_spatial_preserving hπ (some l))
    (fun l => (G.parameter_spatial_eq (some l)).symm) laws.outputs
    (fun l => (a l : ℝ)) i j (G.timeStep : ℝ≥0) hh
    (G.parameter_flow.action ((G.timeStep : ℝ) * ((a j : ℝ) - (a i : ℝ))))
    (G.parameter_flow.preserving _).measurable
    (G.parameter_equivariant _) T (fun l => G.integerSpeed (some l) * (a j - a i))
    (fun l => by simpa only [NNReal.coe_natCast, Int.cast_sub] using
      G.spatial_integerTime (some l) (a j - a i))
    (fun l => hasRelativeCorrelationDecay_of_relativeWeaklyMixing μ π hπ T R hT hfactor hmix _
      (mul_ne_zero (G.integerSpeed_ne_zero (some l)) (sub_ne_zero.mpr ha.symm)))
    U hU hUb Φ hΦ hΦb u hu hu01 L hLm hLp hLinf ρ hslot

/-- Both spatial output lists may be replaced at their original slot
parameters. This does not condition on the unused slots. -/
theorem selectedPair_outputs_product_moment
    (G : Geometry μ π T Y B ι) (hπ : Measurable π) (laws : OriginalLaws μ π T G)
    (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T R)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (a : J → ℤ) (i j : J) (ha : a i ≠ a j)
    (Φ Ψ : B → ℝ) (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hΦb : ∀ z, ‖Φ z‖ ≤ 1) (hΨb : ∀ z, ‖Ψ z‖ ≤ 1)
    (u v : ι → X → ℝ) (hu : ∀ l, Measurable (u l)) (hv : ∀ l, Measurable (v l))
    (hu01 : ∀ l x, u l x ∈ Icc (0 : ℝ) 1) (hv01 : ∀ l x, v l x ∈ Icc (0 : ℝ) 1)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂G.mass, Tendsto (fun n => L n y) atTop atTop)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume G.mass (lengthWeight (L n))
        (flowSample G.flow.action (fun l => (a l : ℝ)))) ρ) :
    (∫ y, (Φ (G.parameter (y i)) * tensor (fun l => G.spatial (some l)) u (y i)) *
      (Ψ (G.parameter (y j)) * tensor (fun l => G.spatial (some l)) v (y j)) ∂ρ) =
      ∫ y, (Φ (G.parameter (y i)) *
          productMean μ π (fun l => G.parameter_spatial (some l)) u (G.parameter (y i))) *
        (Ψ (G.parameter (y j)) *
          productMean μ π (fun l => G.parameter_spatial (some l)) v (G.parameter (y j))) ∂ρ := by
  let U : Y → ℝ := weightedTensor G.parameter (fun l => G.spatial (some l)) Φ u
  let M : Y → ℝ := fun y => Ψ (G.parameter y) *
    productMean μ π (fun l => G.parameter_spatial (some l)) v (G.parameter y)
  have hub : ∀ l x, ‖u l x‖ ≤ 1 := fun l x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu01 l x).1]; exact (hu01 l x).2
  have hvb : ∀ l x, ‖v l x‖ ≤ 1 := fun l x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hv01 l x).1]; exact (hv01 l x).2
  have hU : Measurable U := measurable_weightedTensor _ _ Φ u G.parameter_measurable
    (fun l => G.spatial_measurable (some l)) hΦ hu
  have hUb : ∀ y, ‖U y‖ ≤ 1 := norm_weightedTensor_le_one _ _ Φ u hΦb hub
  have hM : Measurable M := (hΨ.comp G.parameter_measurable).mul
    ((measurable_productMean μ π _ (fun l => G.parameter_spatial_measurable (some l)) v hv).comp
      G.parameter_measurable)
  have hMb : ∀ y, ‖M y‖ ≤ 1 := fun y => by
    rw [norm_mul]
    exact (mul_le_mul (hΨb _) (norm_productMean_le_one μ π _ v hvb _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hfirst := selectedPair_output_replacement G hπ laws R hT hfactor hmix a i j ha
    U hU hUb Ψ hΨ hΨb v hv hv01 L hLm hLp hLinf ρ hslot
  have hsecond := selectedPair_output_replacement G hπ laws R hT hfactor hmix a j i ha.symm
    M hM hMb Φ hΦ hΦb u hu hu01 L hLm hLp hLinf ρ hslot
  apply hfirst.trans
  change (∫ y, U (y i) * M (y j) ∂ρ) = _
  calc
    _ = ∫ y, M (y j) * U (y i) ∂ρ :=
      integral_congr_ae (ae_of_all _ (fun y => mul_comm _ _))
    _ = ∫ y, M (y j) * (Φ (G.parameter (y i)) *
        productMean μ π (fun l => G.parameter_spatial (some l)) u (G.parameter (y i))) ∂ρ :=
      hsecond
    _ = _ := integral_congr_ae (ae_of_all _ (fun y => mul_comm _ _))

end Geometry

end LinearPointwiseFull.SelectedSmallMarginals

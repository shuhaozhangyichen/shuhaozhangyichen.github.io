module

public import LinearPointwiseFull.SmallMarginalLaw

@[expose] public section

/-!
# Small selected laws for arbitrary actual coordinate groups

This includes singleton initial coordinates as well as output lists. Each
group is required only to have its original conditional product law; the
selected two-slot law is proved from relative mixing and the real flow.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

namespace LinearPointwiseFull.SelectedCoordinateMarginals

open ConditionalJoinings SelectedExtension ProductInvariantVanishing
  WeightedProductMixing AdmissibleGeometry SelectedMeasures FlowAverages
  RelativeWeakMixingDescent RelativeMixingBridge SelectedSmallMarginals SmallMarginalLaw

variable {X Z Y B ι D J : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]
  [Fintype ι] [Fintype D] [Fintype J]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

theorem selectedPair_coordinates_replacement
    (G : Geometry μ π T Y B ι) (hπ : Measurable π)
    (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T R)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (r : D → Option ι)
    (hproduct : ∀ᵐ z ∂G.mass.map G.parameter,
      (conditionalLaw G.mass G.parameter z).map (fun y l => G.spatial (r l) y) =
        Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (r l) z)))
    (a : J → ℤ) (i j : J) (ha : a i ≠ a j)
    (U : Y → ℝ) (hU : Measurable U) (hUb : ∀ y, ‖U y‖ ≤ 1)
    (Φ : B → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ z, ‖Φ z‖ ≤ 1)
    (u : D → X → ℝ) (hu : ∀ l, Measurable (u l))
    (hu01 : ∀ l x, u l x ∈ Icc (0 : ℝ) 1)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂G.mass, Tendsto (fun n => L n y) atTop atTop)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume G.mass (lengthWeight (L n))
        (flowSample G.flow.action (fun l => (a l : ℝ)))) ρ) :
    (∫ y, U (y i) * (Φ (G.parameter (y j)) *
      tensor (fun l => G.spatial (r l)) u (y j)) ∂ρ) =
      ∫ y, U (y i) * (Φ (G.parameter (y j)) *
        productMean μ π (fun l => G.parameter_spatial (r l)) u (G.parameter (y j))) ∂ρ := by
  have hh : (0 : ℝ≥0) < (G.timeStep : ℝ≥0) := by exact_mod_cast G.timeStep_positive
  apply selectedPair_weightedTensor_replacement μ G.mass π hπ G.flow G.parameter
    G.parameter_measurable (fun l => G.spatial (r l))
    (fun l => G.parameter_spatial (r l))
    (fun l => G.spatial_measurable (r l))
    (fun l => G.parameter_spatial_preserving hπ (r l))
    (fun l => (G.parameter_spatial_eq (r l)).symm) hproduct
    (fun l => (a l : ℝ)) i j (G.timeStep : ℝ≥0) hh
    (G.parameter_flow.action ((G.timeStep : ℝ) * ((a j : ℝ) - (a i : ℝ))))
    (G.parameter_flow.preserving _).measurable
    (G.parameter_equivariant _) T (fun l => G.integerSpeed (r l) * (a j - a i))
    (fun l => by simpa only [NNReal.coe_natCast, Int.cast_sub] using
      G.spatial_integerTime (r l) (a j - a i))
    (fun l => hasRelativeCorrelationDecay_of_relativeWeaklyMixing μ π hπ T R hT hfactor hmix _
      (mul_ne_zero (G.integerSpeed_ne_zero (r l)) (sub_ne_zero.mpr ha.symm)))
    U hU hUb Φ hΦ hΦb u hu hu01 L hLm hLp hLinf ρ hslot

theorem selectedPair_coordinate_groups_moment
    (G : Geometry μ π T Y B ι) (hπ : Measurable π)
    (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T R)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (r s : D → Option ι)
    (hr : ∀ᵐ z ∂G.mass.map G.parameter,
      (conditionalLaw G.mass G.parameter z).map (fun y l => G.spatial (r l) y) =
        Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (r l) z)))
    (hs : ∀ᵐ z ∂G.mass.map G.parameter,
      (conditionalLaw G.mass G.parameter z).map (fun y l => G.spatial (s l) y) =
        Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (s l) z)))
    (a : J → ℤ) (i j : J) (ha : a i ≠ a j)
    (Φ Ψ : B → ℝ) (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hΦb : ∀ z, ‖Φ z‖ ≤ 1) (hΨb : ∀ z, ‖Ψ z‖ ≤ 1)
    (u v : D → X → ℝ) (hu : ∀ l, Measurable (u l)) (hv : ∀ l, Measurable (v l))
    (hu01 : ∀ l x, u l x ∈ Icc (0 : ℝ) 1) (hv01 : ∀ l x, v l x ∈ Icc (0 : ℝ) 1)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂G.mass, Tendsto (fun n => L n y) atTop atTop)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume G.mass (lengthWeight (L n))
        (flowSample G.flow.action (fun l => (a l : ℝ)))) ρ) :
    (∫ y, (Φ (G.parameter (y i)) * tensor (fun l => G.spatial (r l)) u (y i)) *
      (Ψ (G.parameter (y j)) * tensor (fun l => G.spatial (s l)) v (y j)) ∂ρ) =
      ∫ y, (Φ (G.parameter (y i)) *
          productMean μ π (fun l => G.parameter_spatial (r l)) u (G.parameter (y i))) *
        (Ψ (G.parameter (y j)) *
          productMean μ π (fun l => G.parameter_spatial (s l)) v (G.parameter (y j))) ∂ρ := by
  let U : Y → ℝ := weightedTensor G.parameter (fun l => G.spatial (r l)) Φ u
  let M : Y → ℝ := fun y => Ψ (G.parameter y) *
    productMean μ π (fun l => G.parameter_spatial (s l)) v (G.parameter y)
  have hub : ∀ l x, ‖u l x‖ ≤ 1 := fun l x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu01 l x).1]; exact (hu01 l x).2
  have hvb : ∀ l x, ‖v l x‖ ≤ 1 := fun l x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hv01 l x).1]; exact (hv01 l x).2
  have hU : Measurable U := measurable_weightedTensor _ _ Φ u G.parameter_measurable
    (fun l => G.spatial_measurable (r l)) hΦ hu
  have hUb : ∀ y, ‖U y‖ ≤ 1 := norm_weightedTensor_le_one _ _ Φ u hΦb hub
  have hM : Measurable M := (hΨ.comp G.parameter_measurable).mul
    ((measurable_productMean μ π _ (fun l => G.parameter_spatial_measurable (s l)) v hv).comp
      G.parameter_measurable)
  have hMb : ∀ y, ‖M y‖ ≤ 1 := fun y => by
    rw [norm_mul]
    exact (mul_le_mul (hΨb _) (norm_productMean_le_one μ π _ v hvb _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hfirst := selectedPair_coordinates_replacement G hπ R hT hfactor hmix s hs a i j ha
    U hU hUb Ψ hΨ hΨb v hv hv01 L hLm hLp hLinf ρ hslot
  have hsecond := selectedPair_coordinates_replacement G hπ R hT hfactor hmix r hr a j i ha.symm
    M hM hMb Φ hΦ hΦb u hu hu01 L hLm hLp hLinf ρ hslot
  apply hfirst.trans
  change (∫ y, U (y i) * M (y j) ∂ρ) = _
  calc
    _ = ∫ y, M (y j) * U (y i) ∂ρ :=
      integral_congr_ae (ae_of_all _ (fun y => mul_comm _ _))
    _ = ∫ y, M (y j) * (Φ (G.parameter (y i)) *
        productMean μ π (fun l => G.parameter_spatial (r l)) u (G.parameter (y i))) ∂ρ :=
      hsecond
    _ = _ := integral_congr_ae (ae_of_all _ (fun y => mul_comm _ _))

theorem selectedPair_coordinate_groups_law
    (G : Geometry μ π T Y B ι) (hπ : Measurable π)
    (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T R)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (r s : D → Option ι)
    (hr : ∀ᵐ z ∂G.mass.map G.parameter,
      (conditionalLaw G.mass G.parameter z).map (fun y l => G.spatial (r l) y) =
        Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (r l) z)))
    (hs : ∀ᵐ z ∂G.mass.map G.parameter,
      (conditionalLaw G.mass G.parameter z).map (fun y l => G.spatial (s l) y) =
        Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (s l) z)))
    (a : J → ℤ) (i j : J) (ha : a i ≠ a j)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂G.mass, Tendsto (fun n => L n y) atTop atTop)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume G.mass (lengthWeight (L n))
        (flowSample G.flow.action (fun l => (a l : ℝ)))) ρ) :
    ∀ᵐ z ∂ρ.map (fun y => (G.parameter (y i), G.parameter (y j))),
      (conditionalLaw ρ (fun y => (G.parameter (y i), G.parameter (y j))) z).map
        (fun y => (fun l => G.spatial (r l) (y i), fun l => G.spatial (s l) (y j))) =
        (Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (r l) z.1))).prod
          (Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (s l) z.2))) := by
  apply conditionalLaw_pair_outputs_of_moments μ ρ π
    (fun l => G.parameter_spatial (r l)) (fun l => G.parameter_spatial (s l))
    (fun l => G.parameter_spatial_measurable (r l))
    (fun l => G.parameter_spatial_measurable (s l))
    (fun y => G.parameter (y i)) (fun y => G.parameter (y j))
    (G.parameter_measurable.comp (measurable_pi_apply i))
    (G.parameter_measurable.comp (measurable_pi_apply j))
    (fun l y => G.spatial (r l) (y i)) (fun l y => G.spatial (s l) (y j))
    (fun l => (G.spatial_measurable (r l)).comp (measurable_pi_apply i))
    (fun l => (G.spatial_measurable (s l)).comp (measurable_pi_apply j))
  intro Φ Ψ u v hΦ hΨ hΦb hΨb hu hv hu01 hv01
  exact selectedPair_coordinate_groups_moment G hπ R hT hfactor hmix r s hr hs a i j ha
    Φ Ψ hΦ hΨ hΦb hΨb u v hu hv hu01 hv01 L hLm hLp hLinf ρ hslot

end LinearPointwiseFull.SelectedCoordinateMarginals

module

public import LinearPointwiseFull.SelectedCoordinateMarginals

@[expose] public section

/-!
# Original coordinate laws in the selected marginal

The genuine one-slot marginal transports its conditional law without any
new independence assumption. Arbitrary individual spatial coordinates
also form singleton product groups for the two-slot argument.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

namespace LinearPointwiseFull.SelectedOriginalCoordinateLaws

open ConditionalJoinings AdmissibleGeometry SelectedCoordinateMarginals
  SelectedMeasures FlowAverages

variable {Ω Y B X Z ι J : Type*}
  [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

/-- Conditional kernels are preserved by an actual marginal map. -/
theorem conditionalLaw_map_comp_of_measurePreserving
    (ν : Measure Ω) [IsProbabilityMeasure ν] (η : Measure Y) [IsProbabilityMeasure η]
    (f : Ω → Y) (hf : MeasurePreserving f ν η)
    (P : Y → B) (hP : Measurable P) (U : Y → X) (hU : Measurable U)
    (κ : Kernel B X) [IsMarkovKernel κ]
    (hlaw : ∀ᵐ b ∂η.map P, (conditionalLaw η P b).map U = κ b) :
    ∀ᵐ b ∂ν.map (P ∘ f), (conditionalLaw ν (P ∘ f) b).map (U ∘ f) = κ b := by
  have hbase : ν.map (P ∘ f) = η.map P := by
    rw [← Measure.map_map hP hf.measurable, hf.map_eq]
  have hc : condDistrib U P η =ᵐ[η.map P] κ := by
    have hcmap := condDistrib_comp (μ := η) (X := P) (Y := (id : Y → Y))
      hP.aemeasurable aemeasurable_id hU
    filter_upwards [hcmap, hlaw] with b hb hl
    exact hb.trans (by simpa only [conditionalLaw, Kernel.map_apply _ hU] using hl)
  rw [← hbase] at hc
  have htransport := condDistrib_map (ν := ν) (f := f) hP.aemeasurable hU.aemeasurable
    hf.measurable.aemeasurable
  have htransport' : condDistrib U P η =ᵐ[ν.map (P ∘ f)]
      condDistrib (U ∘ f) (P ∘ f) ν := by
    simpa only [hf.map_eq] using htransport
  have hcmap := condDistrib_comp (μ := ν) (X := P ∘ f) (Y := (id : Ω → Ω))
    (hP.comp hf.measurable).aemeasurable aemeasurable_id (hU.comp hf.measurable)
  filter_upwards [hc, htransport', hcmap] with b hb ht hm
  simpa only [conditionalLaw, Kernel.map_apply _ (hU.comp hf.measurable)] using
    hm.symm.trans (ht.symm.trans hb)

variable [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [Fintype ι] [Fintype J]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

theorem original_single_coordinate_law
    (G : Geometry μ π T Y B ι) (laws : OriginalLaws μ π T G) (k : Option ι) :
    ∀ᵐ z ∂G.mass.map G.parameter,
      (conditionalLaw G.mass G.parameter z).map (G.spatial k) =
        conditionalLaw μ π (G.parameter_spatial k z) := by
  cases k with
  | none => exact laws.initial
  | some k =>
    filter_upwards [laws.outputs] with z hz
    calc
      _ = ((conditionalLaw G.mass G.parameter z).map
          (fun y l => G.spatial (some l) y)).map (fun x => x k) := by
        rw [Measure.map_map (measurable_pi_apply k)
          (Measurable.of_eval (fun l => G.spatial_measurable (some l)))]
        rfl
      _ = (Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (some l) z))).map
          (fun x => x k) := by rw [hz]
      _ = _ := (measurePreserving_eval _ k).map_eq

theorem original_singleton_product_law
    (G : Geometry μ π T Y B ι) (laws : OriginalLaws μ π T G) (k : Option ι) :
    ∀ᵐ z ∂G.mass.map G.parameter,
      (conditionalLaw G.mass G.parameter z).map (fun y (_ : Unit) => G.spatial k y) =
        Measure.pi (fun _ : Unit => conditionalLaw μ π (G.parameter_spatial k z)) := by
  filter_upwards [original_single_coordinate_law G laws k] with z hz
  let e : (Unit → X) ≃ᵐ X := MeasurableEquiv.piUnique (fun _ : Unit => X)
  calc
    _ = ((conditionalLaw G.mass G.parameter z).map (G.spatial k)).map e.symm := by
      rw [Measure.map_map e.symm.measurable (G.spatial_measurable k)]
      rfl
    _ = (conditionalLaw μ π (G.parameter_spatial k z)).map e.symm := by rw [hz]
    _ = _ := ((measurePreserving_piUnique
      (fun _ : Unit => conditionalLaw μ π (G.parameter_spatial k z))).symm).map_eq

theorem selectedPair_spatial_law
    (G : Geometry μ π T Y B ι) (hπ : Measurable π) (laws : OriginalLaws μ π T G)
    (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T R)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (k l : Option ι) (a : J → ℤ) (i j : J) (ha : a i ≠ a j)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂G.mass, Tendsto (fun n => L n y) atTop atTop)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume G.mass (lengthWeight (L n))
        (flowSample G.flow.action (fun l => (a l : ℝ)))) ρ) :
    ∀ᵐ z ∂ρ.map (fun y => (G.parameter (y i), G.parameter (y j))),
      (conditionalLaw ρ (fun y => (G.parameter (y i), G.parameter (y j))) z).map
        (fun y => (G.spatial k (y i), G.spatial l (y j))) =
        (conditionalLaw μ π (G.parameter_spatial k z.1)).prod
          (conditionalLaw μ π (G.parameter_spatial l z.2)) := by
  have h := selectedPair_coordinate_groups_law G hπ R hT hfactor hmix
    (fun _ : Unit => k) (fun _ : Unit => l)
    (original_singleton_product_law G laws k) (original_singleton_product_law G laws l)
    a i j ha L hLm hLp hLinf ρ hslot
  let F : (Unit → X) × (Unit → X) → X × X := fun x => (x.1 (), x.2 ())
  have hF : Measurable F := (measurable_pi_apply ()).prodMap (measurable_pi_apply ())
  have hO : Measurable (fun y : J → Y =>
      (fun _ : Unit => G.spatial k (y i), fun _ : Unit => G.spatial l (y j))) :=
    (Measurable.of_eval (fun _ : Unit =>
      (G.spatial_measurable k).comp (measurable_pi_apply i))).prodMk
        (Measurable.of_eval (fun _ : Unit =>
          (G.spatial_measurable l).comp (measurable_pi_apply j)))
  filter_upwards [h] with z hz
  calc
    _ = ((conditionalLaw ρ (fun y => (G.parameter (y i), G.parameter (y j))) z).map
        (fun y => (fun _ : Unit => G.spatial k (y i), fun _ : Unit => G.spatial l (y j)))).map F := by
      rw [Measure.map_map hF hO]
      rfl
    _ = ((Measure.pi (fun _ : Unit => conditionalLaw μ π (G.parameter_spatial k z.1))).prod
        (Measure.pi (fun _ : Unit => conditionalLaw μ π (G.parameter_spatial l z.2)))).map F := by
      rw [hz]
    _ = _ := ((measurePreserving_eval _ ()).prod (measurePreserving_eval _ ())).map_eq

end LinearPointwiseFull.SelectedOriginalCoordinateLaws

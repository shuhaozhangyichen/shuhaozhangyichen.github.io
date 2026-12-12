module

public import LinearPointwiseFull.SuspensionFactor

@[expose] public section

/-!
# The initial suspension as an actual original-system instance

The system has no outputs. Its base parameter is the phase together with
πx. The probability-preserving flow and the initial conditional law are
constructed and proved from μ, T, π and its actual invertible factor S.
The separate distal requirement on the time-one parameter map is not
silently asserted here.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LinearPointwiseFull.InitialSuspension

open AdmissibleGeometry SuspensionFlow SuspensionFactor ProductConditionalLaw

noncomputable def geometry
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hπ : Measurable π) (hsem : (π ∘ T) =ᵐ[μ] (S ∘ π)) :
    Geometry μ π T (UnitAddCircle × X) (UnitAddCircle × Z) (Fin 0) := by
  let P : UnitAddCircle × X → UnitAddCircle × Z := fun ux => (ux.1, π ux.2)
  have hPm : Measurable P := measurable_fst.prodMk (hπ.comp measurable_snd)
  have hPmap : ((volume : Measure UnitAddCircle).prod μ).map P =
      (volume : Measure UnitAddCircle).prod (μ.map π) := product_factor_map _ μ π hπ
  have hS := factor_preserving μ T S hT π hπ hsem
  refine {
    mass := (volume : Measure UnitAddCircle).prod μ
    flow := SuspensionFlow.flow μ T hT
    parameter := P
    parameter_measurable := hPm
    parameter_flow := {
      action := action S
      zero := action_zero S
      add := action_add S
      jointly_measurable := action_jointly_measurable S
      preserving := ?_ }
    parameter_equivariant := ?_
    spatial := fun _ ux => ux.2
    phase := fun _ ux => phaseRep ux.1
    speed := fun _ => 1
    initial_speed := rfl
    speed_nonzero := fun _ => one_ne_zero
    phase_range := fun _ ux => phaseRep_range ux.1
    coordinate_preserving := fun _ => coordinate_preserving μ
    coordinate_equivariant := ?_
    parameter_spatial := fun _ uz => uz.2
    parameter_phase := fun _ uz => phaseRep uz.1
    parameter_spatial_measurable := fun _ => measurable_snd
    parameter_phase_measurable := fun _ => phaseRep_measurable.comp measurable_fst
    parameter_spatial_eq := fun _ => Filter.Eventually.of_forall (fun _ => rfl)
    parameter_phase_eq := fun _ => Filter.Eventually.of_forall (fun _ => rfl)
    timeStep := 1
    timeStep_positive := Nat.zero_lt_one
    integerSpeed := fun _ => 1
    speed_timeStep := fun _ => by norm_num }
  · intro t
    rw [hPmap]
    exact action_preserving (μ.map π) S hS t
  · intro t
    exact suspension_factor_ae μ T S hT π hsem t
  · intro i t
    exact Filter.Eventually.of_forall (fun ux => by
      simpa only [SuspensionFlow.flow, Rat.cast_one, one_mul] using coordinate_action T t ux)

@[simp] theorem geometry_mass
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hπ : Measurable π) (hsem : (π ∘ T) =ᵐ[μ] (S ∘ π)) :
    (geometry μ π T S hT hπ hsem).mass = (volume : Measure UnitAddCircle).prod μ := rfl

@[simp] theorem geometry_spatial
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hπ : Measurable π) (hsem : (π ∘ T) =ᵐ[μ] (S ∘ π)) (i : Option (Fin 0)) :
    (geometry μ π T S hT hπ hsem).spatial i = Prod.snd := rfl

/-- All original laws of the no-output suspension are now actual theorems. -/
theorem originalLaws
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hπ : Measurable π) (hsem : (π ∘ T) =ᵐ[μ] (S ∘ π)) :
    OriginalLaws μ π T (geometry μ π T S hT hπ hsem) := by
  constructor
  · apply Filter.Eventually.of_forall
    intro b
    exact probabilityMeasure_eq_of_subsingleton _ _
  · exact conditionalLaw_product_factor_snd (volume : Measure UnitAddCircle) μ π hπ
  · intro i
    exact Fin.elim0 i
  · refine ⟨1, ?_⟩
    intro i
    exact Fin.elim0 i


/-- The initial parameter time-one map is exactly the product of the
identity phase action and the given factor transformation. -/
theorem parameter_action_one
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hπ : Measurable π) (hsem : (π ∘ T) =ᵐ[μ] (S ∘ π)) (uz : UnitAddCircle × Z) :
    (geometry μ π T S hT hπ hsem).parameter_flow.action 1 uz = (uz.1, S uz.2) := by
  change action S 1 uz = _
  exact action_one S uz

@[simp] theorem timeStep_one
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hπ : Measurable π) (hsem : (π ∘ T) =ᵐ[μ] (S ∘ π)) :
    (geometry μ π T S hT hπ hsem).timeStep = 1 := rfl

end LinearPointwiseFull.InitialSuspension

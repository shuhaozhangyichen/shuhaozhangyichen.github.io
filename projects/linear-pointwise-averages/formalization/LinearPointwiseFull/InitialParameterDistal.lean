module

public import LinearPointwiseFull.InitialSuspension
public import LinearPointwiseFull.DistalClassicalInterfaces
public import LinearPointwiseFull.ExternalPublished

@[expose] public section

/-!
# The exact remaining initial parameter distality input

The initial parameter time map is identified with Id × S on Haar × π_*μ.
This file proves the transport into the actual suspension geometry. The
binary joining closure principle remains an explicit classical input;
no inhabitant of that principle or distality conclusion is postulated.
-/

open MeasureTheory

namespace LinearPointwiseFull.InitialParameterDistal

open AdmissibleGeometry DistalModel DistalClassicalInterfaces

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

theorem distal_congr {Y : Type*} [MeasurableSpace Y]
    (ν η : Measure Y) (R Q : Y ≃ᵐ Y)
    (hR : MeasurePreserving R ν ν) (hQ : MeasurePreserving Q η η)
    (hm : ν = η) (hmap : R = Q) : Distal ν R hR ↔ Distal η Q hQ := by
  subst η
  subst Q
  rfl

theorem parameter_distal_of_product
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hπ : Measurable π) (hsem : (π ∘ T) =ᵐ[μ] (S ∘ π))
    (hD : Distal ((volume : Measure UnitAddCircle).prod (μ.map π))
      ((MeasurableEquiv.refl UnitAddCircle).prodCongr S)
      ((MeasurePreserving.id (volume : Measure UnitAddCircle)).prod
        (SuspensionFactor.factor_preserving μ T S hT π hπ hsem))) :
    let G := InitialSuspension.geometry μ π T S hT hπ hsem
    Distal (G.mass.map G.parameter)
      (G.parameter_flow.timeEquiv (G.timeStep : ℝ))
      (G.parameter_flow.preserving (G.timeStep : ℝ)) := by
  let G := InitialSuspension.geometry μ π T S hT hπ hsem
  have heq : G.parameter_flow.timeEquiv (G.timeStep : ℝ) =
      (MeasurableEquiv.refl UnitAddCircle).prodCongr S := by
    apply MeasurableEquiv.ext
    funext uz
    change G.parameter_flow.action (G.timeStep : ℝ) uz = (uz.1, S uz.2)
    rw [show G.timeStep = 1 from rfl, Nat.cast_one]
    exact InitialSuspension.parameter_action_one μ π T S hT hπ hsem uz
  have hmass : G.mass.map G.parameter = (volume : Measure UnitAddCircle).prod (μ.map π) :=
    ProductConditionalLaw.product_factor_map _ μ π hπ
  change Distal (G.mass.map G.parameter) (G.parameter_flow.timeEquiv (G.timeStep : ℝ)) _
  exact (distal_congr _ _ _ _ _ _ hmass heq).mpr hD

/-- The still-explicit binary joining closure, together with the actual
factor distality, is sufficient for initial admissibility. -/
theorem parameter_distal_of_binary_joining
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hπ : Measurable π) (hsem : (π ∘ T) =ᵐ[μ] (S ∘ π))
    (hSdistal : Distal (μ.map π) S (SuspensionFactor.factor_preserving μ T S hT π hπ hsem))
    (hjoining : BinaryJoiningDistalityPrinciple UnitAddCircle Z) :
    let G := InitialSuspension.geometry μ π T S hT hπ hsem
    Distal (G.mass.map G.parameter)
      (G.parameter_flow.timeEquiv (G.timeStep : ℝ))
      (G.parameter_flow.preserving (G.timeStep : ℝ)) := by
  haveI : IsProbabilityMeasure (μ.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  let hS := SuspensionFactor.factor_preserving μ T S hT π hπ hsem
  apply parameter_distal_of_product μ π T S hT hπ hsem
  exact hjoining volume (μ.map π) (MeasurableEquiv.refl UnitAddCircle) S
    (MeasurePreserving.id _) hS (DistalElementary.distal_refl volume) hSdistal
    ((volume : Measure UnitAddCircle).prod (μ.map π)) inferInstance
    (by simp) (by simp) ((MeasurePreserving.id _).prod hS)

/-- The registered nonergodic binary joining theorem discharges the initial
parameter closure, leaving only the original factor's actual distality. -/
theorem parameter_distal_of_distal_factor
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hπ : Measurable π) (hsem : (π ∘ T) =ᵐ[μ] (S ∘ π))
    (hSdistal : Distal (μ.map π) S (SuspensionFactor.factor_preserving μ T S hT π hπ hsem)) :
    let G := InitialSuspension.geometry μ π T S hT hπ hsem
    Distal (G.mass.map G.parameter)
      (G.parameter_flow.timeEquiv (G.timeStep : ℝ))
      (G.parameter_flow.preserving (G.timeStep : ℝ)) := by
  apply parameter_distal_of_binary_joining μ π T S hT hπ hsem hSdistal
  intro ν hν η hη R Q hR hQ hRD hQD ρ hρ hfst hsnd hpres
  exact Published.kklr_distal_binary_joining ν η R Q hR hQ hRD hQD ρ hρ hfst hsnd hpres

end LinearPointwiseFull.InitialParameterDistal

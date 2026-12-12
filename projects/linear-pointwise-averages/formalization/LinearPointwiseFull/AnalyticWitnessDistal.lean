module

public import LinearPointwiseFull.AnalyticWitnessExtension
public import LinearPointwiseFull.InitialParameterDistal

@[expose] public section

/-!
# Distality of the actual rescaled witness parameter

At the constructed common period |a_b|h, parameter coordinate j runs by
(a_j sign(a_b))h in the old flow. Its time map is distal by the proved
signed-power theorem. The actual parameter-array law is an invariant
joining with the proved original marginals, so the registered nonergodic
finite-joining closure supplies precisely the new parameter distality.
-/

open MeasureTheory
open scoped NNReal

namespace LinearPointwiseFull.AnalyticWitnessDistal

open AdmissibleGeometry DistalModel DistalFlowPowers SelectedExtensionFlow
  SelectedExtensionGeometry InitialParameterDistal AnalyticWitness

section Geometry

variable {X Z Y B ι J K : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [StandardBorelSpace B] [Nonempty B]
  [Fintype ι] [Fintype J] [Fintype K]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

/-- The actual geometry constructor preserves parameter distality. Its new
period and the sign of the anchor slope are retained exactly. -/
theorem geometry_parameter_distal
    (G : Geometry μ π T Y B ι)
    (a : J → ℤ) (ha : ∀ j, a j ≠ 0) (b : J)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ j, MeasurePreserving (fun z : J → Y => z j) ρ G.mass)
    (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun j => (a j : ℝ)) t) ρ ρ)
    (selection : K → J × Option ι)
    (hD : Distal (G.mass.map G.parameter)
      (G.parameter_flow.timeEquiv (G.timeStep : ℝ))
      (G.parameter_flow.preserving (G.timeStep : ℝ))) :
    let H := geometry μ π T G a ha b ρ hmarg hinv selection
    Distal (H.mass.map H.parameter)
      (H.parameter_flow.timeEquiv (H.timeStep : ℝ))
      (H.parameter_flow.preserving (H.timeStep : ℝ)) := by
  let H := geometry μ π T G a ha b ρ hmarg hinv selection
  let R : J → B ≃ᵐ B := fun j => G.parameter_flow.timeEquiv
    (((a j * (a b).sign : ℤ) : ℝ) * (G.timeStep : ℝ))
  have heq : H.parameter_flow.timeEquiv (H.timeStep : ℝ) = MeasurableEquiv.piCongrRight R := by
    apply MeasurableEquiv.ext
    funext z j
    exact parameter_action_period G a ha b ρ hmarg hinv selection z j
  have hpres : MeasurePreserving (MeasurableEquiv.piCongrRight R)
      (H.mass.map H.parameter) (H.mass.map H.parameter) := by
    have h := H.parameter_flow.preserving (H.timeStep : ℝ)
    change MeasurePreserving (H.parameter_flow.timeEquiv (H.timeStep : ℝ))
      (H.mass.map H.parameter) (H.mass.map H.parameter) at h
    rw [heq] at h
    exact h
  haveI : IsProbabilityMeasure (G.mass.map G.parameter) :=
    (Measure.isProbabilityMeasure_map_iff G.parameter_measurable.aemeasurable).mpr G.probability
  haveI : IsProbabilityMeasure (H.mass.map H.parameter) :=
    (Measure.isProbabilityMeasure_map_iff H.parameter_measurable.aemeasurable).mpr H.probability
  have hmargP (j : J) : (H.mass.map H.parameter).map (fun z => z j) = G.mass.map G.parameter := by
    change (ρ.map (parameterArray G.parameter)).map (fun z => z j) = _
    rw [Measure.map_map (measurable_pi_apply j)
      (measurable_parameterArray G.parameter G.parameter_measurable)]
    change ρ.map (G.parameter ∘ (fun z : J → Y => z j)) = _
    rw [← Measure.map_map G.parameter_measurable (hmarg j).measurable, (hmarg j).map_eq]
  have hjoined : Distal (H.mass.map H.parameter) (MeasurableEquiv.piCongrRight R) hpres :=
    Published.kklr_distal_finite_joining (fun _ : J => G.mass.map G.parameter)
      (fun _ => inferInstance) R (fun j => G.parameter_flow.preserving _)
      (fun j => distal_integer_time G.parameter_flow (G.timeStep : ℝ) hD (a j * (a b).sign))
      (H.mass.map H.parameter) inferInstance hmargP hpres
  change Distal (H.mass.map H.parameter) (H.parameter_flow.timeEquiv (H.timeStep : ℝ)) _
  exact (distal_congr _ _ _ _ _ _ rfl heq).mpr hjoined

end Geometry

section Witness

variable {X Z J : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] [Fintype J] [DecidableEq J]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}
  {a : J → ℤ} {L : ℕ → X → ℝ≥0}

/-- No additional parameter-distality hypothesis is required in the actual
witness upgrade: it follows from the old system's genuine distal parameter. -/
theorem extensionGeometry_parameter_distal
    (w : Witness (μ := μ) (π := π) (T := T) a L) (ha : ∀ j, a j ≠ 0) (b : J) :
    Distal ((w.extensionGeometry ha b).mass.map (w.extensionGeometry ha b).parameter)
      ((w.extensionGeometry ha b).parameter_flow.timeEquiv
        ((w.extensionGeometry ha b).timeStep : ℝ))
      ((w.extensionGeometry ha b).parameter_flow.preserving
        ((w.extensionGeometry ha b).timeStep : ℝ)) := by
  exact geometry_parameter_distal w.system.geometry a ha b w.selected.mass
    w.selected.marginals w.selected.invariant (witnessSelection w.active b w.kind)
    w.system.parameter_distal

end Witness

end LinearPointwiseFull.AnalyticWitnessDistal

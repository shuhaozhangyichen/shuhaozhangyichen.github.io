module

public import LinearPointwiseFull.AnalyticWitnessExtension
public import LinearPointwiseFull.SelectedAllOutputs

@[expose] public section

/-!
# Endpoints and contradiction for actual extremal witnesses

The singleton initial case is eliminated by its true full-parameter
conditional law. The all-output endpoint uses the actual conditional copy
law. These are the analytic endpoints of the global extremal construction.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

namespace LinearPointwiseFull.AnalyticWitnessContradiction

open ConditionalJoinings AdmissibleGeometry SelectedExtension SelectedExtensionFlow
  SelectedWitnessCoordinates SelectedWitnessCentering ExtremalCenteredProducts
  SelectedAllOutputs AnalyticWitness

variable {X Z Y B ι J : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]
  [Fintype ι] [Fintype J] [DecidableEq J]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

theorem not_hasCenteredCorrelation_single_initial
    (G : Geometry μ π T Y B ι) (laws : OriginalLaws μ π T G)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ j, MeasurePreserving (fun y : J → Y => y j) ρ G.mass)
    (b : J) (kind : J → Bool) (hkind : kind b = false)
    (hsingle : ∀ᵐ z ∂ρ.map (parameterArray G.parameter),
      (conditionalLaw ρ (parameterArray G.parameter) z).map (fun y => G.spatial none (y b)) =
        conditionalLaw μ π (G.parameter_spatial none (z b))) :
    ¬ HasCenteredCorrelation G ρ {b} kind := by
  rintro ⟨hne, Φ, f, F, hΦ, hΦb, hf, hfb, hF, hFb, hcenter, hcor⟩
  have hbc : factorAverage G.mass G.parameter (f b ∘ G.spatial none)
      =ᵐ[G.mass.map G.parameter] 0 := by
    have ht : chosenTest G.spatial kind f F b = f b ∘ G.spatial none := by
      funext y
      simp only [chosenTest, hkind, Bool.false_eq_true, ite_false, Function.comp_apply]
    simpa only [ht] using hcenter b (Finset.mem_singleton_self b)
  let P := parameterArray (J := J) G.parameter
  let Q : (J → Y) → ℝ := fun y => f b (G.spatial none (y b))
  have hP : Measurable P := measurable_parameterArray G.parameter G.parameter_measurable
  have hq : Measurable (fun y : J → Y => G.spatial none (y b)) :=
    (G.spatial_measurable none).comp (measurable_pi_apply b)
  have hQ : Measurable Q := (hf b).comp hq
  have hQb : ∀ y, ‖Q y‖ ≤ 1 := fun y => hfb b _
  have heval := parameter_eval_preserving G ρ b (hmarg b)
  have hlaw : ∀ᵐ z ∂ρ.map P,
      (conditionalLaw ρ P z).map (fun y => G.spatial none (y b)) =
        (conditionalLaw G.mass G.parameter (z b)).map (G.spatial none) := by
    filter_upwards [hsingle, heval.quasiMeasurePreserving.ae laws.initial] with z hz ho
    exact hz.trans ho.symm
  have hc : factorAverage ρ P Q =ᵐ[ρ.map P] 0 :=
    factorAverage_transport_of_conditionalLaw ρ G.mass P G.parameter (fun z => z b)
      heval (fun y => G.spatial none (y b)) (G.spatial none) hq (G.spatial_measurable none)
        hlaw (f b) (hf b) hbc
  have hQi : Integrable Q ρ := Integrable.of_bound hQ.aestronglyMeasurable 1 (ae_of_all _ hQb)
  have hz : (∫ y, Φ (P y) * Q y ∂ρ) = 0 := by
    rw [weighted_factorAverage ρ P hP hQ.stronglyMeasurable hQi hΦ.stronglyMeasurable
      (hQi.bdd_mul (hΦ.comp hP).aestronglyMeasurable (ae_of_all _ (fun y => hΦb (P y))))]
    calc
      _ = ∫ _ : J → B, (0 : ℝ) ∂ρ.map P := by
        apply integral_congr_ae
        filter_upwards [hc] with z hz
        simp only [Pi.zero_apply] at hz
        rw [hz, mul_zero]
      _ = 0 := integral_zero _ _
  apply hcor
  simpa only [Finset.prod_singleton, chosenTest, hkind, Bool.false_eq_true, ite_false]
    using hz

end LinearPointwiseFull.AnalyticWitnessContradiction

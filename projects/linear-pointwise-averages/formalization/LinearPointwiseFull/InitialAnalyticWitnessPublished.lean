module

public import LinearPointwiseFull.InitialAnalyticWitness
public import LinearPointwiseFull.InitialParameterDistal

@[expose] public section

/-! The initial analytic witness with its parameter distality proved from
actual factor distality and the explicitly registered classical closure. -/

open MeasureTheory Filter
open scoped Topology

namespace LinearPointwiseFull.InitialAnalyticWitnessPublished

open DistalModel SelectedExtension AnalyticWitness NonconvergenceWitness NonconvergenceGrid
  InitialSlopeSlots InitialAnalyticWitness InitialParameterDistal

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

theorem exists_initial_witness
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S) (hmix : RelativeWeaklyMixing μ π T)
    (hSdistal : Distal (μ.map π) S
      (SuspensionFactor.factor_preserving μ T S hT.toMeasurePreserving π hπ
        (Filter.Eventually.of_forall hfactor)))
    {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (hcenter : ∃ j, factorAverage μ π (r j) =ᵐ[μ.map π] 0)
    (hnot : ¬ (∀ᵐ x ∂μ, Tendsto (fun N => realMultipleAverage T a r N x)
      atTop (𝓝 (0 : ℝ)))) :
    ∃ (m : ℕ) (N : ℕ → X → ℕ),
      (∀ l, Measurable (N l)) ∧ (∀ l x, 2 ^ m * 2 ^ l ≤ N l x) ∧
      (∀ l x, N l x ∈ dyadicGrid (2 ^ m)) ∧
      Nonempty (Witness (μ := μ) (π := π) (T := T) (slope a) (gridLength N)) :=
  exists_initial_analytic_witness μ π hπ T S hT hfactor hmix
    (parameter_distal_of_distal_factor μ π T S hT.toMeasurePreserving hπ
      (Filter.Eventually.of_forall hfactor) hSdistal)
    hd a r ha ha0 hr hrb hcenter hnot

end LinearPointwiseFull.InitialAnalyticWitnessPublished

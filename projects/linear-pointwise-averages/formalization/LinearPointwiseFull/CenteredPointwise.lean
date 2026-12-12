module

public import LinearPointwiseFull.AnalyticWitnessElimination
public import LinearPointwiseFull.GridWitnessReduction

@[expose] public section

/-!
# The centered pointwise theorem

Failure of almost-everywhere zero convergence supplies an actual grid
witness. The unconditional extremal elimination theorem rules out exactly
that witness and the same selector, proving the centered assertion.
-/

open MeasureTheory

namespace LinearPointwiseFull.CenteredPointwise

open DistalModel CenteredPointwiseReduction GridWitnessReduction
  AnalyticWitnessElimination

theorem centeredUnitZero
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    (hT : Ergodic T μ) (F : DistalFactor μ T)
    {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0) :
    CenteredUnitZero μ F.factor T a := by
  classical
  apply centeredUnitZero_distalFactor_of_no_gridWitness μ T hT F hd a ha ha0
  rintro ⟨w⟩
  exact not_nonempty_witness F.measurable_factor F.action hT F.semiconj F.relative_mixing
    (InitialSlopeSlots.slope a) w.slope_nonzero w.slope_injective
    w.selectors.coefficient w.selectors.coefficient_lower
    w.selectors.events w.selectors.measurable_events
    w.selectors.disjoint_events w.selectors.cover_events
    w.selectors.length w.selectors.measurable_length w.selectors.length_on_event
    ⟨w.witness⟩

end LinearPointwiseFull.CenteredPointwise

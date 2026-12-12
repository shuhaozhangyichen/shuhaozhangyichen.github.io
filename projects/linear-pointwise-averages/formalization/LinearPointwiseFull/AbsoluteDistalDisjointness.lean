module

public import LinearPointwiseFull.DistalJoiningObservations
public import LinearPointwiseFull.DistalJoiningMeasure

@[expose] public section

/-!
# Relative independence from an absolutely distal joining marginal

This theorem is a composition proof, not an external axiom.  The two
classical factor statements first place every actual joining observation
in the given base.  The separately proved conditional-expectation and
rectangle argument then identifies the entire actual joining measure.

No ergodicity is required.  In particular this applies to the parameter
joinings in the witness construction, whose absolute distality has been
established from their actual dynamics and marginal laws.
-/

open MeasureTheory ProbabilityTheory

namespace LinearPointwiseFull.AbsoluteDistalDisjointness

open DistalClassicalInterfaces DistalJoiningObservations DistalJoiningMeasure

universe u v w

theorem absoluteDistalDisjointness
    (X : Type u) (B : Type v) (Z : Type w)
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] :
    AbsoluteDistalDisjointnessPrinciple X B Z := by
  intro μ _ η _ T S R hT hS π ψ hπ hψ hbase hπT _ hmix hDistal
    ρ hprob hfst hsnd hρ hcommon
  letI : IsProbabilityMeasure ρ := hprob
  apply joining_eq_relativeJoining_of_descent μ η π ψ hπ hψ hbase ρ hfst hsnd hcommon
  intro g hg hgb
  exact joining_observation_aestronglyMeasurable_base μ η T S R hT hS π hπ hπT
    hmix hDistal ρ hfst hsnd hρ g hg hgb

end LinearPointwiseFull.AbsoluteDistalDisjointness

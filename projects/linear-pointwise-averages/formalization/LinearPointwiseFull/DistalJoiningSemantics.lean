module

public import LinearPointwiseFull.DistalModel

@[expose] public section

/-!
# Actual distal factor maps and the absolute-distal disjointness target

These are semantic definitions only.  The factor map has an actual marginal
measure, an actual invertible action, and a concrete compact-module tower.
No relative independence or pointwise property is included in its data.
-/

open MeasureTheory ProbabilityTheory

namespace LinearPointwiseFull.DistalModel

universe u

/-- An actual standard Borel distal factor, without a maximality or mixing
claim.  The factor equation is allowed to hold almost everywhere. -/
structure DistalFactorMap {X : Type u} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) where
  Z : Type u
  [measurableZ : MeasurableSpace Z]
  [standardZ : StandardBorelSpace Z]
  [nonemptyZ : Nonempty Z]
  mass : Measure Z
  [probability : IsProbabilityMeasure mass]
  action : Z ≃ᵐ Z
  preserving : MeasurePreserving action mass mass
  factor : X → Z
  measurable_factor : Measurable factor
  marginal : μ.map factor = mass
  equivariant : (factor ∘ T) =ᵐ[μ] (action ∘ factor)
  distal : Distal mass action preserving

attribute [instance] DistalFactorMap.measurableZ DistalFactorMap.standardZ
  DistalFactorMap.nonemptyZ DistalFactorMap.probability

end LinearPointwiseFull.DistalModel

namespace LinearPointwiseFull.DistalClassicalInterfaces

open DistalModel ConditionalJoinings

universe u v w

/-- The exact joining statement needed by the construction: the second
system is absolutely distal.  Neither marginal nor joining is assumed
ergodic.  Its eventual proof uses two separately registered classical
factor statements and actual conditional-expectation calculations. -/
def AbsoluteDistalDisjointnessPrinciple
    (X : Type u) (B : Type v) (Z : Type w)
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] : Prop :=
  ∀ (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure B) [IsProbabilityMeasure η]
    (T : X ≃ᵐ X) (S : B ≃ᵐ B) (R : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S η η)
    (π : X → Z) (ψ : B → Z) (hπ : Measurable π) (hψ : Measurable ψ),
    μ.map π = η.map ψ →
    (π ∘ T) =ᵐ[μ] (R ∘ π) →
    (ψ ∘ S) =ᵐ[η] (R ∘ ψ) →
    RelativeWeaklyMixing μ π T →
    Distal η S hS →
    ∀ (ρ : Measure (X × B)), IsProbabilityMeasure ρ →
      ρ.fst = μ → ρ.snd = η →
      MeasurePreserving (T.prodCongr S) ρ ρ →
      (∀ᵐ xb ∂ρ, π xb.1 = ψ xb.2) →
      ρ = relativeJoining μ η π ψ

end LinearPointwiseFull.DistalClassicalInterfaces

module

public import LinearPointwiseFull.DistalElementary

@[expose] public section

/-!
# Exact outstanding classical statements

This file only defines the propositions still needed for distal geometry.
It supplies no inhabitant, axiom, or structure field asserting any of them.
In particular, the nonergodic statements below cannot be justified merely
by a disjointness theorem whose hypotheses require ergodic extensions.

The elementary identity and signed-power consequences are already proved
in `DistalElementary` and are deliberately absent from this list.
-/

open MeasureTheory ProbabilityTheory

namespace LinearPointwiseFull.DistalClassicalInterfaces

open DistalModel ConditionalJoinings

universe u v w

/-- Nonergodic relative weak-mixing/distal disjointness, with the actual
joining and its two actual marginals. Common-factor equations are a.e.;
no ergodicity hypothesis is silently imposed on any of the three systems. -/
def RelativeDisjointnessPrinciple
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
    RelativelyDistal η S hS (SubSigma.ofFactor ψ hψ) →
    ∀ (ρ : Measure (X × B)), IsProbabilityMeasure ρ →
      ρ.fst = μ → ρ.snd = η →
      MeasurePreserving (T.prodCongr S) ρ ρ →
      (∀ᵐ xb ∂ρ, π xb.1 = ψ xb.2) →
      ρ = relativeJoining μ η π ψ

/-- A distal probability system is relatively distal over any actual
invariant factor. The factor action and its a.e. equation are explicit. -/
def DistalOverFactorPrinciple
    (B : Type u) (Z : Type v)
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] : Prop :=
  ∀ (η : Measure B) [IsProbabilityMeasure η]
    (S : B ≃ᵐ B) (R : Z ≃ᵐ Z) (hS : MeasurePreserving S η η)
    (ψ : B → Z) (hψ : Measurable ψ),
    (ψ ∘ S) =ᵐ[η] (R ∘ ψ) →
    Distal η S hS → RelativelyDistal η S hS (SubSigma.ofFactor ψ hψ)

/-- Distality of every finite invariant joining of distal probability
systems. The joining may be nonergodic, and its coordinates may have
different standard Borel spaces. Signed powers are handled separately by
the proved elementary closure theorem. -/
def FiniteJoiningDistalityPrinciple
    (J : Type u) [Fintype J] (X : J → Type v)
    [∀ j, MeasurableSpace (X j)] [∀ j, StandardBorelSpace (X j)]
    [∀ j, Nonempty (X j)] : Prop :=
  ∀ (μ : ∀ j, Measure (X j)), (∀ j, IsProbabilityMeasure (μ j)) →
    ∀ (T : ∀ j, X j ≃ᵐ X j) (hT : ∀ j, MeasurePreserving (T j) (μ j) (μ j)),
      (∀ j, Distal (μ j) (T j) (hT j)) →
      ∀ (ρ : Measure (∀ j, X j)), IsProbabilityMeasure ρ →
        (∀ j, ρ.map (fun x => x j) = μ j) →
        ∀ hρ : MeasurePreserving (MeasurableEquiv.piCongrRight T) ρ ρ,
          Distal ρ (MeasurableEquiv.piCongrRight T) hρ

/-- The binary product-space version of the same joining closure. It is
listed explicitly because the initial suspension is represented on
`phase × Z`; its identity factor has already been proved distal. -/
def BinaryJoiningDistalityPrinciple
    (X : Type u) (Y : Type v)
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] : Prop :=
  ∀ (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (T : X ≃ᵐ X) (S : Y ≃ᵐ Y)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν),
    Distal μ T hT → Distal ν S hS →
    ∀ (ρ : Measure (X × Y)), IsProbabilityMeasure ρ →
      ρ.fst = μ → ρ.snd = ν →
      ∀ hρ : MeasurePreserving (T.prodCongr S) ρ ρ,
        Distal ρ (T.prodCongr S) hρ

end LinearPointwiseFull.DistalClassicalInterfaces

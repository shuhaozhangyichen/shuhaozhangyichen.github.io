module

public import LinearPointwiseFull.ExternalPublished
public import LinearPointwiseFull.DistalClassicalInterfaces

/-!
# Registered nonergodic distal joining closure

These adapters instantiate the exact joining-closure interfaces from the
published countable-joining closure of DIST. They keep every actual measure,
marginal and invariant action visible. The elementary identity and signed
power steps use the already proved concrete tower constructions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace LinearPointwiseFull.DistalJoiningClosure

open DistalModel DistalElementary DistalClassicalInterfaces

universe u v

/-- Finite actual joining closure, with the registered source dependency. -/
theorem finiteJoiningDistality
    (J : Type u) [Fintype J] (X : J → Type v)
    [∀ j, MeasurableSpace (X j)] [∀ j, StandardBorelSpace (X j)]
    [∀ j, Nonempty (X j)] : FiniteJoiningDistalityPrinciple J X := by
  intro μ hμ T hT hDistal ρ hprob hmarg hρ
  exact Published.kklr_distal_finite_joining μ hμ T hT hDistal ρ hprob hmarg hρ

/-- Literal binary actual joining closure, including nonergodic systems. -/
theorem binaryJoiningDistality
    (X : Type u) (Y : Type v)
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] :
    BinaryJoiningDistalityPrinciple X Y := by
  intro μ _ ν _ T S hT hS hDistalT hDistalS ρ hprob hfst hsnd hρ
  exact Published.kklr_distal_binary_joining μ ν T S hT hS hDistalT hDistalS
    ρ hprob hfst hsnd hρ

/-- A genuine independent product is a particular invariant joining. -/
theorem distal_prod
    {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (T : X ≃ᵐ X) (S : Y ≃ᵐ Y)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hDistalT : Distal μ T hT) (hDistalS : Distal ν S hS) :
    Distal (μ.prod ν) (T.prodCongr S) (hT.prod hS) := by
  apply Published.kklr_distal_binary_joining μ ν T S hT hS hDistalT hDistalS
    (μ.prod ν) inferInstance
  · simp
  · simp

/-- The phase identity times a distal base, with its true product law. -/
theorem distal_identity_prod
    {P : Type u} {Z : Type v}
    [MeasurableSpace P] [StandardBorelSpace P] [Nonempty P]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (ρ : Measure P) [IsProbabilityMeasure ρ]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (S : Z ≃ᵐ Z) (hS : MeasurePreserving S μ μ) (hDistal : Distal μ S hS) :
    Distal (ρ.prod μ) ((MeasurableEquiv.refl P).prodCongr S)
      ((MeasurePreserving.id ρ).prod hS) :=
  distal_prod ρ μ (MeasurableEquiv.refl P) S (MeasurePreserving.id ρ) hS
    (distal_refl ρ) hDistal

end LinearPointwiseFull.DistalJoiningClosure

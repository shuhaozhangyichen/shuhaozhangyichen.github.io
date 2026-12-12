module

public import LinearPointwiseFull.RelativeMixingBridge
public import LinearPointwiseFull.ExternalPublished
public import LinearPointwiseFull.DistalJoiningSemantics

@[expose] public section

/-!
# Joining observations descend to a relatively weakly mixing base

The first theorem converts the actual correlation-energy definition to the
actual relative-square invariant descent required by the published input.
It allows a.e. factor equivariance and does not require ergodicity.

The second theorem composes the two explicitly registered classical factor
results.  Its conclusion concerns the actual conditional law of the joining.
The equality with the relative product is established separately by measure
and conditional-expectation uniqueness.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace LinearPointwiseFull.DistalJoiningObservations

open DistalModel ConditionalJoinings ConditionalBessel SelectedExtension
  RelativeInvariantDescent RelativeWeakMixingDescent RelativeMixingBridge

variable {X B Z : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace B] [Nonempty B]
  [StandardBorelSpace Z] [Nonempty Z]

theorem squareInvariantDescent_of_relativeWeaklyMixing_ae_factor
    (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (π : X → Z) (hπ : Measurable π)
    (hfactor : (π ∘ T) =ᵐ[μ] (R ∘ π))
    (hmix : RelativeWeaklyMixing μ π T) : SquareInvariantDescent μ π T := by
  have hdec : HasRelativeCorrelationDecay μ π T 1 := by
    intro g hg hgb hz
    simpa only [one_mul] using hmix g hg hgb
      (factorAverage_zero_of_condExp_zero μ π hπ g hg hgb hz)
  have hpres := relativeJoining_measurePreserving μ μ π π hπ hπ rfl
    T T R hT hT hfactor hfactor
  have hdesc := squareInvariantDescent_of_preserving_relativeSquare μ π hπ T 1
    (by simpa [integerIterate] using hpres) hdec
  have hone : integerMeasurableEquiv T 1 = T := by
    ext x
    simp [coe_integerMeasurableEquiv, integerIterate]
  simpa only [hone] using hdesc

theorem joining_observation_aestronglyMeasurable_base
    (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure B) [IsProbabilityMeasure η]
    (T : X ≃ᵐ X) (S : B ≃ᵐ B) (R : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S η η)
    (π : X → Z) (hπ : Measurable π)
    (hfactor : (π ∘ T) =ᵐ[μ] (R ∘ π))
    (hmix : RelativeWeaklyMixing μ π T) (hDistal : Distal η S hS)
    (ρ : Measure (X × B)) [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = μ) (hsnd : ρ.snd = η)
    (hρ : MeasurePreserving (T.prodCongr S) ρ ρ)
    (g : B → ℝ) (hg : Measurable g) (hgb : ∀ y, ‖g y‖ ≤ 1) :
    AEStronglyMeasurable[(inferInstance : MeasurableSpace Z).comap π]
      (factorAverage ρ Prod.fst (fun xb : X × B => g xb.2)) μ := by
  obtain ⟨D, hD⟩ := Published.kklr_distal_joining_observations μ η T S hT hS
    hDistal ρ hfst hsnd hρ
  have hdesc := squareInvariantDescent_of_relativeWeaklyMixing_ae_factor
    μ T R hT π hπ hfactor hmix
  apply Published.frantzikinakis_distal_factor_below_rwm_base μ T R hT π hπ
    hfactor hdesc D _ ?_ (hD g hg hgb)
  exact MemLp.of_bound
    (stronglyMeasurable_factorAverage ρ Prod.fst
      (hg.comp measurable_snd).stronglyMeasurable).aestronglyMeasurable
    1 (ae_of_all _ (norm_factorAverage_le ρ Prod.fst (fun xb => hgb xb.2)))

end LinearPointwiseFull.DistalJoiningObservations

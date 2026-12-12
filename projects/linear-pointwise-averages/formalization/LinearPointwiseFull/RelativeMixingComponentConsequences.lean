module

public import LinearPointwiseFull.RelativeSquareWeakMixing
public import LinearPointwiseFull.ConditionalComponents

/-! # Actual component ergodicity and eigenfunction orthogonality from RWM -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace LinearPointwiseFull.RelativeMixingComponentConsequences

open ConditionalJoinings ConditionalBessel RelativeWeakMixingDescent RelativeInvariantDescent
  RelativeSquareWeakMixing ConditionalComponents

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

theorem power_factor_semiconj
    (π : X → Z) (T : X ≃ᵐ X) (S : Z ≃ᵐ Z)
    (hfactor : Function.Semiconj π T S) (a : ℤ) :
    Function.Semiconj π (integerMeasurableEquiv T a) (integerMeasurableEquiv S a) := by
  simpa only [coe_integerMeasurableEquiv] using factor_semiconj_integer π T S hfactor a

theorem relativeSquare_power_factor_semiconj
    (π : X → Z) (T : X ≃ᵐ X) (S : Z ≃ᵐ Z)
    (hfactor : Function.Semiconj π T S) (a : ℤ) :
    Function.Semiconj (fun xy : X × X => π xy.1)
      ((integerMeasurableEquiv T a).prodCongr (integerMeasurableEquiv T a))
      (integerMeasurableEquiv S a) := by
  rintro ⟨x, y⟩
  exact power_factor_semiconj π T S hfactor a x

theorem relativeSquare_power_measurePreserving
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S) (a : ℤ) :
    MeasurePreserving ((integerMeasurableEquiv T a).prodCongr (integerMeasurableEquiv T a))
      (relativeJoining μ μ π π) (relativeJoining μ μ π π) := by
  have hTa : MeasurePreserving (integerMeasurableEquiv T a) μ μ := by
    simpa only [coe_integerMeasurableEquiv] using measurePreserving_integerIterate T hT a
  exact relativeJoining_measurePreserving μ μ π π hπ hπ rfl
    (integerMeasurableEquiv T a) (integerMeasurableEquiv T a) (integerMeasurableEquiv S a)
      hTa hTa (Eventually.of_forall (power_factor_semiconj π T S hfactor a))
        (Eventually.of_forall (power_factor_semiconj π T S hfactor a))

theorem component_ergodic_of_relativeCorrelationDecay
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S) (a : ℤ) (hmix : HasRelativeCorrelationDecay μ π T a)
    (E : Set Z) (hE : MeasurableSet E) (hEinv : integerMeasurableEquiv S a ⁻¹' E = E)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hc0 : c ≠ 0)
    [IsProbabilityMeasure (c • μ.restrict (π ⁻¹' E))]
    (hS : Ergodic (integerMeasurableEquiv S a) (c • (μ.map π).restrict E)) :
    Ergodic (integerMeasurableEquiv T a) (c • μ.restrict (π ⁻¹' E)) := by
  apply component_ergodic μ π hπ (integerMeasurableEquiv T a) (integerMeasurableEquiv S a)
    (by simpa only [coe_integerMeasurableEquiv] using measurePreserving_integerIterate T hT a)
    (power_factor_semiconj π T S hfactor a)
    (squareInvariantDescent_of_relativeCorrelationDecay μ π hπ T S hT hfactor a hmix)
    E hE hEinv c hc hc0 hS

theorem relativeSquare_component_ergodic
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S) (a : ℤ) (hmix : HasRelativeCorrelationDecay μ π T a)
    (E : Set Z) (hE : MeasurableSet E) (hEinv : integerMeasurableEquiv S a ⁻¹' E = E)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hc0 : c ≠ 0)
    [IsProbabilityMeasure (c • (relativeJoining μ μ π π).restrict
      ((fun xy : X × X => π xy.1) ⁻¹' E))]
    (hS : Ergodic (integerMeasurableEquiv S a) (c • (μ.map π).restrict E)) :
    Ergodic ((integerMeasurableEquiv T a).prodCongr (integerMeasurableEquiv T a))
      (c • (relativeJoining μ μ π π).restrict ((fun xy : X × X => π xy.1) ⁻¹' E)) := by
  apply component_ergodic (relativeJoining μ μ π π) (fun xy : X × X => π xy.1)
    (hπ.comp measurable_fst) _ (integerMeasurableEquiv S a)
    (relativeSquare_power_measurePreserving μ π hπ T S hT hfactor a)
    (relativeSquare_power_factor_semiconj π T S hfactor a)
    (squareInvariantDescent_relativeSquare μ π hπ T S hT hfactor a hmix) E hE hEinv c hc hc0
  simpa only [relativeJoining_map_factor μ μ π π hπ] using hS

theorem relativeSquare_component_orthogonalToEigenfunctions
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S) (a : ℤ) (hmix : HasRelativeCorrelationDecay μ π T a)
    (E : Set Z) (hE : MeasurableSet E) (hEinv : integerMeasurableEquiv S a ⁻¹' E = E)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hc0 : c ≠ 0)
    [IsProbabilityMeasure (c • (relativeJoining μ μ π π).restrict
      ((fun xy : X × X => π xy.1) ⁻¹' E))]
    {g : X × X → ℂ}
    (hg : MemLp g 2 (c • (relativeJoining μ μ π π).restrict
      ((fun xy : X × X => π xy.1) ⁻¹' E)))
    (hcenter : (c • (relativeJoining μ μ π π).restrict ((fun xy : X × X => π xy.1) ⁻¹' E))[
      g | (inferInstance : MeasurableSpace Z).comap (fun xy : X × X => π xy.1)]
      =ᵐ[c • (relativeJoining μ μ π π).restrict ((fun xy : X × X => π xy.1) ⁻¹' E)] 0) :
    OrthogonalToEigenfunctions
      (c • (relativeJoining μ μ π π).restrict ((fun xy : X × X => π xy.1) ⁻¹' E))
      ((integerMeasurableEquiv T a).prodCongr (integerMeasurableEquiv T a)) g := by
  exact component_orthogonalToEigenfunctions (relativeJoining μ μ π π)
    (fun xy : X × X => π xy.1) (hπ.comp measurable_fst) _ (integerMeasurableEquiv S a)
    (relativeSquare_power_measurePreserving μ π hπ T S hT hfactor a)
    (relativeSquare_power_factor_semiconj π T S hfactor a)
    (squareInvariantDescent_relativeSquare μ π hπ T S hT hfactor a hmix)
    E hE hEinv c hc hc0 hg hcenter

end LinearPointwiseFull.RelativeMixingComponentConsequences

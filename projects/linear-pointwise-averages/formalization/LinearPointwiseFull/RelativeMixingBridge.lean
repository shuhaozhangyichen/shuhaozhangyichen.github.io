module

public import LinearPointwiseFull.RelativeMixingPowers
public import LinearPointwiseFull.RelativeWeakMixingDescent

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace LinearPointwiseFull.RelativeMixingBridge

open SelectedExtension RelativeMixingPowers RelativeWeakMixingDescent

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

theorem factorAverage_zero_of_condExp_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (g : X → ℝ) (hg : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1)
    (hz : μ[g | (inferInstance : MeasurableSpace Z).comap π] =ᵐ[μ] 0) :
    factorAverage μ π g =ᵐ[μ.map π] 0 := by
  have hgi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1
    (Eventually.of_forall hgb)
  have hce := factorAverage_condExp μ π hπ hgi
  apply (ae_map_iff hπ.aemeasurable
    (measurableSet_eq_fun (stronglyMeasurable_factorAverage μ π hg.stronglyMeasurable).measurable
      measurable_const)).mpr
  filter_upwards [hce, hz] with x hx hx0
  exact hx.symm.trans hx0

theorem hasRelativeCorrelationDecay_of_relativeWeaklyMixing
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hsem : Function.Semiconj π T S)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T) (c : ℤ) (hc : c ≠ 0) :
    HasRelativeCorrelationDecay μ π T c := by
  intro g hg hgb hz
  exact relativeWeaklyMixing_integer_multiples μ π hπ T S hT hsem hmix g hg hgb
    (factorAverage_zero_of_condExp_zero μ π hπ g hg hgb hz) c hc

end LinearPointwiseFull.RelativeMixingBridge

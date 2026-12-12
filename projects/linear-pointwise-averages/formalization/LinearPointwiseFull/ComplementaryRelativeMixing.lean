module

public import LinearPointwiseFull.ConditionalProductMixing

/-!
# Relative mixing of the same complementary observation kernel

The reduced-system mixing field is proved from the original-system relative
weak mixing and the actual proper-sublist conditional product law.  The final
constructor retains only the separate, precise Bessel-closure input.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace LinearPointwiseFull.CopyReplacement

open ConditionalBessel ConditionalBesselTransfer ConditionalCorrelation SelectedExtension
  RepeatedObservation ConditionalProductSquare ConditionalProductMixing RelativeMixingBridge
  RelativeMixingPowers

variable {ι Ω X P Z : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace Z]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace P] [Nonempty P] [StandardBorelSpace Z] [Nonempty Z]

variable (ν : Measure Ω) [IsProbabilityMeasure ν]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
  (d : JointData (ι := ι) (P := P) ν μ π)

theorem reducedAction_relativeWeaklyMixing
    (hπ : Measurable π) (T : X ≃ᵐ X) (Zact : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T Zact)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : ι → ℤ) (hb : ∀ j, b j ≠ 0)
    (hU : MeasurePreserving U ν ν)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ j, ∀ᵐ ω ∂ν, d.coordinate j (U ω) = integerIterate T (b j) (d.coordinate j ω))
    (i : ι) :
    DistalModel.RelativeWeaklyMixing (reducedMass ν μ π d i) Prod.fst (reducedAction T S b i) := by
  apply relativeWeaklyMixing_parameterProduct μ π hπ (reducedMass ν μ π d i)
    (fun j : Other i => d.label j) ?_ ?_ (reducedMass_conditional_product ν μ π d i)
    (reducedAction T S b i) (reducedAction_preserving ν μ π d T U S b hU hp hx i)
    S (Eventually.of_forall (fun _ => rfl)) T (fun j : Other i => b j) ?_ ?_
  · intro j
    refine ⟨d.label_measurable j, ?_⟩
    rw [reducedMass_parameter ν μ π d i]
    exact parameter_label_law ν μ π d hπ j
  · intro j
    exact reducedMass_coordinate_same_base ν μ π hπ d i j
  · intro j
    exact Eventually.of_forall (fun y => by rw [reducedAction_apply])
  · intro j
    exact hasRelativeCorrelationDecay_of_relativeWeaklyMixing μ π hπ T Zact hT hfactor hmix (b j) (hb j)

theorem reducedAction_integer_correlation_decay
    (hπ : Measurable π) (T : X ≃ᵐ X) (Zact : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T Zact)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : ι → ℤ) (hb : ∀ j, b j ≠ 0)
    (hU : MeasurePreserving U ν ν)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ j, ∀ᵐ ω ∂ν, d.coordinate j (U ω) = integerIterate T (b j) (d.coordinate j ω))
    (i : ι) (G : ReducedSpace (P := P) (X := X) i → ℝ)
    (hG : Measurable G) (hGb : ∀ y, ‖G y‖ ≤ 1)
    (hcenter : factorAverage (reducedMass ν μ π d i) Prod.fst G
      =ᵐ[(reducedMass ν μ π d i).map Prod.fst] 0) (c : ℤ) (hc : c ≠ 0) :
    Tendsto (fun H => (∑ v ∈ Finset.range H,
      correlationSquare (reducedMass ν μ π d i) Prod.fst (reducedAction T S b i) G
        (c * (v + 1 : ℕ))) / (H : ℝ)) atTop (𝓝 0) :=
  relativeWeaklyMixing_integer_multiples (reducedMass ν μ π d i) Prod.fst measurable_fst
    (reducedAction T S b i) S (reducedAction_preserving ν μ π d T U S b hU hp hx i)
    (reducedAction_factor_semiconj T S b i)
    (reducedAction_relativeWeaklyMixing ν μ π d hπ T Zact hT hfactor hmix U S b hb hU hp hx i)
    G hG hGb hcenter c hc

noncomputable def complementaryObservationSystem_of_relativeWeaklyMixing
    (hπ : Measurable π) (T : X ≃ᵐ X) (Zact : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T Zact)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : ι → ℤ) (hb : ∀ j, b j ≠ 0)
    (hU : MeasurePreserving U ν ν)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ j, ∀ᵐ ω ∂ν, d.coordinate j (U ω) = integerIterate T (b j) (d.coordinate j ω))
    (hBessel : ∀ i (G : ReducedSpace (P := P) (X := X) i → ℝ)
      (hG : Measurable G) (hGb : ∀ y, ‖G y‖ ≤ 1),
      factorAverage (reducedMass ν μ π d i) Prod.fst G
        =ᵐ[(reducedMass ν μ π d i).map Prod.fst] 0 →
      (memLp_boundedKernelAverage μ (complementaryKernel ν μ π d i) G hG hGb).toLp
        (kernelAverage (complementaryKernel ν μ π d i) G) ∈ besselClosure μ π T (b i))
    (i : ι) : ObservationSystem μ π T :=
  complementaryObservationSystem ν μ π d T U S b hb hU hp hx hBessel
    (fun i G hG hGb hcenter c hc =>
      reducedAction_integer_correlation_decay ν μ π d hπ T Zact hT hfactor hmix
        U S b hb hU hp hx i G hG hGb hcenter c hc) i

end LinearPointwiseFull.CopyReplacement

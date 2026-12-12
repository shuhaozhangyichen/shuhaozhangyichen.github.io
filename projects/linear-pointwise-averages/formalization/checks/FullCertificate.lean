module

public import LinearPointwiseFull

public section

/-!
This is deliberately outside the library's build roots. It is an acceptance
check, not a source of assumptions. It checks the original types and the characteristic factor formula.
The factor in (1.3) is chosen before the powers and functions.
-/

universe u

example (X : Type u) [MeasurableSpace X] :
    LinearPointwiseFull.FullPointwiseStatement X :=
  LinearPointwiseFull.mainTheorem (X := X)

example (X : Type u) [MeasurableSpace X] :
    LinearPointwiseFull.WeakMixingLimitStatement X :=
  LinearPointwiseFull.weakMixingLimit (X := X)

section
open MeasureTheory Filter LinearPointwiseFull LinearPointwiseFull.DistalModel
open scoped Topology ENNReal ProbabilityTheory

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)

example (h : Ergodic T μ) :
    ∃ F : DistalFactor μ T, ∀ (d : ℕ), 0 < d → ∀ (a : Fin d → ℤ),
      Function.Injective a → (∀ j, a j ≠ 0) →
      ∀ (f : Fin d → X → ℂ), (∀ j, MemLp (f j) ⊤ μ) →
        ∀ᵐ x ∂μ, Tendsto (fun N => multipleAverage T a f N x -
          multipleAverage T a (fun j => μ[f j | F.measurableZ.comap F.factor]) N x)
          atTop (𝓝 (0 : ℂ)) :=
  distalCharacteristicFactor μ T h

example (h : Ergodic T μ) (F : DistalFactor μ T) (D : DistalFactorMap μ T)
    (g : X → ℝ) (hg : MemLp g 2 μ)
    (hD : AEStronglyMeasurable[D.measurableZ.comap D.factor] g μ) :
    AEStronglyMeasurable[F.measurableZ.comap F.factor] g μ :=
  distalFactor_maximal μ T h F D g hg hD
end

#print axioms LinearPointwiseFull.mainTheorem
#print axioms LinearPointwiseFull.weakMixingLimit
#print axioms LinearPointwiseFull.distalCharacteristicFactor
#print axioms LinearPointwiseFull.distalCharacteristic
#print axioms LinearPointwiseFull.distalFactor_maximal
#print axioms LinearPointwiseFull.DiscreteMaximal.weighted_maximal
#print axioms LinearPointwiseFull.DiscreteMaximal.signMax_isGreatest
#print axioms LinearPointwiseFull.DiscreteSampling.selected_event_cost
#print axioms LinearPointwiseFull.DiscreteResidues.extract_positive_residue
#print axioms LinearPointwiseFull.ResidueSquare.square_identity

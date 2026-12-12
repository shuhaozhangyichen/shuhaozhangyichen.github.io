module

public import LinearPointwiseFull.SuccessiveReplacement

/-!
# Genuine observation systems from the copy joining

The complementary transformation is constructed coordinate by coordinate.
Its measure preservation and invariant joining are consequences of the true
invariant joint law and the coordinate factor relations. All signed kernel
covariance statements are then proved by disintegration uniqueness.

Only the precise centered Bessel-closure property and the relative conditional
correlation-energy property remain as mathematical inputs to the final system
constructor; no rank-testing or convergence conclusion is an assumption.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.ConditionalCorrelation
open LinearPointwiseFull.SelectedExtension
open LinearPointwiseFull.RepeatedObservation
open LinearPointwiseFull.KernelObservationDynamics

namespace LinearPointwiseFull.CopyReplacement

variable {ι Ω X P Z : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace Z]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace P] [Nonempty P] [StandardBorelSpace Z] [Nonempty Z]

/-- Measure preservation passes to a genuine measurable factor even when the
commutation relation is specified only on a conull set of the joint law. -/
theorem measurePreserving_factor_of_ae_semiconj
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ρ : Measure A) (U : A ≃ᵐ A) (hU : MeasurePreserving U ρ ρ)
    (f : A → B) (hf : Measurable f) (V : B → B) (hV : Measurable V)
    (hfactor : ∀ᵐ a ∂ρ, f (U a) = V (f a)) :
    MeasurePreserving V (ρ.map f) (ρ.map f) := by
  refine ⟨hV, ?_⟩
  rw [Measure.map_map hV hf]
  calc
    _ = ρ.map (f ∘ U) := by
      apply Measure.map_congr
      filter_upwards [hfactor] with a ha
      exact ha.symm
    _ = (ρ.map U).map f := (Measure.map_map hf U.measurable).symm
    _ = _ := by rw [hU.map_eq]

variable (ν : Measure Ω) [IsProbabilityMeasure ν]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
  (d : JointData (ι := ι) (P := P) ν μ π)

/-- The actual complementary action: the parameter moves by S, while every
retained coordinate moves by its own signed power T^(b_j). -/
noncomputable def reducedAction (T : X ≃ᵐ X) (S : P ≃ᵐ P) (b : ι → ℤ) (i : ι) :
    ReducedSpace (P := P) (X := X) i ≃ᵐ ReducedSpace (P := P) (X := X) i :=
  S.prodCongr (MeasurableEquiv.piCongrRight (fun j : Other i => integerMeasurableEquiv T (b j)))

theorem reducedAction_apply (T : X ≃ᵐ X) (S : P ≃ᵐ P) (b : ι → ℤ) (i : ι)
    (y : ReducedSpace (P := P) (X := X) i) :
    reducedAction T S b i y = (S y.1, fun j : Other i => integerIterate T (b j) (y.2 j)) := by
  apply Prod.ext
  · rfl
  · funext j
    exact congrFun (coe_integerMeasurableEquiv T (b j)) (y.2 j)

theorem reducedAction_factor_semiconj (T : X ≃ᵐ X) (S : P ≃ᵐ P) (b : ι → ℤ) (i : ι) :
    Function.Semiconj Prod.fst (reducedAction T S b i) S := fun y => rfl

theorem dropCoordinate_semiconj_ae
    (T : X ≃ᵐ X) (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : ι → ℤ)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ j, ∀ᵐ ω ∂ν, d.coordinate j (U ω) = integerIterate T (b j) (d.coordinate j ω))
    (i : ι) :
    ∀ᵐ ω ∂ν, dropCoordinate ν μ π d i (U ω) =
      reducedAction T S b i (dropCoordinate ν μ π d i ω) := by
  filter_upwards [hp, eventually_all.mpr hx] with ω hpω hxω
  rw [reducedAction_apply]
  apply Prod.ext
  · exact hpω
  · funext j
    exact hxω j

theorem reducedAction_preserving
    (T : X ≃ᵐ X) (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : ι → ℤ)
    (hU : MeasurePreserving U ν ν)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ j, ∀ᵐ ω ∂ν, d.coordinate j (U ω) = integerIterate T (b j) (d.coordinate j ω))
    (i : ι) :
    MeasurePreserving (reducedAction T S b i) (reducedMass ν μ π d i) (reducedMass ν μ π d i) :=
  measurePreserving_factor_of_ae_semiconj ν U hU _ (measurable_dropCoordinate ν μ π d i)
    _ (reducedAction T S b i).measurable (dropCoordinate_semiconj_ae ν μ π d T U S b hp hx i)

theorem parameterAction_preserving
    (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (hU : MeasurePreserving U ν ν)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω)) :
    MeasurePreserving S (ν.map d.parameter) (ν.map d.parameter) :=
  measurePreserving_factor_of_ae_semiconj ν U hU d.parameter d.parameter_measurable
    S S.measurable hp

/-- The joining of the original coordinate with the complementary factor is
invariant because it is the actual pushforward of the invariant finite joint law. -/
theorem complementaryKernel_joining_preserving
    (T : X ≃ᵐ X) (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : ι → ℤ)
    (hU : MeasurePreserving U ν ν)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ j, ∀ᵐ ω ∂ν, d.coordinate j (U ω) = integerIterate T (b j) (d.coordinate j ω))
    (i : ι) :
    MeasurePreserving (Prod.map (integerIterate T (b i)) (reducedAction T S b i))
      (μ ⊗ₘ complementaryKernel ν μ π d i) (μ ⊗ₘ complementaryKernel ν μ π d i) := by
  rw [complementaryKernel_jointLaw ν μ π d i]
  apply measurePreserving_factor_of_ae_semiconj ν U hU
    (fun ω => (d.coordinate i ω, dropCoordinate ν μ π d i ω))
    ((d.coordinate_measurable i).prodMk (measurable_dropCoordinate ν μ π d i))
    _ ((measurable_integerIterate T (b i)).prodMap (reducedAction T S b i).measurable)
  filter_upwards [hx i, dropCoordinate_semiconj_ae ν μ π d T U S b hp hx i] with ω hxω hdω
  exact Prod.ext hxω hdω

/-- The constructed complementary kernel is covariant at all signed times
on one common conull set in the original coordinate. -/
theorem complementaryKernel_integer_covariance
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : ι → ℤ)
    (hU : MeasurePreserving U ν ν)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ j, ∀ᵐ ω ∂ν, d.coordinate j (U ω) = integerIterate T (b j) (d.coordinate j ω))
    (i : ι) :
    ∀ᵐ x ∂μ, ∀ n : ℤ,
      complementaryKernel ν μ π d i (integerIterate T (b i * n) x) =
        (complementaryKernel ν μ π d i x).map (integerIterate (reducedAction T S b i) n) :=
  kernel_covariant_integer_of_invariant_joining μ (complementaryKernel ν μ π d i) T (b i)
    (reducedAction T S b i) hT (complementaryKernel_joining_preserving ν μ π d T U S b hU hp hx i)

/-- The actual kernel averages obey the corresponding signed intertwining identity. -/
theorem complementaryAverage_integer_covariance
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : ι → ℤ)
    (hU : MeasurePreserving U ν ν)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ j, ∀ᵐ ω ∂ν, d.coordinate j (U ω) = integerIterate T (b j) (d.coordinate j ω))
    (i : ι) (G : ReducedSpace (P := P) (X := X) i → ℝ) (hG : Measurable G) :
    ∀ᵐ x ∂μ, ∀ n : ℤ,
      kernelAverage (complementaryKernel ν μ π d i) G (integerIterate T (b i * n) x) =
      kernelAverage (complementaryKernel ν μ π d i)
        (fun y => G (integerIterate (reducedAction T S b i) n y)) x :=
  kernelAverage_integer_covariance μ (complementaryKernel ν μ π d i) T (b i)
    (reducedAction T S b i) hT (complementaryKernel_joining_preserving ν μ π d T U S b hU hp hx i) G hG

/-- All geometric/dynamical fields of the observation system are constructed
from the actual joint law. The two remaining inputs are precisely the Bessel
closure and relative conditional-energy properties of this same kernel/action. -/
noncomputable def complementaryObservationSystem
    (T : X ≃ᵐ X) (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : ι → ℤ) (hb : ∀ i, b i ≠ 0)
    (hU : MeasurePreserving U ν ν)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ j, ∀ᵐ ω ∂ν, d.coordinate j (U ω) = integerIterate T (b j) (d.coordinate j ω))
    (hBessel : ∀ i (G : ReducedSpace (P := P) (X := X) i → ℝ)
      (hG : Measurable G) (hGb : ∀ y, ‖G y‖ ≤ 1),
      factorAverage (reducedMass ν μ π d i) Prod.fst G
        =ᵐ[(reducedMass ν μ π d i).map Prod.fst] 0 →
      (memLp_boundedKernelAverage μ (complementaryKernel ν μ π d i) G hG hGb).toLp
        (kernelAverage (complementaryKernel ν μ π d i) G) ∈ besselClosure μ π T (b i))
    (hMixing : ∀ i (G : ReducedSpace (P := P) (X := X) i → ℝ),
      Measurable G → (∀ y, ‖G y‖ ≤ 1) →
      factorAverage (reducedMass ν μ π d i) Prod.fst G
        =ᵐ[(reducedMass ν μ π d i).map Prod.fst] 0 →
      ∀ c : ℤ, c ≠ 0 → Tendsto (fun H => (∑ v ∈ Finset.range H,
        correlationSquare (reducedMass ν μ π d i) Prod.fst (reducedAction T S b i) G
          (c * (v + 1 : ℕ))) / (H : ℝ)) atTop (𝓝 0))
    (i : ι) : ObservationSystem μ π T where
  Y := ReducedSpace (P := P) (X := X) i
  P := P
  slope := b i
  slope_ne_zero := hb i
  mass := reducedMass ν μ π d i
  action := reducedAction T S b i
  baseAction := S
  factor := Prod.fst
  factor_measurable := measurable_fst
  action_preserving := reducedAction_preserving ν μ π d T U S b hU hp hx i
  factor_semiconj := reducedAction_factor_semiconj T S b i
  kernel := complementaryKernel ν μ π d i
  kernel_marginal := complementaryKernel_marginal ν μ π d i
  joining_preserving := complementaryKernel_joining_preserving ν μ π d T U S b hU hp hx i
  centered_bessel := hBessel i
  relative_mixing := hMixing i

end LinearPointwiseFull.CopyReplacement

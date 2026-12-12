module

public import LinearPointwiseFull.CopyPairBase

@[expose] public section

/-!
# Dynamics of the actual finer conditioning factor

The factor action, preservation, base covariance and pair-kernel covariance
are derived from the original finite joining and its coordinate dynamics.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace LinearPointwiseFull.CopyPairDynamics

open ConditionalJoinings CopyReplacement CopyPairConditioning CopyPairBase ConditionalBessel

variable {Ω X Z P A : Type*} [Fintype A] [DecidableEq A]
  [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace P]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace P] [Nonempty P]

noncomputable def conditioningAction (T : X ≃ᵐ X) (S : P ≃ᵐ P) (b : A → ℤ) (i j : A) :
    ConditioningSpace (P := P) (X := X) i j ≃ᵐ ConditioningSpace (P := P) (X := X) i j :=
  S.prodCongr (MeasurableEquiv.piCongrRight (fun k : Remaining i j => integerMeasurableEquiv T (b k.val)))

theorem conditioningAction_apply (T : X ≃ᵐ X) (S : P ≃ᵐ P) (b : A → ℤ) (i j : A)
    (c : ConditioningSpace (P := P) (X := X) i j) :
    conditioningAction T S b i j c =
      (S c.1, fun k : Remaining i j => integerIterate T (b k.val) (c.2 k)) := by
  apply Prod.ext
  · rfl
  · funext k
    exact congrFun (coe_integerMeasurableEquiv T (b k.val)) (c.2 k)

variable (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ]
  (π : X → Z) (d : JointData (ι := A) (P := P) ν μ π)

theorem conditioning_semiconj_ae
    (T : X ≃ᵐ X) (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : A → ℤ)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ k, ∀ᵐ ω ∂ν, d.coordinate k (U ω) = integerIterate T (b k) (d.coordinate k ω))
    (i j : A) :
    ∀ᵐ ω ∂ν, conditioning ν μ π d i j (U ω) =
      conditioningAction T S b i j (conditioning ν μ π d i j ω) := by
  filter_upwards [hp, eventually_all.mpr hx] with ω hpω hxω
  rw [conditioningAction_apply]
  exact Prod.ext hpω (funext fun k => hxω k.val)

theorem conditioningAction_preserving
    (T : X ≃ᵐ X) (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : A → ℤ)
    (hU : MeasurePreserving U ν ν)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ k, ∀ᵐ ω ∂ν, d.coordinate k (U ω) = integerIterate T (b k) (d.coordinate k ω))
    (i j : A) :
    MeasurePreserving (conditioningAction T S b i j)
      (conditioningMass ν μ π d i j) (conditioningMass ν μ π d i j) :=
  measurePreserving_factor_of_ae_semiconj ν U hU _ (measurable_conditioning ν μ π d i j)
    _ (conditioningAction T S b i j).measurable
    (conditioning_semiconj_ae ν μ π d T U S b hp hx i j)

theorem pairCoordinate_semiconj_ae
    (T : X ≃ᵐ X) (U : Ω ≃ᵐ Ω) (b : A → ℤ)
    (hx : ∀ k, ∀ᵐ ω ∂ν, d.coordinate k (U ω) = integerIterate T (b k) (d.coordinate k ω))
    (i j : A) :
    ∀ᵐ ω ∂ν, pairCoordinate ν μ π d i j (U ω) =
      ((integerMeasurableEquiv T (b i)).prodCongr (integerMeasurableEquiv T (b j)))
        (pairCoordinate ν μ π d i j ω) := by
  filter_upwards [hx i, hx j] with ω hi hj
  change (d.coordinate i (U ω), d.coordinate j (U ω)) =
    (integerMeasurableEquiv T (b i) (d.coordinate i ω),
      integerMeasurableEquiv T (b j) (d.coordinate j ω))
  simpa only [coe_integerMeasurableEquiv] using Prod.ext hi hj

theorem pairKernel_covariance
    (T : X ≃ᵐ X) (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : A → ℤ)
    (hU : MeasurePreserving U ν ν)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ k, ∀ᵐ ω ∂ν, d.coordinate k (U ω) = integerIterate T (b k) (d.coordinate k ω))
    (i j : A) :
    ∀ᵐ c ∂conditioningMass ν μ π d i j,
      pairKernel ν μ π d i j (conditioningAction T S b i j c) =
        (pairKernel ν μ π d i j c).map
          ((integerMeasurableEquiv T (b i)).prodCongr (integerMeasurableEquiv T (b j))) := by
  let V := (integerMeasurableEquiv T (b i)).prodCongr (integerMeasurableEquiv T (b j))
  have hcond := conditionalLaw_equivariant ν (conditioning ν μ π d i j)
    (measurable_conditioning ν μ π d i j) U (conditioningAction T S b i j) hU
    (conditioning_semiconj_ae ν μ π d T U S b hp hx i j)
  have hlocal : ∀ᵐ c ∂conditioningMass ν μ π d i j,
      ∀ᵐ ω ∂conditionalLaw ν (conditioning ν μ π d i j) c,
        pairCoordinate ν μ π d i j (U ω) = V (pairCoordinate ν μ π d i j ω) := by
    apply Measure.ae_ae_of_ae_comp
    rw [show conditioningMass ν μ π d i j = ν.map (conditioning ν μ π d i j) from rfl,
      conditionalLaw_comp ν (conditioning ν μ π d i j) (measurable_conditioning ν μ π d i j)]
    exact pairCoordinate_semiconj_ae ν μ π d T U b hx i j
  filter_upwards [hcond, hlocal] with c hc hlocalc
  rw [pairKernel, Kernel.map_apply _ (measurable_pairCoordinate ν μ π d i j), hc,
    Measure.map_map (measurable_pairCoordinate ν μ π d i j) U.measurable,
    Kernel.map_apply _ (measurable_pairCoordinate ν μ π d i j),
    Measure.map_map V.measurable (measurable_pairCoordinate ν μ π d i j)]
  exact Measure.map_congr hlocalc

theorem parameterLabel_equivariant
    (T : X ≃ᵐ X) (R : Z ≃ᵐ Z) (hfactor : Function.Semiconj π T R)
    (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : A → ℤ) (hU : MeasurePreserving U ν ν)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ k, ∀ᵐ ω ∂ν, d.coordinate k (U ω) = integerIterate T (b k) (d.coordinate k ω))
    (i : A) :
    ∀ᵐ p ∂ν.map d.parameter, d.label i (S p) = integerIterate R (b i) (d.label i p) := by
  apply (ae_map_iff d.parameter_measurable.aemeasurable
    (measurableSet_eq_fun ((d.label_measurable i).comp S.measurable)
      ((measurable_integerIterate R (b i)).comp (d.label_measurable i)))).mpr
  filter_upwards [hp, hx i, d.factor_ae i, hU.quasiMeasurePreserving.ae (d.factor_ae i)]
    with ω hpω hxω hfω hfUω
  change d.label i (S (d.parameter ω)) = integerIterate R (b i) (d.label i (d.parameter ω))
  rw [← hpω, ← hfUω, hxω, (factor_semiconj_integer π T R hfactor (b i)) (d.coordinate i ω), hfω]

theorem pairBase_covariance
    (T : X ≃ᵐ X) (R : Z ≃ᵐ Z) (hfactor : Function.Semiconj π T R)
    (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : A → ℤ) (hU : MeasurePreserving U ν ν)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ k, ∀ᵐ ω ∂ν, d.coordinate k (U ω) = integerIterate T (b k) (d.coordinate k ω))
    (i j : A) :
    ∀ᵐ c ∂conditioningMass ν μ π d i j,
      pairBase ν μ π d i j (conditioningAction T S b i j c) =
        ((integerMeasurableEquiv R (b i)).prodCongr (integerMeasurableEquiv R (b j)))
          (pairBase ν μ π d i j c) := by
  let V := (integerMeasurableEquiv R (b i)).prodCongr (integerMeasurableEquiv R (b j))
  apply (ae_map_iff (measurable_conditioning ν μ π d i j).aemeasurable
    (measurableSet_eq_fun
      ((measurable_pairBase ν μ π d i j).comp (conditioningAction T S b i j).measurable)
      (V.measurable.comp (measurable_pairBase ν μ π d i j)))).mpr
  have hi := ae_of_ae_map d.parameter_measurable.aemeasurable
    (parameterLabel_equivariant ν μ π d T R hfactor U S b hU hp hx i)
  have hj := ae_of_ae_map d.parameter_measurable.aemeasurable
    (parameterLabel_equivariant ν μ π d T R hfactor U S b hU hp hx j)
  filter_upwards [hi, hj] with ω hiω hjω
  change (d.label i (S (d.parameter ω)), d.label j (S (d.parameter ω))) =
    (integerMeasurableEquiv R (b i) (d.label i (d.parameter ω)),
      integerMeasurableEquiv R (b j) (d.label j (d.parameter ω)))
  simpa only [coe_integerMeasurableEquiv] using Prod.ext hiω hjω

end LinearPointwiseFull.CopyPairDynamics

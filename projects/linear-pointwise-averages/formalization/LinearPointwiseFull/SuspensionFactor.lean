module

public import LinearPointwiseFull.SuspensionFlow
public import LinearPointwiseFull.ProductConditionalLaw

@[expose] public section

/-! A genuine factor of an invertible probability system lifts to the
unit-roof suspension factor, including almost-everywhere factor equations. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LinearPointwiseFull.SuspensionFactor

open SuspensionFlow AdmissibleGeometry AEFactorDynamics ProductConditionalLaw

theorem factor_preserving
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (T : X ≃ᵐ X) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (π : X → Z) (hπ : Measurable π)
    (hsem : (π ∘ T) =ᵐ[μ] (S ∘ π)) : MeasurePreserving S (μ.map π) (μ.map π) := by
  constructor
  · exact S.measurable
  · rw [Measure.map_map S.measurable hπ, Measure.map_congr hsem.symm,
      ← Measure.map_map hπ T.measurable, hT.map_eq]

theorem ae_semiconj_integer
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (T : X ≃ᵐ X) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (π : X → Z)
    (hsem : (π ∘ T) =ᵐ[μ] (S ∘ π)) (k : ℤ) :
    (π ∘ integerIterate T k) =ᵐ[μ] (integerIterate S k ∘ π) := by
  have hneg : (π ∘ T.symm) =ᵐ[μ] (S.symm ∘ π) := by
    filter_upwards [(MeasurePreserving.symm T hT).quasiMeasurePreserving.ae hsem] with x hx
    change π (T (T.symm x)) = S (π (T.symm x)) at hx
    change π (T.symm x) = S.symm (π x)
    apply S.injective
    simpa only [T.apply_symm_apply, S.apply_symm_apply] using hx.symm
  cases k with
  | ofNat n => exact ae_semiconj_iterate μ T hT S π hsem n
  | negSucc n => exact ae_semiconj_iterate μ T.symm (MeasurePreserving.symm T hT) S.symm π hneg (n + 1)

theorem suspension_factor_ae
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (π : X → Z)
    (hsem : (π ∘ T) =ᵐ[μ] (S ∘ π)) (t : ℝ) :
    ((fun ux : UnitAddCircle × X => (ux.1, π ux.2)) ∘ action T t) =ᵐ[
      (volume : Measure UnitAddCircle).prod μ]
      (action S t ∘ fun ux : UnitAddCircle × X => (ux.1, π ux.2)) := by
  have hall : ∀ᵐ x ∂μ, ∀ k : ℤ, π (integerIterate T k x) = integerIterate S k (π x) :=
    ae_all_iff.mpr (fun k => ae_semiconj_integer μ T S hT π hsem k)
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hall] with ux hux
  apply Prod.ext
  · rfl
  · exact hux ⌊phaseRep ux.1 + t⌋

end LinearPointwiseFull.SuspensionFactor

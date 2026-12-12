module

public import LinearPointwiseFull.ErgodicConditionalSpectral

/-! # Conditional spectral transfer from an actual joining -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
open LinearPointwiseFull.ConditionalJoinings
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.KernelBesselClosure
open LinearPointwiseFull.JoiningDisintegration

namespace LinearPointwiseFull.JoiningConditionalSpectral

variable {X Z W : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace W]
  [StandardBorelSpace X] [StandardBorelSpace Z] [StandardBorelSpace W]
  [Nonempty X] [Nonempty Z] [Nonempty W]

theorem joiningKernelAverage_condExp
    (τ : Measure (X × (X × W))) [IsProbabilityMeasure τ]
    (μ : Measure X) (η : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hYW : τ.map Prod.snd = μ.prod η)
    {f : X → ℝ} {g : W → ℝ}
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    {C : ℝ} (hbound : ∀ x, ‖f x‖ ≤ C) (hg : MemLp g 2 η) :
    τ[fun xyw => f xyw.2.1 * g xyw.2.2 |
      (inferInstance : MeasurableSpace X).comap Prod.fst] =ᵐ[τ]
      fun xyw => kernelAverage (joiningKernel τ)
        (fun yw : X × W => f yw.1 * g yw.2) xyw.1 := by
  have hprod : MemLp (fun yw : X × W => f yw.1 * g yw.2) 2 (μ.prod η) :=
    productSequence_memLp_two μ η hf hgsm hbound hg
  have hmp : MeasurePreserving (Prod.snd : X × (X × W) → X × W) τ (μ.prod η) :=
    ⟨measurable_snd, hYW⟩
  exact condExp_ae_eq_integral_condDistrib
    (μ := τ) (X := Prod.fst) (Y := Prod.snd)
    measurable_fst measurable_snd.aemeasurable
    ((hf.comp_measurable measurable_fst).mul (hgsm.comp_measurable measurable_snd))
    ((hprod.comp_measurePreserving hmp).integrable one_le_two)

/-- The kernel and its integer covariance are constructed from the joining.
Only actual pushforward measures and invariance occur in the hypotheses. -/
theorem joiningKernelAverage_mem_besselClosure
    (τ : Measure (X × (X × W))) [IsProbabilityMeasure τ]
    (μ : Measure X) (η : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ) (R : W ≃ᵐ W)
    (hA : τ.map Prod.fst = μ)
    (hYW : τ.map Prod.snd = μ.prod η)
    (hAA : τ.map (fun xyw => (xyw.1, xyw.2.1)) = relativeJoining μ μ π π)
    (hAW : τ.map (fun xyw => (xyw.1, xyw.2.2)) = μ.prod η)
    (hU : MeasurePreserving (integerMeasurableEquiv T a) μ μ)
    (hR : Ergodic R η)
    (hγ : Ergodic ((integerMeasurableEquiv T a).prodCongr (integerMeasurableEquiv T a))
      (relativeJoining μ μ π π))
    (hτ : MeasurePreserving
      ((integerMeasurableEquiv T a).prodCongr
        ((integerMeasurableEquiv T a).prodCongr R)) τ τ)
    {f : X → ℝ} {g : W → ℝ}
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C)
    (hg : MemLp g 2 η)
    (hk : OrthogonalToEigenfunctions η R (fun w => (g w : ℂ))) :
    ∃ hq : MemLp (kernelAverage (joiningKernel τ)
        (fun yw : X × W => f yw.1 * g yw.2)) 2 μ,
      hq.toLp (kernelAverage (joiningKernel τ)
        (fun yw : X × W => f yw.1 * g yw.2)) ∈ besselClosure μ π T a := by
  obtain ⟨hglob, hfst, hsnd, _⟩ :=
    joiningKernel_component_laws τ μ η π hπ hA hYW hAA hAW
  have hcov (n : ℤ) : ∀ᵐ x ∂μ,
      joiningKernel τ (integerIterate T (a * n) x) =
        (joiningKernel τ x).map
          (Prod.map (integerIterate T (a * n)) (integerIterate R n)) := by
    have h := joiningKernel_equivariant_integer τ μ hA
      (integerMeasurableEquiv T a) ((integerMeasurableEquiv T a).prodCongr R)
      hU hτ n
    simpa only [integerIterate_power, integerIterate_prodCongr] using h
  exact ⟨kernelAverage_product_memLp μ η (joiningKernel τ) hglob hf hgsm hbound hg,
    ErgodicConditionalSpectral.kernelAverage_mem_besselClosure μ π hπ T a R η
      (joiningKernel τ) hglob hfst hsnd hcov hU hR hγ hf hgsm hC hbound hg hk⟩

end LinearPointwiseFull.JoiningConditionalSpectral

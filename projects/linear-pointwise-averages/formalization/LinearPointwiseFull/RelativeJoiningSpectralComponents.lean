module

public import LinearPointwiseFull.JoiningComponents
public import LinearPointwiseFull.RelativeMixingFiniteComponents
public import LinearPointwiseFull.ConditionalComponentCentering

/-!
# Spectral transfer on the actual two base components

The component product laws are obtained by restricting the original filled
joining.  Relative mixing supplies ergodicity and eigenfunction
orthogonality on both relative squares.  The spectral conclusion uses the
previously proved ergodic joining theorem with these actual measures.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace LinearPointwiseFull.RelativeJoiningSpectralComponents

open ConditionalJoinings ConditionalComponents JoiningDisintegration
  JoiningComponents ConditionalBessel ConditionalBesselTransfer
  RelativeWeakMixingDescent RelativeMixingComponentConsequences
  ConditionalComponentCentering

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

/-- The source-relative-square marginal has the original base distribution. -/
theorem square_base_marginal
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π) :
    (relativeJoining μ μ π π).map (fun w : X × X => π w.1) = μ.map π :=
  relativeJoining_map_factor μ μ π π hπ

/-- The missing component specialization of the conditional spectral estimate.
The only ergodicity inputs are those of the finite *base* components.  All
original and relative-square component ergodicity, all component joining
marginals, and the centered function's Kronecker orthogonality are derived. -/
theorem component_kernelAverage_mem_besselClosure
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S)
    (a b : ℤ) (hmixa : HasRelativeCorrelationDecay μ π T a)
    (hmixb : HasRelativeCorrelationDecay μ π T b)
    (τ : Measure (X × (X × (X × X)))) [IsProbabilityMeasure τ]
    (hYW : τ.map Prod.snd = μ.prod (relativeJoining μ μ π π))
    (hAW : τ.map (fun xyw => (xyw.1, xyw.2.2)) = μ.prod (relativeJoining μ μ π π))
    (hAAW : τ.map (fun xyw => ((xyw.1, xyw.2.1), π xyw.2.2.1)) =
      (relativeJoining μ μ π π).prod (μ.map π))
    (hτ : MeasurePreserving ((integerMeasurableEquiv T a).prodCongr
      ((integerMeasurableEquiv T a).prodCongr
        ((integerMeasurableEquiv T b).prodCongr (integerMeasurableEquiv T b)))) τ τ)
    (E F : Set Z) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEn : (μ.map π) E ≠ 0) (hFn : (μ.map π) F ≠ 0)
    (hEinv : integerMeasurableEquiv S a ⁻¹' E = E)
    (hFinv : integerMeasurableEquiv S b ⁻¹' F = F)
    (hSE : Ergodic (integerMeasurableEquiv S a) (((μ.map π) E)⁻¹ • (μ.map π).restrict E))
    (hSF : Ergodic (integerMeasurableEquiv S b) (((μ.map π) F)⁻¹ • (μ.map π).restrict F))
    {f : X → ℝ} {g : X × X → ℝ}
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C)
    (hg : MemLp g 2 (relativeJoining μ μ π π))
    (hcenter : (relativeJoining μ μ π π)[g |
      (inferInstance : MeasurableSpace Z).comap (fun w : X × X => π w.1)]
        =ᵐ[relativeJoining μ μ π π] 0) :
    let η := relativeJoining μ μ π π
    letI : IsProbabilityMeasure η := relativeJoining_isProbabilityMeasure μ μ π π hπ
    let ψ : X × X → Z := fun w => π w.1
    letI := originalComponent_probability μ π hπ E hE hEn
    letI := complementaryComponent_probability η ψ (hπ.comp measurable_fst) F hF
      (by simpa only [ψ, η, square_base_marginal μ π hπ] using hFn)
    letI := component_probability τ μ η π ψ hπ (hπ.comp measurable_fst) E F hE hF hEn
      (by simpa only [ψ, η, square_base_marginal μ π hπ] using hFn) hAW
    ∃ hq : MemLp (kernelAverage (joiningKernel (component τ μ η π ψ E F))
        (fun yw : X × (X × X) => f yw.1 * g yw.2)) 2 (originalComponent μ π E),
      hq.toLp (kernelAverage (joiningKernel (component τ μ η π ψ E F))
        (fun yw : X × (X × X) => f yw.1 * g yw.2)) ∈
        besselClosure (originalComponent μ π E) π T a := by
  let η := relativeJoining μ μ π π
  letI : IsProbabilityMeasure η := relativeJoining_isProbabilityMeasure μ μ π π hπ
  let ψ : X × X → Z := fun w => π w.1
  have hψ : Measurable ψ := hπ.comp measurable_fst
  have hηbase : η.map ψ = μ.map π := square_base_marginal μ π hπ
  have hηFn : (η.map ψ) F ≠ 0 := by rw [hηbase]; exact hFn
  let μE := originalComponent μ π E
  let ηF := complementaryComponent η ψ F
  let τEF := component τ μ η π ψ E F
  letI : IsProbabilityMeasure μE := originalComponent_probability μ π hπ E hE hEn
  letI : IsProbabilityMeasure ηF := complementaryComponent_probability η ψ hψ F hF hηFn
  letI : IsProbabilityMeasure τEF :=
    component_probability τ μ η π ψ hπ hψ E F hE hF hEn hηFn hAW
  change ∃ hq : MemLp (kernelAverage (joiningKernel τEF)
      (fun yw : X × (X × X) => f yw.1 * g yw.2)) 2 μE,
    hq.toLp (kernelAverage (joiningKernel τEF)
      (fun yw : X × (X × X) => f yw.1 * g yw.2)) ∈ besselClosure μE π T a
  let c := ((μ.map π) E)⁻¹
  let d := ((μ.map π) F)⁻¹
  have hc : c ≠ ∞ := ENNReal.inv_ne_top.mpr hEn
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top (μ.map π) E)
  have hd : d ≠ ∞ := ENNReal.inv_ne_top.mpr hFn
  have hd0 : d ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top (μ.map π) F)
  have hμE : μE = c • μ.restrict (π ⁻¹' E) := rfl
  have hηF : ηF = d • η.restrict (ψ ⁻¹' F) := by
    dsimp only [ηF, complementaryComponent, d]
    rw [hηbase]
  haveI : IsProbabilityMeasure (c • μ.restrict (π ⁻¹' E)) := hμE ▸ inferInstance
  haveI : IsProbabilityMeasure (d • η.restrict (ψ ⁻¹' F)) := hηF ▸ inferInstance
  have hγ : relativeJoining μE μE π π = c • η.restrict (ψ ⁻¹' E) :=
    relativeJoining_scaled_restrict μ π hπ E hE c hc
  haveI : IsProbabilityMeasure (relativeJoining μE μE π π) :=
    relativeJoining_isProbabilityMeasure μE μE π π hπ
  haveI : IsProbabilityMeasure (c • η.restrict (ψ ⁻¹' E)) := hγ ▸ inferInstance
  have hU : MeasurePreserving (integerMeasurableEquiv T a) μE μE := by
    exact (component_ergodic_of_relativeCorrelationDecay μ π hπ T S hT.toMeasurePreserving
      hfactor a hmixa E hE hEinv c hc hc0 hSE).toMeasurePreserving
  have hγerg : Ergodic ((integerMeasurableEquiv T a).prodCongr (integerMeasurableEquiv T a))
      (relativeJoining μE μE π π) := by
    rw [hγ]
    exact relativeSquare_component_ergodic μ π hπ T S hT.toMeasurePreserving hfactor
      a hmixa E hE hEinv c hc hc0 hSE
  have hR : Ergodic ((integerMeasurableEquiv T b).prodCongr (integerMeasurableEquiv T b)) ηF := by
    rw [hηF]
    exact relativeSquare_component_ergodic μ π hπ T S hT.toMeasurePreserving hfactor
      b hmixb F hF hFinv d hd hd0 hSF
  have hgF : MemLp g 2 ηF := by
    rw [hηF]
    exact (hg.restrict (ψ ⁻¹' F)).smul_measure hd
  have hgc : MemLp (fun w => (g w : ℂ)) 2 η := hg.ofReal
  have hgcF : MemLp (fun w => (g w : ℂ)) 2 (d • η.restrict (ψ ⁻¹' F)) :=
    (hgc.restrict (ψ ⁻¹' F)).smul_measure hd
  have hcenterc : η[fun w => (g w : ℂ) |
      (inferInstance : MeasurableSpace Z).comap ψ] =ᵐ[η] 0 := by
    have hcomm := ContinuousLinearMap.comp_condExp_comm
      (m := (inferInstance : MeasurableSpace Z).comap ψ)
      (hg.integrable one_le_two) Complex.ofRealCLM
    filter_upwards [hcomm, hcenter] with w hw hcw
    change η[g | (inferInstance : MeasurableSpace Z).comap ψ] w = 0 at hcw
    change (η[g | (inferInstance : MeasurableSpace Z).comap ψ] w : ℂ) =
      η[fun w => (g w : ℂ) | (inferInstance : MeasurableSpace Z).comap ψ] w at hw
    rw [hcw, Complex.ofReal_zero] at hw
    exact hw.symm
  have hcenterF := condExp_scaled_restrict_eq_zero_of_memLp_two η ψ hψ F hF d hd
    (fun w => (g w : ℂ)) hgc hcenterc
  have hk : OrthogonalToEigenfunctions ηF
      ((integerMeasurableEquiv T b).prodCongr (integerMeasurableEquiv T b))
      (fun w => (g w : ℂ)) := by
    rw [hηF]
    exact relativeSquare_component_orthogonalToEigenfunctions μ π hπ T S
      hT.toMeasurePreserving hfactor b hmixb F hF hFinv d hd hd0 hgcF hcenterF
  have hτcomp : MeasurePreserving ((integerMeasurableEquiv T a).prodCongr
      ((integerMeasurableEquiv T a).prodCongr
        ((integerMeasurableEquiv T b).prodCongr (integerMeasurableEquiv T b)))) τEF τEF :=
    component_measurePreserving τ μ η π ψ hπ hψ E F hE hF _ _
      (integerMeasurableEquiv S a) (integerMeasurableEquiv S b) hτ
      (power_factor_semiconj π T S hfactor a)
      (relativeSquare_power_factor_semiconj π T S hfactor b) hEinv hFinv
  have hAAW' : τ.map (fun xyw => ((xyw.1, xyw.2.1), ψ xyw.2.2)) =
      (relativeJoining μ μ π π).prod (η.map ψ) := by rw [hηbase]; exact hAAW
  obtain ⟨hA', hYW', hAA', hAW'⟩ :=
    component_marginal_laws τ μ η π ψ hπ hψ E F hE hF hEn hηFn hYW hAW hAAW'
  exact JoiningConditionalSpectral.joiningKernelAverage_mem_besselClosure
    τEF μE ηF π hπ T a ((integerMeasurableEquiv T b).prodCongr (integerMeasurableEquiv T b))
    hA' hYW' hAA' hAW' hU hR hγerg hτcomp hf hgsm hC hbound hgF hk

end LinearPointwiseFull.RelativeJoiningSpectralComponents

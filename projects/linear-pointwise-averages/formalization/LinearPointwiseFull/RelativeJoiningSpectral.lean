module

public import LinearPointwiseFull.RelativeJoiningSpectralComponents
public import LinearPointwiseFull.JoiningComponentMixture
public import LinearPointwiseFull.RelativeMixingBridge

/-!
# Global conditional spectral transfer on the filled relative-square joining

All finite ergodic base components are constructed.  Conditional averages
are recombined with their actual base masses, and the original first-base
restriction is removed by equality of the conditional joining kernels.
There is no component-ergodicity or local-spectral conclusion among the
hypotheses of the final theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace LinearPointwiseFull.RelativeJoiningSpectral

open ConditionalJoinings ConditionalBessel ConditionalBesselTransfer
  JoiningDisintegration JoiningComponents JoiningMixtures JoiningComponentMixture
  RelativeJoiningSpectralComponents RelativeMixingFiniteComponents
  RelativeMixingBridge PowerErgodicComponents

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

/-- Global `Q(f,g) ∈ H_a` for the actual filled joining, from original
relative mixing and the three true marginal laws. -/
theorem joiningKernelAverage_mem_besselClosure
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (τ : Measure (X × (X × (X × X)))) [IsProbabilityMeasure τ]
    (hYW : τ.map Prod.snd = μ.prod (relativeJoining μ μ π π))
    (hAW : τ.map (fun xyw => (xyw.1, xyw.2.2)) = μ.prod (relativeJoining μ μ π π))
    (hAAW : τ.map (fun xyw => ((xyw.1, xyw.2.1), π xyw.2.2.1)) =
      (relativeJoining μ μ π π).prod (μ.map π))
    (hτ : MeasurePreserving ((integerMeasurableEquiv T a).prodCongr
      ((integerMeasurableEquiv T a).prodCongr
        ((integerMeasurableEquiv T b).prodCongr (integerMeasurableEquiv T b)))) τ τ)
    {f : X → ℝ} {g : X × X → ℝ}
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C)
    (hg : MemLp g 2 (relativeJoining μ μ π π))
    (hcenter : (relativeJoining μ μ π π)[g |
      (inferInstance : MeasurableSpace Z).comap (fun w : X × X => π w.1)]
        =ᵐ[relativeJoining μ μ π π] 0) :
    ∃ hq : MemLp (kernelAverage (joiningKernel τ)
        (fun yw : X × (X × X) => f yw.1 * g yw.2)) 2 μ,
      hq.toLp (kernelAverage (joiningKernel τ)
        (fun yw : X × (X × X) => f yw.1 * g yw.2)) ∈ besselClosure μ π T a := by
  let η := relativeJoining μ μ π π
  let ψ : X × X → Z := fun w => π w.1
  let H : X × (X × X) → ℝ := fun yw => f yw.1 * g yw.2
  haveI : IsProbabilityMeasure η := relativeJoining_isProbabilityMeasure μ μ π π hπ
  have hψ : Measurable ψ := hπ.comp measurable_fst
  have hηbase : η.map ψ = μ.map π := square_base_marginal μ π hπ
  have hHsm : StronglyMeasurable H :=
    (hf.comp_measurable measurable_fst).mul (hgsm.comp_measurable measurable_snd)
  have hA : τ.map Prod.fst = μ := by
    have hm : Measurable (fun xyw : X × (X × (X × X)) => (xyw.1, xyw.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have h := congrArg (fun ρ : Measure (X × (X × X)) => ρ.map Prod.fst) hAW
    rw [Measure.map_map measurable_fst hm, Measure.map_fst_prod] at h
    change τ.map Prod.fst = (η univ) • μ at h
    simpa only [measure_univ, one_smul] using h
  have hH : MemLp H 2 (τ.map Prod.snd) := by
    rw [hYW]
    exact productSequence_memLp_two μ η hf hgsm hbound hg
  let hq := joiningAverage_memLp τ μ hA H hHsm hH
  refine ⟨hq, ?_⟩
  have hS : Ergodic S (μ.map π) :=
    (show MeasurePreserving π μ (μ.map π) from ⟨hπ, rfl⟩).ergodic_of_ergodic_semiconj
      hT S.measurable hfactor
  have hmixa := hasRelativeCorrelationDecay_of_relativeWeaklyMixing μ π hπ T S
    hT.toMeasurePreserving hfactor hmix a ha
  have hmixb := hasRelativeCorrelationDecay_of_relativeWeaklyMixing μ π hπ T S
    hT.toMeasurePreserving hfactor hmix b hb
  apply besselClosure_of_ergodic_base_components μ π hπ T S hS hfactor a ha hq
  intro E hE hEinv hEn hSE hqE
  let μE := originalComponent μ π E
  let τE := firstComponent τ μ π E
  haveI : IsProbabilityMeasure μE := originalComponent_probability μ π hπ E hE hEn
  haveI : IsProbabilityMeasure τE := firstComponent_probability τ μ π hπ hA E hE hEn
  have hAE : τE.map Prod.fst = μE := firstComponent_first τ μ π hπ hA E hE
  have hAAW' : τ.map (fun xyw => ((xyw.1, xyw.2.1), ψ xyw.2.2)) =
      (relativeJoining μ μ π π).prod (η.map ψ) := by rw [hηbase]; exact hAAW
  have hsame := same_base_of_original_pair_base_product τ μ η π ψ hπ hψ hAAW'
  have hYWE : τE.map Prod.snd = μE.prod η := by
    have h := component_second_complementary τ μ η π ψ hπ hψ E univ hE MeasurableSet.univ
      hEn (by simp) hYW hsame
    rw [component_univ_eq_firstComponent] at h
    simpa only [complementaryComponent, measure_univ, inv_one, preimage_univ,
      Measure.restrict_univ, one_smul] using h
  have hHE : MemLp H 2 (τE.map Prod.snd) := by
    rw [hYWE]
    exact productSequence_memLp_two μE η hf hgsm hbound hg
  obtain ⟨D, hD, _, hpartD, hcompD⟩ := exists_finite_ergodic_components (μ.map π) S hS b hb
  let ι := (D : Set (Set Z))
  letI : Fintype ι := Fintype.ofFinite ι
  let F : ι → Set Z := fun i => i.val
  let τi : ι → Measure (X × (X × (X × X))) := fun i => component τ μ η π ψ E (F i)
  have hFm (i : ι) : MeasurableSet (F i) := hD.measurable i.val i.property
  have hFn (i : ι) : (η.map ψ) (F i) ≠ 0 := by
    rw [hηbase]
    exact hD.nonnull i.val i.property
  haveI : ∀ i : ι, IsProbabilityMeasure (τi i) := fun i =>
    component_probability τ μ η π ψ hπ hψ E (F i) hE (hFm i) hEn (hFn i) hAW
  have hfirst (i : ι) : (τi i).map Prod.fst = μE :=
    component_first τ μ η π ψ hπ hψ E (F i) hE (hFm i) hEn (hFn i) hAW
  have hHFi (i : ι) : MemLp H 2 ((τi i).map Prod.snd) := by
    have hmargin := component_second_complementary τ μ η π ψ hπ hψ E (F i)
      hE (hFm i) hEn (hFn i) hYW hsame
    change (τi i).map Prod.snd = μE.prod (complementaryComponent η ψ (F i)) at hmargin
    rw [hmargin]
    have hgF : MemLp g 2 (complementaryComponent η ψ (F i)) :=
      (hg.restrict (ψ ⁻¹' F i)).smul_measure (ENNReal.inv_ne_top.mpr (hFn i))
    haveI : IsProbabilityMeasure (complementaryComponent η ψ (F i)) :=
      complementaryComponent_probability η ψ hψ (F i) (hFm i) (hFn i)
    exact productSequence_memLp_two μE _ hf hgsm hbound hgF
  have hτsplit : τE = ∑ i : ι, (η.map ψ) (F i) • τi i :=
    component_eq_sum_complementary τ μ η π ψ hψ E hAW F hFm hFn (by
      simpa only [hηbase, F, ι] using hpartD)
  have hEclosure : (joiningAverage_memLp τE μE hAE H hHsm hHE).toLp
      (kernelAverage (joiningKernel τE) H) ∈ besselClosure μE π T a := by
    apply joiningAverage_finite_mixture_mem τE τi μE hAE hfirst
      (fun i => (η.map ψ) (F i)) (fun i => measure_ne_top _ _) hτsplit
      H hHsm hHE hHFi (besselClosure μE π T a)
    intro i
    obtain ⟨hqcomp, hcomp⟩ := component_kernelAverage_mem_besselClosure μ π hπ T S hT hfactor
      a b hmixa hmixb τ hYW hAW hAAW hτ E (F i) hE (hFm i) hEn
      (hD.nonnull i.val i.property) hEinv (hD.invariant i.val i.property)
      hSE (hcompD i.val i.property).2 hf hgsm hC hbound hg hcenter
    exact hcomp
  have heq := firstComponent_joiningAverage τ μ π hπ hA E hE hEn H
  have hLp := (joiningAverage_memLp τE μE hAE H hHsm hHE).toLp_congr hqE heq
  rw [hLp] at hEclosure
  exact hEclosure

end LinearPointwiseFull.RelativeJoiningSpectral

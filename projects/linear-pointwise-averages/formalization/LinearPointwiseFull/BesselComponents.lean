module

public import LinearPointwiseFull.ConditionalComponents
public import LinearPointwiseFull.RankBessel

/-! # Zero extension and pasting of conditional Bessel components -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology BigOperators
open LinearPointwiseFull.ConditionalJoinings
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalComponents
open LinearPointwiseFull.RankBessel

namespace LinearPointwiseFull.BesselComponents

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

theorem sequenceBesselBound_congr_ae
    (ρ : Measure X) {F G : ℤ → X → ℝ} {C : ℝ}
    (hF : SequenceBesselBound ρ F C) (hFG : ∀ n, F n =ᵐ[ρ] G n) :
    SequenceBesselBound ρ G C := by
  intro s c
  have heq : finiteCombination F s c =ᵐ[ρ] finiteCombination G s c := by
    have hall : ∀ᵐ x ∂ρ, ∀ n, F n x = G n x := by
      rw [ae_all_iff]
      exact hFG
    filter_upwards [hall] with x hx
    simp only [finiteCombination, hx]
  refine ⟨(memLp_congr_ae heq).mp (hF s c).1, ?_⟩
  rw [integral_congr_ae (heq.symm.mono fun x hx => congrArg (fun t : ℝ => t ^ 2) hx)]
  exact (hF s c).2

theorem masked_memLp
    (μ : Measure X) (A : Set X) (hA : MeasurableSet A)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hc0 : c ≠ 0)
    {f : X → ℝ} (hf : MemLp f 2 (c • μ.restrict A)) :
    MemLp (A.indicator f) 2 μ := by
  have hres := hf.smul_measure (c := c⁻¹) (ENNReal.inv_ne_top.mpr hc0)
  rw [smul_smul, ENNReal.inv_mul_cancel hc0 hc, one_smul] at hres
  exact (memLp_indicator_iff_restrict hA.nullMeasurableSet).mpr hres

theorem masked_toLp_norm_le
    (μ : Measure X) (A : Set X) (hA : MeasurableSet A)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hc0 : c ≠ 0)
    {f : X → ℝ} (hf : MemLp f 2 (c • μ.restrict A)) :
    ‖(masked_memLp μ A hA c hc hc0 hf).toLp (A.indicator f)‖ ≤
      (c.toReal⁻¹ + 1) * ‖hf.toLp f‖ := by
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
  have hcreal : 0 ≤ c.toReal⁻¹ := inv_nonneg.mpr hcpos.le
  have hsquare :
      ‖(masked_memLp μ A hA c hc hc0 hf).toLp (A.indicator f)‖ ^ 2 =
        c.toReal⁻¹ * ‖hf.toLp f‖ ^ 2 := by
    rw [norm_toLp_sq, norm_toLp_sq, integral_smul_measure]
    have heq : (fun x => (A.indicator f x) ^ 2) = A.indicator (fun x => (f x) ^ 2) := by
      funext x
      by_cases hx : x ∈ A <;> simp [hx]
    rw [heq, integral_indicator hA]
    simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
  have hconst : c.toReal⁻¹ ≤ (c.toReal⁻¹ + 1) ^ 2 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hconst (sq_nonneg ‖hf.toLp f‖)
  have hmul : 0 ≤ (c.toReal⁻¹ + 1) * ‖hf.toLp f‖ :=
    mul_nonneg (by positivity) (norm_nonneg _)
  nlinarith [norm_nonneg ((masked_memLp μ A hA c hc hc0 hf).toLp (A.indicator f))]

theorem masked_toLp_dist_le
    (μ : Measure X) (A : Set X) (hA : MeasurableSet A)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hc0 : c ≠ 0)
    {f g : X → ℝ} (hf : MemLp f 2 (c • μ.restrict A))
    (hg : MemLp g 2 (c • μ.restrict A)) :
    dist ((masked_memLp μ A hA c hc hc0 hf).toLp (A.indicator f))
        ((masked_memLp μ A hA c hc hc0 hg).toLp (A.indicator g)) ≤
      (c.toReal⁻¹ + 1) * dist (hf.toLp f) (hg.toLp g) := by
  let hmf := masked_memLp μ A hA c hc hc0 hf
  let hmg := masked_memLp μ A hA c hc hc0 hg
  let hmd := masked_memLp μ A hA c hc hc0 (hf.sub hg)
  have heq : hmf.toLp (A.indicator f) - hmg.toLp (A.indicator g) =
      hmd.toLp (A.indicator (f - g)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hmf.toLp (A.indicator f)) (hmg.toLp (A.indicator g)),
      hmf.coeFn_toLp, hmg.coeFn_toLp, hmd.coeFn_toLp] with x hs hf' hg' hd
    rw [hs, Pi.sub_apply, hf', hg', hd]
    by_cases hx : x ∈ A <;> simp [hx]
  rw [dist_eq_norm, dist_eq_norm, heq]
  have h := masked_toLp_norm_le μ A hA c hc hc0 (hf.sub hg)
  rwa [MemLp.toLp_sub] at h

section Component

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

/-- Zero extension of an actual Bessel vector on a normalized invariant
base component.  The same bound works on the original fibres. -/
theorem isConditionalBessel_masked_component
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ)
    (E : Set Z) (hE : MeasurableSet E)
    (hEinv : ∀ n : ℤ, ∀ x,
      π (integerIterate T (a * n) x) ∈ E ↔ π x ∈ E)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hc0 : c ≠ 0)
    [IsProbabilityMeasure (c • μ.restrict (π ⁻¹' E))]
    {u : X → ℝ} (hu : IsConditionalBessel (c • μ.restrict (π ⁻¹' E)) π T a u) :
    IsConditionalBessel μ π T a ((π ⁻¹' E).indicator u) := by
  have hA : MeasurableSet (π ⁻¹' E) := hπ hE
  refine ⟨hu.stronglyMeasurable.indicator hA,
    masked_memLp μ (π ⁻¹' E) hA c hc hc0 hu.memLp, ?_⟩
  obtain ⟨C, hC, hbound⟩ := hu.bound
  rw [scaled_restrict_map_factor μ π hπ E hE c] at hbound
  have hκ := conditionalLaw_scaled_restrict μ π hπ E hE c
  have hb : ∀ᵐ z ∂(μ.map π).restrict E,
      SequenceBesselBound (conditionalLaw μ π z) (orbitSequence T a u) C := by
    have hb' : ∀ᵐ z ∂c • (μ.map π).restrict E,
        SequenceBesselBound (conditionalLaw μ π z) (orbitSequence T a u) C := by
      filter_upwards [hbound, hκ] with z hz hkz
      rwa [hkz] at hz
    exact hb'.filter_mono (Measure.absolutelyContinuous_smul hc0).ae_le
  have hbon := (ae_restrict_iff' hE).mp hb
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbon, conditionalLaw_ae_fibre μ π hπ] with z hz hfibre
  by_cases hzE : z ∈ E
  · apply sequenceBesselBound_congr_ae _ (hz hzE)
    intro n
    filter_upwards [hfibre] with x hx
    have hmem : π (integerIterate T (a * n) x) ∈ E :=
      (hEinv n x).mpr (hx ▸ hzE)
    change integerIterate T (a * n) x ∈ π ⁻¹' E at hmem
    simp only [orbitSequence, indicator_of_mem hmem]
  · have hzero : SequenceBesselBound (conditionalLaw μ π z) (fun _ _ => 0) C := by
      intro s d
      refine ⟨(sequenceBesselBound_zero _ s d).1, ?_⟩
      have hsum : 0 ≤ ∑ n ∈ s, (d n) ^ 2 := Finset.sum_nonneg fun n hn => sq_nonneg _
      simpa only [finiteCombination, mul_zero, Finset.sum_const_zero, zero_pow (by decide : 2 ≠ 0),
        integral_zero] using mul_nonneg hC hsum
    apply sequenceBesselBound_congr_ae _ hzero
    intro n
    filter_upwards [hfibre] with x hx
    have hmem : π (integerIterate T (a * n) x) ∉ E := by
      intro hm
      exact hzE (hx ▸ (hEinv n x).mp hm)
    change integerIterate T (a * n) x ∉ π ⁻¹' E at hmem
    simp only [orbitSequence, indicator_of_notMem hmem]

/-- The proved zero-extension operation is continuous, so a local L² limit
of conditional Bessel vectors lies in the global Bessel closure. -/
theorem besselClosure_masked_component
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ)
    (E : Set Z) (hE : MeasurableSet E)
    (hEinv : ∀ n : ℤ, ∀ x,
      π (integerIterate T (a * n) x) ∈ E ↔ π x ∈ E)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hc0 : c ≠ 0)
    [IsProbabilityMeasure (c • μ.restrict (π ⁻¹' E))]
    {f : X → ℝ} (hf : MemLp f 2 (c • μ.restrict (π ⁻¹' E)))
    (hclosure : hf.toLp f ∈ besselClosure (c • μ.restrict (π ⁻¹' E)) π T a) :
    (masked_memLp μ (π ⁻¹' E) (hπ hE) c hc hc0 hf).toLp
      ((π ⁻¹' E).indicator f) ∈ besselClosure μ π T a := by
  change hf.toLp f ∈ closure
    (besselSubmodule (c • μ.restrict (π ⁻¹' E)) π T a :
      Set (Lp ℝ 2 (c • μ.restrict (π ⁻¹' E)))) at hclosure
  change _ ∈ closure (besselSubmodule μ π T a : Set (Lp ℝ 2 μ))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let d : ℝ := c.toReal⁻¹ + 1
  have hd : 0 < d := by
    dsimp [d]
    have hnonneg : 0 ≤ c.toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
    linarith
  obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp hclosure (ε / d) (div_pos hε hd)
  obtain ⟨u, hu, huEq⟩ := hv
  let hu' := isConditionalBessel_masked_component μ π hπ T a E hE hEinv c hc hc0 hu
  refine ⟨hu'.memLp.toLp ((π ⁻¹' E).indicator u), ⟨_, hu', rfl⟩, ?_⟩
  have h := masked_toLp_dist_le μ (π ⁻¹' E) (hπ hE) c hc hc0 hf hu.memLp
  rw [huEq] at h
  have hsmall : d * dist (hf.toLp f) v < ε := by
    simpa only [mul_comm] using (lt_div_iff₀ hd).mp hdist
  exact h.trans_lt hsmall

/-- Finite invariant base components cover the base almost everywhere.
Membership in each actual normalized component closure therefore implies
membership in the original-system closure. -/
theorem besselClosure_of_finite_components
    {ι : Type*} [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ)
    (E : ι → Set Z) (hE : ∀ i, MeasurableSet (E i))
    (hpartition : ∀ᵐ z ∂μ.map π, ∃! i, z ∈ E i)
    (hEinv : ∀ i, ∀ n : ℤ, ∀ x,
      π (integerIterate T (a * n) x) ∈ E i ↔ π x ∈ E i)
    (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) (hc0 : ∀ i, c i ≠ 0)
    [∀ i, IsProbabilityMeasure (c i • μ.restrict (π ⁻¹' E i))]
    {f : X → ℝ} (hf : MemLp f 2 μ)
    (hlocal : ∀ i, MemLp f 2 (c i • μ.restrict (π ⁻¹' E i)))
    (hclosure : ∀ i, (hlocal i).toLp f ∈
      besselClosure (c i • μ.restrict (π ⁻¹' E i)) π T a) :
    hf.toLp f ∈ besselClosure μ π T a := by
  classical
  let hm (i : ι) := masked_memLp μ (π ⁻¹' E i) (hπ (hE i)) (c i) (hc i) (hc0 i) (hlocal i)
  let v (i : ι) : Lp ℝ 2 μ := (hm i).toLp ((π ⁻¹' E i).indicator f)
  have hv (i : ι) : v i ∈ besselClosure μ π T a :=
    besselClosure_masked_component μ π hπ T a (E i) (hE i) (hEinv i)
      (c i) (hc i) (hc0 i) (hlocal i) (hclosure i)
  have hsum : hf.toLp f = ∑ i, v i := by
    apply Lp.ext
    have hcoords : ∀ᵐ x ∂μ, ∀ i, v i x = (π ⁻¹' E i).indicator f x := by
      rw [ae_all_iff]
      intro i
      exact (hm i).coeFn_toLp
    filter_upwards [hf.coeFn_toLp, Lp.coeFn_fun_finsetSum Finset.univ v,
      hcoords, ae_of_ae_map hπ.aemeasurable hpartition] with x hfx hsumx hcx hpart
    rw [hfx, hsumx]
    change f x = ∑ i, v i x
    simp_rw [hcx]
    obtain ⟨i, hi, hunique⟩ := hpart
    have hi' : x ∈ π ⁻¹' E i := hi
    rw [Finset.sum_eq_single i]
    · exact (indicator_of_mem hi' f).symm
    · intro j hj hji
      apply indicator_of_notMem
      intro hx
      exact hji (hunique j hx)
    · simp
  rw [hsum]
  exact (besselClosure μ π T a).sum_mem fun i hi => hv i

end Component

end LinearPointwiseFull.BesselComponents

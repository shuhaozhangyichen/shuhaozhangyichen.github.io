module

public import LinearPointwiseFull.ConditionalBesselDynamics
public import LinearPointwiseFull.RankBessel

/-!
# L2 continuity of the kernel transfer and the conditional Bessel closure
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.ConditionalBesselDynamics
open LinearPointwiseFull.RankBessel

namespace LinearPointwiseFull.KernelBesselClosure

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]

theorem kernelAverage_product_memLp
    (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure W) [IsProbabilityMeasure η]
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (hglob : K ∘ₘ μ = μ.prod η)
    {f : X → ℝ} {g : W → ℝ}
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    {C : ℝ} (hbound : ∀ x, ‖f x‖ ≤ C) (hg : MemLp g 2 η) :
    MemLp (kernelAverage K (fun yw : X × W => f yw.1 * g yw.2)) 2 μ := by
  apply (kernelAverage_memLp_two μ K
    ((hf.comp_measurable measurable_fst).mul (hgsm.comp_measurable measurable_snd)) ?_).1
  rw [hglob]
  exact productSequence_memLp_two μ η hf hgsm hbound hg

theorem kernelAverage_product_norm_le
    (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure W) [IsProbabilityMeasure η]
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (hglob : K ∘ₘ μ = μ.prod η)
    {f : X → ℝ} {g : W → ℝ}
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C) (hg : MemLp g 2 η)
    (hq : MemLp (kernelAverage K (fun yw : X × W => f yw.1 * g yw.2)) 2 μ) :
    ‖hq.toLp (kernelAverage K (fun yw : X × W => f yw.1 * g yw.2))‖ ≤
      C * ‖hg.toLp g‖ := by
  have hfLp : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ hbound)
  have hproduct : MemLp (fun yw : X × W => f yw.1 * g yw.2) 2 (K ∘ₘ μ) := by
    rw [hglob]
    exact productSequence_memLp_two μ η hf hgsm hbound hg
  have hcontract := (kernelAverage_memLp_two μ K
    (F := fun yw : X × W => f yw.1 * g yw.2)
    ((hf.comp_measurable measurable_fst).mul (hgsm.comp_measurable measurable_snd))
    hproduct).2
  rw [hglob] at hcontract
  have hproductIntegral :
      (∫ yw : X × W, (f yw.1 * g yw.2) ^ 2 ∂μ.prod η) =
        (∫ x, (f x) ^ 2 ∂μ) * ∫ w, (g w) ^ 2 ∂η := by
    simp_rw [mul_pow]
    exact integral_prod_mul (fun x => (f x) ^ 2) (fun w => (g w) ^ 2)
  rw [hproductIntegral] at hcontract
  have hfsq (x : X) : (f x) ^ 2 ≤ C ^ 2 := by
    apply sq_le_sq.mpr
    simpa only [Real.norm_eq_abs, abs_of_nonneg hC] using hbound x
  have hfi : (∫ x, (f x) ^ 2 ∂μ) ≤ C ^ 2 := by
    simpa using integral_mono hfLp.integrable_sq (integrable_const (C ^ 2)) hfsq
  have hsquare :
      ‖hq.toLp (kernelAverage K (fun yw : X × W => f yw.1 * g yw.2))‖ ^ 2 ≤
        (C * ‖hg.toLp g‖) ^ 2 := by
    rw [norm_toLp_sq, mul_pow, norm_toLp_sq]
    exact hcontract.trans (mul_le_mul_of_nonneg_right hfi
      (integral_nonneg (fun _ => sq_nonneg _)))
  nlinarith [norm_nonneg (hq.toLp
    (kernelAverage K (fun yw : X × W => f yw.1 * g yw.2))),
    mul_nonneg hC (norm_nonneg (hg.toLp g))]

theorem kernelAverage_product_sub_ae
    (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure W) [IsProbabilityMeasure η]
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (hglob : K ∘ₘ μ = μ.prod η)
    {f : X → ℝ} {g h : W → ℝ}
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    (hhsm : StronglyMeasurable h)
    {C : ℝ} (hbound : ∀ x, ‖f x‖ ≤ C) (hg : MemLp g 2 η) (hh : MemLp h 2 η) :
    kernelAverage K (fun yw : X × W => f yw.1 * (g yw.2 - h yw.2)) =ᵐ[μ]
      kernelAverage K (fun yw : X × W => f yw.1 * g yw.2) -
        kernelAverage K (fun yw : X × W => f yw.1 * h yw.2) := by
  have hfg : MemLp (fun yw : X × W => f yw.1 * g yw.2) 2 (K ∘ₘ μ) := by
    rw [hglob]
    exact productSequence_memLp_two μ η hf hgsm hbound hg
  have hfh : MemLp (fun yw : X × W => f yw.1 * h yw.2) 2 (K ∘ₘ μ) := by
    rw [hglob]
    exact productSequence_memLp_two μ η hf hhsm hbound hh
  filter_upwards
    [Measure.ae_integrable_of_integrable_comp (hfg.integrable one_le_two),
      Measure.ae_integrable_of_integrable_comp (hfh.integrable one_le_two)]
    with x hxg hxh
  change (∫ yw, f yw.1 * (g yw.2 - h yw.2) ∂K x) =
    (∫ yw, f yw.1 * g yw.2 ∂K x) - ∫ yw, f yw.1 * h yw.2 ∂K x
  rw [← integral_sub hxg hxh]
  apply integral_congr_ae
  filter_upwards [] with yw
  ring

theorem kernelAverage_product_dist_le
    (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure W) [IsProbabilityMeasure η]
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (hglob : K ∘ₘ μ = μ.prod η)
    {f : X → ℝ} {g h : W → ℝ}
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    (hhsm : StronglyMeasurable h)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C)
    (hg : MemLp g 2 η) (hh : MemLp h 2 η)
    (hqg : MemLp (kernelAverage K (fun yw : X × W => f yw.1 * g yw.2)) 2 μ)
    (hqh : MemLp (kernelAverage K (fun yw : X × W => f yw.1 * h yw.2)) 2 μ) :
    ‖hqg.toLp (kernelAverage K (fun yw : X × W => f yw.1 * g yw.2)) -
        hqh.toLp (kernelAverage K (fun yw : X × W => f yw.1 * h yw.2))‖ ≤
      C * ‖hg.toLp g - hh.toLp h‖ := by
  have hqd := kernelAverage_product_memLp μ η K hglob hf (hgsm.sub hhsm) hbound (hg.sub hh)
  have hdiff := kernelAverage_product_sub_ae μ η K hglob hf hgsm hhsm hbound hg hh
  rw [← hqg.toLp_sub hqh, ← hg.toLp_sub hh, ← hqd.toLp_congr (hqg.sub hqh) hdiff]
  exact kernelAverage_product_norm_le μ η K hglob hf (hgsm.sub hhsm)
    hC hbound (hg.sub hh) hqd

/-- An actual L2 approximation by ordinary Bessel orbit vectors transfers to
the closed conditional Bessel subspace.  Uniformity is required over fibres
for each approximation, but the constants may depend on its index. -/
theorem kernelAverage_mem_besselClosure_of_bessel_approximation
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ) (R : W ≃ᵐ W)
    (η : Measure W) [IsProbabilityMeasure η]
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (hglob : K ∘ₘ μ = μ.prod η)
    (hfibre : ∀ᵐ z ∂μ.map π,
      K ∘ₘ (ConditionalJoinings.conditionalLaw μ π z) =
        (ConditionalJoinings.conditionalLaw μ π z).prod η)
    (hcov : ∀ n : ℤ, ∀ᵐ x ∂μ,
      K (integerIterate T (a * n) x) =
        (K x).map (Prod.map (integerIterate T (a * n)) (integerIterate R n)))
    {f : X → ℝ} {g : W → ℝ}
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C)
    (hg : MemLp g 2 η)
    (v : ℕ → W → ℝ) (hvsm : ∀ n, StronglyMeasurable (v n))
    (hv : ∀ n, MemLp (v n) 2 η)
    (hbessel : ∀ n, ∃ D : ℝ, 0 ≤ D ∧
      SequenceBesselBound η (orbitSequence R 1 (v n)) D)
    (hlimit : Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hg.toLp g))) :
    (kernelAverage_product_memLp μ η K hglob hf hgsm hbound hg).toLp
        (kernelAverage K (fun yw : X × W => f yw.1 * g yw.2)) ∈
      besselClosure μ π T a := by
  choose D hD hV using hbessel
  have hqv (n : ℕ) : IsConditionalBessel μ π T a
      (kernelAverage K (fun yw : X × W => f yw.1 * v n yw.2)) :=
    isConditionalBessel_kernelAverage μ π hπ T a R η K hglob hfibre
      hf (hvsm n) hC (hD n) hbound (hV n) hcov
  let qn : ℕ → Lp ℝ 2 μ := fun n => (hqv n).memLp.toLp
    (kernelAverage K (fun yw : X × W => f yw.1 * v n yw.2))
  let q : Lp ℝ 2 μ := (kernelAverage_product_memLp μ η K hglob hf hgsm hbound hg).toLp
    (kernelAverage K (fun yw : X × W => f yw.1 * g yw.2))
  have hnorm : Tendsto (fun n => ‖(hv n).toLp (v n) - hg.toLp g‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hlimit
  have hqnorm : Tendsto (fun n => ‖qn n - q‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => kernelAverage_product_dist_le μ η K hglob hf (hvsm n) hgsm
        hC hbound (hv n) hg (hqv n).memLp
        (kernelAverage_product_memLp μ η K hglob hf hgsm hbound hg))
    simpa only [mul_zero] using hnorm.const_mul C
  have hqconv : Tendsto qn atTop (𝓝 q) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hqnorm
  exact (isClosed_besselClosure μ π T a).mem_of_tendsto hqconv
    (Eventually.of_forall (fun n => (hqv n).mem_closure μ π T a))

end LinearPointwiseFull.KernelBesselClosure

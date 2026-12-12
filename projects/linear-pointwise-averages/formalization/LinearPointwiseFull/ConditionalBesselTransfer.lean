module

public import LinearPointwiseFull.ConditionalBessel
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

@[expose] public section

/-!
# Moving coefficients and conditional Bessel transfer

Every average below is integration against an actual Markov kernel. The
product reconstruction hypotheses are equalities of actual measures. The
Bessel-transfer conclusion is proved by quadratic Jensen, Fubini, and the
ordinary Bessel inequality with coefficients fixed after the first product
coordinate has been fixed.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal ProbabilityTheory
open LinearPointwiseFull.ConditionalBessel

namespace LinearPointwiseFull.ConditionalBesselTransfer

variable {A B W : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace W]

/-- Integration against the given kernel, as a function of its source point. -/
noncomputable def kernelAverage (K : Kernel A B) (F : B → ℝ) : A → ℝ :=
  fun x => ∫ y, F y ∂K x

theorem stronglyMeasurable_kernelAverage (K : Kernel A B) {F : B → ℝ}
    (hF : StronglyMeasurable F) : StronglyMeasurable (kernelAverage K F) :=
  hF.integral_kernel

theorem integral_comp_kernel (ρ : Measure A) (K : Kernel A B) {F : B → ℝ}
    (hF : Integrable F (K ∘ₘ ρ)) :
    (∫ y, F y ∂K ∘ₘ ρ) = ∫ x, kernelAverage K F x ∂ρ := by
  rw [Measure.comp_eq_comp_const_apply] at hF ⊢
  simpa only [Kernel.const_apply, kernelAverage] using Kernel.integral_comp hF

/-- Actual Markov-kernel integration is an L² contraction. -/
theorem kernelAverage_memLp_two (ρ : Measure A) [IsProbabilityMeasure ρ]
    (K : Kernel A B) [IsMarkovKernel K] {F : B → ℝ}
    (hFsm : StronglyMeasurable F) (hF : MemLp F 2 (K ∘ₘ ρ)) :
    MemLp (kernelAverage K F) 2 ρ ∧
      (∫ x, (kernelAverage K F x) ^ 2 ∂ρ) ≤ ∫ y, (F y) ^ 2 ∂K ∘ₘ ρ := by
  have hlocal := Measure.ae_integrable_of_integrable_comp hF.integrable_sq
  have hj : ∀ᵐ x ∂ρ,
      (kernelAverage K F x) ^ 2 ≤ kernelAverage K (fun y => (F y) ^ 2) x := by
    filter_upwards [hlocal] with x hx
    exact sq_integral_le_integral_sq (K x)
      ((memLp_two_iff_integrable_sq hFsm.aestronglyMeasurable).mpr hx)
  have hnorm : (fun y => ‖(F y) ^ 2‖) = (fun y => (F y) ^ 2) := by
    funext y
    exact Real.norm_of_nonneg (sq_nonneg _)
  have hmajor : Integrable (kernelAverage K (fun y => (F y) ^ 2)) ρ := by
    change Integrable (fun x => ∫ y, (F y) ^ 2 ∂K x) ρ
    have h := Measure.integrable_integral_norm_of_integrable_comp hF.integrable_sq
    simpa only [hnorm] using h
  have hqsm := stronglyMeasurable_kernelAverage K hFsm
  have hqSq : Integrable (fun x => (kernelAverage K F x) ^ 2) ρ := by
    apply hmajor.mono' (hqsm.pow 2).aestronglyMeasurable
    filter_upwards [hj] with x hx
    change ‖(kernelAverage K F x) ^ 2‖ ≤ _
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq hqsm.aestronglyMeasurable).mpr hqSq, ?_⟩
  calc
    (∫ x, (kernelAverage K F x) ^ 2 ∂ρ) ≤
        ∫ x, kernelAverage K (fun y => (F y) ^ 2) x ∂ρ := integral_mono_ae hqSq hmajor hj
    _ = ∫ y, (F y) ^ 2 ∂K ∘ₘ ρ := (integral_comp_kernel ρ K hF.integrable_sq).symm

/-- Kernel integration preserves an actual Bessel inequality. Finite-sum
interchange is justified using integrability, on a common set for all integers. -/
theorem sequenceBesselBound_kernelAverage (ρ : Measure A) [IsProbabilityMeasure ρ]
    (K : Kernel A B) [IsMarkovKernel K] {F : ℤ → B → ℝ} {C : ℝ}
    (hFsm : ∀ n, StronglyMeasurable (F n))
    (hF : SequenceBesselBound (K ∘ₘ ρ) F C) :
    SequenceBesselBound ρ (fun n => kernelAverage K (F n)) C := by
  have hlocal : ∀ᵐ x ∂ρ, ∀ n : ℤ, Integrable (F n) (K x) := by
    rw [ae_all_iff]
    intro n
    exact Measure.ae_integrable_of_integrable_comp ((hF.memLp n).integrable one_le_two)
  intro s c
  have hsm : StronglyMeasurable (finiteCombination F s c) := by
    unfold finiteCombination
    apply Finset.stronglyMeasurable_fun_sum
    intro n hn
    exact stronglyMeasurable_const.mul (hFsm n)
  have hcontract := kernelAverage_memLp_two ρ K hsm (hF s c).1
  have hsum : finiteCombination (fun n => kernelAverage K (F n)) s c =ᵐ[ρ]
      kernelAverage K (finiteCombination F s c) := by
    filter_upwards [hlocal] with x hx
    change (∑ n ∈ s, c n * ∫ y, F n y ∂K x) = ∫ y, ∑ n ∈ s, c n * F n y ∂K x
    rw [integral_finsetSum s (fun n _ => (hx n).const_mul (c n))]
    simp_rw [integral_const_mul]
  refine ⟨(memLp_congr_ae hsum).mpr hcontract.1, ?_⟩
  calc
    (∫ x, (finiteCombination (fun n => kernelAverage K (F n)) s c x) ^ 2 ∂ρ) =
        ∫ x, (kernelAverage K (finiteCombination F s c) x) ^ 2 ∂ρ :=
      integral_congr_ae (hsum.mono fun x hx => congrArg (fun t : ℝ => t ^ 2) hx)
    _ ≤ ∫ y, (finiteCombination F s c y) ^ 2 ∂K ∘ₘ ρ := hcontract.2
    _ ≤ C * ∑ n ∈ s, (c n) ^ 2 := (hF s c).2

/-- The first coordinate supplies a moving multiplier, the second the Bessel sequence. -/
def productSequence (f : ℤ → B → ℝ) (V : ℤ → W → ℝ) : ℤ → B × W → ℝ :=
  fun n bw => f n bw.1 * V n bw.2

theorem productSequence_memLp_two (σ : Measure B) (η : Measure W)
    [IsProbabilityMeasure σ] [IsProbabilityMeasure η]
    {f : B → ℝ} {v : W → ℝ} (hf : StronglyMeasurable f) (hv : StronglyMeasurable v)
    {M : ℝ} (hbound : ∀ y, ‖f y‖ ≤ M) (hvLp : MemLp v 2 η) :
    MemLp (fun bw : B × W => f bw.1 * v bw.2) 2 (σ.prod η) := by
  have hfLp : MemLp f 2 σ :=
    (memLp_top_of_bound hf.aestronglyMeasurable M (ae_of_all _ hbound)).mono_exponent le_top
  have hsm := (hf.comp_measurable measurable_fst).mul (hv.comp_measurable measurable_snd)
  apply (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr
  change Integrable (fun bw : B × W => (f bw.1 * v bw.2) ^ 2) (σ.prod η)
  simpa only [mul_pow] using hfLp.integrable_sq.mul_prod hvLp.integrable_sq

/-- The moving-coefficient argument on the actual product measure. In the
inner integral the first coordinate is fixed, so `c n * f n y` is a legal
scalar coefficient family in the given Bessel inequality. -/
theorem productSequence_besselBound (σ : Measure B) (η : Measure W)
    [IsProbabilityMeasure σ] [IsProbabilityMeasure η]
    {f : ℤ → B → ℝ} {V : ℤ → W → ℝ}
    (hf : ∀ n, StronglyMeasurable (f n)) (hVsm : ∀ n, StronglyMeasurable (V n))
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hbound : ∀ n y, ‖f n y‖ ≤ M)
    (hV : SequenceBesselBound η V C) :
    SequenceBesselBound (σ.prod η) (productSequence f V) (C * M ^ 2) := by
  intro s c
  have hmem : MemLp (finiteCombination (productSequence f V) s c) 2 (σ.prod η) := by
    apply memLp_finsetSum s
    intro n hn
    exact (productSequence_memLp_two σ η (hf n) (hVsm n) (hbound n) (hV.memLp n)).const_mul (c n)
  refine ⟨hmem, ?_⟩
  rw [integral_prod _ hmem.integrable_sq]
  have hinner (y : B) :
      (∫ w, (finiteCombination (productSequence f V) s c (y, w)) ^ 2 ∂η) ≤
        (C * M ^ 2) * ∑ n ∈ s, (c n) ^ 2 := by
    have heq : (fun w => finiteCombination (productSequence f V) s c (y, w)) =
        finiteCombination V s (fun n => c n * f n y) := by
      funext w
      unfold finiteCombination productSequence
      apply Finset.sum_congr rfl
      intro n hn
      ring
    have hb := (hV s (fun n => c n * f n y)).2
    have hsq (n : ℤ) : (f n y) ^ 2 ≤ M ^ 2 := by
      apply sq_le_sq.mpr
      simpa only [Real.norm_eq_abs, abs_of_nonneg hM] using hbound n y
    have hcoeff : (∑ n ∈ s, (c n * f n y) ^ 2) ≤ M ^ 2 * ∑ n ∈ s, (c n) ^ 2 := by
      calc
        (∑ n ∈ s, (c n * f n y) ^ 2) ≤ ∑ n ∈ s, (c n) ^ 2 * M ^ 2 := by
          apply Finset.sum_le_sum
          intro n hn
          simpa only [mul_pow] using mul_le_mul_of_nonneg_left (hsq n) (sq_nonneg (c n))
        _ = M ^ 2 * ∑ n ∈ s, (c n) ^ 2 := by rw [← Finset.sum_mul]; ring
    have hh := hb.trans (mul_le_mul_of_nonneg_left hcoeff hC)
    have hinteq := congrArg (fun F : W → ℝ => ∫ w, (F w) ^ 2 ∂η) heq
    rw [hinteq]
    simpa only [mul_assoc] using hh
  have hi := integral_mono_ae hmem.integrable_sq.integral_prod_left
    (integrable_const ((C * M ^ 2) * ∑ n ∈ s, (c n) ^ 2)) (ae_of_all σ hinner)
  simpa using hi

/-- The requested Markov-kernel moving-coefficient transfer, with explicit
product reconstruction and without any assumed transfer conclusion. -/
theorem movingCoefficients_besselBound (ρ : Measure A) (σ : Measure B) (η : Measure W)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] [IsProbabilityMeasure η]
    (K : Kernel A (B × W)) [IsMarkovKernel K] (hK : K ∘ₘ ρ = σ.prod η)
    {f : ℤ → B → ℝ} {V : ℤ → W → ℝ}
    (hf : ∀ n, StronglyMeasurable (f n)) (hVsm : ∀ n, StronglyMeasurable (V n))
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hbound : ∀ n y, ‖f n y‖ ≤ M)
    (hV : SequenceBesselBound η V C) :
    SequenceBesselBound ρ (fun n => kernelAverage K (productSequence f V n)) (C * M ^ 2) := by
  apply sequenceBesselBound_kernelAverage ρ K
    (fun n => (hf n |>.comp_measurable measurable_fst).mul
      (hVsm n |>.comp_measurable measurable_snd))
  rw [hK]
  exact productSequence_besselBound σ η hf hVsm hM hC hbound hV

end LinearPointwiseFull.ConditionalBesselTransfer

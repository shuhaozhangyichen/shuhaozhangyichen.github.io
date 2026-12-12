module

public import LinearPointwiseFull.FlowMean
public import LinearPointwiseFull.ConditionalCorrelation

@[expose] public section

/-!
# Relative correlation decay removes invariant conditional means

The invariant conditional expectation is the actual one from `FlowMean`.
Its vanishing is proved by identifying its squared norm with the limiting
Cesaro self-correlation. No invariant-function conclusion is postulated.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace LinearPointwiseFull.InvariantVanishing

open FlowMean ConditionalCorrelation SelectedExtension MixingCorrelationAverage

theorem condExp_invariant_eq_zero_of_correlation_cesaro
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (R : X → X)
    (hR : MeasurePreserving R μ μ) (g : X → ℝ) (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hgb : ∀ x, |g x| ≤ C)
    (hmix : Tendsto (fun H => (∑ n ∈ Finset.range H,
      ∫ x, g x * g (R^[n] x) ∂μ) / (H : ℝ)) atTop (𝓝 0)) :
    μ[g | invariantSigma R μ] =ᵐ[μ] 0 := by
  let G : X → ℝ := μ[g | invariantSigma R μ]
  have hlim := ae_birkhoffAverage_tendsto_condExp μ R hR g hg hC hgb
  have hGb : ∀ᵐ x ∂μ, |G x| ≤ C := by
    filter_upwards [hlim] with x hx
    exact le_of_tendsto hx.abs
      (Filter.Eventually.of_forall (fun n => abs_birkhoffAverage_le R g hC hgb n x))
  have hGm : StronglyMeasurable G :=
    stronglyMeasurable_condExp.mono (invariantSigma_le R μ)
  have hgi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hgb x))
  have hgGi : Integrable (g * G) μ :=
    Integrable.of_bound (hg.stronglyMeasurable.mul hGm).aestronglyMeasurable (C * C) (by
      filter_upwards [hGb] with x hx
      simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul] using
        mul_le_mul (hgb x) hx (abs_nonneg _) hC)
  have hGGi : Integrable (fun x => (G x) ^ 2) μ :=
    Integrable.of_bound (hGm.pow 2).aestronglyMeasurable (C * C) (by
      filter_upwards [hGb] with x hx
      simpa only [Real.norm_eq_abs, pow_two, abs_mul] using
        mul_le_mul hx hx (abs_nonneg _) hC)
  have hlimInt : Tendsto (fun H => ∫ x, g x * birkhoffAverage ℝ R g H x ∂μ) atTop
      (𝓝 (∫ x, g x * G x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C * C)
      (fun H => (hg.mul (measurable_birkhoffAverage R hR.measurable g hg H)).aestronglyMeasurable)
      (integrable_const (C * C)) ?_ ?_
    · intro H
      exact Filter.Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul] using
          mul_le_mul (hgb x) (abs_birkhoffAverage_le R g hC hgb H x) (abs_nonneg _) hC)
    · filter_upwards [hlim] with x hx
      exact tendsto_const_nhds.mul hx
  have heq (H : ℕ) : (∫ x, g x * birkhoffAverage ℝ R g H x ∂μ) =
      (∑ n ∈ Finset.range H, ∫ x, g x * g (R^[n] x) ∂μ) / (H : ℝ) := by
    have hi (n : ℕ) : Integrable (fun x => g x * g (R^[n] x)) μ :=
      Integrable.of_bound ((hg.mul (hg.comp (hR.measurable.iterate n))).aestronglyMeasurable)
        (C * C) (Filter.Eventually.of_forall (fun x => by
          simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul] using
            mul_le_mul (hgb x) (hgb _) (abs_nonneg _) hC))
    have hfun : (fun x => g x * birkhoffAverage ℝ R g H x) =
        fun x => (H : ℝ)⁻¹ * ∑ n ∈ Finset.range H, g x * g (R^[n] x) := by
      funext x
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hfun, integral_const_mul, integral_finsetSum (Finset.range H) (fun n _ => hi n)]
    ring
  simp_rw [heq] at hlimInt
  have hgGzero : (∫ x, g x * G x ∂μ) = 0 := tendsto_nhds_unique hlimInt hmix
  have hpull : μ[g * G | invariantSigma R μ] =ᵐ[μ] G * G :=
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hgGi hgi
  have hGGzero : (∫ x, (G x) ^ 2 ∂μ) = 0 := by
    calc
      _ = ∫ x, μ[g * G | invariantSigma R μ] x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hpull] with x hx
        simpa only [Pi.mul_apply, pow_two] using hx.symm
      _ = ∫ x, g x * G x ∂μ := integral_condExp (invariantSigma_le R μ)
      _ = 0 := hgGzero
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => sq_nonneg (G x))) hGGi).mp hGGzero
  filter_upwards [hzero] with x hx
  change G x = 0
  exact sq_eq_zero_iff.mp hx


/-- A finite Cesaro average is controlled by any pointwise square majorant. -/
theorem abs_cesaro_le_sqrt_square_majorant
    (u v : ℕ → ℝ) (hsq : ∀ n, (u n) ^ 2 ≤ v n) (H : ℕ) :
    |(∑ n ∈ Finset.range H, u n) / (H : ℝ)| ≤
      Real.sqrt ((∑ n ∈ Finset.range H, v n) / (H : ℝ)) := by
  by_cases hH : H = 0
  · subst H
    simp
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH)
  have hcs : (∑ n ∈ Finset.range H, u n) ^ 2 ≤
      (∑ n ∈ Finset.range H, (u n) ^ 2) * (H : ℝ) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range H) u (fun _ => (1 : ℝ))
  have hs : (∑ n ∈ Finset.range H, (u n) ^ 2) ≤ ∑ n ∈ Finset.range H, v n :=
    Finset.sum_le_sum (fun n _ => hsq n)
  have hbound : ((∑ n ∈ Finset.range H, u n) / (H : ℝ)) ^ 2 ≤
      (∑ n ∈ Finset.range H, v n) / (H : ℝ) := by
    rw [div_pow]
    apply (div_le_div_of_nonneg_right
      (hcs.trans (mul_le_mul_of_nonneg_right hs hHpos.le)) (sq_nonneg (H : ℝ))).trans_eq
    field_simp
  have hnonneg : 0 ≤ (∑ n ∈ Finset.range H, v n) / (H : ℝ) := by
    apply div_nonneg _ hHpos.le
    exact Finset.sum_nonneg (fun n _ => (sq_nonneg (u n)).trans (hsq n))
  have hr := Real.sq_sqrt hnonneg
  have hrpos := Real.sqrt_nonneg ((∑ n ∈ Finset.range H, v n) / (H : ℝ))
  have hu := sq_abs ((∑ n ∈ Finset.range H, u n) / (H : ℝ))
  nlinarith

theorem tendsto_cesaro_zero_of_square_majorant
    (u v : ℕ → ℝ) (hsq : ∀ n, (u n) ^ 2 ≤ v n)
    (hv : Tendsto (fun H => (∑ n ∈ Finset.range H, v (n + 1)) / (H : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun H => (∑ n ∈ Finset.range H, u n) / (H : ℝ)) atTop (𝓝 0) := by
  have hv0 := tendsto_cesaro_zero_of_succ
    (fun n => (sq_nonneg (u n)).trans (hsq n)) hv
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hv0
  rw [Real.sqrt_zero] at hsqrt
  have hneg : Tendsto (fun H => -Real.sqrt ((∑ n ∈ Finset.range H, v n) / (H : ℝ)))
      atTop (𝓝 0) := by simpa only [neg_zero, Function.comp_def] using hsqrt.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hsqrt
    (fun H => (abs_le.mp (abs_cesaro_le_sqrt_square_majorant u v hsq H)).1)
    (fun H => (abs_le.mp (abs_cesaro_le_sqrt_square_majorant u v hsq H)).2)

/-- The unconditional self-correlation is bounded by the actual conditional
correlation energy, by disintegration and Cauchy--Schwarz on the base. -/
theorem integral_correlation_sq_le
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (g : X → ℝ) (hg : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1) (k : ℤ) :
    (∫ x, g x * g (integerIterate T k x) ∂μ) ^ 2 ≤ correlationSquare μ π T g k := by
  have hq : StronglyMeasurable (fun x => g (integerIterate T k x) * g x) :=
    (hg.stronglyMeasurable.comp_measurable (ConditionalBessel.measurable_integerIterate T k)).mul hg.stronglyMeasurable
  have hqb : ∀ x, ‖g (integerIterate T k x) * g x‖ ≤ 1 := fun x => by
    rw [norm_mul]
    exact (mul_le_mul (hgb _) (hgb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hqi : Integrable (fun x => g (integerIterate T k x) * g x) μ :=
    Integrable.of_bound hq.aestronglyMeasurable 1 (Filter.Eventually.of_forall hqb)
  have heq : (∫ x, g x * g (integerIterate T k x) ∂μ) =
      ∫ z, correlation μ π T g k z ∂μ.map π := by
    have h := weighted_factorAverage μ π hπ hq hqi
      (A := fun _ => (1 : ℝ)) stronglyMeasurable_const (by simpa only [one_mul] using hqi)
    simpa only [correlation, one_mul, mul_one, mul_comm] using h
  have habs : |∫ x, g x * g (integerIterate T k x) ∂μ| ≤ correlationL1 μ π T g k := by
    rw [heq]
    simpa only [Real.norm_eq_abs, correlationL1] using
      norm_integral_le_integral_norm (correlation μ π T g k)
  have hcs := correlationL1_sq_le μ π T hg.stronglyMeasurable hgb k
  have hnonneg := correlationL1_nonneg μ π T g k
  have hsquare := mul_le_mul habs habs (abs_nonneg _) hnonneg
  have hsquare' : (∫ x, g x * g (integerIterate T k x) ∂μ) ^ 2 ≤
      correlationL1 μ π T g k ^ 2 := by
    simpa only [← pow_two, sq_abs] using hsquare
  exact hsquare'.trans hcs

/-- The relative mixing energy used elsewhere in the formalization forces
all invariant conditional means along the specified nonzero power to vanish.
The statement also remains true for any power for which its energy premise
happens to hold. -/
theorem condExp_integerIterate_eq_zero_of_relative_correlation
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (g : X → ℝ) (hg : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1) (k : ℤ)
    (hmix : Tendsto (fun H => (∑ n ∈ Finset.range H,
      correlationSquare μ π T g (k * (n + 1 : ℕ))) / (H : ℝ)) atTop (𝓝 0)) :
    μ[g | invariantSigma (integerIterate T k) μ] =ᵐ[μ] 0 := by
  apply condExp_invariant_eq_zero_of_correlation_cesaro μ (integerIterate T k)
    (measurePreserving_integerIterate T hT k) g hg zero_le_one
    (fun x => by simpa only [Real.norm_eq_abs] using hgb x)
  simp_rw [iterate_integerIterate]
  exact tendsto_cesaro_zero_of_square_majorant
    (fun n => ∫ x, g x * g (integerIterate T (k * (n : ℤ)) x) ∂μ)
    (fun n => correlationSquare μ π T g (k * (n : ℤ)))
    (fun n => integral_correlation_sq_le μ π hπ T g hg hgb _) hmix

end LinearPointwiseFull.InvariantVanishing

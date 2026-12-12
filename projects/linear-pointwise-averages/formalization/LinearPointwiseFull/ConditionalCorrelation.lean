module

public import LinearPointwiseFull.ConditionalBesselTransfer
public import LinearPointwiseFull.SelectedExtension
public import LinearPointwiseFull.MixingCorrelationAverage

@[expose] public section

/-!
# Actual conditional correlation estimates

This module supplies the L¹ kernel contraction and the final Cesaro step in
the repeated-observation argument. All conditional means are the canonical
conditional measures already constructed in `ConditionalJoinings`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace LinearPointwiseFull.ConditionalCorrelation

open ConditionalBessel ConditionalBesselTransfer SelectedExtension
open MixingCorrelationAverage

section KernelContraction

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Integration against a Markov kernel is an actual L¹ contraction. -/
theorem kernelAverage_integrable_norm_le
    (μ : Measure X) (K : Kernel X Y) [IsMarkovKernel K]
    {F : Y → ℝ} (hFsm : StronglyMeasurable F) (hF : Integrable F (K ∘ₘ μ)) :
    Integrable (kernelAverage K F) μ ∧
      (∫ x, ‖kernelAverage K F x‖ ∂μ) ≤ ∫ y, ‖F y‖ ∂K ∘ₘ μ := by
  have hmajor : Integrable (kernelAverage K (fun y => ‖F y‖)) μ :=
    Measure.integrable_integral_norm_of_integrable_comp hF
  have hmean : Integrable (kernelAverage K F) μ := by
    apply hmajor.mono' (stronglyMeasurable_kernelAverage K hFsm).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => norm_integral_le_integral_norm F
  refine ⟨hmean, ?_⟩
  calc
    _ ≤ ∫ x, kernelAverage K (fun y => ‖F y‖) x ∂μ :=
      integral_mono hmean.norm hmajor fun x => norm_integral_le_integral_norm F
    _ = _ := (integral_comp_kernel μ K hF.norm).symm

/-- A bounded multiplier in the initial coordinate costs no extra L¹
factor. This is applied after all surviving factors have been normalized. -/
theorem abs_integral_test_kernelAverage_le
    (μ : Measure X) (K : Kernel X Y) [IsMarkovKernel K]
    {F : Y → ℝ} (hFsm : StronglyMeasurable F) (hF : Integrable F (K ∘ₘ μ))
    {A : X → ℝ} (hA : StronglyMeasurable A) (hAb : ∀ x, ‖A x‖ ≤ 1) :
    |∫ x, A x * kernelAverage K F x ∂μ| ≤ ∫ y, ‖F y‖ ∂K ∘ₘ μ := by
  obtain ⟨hmean, hbound⟩ := kernelAverage_integrable_norm_le μ K hFsm hF
  have hprod : Integrable (fun x => A x * kernelAverage K F x) μ :=
    hmean.bdd_mul hA.aestronglyMeasurable (Filter.Eventually.of_forall hAb)
  calc
    _ ≤ ∫ x, ‖A x * kernelAverage K F x‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x => A x * kernelAverage K F x)
    _ ≤ ∫ x, ‖kernelAverage K F x‖ ∂μ := by
      apply integral_mono hprod.norm hmean.norm
      intro x
      change ‖A x * kernelAverage K F x‖ ≤ ‖kernelAverage K F x‖
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hAb x) (norm_nonneg _)
    _ ≤ _ := hbound

end KernelContraction

section Correlation

variable {Y P : Type*} [MeasurableSpace Y] [MeasurableSpace P]
  [StandardBorelSpace Y] [Nonempty Y]

noncomputable def correlation (η : Measure Y) [IsFiniteMeasure η]
    (π : Y → P) (R : Y ≃ᵐ Y) (G : Y → ℝ) (k : ℤ) : P → ℝ :=
  factorAverage η π (fun y => G (integerIterate R k y) * G y)

noncomputable def correlationL1 (η : Measure Y) [IsFiniteMeasure η]
    (π : Y → P) (R : Y ≃ᵐ Y) (G : Y → ℝ) (k : ℤ) : ℝ :=
  ∫ p, ‖correlation η π R G k p‖ ∂η.map π

noncomputable def correlationSquare (η : Measure Y) [IsFiniteMeasure η]
    (π : Y → P) (R : Y ≃ᵐ Y) (G : Y → ℝ) (k : ℤ) : ℝ :=
  ∫ p, (correlation η π R G k p) ^ 2 ∂η.map π

theorem stronglyMeasurable_correlation
    (η : Measure Y) [IsFiniteMeasure η] (π : Y → P)
    (R : Y ≃ᵐ Y) {G : Y → ℝ} (hG : StronglyMeasurable G) (k : ℤ) :
    StronglyMeasurable (correlation η π R G k) :=
  stronglyMeasurable_factorAverage η π
    ((hG.comp_measurable (measurable_integerIterate R k)).mul hG)

theorem norm_correlation_le_one
    (η : Measure Y) [IsFiniteMeasure η] (π : Y → P)
    (R : Y ≃ᵐ Y) {G : Y → ℝ} (hG : ∀ y, ‖G y‖ ≤ 1) (k : ℤ) (p : P) :
    ‖correlation η π R G k p‖ ≤ 1 := by
  apply norm_factorAverage_le η π (C := 1) _ p
  intro y
  rw [norm_mul]
  exact (mul_le_mul (hG _) (hG _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)

theorem correlationL1_nonneg
    (η : Measure Y) [IsFiniteMeasure η] (π : Y → P)
    (R : Y ≃ᵐ Y) (G : Y → ℝ) (k : ℤ) :
    0 ≤ correlationL1 η π R G k := integral_nonneg fun p => norm_nonneg _

/-- The L¹ correlation squared is bounded by the actual conditional L²
correlation energy on the probability base. -/
theorem correlationL1_sq_le
    (η : Measure Y) [IsProbabilityMeasure η] (π : Y → P)
    (R : Y ≃ᵐ Y) {G : Y → ℝ} (hG : StronglyMeasurable G)
    (hGb : ∀ y, ‖G y‖ ≤ 1) (k : ℤ) :
    (correlationL1 η π R G k) ^ 2 ≤ correlationSquare η π R G k := by
  have hLp : MemLp (correlation η π R G k) 2 (η.map π) :=
    MemLp.of_bound (stronglyMeasurable_correlation η π R hG k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (norm_correlation_le_one η π R hGb k))
  simpa only [correlationL1, correlationSquare, Real.norm_eq_abs, sq_abs] using
    sq_integral_le_integral_sq (η.map π) hLp.norm

/-- Invariance moves both times back by l. This equality is obtained from
the actual equivariance of disintegration and invariance of the base measure. -/
theorem integral_norm_doubleCorrelation_eq_lag
    (η : Measure Y) [IsProbabilityMeasure η] (π : Y → P) (hπ : Measurable π)
    (R : Y ≃ᵐ Y) (S : P ≃ᵐ P) (hR : MeasurePreserving R η η)
    (hfactor : Function.Semiconj π R S)
    {G : Y → ℝ} (hG : StronglyMeasurable G) (k l : ℤ) :
    (∫ p, ‖factorAverage η π
      (fun y => G (integerIterate R k y) * G (integerIterate R l y)) p‖ ∂η.map π) =
      correlationL1 η π R G (k - l) := by
  let Rl := integerMeasurableEquiv R l
  let Sl := integerMeasurableEquiv S l
  have hRl : MeasurePreserving Rl η η := by
    simpa only [Rl, coe_integerMeasurableEquiv] using measurePreserving_integerIterate R hR l
  have hS := ConditionalJoinings.factor_measurePreserving η π hπ R S hR
    (Filter.Eventually.of_forall hfactor)
  have hSl : MeasurePreserving Sl (η.map π) (η.map π) := by
    simpa only [Sl, coe_integerMeasurableEquiv] using measurePreserving_integerIterate S hS l
  have hFl : ((fun y => G (integerIterate R (k - l) y) * G y) ∘ Rl) =
      (fun y => G (integerIterate R k y) * G (integerIterate R l y)) := by
    funext y
    simp only [Function.comp_apply, Rl, coe_integerMeasurableEquiv]
    rw [← integerIterate_add, sub_add_cancel]
  have hfl : ∀ᵐ y ∂η, π (Rl y) = Sl (π y) := by
    apply Filter.Eventually.of_forall
    intro y
    simpa only [Rl, Sl, coe_integerMeasurableEquiv] using
      factor_semiconj_integer π R S hfactor l y
  have hc := factorAverage_comp η π hπ Rl Sl hRl
    hfl (Q := fun y => G (integerIterate R (k - l) y) * G y)
    ((hG.comp_measurable (measurable_integerIterate R (k - l))).mul hG)
  rw [hFl] at hc
  calc
    _ = ∫ p, ‖correlation η π R G (k - l) (Sl p)‖ ∂η.map π := by
      apply integral_congr_ae
      filter_upwards [hc] with p hp
      exact congrArg norm hp
    _ = _ := hSl.integral_comp' (fun p => ‖correlation η π R G (k - l) p‖)

theorem correlationL1_neg
    (η : Measure Y) [IsProbabilityMeasure η] (π : Y → P) (hπ : Measurable π)
    (R : Y ≃ᵐ Y) (S : P ≃ᵐ P) (hR : MeasurePreserving R η η)
    (hfactor : Function.Semiconj π R S)
    {G : Y → ℝ} (hG : StronglyMeasurable G) (k : ℤ) :
    correlationL1 η π R G (-k) = correlationL1 η π R G k := by
  have h := integral_norm_doubleCorrelation_eq_lag η π hπ R S hR hfactor hG 0 k
  simpa only [correlationL1, correlation, integerIterate_zero, zero_sub, mul_comm] using h.symm

theorem correlationL1_sub_eq_dist
    (η : Measure Y) [IsProbabilityMeasure η] (π : Y → P) (hπ : Measurable π)
    (R : Y ≃ᵐ Y) (S : P ≃ᵐ P) (hR : MeasurePreserving R η η)
    (hfactor : Function.Semiconj π R S)
    {G : Y → ℝ} (hG : StronglyMeasurable G) (c : ℤ) (i j : ℕ) :
    correlationL1 η π R G (c * ((i : ℤ) - (j : ℤ))) =
      correlationL1 η π R G (c * (Nat.dist i j : ℕ)) := by
  by_cases hji : j ≤ i
  · rw [Nat.dist_eq_sub_of_le_right hji, Nat.cast_sub hji]
  · have hij : i ≤ j := le_of_not_ge hji
    have hd : (i : ℤ) - (j : ℤ) = -((Nat.dist i j : ℕ) : ℤ) := by
      rw [Nat.dist_eq_sub_of_le hij, Nat.cast_sub hij]
      ring
    rw [hd, mul_neg]
    exact correlationL1_neg η π hπ R S hR hfactor hG _

theorem integral_norm_pairCorrelation_eq_dist
    (η : Measure Y) [IsProbabilityMeasure η] (π : Y → P) (hπ : Measurable π)
    (R : Y ≃ᵐ Y) (S : P ≃ᵐ P) (hR : MeasurePreserving R η η)
    (hfactor : Function.Semiconj π R S)
    {G : Y → ℝ} (hG : StronglyMeasurable G) (c : ℤ) (i j : ℕ) :
    (∫ p, ‖factorAverage η π
      (fun y => G (integerIterate R (c * i) y) * G (integerIterate R (c * j) y)) p‖
        ∂η.map π) = correlationL1 η π R G (c * (Nat.dist i j : ℕ)) := by
  rw [integral_norm_doubleCorrelation_eq_lag η π hπ R S hR hfactor hG]
  rw [← mul_sub]
  exact correlationL1_sub_eq_dist η π hπ R S hR hfactor hG c i j

/-- The conditional mixing energy controls the complete finite double sum
of L¹ correlations, without a uniform pointwise rate on the base. -/
theorem tendsto_double_correlationL1_zero
    (η : Measure Y) [IsProbabilityMeasure η] (π : Y → P)
    (R : Y ≃ᵐ Y) {G : Y → ℝ} (hG : StronglyMeasurable G)
    (hGb : ∀ y, ‖G y‖ ≤ 1) (c : ℤ)
    (hmix : Tendsto (fun H =>
      (∑ v ∈ Finset.range H, correlationSquare η π R G (c * (v + 1 : ℕ))) / (H : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun H => (∑ i : Fin H, ∑ j : Fin H,
      correlationL1 η π R G (c * (Nat.dist i j : ℕ))) / (H : ℝ) ^ 2)
      atTop (𝓝 0) := by
  apply tendsto_average_dist_pairs_zero
    (a := fun v => correlationL1 η π R G (c * (v : ℤ)))
    (fun v => correlationL1_nonneg η π R G _)
  apply squeeze_zero
    (g := fun H => (∑ v ∈ Finset.range H,
      correlationSquare η π R G (c * (v + 1 : ℕ))) / (H : ℝ))
    (fun H : ℕ => by positivity)
  · intro H
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg H)
    apply Finset.sum_le_sum
    intro v hv
    exact correlationL1_sq_le η π R hG hGb _
  · exact hmix

theorem tendsto_double_conditionalMean_zero
    (η : Measure Y) [IsProbabilityMeasure η] (π : Y → P) (hπ : Measurable π)
    (R : Y ≃ᵐ Y) (S : P ≃ᵐ P) (hR : MeasurePreserving R η η)
    (hfactor : Function.Semiconj π R S)
    {G : Y → ℝ} (hG : StronglyMeasurable G) (hGb : ∀ y, ‖G y‖ ≤ 1) (c : ℤ)
    (hmix : Tendsto (fun H =>
      (∑ v ∈ Finset.range H, correlationSquare η π R G (c * (v + 1 : ℕ))) / (H : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun H => (∑ i : Fin H, ∑ j : Fin H,
      ∫ p, ‖factorAverage η π
        (fun y => G (integerIterate R (c * (i : ℕ)) y) *
          G (integerIterate R (c * (j : ℕ)) y)) p‖ ∂η.map π) / (H : ℝ) ^ 2)
      atTop (𝓝 0) := by
  have h := tendsto_double_correlationL1_zero η π R hG hGb c hmix
  apply h.congr
  intro H
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact (integral_norm_pairCorrelation_eq_dist η π hπ R S hR hfactor hG c i j).symm

/-- The manuscript uses shifts 1,...,H rather than 0,...,H-1. Both sets of
shifts have exactly the same pairwise differences. -/
theorem tendsto_double_conditionalMean_succ_zero
    (η : Measure Y) [IsProbabilityMeasure η] (π : Y → P) (hπ : Measurable π)
    (R : Y ≃ᵐ Y) (S : P ≃ᵐ P) (hR : MeasurePreserving R η η)
    (hfactor : Function.Semiconj π R S)
    {G : Y → ℝ} (hG : StronglyMeasurable G) (hGb : ∀ y, ‖G y‖ ≤ 1) (c : ℤ)
    (hmix : Tendsto (fun H =>
      (∑ v ∈ Finset.range H, correlationSquare η π R G (c * (v + 1 : ℕ))) / (H : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun H => (∑ i : Fin H, ∑ j : Fin H,
      ∫ p, ‖factorAverage η π
        (fun y => G (integerIterate R (c * ((i : ℕ) + 1)) y) *
          G (integerIterate R (c * ((j : ℕ) + 1)) y)) p‖ ∂η.map π) / (H : ℝ) ^ 2)
      atTop (𝓝 0) := by
  have h := tendsto_double_correlationL1_zero η π R hG hGb c hmix
  apply h.congr
  intro H
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [Nat.dist_succ_succ, Nat.cast_add, Nat.cast_one] using
    (integral_norm_pairCorrelation_eq_dist η π hπ R S hR hfactor hG c
      ((i : ℕ) + 1) ((j : ℕ) + 1)).symm

/-- Integrating the canonical conditional mean on Y or on its base gives
the same L¹ norm; the usual conditional-expectation representative agrees. -/
theorem integral_norm_condExp_eq_factorAverage
    (η : Measure Y) [IsProbabilityMeasure η] (π : Y → P) (hπ : Measurable π)
    {Q : Y → ℝ} (hQ : StronglyMeasurable Q) (hQi : Integrable Q η) :
    (∫ y, ‖η[Q | (inferInstance : MeasurableSpace P).comap π] y‖ ∂η) =
      ∫ p, ‖factorAverage η π Q p‖ ∂η.map π := by
  calc
    _ = ∫ y, ‖factorAverage η π Q (π y)‖ ∂η := by
      apply integral_congr_ae
      filter_upwards [factorAverage_condExp η π hπ hQi] with y hy
      exact congrArg norm hy
    _ = _ := (integral_map hπ.aemeasurable
      (stronglyMeasurable_factorAverage η π hQ).norm.aestronglyMeasurable).symm

end Correlation

end LinearPointwiseFull.ConditionalCorrelation

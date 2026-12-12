module

public import LinearPointwiseFull.RankTestFamily

/-! Actual weighted observation products and their centered telescoping expansion. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.ConditionalRankTest
open LinearPointwiseFull.SharedObservation
open LinearPointwiseFull.CenteredKernelInputs
open LinearPointwiseFull.SelectedExtension

namespace LinearPointwiseFull.RepeatedObservation

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X]
variable (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
variable {J : Type*} [Fintype J]
variable (sys : J → ObservationSystem μ π T)
variable (p : J → ℤ) (g : ∀ j, (sys j).Y → ℝ)

noncomputable def systemProduct (n : ℤ) (x : X) : ℝ :=
  ∏ j, kernelAverage (sys j).kernel (g j)
    (integerIterate T ((sys j).slope * n + p j) x)

noncomputable def systemAverage (F : RankTestFamily μ π) (m : ℕ) : ℝ :=
  (∑ n ∈ integerInterval m,
    ∫ x, F.test m n x * systemProduct μ π T sys p g n x ∂μ) / (m : ℝ)

theorem measurable_systemProduct (hg : ∀ j, Measurable (g j)) (n : ℤ) :
    Measurable (systemProduct μ π T sys p g n) :=
  measurable_kernelProduct (fun j => (sys j).kernel)
    (fun j => integerIterate T ((sys j).slope * n + p j))
    (fun j => measurable_integerIterate T _) g hg

theorem norm_systemProduct_le_one (hgb : ∀ j y, ‖g j y‖ ≤ 1) (n : ℤ) (x : X) :
    ‖systemProduct μ π T sys p g n x‖ ≤ 1 :=
  norm_kernelProduct_le_one (fun j => (sys j).kernel)
    (fun j => integerIterate T ((sys j).slope * n + p j)) g hgb x

theorem integrable_test_systemProduct (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1) (F : RankTestFamily μ π) (m : ℕ) (n : ℤ) :
    Integrable (fun x => F.test m n x * systemProduct μ π T sys p g n x) μ :=
  Integrable.of_bound ((F.measurable m n).mul
    (measurable_systemProduct μ π T sys p g hg n)).aestronglyMeasurable 1
    (ae_of_all μ fun x => norm_mul_le_one (F.bounded m n x)
      (norm_systemProduct_le_one μ π T sys p g hgb n x))

noncomputable def meanInputs : ∀ j, (sys j).Y → ℝ :=
  fun j => factorPart (sys j).mass (sys j).factor (g j)

noncomputable def halfInputs : ∀ j, (sys j).Y → ℝ :=
  fun j => centeredHalf (sys j).mass (sys j).factor (g j)

theorem measurable_meanInputs (hg : ∀ j, Measurable (g j)) (j : J) :
    Measurable (meanInputs μ π T sys g j) :=
  measurable_factorPart (sys j).mass (sys j).factor (sys j).factor_measurable (g j) (hg j)

theorem norm_meanInputs_le_one (hgb : ∀ j y, ‖g j y‖ ≤ 1) (j : J) (y : (sys j).Y) :
    ‖meanInputs μ π T sys g j y‖ ≤ 1 :=
  norm_factorPart_le_one (sys j).mass (sys j).factor (g j) (hgb j) y

theorem measurable_halfInputs (hg : ∀ j, Measurable (g j)) (j : J) :
    Measurable (halfInputs μ π T sys g j) :=
  measurable_centeredHalf (sys j).mass (sys j).factor (sys j).factor_measurable (g j) (hg j)

theorem norm_halfInputs_le_one (hgb : ∀ j y, ‖g j y‖ ≤ 1) (j : J) (y : (sys j).Y) :
    ‖halfInputs μ π T sys g j y‖ ≤ 1 :=
  norm_centeredHalf_le_one (sys j).mass (sys j).factor (g j) (hgb j) y

theorem halfInputs_centered (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1) (j : J) :
    factorAverage (sys j).mass (sys j).factor (halfInputs μ π T sys g j)
      =ᵐ[(sys j).mass.map (sys j).factor] 0 :=
  factorAverage_centeredHalf_eq_zero (sys j).mass (sys j).factor
    (sys j).factor_measurable (g j) (hg j) (hgb j)


/-- The whole normalized product is pointwise dominated by any one of its
kernel factors. -/
theorem norm_systemProduct_le_one_factor
    (hgb : ∀ j y, ‖g j y‖ ≤ 1) (i : J) (n : ℤ) (x : X) :
    ‖systemProduct μ π T sys p g n x‖ ≤
      ‖kernelAverage (sys i).kernel (g i) (integerIterate T ((sys i).slope * n + p i) x)‖ := by
  classical
  rw [systemProduct, norm_prod, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  have hrest : (∏ j ∈ Finset.univ.erase i,
      ‖kernelAverage (sys j).kernel (g j) (integerIterate T ((sys j).slope * n + p j) x)‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj => norm_nonneg _)
      (fun j hj => norm_kernelAverage_le_one (sys j).kernel (g j) (hgb j) _)
  exact (mul_le_mul_of_nonneg_right hrest (norm_nonneg _)).trans_eq (one_mul _)

/-- The full conditional-mean product is controlled by the L¹ norm of any
selected mean. This uses the actual kernel marginal and actual change of variables. -/
theorem norm_integral_test_meanInputs_le
    (hT : MeasurePreserving T μ μ)
    (hg : ∀ j, Measurable (g j)) (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (F : RankTestFamily μ π) (m : ℕ) (n : ℤ) (i : J) :
    ‖∫ x, F.test m n x * systemProduct μ π T sys p (meanInputs μ π T sys g) n x ∂μ‖ ≤
      ∫ z, ‖factorAverage (sys i).mass (sys i).factor (g i) z‖
        ∂(sys i).mass.map (sys i).factor := by
  let M := meanInputs μ π T sys g
  have hm : Measurable (M i) := measurable_meanInputs μ π T sys g hg i
  have hmb : ∀ j y, ‖M j y‖ ≤ 1 := norm_meanInputs_le_one μ π T sys g hgb
  have hMint : Integrable (M i) ((sys i).kernel ∘ₘ μ) := by
    rw [(sys i).kernel_marginal]
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (hmb i))
  obtain ⟨hKint, hKbound⟩ := ConditionalCorrelation.kernelAverage_integrable_norm_le
    μ (sys i).kernel hm.stronglyMeasurable hMint
  have hprodint := integrable_test_systemProduct μ π T sys p M
    (measurable_meanInputs μ π T sys g hg) hmb F m n
  have hpow := measurePreserving_integerIterate T hT ((sys i).slope * n + p i)
  calc
    _ ≤ ∫ x, ‖F.test m n x * systemProduct μ π T sys p M n x‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖kernelAverage (sys i).kernel (M i)
        (integerIterate T ((sys i).slope * n + p i) x)‖ ∂μ := by
      apply integral_mono hprodint.norm (hpow.integrable_comp_of_integrable hKint.norm)
      intro x
      change ‖F.test m n x * systemProduct μ π T sys p M n x‖ ≤
        ‖kernelAverage (sys i).kernel (M i) (integerIterate T ((sys i).slope * n + p i) x)‖
      rw [norm_mul]
      calc
        _ ≤ 1 * ‖systemProduct μ π T sys p M n x‖ :=
          mul_le_mul_of_nonneg_right (F.bounded m n x) (norm_nonneg _)
        _ = ‖systemProduct μ π T sys p M n x‖ := one_mul _
        _ ≤ _ := norm_systemProduct_le_one_factor μ π T sys p M hmb i n x
    _ = ∫ x, ‖kernelAverage (sys i).kernel (M i) x‖ ∂μ :=
      hpow.integral_comp (by simpa only [coe_integerMeasurableEquiv] using
        (integerMeasurableEquiv T ((sys i).slope * n + p i)).measurableEmbedding)
        (fun x => ‖kernelAverage (sys i).kernel (M i) x‖)
    _ ≤ ∫ y, ‖M i y‖ ∂(sys i).mass := by
      simpa only [(sys i).kernel_marginal] using hKbound
    _ = _ := by
      change (∫ y, ‖factorAverage (sys i).mass (sys i).factor (g i) ((sys i).factor y)‖
        ∂(sys i).mass) = _
      exact (integral_map (sys i).factor_measurable.aemeasurable
        (stronglyMeasurable_factorAverage (sys i).mass (sys i).factor
          (hg i).stronglyMeasurable).norm.aestronglyMeasurable).symm

/-- The same L¹ bound remains uniform after the main-time averaging. -/
theorem norm_systemAverage_meanInputs_le
    (hT : MeasurePreserving T μ μ)
    (hg : ∀ j, Measurable (g j)) (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (F : RankTestFamily μ π) (m : ℕ) (i : J) :
    ‖systemAverage μ π T sys p (meanInputs μ π T sys g) F m‖ ≤
      ∫ z, ‖factorAverage (sys i).mass (sys i).factor (g i) z‖
        ∂(sys i).mass.map (sys i).factor := by
  let C := ∫ z, ‖factorAverage (sys i).mass (sys i).factor (g i) z‖
    ∂(sys i).mass.map (sys i).factor
  have hC : 0 ≤ C := integral_nonneg fun z => norm_nonneg _
  by_cases hm : m = 0
  · simpa only [systemAverage, hm, Nat.cast_zero, div_zero, norm_zero] using hC
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  rw [systemAverage, norm_div, Real.norm_natCast]
  apply (div_le_iff₀ hmR).mpr
  calc
    _ ≤ ∑ n ∈ integerInterval m,
        ‖∫ x, F.test m n x * systemProduct μ π T sys p (meanInputs μ π T sys g) n x ∂μ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ integerInterval m, C := Finset.sum_le_sum fun n hn =>
      norm_integral_test_meanInputs_le μ π T sys p g hT hg hgb F m n i
    _ = _ := by simp only [Finset.sum_const, card_integerInterval, nsmul_eq_mul]; ring

variable [LinearOrder J]

noncomputable def telescopingInputs (i : J) : ∀ j, (sys j).Y → ℝ :=
  mixedInput g (meanInputs μ π T sys g) (halfInputs μ π T sys g) i

theorem measurable_telescopingInputs (hg : ∀ j, Measurable (g j)) (i j : J) :
    Measurable (telescopingInputs μ π T sys g i j) :=
  measurable_mixedInput _ _ _ hg (measurable_meanInputs μ π T sys g hg)
    (measurable_halfInputs μ π T sys g hg) i j

theorem norm_telescopingInputs_le_one (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (i j : J) (y : (sys j).Y) :
    ‖telescopingInputs μ π T sys g i j y‖ ≤ 1 :=
  norm_mixedInput_le_one _ _ _ hgb (norm_meanInputs_le_one μ π T sys g hgb)
    (norm_halfInputs_le_one μ π T sys g hgb) i j y

theorem telescopingInputs_centered (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1) (i : J) :
    factorAverage (sys i).mass (sys i).factor (telescopingInputs μ π T sys g i i)
      =ᵐ[(sys i).mass.map (sys i).factor] 0 := by
  unfold telescopingInputs
  rw [mixedInput_self]
  exact halfInputs_centered μ π T sys g hg hgb i

/-- Pointwise telescoping of the actual kernel products. -/
theorem systemProduct_centered_telescope
    (hg : ∀ j, Measurable (g j)) (hgb : ∀ j y, ‖g j y‖ ≤ 1) (n : ℤ) (x : X) :
    systemProduct μ π T sys p g n x -
      systemProduct μ π T sys p (meanInputs μ π T sys g) n x =
        2 * ∑ i, systemProduct μ π T sys p (telescopingInputs μ π T sys g i) n x := by
  let σ : J → X := fun j => integerIterate T ((sys j).slope * n + p j) x
  let A : J → ℝ := fun j => kernelAverage (sys j).kernel (g j) (σ j)
  let B : J → ℝ := fun j => kernelAverage (sys j).kernel (meanInputs μ π T sys g j) (σ j)
  let C : J → ℝ := fun j => kernelAverage (sys j).kernel (halfInputs μ π T sys g j) (σ j)
  have hdecomp (j : J) : A j = 2 * C j + B j :=
    kernelAverage_centered_decomposition (sys j).kernel (sys j).mass (sys j).factor
      (sys j).factor_measurable (g j) (hg j) (hgb j) (σ j)
  have h := prod_sub_prod_eq_twice_sum_mixed A B C hdecomp
  change (∏ j, A j) - (∏ j, B j) = _
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  change mixedScalar A B C i j =
    kernelAverage (sys j).kernel (mixedInput g (meanInputs μ π T sys g)
      (halfInputs μ π T sys g) i j) (σ j)
  unfold mixedScalar mixedInput
  split_ifs <;> rfl

/-- The scalar identity after the actual integration and finite averaging. -/
theorem systemAverage_centered_telescope
    (hg : ∀ j, Measurable (g j)) (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (F : RankTestFamily μ π) (m : ℕ) :
    systemAverage μ π T sys p g F m -
      systemAverage μ π T sys p (meanInputs μ π T sys g) F m =
        2 * ∑ i, systemAverage μ π T sys p (telescopingInputs μ π T sys g i) F m := by
  have hterm (n : ℤ) :
      (∫ x, F.test m n x * systemProduct μ π T sys p g n x ∂μ) -
        (∫ x, F.test m n x * systemProduct μ π T sys p (meanInputs μ π T sys g) n x ∂μ) =
      2 * ∑ i, ∫ x, F.test m n x *
        systemProduct μ π T sys p (telescopingInputs μ π T sys g i) n x ∂μ := by
    rw [← integral_sub (integrable_test_systemProduct μ π T sys p g hg hgb F m n)
      (integrable_test_systemProduct μ π T sys p (meanInputs μ π T sys g)
        (measurable_meanInputs μ π T sys g hg) (norm_meanInputs_le_one μ π T sys g hgb) F m n)]
    have heq (x : X) :
        F.test m n x * systemProduct μ π T sys p g n x -
          F.test m n x * systemProduct μ π T sys p (meanInputs μ π T sys g) n x =
        2 * ∑ i, F.test m n x *
          systemProduct μ π T sys p (telescopingInputs μ π T sys g i) n x := by
      rw [← mul_sub, systemProduct_centered_telescope μ π T sys p g hg hgb n x,
        ← Finset.mul_sum]
      ring
    simp_rw [heq]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun i hi =>
      integrable_test_systemProduct μ π T sys p (telescopingInputs μ π T sys g i)
        (measurable_telescopingInputs μ π T sys g hg i)
        (norm_telescopingInputs_le_one μ π T sys g hgb i) F m n)]
  unfold systemAverage
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]

end LinearPointwiseFull.RepeatedObservation

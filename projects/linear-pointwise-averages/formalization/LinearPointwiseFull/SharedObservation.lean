module

public import LinearPointwiseFull.ConditionalBesselTransfer
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Reusing one conditional sample in all shifted copies

At fixed original coordinates the auxiliary coordinates have the actual
finite product measure. The same auxiliary coordinate occurs in both
factors of every quadratic term. Jensen and finite-product Fubini give the
double-correlation expression used by the rank induction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer

namespace LinearPointwiseFull.SharedObservation

variable {J L : Type*} [Fintype J] [Fintype L]
variable {Y : J → Type*} [∀ j, MeasurableSpace (Y j)]

/-- The product of the observed functions at one shared sample tuple. -/
def sampleProduct (G : ∀ j, L → Y j → ℝ) (l : L) (y : ∀ j, Y j) : ℝ :=
  ∏ j, G j l (y j)

def sampleSum (c : L → ℝ) (G : ∀ j, L → Y j → ℝ) (y : ∀ j, Y j) : ℝ :=
  ∑ l, c l * sampleProduct G l y

theorem measurable_sampleProduct (G : ∀ j, L → Y j → ℝ)
    (hG : ∀ j l, Measurable (G j l)) (l : L) : Measurable (sampleProduct G l) := by
  exact Finset.measurable_prod Finset.univ
    (fun j hj => (hG j l).comp (measurable_pi_apply j))

theorem norm_sampleProduct_le_one (G : ∀ j, L → Y j → ℝ)
    (hG : ∀ j l y, ‖G j l y‖ ≤ 1) (l : L) (y : ∀ j, Y j) :
    ‖sampleProduct G l y‖ ≤ 1 := by
  rw [sampleProduct, norm_prod]
  exact Finset.prod_le_one₀ (fun j hj => norm_nonneg _) (fun j hj => hG j l (y j))

variable (η : ∀ j, Measure (Y j)) [∀ j, IsProbabilityMeasure (η j)]

theorem memLp_sampleProduct (G : ∀ j, L → Y j → ℝ)
    (hG : ∀ j l, Measurable (G j l)) (hbound : ∀ j l y, ‖G j l y‖ ≤ 1) (l : L) :
    MemLp (sampleProduct G l) 2 (Measure.pi η) :=
  MemLp.of_bound (measurable_sampleProduct G hG l).aestronglyMeasurable 1
    (ae_of_all _ (norm_sampleProduct_le_one G hbound l))

theorem memLp_sampleSum (c : L → ℝ) (G : ∀ j, L → Y j → ℝ)
    (hG : ∀ j l, Measurable (G j l)) (hbound : ∀ j l y, ‖G j l y‖ ≤ 1) :
    MemLp (sampleSum c G) 2 (Measure.pi η) :=
  memLp_finsetSum Finset.univ
    (fun l hl => (memLp_sampleProduct η G hG hbound l).const_mul (c l))

theorem integral_sampleSum (c : L → ℝ) (G : ∀ j, L → Y j → ℝ)
    (hG : ∀ j l, Measurable (G j l)) (hbound : ∀ j l y, ‖G j l y‖ ≤ 1) :
    (∫ y, sampleSum c G y ∂Measure.pi η) =
      ∑ l, c l * ∏ j, ∫ y, G j l y ∂η j := by
  unfold sampleSum
  rw [integral_finsetSum Finset.univ (fun l hl =>
    ((memLp_sampleProduct η G hG hbound l).integrable one_le_two).const_mul (c l))]
  apply Finset.sum_congr rfl
  intro l hl
  rw [integral_const_mul]
  congr 1
  exact integral_fintype_prod_eq_prod (fun j => G j l)

theorem sampleSum_sq (c : L → ℝ) (G : ∀ j, L → Y j → ℝ) (y : ∀ j, Y j) :
    (sampleSum c G y) ^ 2 =
      ∑ l, ∑ l', (c l * c l') * ∏ j, (G j l (y j) * G j l' (y j)) := by
  unfold sampleSum sampleProduct
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro l' hl'
  rw [Finset.prod_mul_distrib]
  ring

theorem integral_sampleSum_sq (c : L → ℝ) (G : ∀ j, L → Y j → ℝ)
    (hG : ∀ j l, Measurable (G j l)) (hbound : ∀ j l y, ‖G j l y‖ ≤ 1) :
    (∫ y, (sampleSum c G y) ^ 2 ∂Measure.pi η) =
      ∑ l, ∑ l', (c l * c l') * ∏ j, ∫ y, G j l y * G j l' y ∂η j := by
  have hpair (l l' : L) : Integrable
      (fun y : ∀ j, Y j => ∏ j, G j l (y j) * G j l' (y j)) (Measure.pi η) := by
    have hi := (memLp_sampleProduct η G hG hbound l).integrable_mul
      (memLp_sampleProduct η G hG hbound l')
    change Integrable (fun y => sampleProduct G l y * sampleProduct G l' y) (Measure.pi η) at hi
    simpa only [sampleProduct, Finset.prod_mul_distrib] using hi
  simp_rw [sampleSum_sq]
  rw [integral_finsetSum Finset.univ (fun l hl =>
    integrable_finsetSum Finset.univ (fun l' hl' => (hpair l l').const_mul (c l * c l')))]
  apply Finset.sum_congr rfl
  intro l hl
  rw [integral_finsetSum Finset.univ (fun l' hl' => (hpair l l').const_mul (c l * c l'))]
  apply Finset.sum_congr rfl
  intro l' hl'
  rw [integral_const_mul]
  congr 1
  exact integral_fintype_prod_eq_prod (fun j y => G j l y * G j l' y)

/-- The exact shared-sample quadratic inequality. It is essential that the
right side contains the mean of `G_l * G_l'` in each coordinate. -/
theorem shared_sample_quadratic_bound (c : L → ℝ) (G : ∀ j, L → Y j → ℝ)
    (hG : ∀ j l, Measurable (G j l)) (hbound : ∀ j l y, ‖G j l y‖ ≤ 1) :
    (∑ l, c l * ∏ j, ∫ y, G j l y ∂η j) ^ 2 ≤
      ∑ l, ∑ l', (c l * c l') * ∏ j, ∫ y, G j l y * G j l' y ∂η j := by
  have h := sq_integral_le_integral_sq (Measure.pi η) (memLp_sampleSum η c G hG hbound)
  rw [integral_sampleSum η c G hG hbound, integral_sampleSum_sq η c G hG hbound] at h
  exact h

omit η [∀ j, IsProbabilityMeasure (η j)] in
/-- Apply the preceding product-measure proof to the actual conditional
kernels at any specified original coordinates. -/
theorem shared_kernel_quadratic_bound
    {X : Type*} [MeasurableSpace X]
    (K : ∀ j, Kernel X (Y j)) [∀ j, IsMarkovKernel (K j)]
    (x : J → X) (c : L → ℝ) (G : ∀ j, L → Y j → ℝ)
    (hG : ∀ j l, Measurable (G j l)) (hbound : ∀ j l y, ‖G j l y‖ ≤ 1) :
    (∑ l, c l * ∏ j, kernelAverage (K j) (G j l) (x j)) ^ 2 ≤
      ∑ l, ∑ l', (c l * c l') * ∏ j,
        kernelAverage (K j) (fun y => G j l y * G j l' y) (x j) :=
  shared_sample_quadratic_bound (fun j => K j (x j)) c G hG hbound

section Integrated

variable {X : Type*} [MeasurableSpace X]

theorem norm_kernelAverage_le_one {V : Type*} [MeasurableSpace V]
    (K : Kernel X V) [IsMarkovKernel K] (g : V → ℝ)
    (hg : ∀ y, ‖g y‖ ≤ 1) (x : X) : ‖kernelAverage K g x‖ ≤ 1 := by
  change ‖∫ y, g y ∂K x‖ ≤ 1
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := K x) (ae_of_all _ hg))

noncomputable def kernelProduct (K : ∀ j, Kernel X (Y j))
    (σ : J → X → X) (g : ∀ j, Y j → ℝ) (x : X) : ℝ :=
  ∏ j, kernelAverage (K j) (g j) (σ j x)

theorem measurable_kernelProduct (K : ∀ j, Kernel X (Y j))
    (σ : J → X → X) (hσ : ∀ j, Measurable (σ j))
    (g : ∀ j, Y j → ℝ) (hg : ∀ j, Measurable (g j)) :
    Measurable (kernelProduct K σ g) :=
  Finset.measurable_prod Finset.univ fun j hj =>
    ((hg j).stronglyMeasurable.integral_kernel.measurable).comp (hσ j)

theorem norm_kernelProduct_le_one (K : ∀ j, Kernel X (Y j)) [∀ j, IsMarkovKernel (K j)]
    (σ : J → X → X) (g : ∀ j, Y j → ℝ) (hg : ∀ j y, ‖g j y‖ ≤ 1) (x : X) :
    ‖kernelProduct K σ g x‖ ≤ 1 := by
  rw [kernelProduct, norm_prod]
  exact Finset.prod_le_one₀ (fun j hj => norm_nonneg _)
    (fun j hj => norm_kernelAverage_le_one (K j) (g j) (hg j) (σ j x))

theorem norm_mul_le_one {a b : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (mul_one _)

theorem memLp_weighted_kernelProduct
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : ∀ j, Kernel X (Y j)) [∀ j, IsMarkovKernel (K j)]
    (σ : J → X → X) (hσ : ∀ j, Measurable (σ j))
    (c : X → ℝ) (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1)
    (g : ∀ j, Y j → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1) :
    MemLp (fun x => c x * kernelProduct K σ g x) 2 μ :=
  MemLp.of_bound (hc.mul (measurable_kernelProduct K σ hσ g hg)).aestronglyMeasurable 1
    (ae_of_all μ fun x => norm_mul_le_one (hcb x) (norm_kernelProduct_le_one K σ g hgb x))

/-- Integrated shared-observation Cauchy--Schwarz. The auxiliary kernels
are the same in every shifted copy and the correlations use one sample. -/
theorem shared_integral_quadratic_bound
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : ∀ j, Kernel X (Y j)) [∀ j, IsMarkovKernel (K j)]
    (σ : J → X → X) (hσ : ∀ j, Measurable (σ j))
    (a : X → ℝ) (ha : Measurable a) (hab : ∀ x, ‖a x‖ ≤ 1)
    (c : L → X → ℝ) (hc : ∀ l, Measurable (c l)) (hcb : ∀ l x, ‖c l x‖ ≤ 1)
    (G : ∀ j, L → Y j → ℝ) (hG : ∀ j l, Measurable (G j l))
    (hGb : ∀ j l y, ‖G j l y‖ ≤ 1) :
    (∫ x, a x * ∑ l, c l x * kernelProduct K σ (fun j => G j l) x ∂μ) ^ 2 ≤
      ∑ l, ∑ l', ∫ x, (c l x * c l' x) *
        kernelProduct K σ (fun j y => G j l y * G j l' y) x ∂μ := by
  let S : X → ℝ := fun x => ∑ l, c l x * kernelProduct K σ (fun j => G j l) x
  let D : X → ℝ := fun x => ∑ l, ∑ l', (c l x * c l' x) *
    kernelProduct K σ (fun j y => G j l y * G j l' y) x
  have hSLp : MemLp S 2 μ := memLp_finsetSum Finset.univ fun l hl =>
    memLp_weighted_kernelProduct μ K σ hσ (c l) (hc l) (hcb l)
      (fun j => G j l) (fun j => hG j l) (fun j => hGb j l)
  have hALp : MemLp (fun x => a x * S x) 2 μ := by
    apply hSLp.of_le (ha.aestronglyMeasurable.mul hSLp.aestronglyMeasurable)
    apply ae_of_all
    intro x
    change ‖a x * S x‖ ≤ ‖S x‖
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hab x) (norm_nonneg _)).trans_eq (one_mul _)
  have hcorr (l l' : L) : Integrable (fun x => (c l x * c l' x) *
      kernelProduct K σ (fun j y => G j l y * G j l' y) x) μ :=
    (memLp_weighted_kernelProduct μ K σ hσ (fun x => c l x * c l' x)
      ((hc l).mul (hc l')) (fun x => norm_mul_le_one (hcb l x) (hcb l' x))
      (fun j y => G j l y * G j l' y) (fun j => (hG j l).mul (hG j l'))
      (fun j y => norm_mul_le_one (hGb j l y) (hGb j l' y))).integrable one_le_two
  have hDInt : Integrable D μ := integrable_finsetSum Finset.univ fun l hl =>
    integrable_finsetSum Finset.univ fun l' hl' => hcorr l l'
  have hpoint (x : X) : (a x * S x) ^ 2 ≤ D x := by
    have ha2 : (a x) ^ 2 ≤ 1 := by
      have hnorm : ‖a x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (a x), hab x]
      simpa only [Real.norm_eq_abs, sq_abs] using hnorm
    have hshared := shared_kernel_quadratic_bound K (fun j => σ j x) (fun l => c l x) G hG hGb
    calc
      (a x * S x) ^ 2 = (a x) ^ 2 * (S x) ^ 2 := mul_pow _ _ _
      _ ≤ 1 * (S x) ^ 2 := mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
      _ = (S x) ^ 2 := one_mul _
      _ ≤ D x := hshared
  calc
    _ ≤ ∫ x, (a x * S x) ^ 2 ∂μ := sq_integral_le_integral_sq μ hALp
    _ ≤ ∫ x, D x ∂μ := integral_mono hALp.integrable_sq hDInt hpoint
    _ = _ := by
      change (∫ x, ∑ l, ∑ l', (c l x * c l' x) *
        kernelProduct K σ (fun j y => G j l y * G j l' y) x ∂μ) = _
      rw [integral_finsetSum Finset.univ (fun l hl =>
        integrable_finsetSum Finset.univ (fun l' hl' => hcorr l l'))]
      apply Finset.sum_congr rfl
      intro l hl
      exact integral_finsetSum Finset.univ (fun l' hl' => hcorr l l')


/-- The time coordinate is averaged only after each auxiliary coordinate
has been sampled once for the whole shifted sum. -/
theorem shared_finite_time_quadratic_bound
    {N : Type*} (s : Finset N)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : ∀ j, Kernel X (Y j)) [∀ j, IsMarkovKernel (K j)]
    (σ : N → J → X → X) (hσ : ∀ n j, Measurable (σ n j))
    (a : N → X → ℝ) (ha : ∀ n, Measurable (a n))
    (hab : ∀ n x, ‖a n x‖ ≤ 1)
    (c : N → L → X → ℝ) (hc : ∀ n l, Measurable (c n l))
    (hcb : ∀ n l x, ‖c n l x‖ ≤ 1)
    (G : ∀ j, L → Y j → ℝ) (hG : ∀ j l, Measurable (G j l))
    (hGb : ∀ j l y, ‖G j l y‖ ≤ 1) :
    (∑ n ∈ s, ∫ x, a n x * ∑ l,
        c n l x * kernelProduct K (σ n) (fun j => G j l) x ∂μ) ^ 2 ≤
      (s.card : ℝ) * ∑ l, ∑ l', ∑ n ∈ s, ∫ x,
        (c n l x * c n l' x) *
          kernelProduct K (σ n) (fun j y => G j l y * G j l' y) x ∂μ := by
  calc
    _ ≤ (s.card : ℝ) * ∑ n ∈ s,
        (∫ x, a n x * ∑ l,
          c n l x * kernelProduct K (σ n) (fun j => G j l) x ∂μ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (s.card : ℝ) * ∑ n ∈ s, ∑ l, ∑ l', ∫ x,
        (c n l x * c n l' x) *
          kernelProduct K (σ n) (fun j y => G j l y * G j l' y) x ∂μ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun n hn => shared_integral_quadratic_bound
        μ K (σ n) (hσ n) (a n) (ha n) (hab n) (c n) (hc n) (hcb n) G hG hGb
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.sum_comm]

/-- Fully normalized form of the shared-observation inequality. -/
theorem shared_finite_time_average_bound
    {N : Type*} (s : Finset N) (hs : 0 < s.card)
    (hL : 0 < Fintype.card L)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : ∀ j, Kernel X (Y j)) [∀ j, IsMarkovKernel (K j)]
    (σ : N → J → X → X) (hσ : ∀ n j, Measurable (σ n j))
    (a : N → X → ℝ) (ha : ∀ n, Measurable (a n))
    (hab : ∀ n x, ‖a n x‖ ≤ 1)
    (c : N → L → X → ℝ) (hc : ∀ n l, Measurable (c n l))
    (hcb : ∀ n l x, ‖c n l x‖ ≤ 1)
    (G : ∀ j, L → Y j → ℝ) (hG : ∀ j l, Measurable (G j l))
    (hGb : ∀ j l y, ‖G j l y‖ ≤ 1) :
    ((∑ n ∈ s, ∫ x, a n x * ∑ l,
        c n l x * kernelProduct K (σ n) (fun j => G j l) x ∂μ) /
        ((s.card : ℝ) * Fintype.card L)) ^ 2 ≤
      (∑ l, ∑ l', (∑ n ∈ s, ∫ x,
        (c n l x * c n l' x) *
          kernelProduct K (σ n) (fun j y => G j l y * G j l' y) x ∂μ) /
        (s.card : ℝ)) / (Fintype.card L : ℝ) ^ 2 := by
  have hsR : (0 : ℝ) < s.card := by exact_mod_cast hs
  have hLR : (0 : ℝ) < Fintype.card L := by exact_mod_cast hL
  have h := shared_finite_time_quadratic_bound s μ K σ hσ a ha hab c hc hcb G hG hGb
  rw [div_pow]
  calc
    _ ≤ ((s.card : ℝ) * ∑ l, ∑ l', ∑ n ∈ s, ∫ x,
        (c n l x * c n l' x) *
          kernelProduct K (σ n) (fun j y => G j l y * G j l' y) x ∂μ) /
        ((s.card : ℝ) * Fintype.card L) ^ 2 :=
      div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by
      simp only [← Finset.sum_div]
      field_simp

end Integrated

end LinearPointwiseFull.SharedObservation

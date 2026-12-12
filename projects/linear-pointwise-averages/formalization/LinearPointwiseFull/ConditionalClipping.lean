module

public import LinearPointwiseFull.ConditionalGramSchmidt
public import LinearPointwiseFull.QuantitativeClipping

/-!
# Bounded polynomial representatives from a finite-rank frame

The common truncation set is explicitly measurable. The L¹ error is proved
by a single pointwise quadratic bound, avoiding any measurable choice of an
orthonormal basis and any unproved interchange of fibre and global integrals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.ConditionalClipping

open QuantitativeClipping ConditionalGramSchmidt

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

def goodSet (energy : X → ℝ) (v : Fin m → X → ℝ) (A : ℝ) : Set X :=
  {x | energy x ≤ A ^ 2 ∧ ∀ i, v i x ^ 2 ≤ energy x}

noncomputable def polynomialTest (energy : X → ℝ) (v : Fin m → X → ℝ)
    (A : ℝ) (p : Polynomial ℝ) (i : Fin m) : X → ℝ :=
  (goodSet energy v A).indicator (fun x => p.eval (v i x))

theorem measurableSet_goodSet (energy : X → ℝ) (he : Measurable energy)
    (v : Fin m → X → ℝ) (hv : ∀ i, Measurable (v i)) (A : ℝ) :
    MeasurableSet (goodSet energy v A) := by
  apply (measurableSet_le he measurable_const).inter
  have hset : ({x | ∀ i, v i x ^ 2 ≤ energy x} : Set X) =
      ⋂ i, {x | v i x ^ 2 ≤ energy x} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
  change MeasurableSet {x | ∀ i, v i x ^ 2 ≤ energy x}
  rw [hset]
  exact MeasurableSet.iInter (fun i => measurableSet_le ((hv i).pow_const 2) he)

theorem measurable_polynomialTest (energy : X → ℝ) (he : Measurable energy)
    (v : Fin m → X → ℝ) (hv : ∀ i, Measurable (v i)) (A : ℝ)
    (p : Polynomial ℝ) (i : Fin m) : Measurable (polynomialTest energy v A p i) := by
  apply Measurable.indicator _ (measurableSet_goodSet energy he v hv A)
  exact p.continuous.measurable.comp (hv i)

theorem abs_le_of_mem_goodSet (energy : X → ℝ) (v : Fin m → X → ℝ)
    (A : ℝ) (hA : 0 ≤ A) {x : X} (hx : x ∈ goodSet energy v A) (i : Fin m) :
    |v i x| ≤ A := by
  apply (sq_le_sq₀ (abs_nonneg _) hA).mp
  simpa only [sq_abs] using (hx.2 i).trans hx.1

theorem abs_polynomialTest_le (energy : X → ℝ) (v : Fin m → X → ℝ)
    (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) (p : Polynomial ℝ)
    (hp : ∀ t, |t| ≤ A → |clip δ t - p.eval t| ≤ δ) (i : Fin m) (x : X) :
    |polynomialTest energy v A p i x| ≤ δ⁻¹ + δ := by
  classical
  by_cases hx : x ∈ goodSet energy v A
  · rw [polynomialTest, Set.indicator_of_mem hx]
    exact abs_polynomial_le_of_clip_approximation hδ p
      (hp _ (abs_le_of_mem_goodSet energy v A hA hx i))
  · rw [polynomialTest, Set.indicator_of_notMem hx, abs_zero]
    positivity

theorem quadratic_abs_bound (δ t : ℝ) (hδ : 0 < δ) :
    |t| ≤ δ * t ^ 2 + δ⁻¹ := by
  apply (mul_le_mul_iff_right₀ hδ).mp
  have hinv : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ.ne'
  have hs := sq_nonneg (δ * |t| - 1)
  rw [sub_sq, mul_pow, sq_abs] at hs
  have ht := sq_nonneg t
  have hst : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith [sq_nonneg (δ * |t|), mul_nonneg hδ.le (abs_nonneg t)]

theorem pointwise_polynomialTest_error (energy : X → ℝ) (v : Fin m → X → ℝ)
    (A δ r : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) (hr : 0 < r)
    (hAr : A ^ 2 = r / δ ^ 2) (p : Polynomial ℝ)
    (hp : ∀ t, |t| ≤ A → |clip δ t - p.eval t| ≤ δ)
    {x : X} (he : 0 ≤ energy x) (hpoint : ∀ i, v i x ^ 2 ≤ energy x) (i : Fin m) :
    |v i x - polynomialTest energy v A p i x| ≤
      δ * v i x ^ 2 + δ + (δ / r) * energy x := by
  classical
  by_cases hx : x ∈ goodSet energy v A
  · rw [polynomialTest, Set.indicator_of_mem hx]
    exact (abs_sub_polynomial_le_of_clip_approximation hδ p
      (hp _ (abs_le_of_mem_goodSet energy v A hA hx i))).trans
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg hδ.le hr.le) he))
  · have hbad : r / δ ^ 2 ≤ energy x := by
      have hnot : ¬energy x ≤ A ^ 2 := fun h => hx ⟨h, hpoint⟩
      rw [hAr] at hnot
      exact (lt_of_not_ge hnot).le
    have htail : δ⁻¹ ≤ (δ / r) * energy x := by
      calc
        δ⁻¹ = (δ / r) * (r / δ ^ 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hbad (div_nonneg hδ.le hr.le)
    rw [polynomialTest, Set.indicator_of_notMem hx, sub_zero]
    have hy := quadratic_abs_bound δ (v i x) hδ
    linarith

theorem integral_polynomialTest_error_le (ρ : Measure X) [IsProbabilityMeasure ρ]
    (energy : X → ℝ) (he : Measurable energy) (heint : Integrable energy ρ)
    (henonneg : ∀ᵐ x ∂ρ, 0 ≤ energy x)
    (v : Fin m → X → ℝ) (hv : ∀ i, Measurable (v i))
    (hmem : ∀ i, MemLp (v i) 2 ρ)
    (hnorm : ∀ i, ‖(hmem i).toLp (v i)‖ ≤ 1)
    (hpoint : ∀ᵐ x ∂ρ, ∀ i, v i x ^ 2 ≤ energy x)
    (A δ r : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) (hr : 0 < r)
    (hAr : A ^ 2 = r / δ ^ 2) (hrank : (∫ x, energy x ∂ρ) ≤ r)
    (p : Polynomial ℝ) (hp : ∀ t, |t| ≤ A → |clip δ t - p.eval t| ≤ δ) (i : Fin m) :
    (∫ x, |v i x - polynomialTest energy v A p i x| ∂ρ) ≤ 3 * δ := by
  have htest : Integrable (polynomialTest energy v A p i) ρ :=
    Integrable.of_bound (measurable_polynomialTest energy he v hv A p i).aestronglyMeasurable
      (δ⁻¹ + δ) (ae_of_all _ (fun x => by
        simpa only [Real.norm_eq_abs] using abs_polynomialTest_le energy v A δ hA hδ p hp i x))
  have hsqint := (hmem i).integrable_sq
  have hvi : Integrable (v i) ρ := (hmem i).integrable (by norm_num)
  have herrint := (hvi.sub htest).abs
  have hboundint : Integrable (fun x => δ * v i x ^ 2 + δ + (δ / r) * energy x) ρ :=
    ((hsqint.const_mul δ).add (integrable_const δ)).add (heint.const_mul (δ / r))
  have hle := integral_mono_ae herrint hboundint (by
    filter_upwards [henonneg, hpoint] with x hx hpnt
    exact pointwise_polynomialTest_error energy v A δ r hA hδ hr hAr p hp hx hpnt i)
  have hs : (∫ x, v i x ^ 2 ∂ρ) ≤ 1 := by
    rw [← RankBessel.norm_toLp_sq (hmem i)]
    nlinarith [hnorm i, norm_nonneg ((hmem i).toLp (v i))]
  have hval : (∫ x, δ * v i x ^ 2 + δ + (δ / r) * energy x ∂ρ) =
      δ * (∫ x, v i x ^ 2 ∂ρ) + δ + (δ / r) * (∫ x, energy x ∂ρ) := by
    have hleft : Integrable (fun x => δ * v i x ^ 2 + δ) ρ :=
      (hsqint.const_mul δ).add (integrable_const δ)
    rw [integral_add hleft (heint.const_mul (δ / r)),
      integral_add (hsqint.const_mul δ) (integrable_const δ)]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [hval] at hle
  change (∫ x, |v i x - polynomialTest energy v A p i x| ∂ρ) ≤ _ at hle
  have hsδ := mul_le_mul_of_nonneg_left hs hδ.le
  have hrδ := mul_le_mul_of_nonneg_left hrank (div_nonneg hδ.le hr.le)
  have hcancel : (δ / r) * r = δ := div_mul_cancel₀ δ hr.ne'
  nlinarith

end LinearPointwiseFull.ConditionalClipping

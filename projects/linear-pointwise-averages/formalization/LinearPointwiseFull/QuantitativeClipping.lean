module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic
public import LinearPointwiseFull.ExternalPublished

/-!
# Quantitative clipping and its polynomial degree bounds

The clipping and rounding estimates in this module are proved directly. The
polynomial approximation interface will specialize the separately registered
published Jackson theorem; no low-rank or pointwise-ergodic conclusion is an input.
-/

public section

open Filter Topology
open Asymptotics

namespace LinearPointwiseFull.QuantitativeClipping

/-- Clip a real number to the interval with endpoints `±δ⁻¹`. -/
@[expose] noncomputable def clip (δ t : ℝ) : ℝ :=
  min δ⁻¹ (max (-δ⁻¹) t)

theorem lipschitzWith_clip (δ : ℝ) : LipschitzWith 1 (clip δ) := by
  exact (LipschitzWith.id.const_max (-δ⁻¹)).const_min δ⁻¹

theorem continuous_clip (δ : ℝ) : Continuous (clip δ) :=
  (lipschitzWith_clip δ).continuous

theorem abs_clip_le (δ : ℝ) (hδ : 0 < δ) (t : ℝ) : |clip δ t| ≤ δ⁻¹ := by
  apply abs_le.mpr
  constructor
  · exact le_min (by have := inv_pos.mpr hδ; linarith) (le_max_left _ _)
  · exact min_le_left _ _

theorem clip_eq_self {δ t : ℝ} (h : |t| ≤ δ⁻¹) : clip δ t = t := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  simp only [clip, max_eq_right hlo, min_eq_right hhi]

/-- The elementary clipping error used before polynomial approximation. -/
theorem abs_sub_clip_le (δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    |t - clip δ t| ≤ δ * t ^ 2 := by
  have hi : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hmul : δ * δ⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hδ)
  by_cases hlo : t < -δ⁻¹
  · have hc : clip δ t = -δ⁻¹ := by
      simp only [clip, max_eq_left (le_of_lt hlo), min_eq_right (by linarith : -δ⁻¹ ≤ δ⁻¹)]
    rw [hc, abs_of_nonpos (by linarith : t - -δ⁻¹ ≤ 0)]
    have hdt : 1 ≤ δ * (-t) := by nlinarith
    have hprod := mul_le_mul_of_nonneg_right hdt (by linarith : 0 ≤ -t)
    nlinarith
  · by_cases hhi : δ⁻¹ < t
    · have hc : clip δ t = δ⁻¹ := by
        simp only [clip, max_eq_right (by linarith : -δ⁻¹ ≤ t), min_eq_left hhi.le]
      rw [hc, abs_of_nonneg (sub_nonneg.mpr hhi.le)]
      have hdt : 1 ≤ δ * t := by nlinarith
      have hprod := mul_le_mul_of_nonneg_right hdt (by linarith : 0 ≤ t)
      nlinarith
    · rw [clip_eq_self (abs_le.mpr ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩), sub_self, abs_zero]
      positivity

theorem abs_polynomial_le_of_clip_approximation {δ t : ℝ} (hδ : 0 < δ)
    (p : Polynomial ℝ) (hp : |clip δ t - p.eval t| ≤ δ) :
    |p.eval t| ≤ δ⁻¹ + δ := by
  have htri := abs_add_le (p.eval t - clip δ t) (clip δ t)
  rw [sub_add_cancel] at htri
  have herr : |p.eval t - clip δ t| ≤ δ := by simpa only [abs_sub_comm] using hp
  linarith [abs_clip_le δ hδ t]

theorem abs_sub_polynomial_le_of_clip_approximation {δ t : ℝ} (hδ : 0 < δ)
    (p : Polynomial ℝ) (hp : |clip δ t - p.eval t| ≤ δ) :
    |t - p.eval t| ≤ δ * t ^ 2 + δ := by
  have htri := abs_add_le (t - clip δ t) (clip δ t - p.eval t)
  rw [sub_add_sub_cancel] at htri
  linarith [abs_sub_clip_le δ hδ t]

/-- A positive integer degree with a one-unit cushion over the Jackson scale. -/
@[expose] noncomputable def approximationDegree (C A δ : ℝ) : ℕ :=
  ⌈C * A / δ⌉₊ + 1

theorem approximationDegree_pos (C A δ : ℝ) : 1 ≤ approximationDegree C A δ := by
  unfold approximationDegree
  omega

theorem approximationDegree_lower (C A δ : ℝ) :
    C * A / δ ≤ (approximationDegree C A δ : ℝ) := by
  have h := Nat.le_ceil (C * A / δ)
  unfold approximationDegree
  push_cast
  linarith

theorem approximationDegree_upper (C A δ : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hδ : 0 < δ) :
    (approximationDegree C A δ : ℝ) < C * A / δ + 2 := by
  have h := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hC hA) hδ.le)
  unfold approximationDegree
  push_cast
  linarith

theorem jackson_error_at_approximationDegree (C A δ : ℝ) (hδ : 0 < δ) :
    C * A / (approximationDegree C A δ : ℝ) ≤ δ := by
  have hn : (0 : ℝ) < approximationDegree C A δ := by
    exact_mod_cast approximationDegree_pos C A δ
  apply (div_le_iff₀ hn).mpr
  have h := (div_le_iff₀ hδ).mp (approximationDegree_lower C A δ)
  simpa only [mul_comm] using h

theorem approximationDegree_sqrt_bound (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (r : ℕ) (hr : 1 ≤ r) :
    (approximationDegree C (Real.sqrt r / δ) δ : ℝ) ≤
      (C / δ ^ 2 + 2) * Real.sqrt r := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hsqrt : 1 ≤ Real.sqrt r := (Real.one_le_sqrt).mpr hr'
  have hupper := approximationDegree_upper C (Real.sqrt r / δ) δ hC (by positivity) hδ
  have halg : C * (Real.sqrt r / δ) / δ = C / δ ^ 2 * Real.sqrt r := by ring
  rw [halg] at hupper
  nlinarith

/-- The positive logarithmic scale, including at `m = 0`. -/
@[expose] noncomputable def logScale (m : ℕ) : ℝ := 1 + Real.log m

/-- The slowly growing projection-rank budget used in the manuscript. -/
@[expose] noncomputable def rankBudget (m : ℕ) : ℕ :=
  ⌈logScale m ^ (3 / 2 : ℝ)⌉₊

theorem one_le_logScale (m : ℕ) : 1 ≤ logScale m := by
  have := Real.log_natCast_nonneg m
  unfold logScale
  linarith

theorem logScale_pos (m : ℕ) : 0 < logScale m :=
  lt_of_lt_of_le zero_lt_one (one_le_logScale m)

theorem one_le_rankBudget (m : ℕ) : 1 ≤ rankBudget m := by
  apply Nat.one_le_ceil_iff.mpr
  exact Real.rpow_pos_of_pos (logScale_pos m) _

theorem tendsto_logScale : Tendsto logScale atTop atTop := by
  exact tendsto_atTop_add_const_left atTop 1
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem tendsto_logScale_three_halves :
    Tendsto (fun m => logScale m ^ (3 / 2 : ℝ)) atTop atTop := by
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_logScale

theorem rankBudget_isEquivalent :
    (fun m => (rankBudget m : ℝ)) ~[atTop] (fun m => logScale m ^ (3 / 2 : ℝ)) := by
  exact isEquivalent_nat_ceil.comp_tendsto tendsto_logScale_three_halves

theorem sqrt_rankBudget_isBigO :
    (fun m => Real.sqrt (rankBudget m)) =O[atTop] (fun m => logScale m ^ (3 / 4 : ℝ)) := by
  have h := rankBudget_isEquivalent.isBigO.sqrt
    (Filter.Eventually.of_forall (fun m => Real.rpow_nonneg (logScale_pos m).le _))
  apply h.congr_right
  intro m
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (logScale_pos m).le]
  norm_num

theorem log_rankBudget_add_one_isLittleO :
    (fun m => Real.log ((rankBudget m : ℝ) + 1)) =o[atTop]
      (fun m => logScale m ^ (1 / 4 : ℝ)) := by
  have hnorm : Tendsto (fun m => ‖logScale m ^ (3 / 2 : ℝ)‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp tendsto_logScale_three_halves
  have heq := rankBudget_isEquivalent.add_const_of_norm_tendsto_atTop (c := (1 : ℝ)) hnorm
  have hlog := (heq.log tendsto_logScale_three_halves).isBigO
  have hlog' : (fun m => Real.log ((rankBudget m : ℝ) + 1)) =O[atTop]
      (fun m => (3 / 2 : ℝ) * Real.log (logScale m)) := by
    apply hlog.congr_right
    intro m
    exact Real.log_rpow (logScale_pos m) _
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto
    tendsto_logScale
  exact hlog'.trans_isLittleO (hsmall.const_mul_left (3 / 2 : ℝ))

/-- Any degree bounded by a fixed multiple of the square root of the rank
budget gives a subpolynomial monomial count. -/
theorem degree_log_rankBudget_isLittleO (D : ℕ → ℕ) (K : ℝ)
    (hD : ∀ᶠ m in atTop, (D m : ℝ) ≤ K * Real.sqrt (rankBudget m)) :
    (fun m => ((D m : ℝ) + 1) * Real.log ((rankBudget m : ℝ) + 1)) =o[atTop]
      (fun m => Real.log m) := by
  have hdegree : (fun m => (D m : ℝ) + 1) =O[atTop]
      (fun m => Real.sqrt (rankBudget m)) := by
    apply IsBigO.of_bound (K + 1)
    filter_upwards [hD] with m hm
    have hsqrt : 1 ≤ Real.sqrt (rankBudget m) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast one_le_rankBudget m)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith
  have hdegree' := hdegree.trans sqrt_rankBudget_isBigO
  have hprod := hdegree'.mul_isLittleO log_rankBudget_add_one_isLittleO
  have hprod' : (fun m => ((D m : ℝ) + 1) * Real.log ((rankBudget m : ℝ) + 1)) =o[atTop]
      logScale := by
    apply hprod.congr_right
    intro m
    rw [← Real.rpow_add (logScale_pos m)]
    norm_num
  have hlogtop : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hscale : logScale =O[atTop] (fun m : ℕ => Real.log m) :=
    ((IsEquivalent.refl (u := fun m : ℕ => Real.log m) (l := atTop)).const_add_of_norm_tendsto_atTop
      (c := (1 : ℝ)) (tendsto_norm_atTop_atTop.comp hlogtop)).isBigO
  exact hprod'.trans_isBigO hscale

/-- The exact logarithmic formulation of `((r_m+1)^(D_m+1)) = m^{o(1)}`. -/
theorem tendsto_log_monomial_count_div_log (D : ℕ → ℕ) (K : ℝ)
    (hD : ∀ᶠ m in atTop, (D m : ℝ) ≤ K * Real.sqrt (rankBudget m)) :
    Tendsto (fun m => Real.log (((rankBudget m + 1) ^ (D m + 1) : ℕ) : ℝ) /
      Real.log m) atTop (𝓝 0) := by
  have h := (degree_log_rankBudget_isLittleO D K hD).tendsto_div_nhds_zero
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow] using h

/-- The equivalent eventual power bound, for every fixed positive exponent. -/
theorem eventually_monomial_count_le_rpow (D : ℕ → ℕ) (K : ℝ)
    (hD : ∀ᶠ m in atTop, (D m : ℝ) ≤ K * Real.sqrt (rankBudget m))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, (((rankBudget m + 1) ^ (D m + 1) : ℕ) : ℝ) ≤ (m : ℝ) ^ ε := by
  have hbound := (degree_log_rankBudget_isLittleO D K hD).bound hε
  filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with m hm hm1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hrank : (0 : ℝ) < (((rankBudget m + 1) ^ (D m + 1) : ℕ) : ℝ) := by positivity
  apply (Real.log_le_log_iff hrank (Real.rpow_pos_of_pos hmpos ε)).mp
  rw [Real.log_rpow hmpos]
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow]
  have hlog : 0 ≤ Real.log ((rankBudget m : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (rankBudget m); linarith)
  have hprod : 0 ≤ ((D m : ℝ) + 1) * Real.log ((rankBudget m : ℝ) + 1) :=
    mul_nonneg (by positivity) hlog
  simpa only [Real.norm_eq_abs, abs_of_nonneg hprod,
    abs_of_nonneg (Real.log_natCast_nonneg m)] using hm

/-- Jackson's published Lipschitz approximation theorem, specialized to the
clipping function with the explicit rounded degree. This theorem depends on
the registered external input `Published.jackson_lipschitz_polynomial`. -/
theorem exists_clipping_polynomial :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ A : ℝ, 0 < A →
      ∃ p : Polynomial ℝ, p.natDegree ≤ approximationDegree C A δ ∧
        ∀ t : ℝ, |t| ≤ A → |clip δ t - p.eval t| ≤ δ := by
  obtain ⟨C, hC, hJackson⟩ := Published.jackson_lipschitz_polynomial
  refine ⟨C, hC, ?_⟩
  intro δ hδ A hA
  obtain ⟨p, hdegree, hp⟩ := hJackson A hA 1 (clip δ) (lipschitzWith_clip δ)
    (approximationDegree C A δ) (approximationDegree_pos C A δ)
  refine ⟨p, hdegree, ?_⟩
  intro t ht
  have herr : |clip δ t - p.eval t| ≤ C * A / (approximationDegree C A δ : ℝ) := by
    simpa only [NNReal.coe_one, mul_one] using hp t ht
  exact herr.trans (jackson_error_at_approximationDegree C A δ hδ)

/-- The manuscript's quantitative clipping polynomial: degree `O_δ(√r)`,
uniform approximation error `δ`, and a bound independent of `r`. -/
theorem exists_clipping_polynomial_degree_sqrt :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ r : ℕ, 1 ≤ r →
      ∃ p : Polynomial ℝ,
        (p.natDegree : ℝ) ≤ (C / δ ^ 2 + 2) * Real.sqrt r ∧
        ∀ t : ℝ, |t| ≤ Real.sqrt r / δ →
          |clip δ t - p.eval t| ≤ δ ∧ |p.eval t| ≤ δ⁻¹ + δ ∧
          |t - p.eval t| ≤ δ * t ^ 2 + δ := by
  obtain ⟨C, hC, hpoly⟩ := exists_clipping_polynomial
  refine ⟨C, hC, ?_⟩
  intro δ hδ r hr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hA : 0 < Real.sqrt r / δ := div_pos (Real.sqrt_pos.mpr hrpos) hδ
  obtain ⟨p, hdegree, hp⟩ := hpoly δ hδ (Real.sqrt r / δ) hA
  refine ⟨p, ?_, ?_⟩
  · have hcast : (p.natDegree : ℝ) ≤ approximationDegree C (Real.sqrt r / δ) δ := by
      exact_mod_cast hdegree
    exact hcast.trans (approximationDegree_sqrt_bound C δ (le_trans zero_le_one hC) hδ r hr)
  · intro t ht
    exact ⟨hp t ht, abs_polynomial_le_of_clip_approximation hδ p (hp t ht),
      abs_sub_polynomial_le_of_clip_approximation hδ p (hp t ht)⟩

/-- A polynomial at every averaging scale, with uniform clipped-test bounds
and a genuinely proved subpolynomial bound for the monomial count. The only
external input is the registered published Jackson theorem. -/
theorem exists_subpolynomial_clipping_family (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ p : ℕ → Polynomial ℝ,
      (∀ m, ((p m).natDegree : ℝ) ≤ K * Real.sqrt (rankBudget m)) ∧
      (∀ m t, |t| ≤ Real.sqrt (rankBudget m) / δ →
        |clip δ t - (p m).eval t| ≤ δ ∧ |(p m).eval t| ≤ δ⁻¹ + δ ∧
        |t - (p m).eval t| ≤ δ * t ^ 2 + δ) ∧
      Tendsto (fun m => Real.log (((rankBudget m + 1) ^ ((p m).natDegree + 1) : ℕ) : ℝ) /
        Real.log m) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
        (((rankBudget m + 1) ^ ((p m).natDegree + 1) : ℕ) : ℝ) ≤ (m : ℝ) ^ ε) := by
  obtain ⟨C, hC, hpoly⟩ := exists_clipping_polynomial_degree_sqrt
  choose p hp using fun m => hpoly δ hδ (rankBudget m) (one_le_rankBudget m)
  let K : ℝ := C / δ ^ 2 + 2
  have hK : 0 ≤ K := by
    have hC0 : 0 ≤ C := le_trans zero_le_one hC
    dsimp [K]
    positivity
  have hdegree : ∀ m, ((p m).natDegree : ℝ) ≤ K * Real.sqrt (rankBudget m) :=
    fun m => (hp m).1
  have hdegree' : ∀ᶠ m in atTop, ((p m).natDegree : ℝ) ≤ K * Real.sqrt (rankBudget m) :=
    Filter.Eventually.of_forall hdegree
  exact ⟨K, hK, p, hdegree, fun m => (hp m).2,
    tendsto_log_monomial_count_div_log (fun m => (p m).natDegree) K hdegree',
    fun ε hε => eventually_monomial_count_le_rpow (fun m => (p m).natDegree) K hdegree' ε hε⟩

end LinearPointwiseFull.QuantitativeClipping

#print axioms LinearPointwiseFull.QuantitativeClipping.abs_sub_clip_le
#print axioms LinearPointwiseFull.QuantitativeClipping.approximationDegree_sqrt_bound
#print axioms LinearPointwiseFull.QuantitativeClipping.tendsto_log_monomial_count_div_log
#print axioms LinearPointwiseFull.QuantitativeClipping.eventually_monomial_count_le_rpow
#print axioms LinearPointwiseFull.QuantitativeClipping.exists_subpolynomial_clipping_family

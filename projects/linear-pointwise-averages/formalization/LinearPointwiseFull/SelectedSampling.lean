module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import LinearPointwiseFull.QuantitativeClipping
public import Mathlib.Tactic

/-!
# Bounds for actual length-selection events

The first estimates integrate a nonnegative test restricted by an event in
the initial coordinate. They use the actual domination of the joint measure,
not independence of a selected length and its output. The scalar estimates
control countably many selection events by a summable residual budget.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace LinearPointwiseFull.SelectedSampling

section Sampling

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- A bounded joint density controls the integral sampled on an event of the
first coordinate. This is valid even when the coordinates are dependent. -/
theorem lintegral_event_test_le_of_joint_domination
    (μ : Measure X) (ν : Measure Y) (ω : Measure (X × Y)) [SFinite ν]
    (C : ℝ≥0∞) (hω : ω ≤ C • μ.prod ν)
    (E : Set X) (hE : MeasurableSet E) (B : Y → ℝ≥0∞) (hB : Measurable B) :
    (∫⁻ z, E.indicator 1 z.1 * B z.2 ∂ω) ≤
      C * μ E * ∫⁻ y, B y ∂ν := by
  calc
    _ ≤ ∫⁻ z, E.indicator 1 z.1 * B z.2 ∂(C • μ.prod ν) :=
      lintegral_mono' hω (le_refl _)
    _ = C * (∫⁻ x, E.indicator 1 x ∂μ) * ∫⁻ y, B y ∂ν := by
      rw [lintegral_smul_measure,
        lintegral_prod_mul (f := E.indicator (1 : X → ℝ≥0∞)) (g := B)
          (measurable_one.indicator hE).aemeasurable hB.aemeasurable]
      simp only [smul_eq_mul, mul_assoc]
    _ = _ := by rw [lintegral_indicator_one hE]

/-- The same bound on the original system, with its genuine coordinate maps. -/
theorem lintegral_selected_event_le
    (m : Measure Z) (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (x₀ : Z → X) (x₁ : Z → Y) (hx₀ : Measurable x₀) (hx₁ : Measurable x₁)
    (C : ℝ≥0∞) (hjoint : m.map (fun z => (x₀ z, x₁ z)) ≤ C • μ.prod ν)
    (E : Set X) (hE : MeasurableSet E) (B : Y → ℝ≥0∞) (hB : Measurable B) :
    (∫⁻ z, E.indicator 1 (x₀ z) * B (x₁ z) ∂m) ≤
      C * μ E * ∫⁻ y, B y ∂ν := by
  have ht : Measurable (fun v : X × Y => E.indicator (1 : X → ℝ≥0∞) v.1 * B v.2) :=
    ((measurable_const.indicator hE).comp measurable_fst).mul (hB.comp measurable_snd)
  rw [← lintegral_map ht (hx₀.prodMk hx₁)]
  exact lintegral_event_test_le_of_joint_domination μ ν _ C hjoint E hE B hB

/-- Summing eventwise estimates needs only the integrated tail bound on B,
and the total mass of the events. No fibrewise rate of convergence is used. -/
theorem sum_selected_event_tests_le
    {ι : Type*} (s : Finset ι) (μ : Measure X) (ν : Measure Y)
    (ω : Measure (X × Y)) [SFinite ν]
    (C M : ℝ≥0∞) (hω : ω ≤ C • μ.prod ν)
    (E : ι → Set X) (hE : ∀ i, MeasurableSet (E i))
    (B : ι → Y → ℝ≥0∞) (hB : ∀ i, Measurable (B i))
    (hmean : ∀ i ∈ s, (∫⁻ y, B i y ∂ν) ≤ M)
    (hmass : ∑ i ∈ s, μ (E i) ≤ 1) :
    (∑ i ∈ s, ∫⁻ z, (E i).indicator 1 z.1 * B i z.2 ∂ω) ≤ C * M := by
  calc
    _ ≤ ∑ i ∈ s, C * μ (E i) * M := by
      apply Finset.sum_le_sum
      intro i hi
      apply (lintegral_event_test_le_of_joint_domination μ ν ω C hω (E i) (hE i)
        (B i) (hB i)).trans
      gcongr
      exact hmean i hi
    _ = C * (∑ i ∈ s, μ (E i)) * M := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ C * 1 * M := by gcongr
    _ = C * M := by rw [mul_one]

/-- The countable event version, proved through finite partial sums. -/
theorem tsum_selected_event_tests_le
    {ι : Type*} (μ : Measure X) (ν : Measure Y)
    (ω : Measure (X × Y)) [SFinite ν]
    (C M : ℝ≥0∞) (hω : ω ≤ C • μ.prod ν)
    (E : ι → Set X) (hE : ∀ i, MeasurableSet (E i))
    (B : ι → Y → ℝ≥0∞) (hB : ∀ i, Measurable (B i))
    (hmean : ∀ i, (∫⁻ y, B i y ∂ν) ≤ M)
    (hmass : ∑' i, μ (E i) ≤ 1) :
    (∑' i, ∫⁻ z, (E i).indicator 1 z.1 * B i z.2 ∂ω) ≤ C * M := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  apply sum_selected_event_tests_le s μ ν ω C M hω E hE B hB
  · intro i hi
    exact hmean i
  · exact (ENNReal.summable.sum_le_tsum s (fun i hi => by positivity)).trans hmass

/-- An integrated null sequence has a vanishing tail envelope. -/
theorem tendsto_tail_sup_zero (b : ℕ → ℝ≥0∞)
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun l => ⨆ n ≥ l, b n) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hb ε hε)
  filter_upwards [eventually_ge_atTop N] with l hl
  exact iSup_le fun n => iSup_le fun hn => hN n (hl.trans hn)

/-- Integrated convergence is sufficient even with a different countable
partition and length choice at every stage. The lengths depend on the initial
coordinate only, through the measurable sets E, and their lower cutoff diverges. -/
theorem tendsto_selected_event_tests_zero
    {ι : Type*} (μ : Measure X) (ν : Measure Y)
    (ω : Measure (X × Y)) [SFinite ν]
    (C : ℝ≥0∞) (hC : C ≠ ∞) (hω : ω ≤ C • μ.prod ν)
    (E : ℕ → ι → Set X) (hE : ∀ l i, MeasurableSet (E l i))
    (hmass : ∀ l, ∑' i, μ (E l i) ≤ 1)
    (B : ℕ → Y → ℝ≥0∞) (hB : ∀ n, Measurable (B n))
    (hmean : Tendsto (fun n => ∫⁻ y, B n y ∂ν) atTop (𝓝 0))
    (L : ℕ → ι → ℕ) (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hL : ∀ l i, q l ≤ L l i) :
    Tendsto (fun l => ∑' i,
      ∫⁻ z, (E l i).indicator 1 z.1 * B (L l i) z.2 ∂ω) atTop (𝓝 0) := by
  have htail := (tendsto_tail_sup_zero (fun n => ∫⁻ y, B n y ∂ν) hmean).comp hq
  have hbound : Tendsto
      (fun l => C * ⨆ n ≥ q l, ∫⁻ y, B n y ∂ν) atTop (𝓝 0) := by
    have hmul := ENNReal.Tendsto.const_mul htail (Or.inr hC)
    rw [mul_zero] at hmul
    exact hmul
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
  · intro l
    positivity
  · intro l
    apply tsum_selected_event_tests_le μ ν ω C _ hω (E l) (hE l)
      (fun i => B (L l i)) (fun i => hB (L l i)) _ (hmass l)
    intro i
    exact le_iSup_of_le (L l i) (le_iSup_of_le (hL l i) le_rfl)

end Sampling

section CountableResidual

variable {ι : Type*}

/-- Cauchy--Schwarz over any finite collection of length events. -/
theorem sum_sqrt_weighted_le
    (s : Finset ι) (p b : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, 0 ≤ b i)
    (hmass : ∑ i ∈ s, p i ≤ 1) :
    (∑ i ∈ s, Real.sqrt (p i * b i)) ≤ Real.sqrt (∑ i ∈ s, b i) := by
  calc
    _ = ∑ i ∈ s, Real.sqrt (p i) * Real.sqrt (b i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Real.sqrt_mul (hp i) (b i)
    _ ≤ Real.sqrt (∑ i ∈ s, p i) * Real.sqrt (∑ i ∈ s, b i) :=
      Real.sum_sqrt_mul_sqrt_le s hp hb
    _ ≤ 1 * Real.sqrt (∑ i ∈ s, b i) := by
      gcongr
      exact (Real.sqrt_le_sqrt hmass).trans_eq (Real.sqrt_one)
    _ = _ := one_mul _

/-- A countable sum of event residuals is controlled by the total inverse-rank
budget. Both nonnegativity and the finite-mass condition are explicit. -/
theorem tsum_sqrt_weighted_le
    (p b : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, 0 ≤ b i)
    (hmass : ∀ s : Finset ι, ∑ i ∈ s, p i ≤ 1) (hsum : Summable b) :
    (∑' i, Real.sqrt (p i * b i)) ≤ Real.sqrt (∑' i, b i) := by
  apply Real.tsum_le_of_sum_le (fun i => Real.sqrt_nonneg _) 
  intro s
  exact (sum_sqrt_weighted_le s p b hp hb (hmass s)).trans
    (Real.sqrt_le_sqrt (hsum.sum_le_tsum s (fun i hi => hb i)))

/-- The residual bound tends to zero uniformly for arbitrary changing length
probabilities of mass at most one, once the inverse-rank budget is summable. -/
theorem tendsto_tsum_sqrt_selected_tail
    (p : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (hp : ∀ l k, 0 ≤ p l k) (hb : ∀ k, 0 ≤ b k)
    (hmass : ∀ l (s : Finset ℕ), ∑ k ∈ s, p l k ≤ 1)
    (hsum : Summable b) :
    Tendsto (fun l => ∑' k, Real.sqrt (p l k * b (k + l))) atTop (𝓝 0) := by
  apply squeeze_zero (fun l => tsum_nonneg (fun k => Real.sqrt_nonneg _))
  · intro l
    exact tsum_sqrt_weighted_le (p l) (fun k => b (k + l))
      (hp l) (fun k => hb (k + l)) (hmass l)
      ((summable_nat_add_iff l).mpr hsum)
  · have ht : Tendsto (fun l : ℕ => ∑' k : ℕ, b (k + l)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_sum_nat_add b
    have hs := (Real.continuous_sqrt.tendsto 0).comp ht
    rw [Real.sqrt_zero] at hs
    exact hs

end CountableResidual

section DyadicBudget

open QuantitativeClipping

/-- The degree/rank budget from the repeated-observation lemma has summable
reciprocals along any family with an eventual linear lower bound on log length. -/
theorem summable_inverse_rankBudget_of_log_lower
    (m : ℕ → ℕ) (a : ℝ) (ha : 0 < a)
    (hlower : ∀ᶠ k : ℕ in atTop, a * (k : ℝ) ≤ logScale (m k)) :
    Summable (fun k => 1 / (rankBudget (m k) : ℝ)) := by
  have hp : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  apply (hp.mul_left (1 / a ^ (3 / 2 : ℝ))).of_norm_bounded_eventually_nat
  filter_upwards [hlower, eventually_ge_atTop 1] with k hk hk1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hr : 0 < (rankBudget (m k) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (one_le_rankBudget (m k)))
  have hbudget : (a * (k : ℝ)) ^ (3 / 2 : ℝ) ≤ (rankBudget (m k) : ℝ) := by
    exact (Real.rpow_le_rpow (mul_nonneg ha.le hkpos.le) hk (by norm_num)).trans
      (Nat.le_ceil _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 1 / (a * (k : ℝ)) ^ (3 / 2 : ℝ) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (mul_pos ha hkpos) _) hbudget
    _ = _ := by rw [Real.mul_rpow ha.le hkpos.le, one_div_mul_one_div]

/-- The actual block length after splitting a selected continuous length into
time-h pieces. The finite dyadic grid has c >= 1. -/
noncomputable def dyadicBlockLength (c h : ℝ) (k : ℕ) : ℕ :=
  ⌊c * (2 : ℝ) ^ k / h⌋₊

theorem eventually_logScale_dyadicBlockLength_lower
    (c h : ℝ) (hc : 1 ≤ c) (hh : 0 < h) :
    ∀ᶠ k : ℕ in atTop,
      (Real.log 2 / 2) * (k : ℝ) ≤ logScale (dyadicBlockLength c h k) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp : Tendsto (fun k : ℕ => (2 : ℝ) ^ k / h) atTop atTop := by
    simpa only [div_eq_mul_inv] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
        (inv_pos.mpr hh)
  have hlinear : Tendsto (fun k : ℕ => (Real.log 2 / 2) * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos hlog (by norm_num))
  filter_upwards [hexp.eventually (eventually_ge_atTop 2),
    hlinear.eventually (eventually_ge_atTop (Real.log (2 * h)))] with k hk hklog
  have hpow : 0 < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hscale : (2 : ℝ) ^ k / h ≤ c * (2 : ℝ) ^ k / h := by
    gcongr
    simpa using hc
  have hfloor := Nat.sub_one_lt_floor (c * (2 : ℝ) ^ k / h)
  have hbound : (2 : ℝ) ^ k / (2 * h) ≤ (dyadicBlockLength c h k : ℝ) := by
    dsimp [dyadicBlockLength]
    have hid : (2 : ℝ) ^ k / (2 * h) = ((2 : ℝ) ^ k / h) / 2 := by ring
    rw [hid]
    linarith
  have hlogbound := Real.log_le_log (div_pos hpow (mul_pos (by norm_num) hh)) hbound
  rw [Real.log_div (ne_of_gt hpow) (ne_of_gt (mul_pos (by norm_num) hh)),
    Real.log_pow] at hlogbound
  dsimp [logScale]
  nlinarith

/-- Inverse ranks for the actual dyadic block lengths are summable. -/
theorem summable_inverse_rankBudget_dyadicBlockLength
    (c h : ℝ) (hc : 1 ≤ c) (hh : 0 < h) :
    Summable (fun k => 1 / (rankBudget (dyadicBlockLength c h k) : ℝ)) := by
  exact summable_inverse_rankBudget_of_log_lower _ _
    (div_pos (Real.log_pos (by norm_num)) (by norm_num))
    (eventually_logScale_dyadicBlockLength_lower c h hc hh)

/-- For any finite dyadic grid and any changing event probabilities, the actual
residual series in the selected-law proof tends to zero. -/
theorem tendsto_finiteGrid_selected_residual
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (h : ℝ)
    (hc : ∀ i, 1 ≤ c i) (hh : 0 < h)
    (p : ℕ → ι → ℕ → ℝ) (hp : ∀ l i k, 0 ≤ p l i k)
    (hmass : ∀ l i (s : Finset ℕ), ∑ k ∈ s, p l i k ≤ 1) :
    Tendsto (fun l => ∑ i, ∑' k,
      Real.sqrt (p l i k / (rankBudget (dyadicBlockLength (c i) h (k + l)) : ℝ)))
      atTop (𝓝 0) := by
  have hconv (i : ι) :
      Tendsto (fun l => ∑' k,
        Real.sqrt (p l i k / (rankBudget (dyadicBlockLength (c i) h (k + l)) : ℝ)))
        atTop (𝓝 0) := by
    simpa only [one_div, div_eq_mul_inv, one_mul] using
      tendsto_tsum_sqrt_selected_tail (fun l k => p l i k)
        (fun k => 1 / (rankBudget (dyadicBlockLength (c i) h k) : ℝ))
        (fun l k => hp l i k) (fun k => by positivity)
        (fun l s => hmass l i s)
        (summable_inverse_rankBudget_dyadicBlockLength (c i) h (hc i) hh)
  simpa using tendsto_finsetSum Finset.univ (fun i hi => hconv i)

end DyadicBudget

end LinearPointwiseFull.SelectedSampling

module

public import LinearPointwiseFull.SelectedSampling
public import LinearPointwiseFull.ConditionalJoinings
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Integrating the countable selected residual

The finite dyadic-grid residual is a genuinely summable measurable series.
Its bound is uniform in the parameter point because only the total event
mass enters Cauchy--Schwarz. The summable inverse-rank tails therefore give
vanishing after integration over any finite parameter measure.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace LinearPointwiseFull.IntegratedResidual

open SelectedSampling QuantitativeClipping

theorem summable_sqrt_weighted (p b : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hb : ∀ k, 0 ≤ b k)
    (hmass : ∀ s : Finset ℕ, ∑ k ∈ s, p k ≤ 1) (hsum : Summable b) :
    Summable (fun k => Real.sqrt (p k * b k)) := by
  apply summable_of_sum_le (fun k => Real.sqrt_nonneg _) (c := Real.sqrt (∑' k, b k))
  intro s
  exact (sum_sqrt_weighted_le s p b hp hb (hmass s)).trans
    (Real.sqrt_le_sqrt (hsum.sum_le_tsum s (fun k _ => hb k)))

theorem measurable_sqrt_weighted_series {Z : Type*} [MeasurableSpace Z]
    (p : ℕ → Z → ℝ) (hpm : ∀ k, Measurable (p k))
    (b : ℕ → ℝ) (hp : ∀ k z, 0 ≤ p k z) (hb : ∀ k, 0 ≤ b k)
    (hmass : ∀ z (s : Finset ℕ), ∑ k ∈ s, p k z ≤ 1) (hsum : Summable b) :
    Measurable (fun z => ∑' k, Real.sqrt (p k z * b k)) := by
  apply measurable_of_tendsto_metrizable
    (f := fun n z => ∑ k ∈ Finset.range n, Real.sqrt (p k z * b k))
  · intro n
    exact Finset.measurable_sum (Finset.range n)
      (fun k _ => Real.continuous_sqrt.measurable.comp ((hpm k).mul_const (b k)))
  · apply tendsto_pi_nhds.mpr
    intro z
    exact (summable_sqrt_weighted (fun k => p k z) b (fun k => hp k z) hb
      (hmass z) hsum).hasSum.tendsto_sum_nat

noncomputable def finiteGridEnvelope {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (h : ℝ) (l : ℕ) : ℝ :=
  ∑ i, Real.sqrt (∑' k : ℕ,
    1 / (rankBudget (dyadicBlockLength (c i) h (k + l)) : ℝ))

noncomputable def finiteGridResidual {ι Z : Type*} [Fintype ι]
    (c : ι → ℝ) (h : ℝ) (p : ℕ → ι → ℕ → Z → ℝ) (l : ℕ) (z : Z) : ℝ :=
  ∑ i, ∑' k : ℕ,
    Real.sqrt (p l i k z / (rankBudget (dyadicBlockLength (c i) h (k + l)) : ℝ))

theorem finiteGridResidual_nonneg {ι Z : Type*} [Fintype ι]
    (c : ι → ℝ) (h : ℝ) (p : ℕ → ι → ℕ → Z → ℝ) (l : ℕ) (z : Z) :
    0 ≤ finiteGridResidual c h p l z :=
  Finset.sum_nonneg (fun _ _ => tsum_nonneg (fun _ => Real.sqrt_nonneg _))

theorem finiteGridResidual_le_envelope {ι Z : Type*} [Fintype ι]
    (c : ι → ℝ) (h : ℝ) (hc : ∀ i, 1 ≤ c i) (hh : 0 < h)
    (p : ℕ → ι → ℕ → Z → ℝ) (hp : ∀ l i k z, 0 ≤ p l i k z)
    (hmass : ∀ l i z (s : Finset ℕ), ∑ k ∈ s, p l i k z ≤ 1)
    (l : ℕ) (z : Z) : finiteGridResidual c h p l z ≤ finiteGridEnvelope c h l := by
  apply Finset.sum_le_sum
  intro i _
  simpa only [one_div, div_eq_mul_inv, one_mul] using
    tsum_sqrt_weighted_le (fun k => p l i k z)
      (fun k => 1 / (rankBudget (dyadicBlockLength (c i) h (k + l)) : ℝ))
      (fun k => hp l i k z) (fun k => by positivity) (hmass l i z)
      ((summable_nat_add_iff l).mpr
        (summable_inverse_rankBudget_dyadicBlockLength (c i) h (hc i) hh))

theorem measurable_finiteGridResidual {ι Z : Type*} [Fintype ι] [MeasurableSpace Z]
    (c : ι → ℝ) (h : ℝ) (hc : ∀ i, 1 ≤ c i) (hh : 0 < h)
    (p : ℕ → ι → ℕ → Z → ℝ) (hpm : ∀ l i k, Measurable (p l i k))
    (hp : ∀ l i k z, 0 ≤ p l i k z)
    (hmass : ∀ l i z (s : Finset ℕ), ∑ k ∈ s, p l i k z ≤ 1) (l : ℕ) :
    Measurable (finiteGridResidual c h p l) := by
  apply Finset.measurable_sum
  intro i _
  simpa only [one_div, div_eq_mul_inv, one_mul] using
    measurable_sqrt_weighted_series (p l i) (hpm l i)
      (fun k => 1 / (rankBudget (dyadicBlockLength (c i) h (k + l)) : ℝ))
      (hp l i) (fun k => by positivity) (hmass l i)
      ((summable_nat_add_iff l).mpr
        (summable_inverse_rankBudget_dyadicBlockLength (c i) h (hc i) hh))

theorem finiteGridEnvelope_tendsto_zero {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (h : ℝ) :
    Tendsto (finiteGridEnvelope c h) atTop (𝓝 0) := by
  have hi (i : ι) : Tendsto (fun l : ℕ => Real.sqrt (∑' k : ℕ,
      1 / (rankBudget (dyadicBlockLength (c i) h (k + l)) : ℝ))) atTop (𝓝 0) := by
    have ht := tendsto_sum_nat_add (fun k =>
      1 / (rankBudget (dyadicBlockLength (c i) h k) : ℝ))
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp ht
  change Tendsto (fun l => ∑ i, Real.sqrt (∑' k : ℕ,
    1 / (rankBudget (dyadicBlockLength (c i) h (k + l)) : ℝ))) atTop (𝓝 0)
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => hi i)

/-- The exact countable residual can be integrated over the parameter
measure, and still tends to zero. Its probabilities may vary with that
parameter and with the selected stage. -/
theorem integral_finiteGridResidual_tendsto_zero
    {ι Z : Type*} [Fintype ι] [MeasurableSpace Z]
    (ν : Measure Z) [IsFiniteMeasure ν]
    (c : ι → ℝ) (h : ℝ) (hc : ∀ i, 1 ≤ c i) (hh : 0 < h)
    (p : ℕ → ι → ℕ → Z → ℝ) (hpm : ∀ l i k, Measurable (p l i k))
    (hp : ∀ l i k z, 0 ≤ p l i k z)
    (hmass : ∀ l i z (s : Finset ℕ), ∑ k ∈ s, p l i k z ≤ 1) :
    Tendsto (fun l => ∫ z, finiteGridResidual c h p l z ∂ν) atTop (𝓝 0) := by
  have hsmall : ∀ᶠ l in atTop, finiteGridEnvelope c h l < 1 :=
    (tendsto_order.mp (finiteGridEnvelope_tendsto_zero c h)).2 1 (by norm_num)
  have hmeas : ∀ᶠ l in atTop, AEStronglyMeasurable (finiteGridResidual c h p l) ν :=
    Filter.Eventually.of_forall (fun l =>
      (measurable_finiteGridResidual c h hc hh p hpm hp hmass l).aestronglyMeasurable)
  have hbound : ∃ C : ℝ, ∀ᶠ l in atTop,
      ∀ᵐ z ∂ν, ‖finiteGridResidual c h p l z‖ ≤ C := by
    refine ⟨1, ?_⟩
    filter_upwards [hsmall] with l hl
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (finiteGridResidual_nonneg c h p l z)]
    exact (finiteGridResidual_le_envelope c h hc hh p hp hmass l z).trans hl.le
  have hlim : ∀ᵐ z ∂ν,
      Tendsto (fun l => finiteGridResidual c h p l z) atTop (𝓝 (0 : ℝ)) := by
    apply Filter.Eventually.of_forall
    intro z
    exact squeeze_zero (fun l => finiteGridResidual_nonneg c h p l z)
      (fun l => finiteGridResidual_le_envelope c h hc hh p hp hmass l z)
      (finiteGridEnvelope_tendsto_zero c h)
  simpa only [integral_zero] using
    tendsto_integral_filter_of_norm_le_const hmeas hbound hlim

/-- Finite sums of the real masses of disjoint measurable events are
bounded by one under the actual probability measure. -/
theorem sum_real_event_masses_le_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet (E k))
    (hdisj : Pairwise (fun j k => Disjoint (E j) (E k))) (s : Finset ℕ) :
    (∑ k ∈ s, (μ (E k)).toReal) ≤ 1 := by
  have hle : (∑ k ∈ s, μ (E k)) ≤ 1 := by
    simpa only [measure_univ] using
      (sum_measure_le_measure_univ (μ := μ) (s := s)
        (fun k _ => (hE k).nullMeasurableSet)
        (fun j _ k _ hjk => (hdisj hjk).aedisjoint))
  rw [← ENNReal.toReal_sum (fun k _ => measure_ne_top μ (E k))]
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) hle

/-- The probabilities in the integrated residual may be the actual
conditional masses of the selected events. Their measurability and total
mass bounds are derived here from the Markov kernel and the event partition. -/
theorem integral_conditional_event_residual_tendsto_zero
    {ι Z Ω : Type*} [Fintype ι] [MeasurableSpace Z] [MeasurableSpace Ω]
    (ν : Measure Z) [IsFiniteMeasure ν] (K : Kernel Z Ω) [IsMarkovKernel K]
    (c : ι → ℝ) (h : ℝ) (hc : ∀ i, 1 ≤ c i) (hh : 0 < h)
    (E : ℕ → ι → ℕ → Set Ω) (hE : ∀ l i k, MeasurableSet (E l i k))
    (hdisj : ∀ l i, Pairwise (fun j k => Disjoint (E l i j) (E l i k))) :
    Tendsto (fun l => ∫ z,
      finiteGridResidual c h (fun l i k z => (K z (E l i k)).toReal) l z ∂ν)
      atTop (𝓝 0) := by
  apply integral_finiteGridResidual_tendsto_zero ν c h hc hh
  · intro l i k
    exact (Kernel.measurable_coe K (hE l i k)).ennreal_toReal
  · intro l i k z
    exact ENNReal.toReal_nonneg
  · intro l i z s
    exact sum_real_event_masses_le_one (K z) (E l i) (hE l i) (hdisj l i) s

end LinearPointwiseFull.IntegratedResidual

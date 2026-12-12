module

public import LinearPointwiseFull.IntegratedResidual

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace LinearPointwiseFull.SelectedResidualBounds

open SelectedSampling QuantitativeClipping IntegratedResidual

variable {ι Z : Type*} [Fintype ι] [MeasurableSpace Z]

theorem summable_grid_residual
    (c : ι → ℝ) (h : ℝ) (hc : ∀ i, 1 ≤ c i) (hh : 0 < h)
    (p : ℕ → ι → ℕ → Z → ℝ) (hp : ∀ l i k z, 0 ≤ p l i k z)
    (hmass : ∀ l i z (s : Finset ℕ), ∑ k ∈ s, p l i k z ≤ 1)
    (l : ℕ) (i : ι) (z : Z) :
    Summable (fun k : ℕ => Real.sqrt
      (p l i k z / (rankBudget (dyadicBlockLength (c i) h (k + l)) : ℝ))) := by
  simpa only [one_div, div_eq_mul_inv, one_mul] using
    summable_sqrt_weighted (fun k => p l i k z)
      (fun k => 1 / (rankBudget (dyadicBlockLength (c i) h (k + l)) : ℝ))
      (fun k => hp l i k z) (fun k => by positivity) (hmass l i z)
      ((summable_nat_add_iff l).mpr
        (summable_inverse_rankBudget_dyadicBlockLength (c i) h (hc i) hh))

theorem ofReal_finiteGridResidual
    (c : ι → ℝ) (h : ℝ) (hc : ∀ i, 1 ≤ c i) (hh : 0 < h)
    (p : ℕ → ι → ℕ → Z → ℝ) (hp : ∀ l i k z, 0 ≤ p l i k z)
    (hmass : ∀ l i z (s : Finset ℕ), ∑ k ∈ s, p l i k z ≤ 1)
    (l : ℕ) (z : Z) :
    ENNReal.ofReal (finiteGridResidual c h p l z) =
      ∑' a : ι × ℕ, ENNReal.ofReal (Real.sqrt
        (p l a.1 a.2 z / (rankBudget (dyadicBlockLength (c a.1) h (a.2 + l)) : ℝ))) := by
  rw [ENNReal.tsum_prod', tsum_fintype, finiteGridResidual]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => tsum_nonneg (fun k => Real.sqrt_nonneg _))]
  apply Finset.sum_congr rfl
  intro i _
  exact ENNReal.ofReal_tsum_of_nonneg (fun k => Real.sqrt_nonneg _)
    (summable_grid_residual c h hc hh p hp hmass l i z)

theorem integrable_finiteGridResidual
    (ν : Measure Z) [IsFiniteMeasure ν]
    (c : ι → ℝ) (h : ℝ) (hc : ∀ i, 1 ≤ c i) (hh : 0 < h)
    (p : ℕ → ι → ℕ → Z → ℝ) (hpm : ∀ l i k, Measurable (p l i k))
    (hp : ∀ l i k z, 0 ≤ p l i k z)
    (hmass : ∀ l i z (s : Finset ℕ), ∑ k ∈ s, p l i k z ≤ 1) (l : ℕ) :
    Integrable (finiteGridResidual c h p l) ν := by
  apply Integrable.of_bound
    (measurable_finiteGridResidual c h hc hh p hpm hp hmass l).aestronglyMeasurable
    (finiteGridEnvelope c h l)
  apply ae_of_all
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (finiteGridResidual_nonneg c h p l z)]
  exact finiteGridResidual_le_envelope c h hc hh p hp hmass l z

/-- Tonelli's theorem applies to the genuine nonnegative countable
residual.  The real series is summable, so conversion to ENNReal preserves
its value rather than relying on a default value of a divergent sum. -/
theorem tsum_lintegral_residual_eq
    (ν : Measure Z) [IsFiniteMeasure ν]
    (c : ι → ℝ) (h : ℝ) (hc : ∀ i, 1 ≤ c i) (hh : 0 < h)
    (p : ℕ → ι → ℕ → Z → ℝ) (hpm : ∀ l i k, Measurable (p l i k))
    (hp : ∀ l i k z, 0 ≤ p l i k z)
    (hmass : ∀ l i z (s : Finset ℕ), ∑ k ∈ s, p l i k z ≤ 1) (l : ℕ) :
    (∑' a : ι × ℕ, ∫⁻ z, ENNReal.ofReal (Real.sqrt
      (p l a.1 a.2 z / (rankBudget (dyadicBlockLength (c a.1) h (a.2 + l)) : ℝ))) ∂ν) =
      ENNReal.ofReal (∫ z, finiteGridResidual c h p l z ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_finiteGridResidual ν c h hc hh p hpm hp hmass l)
    (ae_of_all _ (finiteGridResidual_nonneg c h p l))]
  simp_rw [ofReal_finiteGridResidual c h hc hh p hp hmass]
  symm
  apply lintegral_tsum
  intro a
  exact (Real.continuous_sqrt.measurable.comp
    ((hpm l a.1 a.2).div_const _)).ennreal_ofReal.aemeasurable

theorem tsum_lintegral_residual_tendsto_zero
    (ν : Measure Z) [IsFiniteMeasure ν]
    (c : ι → ℝ) (h : ℝ) (hc : ∀ i, 1 ≤ c i) (hh : 0 < h)
    (p : ℕ → ι → ℕ → Z → ℝ) (hpm : ∀ l i k, Measurable (p l i k))
    (hp : ∀ l i k z, 0 ≤ p l i k z)
    (hmass : ∀ l i z (s : Finset ℕ), ∑ k ∈ s, p l i k z ≤ 1) :
    Tendsto (fun l => ∑' a : ι × ℕ, ∫⁻ z, ENNReal.ofReal (Real.sqrt
      (p l a.1 a.2 z / (rankBudget (dyadicBlockLength (c a.1) h (a.2 + l)) : ℝ))) ∂ν)
      atTop (𝓝 0) := by
  simp_rw [tsum_lintegral_residual_eq ν c h hc hh p hpm hp hmass]
  have ht := (ENNReal.continuous_ofReal.tendsto 0).comp
    (integral_finiteGridResidual_tendsto_zero ν c h hc hh p hpm hp hmass)
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using ht

theorem conditional_event_residual_tendsto_zero
    {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Z) [IsFiniteMeasure ν] (K : Kernel Z Y) [IsMarkovKernel K]
    (c : ι → ℝ) (h : ℝ) (hc : ∀ i, 1 ≤ c i) (hh : 0 < h)
    (E : ℕ → ι → ℕ → Set Y) (hE : ∀ l i k, MeasurableSet (E l i k))
    (hdisj : ∀ l i, Pairwise (fun j k => Disjoint (E l i j) (E l i k))) :
    Tendsto (fun l => ∑' a : ι × ℕ, ∫⁻ z, ENNReal.ofReal (Real.sqrt
      ((K z (E l a.1 a.2)).toReal /
        (rankBudget (dyadicBlockLength (c a.1) h (a.2 + l)) : ℝ))) ∂ν)
      atTop (𝓝 0) := by
  apply tsum_lintegral_residual_tendsto_zero ν c h hc hh
    (fun l i k z => (K z (E l i k)).toReal)
  · intro l i k
    exact (Kernel.measurable_coe K (hE l i k)).ennreal_toReal
  · intro l i k z
    exact ENNReal.toReal_nonneg
  · intro l i z s
    exact sum_real_event_masses_le_one (K z) (E l i) (hE l i) (hdisj l i) s

end LinearPointwiseFull.SelectedResidualBounds

module

public import LinearPointwiseFull.OriginalOutputSampling
public import LinearPointwiseFull.SelectedEventSum
public import LinearPointwiseFull.DiscreteEnvelope
public import LinearPointwiseFull.SelectedBlocks

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

namespace LinearPointwiseFull.SelectedIntegralConvergence

open AdmissibleGeometry ConditionalJoinings SelectedSampling QuantitativeClipping
open SelectedEventSum SelectedBlocks DiscreteEnvelope

variable {X Z Y B ι C : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι] [Fintype C]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
  (T : X ≃ᵐ X) (G : Geometry μ π T Y B ι)

/-- The independent-sampling error in Section 6 is summable along every
dyadic sequence of lengths. Its bound does not involve the event mass. -/
theorem summable_row_error (c h : ℝ) (hc : 1 ≤ c) (hh : 0 < h) :
    Summable (fun k => 1 / ((rowCount (dyadicBlockLength c h k) : ℝ) + 1)) := by
  let a : ℝ := Real.log 2 / 2
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hp : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  apply (hp.mul_left (1 / a ^ 2)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_logScale_dyadicBlockLength_lower c h hc hh,
    eventually_gt_atTop (0 : ℕ)] with k hk hk0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hle : (a * (k : ℝ)) ^ 2 ≤ (rowCount (dyadicBlockLength c h k) : ℝ) := by
    exact (pow_le_pow_left₀ (mul_pos ha hk').le hk 2).trans (Nat.le_ceil _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 1 / (a * (k : ℝ)) ^ 2 := one_div_le_one_div_of_le
      (by positivity) (hle.trans (le_add_of_nonneg_right zero_le_one))
    _ = _ := by rw [mul_pow, one_div_mul_one_div]

theorem row_error_tendsto_zero (c : C → ℝ) (h : ℝ) (hc : ∀ i, 1 ≤ c i) (hh : 0 < h) :
    Tendsto (fun l : ℕ => ∑' a : C × ℕ, ENNReal.ofReal
      (1 / ((rowCount (dyadicBlockLength (c a.1) h (a.2 + l)) : ℝ) + 1))) atTop (𝓝 0) := by
  have htail (i : C) : Tendsto (fun l : ℕ => ∑' k : ℕ, ENNReal.ofReal
      (1 / ((rowCount (dyadicBlockLength (c i) h (k + l)) : ℝ) + 1))) atTop (𝓝 0) := by
    apply ENNReal.tendsto_sum_nat_add (fun k => ENNReal.ofReal
      (1 / ((rowCount (dyadicBlockLength (c i) h k) : ℝ) + 1)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_row_error (c i) h (hc i) hh)]
    exact ENNReal.ofReal_ne_top
  simp_rw [ENNReal.tsum_prod', tsum_fintype]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => htail i)

/-- Sum the finite maxima and independent-sampling errors over the actual
selection events. Only integrated decay of the fibre maxima is needed. -/
theorem tendsto_integral_zero_of_event_estimates
    (hπ : Measurable π) (laws : OriginalLaws μ π T G) (i : ι)
    (c : C → ℝ) (h : ℝ) (hc : ∀ j, 1 ≤ c j) (hh : 0 < h)
    (E : ℕ → C × ℕ → Set X) (hE : ∀ l a, MeasurableSet (E l a))
    (hdisj : ∀ l, Pairwise (fun a b => Disjoint (E l a) (E l b)))
    (hcover : ∀ l, ⋃ a, E l a = Set.univ)
    (Bseq : ℕ → Z → ℝ) (hBm : ∀ m, Measurable (Bseq m))
    (hBn : ∀ m z, 0 ≤ Bseq m z)
    (hmean : Tendsto (fun m => ∫⁻ z, ENNReal.ofReal (Bseq m z) ∂μ.map π)
      atTop (𝓝 0))
    (f : ℕ → Y → ℝ) (hf : ∀ l, Measurable (f l)) (hfb : ∀ l y, |f l y| ≤ 1)
    (hbound : ∀ᶠ l in atTop, ∀ a, ∀ᵐ b ∂G.mass.map G.parameter,
      |∫ y in G.spatial none ⁻¹' E l a, f l y ∂conditionalLaw G.mass G.parameter b| ≤
        (conditionalLaw G.mass G.parameter b (G.spatial none ⁻¹' E l a)).toReal *
          Bseq (dyadicBlockLength (c a.1) h (a.2 + l)) (G.parameter_spatial (some i) b) +
        1 / ((rowCount (dyadicBlockLength (c a.1) h (a.2 + l)) : ℝ) + 1)) :
    Tendsto (fun l => ∫ y, f l y ∂G.mass) atTop (𝓝 0) := by
  let K := conditionalLaw G.mass G.parameter
  let E' : ℕ → C × ℕ → Set Y := fun l a => G.spatial none ⁻¹' E l a
  have hE' (l : ℕ) (a : C × ℕ) : MeasurableSet (E' l a) :=
    (hE l a).preimage (G.spatial_measurable none)
  have hdisj' (l : ℕ) : Pairwise (fun a b => Disjoint (E' l a) (E' l b)) := by
    intro a b hab
    exact (hdisj l hab).preimage _
  have hcover' (l : ℕ) : ⋃ a, E' l a = Set.univ := by
    simpa only [E', ← Set.preimage_iUnion, hcover l, Set.preimage_univ]
  have hmass (l : ℕ) : ∑' a, μ (E l a) ≤ 1 := by
    simpa only [measure_univ] using tsum_measure_le_measure_univ (μ := μ)
      (fun a => (hE l a).nullMeasurableSet) (fun a b hab => (hdisj l hab).aedisjoint)
  let proj : ℕ → C × ℕ → B → ℝ≥0∞ := fun l a b => K b (E' l a) *
    ENNReal.ofReal (Bseq (dyadicBlockLength (c a.1) h (a.2 + l))
      (G.parameter_spatial (some i) b))
  let res : ℕ → C × ℕ → B → ℝ≥0∞ := fun l a _ => ENNReal.ofReal
    (1 / ((rowCount (dyadicBlockLength (c a.1) h (a.2 + l)) : ℝ) + 1))
  have hprojm (l : ℕ) (a : C × ℕ) : Measurable (proj l a) :=
    (Kernel.measurable_coe K (hE' l a)).mul
      (((hBm _).comp (G.parameter_spatial_measurable (some i))).ennreal_ofReal)
  have hprojlim : Tendsto (fun l => ∑' a, ∫⁻ b, proj l a b ∂G.mass.map G.parameter)
      atTop (𝓝 0) := by
    exact OriginalOutputSampling.conditional_sampling_tendsto_zero μ π T G hπ laws i
      E hE hmass (fun m z => ENNReal.ofReal (Bseq m z))
      (fun m => (hBm m).ennreal_ofReal) hmean
      (fun l a => dyadicBlockLength (c a.1) h (a.2 + l)) (dyadicBlockLength 1 h)
      (dyadicBlockLength_tendsto_atTop h hh)
      (fun l a => dyadicBlockLength_lower (c a.1) h (hc a.1) hh a.2 l)
  have hreslim : Tendsto (fun l => ∑' a, ∫⁻ b, res l a b ∂G.mass.map G.parameter)
      atTop (𝓝 0) := by
    simpa only [res, lintegral_const, measure_univ, mul_one] using
      row_error_tendsto_zero c h hc hh
  have hlim : Tendsto (fun l => ∑' a, ∫⁻ b, proj l a b + res l a b
      ∂G.mass.map G.parameter) atTop (𝓝 0) := by
    have heq (l : ℕ) :
        (∑' a, ∫⁻ b, proj l a b + res l a b ∂G.mass.map G.parameter) =
        (∑' a, ∫⁻ b, proj l a b ∂G.mass.map G.parameter) +
          (∑' a, ∫⁻ b, res l a b ∂G.mass.map G.parameter) := by
      simp_rw [lintegral_add_left (hprojm l _), ENNReal.tsum_add]
    simp_rw [heq]
    simpa only [add_zero] using hprojlim.add hreslim
  apply tendsto_integral_zero_of_conditional_ennreal_partition_bounds_eventually
    G.mass G.parameter G.parameter_measurable f hf hfb E' hE' hdisj' hcover'
    (fun l a b => proj l a b + res l a b) _ hlim
  filter_upwards [hbound] with l hl
  intro a
  filter_upwards [hl a] with b hb
  apply (ENNReal.ofReal_le_ofReal hb).trans_eq
  change ENNReal.ofReal ((K b (E' l a)).toReal *
    Bseq (dyadicBlockLength (c a.1) h (a.2 + l)) (G.parameter_spatial (some i) b) +
    1 / ((rowCount (dyadicBlockLength (c a.1) h (a.2 + l)) : ℝ) + 1)) = _
  rw [ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (hBn _ _))
    (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top (K b) (E' l a))]

end LinearPointwiseFull.SelectedIntegralConvergence

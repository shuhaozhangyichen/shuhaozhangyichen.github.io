module

public import LinearPointwiseFull.OriginalOutputSampling
public import LinearPointwiseFull.SelectedEventSum
public import LinearPointwiseFull.SelectedResidualBounds
public import LinearPointwiseFull.SelectedBlocks

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

namespace LinearPointwiseFull.SelectedIntegralConvergence

open AdmissibleGeometry ConditionalJoinings SelectedSampling QuantitativeClipping
open SelectedEventSum SelectedBlocks

variable {X Z Y B ι C : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι] [Fintype C]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
  (T : X ≃ᵐ X) (G : Geometry μ π T Y B ι)

/-- Sum the projected and residual estimates over the actual selection
events.  The projection envelope only has integrated convergence on the
original base; no pointwise rate, uniform rate, or independence of the
selector from the outputs is assumed. -/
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
        Real.sqrt ((conditionalLaw G.mass G.parameter b
          (G.spatial none ⁻¹' E l a)).toReal /
            (rankBudget (dyadicBlockLength (c a.1) h (a.2 + l)) : ℝ))) :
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
  let res : ℕ → C × ℕ → B → ℝ≥0∞ := fun l a b => ENNReal.ofReal
    (Real.sqrt ((K b (E' l a)).toReal /
      (rankBudget (dyadicBlockLength (c a.1) h (a.2 + l)) : ℝ)))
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
    apply SelectedResidualBounds.conditional_event_residual_tendsto_zero
      (G.mass.map G.parameter) K c h hc hh
      (fun l j k => E' l (j, k)) (fun l j k => hE' l (j, k))
    intro l j k k' hkk'
    exact hdisj' l (fun heq => hkk' (congrArg Prod.snd heq))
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
    Real.sqrt ((K b (E' l a)).toReal /
      (rankBudget (dyadicBlockLength (c a.1) h (a.2 + l)) : ℝ))) = _
  rw [ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (hBn _ _))
    (Real.sqrt_nonneg _), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top (K b) (E' l a))]

end LinearPointwiseFull.SelectedIntegralConvergence

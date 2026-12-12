module

public import LinearPointwiseFull.OutputEventEstimate
public import LinearPointwiseFull.FiniteTestExtension
public import LinearPointwiseFull.DiscreteSampling
public import LinearPointwiseFull.DiscreteEnvelope

/-!
# The discrete event estimate on the actual parameter fibres

The full output product law separates the chosen coordinate from the rest.
Only the pair of the initial coordinate and that chosen output is needed
for the restricted marginal. The other outputs may depend on the event.
The maximal estimate is uniform over all choices of the offset pattern.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.DiscretePattern

open ConditionalJoinings AdmissibleGeometry OutputEventEstimate
open RepeatedObservation ConditionalRankTest DiscreteEnvelope

variable {X Z Y B ι Ω : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι] [DecidableEq ι] [Fintype Ω]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
  (T : X ≃ᵐ X) (G : Geometry μ π T Y B ι)

private theorem abs_product_average {U W : Type*} [MeasurableSpace W] {m : ℕ}
    (u : ℤ → U → ℝ) (v : Fin m → W → ℝ) (x : U) (w : W) :
    |ProductGram.productAverage (fun n : Fin m => u (n : ℤ)) v (x, w)| =
      |(∑ n : ↥(integerInterval m), finiteExtend v n w * u n x) / (m : ℝ)| := by
  have he := sum_integerInterval_eq_sum_fin m (fun n => finiteExtend v n w * u n x)
  rw [← Finset.sum_attach] at he
  have hv (n : Fin m) : finiteExtend v (n : ℤ) w = v n w := congrFun (finiteExtend_on v n) w
  simp only [hv, Finset.attach_eq_univ] at he
  rw [he]
  simp only [ProductGram.productAverage, div_eq_mul_inv, mul_comm]

/-- A common conull set works for every pattern in the finite offset list,
so the actual pattern may be chosen from the full parameter value. -/
theorem original_output_pattern_event_bound
    (_hπ : Measurable π) (laws : OriginalLaws μ π T G)
    (i : ι) (s : Set X) (hs : MeasurableSet s) {m : ℕ} (_hm : 0 < m)
    (u : Ω → ℤ → X → ℝ) (hu : ∀ ω n, Measurable (u ω n))
    (hub : ∀ ω n x, ‖u ω n x‖ ≤ 1) (pick : B → Ω)
    (v : B → Fin m → ({j : ι // j ≠ i} → X) → ℝ)
    (hv : ∀ b n, Measurable (v b n)) (hvb : ∀ b n y, ‖v b n y‖ ≤ 1) :
    ∀ᵐ b ∂G.mass.map G.parameter,
      |∫ y in G.spatial none ⁻¹' s,
        ProductGram.productAverage (fun n : Fin m => u (pick b) (n : ℤ)) (v b)
          (G.spatial (some i) y, otherOutputs μ π T G i y)
            ∂conditionalLaw G.mass G.parameter b| ≤
        (conditionalLaw G.mass G.parameter b (G.spatial none ⁻¹' s)).toReal *
          envelope μ π u m (G.parameter_spatial (some i) b) +
        1 / ((rowCount m : ℝ) + 1) := by
  filter_upwards [laws.outputs, laws.initial, laws.initial_output i] with b hout hinit hpair
  let K := conditionalLaw G.mass G.parameter b
  let ρ := conditionalLaw μ π (G.parameter_spatial (some i) b)
  let w := otherOutputs μ π T G i
  let E := G.spatial none ⁻¹' s
  have hx : Measurable (fun y j => G.spatial (some j) y) :=
    measurable_pi_iff.mpr (fun j => G.spatial_measurable (some j))
  have hw := measurable_otherOutputs μ π T G i
  let : IsProbabilityMeasure (K.map w) :=
    (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).mpr inferInstance
  have hprod : K.map (fun y => (G.spatial (some i) y, w y)) = ρ.prod (K.map w) :=
    split_map_of_product_law K _ hx
      (fun j => conditionalLaw μ π (G.parameter_spatial (some j) b)) hout i
  have hsel : (K.restrict E).map (G.spatial (some i)) = K E • ρ := by
    have hmass : conditionalLaw μ π (G.parameter_spatial none b) s = K E := by
      rw [← hinit, Measure.map_apply (G.spatial_measurable none) hs]
    rw [← hmass]
    exact SelectedEvent.map_event_of_joint_product K _ _ (G.spatial_measurable none)
      (G.spatial_measurable (some i)) _ _ hpair s hs

  have hc := DiscreteSampling.selected_event_cost K ρ (K.map w) (G.spatial (some i)) w
    (G.spatial_measurable (some i)) hw E (hs.preimage (G.spatial_measurable none)) hprod hsel
    (u (pick b)) (finiteExtend (v b)) (hu (pick b)) (measurable_finiteExtend (v b) (hv b))
    (fun n x => by simpa only [Real.norm_eq_abs] using hub (pick b) n x)
    (fun n y => by simpa only [Real.norm_eq_abs] using
      norm_finiteExtend_le (v b) 1 zero_le_one (hvb b) n y) m (rowCount m)
  apply abs_integral_le_integral_abs.trans
  simp_rw [abs_product_average]
  exact hc.trans (add_le_add
    (mul_le_mul_of_nonneg_left (pattern_le_envelope μ π u m
      (G.parameter_spatial (some i) b) (pick b)) ENNReal.toReal_nonneg) le_rfl)

/-- Transfer the preceding estimate to the actual selected integrand by
disintegration and the true parameter-fibre support.  The required algebraic
factorization is only on the event being integrated. -/
theorem actual_factored_event_bound [StandardBorelSpace B] [Nonempty B]
    (hπ : Measurable π) (laws : OriginalLaws μ π T G)
    (i : ι) (s : Set X) (hs : MeasurableSet s) {m : ℕ} (hm : 0 < m)
    (u : Ω → ℤ → X → ℝ) (hu : ∀ ω n, Measurable (u ω n))
    (hub : ∀ ω n x, ‖u ω n x‖ ≤ 1) (pick : B → Ω)
    (v : B → Fin m → ({j : ι // j ≠ i} → X) → ℝ)
    (hv : ∀ b n, Measurable (v b n)) (hvb : ∀ b n y, ‖v b n y‖ ≤ 1)
    (f : Y → ℝ)
    (hfactor : ∀ᵐ y ∂G.mass, G.spatial none y ∈ s →
      f y = ProductGram.productAverage
        (fun n : Fin m => u (pick (G.parameter y)) (n : ℤ)) (v (G.parameter y))
          (G.spatial (some i) y, otherOutputs μ π T G i y)) :
    ∀ᵐ b ∂G.mass.map G.parameter,
      |∫ y in G.spatial none ⁻¹' s, f y ∂conditionalLaw G.mass G.parameter b| ≤
        (conditionalLaw G.mass G.parameter b (G.spatial none ⁻¹' s)).toReal *
          envelope μ π u m (G.parameter_spatial (some i) b) +
        1 / ((rowCount m : ℝ) + 1) := by
  have hfactor' : ∀ᵐ b ∂G.mass.map G.parameter,
      ∀ᵐ y ∂conditionalLaw G.mass G.parameter b, G.spatial none y ∈ s →
        f y = ProductGram.productAverage
          (fun n : Fin m => u (pick (G.parameter y)) (n : ℤ)) (v (G.parameter y))
            (G.spatial (some i) y, otherOutputs μ π T G i y) := by
    apply Measure.ae_ae_of_ae_comp
    simpa only [conditionalLaw_comp G.mass G.parameter G.parameter_measurable] using hfactor
  filter_upwards [hfactor', conditionalLaw_ae_fibre G.mass G.parameter G.parameter_measurable,
    original_output_pattern_event_bound μ π T G hπ laws i s hs hm u hu hub pick v hv hvb]
    with b hb hfib hest
  have heq : (∫ y in G.spatial none ⁻¹' s, f y ∂conditionalLaw G.mass G.parameter b) =
      ∫ y in G.spatial none ⁻¹' s,
        ProductGram.productAverage (fun n : Fin m => u (pick b) (n : ℤ)) (v b)
          (G.spatial (some i) y, otherOutputs μ π T G i y)
            ∂conditionalLaw G.mass G.parameter b := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hb, ae_restrict_of_ae hfib,
      ae_restrict_mem (hs.preimage (G.spatial_measurable none))] with y hy hpy hymem
    have h := hy hymem
    simpa only [hpy] using h
  rw [heq]
  exact hest

end LinearPointwiseFull.DiscretePattern

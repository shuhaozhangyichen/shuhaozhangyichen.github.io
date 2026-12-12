module

public import LinearPointwiseFull.OutputEventEstimate
public import LinearPointwiseFull.FiniteProjectionEnvelope

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.OutputPatternEstimate

open ConditionalJoinings AdmissibleGeometry OutputEventEstimate
open LowRankProjection FiniteProjectionEnvelope QuantitativeClipping

variable {X Z Y B ι Ω : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι] [DecidableEq ι] [Fintype Ω]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
  (T : X ≃ᵐ X) (G : Geometry μ π T Y B ι)

/-- A common conull set works for every pattern in the finite offset list,
so the actual pattern may be chosen from the full parameter value. -/
theorem original_output_pattern_event_bound
    (hπ : Measurable π) (laws : OriginalLaws μ π T G)
    (i : ι) (s : Set X) (hs : MeasurableSet s) {m : ℕ} (hm : 0 < m)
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
        Real.sqrt ((conditionalLaw G.mass G.parameter b (G.spatial none ⁻¹' s)).toReal /
          (rankBudget m : ℝ)) := by
  have ha := eventually_all.mpr (fun ω : Ω =>
    original_output_event_bound μ π T G hπ laws i s hs hm
      (lt_of_lt_of_le Nat.zero_lt_one (one_le_rankBudget m))
      (fun n : Fin m => u ω (n : ℤ)) (fun n => hu ω (n : ℤ))
      (fun n => hub ω (n : ℤ)) v hv hvb)
  filter_upwards [ha] with b hb
  have h := hb (pick b)
  have hmL1 : (m : ℝ)⁻¹ * ∑ n : Fin m,
      ∫ x, |ConditionalSpectralFamily.conditionalSpectralRepresentative μ π
        (fun n : Fin m => u (pick b) (n : ℤ)) ((m : ℝ) / rankBudget m) n x|
          ∂conditionalLaw μ π (G.parameter_spatial (some i) b) =
      conditionalMeanL1 μ π (spectralFamily μ π (u (pick b))) m
        (G.parameter_spatial (some i) b) := by
    simp only [conditionalMeanL1, spectralFamily, div_eq_mul_inv, mul_comm]
  rw [hmL1] at h
  exact h.trans (add_le_add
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
        Real.sqrt ((conditionalLaw G.mass G.parameter b (G.spatial none ⁻¹' s)).toReal /
          (rankBudget m : ℝ)) := by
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

end LinearPointwiseFull.OutputPatternEstimate

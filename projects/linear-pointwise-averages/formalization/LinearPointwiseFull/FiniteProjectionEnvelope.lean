module

public import LinearPointwiseFull.LowRankProjection

@[expose] public section

/-!
# A common integrated spectral bound for finitely many offset patterns

The envelope is a finite sum of the actual conditional spectral projection
norms. Its integrated decay follows separately for every fixed pattern from
the proved repeated-observation theorem, without any uniform fibrewise rate.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace LinearPointwiseFull.FiniteProjectionEnvelope

open LowRankProjection RepeatedObservation SelectedExtension

variable {X Z Ω : Type*} [MeasurableSpace X] [MeasurableSpace Z] [Fintype Ω]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

noncomputable def envelope (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (u : Ω → ℤ → X → ℝ) (m : ℕ) (z : Z) : ℝ :=
  ∑ ω, conditionalMeanL1 μ π (spectralFamily μ π (u ω)) m z

theorem envelope_nonneg (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (u : Ω → ℤ → X → ℝ) (m : ℕ) (z : Z) : 0 ≤ envelope μ π u m z :=
  Finset.sum_nonneg (fun ω _ => conditionalMeanL1_nonneg μ π _ m z)

theorem pattern_le_envelope (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (u : Ω → ℤ → X → ℝ) (m : ℕ) (z : Z) (ω : Ω) :
    conditionalMeanL1 μ π (spectralFamily μ π (u ω)) m z ≤ envelope μ π u m z := by
  unfold envelope
  exact Finset.single_le_sum
    (fun η _ => conditionalMeanL1_nonneg μ π (spectralFamily μ π (u η)) m z)
    (Finset.mem_univ ω)

theorem measurable_envelope (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (hπ : Measurable π) (u : Ω → ℤ → X → ℝ)
    (hu : ∀ ω n, Measurable (u ω n)) (hub : ∀ ω n x, ‖u ω n x‖ ≤ 1) (m : ℕ) :
    Measurable (envelope μ π u m) := by
  exact Finset.measurable_sum _ (fun ω _ => measurable_conditionalMeanL1 μ π _
    (measurable_spectralFamily μ π hπ (u ω) (hu ω) (hub ω)) m)

theorem integrable_envelope (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (hπ : Measurable π) (u : Ω → ℤ → X → ℝ)
    (hu : ∀ ω n, Measurable (u ω n)) (hub : ∀ ω n x, ‖u ω n x‖ ≤ 1) (m : ℕ) :
    Integrable (envelope μ π u m) (μ.map π) := by
  exact integrable_finsetSum _ (fun ω _ =>
    (integral_conditionalMeanL1_eq_meanL1 μ π hπ _
      (memLp_spectralFamily μ π hπ (u ω) (hu ω) (hub ω)) m).1)

theorem integral_envelope_eq (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (hπ : Measurable π) (u : Ω → ℤ → X → ℝ)
    (hu : ∀ ω n, Measurable (u ω n)) (hub : ∀ ω n x, ‖u ω n x‖ ≤ 1) (m : ℕ) :
    (∫ z, envelope μ π u m z ∂μ.map π) =
      ∑ ω, ∫ z, conditionalMeanL1 μ π (spectralFamily μ π (u ω)) m z ∂μ.map π := by
  exact integral_finsetSum _ (fun ω _ =>
    (integral_conditionalMeanL1_eq_meanL1 μ π hπ _
      (memLp_spectralFamily μ π hπ (u ω) (hu ω) (hub ω)) m).1)

/-- All finitely many fixed spatial offsets have a single integrably
vanishing envelope constructed from their own genuine fibre projections. -/
theorem integral_system_envelope_tendsto_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    {J : Type*} [Fintype J] (sys : J → ObservationSystem μ π T)
    (p : Ω → J → ℤ) (hinj : Function.Injective (fun j => (sys j).slope))
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hcenter : ∃ i, factorAverage (sys i).mass (sys i).factor (g i)
      =ᵐ[(sys i).mass.map (sys i).factor] 0) :
    Tendsto (fun m => ∫ z,
      envelope μ π (fun ω => systemProduct μ π T sys (p ω) g) m z ∂μ.map π)
      atTop (𝓝 0) := by
  have hω (ω : Ω) := integral_conditionalSpectralMeanL1_tendsto_zero μ π T hπ S hT
    hfactor sys (p ω) hinj g hg hgb hcenter
  have hs := tendsto_finsetSum Finset.univ (fun ω _ => hω ω)
  simp only [Finset.sum_const_zero] at hs
  apply hs.congr
  intro m
  exact (integral_envelope_eq μ π hπ _
    (fun ω => measurable_systemProduct μ π T sys (p ω) g hg)
    (fun ω => norm_systemProduct_le_one μ π T sys (p ω) g hgb) m).symm

/-- The nonnegative integral version used by the actual selected sampling
estimate. Its finiteness follows from the proved L² projection bounds. -/
theorem lintegral_system_envelope_tendsto_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    {J : Type*} [Fintype J] (sys : J → ObservationSystem μ π T)
    (p : Ω → J → ℤ) (hinj : Function.Injective (fun j => (sys j).slope))
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hcenter : ∃ i, factorAverage (sys i).mass (sys i).factor (g i)
      =ᵐ[(sys i).mass.map (sys i).factor] 0) :
    Tendsto (fun m => ∫⁻ z,
      ENNReal.ofReal (envelope μ π (fun ω => systemProduct μ π T sys (p ω) g) m z)
        ∂μ.map π) atTop (𝓝 0) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (integral_system_envelope_tendsto_zero μ π T hπ S hT hfactor sys p hinj g hg hgb hcenter)
  simp only [Function.comp_def, ENNReal.ofReal_zero] at h
  apply h.congr
  intro m
  exact ofReal_integral_eq_lintegral_ofReal
    (integrable_envelope μ π hπ _
      (fun ω => measurable_systemProduct μ π T sys (p ω) g hg)
      (fun ω => norm_systemProduct_le_one μ π T sys (p ω) g hgb) m)
    (ae_of_all _ (envelope_nonneg μ π _ m))

end LinearPointwiseFull.FiniteProjectionEnvelope

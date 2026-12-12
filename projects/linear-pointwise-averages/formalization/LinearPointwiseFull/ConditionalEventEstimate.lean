module

public import LinearPointwiseFull.SpectralIntegral

@[expose] public section

/-!
# Fibrewise selected-event estimate for the canonical spectral projections

The projected functions below are the actual globally measurable spectral
representatives of the original conditional law. The event submeasure is
formed by restriction of the given conditional system and pushforward under
its output coordinates. Thus the final bound involves the actual selected
integral, with no freely chosen density or residual Gram matrix.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.ConditionalEventEstimate

open ConditionalJoinings ConditionalSpectralFamily

variable {X Z Ω A Y : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  [MeasurableSpace A] [MeasurableSpace Y]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

theorem selected_event_spectral_estimate
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (K : Kernel Z Ω) [IsMarkovKernel K]
    (α : Kernel Z A) [IsMarkovKernel α] (η : Kernel Z Y) [IsMarkovKernel η]
    (q : Ω → X × Y) (hq : Measurable q) (a : Ω → A) (ha : Measurable a)
    (houtput : ∀ᵐ z ∂μ.map π,
      (K z).map q = (conditionalLaw μ π z).prod (η z))
    (hpair : ∀ᵐ z ∂μ.map π,
      (K z).map (fun y => (a y, (q y).1)) = (α z).prod (conditionalLaw μ π z))
    (s : Set A) (hs : MeasurableSet s)
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (u : Fin m → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hub : ∀ i x, ‖u i x‖ ≤ 1)
    (v : Z → Fin m → Y → ℝ) (hv : ∀ z i, Measurable (v z i))
    (hvb : ∀ z i y, ‖v z i y‖ ≤ 1) :
    ∀ᵐ z ∂μ.map π,
      |∫ y in a ⁻¹' s, ProductGram.productAverage u (v z) (q y) ∂K z| ≤
        (α z s).toReal * ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ x, |conditionalSpectralRepresentative μ π u ((m : ℝ) / r) i x|
            ∂conditionalLaw μ π z) + Real.sqrt ((α z s).toReal / (r : ℝ)) := by
  have hprojections := Filter.eventually_all.mpr (fun i : Fin m =>
    conditionalSpectralRepresentative_toLp μ π hπ u hu hub ((m : ℝ) / r) i)
  filter_upwards [houtput, hpair, hprojections] with z hout hpairs hproj
  choose hp hpeq using hproj
  apply SpectralIntegral.selectedEvent_spectral_bound
    (K z) (α z) q hq a ha hout hpairs s hs hm hr u
    (conditionalSpectralRepresentative μ π u ((m : ℝ) / r)) (v z)
    (fun i => memLp_kernel_input (conditionalLaw μ π) u hu hub z i) hp
    (fun i => measurable_conditionalSpectralRepresentative μ π hπ u hu hub
      ((m : ℝ) / r) i)
    (fun i => memLp_kernel_input η (v z) (hv z) (hvb z) z i)
    hpeq
  · intro i
    exact norm_kernelVector_le_one η (v z) (hv z) (hvb z) z i
  · intro i y
    simpa only [Real.norm_eq_abs] using hvb z i y

end LinearPointwiseFull.ConditionalEventEstimate

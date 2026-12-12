module

public import LinearPointwiseFull.ConditionalEventEstimate

@[expose] public section

/-!
# Event estimates over the full parameter space

An admissible system has a parameter containing phases and several base
coordinates. The spectral projection is still taken over one original
base coordinate. This module pulls its almost-everywhere statement back
along the actual measure-preserving parameter map.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.ParameterizedEventEstimate

open ConditionalJoinings ConditionalSpectralFamily

variable {X Z P Ω A Y : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace P]
  [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

theorem selected_event_spectral_estimate
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (ν : Measure P) (r : P → Z) (hr : MeasurePreserving r ν (μ.map π))
    (K : Kernel P Ω) [IsMarkovKernel K]
    (α : Kernel P A) [IsMarkovKernel α] (η : Kernel P Y) [IsMarkovKernel η]
    (q : Ω → X × Y) (hq : Measurable q) (a : Ω → A) (ha : Measurable a)
    (houtput : ∀ᵐ b ∂ν,
      (K b).map q = (conditionalLaw μ π (r b)).prod (η b))
    (hpair : ∀ᵐ b ∂ν,
      (K b).map (fun y => (a y, (q y).1)) = (α b).prod (conditionalLaw μ π (r b)))
    (s : Set A) (hs : MeasurableSet s)
    {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (u : Fin m → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hub : ∀ i x, ‖u i x‖ ≤ 1)
    (v : P → Fin m → Y → ℝ) (hv : ∀ b i, Measurable (v b i))
    (hvb : ∀ b i y, ‖v b i y‖ ≤ 1) :
    ∀ᵐ b ∂ν,
      |∫ y in a ⁻¹' s, ProductGram.productAverage u (v b) (q y) ∂K b| ≤
        (K b (a ⁻¹' s)).toReal * ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ x, |conditionalSpectralRepresentative μ π u ((m : ℝ) / d) i x|
            ∂conditionalLaw μ π (r b)) +
          Real.sqrt ((K b (a ⁻¹' s)).toReal / (d : ℝ)) := by
  have hprojections := Filter.eventually_all.mpr (fun i : Fin m =>
    conditionalSpectralRepresentative_toLp μ π hπ u hu hub ((m : ℝ) / d) i)
  have hpull := hr.quasiMeasurePreserving.ae hprojections
  filter_upwards [houtput, hpair, hpull] with b hout hpairs hproj
  have hfirst : (K b).map a = α b := by
    have h := congrArg (Measure.map Prod.fst) hpairs
    have hma : Measurable (fun y : Ω => (a y, (q y).1)) := by fun_prop
    rw [Measure.map_map measurable_fst hma,
      Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h
  have hmass : α b s = K b (a ⁻¹' s) := by
    rw [← hfirst, Measure.map_apply ha hs]
  choose hp hpeq using hproj
  rw [← hmass]
  apply SpectralIntegral.selectedEvent_spectral_bound
    (K b) (α b) q hq a ha hout hpairs s hs hm hd u
    (conditionalSpectralRepresentative μ π u ((m : ℝ) / d)) (v b)
    (fun i => memLp_kernel_input (conditionalLaw μ π) u hu hub (r b) i) hp
    (fun i => measurable_conditionalSpectralRepresentative μ π hπ u hu hub
      ((m : ℝ) / d) i)
    (fun i => memLp_kernel_input η (v b) (hv b) (hvb b) b i)
    hpeq
  · intro i
    exact norm_kernelVector_le_one η (v b) (hv b) (hvb b) b i
  · intro i y
    simpa only [Real.norm_eq_abs] using hvb b i y

end LinearPointwiseFull.ParameterizedEventEstimate

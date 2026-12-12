module

public import LinearPointwiseFull.FiniteProjectionEnvelope
public import LinearPointwiseFull.OutputEventEstimate
public import LinearPointwiseFull.ConditionalSampling

@[expose] public section

/-!
# The projected contribution for the original selected events

The density hypothesis is taken from the actual original admissible system.
It is pushed to the chosen output's base coordinate and combined with
conditional reconstruction. All projection envelopes are those constructed
from the same observations used in the rank theorem.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators Topology

namespace LinearPointwiseFull.OriginalOutputSampling

open AdmissibleGeometry ConditionalJoinings RepeatedObservation SelectedExtension
open FiniteProjectionEnvelope

variable {X Z Y B ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
  (T : X ≃ᵐ X) (G : Geometry μ π T Y B ι)

theorem initial_base_density (hπ : Measurable π) (laws : OriginalLaws μ π T G) :
    ∃ C : ℝ≥0, ∀ i,
      G.mass.map (fun y => (G.spatial none y, π (G.spatial (some i) y))) ≤
        (C : ℝ≥0∞) • μ.prod (μ.map π) := by
  obtain ⟨C, hC⟩ := laws.initial_output_density
  refine ⟨C, fun i => ?_⟩
  have hf : Measurable (fun xy : X × X => (xy.1, π xy.2)) := by fun_prop
  have hxy : Measurable (fun y => (G.spatial none y, G.spatial (some i) y)) :=
    (G.spatial_measurable none).prodMk (G.spatial_measurable (some i))
  have hprod : (μ.prod μ).map (fun xy : X × X => (xy.1, π xy.2)) =
      μ.prod (μ.map π) := by
    have h := (Measure.map_prod_map μ μ measurable_id hπ).symm
    rw [Measure.map_id] at h
    exact h
  calc
    _ = (G.mass.map (fun y => (G.spatial none y, G.spatial (some i) y))).map
        (fun xy : X × X => (xy.1, π xy.2)) := (Measure.map_map hf hxy).symm
    _ ≤ ((C : ℝ≥0∞) • μ.prod μ).map (fun xy : X × X => (xy.1, π xy.2)) :=
      Measure.map_mono (hC i) hf
    _ = _ := by rw [Measure.map_smul (C : ℝ≥0∞) hf.aemeasurable, hprod]

theorem conditional_sampling_tendsto_zero
    (hπ : Measurable π) (laws : OriginalLaws μ π T G) (i : ι)
    {A : Type*} (E : ℕ → A → Set X) (hE : ∀ l a, MeasurableSet (E l a))
    (hmass : ∀ l, ∑' a, μ (E l a) ≤ 1)
    (b : ℕ → Z → ℝ≥0∞) (hb : ∀ n, Measurable (b n))
    (hmean : Tendsto (fun n => ∫⁻ z, b n z ∂μ.map π) atTop (𝓝 0))
    (len : ℕ → A → ℕ) (cutoff : ℕ → ℕ) (hcutoff : Tendsto cutoff atTop atTop)
    (hlen : ∀ l a, cutoff l ≤ len l a) :
    Tendsto (fun l => ∑' a, ∫⁻ z,
      conditionalLaw G.mass G.parameter z (G.spatial none ⁻¹' E l a) *
        b (len l a) (G.parameter_spatial (some i) z) ∂G.mass.map G.parameter)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := initial_base_density μ π T G hπ laws
  exact ConditionalSampling.tendsto_conditional_selected_event_tests_zero_ae
    G.mass G.parameter G.parameter_measurable
    (G.spatial none) (G.spatial_measurable none)
    (π ∘ G.spatial (some i)) (hπ.comp (G.spatial_measurable (some i)))
    (G.parameter_spatial (some i)) (G.parameter_spatial_measurable (some i))
    (G.parameter_spatial_eq (some i)) μ (μ.map π) C ENNReal.coe_ne_top
    (hC i) E hE hmass b hb hmean len cutoff hcutoff hlen

/-- The complete countable projected contribution vanishes for the actual
spectral envelopes of the repeated observation products. -/
theorem spectral_sampling_tendsto_zero
    (hπ : Measurable π) (laws : OriginalLaws μ π T G) (i : ι)
    (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T S)
    {J Ω : Type*} [Fintype J] [Fintype Ω]
    (sys : J → ObservationSystem μ π T) (p : Ω → J → ℤ)
    (hinj : Function.Injective (fun j => (sys j).slope))
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hcenter : ∃ j, factorAverage (sys j).mass (sys j).factor (g j)
      =ᵐ[(sys j).mass.map (sys j).factor] 0)
    {A : Type*} (E : ℕ → A → Set X) (hE : ∀ l a, MeasurableSet (E l a))
    (hmass : ∀ l, ∑' a, μ (E l a) ≤ 1)
    (len : ℕ → A → ℕ) (cutoff : ℕ → ℕ) (hcutoff : Tendsto cutoff atTop atTop)
    (hlen : ∀ l a, cutoff l ≤ len l a) :
    Tendsto (fun l => ∑' a, ∫⁻ z,
      conditionalLaw G.mass G.parameter z (G.spatial none ⁻¹' E l a) *
        ENNReal.ofReal (envelope μ π (fun ω => systemProduct μ π T sys (p ω) g)
          (len l a) (G.parameter_spatial (some i) z)) ∂G.mass.map G.parameter)
      atTop (𝓝 0) := by
  apply conditional_sampling_tendsto_zero μ π T G hπ laws i E hE hmass
    (fun m z => ENNReal.ofReal (envelope μ π (fun ω => systemProduct μ π T sys (p ω) g) m z))
    (fun m => (measurable_envelope μ π hπ _
      (fun ω => measurable_systemProduct μ π T sys (p ω) g hg)
      (fun ω => norm_systemProduct_le_one μ π T sys (p ω) g hgb) m).ennreal_ofReal)
    (lintegral_system_envelope_tendsto_zero μ π T hπ S hT hfactor sys p hinj g hg hgb hcenter)
    len cutoff hcutoff hlen

end LinearPointwiseFull.OriginalOutputSampling

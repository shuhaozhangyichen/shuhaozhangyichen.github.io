module

public import LinearPointwiseFull.SelectedIntegralConvergence
public import LinearPointwiseFull.OutputPatternEstimate

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

namespace LinearPointwiseFull.SelectedObservationConvergence

open AdmissibleGeometry RepeatedObservation SelectedExtension FiniteProjectionEnvelope
open SelectedSampling SelectedBlocks OutputEventEstimate

variable {X Z Y B ι C J Ω : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι] [DecidableEq ι]
  [Fintype C] [Fintype J] [Fintype Ω]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
  (T : X ≃ᵐ X) (G : Geometry μ π T Y B ι)

/-- The finite-block selected integral vanishes for the actual
repeated-observation products. All analytic bounds are proved from the
original laws; the remaining input is only the explicit algebraic
factorization of the integrand on each measurable length event. -/
theorem tendsto_integral_zero_of_factored_observations
    (hπ : Measurable π) (laws : OriginalLaws μ π T G) (i : ι)
    (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T S)
    (sys : J → ObservationSystem μ π T) (offsets : Ω → J → ℤ)
    (hinj : Function.Injective (fun j => (sys j).slope))
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hcenter : ∃ j, factorAverage (sys j).mass (sys j).factor (g j)
      =ᵐ[(sys j).mass.map (sys j).factor] 0)
    (c : C → ℝ) (h : ℝ) (hc : ∀ j, 1 ≤ c j) (hh : 0 < h)
    (E : ℕ → C × ℕ → Set X) (hE : ∀ l a, MeasurableSet (E l a))
    (hdisj : ∀ l, Pairwise (fun a b => Disjoint (E l a) (E l b)))
    (hcover : ∀ l, ⋃ a, E l a = Set.univ)
    (f : ℕ → Y → ℝ) (hf : ∀ l, Measurable (f l)) (hfb : ∀ l y, |f l y| ≤ 1)
    (pick : ℕ → C × ℕ → B → Ω)
    (v : (l : ℕ) → (a : C × ℕ) → B →
      Fin (dyadicBlockLength (c a.1) h (a.2 + l)) → ({j : ι // j ≠ i} → X) → ℝ)
    (hv : ∀ l a b n, Measurable (v l a b n))
    (hvb : ∀ l a b n y, ‖v l a b n y‖ ≤ 1)
    (halgebra : ∀ l a, ∀ᵐ y ∂G.mass, G.spatial none y ∈ E l a →
      f l y = ProductGram.productAverage
        (fun n : Fin (dyadicBlockLength (c a.1) h (a.2 + l)) =>
          systemProduct μ π T sys (offsets (pick l a (G.parameter y))) g (n : ℤ))
        (v l a (G.parameter y))
        (G.spatial (some i) y, otherOutputs μ π T G i y)) :
    Tendsto (fun l => ∫ y, f l y ∂G.mass) atTop (𝓝 0) := by
  let u : Ω → ℤ → X → ℝ := fun ω => systemProduct μ π T sys (offsets ω) g
  have hum (ω : Ω) (n : ℤ) : Measurable (u ω n) :=
    measurable_systemProduct μ π T sys (offsets ω) g hg n
  have hub (ω : Ω) (n : ℤ) (x : X) : ‖u ω n x‖ ≤ 1 :=
    norm_systemProduct_le_one μ π T sys (offsets ω) g hgb n x
  apply SelectedIntegralConvergence.tendsto_integral_zero_of_event_estimates μ π T G
    hπ laws i c h hc hh E hE hdisj hcover
    (envelope μ π u) (measurable_envelope μ π hπ u hum hub)
    (envelope_nonneg μ π u)
    (lintegral_system_envelope_tendsto_zero μ π T hπ S hT hfactor
      sys offsets hinj g hg hgb hcenter) f hf hfb
  have hpos : ∀ᶠ l in atTop, 1 ≤ dyadicBlockLength 1 h l :=
    (dyadicBlockLength_tendsto_atTop h hh).eventually (eventually_ge_atTop 1)
  filter_upwards [hpos] with l hl
  intro a
  have hm : 0 < dyadicBlockLength (c a.1) h (a.2 + l) :=
    lt_of_lt_of_le Nat.zero_lt_one
      (hl.trans (dyadicBlockLength_lower (c a.1) h (hc a.1) hh a.2 l))
  exact OutputPatternEstimate.actual_factored_event_bound μ π T G hπ laws i
    (E l a) (hE l a) hm u hum hub (pick l a) (v l a) (hv l a) (hvb l a)
    (f l) (halgebra l a)

end LinearPointwiseFull.SelectedObservationConvergence

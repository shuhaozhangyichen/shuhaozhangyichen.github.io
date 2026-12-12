module

public import LinearPointwiseFull.CanonicalSpatialCentering
public import LinearPointwiseFull.ExtremalCenteredProducts
public import LinearPointwiseFull.ConditionalCenteredExpansion

@[expose] public section

/-!
# Extremality gives the actual block moment formula

Each raw block is an initial-coordinate test or an output-coordinate tensor.
Its canonical residual is spatial, bounded, and proved centred from the
original laws. Minimal support and maximal output count kill all nonempty
residual subproducts. The conditional expansion then proves the product
formula needed for the new output distribution.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.ExtremalBlockMoments

open AdmissibleGeometry SelectedExtensionFlow SelectedExtension SelectedLaw
  SelectedWitnessCoordinates CanonicalSpatialCentering ExtremalCenteredProducts
  ConditionalCenteredExpansion

variable {X Z Y B ι J : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι] [Fintype J] [DecidableEq J]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
  [StandardBorelSpace B] [Nonempty B]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
  {T : X ≃ᵐ X} (G : Geometry μ π T Y B ι)

noncomputable def rawChoice (kind : J → Bool) (f : J → X → ℝ) (F : J → ι → X → ℝ) : J → Y → ℝ :=
  chosenTest G.spatial kind f (fun j => slotProduct (F j))

noncomputable def meanChoice (kind : J → Bool) (f : J → X → ℝ) (F : J → ι → X → ℝ)
    (j : J) (b : B) : ℝ :=
  if kind j = true then tensorParameterMean μ π G (F j) b else singleParameterMean μ π G (f j) b

noncomputable def centerChoice (kind : J → Bool) (f : J → X → ℝ) (F : J → ι → X → ℝ) : J → Y → ℝ :=
  chosenTest G.spatial kind (fun j => initialCenter μ π (f j)) (fun j => outputCenter μ π (F j))

theorem rawChoice_decomposition (kind : J → Bool) (f : J → X → ℝ) (F : J → ι → X → ℝ) (j : J) :
    rawChoice μ π G kind f F j =ᵐ[G.mass]
      fun y => meanChoice μ π G kind f F j (G.parameter y) + 2 * centerChoice μ π G kind f F j y := by
  by_cases hk : kind j = true
  · filter_upwards [tensorMean_pullback μ π G (F j)] with y hy
    change tensorSpatialMean μ π (F j) (fun i => G.spatial (some i) y) =
      tensorParameterMean μ π G (F j) (G.parameter y) at hy
    simp only [rawChoice, centerChoice, meanChoice, chosenTest, ite_eq_left hk,
      outputCenter, halfDifference]
    rw [hy]
    ring
  · filter_upwards [singleMean_pullback μ π G (f j)] with y hy
    change singleSpatialMean μ π (f j) (G.spatial none y) =
      singleParameterMean μ π G (f j) (G.parameter y) at hy
    simp only [rawChoice, centerChoice, meanChoice, chosenTest, ite_eq_right hk,
      initialCenter, halfDifference]
    rw [hy]
    ring

theorem centerChoice_centered (hLaw : OriginalLaws μ π T G)
    (kind : J → Bool) (f : J → X → ℝ) (hf : ∀ j, Measurable (f j)) (hfb : ∀ j x, ‖f j x‖ ≤ 1)
    (F : J → ι → X → ℝ) (hF : ∀ j i, Measurable (F j i)) (hFb : ∀ j i x, ‖F j i x‖ ≤ 1) (j : J) :
    factorAverage G.mass G.parameter (centerChoice μ π G kind f F j) =ᵐ[G.mass.map G.parameter] 0 := by
  by_cases hk : kind j = true
  · have heq : centerChoice μ π G kind f F j =
        fun y => outputCenter μ π (F j) (fun i => G.spatial (some i) y) := by
      funext y
      simp only [centerChoice, chosenTest, ite_eq_left hk]
    rw [heq]
    exact outputCenter_centered μ π G hLaw (F j) (hF j) (hFb j)
  · have heq : centerChoice μ π G kind f F j = initialCenter μ π (f j) ∘ G.spatial none := by
      funext y
      simp only [centerChoice, chosenTest, ite_eq_right hk, Function.comp_apply]
    rw [heq]
    exact initialCenter_centered μ π G hLaw (f j) (hf j) (hfb j)

/-- The selected conditional block moments factor as a consequence of the
actual extremal bounds. No new-output product law or centering is an input. -/
theorem factorAverage_rawChoice_product
    (hπ : Measurable π) (hLaw : OriginalLaws μ π T G)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ j, MeasurePreserving (fun x : J → Y => x j) ρ G.mass)
    (active : Finset J) (kind : J → Bool) (k r : ℕ)
    (hcard : active.card = k) (hcount : r < (active.filter (fun j => kind j = true)).card)
    (hminimal : ∀ s c, HasCenteredCorrelation G ρ s c → k ≤ s.card)
    (hmaximal : ∀ s c, HasCenteredCorrelation G ρ s c → s.card = k →
      (s.filter (fun j => c j = true)).card ≤ r)
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j)) (hfb : ∀ j x, ‖f j x‖ ≤ 1)
    (F : J → ι → X → ℝ) (hF : ∀ j i, Measurable (F j i)) (hFb : ∀ j i x, ‖F j i x‖ ≤ 1) :
    factorAverage ρ (parameterArray G.parameter)
      (fun z => ∏ j ∈ active, rawChoice μ π G kind f F j (z j)) =ᵐ[ρ.map (parameterArray G.parameter)]
        fun b => ∏ j ∈ active, meanChoice μ π G kind f F j (b j) := by
  let H := centerChoice μ π G kind f F
  have hH (j : J) : Measurable (H j) :=
    measurable_chosenTest G.spatial G.spatial_measurable kind
      (fun j => initialCenter μ π (f j)) (fun j => measurable_initialCenter μ π hπ (f j) (hf j))
      (fun j => outputCenter μ π (F j)) (fun j => measurable_outputCenter μ π hπ (F j) (hF j)) j
  have hHb (j : J) (y : Y) : ‖H j y‖ ≤ 1 :=
    norm_chosenTest_le_one G.spatial kind
      (fun j => initialCenter μ π (f j)) (fun j => norm_initialCenter_le_one μ π (f j) (hfb j))
      (fun j => outputCenter μ π (F j)) (fun j => norm_outputCenter_le_one μ π (F j) (hFb j)) j y
  apply factorAverage_prod_eq_of_centered_subproducts ρ (parameterArray G.parameter)
    (measurable_parameterArray G.parameter G.parameter_measurable) active
    (fun j z => rawChoice μ π G kind f F j (z j)) (fun j z => H j (z j))
    (fun j b => meanChoice μ π G kind f F j (b j))
    (fun j => (hH j).comp (measurable_pi_apply j)) (fun j z => hHb j (z j))
  · intro j
    exact (hmarg j).quasiMeasurePreserving.ae (rawChoice_decomposition μ π G kind f F j)
  · intro K hK hKne
    exact factorAverage_subproduct_eq_zero G ρ active kind k r hcard hcount hminimal hmaximal
      (fun j => initialCenter μ π (f j)) (fun j => measurable_initialCenter μ π hπ (f j) (hf j))
      (fun j => norm_initialCenter_le_one μ π (f j) (hfb j))
      (fun j => outputCenter μ π (F j)) (fun j => measurable_outputCenter μ π hπ (F j) (hF j))
      (fun j => norm_outputCenter_le_one μ π (F j) (hFb j))
      (fun j _ => centerChoice_centered μ π G hLaw kind f hf hfb F hF hFb j) K hK hKne

end LinearPointwiseFull.ExtremalBlockMoments

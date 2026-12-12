module

public import LinearPointwiseFull.SelectedWitnessCoordinates
public import LinearPointwiseFull.AEFactorDynamics

@[expose] public section

/-!
# Extremality kills actual centred subproducts

A correlation certificate consists of measurable bounded functions of the
actual initial or output coordinates, actual conditional centering in the
old system, and an actual nonzero integral in the selected law. Minimal and
maximal indices therefore apply to concrete analytic evidence. The selected
conditional expectations proved below are conclusions, not witness fields.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace LinearPointwiseFull.ExtremalCenteredProducts

open AdmissibleGeometry SelectedExtensionFlow SelectedWitnessCoordinates
  SelectedExtension ConditionalJoinings

variable {X Z Y B ι J : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι] [Fintype J] [DecidableEq J]
  [StandardBorelSpace Y] [Nonempty Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

/-- An actual bounded, spatially factored, conditionally centred nonzero
correlation in one original system and its selected law. -/
def HasCenteredCorrelation (G : Geometry μ π T Y B ι) (ρ : Measure (J → Y))
    (active : Finset J) (kind : J → Bool) : Prop :=
  active.Nonempty ∧ ∃ (Φ : (J → B) → ℝ) (f : J → X → ℝ) (F : J → (ι → X) → ℝ),
    Measurable Φ ∧ (∀ z, ‖Φ z‖ ≤ 1) ∧
    (∀ j, Measurable (f j)) ∧ (∀ j x, ‖f j x‖ ≤ 1) ∧
    (∀ j, Measurable (F j)) ∧ (∀ j x, ‖F j x‖ ≤ 1) ∧
    (∀ j ∈ active, factorAverage G.mass G.parameter (chosenTest G.spatial kind f F j)
      =ᵐ[G.mass.map G.parameter] 0) ∧
    (∫ z, Φ (parameterArray G.parameter z) *
      ∏ j ∈ active, chosenTest G.spatial kind f F j (z j) ∂ρ) ≠ 0

/-- A new choice with too many output slots admits no nonzero centred
correlation on any nonempty subset of the extremal support. -/
theorem not_hasCenteredCorrelation_of_extremal
    (G : Geometry μ π T Y B ι) (ρ : Measure (J → Y))
    (active : Finset J) (kind : J → Bool) (k r : ℕ)
    (hcard : active.card = k) (hcount : r < (active.filter (fun j => kind j = true)).card)
    (hminimal : ∀ s c, HasCenteredCorrelation G ρ s c → k ≤ s.card)
    (hmaximal : ∀ s c, HasCenteredCorrelation G ρ s c → s.card = k →
      (s.filter (fun j => c j = true)).card ≤ r)
    (K : Finset J) (hK : K ⊆ active) : ¬ HasCenteredCorrelation G ρ K kind := by
  intro hvalid
  have hsmall := hminimal K kind hvalid
  have heq : K = active := Finset.eq_of_subset_of_card_le hK (by simpa only [hcard] using hsmall)
  subst K
  exact (not_le_of_gt hcount) (hmaximal active kind hvalid hcard)

section Vanishing

variable (G : Geometry μ π T Y B ι) (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
  (active : Finset J) (kind : J → Bool) (k r : ℕ)
  (hcard : active.card = k) (hcount : r < (active.filter (fun j => kind j = true)).card)
  (hminimal : ∀ s c, HasCenteredCorrelation G ρ s c → k ≤ s.card)
  (hmaximal : ∀ s c, HasCenteredCorrelation G ρ s c → s.card = k →
    (s.filter (fun j => c j = true)).card ≤ r)
  (f : J → X → ℝ) (hf : ∀ j, Measurable (f j)) (hfb : ∀ j x, ‖f j x‖ ≤ 1)
  (F : J → (ι → X) → ℝ) (hF : ∀ j, Measurable (F j)) (hFb : ∀ j x, ‖F j x‖ ≤ 1)
  (hcenter : ∀ j ∈ active, factorAverage G.mass G.parameter (chosenTest G.spatial kind f F j)
    =ᵐ[G.mass.map G.parameter] 0)

include hcard hcount hminimal hmaximal hf hfb hF hFb hcenter

theorem integral_subproduct_eq_zero
    (K : Finset J) (hK : K ⊆ active) (hKne : K.Nonempty)
    (Φ : (J → B) → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ z, ‖Φ z‖ ≤ 1) :
    (∫ z, Φ (parameterArray G.parameter z) *
      ∏ j ∈ K, chosenTest G.spatial kind f F j (z j) ∂ρ) = 0 := by
  by_contra h
  apply not_hasCenteredCorrelation_of_extremal G ρ active kind k r hcard hcount
    hminimal hmaximal K hK
  exact ⟨hKne, Φ, f, F, hΦ, hΦb, hf, hfb, hF, hFb,
    (fun j hj => hcenter j (hK hj)), h⟩

/-- Use the conditional average itself as the parameter test. The resulting
zero square integral proves the selected subproduct is conditionally zero. -/
theorem factorAverage_subproduct_eq_zero
    (K : Finset J) (hK : K ⊆ active) (hKne : K.Nonempty) :
    factorAverage ρ (parameterArray G.parameter)
      (fun z => ∏ j ∈ K, chosenTest G.spatial kind f F j (z j)) =ᵐ[ρ.map (parameterArray G.parameter)] 0 := by
  let Q : (J → Y) → ℝ := fun z => ∏ j ∈ K, chosenTest G.spatial kind f F j (z j)
  let P := parameterArray (J := J) G.parameter
  let g := factorAverage ρ P Q
  have hP : Measurable P := measurable_parameterArray G.parameter G.parameter_measurable
  have hQ : Measurable Q := Finset.measurable_prod K (fun j _ =>
    (measurable_chosenTest G.spatial G.spatial_measurable kind f hf F hF j).comp
      (measurable_pi_apply j))
  have hQb : ∀ z, ‖Q z‖ ≤ 1 := by
    intro z
    change ‖∏ j ∈ K, chosenTest G.spatial kind f F j (z j)‖ ≤ 1
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _)
      (fun j _ => norm_chosenTest_le_one G.spatial kind f hfb F hFb j (z j))
  have hg : Measurable g := (stronglyMeasurable_factorAverage ρ P hQ.stronglyMeasurable).measurable
  have hgb : ∀ z, ‖g z‖ ≤ 1 := norm_factorAverage_le ρ P hQb
  have hz := integral_subproduct_eq_zero G ρ active kind k r hcard hcount hminimal hmaximal
    f hf hfb F hF hFb hcenter K hK hKne g hg hgb
  have hsquare : (∫ z, (g z)^2 ∂ρ.map P) = 0 := by
    rw [← integral_factorAverage_sq ρ P hP hQ.stronglyMeasurable hQb]
    simpa only [Q, P, g, mul_comm] using hz
  have hgi : Integrable g (ρ.map P) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hgb)
  have hgsqi : Integrable (fun z => (g z)^2) (ρ.map P) := by
    simpa only [pow_two] using hgi.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hgb)
  have hzero := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (g z)) hgsqi).mp hsquare
  filter_upwards [hzero] with z hz
  exact (sq_eq_zero_iff).mp hz

end Vanishing

end LinearPointwiseFull.ExtremalCenteredProducts

module

public import LinearPointwiseFull.ExtremalBlockMoments
public import LinearPointwiseFull.SelectedWitnessCentering

@[expose] public section

/-!
# Extracting a fully centered support from an initial correlation

The original spatial tests are split into their actual conditional means
and half residuals. The finite product expansion turns a nonzero correlation
with one relatively centered input into a nonempty support whose every
active input is centered. No correlation certificate is assumed.
-/

open MeasureTheory Filter
open scoped Topology BigOperators

namespace LinearPointwiseFull.InitialCenteredCorrelation

open AdmissibleGeometry SelectedExtensionFlow SelectedExtension SelectedLaw
  SelectedWitnessCoordinates CanonicalSpatialCentering ExtremalCenteredProducts
  ConditionalCenteredExpansion SelectedWitnessCentering

variable {X Z Y B ι J : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι] [Fintype J] [DecidableEq J]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
  [StandardBorelSpace B] [Nonempty B]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

/-- A true initial-slot correlation with one relative-centered original
input supplies a genuine fully centered nonempty witness support. -/
theorem exists_centered_support
    (G : Geometry μ π T Y B ι) (hπ : Measurable π) (hLaw : OriginalLaws μ π T G)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ j, MeasurePreserving (fun z : J → Y => z j) ρ G.mass)
    (r : J → X → ℝ) (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (hcenter : ∃ j, factorAverage μ π (r j) =ᵐ[μ.map π] 0)
    (Φ : (J → B) → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ z, ‖Φ z‖ ≤ 1)
    (hcorr : (∫ z, Φ (parameterArray G.parameter z) *
      ∏ j, r j (G.spatial none (z j)) ∂ρ) ≠ 0) :
    ∃ active : Finset J, HasCenteredCorrelation G ρ active (fun _ => false) := by
  classical
  let H : J → X → ℝ := fun j => initialCenter μ π (r j)
  let Q : J → Y → ℝ := fun j => H j ∘ G.spatial none
  let M : J → B → ℝ := fun j => singleParameterMean μ π G (r j)
  let P : (J → Y) → (J → B) := parameterArray G.parameter
  have hP : Measurable P := measurable_parameterArray G.parameter G.parameter_measurable
  have hH : ∀ j, Measurable (H j) := fun j => measurable_initialCenter μ π hπ (r j) (hr j)
  have hHb : ∀ j x, ‖H j x‖ ≤ 1 := fun j => norm_initialCenter_le_one μ π (r j) (hrb j)
  have hQ : ∀ j, Measurable (Q j) := fun j => (hH j).comp (G.spatial_measurable none)
  have hQb : ∀ j y, ‖Q j y‖ ≤ 1 := fun j y => hHb j _
  have hQc : ∀ j, factorAverage G.mass G.parameter (Q j) =ᵐ[G.mass.map G.parameter] 0 :=
    fun j => initialCenter_centered μ π G hLaw (r j) (hr j) (hrb j)
  by_contra hnone
  have hzero (K : Finset J) (hKne : K.Nonempty) :
      factorAverage ρ P (fun z => ∏ j ∈ K, Q j (z j)) =ᵐ[ρ.map P] 0 := by
    apply factorAverage_eq_zero_of_parameter_integrals ρ P hP
    · exact Finset.measurable_prod K (fun j _ => (hQ j).comp (measurable_pi_apply j))
    · intro z
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hQb j _)
    · intro Ψ hΨ hΨb
      by_contra hne
      apply hnone
      refine ⟨K, hKne, Ψ, H, (fun _ _ => 0), hΨ, hΨb, hH, hHb,
        (fun _ => measurable_const), (fun _ _ => by norm_num), ?_, ?_⟩
      · intro j hj
        change factorAverage G.mass G.parameter (Q j) =ᵐ[G.mass.map G.parameter] 0
        exact hQc j
      · simpa only [chosenTest, Bool.false_eq_true, ite_false, Q, Function.comp_apply, P] using hne
  have hdecomp (j : J) :
      (fun z : J → Y => r j (G.spatial none (z j))) =ᵐ[ρ]
        fun z => M j (P z j) + 2 * Q j (z j) := by
    filter_upwards [(hmarg j).quasiMeasurePreserving.ae (singleMean_pullback μ π G (r j))]
      with z hz
    change singleSpatialMean μ π (r j) (G.spatial none (z j)) =
      singleParameterMean μ π G (r j) (G.parameter (z j)) at hz
    change r j (G.spatial none (z j)) = M j (G.parameter (z j)) +
      2 * ((r j (G.spatial none (z j)) - singleSpatialMean μ π (r j) (G.spatial none (z j))) / 2)
    rw [hz]
    dsimp only [M]
    ring
  have havg := factorAverage_prod_eq_of_centered_subproducts ρ P hP Finset.univ
    (fun j z => r j (G.spatial none (z j))) (fun j z => Q j (z j))
    (fun j b => M j (b j))
    (fun j => (hQ j).comp (measurable_pi_apply j)) (fun j z => hQb j _)
    hdecomp (fun K _ hK => hzero K hK)
  obtain ⟨j, hj⟩ := hcenter
  have hMzero : (fun b : J → B => M j (b j)) =ᵐ[ρ.map P] 0 :=
    ((G.parameter_spatial_preserving hπ none).comp
      (parameter_eval_preserving G ρ j (hmarg j))).quasiMeasurePreserving.ae hj
  have havgzero : factorAverage ρ P
      (fun z => ∏ j, r j (G.spatial none (z j))) =ᵐ[ρ.map P] 0 := by
    filter_upwards [havg, hMzero] with b hb hzb
    change factorAverage ρ P (fun z => ∏ j, r j (G.spatial none (z j))) b = 0
    rw [hb]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hzb
  let R : (J → Y) → ℝ := fun z => ∏ j, r j (G.spatial none (z j))
  have hR : Measurable R := Finset.measurable_prod _
    (fun j _ => (hr j).comp ((G.spatial_measurable none).comp (measurable_pi_apply j)))
  have hRb : ∀ z, ‖R z‖ ≤ 1 := by
    intro z
    change ‖∏ j, r j (G.spatial none (z j))‖ ≤ 1
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hrb j _)
  have hRi : Integrable R ρ := Integrable.of_bound hR.aestronglyMeasurable 1 (ae_of_all ρ hRb)
  have hΦR : Integrable (fun z => Φ (P z) * R z) ρ :=
    hRi.bdd_mul (hΦ.comp hP).aestronglyMeasurable (ae_of_all ρ (fun z => hΦb (P z)))
  apply hcorr
  change (∫ z, Φ (P z) * R z ∂ρ) = 0
  rw [weighted_factorAverage ρ P hP hR.stronglyMeasurable hRi hΦ.stronglyMeasurable hΦR]
  apply integral_eq_zero_of_ae
  filter_upwards [havgzero] with b hb
  simp only [R, hb, Pi.zero_apply, mul_zero]

end LinearPointwiseFull.InitialCenteredCorrelation

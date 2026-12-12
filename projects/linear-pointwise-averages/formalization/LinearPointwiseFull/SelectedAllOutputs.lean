module

public import LinearPointwiseFull.SelectedCopyBessel
public import LinearPointwiseFull.SelectedWitnessCentering
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-!
# The all-output endpoint of the extremal argument

The conditional copy law on the actual coordinate array implies independence
of complete output groups. A centered group then annihilates every bounded
test of the full parameter array, including the extremal witness test.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

namespace LinearPointwiseFull.SelectedAllOutputs

open ConditionalJoinings AdmissibleGeometry SelectedExtension SelectedExtensionFlow
  SelectedCopyLaw SelectedCopyData SelectedWitnessCoordinates SelectedWitnessCentering
  ExtremalCenteredProducts SelectedLaw

variable {X Z Y B ι J : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]
  [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

theorem pi_map_curry (m : J → ι → Measure X) [∀ j i, IsProbabilityMeasure (m j i)] :
    (Measure.pi (fun p : J × ι => m p.1 p.2)).map
      (fun x j i => x (j, i)) = Measure.pi (fun j => Measure.pi (m j)) := by
  have h := Measure.infinitePi_map_curry m
  simp only [Measure.infinitePi_eq_pi] at h
  convert h using 1
  congr 1

theorem conditionalLaw_outputGroups_of_copyLaw
    (G : Geometry μ π T Y B ι) (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hcopy : OutputCopyLaw G ρ (fun p : J × ι => (p.2, p.1))) :
    ∀ᵐ z ∂ρ.map (parameterArray G.parameter),
      (conditionalLaw ρ (parameterArray G.parameter) z).map
        (fun y j i => G.spatial (some i) (y j)) =
        Measure.pi (fun j => Measure.pi (fun i => conditionalLaw μ π
          (G.parameter_spatial (some i) (z j)))) := by
  let c : ((J × ι) → X) → J → ι → X := fun x j i => x (j, i)
  have hc : Measurable c := Measurable.of_eval (fun j =>
    Measurable.of_eval (fun i => measurable_pi_apply (j, i)))
  have hq : Measurable (fun y : J → Y => fun p : J × ι =>
      G.spatial (some p.2) (y p.1)) := Measurable.of_eval (fun p =>
    (G.spatial_measurable (some p.2)).comp (measurable_pi_apply p.1))
  filter_upwards [hcopy] with z hz
  change (conditionalLaw ρ (parameterArray G.parameter) z).map
      (fun y (p : J × ι) => G.spatial (some p.2) (y p.1)) =
    Measure.pi (fun p : J × ι => conditionalLaw μ π
      (G.parameter_spatial (some p.2) (z p.1))) at hz
  calc
    _ = ((conditionalLaw ρ (parameterArray G.parameter) z).map
        (fun y (p : J × ι) => G.spatial (some p.2) (y p.1))).map c := by
      rw [Measure.map_map hc hq]
      rfl
    _ = (Measure.pi (fun p : J × ι => conditionalLaw μ π
        (G.parameter_spatial (some p.2) (z p.1)))).map c := by rw [hz]
    _ = _ := pi_map_curry (fun j i => conditionalLaw μ π (G.parameter_spatial (some i) (z j)))

theorem integral_outputGroups_eq_zero
    (G : Geometry μ π T Y B ι) (laws : OriginalLaws μ π T G)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ j, MeasurePreserving (fun y : J → Y => y j) ρ G.mass)
    (hcopy : OutputCopyLaw G ρ (fun p : J × ι => (p.2, p.1)))
    (active : Finset J) (j₀ : J) (hj₀ : j₀ ∈ active)
    (F : J → (ι → X) → ℝ) (hF : ∀ j, Measurable (F j)) (hFb : ∀ j x, ‖F j x‖ ≤ 1)
    (hcenter : factorAverage G.mass G.parameter
      (fun y => F j₀ (fun i => G.spatial (some i) y)) =ᵐ[G.mass.map G.parameter] 0)
    (Φ : (J → B) → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ z, ‖Φ z‖ ≤ 1) :
    (∫ y, Φ (parameterArray G.parameter y) *
      ∏ j ∈ active, F j (fun i => G.spatial (some i) (y j)) ∂ρ) = 0 := by
  let P := parameterArray (J := J) G.parameter
  have hP : Measurable P := measurable_parameterArray G.parameter G.parameter_measurable
  let Q : (J → Y) → ℝ := fun y => ∏ j ∈ active, F j (fun i => G.spatial (some i) (y j))
  have hQ : Measurable Q := Finset.measurable_prod active (fun j _ => (hF j).comp
    (Measurable.of_eval (fun i => (G.spatial_measurable (some i)).comp (measurable_pi_apply j))))
  have hQb : ∀ y, ‖Q y‖ ≤ 1 := fun y => by
    change ‖∏ j ∈ active, F j (fun i => G.spatial (some i) (y j))‖ ≤ 1
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hFb j _)
  have hQi : Integrable Q ρ := Integrable.of_bound hQ.aestronglyMeasurable 1 (ae_of_all _ hQb)
  have heval := parameter_eval_preserving G ρ j₀ (hmarg j₀)
  have hzero : ∀ᵐ z ∂ρ.map P,
      (∫ x, F j₀ x ∂Measure.pi (fun i => conditionalLaw μ π
        (G.parameter_spatial (some i) (z j₀)))) = 0 := by
    filter_upwards [heval.quasiMeasurePreserving.ae laws.outputs,
      heval.quasiMeasurePreserving.ae hcenter] with z hz hc
    change (∫ y, F j₀ (fun i => G.spatial (some i) y)
      ∂conditionalLaw G.mass G.parameter (z j₀)) = 0 at hc
    rw [← hz, integral_map (Measurable.of_eval
      (fun i => G.spatial_measurable (some i))).aemeasurable (hF j₀).aestronglyMeasurable]
    exact hc
  let F' : J → (ι → X) → ℝ := fun j x => if j ∈ active then F j x else 1
  have hF' : ∀ j, Measurable (F' j) := fun j => by
    by_cases hj : j ∈ active
    · simpa only [F', ite_eq_left hj] using hF j
    · simp only [F', ite_eq_right hj]
      exact measurable_const
  have htest : Measurable (slotProduct F') := measurable_slotProduct F' hF'
  have hvec : Measurable (fun y : J → Y => fun j i => G.spatial (some i) (y j)) :=
    Measurable.of_eval (fun j => Measurable.of_eval (fun i =>
      (G.spatial_measurable (some i)).comp (measurable_pi_apply j)))
  have hQeq : Q = fun y => slotProduct F' (fun j i => G.spatial (some i) (y j)) := by
    funext y
    exact (Fintype.prod_ite_mem active (fun j => F j (fun i => G.spatial (some i) (y j)))).symm
  have hconditional : factorAverage ρ P Q =ᵐ[ρ.map P] 0 := by
    filter_upwards [conditionalLaw_outputGroups_of_copyLaw G ρ hcopy, hzero] with z hz h0
    change (∫ y, Q y ∂conditionalLaw ρ P z) = 0
    rw [hQeq, ← integral_map hvec.aemeasurable htest.aestronglyMeasurable, hz]
    change (∫ x, ∏ j, F' j (x j) ∂Measure.pi
      (fun j => Measure.pi (fun i => conditionalLaw μ π (G.parameter_spatial (some i) (z j))))) = 0
    rw [integral_fintype_prod_eq_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j₀)
    simpa only [F', ite_eq_left hj₀] using h0
  change (∫ y, Φ (P y) * Q y ∂ρ) = 0
  rw [weighted_factorAverage ρ P hP hQ.stronglyMeasurable hQi hΦ.stronglyMeasurable
    (hQi.bdd_mul (hΦ.comp hP).aestronglyMeasurable (ae_of_all _ (fun y => hΦb (P y))))]
  calc
    _ = ∫ _ : J → B, (0 : ℝ) ∂ρ.map P := by
      apply integral_congr_ae
      filter_upwards [hconditional] with z hz
      simp only [Pi.zero_apply] at hz
      rw [hz, mul_zero]
    _ = 0 := integral_zero _ _

theorem not_hasCenteredCorrelation_all_outputs
    (G : Geometry μ π T Y B ι) (laws : OriginalLaws μ π T G)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ j, MeasurePreserving (fun y : J → Y => y j) ρ G.mass)
    (hcopy : OutputCopyLaw G ρ (fun p : J × ι => (p.2, p.1)))
    (active : Finset J) (kind : J → Bool) (hall : ∀ j ∈ active, kind j = true) :
    ¬ HasCenteredCorrelation G ρ active kind := by
  rintro ⟨hne, Φ, f, F, hΦ, hΦb, hf, hfb, hF, hFb, hcenter, hcor⟩
  obtain ⟨j₀, hj₀⟩ := hne
  have hc : factorAverage G.mass G.parameter
      (fun y => F j₀ (fun i => G.spatial (some i) y)) =ᵐ[G.mass.map G.parameter] 0 := by
    have ht : chosenTest G.spatial kind f F j₀ =
        fun y => F j₀ (fun i => G.spatial (some i) y) := by
      funext y
      simp only [chosenTest, hall j₀ hj₀, ite_true]
    simpa only [ht] using hcenter j₀ hj₀
  have hz := integral_outputGroups_eq_zero G laws ρ hmarg hcopy active j₀ hj₀ F hF hFb hc
    Φ hΦ hΦb
  apply hcor
  apply Eq.trans _ hz
  apply integral_congr_ae
  filter_upwards [] with y
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [chosenTest, hall j hj, ite_true]

end LinearPointwiseFull.SelectedAllOutputs

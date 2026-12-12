module

public import LinearPointwiseFull.SelectedWitnessCentering
public import LinearPointwiseFull.ParameterProductTests
public import LinearPointwiseFull.ResidueSquare

@[expose] public section

/-!
# A genuine centered correlation with one more output slot

This combines the square identity, the exact new spatial coordinates and
the proved centering step. The new original-system laws remain explicit:
their initial and initial-output clauses must be supplied by the separate
small-slot and relative-disjointness arguments. No abstract upgrade axiom
is used or introduced.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace LinearPointwiseFull.SelectedWitnessUpgrade

open AdmissibleGeometry SelectedExtensionFlow SelectedExtensionGeometry
  SelectedExtension SelectedWitnessTests SelectedWitnessCoordinates
  SelectedWitnessCentering ExtremalCenteredProducts
  SelectedTensor SelectedMeasures FlowAverages

variable {J ι X Y B Z : Type*} [Fintype J] [DecidableEq J] [Fintype ι]

/-- The new output test is an explicit function of its actual output array.
Away from the anchor it uses exactly the retained old outputs. -/
def outputTest (active : Finset J) (b : J) (kind : J → Bool)
    (f : J → X → ℝ) (F : J → (ι → X) → ℝ)
    (j : J) (v : WitnessOutputIndex (ι := ι) active b kind → X) : ℝ :=
  if j = b then addedProductTest active b kind f F v
  else F j (fun i => v (Sum.inl i))

theorem measurable_outputTest [MeasurableSpace X]
    (active : Finset J) (b : J) (kind : J → Bool)
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j))
    (F : J → (ι → X) → ℝ) (hF : ∀ j, Measurable (F j)) (j : J) :
    Measurable (outputTest active b kind f F j) := by
  by_cases h : j = b
  · have heq : outputTest active b kind f F j = addedProductTest active b kind f F := by
      funext v
      simp only [outputTest, ite_eq_left h]
    rw [heq]
    exact measurable_addedProductTest active b kind f hf F hF
  · have heq : outputTest active b kind f F j =
        fun v => F j (fun i => v (Sum.inl i)) := by
      funext v
      simp only [outputTest, ite_eq_right h]
    rw [heq]
    exact (hF j).comp (Measurable.of_eval fun i => measurable_pi_apply _)

theorem norm_outputTest_le_one
    (active : Finset J) (b : J) (kind : J → Bool)
    (f : J → X → ℝ) (hf : ∀ j x, ‖f j x‖ ≤ 1)
    (F : J → (ι → X) → ℝ) (hF : ∀ j x, ‖F j x‖ ≤ 1)
    (j : J) (v : WitnessOutputIndex (ι := ι) active b kind → X) :
    ‖outputTest active b kind f F j v‖ ≤ 1 := by
  unfold outputTest
  split_ifs
  · exact norm_addedProductTest_le_one active b kind f hf F hF v
  · exact hF j _

section ActualGeometry

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace B] [MeasurableSpace Z]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}
  (G : Geometry μ π T Y B ι)
  (a : J → ℤ) (ha : ∀ j, a j ≠ 0) (b : J)
  (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
  (hmarg : ∀ j, MeasurePreserving (fun x : J → Y => x j) ρ G.mass)
  (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun j => (a j : ℝ)) t) ρ ρ)
  (active : Finset J) (kind : J → Bool)

/-- The witness's new spatial tests coincide with the functions occurring
in the proved row-column square identity. -/
theorem chosenTest_eq_upgradedTest
    (f : J → X → ℝ) (F : J → (ι → X) → ℝ) (j : J) (z : J → Y) :
    chosenTest
      (geometry μ π T G a ha b ρ hmarg hinv (witnessSelection active b kind)).spatial
      (Function.update kind b true) f (outputTest active b kind f F) j z =
    upgradedTest active b (chosenTest G.spatial kind f F) j z := by
  by_cases h : j = b
  · subst j
    rw [upgraded_anchor_uses_outputs]
    simp only [chosenTest, Function.update_self, ite_true, outputTest]
    rfl
  · rw [upgraded_nonanchor_uses_retained G.spatial active b kind f F j h]
    simp only [chosenTest, Function.update_of_ne h, outputTest, ite_eq_right h]
    rfl

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
  [StandardBorelSpace B] [Nonempty B]

/-- The analytic upgrade produces a real centered spatial correlation with
unchanged support and exactly one additional output choice. -/
theorem hasCenteredCorrelation_upgrade
    (hLaw : OriginalLaws μ π T G)
    (hnew : OriginalLaws μ π T
      (geometry μ π T G a ha b ρ hmarg hinv (witnessSelection active b kind)))
    (hb : b ∈ active) (hkind : kind b = false) (hcard : 1 < active.card)
    (hminimal : ∀ s c, HasCenteredCorrelation G ρ s c → active.card ≤ s.card)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLone : ∀ n y, 1 ≤ L n y)
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hmin : ∀ n y, K n ≤ (L n y : ℝ))
    (σ : Measure (J → J → Y))
    (hρlimit : IsSlotLimit
      (fun n => selectedMeasure volume G.mass (lengthWeight (L n))
        (flowSample G.flow.action (fun j => (a j : ℝ)))) ρ)
    (hσlimit : IsSlotLimit
      (fun n => selectedMeasure volume ρ (lengthWeight (fun z : J → Y => L n (z b)))
        (flowSample (rescaledFlow G.flow a b ρ hinv).action (fun j => (a j : ℝ)))) σ)
    (φ : J → B → ℝ) (hφ : ∀ j, Measurable (φ j)) (hφb : ∀ j v, ‖φ j v‖ ≤ 1)
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j)) (hfb : ∀ j x, ‖f j x‖ ≤ 1)
    (F : J → (ι → X) → ℝ) (hF : ∀ j, Measurable (F j)) (hFb : ∀ j x, ‖F j x‖ ≤ 1)
    (hcenter : ∀ j ∈ active,
      factorAverage G.mass G.parameter (chosenTest G.spatial kind f F j)
        =ᵐ[G.mass.map G.parameter] 0)
    (hcorr : (∫ z, (∏ j, φ j (G.parameter (z j))) *
      ∏ j ∈ active, chosenTest G.spatial kind f F j (z j) ∂ρ) ≠ 0) :
    HasCenteredCorrelation
      (geometry μ π T G a ha b ρ hmarg hinv (witnessSelection active b kind))
      σ active (Function.update kind b true) ∧
    (active.filter (fun j => Function.update kind b true j = true)).card =
      (active.filter (fun j => kind j = true)).card + 1 := by
  let G' := geometry μ π T G a ha b ρ hmarg hinv (witnessSelection active b kind)
  let H := chosenTest G.spatial kind f F
  have heq (j : J) : chosenTest G'.spatial (Function.update kind b true)
      f (outputTest active b kind f F) j = upgradedTest active b H j := by
    funext z
    exact chosenTest_eq_upgradedTest G a ha b ρ hmarg hinv active kind f F j z
  have hH : ∀ j, Measurable (H j) :=
    measurable_chosenTest G.spatial G.spatial_measurable kind f hf F hF
  have hHb : ∀ j y, ‖H j y‖ ≤ 1 :=
    norm_chosenTest_le_one G.spatial kind f hfb F hFb
  have hpositive := ResidueSquare.positive_upgraded_correlation G.mass G.flow a b (ha b) ρ hmarg hinv
    L hLm hLone K hK hmin σ hρlimit hσlimit active hb G.parameter G.parameter_measurable
    φ hφ hφb H hH hHb hcorr
  constructor
  · refine ⟨⟨b, hb⟩, upgradedParameter b φ, f, outputTest active b kind f F,
      measurable_upgradedParameter b φ hφ, norm_upgradedParameter_le_one b φ hφb,
      hf, hfb, measurable_outputTest active b kind f hf F hF,
      norm_outputTest_le_one active b kind f hfb F hFb, ?_, ?_⟩
    · intro j hj
      rw [heq j]
      exact upgraded_tests_centered G hLaw a ha b ρ hmarg hinv active kind hnew
        hb hcard hminimal f hf hfb F hF hFb hcenter j hj
    · have heqIntegral : (∫ z, upgradedParameter b φ (parameterArray G'.parameter z) *
          ∏ j ∈ active, chosenTest G'.spatial (Function.update kind b true)
            f (outputTest active b kind f F) j (z j) ∂σ) =
        ∫ z, upgradedParameter b φ (fun i j => G.parameter (z i j)) *
          ∏ j ∈ active, upgradedTest active b H j (z j) ∂σ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun z => by simp_rw [heq]; rfl)
      rw [heqIntegral]
      exact ne_of_gt hpositive
  · exact output_count_update active b hb kind hkind

/-- An arbitrary bounded parameter test in the old centered correlation
can be replaced by a product test before performing the genuine upgrade. -/
theorem hasCenteredCorrelation_upgrade_of_correlation
    (hLaw : OriginalLaws μ π T G)
    (hnew : OriginalLaws μ π T
      (geometry μ π T G a ha b ρ hmarg hinv (witnessSelection active b kind)))
    (hb : b ∈ active) (hkind : kind b = false) (hcard : 1 < active.card)
    (hminimal : ∀ s c, HasCenteredCorrelation G ρ s c → active.card ≤ s.card)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLone : ∀ n y, 1 ≤ L n y)
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hmin : ∀ n y, K n ≤ (L n y : ℝ))
    (σ : Measure (J → J → Y))
    (hρlimit : IsSlotLimit
      (fun n => selectedMeasure volume G.mass (lengthWeight (L n))
        (flowSample G.flow.action (fun j => (a j : ℝ)))) ρ)
    (hσlimit : IsSlotLimit
      (fun n => selectedMeasure volume ρ (lengthWeight (fun z : J → Y => L n (z b)))
        (flowSample (rescaledFlow G.flow a b ρ hinv).action (fun j => (a j : ℝ)))) σ)
    (hcorr : HasCenteredCorrelation G ρ active kind) :
    HasCenteredCorrelation
      (geometry μ π T G a ha b ρ hmarg hinv (witnessSelection active b kind))
      σ active (Function.update kind b true) ∧
    (active.filter (fun j => Function.update kind b true j = true)).card =
      (active.filter (fun j => kind j = true)).card + 1 := by
  rcases hcorr with ⟨_, Φ, f, F, hΦ, hΦb, hf, hfb, hF, hFb, hcenter, hne⟩
  let Q : (J → Y) → ℝ := fun z => ∏ j ∈ active, chosenTest G.spatial kind f F j (z j)
  have hQ : Measurable Q := Finset.measurable_prod active (fun j _ =>
    (measurable_chosenTest G.spatial G.spatial_measurable kind f hf F hF j).comp
      (measurable_pi_apply j))
  have hQb : ∀ z, ‖Q z‖ ≤ 1 := by
    intro z
    change ‖∏ j ∈ active, chosenTest G.spatial kind f F j (z j)‖ ≤ 1
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _)
      (fun j _ => norm_chosenTest_le_one G.spatial kind f hfb F hFb j (z j))
  obtain ⟨φ, hφ, hφb, hnonzero⟩ :=
    ParameterProductTests.exists_parameter_product_of_nonzero ρ
      (parameterArray G.parameter)
      (measurable_parameterArray G.parameter G.parameter_measurable)
      Q hQ hQb Φ hΦ hΦb hne
  exact hasCenteredCorrelation_upgrade G a ha b ρ hmarg hinv active kind hLaw hnew
    hb hkind hcard hminimal L hLm hLone K hK hmin σ hρlimit hσlimit
    φ hφ hφb f hf hfb F hF hFb hcenter hnonzero

end ActualGeometry

end LinearPointwiseFull.SelectedWitnessUpgrade

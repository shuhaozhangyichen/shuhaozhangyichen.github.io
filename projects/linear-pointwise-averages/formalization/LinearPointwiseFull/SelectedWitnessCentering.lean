module

public import LinearPointwiseFull.ExtremalCenteredProducts
public import LinearPointwiseFull.SelectedExtensionOutputLaw

@[expose] public section

/-!
# Conditional centering of the actual upgraded witness

Minimality annihilates every nonempty proper subproduct. The new anchor
test is precisely such a subproduct. For the other slots, centering is
transported through the actual initial and retained-output conditional
laws. None of these conditional means is added to the witness as an axiom.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace LinearPointwiseFull.SelectedWitnessCentering

open AdmissibleGeometry SelectedExtensionFlow SelectedExtensionGeometry
  SelectedExtension ConditionalJoinings SelectedWitnessTests
  SelectedWitnessCoordinates ExtremalCenteredProducts

variable {X Z Y B ι J : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι] [Fintype J] [DecidableEq J]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
  [StandardBorelSpace B] [Nonempty B]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

/-- Vanishing against all bounded parameter tests detects the zero
conditional mean, by testing against that conditional mean itself. -/
theorem factorAverage_eq_zero_of_parameter_integrals
    {V C : Type*} [MeasurableSpace V] [MeasurableSpace C]
    [StandardBorelSpace V] [Nonempty V]
    (ν : Measure V) [IsProbabilityMeasure ν] (P : V → C) (hP : Measurable P)
    (Q : V → ℝ) (hQ : Measurable Q) (hQb : ∀ x, ‖Q x‖ ≤ 1)
    (hz : ∀ (Φ : C → ℝ), Measurable Φ → (∀ z, ‖Φ z‖ ≤ 1) →
      (∫ x, Φ (P x) * Q x ∂ν) = 0) :
    factorAverage ν P Q =ᵐ[ν.map P] 0 := by
  let g := factorAverage ν P Q
  have hg : Measurable g :=
    (stronglyMeasurable_factorAverage ν P hQ.stronglyMeasurable).measurable
  have hgb : ∀ z, ‖g z‖ ≤ 1 := norm_factorAverage_le ν P hQb
  have hsquare : (∫ z, (g z)^2 ∂ν.map P) = 0 := by
    rw [← integral_factorAverage_sq ν P hP hQ.stronglyMeasurable hQb]
    simpa only [g, mul_comm] using hz g hg hgb
  have hgi : Integrable g (ν.map P) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hgb)
  have hgsqi : Integrable (fun z => (g z)^2) (ν.map P) := by
    simpa only [pow_two] using hgi.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hgb)
  have hzero := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (g z)) hgsqi).mp hsquare
  filter_upwards [hzero] with z hz
  exact sq_eq_zero_iff.mp hz

/-- The minimal support bound alone kills a smaller nonempty centered
subproduct. Maximality of the output count is not needed here. -/
theorem proper_subproduct_centered_of_minimal
    (G : Geometry μ π T Y B ι) (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (k : ℕ)
    (hminimal : ∀ s c, HasCenteredCorrelation G ρ s c → k ≤ s.card)
    (K : Finset J) (hKne : K.Nonempty) (hK : K.card < k) (kind : J → Bool)
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j)) (hfb : ∀ j x, ‖f j x‖ ≤ 1)
    (F : J → (ι → X) → ℝ) (hF : ∀ j, Measurable (F j)) (hFb : ∀ j x, ‖F j x‖ ≤ 1)
    (hcenter : ∀ j ∈ K,
      factorAverage G.mass G.parameter (chosenTest G.spatial kind f F j)
        =ᵐ[G.mass.map G.parameter] 0) :
    factorAverage ρ (parameterArray G.parameter)
      (fun z => ∏ j ∈ K, chosenTest G.spatial kind f F j (z j))
        =ᵐ[ρ.map (parameterArray G.parameter)] 0 := by
  apply factorAverage_eq_zero_of_parameter_integrals ρ (parameterArray G.parameter)
    (measurable_parameterArray G.parameter G.parameter_measurable)
  · exact Finset.measurable_prod K (fun j _ =>
      (measurable_chosenTest G.spatial G.spatial_measurable kind f hf F hF j).comp
        (measurable_pi_apply j))
  · intro z
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _)
      (fun j _ => norm_chosenTest_le_one G.spatial kind f hfb F hFb j (z j))
  · intro Φ hΦ hΦb
    by_contra h
    exact (not_le_of_gt hK) (hminimal K kind
      ⟨hKne, Φ, f, F, hΦ, hΦb, hf, hfb, hF, hFb, hcenter, h⟩)

/-- The new anchor test is centered in the selected law on the full
parameter array. This is a consequence of strict support minimality. -/
theorem upgraded_anchor_centered
    (G : Geometry μ π T Y B ι) (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (active : Finset J) (b : J) (hb : b ∈ active) (hcard : 1 < active.card)
    (hminimal : ∀ s c, HasCenteredCorrelation G ρ s c → active.card ≤ s.card)
    (kind : J → Bool)
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j)) (hfb : ∀ j x, ‖f j x‖ ≤ 1)
    (F : J → (ι → X) → ℝ) (hF : ∀ j, Measurable (F j)) (hFb : ∀ j x, ‖F j x‖ ≤ 1)
    (hcenter : ∀ j ∈ active,
      factorAverage G.mass G.parameter (chosenTest G.spatial kind f F j)
        =ᵐ[G.mass.map G.parameter] 0) :
    factorAverage ρ (parameterArray G.parameter)
      (upgradedTest active b (chosenTest G.spatial kind f F) b)
        =ᵐ[ρ.map (parameterArray G.parameter)] 0 := by
  have hsize : (active.erase b).card + 1 = active.card :=
    Finset.card_erase_add_one hb
  have hne : (active.erase b).Nonempty := Finset.card_pos.mp (by omega)
  have heq : upgradedTest active b (chosenTest G.spatial kind f F) b =
      fun z => ∏ j ∈ active.erase b, chosenTest G.spatial kind f F j (z j) := by
    funext z
    simp only [upgradedTest, ite_true]
  rw [heq]
  exact proper_subproduct_centered_of_minimal G ρ active.card hminimal
      (active.erase b) hne (by omega) kind f hf hfb F hF hFb
      (fun j hj => hcenter j (Finset.mem_of_mem_erase hj))

/-- Equality of actual conditional distributions transports a conditional
mean. The parameter map has its actual measure-preserving marginal. -/
theorem factorAverage_transport_of_conditionalLaw
    {V C D A : Type*} [MeasurableSpace V] [MeasurableSpace C]
    [MeasurableSpace D] [MeasurableSpace A] [StandardBorelSpace V] [Nonempty V]
    (ν : Measure V) [IsProbabilityMeasure ν]
    (η : Measure Y) [IsProbabilityMeasure η]
    (P : V → C) (R : Y → D) (p : C → D)
    (hp : MeasurePreserving p (ν.map P) (η.map R))
    (q : V → A) (r : Y → A) (hq : Measurable q) (hr : Measurable r)
    (hlaw : ∀ᵐ z ∂ν.map P,
      (conditionalLaw ν P z).map q = (conditionalLaw η R (p z)).map r)
    (f : A → ℝ) (hf : Measurable f)
    (hcenter : factorAverage η R (f ∘ r) =ᵐ[η.map R] 0) :
    factorAverage ν P (f ∘ q) =ᵐ[ν.map P] 0 := by
  filter_upwards [hlaw, hp.quasiMeasurePreserving.ae hcenter] with z hz hc
  change (∫ x, f (q x) ∂conditionalLaw ν P z) = 0
  rw [← integral_map hq.aemeasurable hf.aestronglyMeasurable, hz,
    integral_map hr.aemeasurable hf.aestronglyMeasurable]
  exact hc

/-- The anchor coordinate has the original parameter marginal. -/
theorem parameter_eval_preserving
    (G : Geometry μ π T Y B ι) (ρ : Measure (J → Y))
    (b : J) (hb : MeasurePreserving (fun x : J → Y => x b) ρ G.mass) :
    MeasurePreserving (fun z : J → B => z b)
      (ρ.map (parameterArray G.parameter)) (G.mass.map G.parameter) := by
  constructor
  · exact measurable_pi_apply b
  · rw [Measure.map_map (measurable_pi_apply b)
      (measurable_parameterArray G.parameter G.parameter_measurable)]
    change ρ.map (G.parameter ∘ (fun x : J → Y => x b)) = G.mass.map G.parameter
    rw [← Measure.map_map G.parameter_measurable hb.measurable, hb.map_eq]

section ActualExtension

variable (G : Geometry μ π T Y B ι) (hLaw : OriginalLaws μ π T G)
  (a : J → ℤ) (ha : ∀ j, a j ≠ 0) (b : J)
  (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
  (hmarg : ∀ j, MeasurePreserving (fun x : J → Y => x j) ρ G.mass)
  (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun j => (a j : ℝ)) t) ρ ρ)
  (active : Finset J) (kind : J → Bool)
  (hnew : OriginalLaws μ π T
    (geometry μ π T G a ha b ρ hmarg hinv (witnessSelection active b kind)))

include hLaw hnew

/-- The new output law gives the exact old full-output distribution at the
anchor after projecting away the newly added coordinates. -/
theorem retained_outputs_conditionalLaw :
    ∀ᵐ z ∂ρ.map (parameterArray G.parameter),
      (conditionalLaw ρ (parameterArray G.parameter) z).map
        (fun y i => G.spatial (some i) (y b)) =
      (conditionalLaw G.mass G.parameter (z b)).map
        (fun y i => G.spatial (some i) y) := by
  classical
  let W := WitnessOutputIndex (ι := ι) active b kind
  let q := outputCoordinates G.spatial active b kind
  let r : (W → X) → (ι → X) := fun v i => v (Sum.inl i)
  have hq : Measurable q := Measurable.of_eval (fun w =>
    (G.spatial_measurable (witnessSelection active b kind w).2).comp
      (measurable_pi_apply _))
  have hr : Measurable r := Measurable.of_eval (fun i => measurable_pi_apply _)
  have houts := hnew.outputs
  change ∀ᵐ z ∂ρ.map (parameterArray G.parameter),
    (conditionalLaw ρ (parameterArray G.parameter) z).map q =
      Measure.pi (fun w : W => conditionalLaw μ π
        (G.parameter_spatial (witnessSelection active b kind w).2
          (z (witnessSelection active b kind w).1))) at houts
  filter_upwards [houts,
    (parameter_eval_preserving G ρ b (hmarg b)).quasiMeasurePreserving.ae hLaw.outputs]
      with z hz hold
  rw [hold]
  let m : W → Measure X := fun w => conditionalLaw μ π
    (G.parameter_spatial (witnessSelection active b kind w).2
      (z (witnessSelection active b kind w).1))
  have hproj : MeasurePreserving r (Measure.pi m)
      (Measure.pi (fun i => m (Sum.inl i))) :=
    measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi m)
  calc
    _ = ((conditionalLaw ρ (parameterArray G.parameter) z).map q).map r :=
      (Measure.map_map hr hq).symm
    _ = (Measure.pi m).map r := congrArg (fun ν => ν.map r) hz
    _ = _ := hproj.map_eq

/-- Both possible old spatial tests remain centered when pulled through
the anchor. Their distribution is justified by the actual new laws. -/
theorem retained_chosenTest_centered
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j))
    (F : J → (ι → X) → ℝ) (hF : ∀ j, Measurable (F j))
    (j : J)
    (hcenter : factorAverage G.mass G.parameter (chosenTest G.spatial kind f F j)
      =ᵐ[G.mass.map G.parameter] 0) :
    factorAverage ρ (parameterArray G.parameter)
      (fun z => chosenTest G.spatial kind f F j (z b))
        =ᵐ[ρ.map (parameterArray G.parameter)] 0 := by
  by_cases hc : kind j = true
  · have heq : chosenTest G.spatial kind f F j =
        (F j) ∘ (fun y i => G.spatial (some i) y) := by
      funext y
      simp only [chosenTest, ite_eq_left hc, Function.comp_apply]
    rw [heq] at hcenter ⊢
    have hlaw := retained_outputs_conditionalLaw G hLaw a ha b ρ hmarg hinv active kind hnew
    have hm : Measurable (fun y : Y => fun i => G.spatial (some i) y) :=
      Measurable.of_eval (fun i => G.spatial_measurable (some i))
    have hm' : Measurable (fun z : J → Y => fun i => G.spatial (some i) (z b)) :=
      hm.comp (measurable_pi_apply b)
    have ht := factorAverage_transport_of_conditionalLaw ρ G.mass
      (parameterArray G.parameter) G.parameter (fun z : J → B => z b)
      (parameter_eval_preserving G ρ b (hmarg b))
      (fun z : J → Y => fun i => G.spatial (some i) (z b))
      (fun y i => G.spatial (some i) y) hm' hm hlaw (F j) (hF j) hcenter
    exact ht
  · have heq : chosenTest G.spatial kind f F j = (f j) ∘ G.spatial none := by
      funext y
      simp only [chosenTest, ite_eq_right hc, Function.comp_apply]
    rw [heq] at hcenter ⊢
    have hlaw : ∀ᵐ z ∂ρ.map (parameterArray G.parameter),
        (conditionalLaw ρ (parameterArray G.parameter) z).map
            (fun y => G.spatial none (y b)) =
          (conditionalLaw G.mass G.parameter (z b)).map (G.spatial none) := by
      filter_upwards [hnew.initial,
        (parameter_eval_preserving G ρ b (hmarg b)).quasiMeasurePreserving.ae hLaw.initial]
          with z hz hold
      exact hz.trans hold.symm
    have ht := factorAverage_transport_of_conditionalLaw ρ G.mass
      (parameterArray G.parameter) G.parameter (fun z : J → B => z b)
      (parameter_eval_preserving G ρ b (hmarg b))
      (fun y : J → Y => G.spatial none (y b)) (G.spatial none)
      ((G.spatial_measurable none).comp (measurable_pi_apply b))
      (G.spatial_measurable none) hlaw (f j) (hf j) hcenter
    exact ht

/-- All tests in the actual upgraded correlation are centered: the anchor
uses strict minimality, while the other slots use the new conditional laws. -/
theorem upgraded_tests_centered
    (hb : b ∈ active) (hcard : 1 < active.card)
    (hminimal : ∀ s c, HasCenteredCorrelation G ρ s c → active.card ≤ s.card)
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j)) (hfb : ∀ j x, ‖f j x‖ ≤ 1)
    (F : J → (ι → X) → ℝ) (hF : ∀ j, Measurable (F j)) (hFb : ∀ j x, ‖F j x‖ ≤ 1)
    (hcenter : ∀ j ∈ active,
      factorAverage G.mass G.parameter (chosenTest G.spatial kind f F j)
        =ᵐ[G.mass.map G.parameter] 0) :
    ∀ j ∈ active,
      factorAverage ρ (parameterArray G.parameter)
        (upgradedTest active b (chosenTest G.spatial kind f F) j)
          =ᵐ[ρ.map (parameterArray G.parameter)] 0 := by
  intro j hj
  by_cases hjb : j = b
  · subst j
    exact upgraded_anchor_centered G ρ active b hb hcard hminimal kind
      f hf hfb F hF hFb hcenter
  · have ht := retained_chosenTest_centered G hLaw a ha b ρ hmarg hinv active kind hnew
      f hf F hF j (hcenter j hj)
    have heq : upgradedTest active b (chosenTest G.spatial kind f F) j =
        fun z => chosenTest G.spatial kind f F j (z b) := by
      funext z
      simp only [upgradedTest, ite_eq_right hjb]
    rw [heq]
    exact ht

end ActualExtension

end LinearPointwiseFull.SelectedWitnessCentering

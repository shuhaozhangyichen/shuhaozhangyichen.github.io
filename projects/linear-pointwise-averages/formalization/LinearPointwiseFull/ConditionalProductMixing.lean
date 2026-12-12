module

public import LinearPointwiseFull.ConditionalProductSquare
public import LinearPointwiseFull.WeightedProductMixing
public import LinearPointwiseFull.RelativeMixingFromDescent
public import LinearPointwiseFull.RelativeMixingBridge
public import LinearPointwiseFull.BaseCoordinateBoxDensity

/-!
# Relative weak mixing of the actual parameter product

The conditional product law is used on the true relative square.  Parameter
rectangles and coordinate boxes generate its whole sigma-algebra.  Weighted
centered tensor estimates therefore imply invariant descent for every
measurable function, and the proved reverse bridge gives the full relative
correlation-energy property.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace LinearPointwiseFull.ConditionalProductMixing

open ConditionalJoinings ConditionalBessel ConditionalCorrelation SelectedExtension
  FlowMean RelativeInvariantDescent RelativeWeakMixingDescent ConditionalProductSquare
  WeightedProductMixing BaseCoordinateBoxDensity RelativeMixingFromDescent
  RelativeMixingBridge RelativeMixingPowers CopyReplacement

variable {J X Z B : Type*} [Fintype J]
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace B]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace B] [Nonempty B]

set_option maxHeartbeats 1600000 in
theorem relativeWeaklyMixing_parameterProduct
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (η : Measure (B × (J → X))) [IsProbabilityMeasure η] (b : J → B → Z)
    (hb : ∀ j, MeasurePreserving (b j) (η.map Prod.fst) (μ.map π))
    (hbase : ∀ j, ∀ᵐ y ∂η, π (y.2 j) = b j y.1)
    (hproduct : ∀ᵐ z ∂η.map Prod.fst,
      (conditionalLaw η Prod.fst z).map Prod.snd =
        Measure.pi (fun j => conditionalLaw μ π (b j z)))
    (R : (B × (J → X)) ≃ᵐ (B × (J → X))) (hR : MeasurePreserving R η η)
    (S : B ≃ᵐ B) (hPS : ∀ᵐ y ∂η, (R y).1 = S y.1)
    (T : X ≃ᵐ X) (k : J → ℤ)
    (hcoord : ∀ j, ∀ᵐ y ∂η, (R y).2 j = integerIterate T (k j) (y.2 j))
    (hmix : ∀ j, HasRelativeCorrelationDecay μ π T (k j)) :
    DistalModel.RelativeWeaklyMixing η Prod.fst R := by
  classical
  let δ := relativeJoining η η Prod.fst Prod.fst
  let P : (B × (J → X)) × (B × (J → X)) → B := fun q => q.1.1
  letI : IsProbabilityMeasure δ := relativeJoining_isProbabilityMeasure η η Prod.fst Prod.fst measurable_fst
  have hP : Measurable P := measurable_fst.fst
  have hR2 : MeasurePreserving (Prod.map R R) δ δ :=
    relativeJoining_measurePreserving η η Prod.fst Prod.fst measurable_fst measurable_fst rfl
      R R S hR hR hPS hPS
  have hmap : δ.map P = η.map Prod.fst :=
    relativeJoining_map_factor η η Prod.fst Prod.fst measurable_fst
  have hl : MeasurePreserving (Prod.fst : (B × (J → X)) × (B × (J → X)) → B × (J → X)) δ η :=
    ⟨measurable_fst, relativeJoining_fst η η Prod.fst Prod.fst measurable_fst⟩
  have hr : MeasurePreserving (Prod.snd : (B × (J → X)) × (B × (J → X)) → B × (J → X)) δ η :=
    ⟨measurable_snd, relativeJoining_snd η η Prod.fst Prod.fst measurable_fst rfl⟩
  have hb2 : ∀ j : J ⊕ J, MeasurePreserving (Sum.elim b b j) (δ.map P) (μ.map π) := by
    intro j
    rw [hmap]
    cases j with
    | inl j => exact hb j
    | inr j => exact hb j
  have hbase2 : ∀ j : J ⊕ J, π ∘ squareCoordinate j =ᵐ[δ] Sum.elim b b j ∘ P :=
    square_coordinate_same_base η π b hbase
  have hproduct2 : ∀ᵐ z ∂δ.map P,
      (conditionalLaw δ P z).map (fun q j => squareCoordinate j q) =
        Measure.pi (fun j : J ⊕ J => conditionalLaw μ π (Sum.elim b b j z)) :=
    square_conditional_product μ π η b hproduct
  have hPS2 : P ∘ Prod.map R R =ᵐ[δ] S ∘ P := hl.quasiMeasurePreserving.ae hPS
  have hcoord2 : ∀ j : J ⊕ J, squareCoordinate j ∘ Prod.map R R =ᵐ[δ]
      integerIterate T (Sum.elim k k j) ∘ squareCoordinate j := by
    intro j
    cases j with
    | inl j => exact hl.quasiMeasurePreserving.ae (hcoord j)
    | inr j => exact hr.quasiMeasurePreserving.ae (hcoord j)
  have hmix2 : ∀ j : J ⊕ J, HasRelativeCorrelationDecay μ π T (Sum.elim k k j) := by
    intro j
    cases j with
    | inl j => exact hmix j
    | inr j => exact hmix j
  apply relativeWeaklyMixing_of_preserving_squareInvariantDescent η Prod.fst measurable_fst R hR2
  intro F hF hFinv
  apply invariant_factor_of_base_coordinateBoxes δ P hP squareParameter measurable_squareParameter
    squareCoordinate measurable_squareCoordinate squareCoordinates_generate (Prod.map R R) ?_ F hF hFinv
  intro E hE s hs
  let A := (fun q : (B × (J → X)) × (B × (J → X)) =>
    (squareParameter q, fun j : J ⊕ J => squareCoordinate j q)) ⁻¹' (E ×ˢ Set.pi univ s)
  have hA : MeasurableSet A :=
    (measurable_squareParameter.prodMk (Measurable.of_eval measurable_squareCoordinate))
      (hE.prod (MeasurableSet.univ_pi hs))
  let v : Lp ℝ 2 δ := indicatorConstLp 2 hA (measure_ne_top δ _) 1
  let Φ : B → ℝ := fun z => E.indicator (fun _ => (1 : ℝ)) (z, z)
  have hΦ : Measurable Φ := (measurable_const.indicator hE).comp (measurable_id.prodMk measurable_id)
  have hΦb : ∀ z, ‖Φ z‖ ≤ 1 := by
    intro z
    by_cases hz : (z, z) ∈ E <;> simp [Φ, hz]
  let u : J ⊕ J → X → ℝ := fun j => (s j).indicator (fun _ => 1)
  have hu : ∀ j, Measurable (u j) := fun j => measurable_const.indicator (hs j)
  have hu01 : ∀ j x, u j x ∈ Icc (0 : ℝ) 1 := by
    intro j x
    by_cases hx : x ∈ s j <;> simp [u, hx]
  have hv : (v : ((B × (J → X)) × (B × (J → X))) → ℝ) =ᵐ[δ]
      weightedTensor P squareCoordinate Φ u := by
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := δ)
      (hs := hA) (hμs := measure_ne_top δ _) (c := (1 : ℝ)),
      relativeJoining_ae_same_fibre η η Prod.fst Prod.fst measurable_fst measurable_fst rfl]
      with q hq hsame
    have hQ : squareParameter q = (P q, P q) := Prod.ext rfl hsame.symm
    have hmem : q ∈ A ↔ (P q, P q) ∈ E ∧ ∀ j : J ⊕ J, squareCoordinate j q ∈ s j := by
      change (squareParameter q ∈ E ∧ (fun j => squareCoordinate j q) ∈ Set.pi univ s) ↔ _
      rw [hQ]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
    rw [hq]
    by_cases hEq : (P q, P q) ∈ E
    · by_cases hall : ∀ j : J ⊕ J, squareCoordinate j q ∈ s j
      · rw [indicator_of_mem (hmem.mpr ⟨hEq, hall⟩)]
        change 1 = E.indicator (fun _ => 1) (P q, P q) * ∏ j, u j (squareCoordinate j q)
        rw [indicator_of_mem hEq, one_mul]
        symm
        exact Finset.prod_eq_one (fun j _ => indicator_of_mem (hall j) _)
      · rw [indicator_of_notMem (fun h => hall (hmem.mp h).2)]
        obtain ⟨j, hj⟩ := not_forall.mp hall
        have hz : (∏ j, u j (squareCoordinate j q)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)
        change 0 = Φ (P q) * ∏ j, u j (squareCoordinate j q)
        rw [hz, mul_zero]
    · rw [indicator_of_notMem (fun h => hEq (hmem.mp h).1)]
      change 0 = E.indicator (fun _ => 1) (P q, P q) * ∏ j, u j (squareCoordinate j q)
      rw [indicator_of_notMem hEq, zero_mul]
  have hce := condExp_centered_weightedTensor_eq_zero μ δ π hπ P hP
    squareCoordinate (Sum.elim b b) measurable_squareCoordinate hb2 hbase2 hproduct2
    (Prod.map R R) hR2 S S.measurable hPS2 T (Sum.elim k k) hcoord2 hmix2 Φ hΦ hΦb u hu hu01
  have hCB : (condExpL2 ℝ ℝ hP.comap_le v : ((B × (J → X)) × (B × (J → X))) → ℝ) =ᵐ[δ]
      δ[weightedTensor P squareCoordinate Φ u | (inferInstance : MeasurableSpace B).comap P] := by
    have h := (Lp.memLp v).condExpL2_ae_eq_condExp (𝕜 := ℝ) hP.comap_le
    rw [Lp.toLp_coeFn] at h
    exact h.trans (condExp_congr_ae hv)
  let G : Lp ℝ 2 δ := v - (condExpL2 ℝ ℝ hP.comap_le v : Lp ℝ 2 δ)
  have hG : (G : ((B × (J → X)) × (B × (J → X))) → ℝ) =ᵐ[δ]
      weightedTensor P squareCoordinate Φ u -
        δ[weightedTensor P squareCoordinate Φ u | (inferInstance : MeasurableSpace B).comap P] :=
    (Lp.coeFn_sub v (condExpL2 ℝ ℝ hP.comap_le v)).trans (hv.sub hCB)
  change condExpL2 ℝ ℝ (invariantSigma_le (Prod.map R R) δ) G = 0
  apply Subtype.ext
  apply Lp.ext
  have hproj := (Lp.memLp G).condExpL2_ae_eq_condExp (𝕜 := ℝ) (invariantSigma_le (Prod.map R R) δ)
  rw [Lp.toLp_coeFn] at hproj
  exact ((hproj.trans (condExp_congr_ae hG)).trans hce).trans
    (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := δ)).symm

end LinearPointwiseFull.ConditionalProductMixing

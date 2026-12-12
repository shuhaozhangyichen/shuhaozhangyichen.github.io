module

public import LinearPointwiseFull.FiniteProductInvariantDescent

/-!
# Invariant descent on the square of the actual relative square

The twice-relative joining is identified with four conditionally independent
original coordinates.  Its conditional product law is derived from two
applications of uniqueness of disintegration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace LinearPointwiseFull.RelativeSquareWeakMixing

open ConditionalJoinings ConditionalBessel RelativeWeakMixingDescent
  RelativeInvariantDescent FiniteProductInvariantDescent

abbrev FourIndex := Fin 2 ⊕ Fin 2

def fourCoordinates {X : Type*} : FourIndex → (X × X) × (X × X) → X
  | Sum.inl i, q => ![q.1.1, q.1.2] i
  | Sum.inr i, q => ![q.2.1, q.2.2] i

def fourEquiv (X : Type*) [MeasurableSpace X] :
    ((X × X) × (X × X)) ≃ᵐ (FourIndex → X) :=
  (MeasurableEquiv.prodCongr MeasurableEquiv.finTwoArrow.symm
    MeasurableEquiv.finTwoArrow.symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : FourIndex => X)).symm

theorem fourEquiv_apply {X : Type*} [MeasurableSpace X] :
    (fourEquiv X : ((X × X) × (X × X)) → FourIndex → X) =
      (fun q i => fourCoordinates i q) := by
  funext q i
  rcases i with i | i <;> fin_cases i <;> rfl

theorem measurable_fourCoordinates {X : Type*} [MeasurableSpace X] (i : FourIndex) :
    Measurable (fourCoordinates (X := X) i) := by
  rcases i with i | i <;> fin_cases i
  · exact measurable_fst.fst
  · exact measurable_fst.snd
  · exact measurable_snd.fst
  · exact measurable_snd.snd

theorem fourCoordinates_generate {X : Type*} [MeasurableSpace X] :
    (inferInstance : MeasurableSpace ((X × X) × (X × X))) =
      (inferInstance : MeasurableSpace (FourIndex → X)).comap (fun q i => fourCoordinates i q) := by
  rw [← fourEquiv_apply]
  exact (fourEquiv X).measurableEmbedding.comap_eq.symm

theorem fourCoordinates_map_product {X : Type*} [MeasurableSpace X]
    (η : Measure X) [SigmaFinite η] :
    ((η.prod η).prod (η.prod η)).map (fun q i => fourCoordinates i q) =
      Measure.pi (fun _ : FourIndex => η) := by
  have htwo := MeasurePreserving.symm MeasurableEquiv.finTwoArrow (measurePreserving_finTwoArrow η)
  have hfour := (measurePreserving_sumPiEquivProdPi_symm (fun _ : FourIndex => η)).comp
    (htwo.prod htwo)
  rw [← fourEquiv_apply]
  exact hfour.map_eq

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

theorem relativeSquare_four_conditional_product
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π) :
    let γ := relativeJoining μ μ π π
    let P : X × X → Z := fun xy => π xy.1
    let δ := relativeJoining γ γ P P
    ∀ᵐ z ∂δ.map (fun q : (X × X) × (X × X) => P q.1),
      (conditionalLaw δ (fun q => P q.1) z).map (fun q i => fourCoordinates i q) =
        Measure.pi (fun _ : FourIndex => conditionalLaw μ π z) := by
  let γ := relativeJoining μ μ π π
  let P : X × X → Z := fun xy => π xy.1
  let δ := relativeJoining γ γ P P
  have hP : Measurable P := hπ.comp measurable_fst
  have hmap : δ.map (fun q : (X × X) × (X × X) => P q.1) = μ.map π := by
    rw [relativeJoining_map_factor γ γ P P hP]
    exact relativeJoining_map_factor μ μ π π hπ
  have hcδ := relativeJoining_conditionalLaw γ γ P P hP hP rfl
  have hcγ := relativeJoining_conditionalLaw μ μ π π hπ hπ rfl
  rw [relativeJoining_map_factor μ μ π π hπ] at hcδ
  change ∀ᵐ z ∂δ.map (fun q : (X × X) × (X × X) => P q.1), _
  rw [hmap]
  filter_upwards [hcδ, hcγ] with z hzδ hzγ
  rw [hzδ, relativeKernel_apply, hzγ, relativeKernel_apply]
  exact fourCoordinates_map_product (conditionalLaw μ π z)

theorem relativeSquare_four_same_base
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π) :
    let γ := relativeJoining μ μ π π
    let P : X × X → Z := fun xy => π xy.1
    let δ := relativeJoining γ γ P P
    ∀ i : FourIndex, (π ∘ fourCoordinates i) =ᵐ[δ] (fun q => P q.1) := by
  let γ := relativeJoining μ μ π π
  let P : X × X → Z := fun xy => π xy.1
  let δ := relativeJoining γ γ P P
  have hP : Measurable P := hπ.comp measurable_fst
  have hl : MeasurePreserving (Prod.fst : (X × X) × (X × X) → X × X) δ γ :=
    ⟨measurable_fst, relativeJoining_fst γ γ P P hP⟩
  have hr : MeasurePreserving (Prod.snd : (X × X) × (X × X) → X × X) δ γ :=
    ⟨measurable_snd, relativeJoining_snd γ γ P P hP rfl⟩
  have hγ := relativeJoining_ae_same_fibre μ μ π π hπ hπ rfl
  have hδ := relativeJoining_ae_same_fibre γ γ P P hP hP rfl
  change ∀ i : FourIndex, (π ∘ fourCoordinates i) =ᵐ[δ] (fun q => P q.1)
  intro i
  filter_upwards [hl.quasiMeasurePreserving.ae hγ, hr.quasiMeasurePreserving.ae hγ, hδ]
    with q hql hqr hqδ
  rcases i with i | i <;> fin_cases i
  · rfl
  · exact hql.symm
  · exact hqδ.symm
  · exact hqr.symm.trans hqδ.symm

/-- Relative weak mixing persists for the actual relatively independent
square, in the invariant-descent formulation needed for component ergodicity. -/
theorem squareInvariantDescent_relativeSquare
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S) (a : ℤ)
    (hmix : HasRelativeCorrelationDecay μ π T a) :
    let γ := relativeJoining μ μ π π
    let P : X × X → Z := fun xy => π xy.1
    SquareInvariantDescent γ P
      ((integerMeasurableEquiv T a).prodCongr (integerMeasurableEquiv T a)) := by
  let γ := relativeJoining μ μ π π
  let P : X × X → Z := fun xy => π xy.1
  let δ := relativeJoining γ γ P P
  let Q : (X × X) × (X × X) → Z := fun q => P q.1
  let U : (X × X) ≃ᵐ (X × X) :=
    (integerMeasurableEquiv T a).prodCongr (integerMeasurableEquiv T a)
  have hP : Measurable P := hπ.comp measurable_fst
  have hQ : Measurable Q := hP.comp measurable_fst
  letI : IsProbabilityMeasure γ := relativeJoining_isProbabilityMeasure μ μ π π hπ
  letI : IsProbabilityMeasure δ := relativeJoining_isProbabilityMeasure γ γ P P hP
  have hTa : MeasurePreserving (integerMeasurableEquiv T a) μ μ := by
    simpa only [coe_integerMeasurableEquiv] using measurePreserving_integerIterate T hT a
  have hπa : ∀ᵐ x ∂μ, π (integerMeasurableEquiv T a x) = integerMeasurableEquiv S a (π x) := by
    simpa only [coe_integerMeasurableEquiv] using
      Eventually.of_forall (factor_semiconj_integer π T S hfactor a)
  have hU : MeasurePreserving U γ γ :=
    relativeJoining_measurePreserving μ μ π π hπ hπ rfl
      (integerMeasurableEquiv T a) (integerMeasurableEquiv T a)
      (integerMeasurableEquiv S a) hTa hTa hπa hπa
  have hPU : ∀ xy, P (U xy) = integerMeasurableEquiv S a (P xy) := by
    rintro ⟨x, y⟩
    change π (integerMeasurableEquiv T a x) = integerMeasurableEquiv S a (π x)
    simpa only [coe_integerMeasurableEquiv] using factor_semiconj_integer π T S hfactor a x
  have hR : MeasurePreserving (Prod.map U U) δ δ :=
    relativeJoining_measurePreserving γ γ P P hP hP rfl U U
      (integerMeasurableEquiv S a) hU hU (Eventually.of_forall hPU) (Eventually.of_forall hPU)
  have hmap : δ.map Q = μ.map π := by
    rw [relativeJoining_map_factor γ γ P P hP]
    exact relativeJoining_map_factor μ μ π π hπ
  have hb : ∀ _i : FourIndex, MeasurePreserving (id : Z → Z) (δ.map Q) (μ.map π) := by
    intro i
    exact ⟨measurable_id, by rw [Measure.map_id, hmap]⟩
  have hsem : ∀ i : FourIndex, (fourCoordinates i ∘ Prod.map U U) =ᵐ[δ]
      (integerIterate T a ∘ fourCoordinates i) := by
    intro i
    apply Eventually.of_forall
    rintro ⟨⟨x, y⟩, ⟨z, w⟩⟩
    rcases i with i | i <;> fin_cases i
    all_goals
      change integerMeasurableEquiv T a _ = integerIterate T a _
      rw [coe_integerMeasurableEquiv]
      rfl
  change SquareInvariantDescent γ P U
  intro F hF hinv
  apply invariant_factor_of_conditional_product μ δ π hπ Q hQ fourCoordinates (fun _ => id)
    measurable_fourCoordinates fourCoordinates_generate hb
      (relativeSquare_four_same_base μ π hπ) (relativeSquare_four_conditional_product μ π hπ)
      (Prod.map U U) hR T (fun _ => a) hsem (fun _ => hmix) F hF
  filter_upwards [hinv] with q hq
  rcases q with ⟨xy, zw⟩
  exact hq

end LinearPointwiseFull.RelativeSquareWeakMixing

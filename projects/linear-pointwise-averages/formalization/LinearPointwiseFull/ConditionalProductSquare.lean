module

public import LinearPointwiseFull.CopyObservationSystem
public import LinearPointwiseFull.FiniteProductInvariantDescent

/-!
# The true conditional law of a parameter product and its relative square

The two copies retain both parameter coordinates globally.  Their parameters
are equal only almost everywhere under the relative joining; no diagonal
identity is imposed on the underlying measurable space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.ConditionalProductSquare

open ConditionalJoinings CopyReplacement

variable {J X B : Type*} [Fintype J] [MeasurableSpace X] [MeasurableSpace B]

def squareCoordinate : J ⊕ J → (B × (J → X)) × (B × (J → X)) → X
  | Sum.inl j, q => q.1.2 j
  | Sum.inr j, q => q.2.2 j

def squareParameter (q : (B × (J → X)) × (B × (J → X))) : B × B := (q.1.1, q.2.1)

def squareEquiv : ((B × (J → X)) × (B × (J → X))) ≃ᵐ ((B × B) × ((J ⊕ J) → X)) where
  toFun q := (squareParameter q, fun j => squareCoordinate j q)
  invFun q := ((q.1.1, fun j => q.2 (Sum.inl j)), (q.1.2, fun j => q.2 (Sum.inr j)))
  left_inv q := rfl
  right_inv q := by
    apply Prod.ext
    · rfl
    · funext j
      cases j <;> rfl
  measurable_toFun := by
    apply (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    apply Measurable.of_eval
    intro j
    cases j with
    | inl j => exact (measurable_pi_apply j).comp measurable_fst.snd
    | inr j => exact (measurable_pi_apply j).comp measurable_snd.snd
  measurable_invFun := by
    apply Measurable.prodMk
    · exact measurable_fst.fst.prodMk (Measurable.of_eval (fun j =>
        (measurable_pi_apply (Sum.inl j)).comp measurable_snd))
    · exact measurable_fst.snd.prodMk (Measurable.of_eval (fun j =>
        (measurable_pi_apply (Sum.inr j)).comp measurable_snd))

theorem measurable_squareCoordinate (j : J ⊕ J) :
    Measurable (squareCoordinate (B := B) (X := X) j) := by
  cases j with
  | inl j => exact (measurable_pi_apply j).comp measurable_fst.snd
  | inr j => exact (measurable_pi_apply j).comp measurable_snd.snd

theorem measurable_squareParameter : Measurable (squareParameter (J := J) (X := X) (B := B)) :=
  measurable_fst.fst.prodMk measurable_snd.fst

theorem squareCoordinates_generate :
    (inferInstance : MeasurableSpace ((B × (J → X)) × (B × (J → X)))) =
      (inferInstance : MeasurableSpace ((B × B) × ((J ⊕ J) → X))).comap
        (fun q => (squareParameter q, fun j => squareCoordinate j q)) :=
  (squareEquiv (J := J) (X := X) (B := B)).measurableEmbedding.comap_eq.symm

theorem map_squareCoordinates_product
    (κ : Measure (B × (J → X))) [IsFiniteMeasure κ]
    (m : J → Measure X) [∀ j, SigmaFinite (m j)]
    (hκ : κ.map Prod.snd = Measure.pi m) :
    (κ.prod κ).map (fun q j => squareCoordinate j q) =
      Measure.pi (fun j : J ⊕ J => Sum.elim m m j) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ J => X)).symm
  have heq : (fun q : (B × (J → X)) × (B × (J → X)) => fun j => squareCoordinate j q) =
      (e : ((J → X) × (J → X)) → (J ⊕ J) → X) ∘ Prod.map Prod.snd Prod.snd := by
    funext q j
    cases j <;> rfl
  rw [heq, ← Measure.map_map e.measurable (measurable_snd.prodMap measurable_snd),
    ← Measure.map_prod_map _ _ measurable_snd measurable_snd, hκ]
  letI : ∀ j : J ⊕ J, SigmaFinite (Sum.elim m m j) := fun j => by
    cases j with
    | inl j => exact (inferInstance : SigmaFinite (m j))
    | inr j => exact (inferInstance : SigmaFinite (m j))
  exact (measurePreserving_sumPiEquivProdPi_symm (fun j : J ⊕ J => Sum.elim m m j)).map_eq

section ConditionalLaw

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace B] [Nonempty B]
  {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]

theorem square_conditional_product
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (η : Measure (B × (J → X))) [IsProbabilityMeasure η] (b : J → B → Z)
    (hproduct : ∀ᵐ z ∂η.map Prod.fst,
      (conditionalLaw η Prod.fst z).map Prod.snd =
        Measure.pi (fun j => conditionalLaw μ π (b j z))) :
    let δ := relativeJoining η η Prod.fst Prod.fst
    ∀ᵐ z ∂δ.map (fun q : (B × (J → X)) × (B × (J → X)) => q.1.1),
      (conditionalLaw δ (fun q => q.1.1) z).map (fun q j => squareCoordinate j q) =
        Measure.pi (fun j : J ⊕ J => conditionalLaw μ π (Sum.elim b b j z)) := by
  let δ := relativeJoining η η Prod.fst Prod.fst
  change ∀ᵐ z ∂δ.map (fun q : (B × (J → X)) × (B × (J → X)) => q.1.1), _
  change ∀ᵐ z ∂(relativeJoining η η Prod.fst Prod.fst).map
    (fun q : (B × (J → X)) × (B × (J → X)) => q.1.1), _
  rw [relativeJoining_map_factor η η Prod.fst Prod.fst measurable_fst]
  filter_upwards [relativeJoining_conditionalLaw η η Prod.fst Prod.fst
    measurable_fst measurable_fst rfl, hproduct] with z hz hp
  rw [hz, relativeKernel_apply]
  refine (map_squareCoordinates_product (conditionalLaw η Prod.fst z)
    (fun j => conditionalLaw μ π (b j z)) hp).trans ?_
  congr 1
  funext j
  cases j <;> rfl

theorem square_coordinate_same_base
    (η : Measure (B × (J → X))) [IsProbabilityMeasure η]
    (π : X → Z) (b : J → B → Z)
    (hbase : ∀ j, ∀ᵐ y ∂η, π (y.2 j) = b j y.1) :
    let δ := relativeJoining η η Prod.fst Prod.fst
    ∀ j : J ⊕ J, (π ∘ squareCoordinate j) =ᵐ[δ]
      (fun q => Sum.elim b b j q.1.1) := by
  let δ := relativeJoining η η Prod.fst Prod.fst
  have hl : MeasurePreserving (Prod.fst : (B × (J → X)) × (B × (J → X)) → B × (J → X)) δ η :=
    ⟨measurable_fst, relativeJoining_fst η η Prod.fst Prod.fst measurable_fst⟩
  have hr : MeasurePreserving (Prod.snd : (B × (J → X)) × (B × (J → X)) → B × (J → X)) δ η :=
    ⟨measurable_snd, relativeJoining_snd η η Prod.fst Prod.fst measurable_fst rfl⟩
  change ∀ j : J ⊕ J, (π ∘ squareCoordinate j) =ᵐ[δ]
    (fun q => Sum.elim b b j q.1.1)
  intro j
  cases j with
  | inl j => exact hl.quasiMeasurePreserving.ae (hbase j)
  | inr j =>
    filter_upwards [hr.quasiMeasurePreserving.ae (hbase j),
      relativeJoining_ae_same_fibre η η Prod.fst Prod.fst measurable_fst measurable_fst rfl]
      with q hq hsame
    exact hq.trans (congrArg (b j) hsame.symm)

end ConditionalLaw

section ReducedLaw

variable {ι Ω P Z : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace Z]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace P] [Nonempty P] [StandardBorelSpace Z] [Nonempty Z]

theorem reducedMass_conditional_product
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (d : JointData (ι := ι) (P := P) ν μ π) (i : ι) :
    ∀ᵐ p ∂(reducedMass ν μ π d i).map Prod.fst,
      (conditionalLaw (reducedMass ν μ π d i) Prod.fst p).map Prod.snd =
        Measure.pi (fun j : Other i => conditionalLaw μ π (d.label j p)) := by
  let f := dropCoordinate ν μ π d i
  have hf := measurable_dropCoordinate ν μ π d i
  have hm := condDistrib_map (ν := ν) (f := f)
    (X := (Prod.fst : ReducedSpace (P := P) (X := X) i → P))
    (Y := (id : ReducedSpace (P := P) (X := X) i → ReducedSpace (P := P) (X := X) i))
    measurable_fst.aemeasurable aemeasurable_id hf.aemeasurable
  have hc := condDistrib_comp (μ := ν) (X := d.parameter) (Y := (id : Ω → Ω))
    d.parameter_measurable.aemeasurable aemeasurable_id hf
  rw [reducedMass_parameter ν μ π d i]
  filter_upwards [hm, hc, d.proper_law i] with p hmp hcp hp
  change ((condDistrib (id : ReducedSpace (P := P) (X := X) i → _) Prod.fst (ν.map f)) p).map
    Prod.snd = _
  rw [hmp]
  change (condDistrib (f ∘ (id : Ω → Ω)) d.parameter ν p).map Prod.snd = _
  rw [hcp, Kernel.map_apply _ hf, Measure.map_map measurable_snd hf]
  exact hp

theorem reducedMass_coordinate_same_base
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (d : JointData (ι := ι) (P := P) ν μ π) (i : ι) (j : Other i) :
    ∀ᵐ y ∂reducedMass ν μ π d i, π (y.2 j) = d.label j y.1 := by
  apply ae_map_iff (measurable_dropCoordinate ν μ π d i).aemeasurable ?_ |>.mpr
  · exact d.factor_ae j
  · exact measurableSet_eq_fun (hπ.comp ((measurable_pi_apply j).comp measurable_snd))
      ((d.label_measurable j).comp measurable_fst)

end ReducedLaw

end LinearPointwiseFull.ConditionalProductSquare

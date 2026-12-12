module

public import LinearPointwiseFull.ConditionalProductMixing

@[expose] public section

/-!
# The actual coordinate product factor

A conditional product law on an arbitrary source space is transported to
its actual parameter-and-coordinates factor. The source transformation
supplies the preserving product action; relative weak mixing then follows
from the proved conditional product theorem.
-/

open MeasureTheory ProbabilityTheory Filter

namespace LinearPointwiseFull.ParameterProductFactor

open ConditionalJoinings ConditionalBessel RelativeMixingBridge RelativeMixingPowers RelativeWeakMixingDescent

variable {Ω J X Z C : Type*} [Fintype J]
  [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]

def factorMap (Q : Ω → C) (p : J → Ω → X) (ω : Ω) : C × (J → X) :=
  (Q ω, fun j => p j ω)

theorem measurable_factorMap (Q : Ω → C) (p : J → Ω → X)
    (hQ : Measurable Q) (hp : ∀ j, Measurable (p j)) :
    Measurable (factorMap Q p) := hQ.prodMk (Measurable.of_eval hp)

noncomputable def factorAction (R : C ≃ᵐ C) (T : X ≃ᵐ X) (k : J → ℤ) :
    (C × (J → X)) ≃ᵐ (C × (J → X)) :=
  R.prodCongr (MeasurableEquiv.piCongrRight (fun j => integerMeasurableEquiv T (k j)))

theorem factorAction_fst (R : C ≃ᵐ C) (T : X ≃ᵐ X) (k : J → ℤ)
    (z : C × (J → X)) : (factorAction R T k z).1 = R z.1 := rfl

theorem factorAction_coordinate (R : C ≃ᵐ C) (T : X ≃ᵐ X) (k : J → ℤ)
    (z : C × (J → X)) (j : J) :
    (factorAction R T k z).2 j = integerIterate T (k j) (z.2 j) :=
  congrFun (coe_integerMeasurableEquiv T (k j)) (z.2 j)

theorem factorMap_fst (ν : Measure Ω) (Q : Ω → C) (p : J → Ω → X)
    (hQ : Measurable Q) (hp : ∀ j, Measurable (p j)) :
    (ν.map (factorMap Q p)).map Prod.fst = ν.map Q := by
  rw [Measure.map_map measurable_fst (measurable_factorMap Q p hQ hp)]
  rfl

theorem factorAction_preserving
    (ν : Measure Ω) (Q : Ω → C) (p : J → Ω → X)
    (hQ : Measurable Q) (hp : ∀ j, Measurable (p j))
    (U : Ω ≃ᵐ Ω) (hU : MeasurePreserving U ν ν)
    (R : C ≃ᵐ C) (T : X ≃ᵐ X) (k : J → ℤ)
    (hQR : ∀ᵐ ω ∂ν, Q (U ω) = R (Q ω))
    (hpT : ∀ j, ∀ᵐ ω ∂ν, p j (U ω) = integerIterate T (k j) (p j ω)) :
    MeasurePreserving (factorAction R T k)
      (ν.map (factorMap Q p)) (ν.map (factorMap Q p)) := by
  apply factor_measurePreserving ν (factorMap Q p) (measurable_factorMap Q p hQ hp)
    U (factorAction R T k) hU
  filter_upwards [hQR, ae_all_iff.mpr hpT] with ω hω hpω
  apply Prod.ext hω
  funext j
  exact (hpω j).trans (factorAction_coordinate R T k (factorMap Q p ω) j).symm

theorem factor_conditional_product
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (Q : Ω → C) (p : J → Ω → X)
    (hQ : Measurable Q) (hp : ∀ j, Measurable (p j)) (b : J → C → Z)
    (hproduct : ∀ᵐ c ∂ν.map Q,
      (conditionalLaw ν Q c).map (fun ω j => p j ω) =
        Measure.pi (fun j => conditionalLaw μ π (b j c))) :
    ∀ᵐ c ∂(ν.map (factorMap Q p)).map Prod.fst,
      (conditionalLaw (ν.map (factorMap Q p)) Prod.fst c).map Prod.snd =
        Measure.pi (fun j => conditionalLaw μ π (b j c)) := by
  have hf := measurable_factorMap Q p hQ hp
  have hm := condDistrib_map (ν := ν) (f := factorMap Q p)
    (X := (Prod.fst : C × (J → X) → C))
    (Y := (id : C × (J → X) → C × (J → X)))
    measurable_fst.aemeasurable aemeasurable_id hf.aemeasurable
  have hc := condDistrib_comp (μ := ν) (X := Q) (Y := (id : Ω → Ω))
    hQ.aemeasurable aemeasurable_id hf
  rw [factorMap_fst ν Q p hQ hp]
  filter_upwards [hm, hc, hproduct] with c hmc hcc hpc
  change (condDistrib (id : C × (J → X) → C × (J → X)) Prod.fst
    (ν.map (factorMap Q p)) c).map Prod.snd = _
  rw [hmc]
  change (condDistrib (factorMap Q p ∘ (id : Ω → Ω)) Q ν c).map Prod.snd = _
  rw [hcc, Kernel.map_apply _ hf, Measure.map_map measurable_snd hf]
  exact hpc

theorem factor_coordinate_base
    (ν : Measure Ω) (π : X → Z) (hπ : Measurable π)
    (Q : Ω → C) (p : J → Ω → X)
    (hQ : Measurable Q) (hp : ∀ j, Measurable (p j))
    (b : J → C → Z) (hb : ∀ j, Measurable (b j))
    (hbase : ∀ j, ∀ᵐ ω ∂ν, π (p j ω) = b j (Q ω)) (j : J) :
    ∀ᵐ y ∂ν.map (factorMap Q p), π (y.2 j) = b j y.1 := by
  apply (ae_map_iff (measurable_factorMap Q p hQ hp).aemeasurable
    (measurableSet_eq_fun (hπ.comp ((measurable_pi_apply j).comp measurable_snd))
      ((hb j).comp measurable_fst))).mpr
  exact hbase j

/-- The true parameter-and-coordinate marginal is relatively weakly mixing
over its parameter, without assuming relative mixing of a new extension. -/
theorem relativeWeaklyMixing_actual_factor
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (Q : Ω → C) (p : J → Ω → X)
    (hQ : Measurable Q) (hp : ∀ j, Measurable (p j)) (b : J → C → Z)
    (hb : ∀ j, MeasurePreserving (b j) (ν.map Q) (μ.map π))
    (hbase : ∀ j, ∀ᵐ ω ∂ν, π (p j ω) = b j (Q ω))
    (hproduct : ∀ᵐ c ∂ν.map Q,
      (conditionalLaw ν Q c).map (fun ω j => p j ω) =
        Measure.pi (fun j => conditionalLaw μ π (b j c)))
    (U : Ω ≃ᵐ Ω) (hU : MeasurePreserving U ν ν)
    (R : C ≃ᵐ C) (T : X ≃ᵐ X) (k : J → ℤ)
    (hQR : ∀ᵐ ω ∂ν, Q (U ω) = R (Q ω))
    (hpT : ∀ j, ∀ᵐ ω ∂ν, p j (U ω) = integerIterate T (k j) (p j ω))
    (hmix : ∀ j, HasRelativeCorrelationDecay μ π T (k j)) :
    DistalModel.RelativeWeaklyMixing (ν.map (factorMap Q p)) Prod.fst
      (factorAction R T k) := by
  letI : IsProbabilityMeasure (ν.map (factorMap Q p)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_factorMap Q p hQ hp).aemeasurable).mpr inferInstance
  exact ConditionalProductMixing.relativeWeaklyMixing_parameterProduct μ π hπ
    (ν.map (factorMap Q p)) b
    (fun j => by simpa only [factorMap_fst ν Q p hQ hp] using hb j)
    (factor_coordinate_base ν π hπ Q p hQ hp b (fun j => (hb j).measurable) hbase)
    (factor_conditional_product ν μ π Q p hQ hp b hproduct)
    (factorAction R T k) (factorAction_preserving ν Q p hQ hp U hU R T k hQR hpT)
    R (ae_of_all _ (factorAction_fst R T k)) T k
    (fun j => ae_of_all _ (fun y => factorAction_coordinate R T k y j)) hmix

end LinearPointwiseFull.ParameterProductFactor

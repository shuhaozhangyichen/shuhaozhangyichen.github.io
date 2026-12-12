module

public import LinearPointwiseFull.ConditionalProductConditioning
public import LinearPointwiseFull.FiniteProductKernel
public import LinearPointwiseFull.CopyObservationSystem

@[expose] public section

/-!
# The finer conditioning factor for the copy square

The factor retains the parameter and all coordinates except two selected
ones. Its conditional coordinate marginals follow from the genuine proper
sublist laws; they are not extra assumptions on a chosen kernel.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace LinearPointwiseFull.CopyPairConditioning

open ConditionalJoinings CopyReplacement ConditionalProductConditioning

variable {Ω X Z P A E : Type*} [Fintype A] [DecidableEq A] [Fintype E]
  [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace P]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace P] [Nonempty P]

theorem coordinate_reindexed_product
    (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (d : JointData (ι := A) (P := P) ν μ π)
    (i j : A) (hij : i ≠ j) (r : E → A) (hr : Function.Injective r)
    (hri : ∀ k, r k ≠ i) (hrj : ∀ k, r k ≠ j) :
    ∀ᵐ p ∂ν.map d.parameter,
      (conditionalLaw ν d.parameter p).map
        (fun ω => (d.coordinate i ω, fun k => d.coordinate (r k) ω)) =
        (conditionalLaw μ π (d.label i p)).prod
          (Measure.pi (fun k => conditionalLaw μ π (d.label (r k) p))) := by
  classical
  let i' : Other j := ⟨i, hij⟩
  let r' : E → Other j := fun k => ⟨r k, hrj k⟩
  have hr' : Function.Injective r' := fun k l h => hr (congrArg Subtype.val h)
  have hne : ∀ k, r' k ≠ i' := fun k h => hri k (congrArg Subtype.val h)
  let F : (Other j → X) → X × (E → X) := fun x => (x i', fun k => x (r' k))
  have hF : Measurable F := (measurable_pi_apply i').prodMk
    (Measurable.of_eval (fun k => measurable_pi_apply (r' k)))
  filter_upwards [d.proper_law j] with p hp
  calc
    _ = ((conditionalLaw ν d.parameter p).map
        (fun ω (k : Other j) => d.coordinate k.val ω)).map F := by
      rw [Measure.map_map hF (Measurable.of_eval (fun k => d.coordinate_measurable k.val))]
      rfl
    _ = (Measure.pi (fun k : Other j => conditionalLaw μ π (d.label k.val p))).map F := by rw [hp]
    _ = _ := pi_map_eval_reindex _ i' r' hr' hne

theorem coordinate_conditionalLaw_refine
    (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (d : JointData (ι := A) (P := P) ν μ π)
    (i j : A) (hij : i ≠ j) (r : E → A) (hr : Function.Injective r)
    (hri : ∀ k, r k ≠ i) (hrj : ∀ k, r k ≠ j) :
    ∀ᵐ c ∂ν.map (fun ω => (d.parameter ω, fun k => d.coordinate (r k) ω)),
      (conditionalLaw ν (fun ω => (d.parameter ω, fun k => d.coordinate (r k) ω)) c).map
        (d.coordinate i) = conditionalLaw μ π (d.label i c.1) := by
  let κ : Kernel P X := (conditionalLaw μ π).comap (d.label i) (d.label_measurable i)
  let η : Kernel P (E → X) := FiniteProductKernel.pi
    (fun k => (conditionalLaw μ π).comap (d.label (r k)) (d.label_measurable (r k)))
  exact conditionalLaw_map_refine_of_conditional_product ν d.parameter d.parameter_measurable
    (d.coordinate i) (d.coordinate_measurable i) (fun ω k => d.coordinate (r k) ω)
    (Measurable.of_eval (fun k => d.coordinate_measurable (r k))) κ η
    (coordinate_reindexed_product ν μ π d i j hij r hr hri hrj)

abbrev Remaining (i j : A) := {k : A // k ≠ i ∧ k ≠ j}

abbrev ConditioningSpace (i j : A) := P × (Remaining i j → X)

def conditioning (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (d : JointData (ι := A) (P := P) ν μ π) (i j : A) (ω : Ω) :
    ConditioningSpace (P := P) (X := X) i j :=
  (d.parameter ω, fun k => d.coordinate k.val ω)

theorem measurable_conditioning (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (d : JointData (ι := A) (P := P) ν μ π) (i j : A) :
    Measurable (conditioning ν μ π d i j) :=
  d.parameter_measurable.prodMk (Measurable.of_eval (fun k => d.coordinate_measurable k.val))

noncomputable def conditioningMass (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (d : JointData (ι := A) (P := P) ν μ π) (i j : A) :
    Measure (ConditioningSpace (P := P) (X := X) i j) :=
  ν.map (conditioning ν μ π d i j)

noncomputable instance conditioningMass_probability (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (d : JointData (ι := A) (P := P) ν μ π) (i j : A) :
    IsProbabilityMeasure (conditioningMass ν μ π d i j) := by
  unfold conditioningMass
  infer_instance

def pairCoordinate (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (d : JointData (ι := A) (P := P) ν μ π) (i j : A) (ω : Ω) : X × X :=
  (d.coordinate i ω, d.coordinate j ω)

theorem measurable_pairCoordinate (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (d : JointData (ι := A) (P := P) ν μ π) (i j : A) :
    Measurable (pairCoordinate ν μ π d i j) :=
  (d.coordinate_measurable i).prodMk (d.coordinate_measurable j)

noncomputable def pairKernel (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (d : JointData (ι := A) (P := P) ν μ π) (i j : A) :
    Kernel (ConditioningSpace (P := P) (X := X) i j) (X × X) :=
  (conditionalLaw ν (conditioning ν μ π d i j)).map (pairCoordinate ν μ π d i j)

instance pairKernel_markov (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (d : JointData (ι := A) (P := P) ν μ π) (i j : A) :
    IsMarkovKernel (pairKernel ν μ π d i j) :=
  Kernel.IsMarkovKernel.map _ (measurable_pairCoordinate ν μ π d i j)

def pairBase (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (d : JointData (ι := A) (P := P) ν μ π) (i j : A)
    (c : ConditioningSpace (P := P) (X := X) i j) : Z × Z :=
  (d.label i c.1, d.label j c.1)

theorem measurable_pairBase (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (d : JointData (ι := A) (P := P) ν μ π) (i j : A) :
    Measurable (pairBase ν μ π d i j) :=
  ((d.label_measurable i).comp measurable_fst).prodMk
    ((d.label_measurable j).comp measurable_fst)

theorem pairKernel_first (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (d : JointData (ι := A) (P := P) ν μ π) (i j : A) (hij : i ≠ j) :
    ∀ᵐ c ∂conditioningMass ν μ π d i j,
      (pairKernel ν μ π d i j c).map Prod.fst =
        conditionalLaw μ π (pairBase ν μ π d i j c).1 := by
  have hc := coordinate_conditionalLaw_refine ν μ π d i j hij
    (fun k : Remaining i j => k.val) Subtype.val_injective
    (fun k => k.property.1) (fun k => k.property.2)
  filter_upwards [hc] with c hc
  change (pairKernel ν μ π d i j c).map Prod.fst = _
  rw [pairKernel, Kernel.map_apply _ (measurable_pairCoordinate ν μ π d i j),
    Measure.map_map measurable_fst (measurable_pairCoordinate ν μ π d i j)]
  exact hc

theorem pairKernel_second (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (d : JointData (ι := A) (P := P) ν μ π) (i j : A) (hij : i ≠ j) :
    ∀ᵐ c ∂conditioningMass ν μ π d i j,
      (pairKernel ν μ π d i j c).map Prod.snd =
        conditionalLaw μ π (pairBase ν μ π d i j c).2 := by
  have hc := coordinate_conditionalLaw_refine ν μ π d j i hij.symm
    (fun k : Remaining i j => k.val) Subtype.val_injective
    (fun k => k.property.2) (fun k => k.property.1)
  filter_upwards [hc] with c hc
  change (pairKernel ν μ π d i j c).map Prod.snd = _
  rw [pairKernel, Kernel.map_apply _ (measurable_pairCoordinate ν μ π d i j),
    Measure.map_map measurable_snd (measurable_pairCoordinate ν μ π d i j)]
  exact hc

end LinearPointwiseFull.CopyPairConditioning

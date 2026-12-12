module

public import LinearPointwiseFull.CopyPairConditioning
public import LinearPointwiseFull.ConditionalKernelTower

@[expose] public section

/-!
# The two-coordinate base law of the copy square

A third omitted coordinate makes the selected pair a proper sublist. Its
conditional product law is pushed to the actual two-coordinate base, then
the tower identity supplies the reconstruction of the finer pair kernel.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace LinearPointwiseFull.CopyPairBase

open ConditionalJoinings CopyReplacement CopyPairConditioning ConditionalKernelTower

variable {Ω X Z P A : Type*} [Fintype A] [DecidableEq A]
  [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace P]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace P] [Nonempty P]

variable (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ]
  (π : X → Z) (d : JointData (ι := A) (P := P) ν μ π)

theorem pairKernel_jointLaw (i j : A) :
    conditioningMass ν μ π d i j ⊗ₘ pairKernel ν μ π d i j =
      ν.map (fun ω => (conditioning ν μ π d i j ω, pairCoordinate ν μ π d i j ω)) := by
  rw [conditioningMass, pairKernel,
    Measure.compProd_map (measurable_pairCoordinate ν μ π d i j),
    conditionalLaw_reconstruct ν (conditioning ν μ π d i j)
      (measurable_conditioning ν μ π d i j)]
  exact Measure.map_map (measurable_id.prodMap (measurable_pairCoordinate ν μ π d i j))
    ((measurable_conditioning ν μ π d i j).prodMk measurable_id)

theorem pairBase_map_parameter (i j : A) :
    (conditioningMass ν μ π d i j).map (pairBase ν μ π d i j) =
      ν.map (fun ω => (d.label i (d.parameter ω), d.label j (d.parameter ω))) := by
  rw [conditioningMass, Measure.map_map (measurable_pairBase ν μ π d i j)
    (measurable_conditioning ν μ π d i j)]
  rfl

theorem pairBase_map_coordinate (hπ : Measurable π) (i j : A) :
    (conditioningMass ν μ π d i j).map (pairBase ν μ π d i j) =
      (ν.map (pairCoordinate ν μ π d i j)).map (Prod.map π π) := by
  rw [pairBase_map_parameter ν μ π d i j,
    Measure.map_map (hπ.prodMap hπ) (measurable_pairCoordinate ν μ π d i j)]
  apply Measure.map_congr
  filter_upwards [d.factor_ae i, d.factor_ae j] with ω hi hj
  exact Prod.ext hi.symm hj.symm

theorem pairBase_second (hπ : Measurable π) (i j : A) :
    ((conditioningMass ν μ π d i j).map (pairBase ν μ π d i j)).map Prod.snd = μ.map π := by
  rw [pairBase_map_parameter ν μ π d i j]
  calc
    (ν.map (fun ω => (d.label i (d.parameter ω), d.label j (d.parameter ω)))).map Prod.snd =
        ν.map (d.label j ∘ d.parameter) :=
      Measure.map_map (f := fun ω => (d.label i (d.parameter ω), d.label j (d.parameter ω)))
        (g := Prod.snd) measurable_snd
        (((d.label_measurable i).comp d.parameter_measurable).prodMk
          ((d.label_measurable j).comp d.parameter_measurable))
    _ = (ν.map d.parameter).map (d.label j) :=
      (Measure.map_map (d.label_measurable j) d.parameter_measurable).symm
    _ = μ.map π := parameter_label_law ν μ π d hπ j

theorem pairBase_density (hπ : Measurable π) (i j : A) (M : ℝ≥0∞)
    (hpair : ν.map (pairCoordinate ν μ π d i j) ≤ M • μ.prod μ) :
    (conditioningMass ν μ π d i j).map (pairBase ν μ π d i j) ≤
      M • (μ.map π).prod (μ.map π) := by
  rw [pairBase_map_coordinate ν μ π d hπ i j]
  have h := Measure.map_mono hpair (hπ.prodMap hπ)
  simpa only [Measure.map_smul _ (hπ.prodMap hπ).aemeasurable,
    ← Measure.map_prod_map μ μ hπ hπ] using h

theorem pairCoordinate_conditional_product (i j k : A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ᵐ p ∂ν.map d.parameter,
      (conditionalLaw ν d.parameter p).map (pairCoordinate ν μ π d i j) =
        (conditionalLaw μ π (d.label i p)).prod (conditionalLaw μ π (d.label j p)) := by
  let i' : Other k := ⟨i, hik⟩
  let j' : Other k := ⟨j, hjk⟩
  have hne : i' ≠ j' := fun h => hij (congrArg Subtype.val h)
  let F : (Other k → X) → X × X := fun x => (x i', x j')
  have hF : Measurable F := (measurable_pi_apply i').prodMk (measurable_pi_apply j')
  filter_upwards [d.proper_law k] with p hp
  calc
    _ = ((conditionalLaw ν d.parameter p).map
        (fun ω (l : Other k) => d.coordinate l.val ω)).map F := by
      rw [Measure.map_map hF (Measurable.of_eval (fun l => d.coordinate_measurable l.val))]
      rfl
    _ = (Measure.pi (fun l : Other k => conditionalLaw μ π (d.label l.val p))).map F := by rw [hp]
    _ = _ := by
      let m : Other k → Measure X := fun l => conditionalLaw μ π (d.label l.val p)
      have hi := iIndepFun_pi (μ := m) (X := fun _ => (id : X → X)) (fun _ => aemeasurable_id)
      have h := (hi.indepFun hne).map_prod_eq_prod_map_map
        (measurable_pi_apply i').aemeasurable (measurable_pi_apply j').aemeasurable
      change (Measure.pi m).map F =
        ((Measure.pi m).map (Function.eval i')).prod ((Measure.pi m).map (Function.eval j')) at h
      rw [(measurePreserving_eval m i').map_eq, (measurePreserving_eval m j').map_eq] at h
      exact h

noncomputable def basePairKernel : Kernel (Z × Z) (X × X) :=
  (conditionalLaw μ π).comap Prod.fst measurable_fst ×ₖ
    (conditionalLaw μ π).comap Prod.snd measurable_snd

instance basePairKernel_markov : IsMarkovKernel (basePairKernel μ π) := by
  unfold basePairKernel
  infer_instance

theorem pairKernel_base_jointLaw (i j k : A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((conditioningMass ν μ π d i j) ⊗ₘ pairKernel ν μ π d i j).map
        (Prod.map (pairBase ν μ π d i j) id) =
      (conditioningMass ν μ π d i j).map (pairBase ν μ π d i j) ⊗ₘ basePairKernel μ π := by
  let b : P → Z × Z := fun p => (d.label i p, d.label j p)
  have hb : Measurable b := (d.label_measurable i).prodMk (d.label_measurable j)
  have hcond : condDistrib (pairCoordinate ν μ π d i j) d.parameter ν =ᵐ[ν.map d.parameter]
      (basePairKernel μ π).comap b hb := by
    have hmap := condDistrib_comp (μ := ν) (X := d.parameter) (Y := (id : Ω → Ω))
      d.parameter_measurable.aemeasurable aemeasurable_id (measurable_pairCoordinate ν μ π d i j)
    filter_upwards [hmap, pairCoordinate_conditional_product ν μ π d i j k hij hik hjk] with p hp hlaw
    rw [Kernel.map_apply _ (measurable_pairCoordinate ν μ π d i j)] at hp
    have hlaw' : (conditionalLaw ν d.parameter p).map (pairCoordinate ν μ π d i j) =
        ((basePairKernel μ π).comap b hb) p := by
      simpa only [Kernel.comap_apply, basePairKernel, Kernel.prod_apply, b] using hlaw
    exact hp.trans hlaw'
  have hrec : ν.map (fun ω => (d.parameter ω, pairCoordinate ν μ π d i j ω)) =
      ν.map d.parameter ⊗ₘ (basePairKernel μ π).comap b hb :=
    (condDistrib_ae_eq_iff_measure_eq_compProd d.parameter_measurable.aemeasurable
      (measurable_pairCoordinate ν μ π d i j).aemeasurable _).mp hcond
  calc
    _ = (ν.map (fun ω => (d.parameter ω, pairCoordinate ν μ π d i j ω))).map (Prod.map b id) := by
      rw [pairKernel_jointLaw ν μ π d i j,
        Measure.map_map ((measurable_pairBase ν μ π d i j).prodMap measurable_id)
          ((measurable_conditioning ν μ π d i j).prodMk (measurable_pairCoordinate ν μ π d i j)),
        Measure.map_map (hb.prodMap measurable_id)
          (d.parameter_measurable.prodMk (measurable_pairCoordinate ν μ π d i j))]
      rfl
    _ = (ν.map d.parameter).map b ⊗ₘ basePairKernel μ π := by
      rw [hrec, map_compProd_comap (ν.map d.parameter) b hb]
    _ = _ := by
      rw [Measure.map_map hb d.parameter_measurable, pairBase_map_parameter ν μ π d i j]
      rfl

theorem pairKernel_base_product (i j k : A)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ᵐ z ∂(conditioningMass ν μ π d i j).map (pairBase ν μ π d i j),
      pairKernel ν μ π d i j ∘ₘ
          conditionalLaw (conditioningMass ν μ π d i j) (pairBase ν μ π d i j) z =
        (conditionalLaw μ π z.1).prod (conditionalLaw μ π z.2) := by
  have h := kernel_comp_conditionalLaw_of_jointLaw (conditioningMass ν μ π d i j)
    (pairBase ν μ π d i j) (measurable_pairBase ν μ π d i j) (pairKernel ν μ π d i j)
    (basePairKernel μ π) (pairKernel_base_jointLaw ν μ π d i j k hij hik hjk)
  filter_upwards [h] with z hz
  simpa only [Kernel.comp_apply, basePairKernel, Kernel.prod_apply, Kernel.comap_apply] using hz

end LinearPointwiseFull.CopyPairBase

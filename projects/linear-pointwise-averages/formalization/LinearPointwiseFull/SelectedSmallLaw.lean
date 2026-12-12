module

public import LinearPointwiseFull.SelectedFullParameterLaws
public import LinearPointwiseFull.SelectedSmallCopyReduction

@[expose] public section

/-!
# The small copy cases from actual one-slot and two-slot laws

Every injective output sublist occupying at most two original time slots
has the full-parameter conditional product law. The proof uses the actual
selected law and the explicitly stated classical distal principles.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace LinearPointwiseFull.SelectedSmallLaw

open AdmissibleGeometry ConditionalJoinings SelectedExtensionFlow SelectedCopyData
  SelectedCopyLaw SelectedSmallCopyReduction SelectedFullParameterLaws
  DistalModel DistalClassicalInterfaces SelectedMeasures FlowAverages

universe uA

variable {X Z Y B ι I : Type*}
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

/-- No full-parameter copy law is an input: the small law comes from the
original product law, genuine selected pair convergence and disjointness. -/
theorem selected_small_output_copyLaw
    (hdisjointOne : AbsoluteDistalDisjointnessPrinciple (B × (ι → X)) (I → B) B)
    (hdisjointTwo : AbsoluteDistalDisjointnessPrinciple
      ((B × B) × ((ι ⊕ ι) → X)) (I → B) (B × B))
    (G : Geometry μ π T Y B ι) (laws : OriginalLaws μ π T G)
    (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (a : I → ℤ) (ha : ∀ i, a i ≠ 0) (hai : Function.Injective a)
    (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun i => (a i : ℝ)) t) ρ ρ)
    (hD : Distal (G.mass.map G.parameter)
      (G.parameter_flow.timeEquiv (G.timeStep : ℝ))
      (G.parameter_flow.preserving (G.timeStep : ℝ)))
    (hπ : Measurable π) (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T R) (hmix : RelativeWeaklyMixing μ π T)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂G.mass, Tendsto (fun n => L n y) atTop atTop)
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume G.mass (lengthWeight (L n))
        (flowSample G.flow.action (fun l => (a l : ℝ)))) ρ)
    {A : Type uA} [Fintype A] [DecidableEq A] (q : A → ι × I)
    (hq : Function.Injective q)
    (hsmall : (Finset.univ.image (fun j => (q j).2)).card ≤ 2) : OutputCopyLaw G ρ q := by
  have hone : ∀ i : I, OutputCopyLaw G ρ (fun l : ι => (l, i)) := by
    intro i
    exact single_group_full_law G ρ hmarg a ha hinv hD hπ R hT hfactor hmix
      hdisjointOne some i laws.outputs
  have htwo : ∀ i j : I, i ≠ j → OutputCopyLaw G ρ
      (Sum.elim (fun l : ι => (l, i)) (fun l : ι => (l, j))) := by
    intro i j hij
    let t : ι ⊕ ι → ι × I := Sum.elim (fun l => (l, i)) (fun l => (l, j))
    let F : (I → Y) → (ι → X) × (ι → X) :=
      fun y => (fun l => G.spatial (some l) (y i), fun l => G.spatial (some l) (y j))
    let e : ((ι ⊕ ι) → X) ≃ᵐ ((ι → X) × (ι → X)) :=
      MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => X)
    have hF : Measurable F :=
      (Measurable.of_eval (fun l => (G.spatial_measurable (some l)).comp
        (measurable_pi_apply i))).prodMk
          (Measurable.of_eval (fun l => (G.spatial_measurable (some l)).comp
            (measurable_pi_apply j)))
    have heq : e.symm ∘ F = fun y l => coordinate G t l y := by
      funext y l
      cases l <;> rfl
    have h := selectedPair_coordinate_groups_full_law G ρ hmarg a ha hinv hD hπ R hT hfactor
      hmix hdisjointTwo some some laws.outputs laws.outputs i j
      (fun heq => hij (hai heq)) L hLm hLp hLinf hslot
    filter_upwards [h] with p hp
    calc
      _ = ((conditionalLaw ρ (parameterArray G.parameter) p).map F).map e.symm := by
        rw [Measure.map_map e.symm.measurable hF, heq]
      _ = ((Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (some l) (p i)))).prod
          (Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (some l) (p j))))).map
            e.symm := congrArg (fun m : Measure ((ι → X) × (ι → X)) => m.map e.symm) hp
      _ = _ := (measurePreserving_sumPiEquivProdPi_symm
        (fun l => conditionalLaw μ π (label G t l p))).map_eq
  exact small_sublist_of_one_and_two_groups G ρ hone htwo q hq hsmall

end LinearPointwiseFull.SelectedSmallLaw

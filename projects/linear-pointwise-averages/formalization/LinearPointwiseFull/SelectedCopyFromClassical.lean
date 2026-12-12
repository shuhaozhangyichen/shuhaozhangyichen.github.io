module

public import LinearPointwiseFull.SelectedSmallLaw
public import LinearPointwiseFull.SelectedCopyBessel

@[expose] public section

/-!
# The actual selected copy law from precise classical distal principles

All novel steps of the copy argument are proved: the small conditional laws,
the full-parameter lift, the relative square and spectral estimate, the finite
replacement argument and the genuine selected-flow limit. The only explicit
structural inputs beyond the original system are the exact classical absolute-distal
disjointness principle.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace LinearPointwiseFull.SelectedCopyFromClassical

open AdmissibleGeometry ConditionalJoinings SelectedExtensionFlow SelectedCopyData
  SelectedCopyLaw SelectedSmallLaw SelectedCopyBessel SelectedCopyDensity
  DistalModel DistalClassicalInterfaces SelectedMeasures FlowAverages

universe uA

variable {X Z Y B ι I C : Type*}
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [Fintype C]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

theorem selected_output_copyLaw
    (hdisjointOne : AbsoluteDistalDisjointnessPrinciple (B × (ι → X)) (I → B) B)
    (hdisjointTwo : AbsoluteDistalDisjointnessPrinciple
      ((B × B) × ((ι ⊕ ι) → X)) (I → B) (B × B))
    (G : Geometry μ π T Y B ι) (hπ : Measurable π) (laws : OriginalLaws μ π T G)
    (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (a : I → ℤ) (ha : ∀ i, a i ≠ 0) (hai : Function.Injective a)
    (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun i => (a i : ℝ)) t) ρ ρ)
    (hD : Distal (G.mass.map G.parameter)
      (G.parameter_flow.timeEquiv (G.timeStep : ℝ))
      (G.parameter_flow.preserving (G.timeStep : ℝ)))
    (R : Z ≃ᵐ Z) (hT : Ergodic T μ) (hfactor : Function.Semiconj π T R)
    (hmix : RelativeWeaklyMixing μ π T)
    (c : C → ℝ) (hc : ∀ j, 1 ≤ c j)
    (E : ℕ → C × ℕ → Set X) (hE : ∀ l e, MeasurableSet (E l e))
    (hdisj : ∀ l, Pairwise (fun e e' => Disjoint (E l e) (E l e')))
    (hcover : ∀ l, ⋃ e, E l e = Set.univ)
    (len : ℕ → X → ℝ≥0) (hlenm : ∀ l, Measurable (len l))
    (hlen : ∀ l e x, x ∈ E l e → (len l x : ℝ) = c e.1 * (2 : ℝ) ^ (e.2 + l))
    (seq : ℕ → ℕ) (hseq : Tendsto seq atTop atTop)
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume G.mass
        (lengthWeight (fun y => len (seq n) (G.spatial none y)))
        (flowSample G.flow.action (fun j => (a j : ℝ)))) ρ)
    {A : Type uA} [Fintype A] [DecidableEq A] (q : A → ι × I)
    (hq : Function.Injective q) : OutputCopyLaw G ρ q := by
  apply selected_output_copyLaw_of_small_slots G hπ laws ρ hmarg a ha hai hinv R hT
    hfactor hmix ?_ c hc E hE hdisj hcover len hlenm hlen seq hseq hslot q hq
  intro D _ _ r hr hsmall
  exact selected_small_output_copyLaw hdisjointOne hdisjointTwo G laws
    ρ hmarg a ha hai hinv hD hπ R hT.toMeasurePreserving hfactor hmix
    (fun n y => len (seq n) (G.spatial none y))
    (fun n => (hlenm (seq n)).comp (G.spatial_measurable none))
    (fun n y => gridLength_ne_zero c hc E hcover len hlen (seq n) (G.spatial none y))
    (ae_of_all _ (fun y => (gridLength_tendsto c hc E hcover len hlen (G.spatial none y)).comp hseq))
    hslot r hr hsmall

end LinearPointwiseFull.SelectedCopyFromClassical

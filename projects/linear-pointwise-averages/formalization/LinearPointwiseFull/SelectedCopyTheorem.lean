module

public import LinearPointwiseFull.SelectedCopyFromClassical
public import LinearPointwiseFull.AbsoluteDistalDisjointness

@[expose] public section

/-!
# The selected output copy theorem

The actual finite output law follows from the original system and its
selected limit. The classical absolute-distal disjointness statement is
instantiated by its proved inhabitant; no copy, Bessel, small-case, or
relative-disjointness conclusion remains among the hypotheses.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace LinearPointwiseFull.SelectedCopyTheorem

open AdmissibleGeometry SelectedExtensionFlow SelectedCopyLaw SelectedMeasures FlowAverages
  DistalModel AbsoluteDistalDisjointness

universe uA

variable {X Z Y B ι I C : Type*}
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [Fintype C]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

theorem selected_output_copyLaw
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
    (hq : Function.Injective q) : OutputCopyLaw G ρ q :=
  SelectedCopyFromClassical.selected_output_copyLaw
    (absoluteDistalDisjointness (B × (ι → X)) (I → B) B)
    (absoluteDistalDisjointness ((B × B) × ((ι ⊕ ι) → X)) (I → B) (B × B))
    G hπ laws ρ hmarg a ha hai hinv hD R hT hfactor hmix
    c hc E hE hdisj hcover len hlenm hlen seq hseq hslot q hq

end LinearPointwiseFull.SelectedCopyTheorem

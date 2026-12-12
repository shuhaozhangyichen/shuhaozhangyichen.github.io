module

public import LinearPointwiseFull.SelectedCopyDensity
public import LinearPointwiseFull.ComplementaryBesselFromSquare

@[expose] public section

/-!
# Closing the selected copy law with the proved square lemma

For every large selected sublist, the different-slot density estimate and
proper laws construct the exact original square needed for Bessel closure.
Consequently the finite copy induction retains only its genuine small-slot
base case, rather than an assumed spectral or observation-system property.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal ProbabilityTheory Topology BigOperators

namespace LinearPointwiseFull.SelectedCopyBessel

open AdmissibleGeometry SelectedCopyData SelectedCopyDensity SelectedCopyLaw
  SelectedExtensionFlow SelectedExtension SelectedMeasures SelectedMarginals SelectedBoundary
  FlowAverages CopyReplacement ComplementaryBesselFromSquare

universe uA

variable {X Z Y B ι I C : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [Fintype C]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

theorem selected_complementaryBessel_of_grid
    (G : Geometry μ π T Y B ι) (hπ : Measurable π)
    (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (a : I → ℤ) (ha : ∀ i, a i ≠ 0) (hai : Function.Injective a)
    (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun i => (a i : ℝ)) t) ρ ρ)
    (R : Z ≃ᵐ Z) (hT : Ergodic T μ) (hfactor : Function.Semiconj π T R)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    {A : Type uA} [Fintype A] [DecidableEq A] (q : A → ι × I)
    (hlarge : 2 < (Finset.univ.image (fun j => (q j).2)).card)
    (hproper : ProperOutputCopyLaws G ρ q)
    (c : C → ℝ) (hc : ∀ j, 1 ≤ c j)
    (E : ℕ → C × ℕ → Set X) (hcover : ∀ l, ⋃ e, E l e = Set.univ)
    (len : ℕ → X → ℝ≥0) (hlenm : ∀ l, Measurable (len l))
    (hlen : ∀ l e x, x ∈ E l e → (len l x : ℝ) = c e.1 * (2 : ℝ) ^ (e.2 + l))
    (seq : ℕ → ℕ) (hseq : Tendsto seq atTop atTop)
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume G.mass
        (lengthWeight (fun y => len (seq n) (G.spatial none y)))
        (flowSample G.flow.action (fun j => (a j : ℝ)))) ρ) :
    ComplementaryBesselProperty (T := T) ρ (jointData G ρ hmarg q hproper)
      (SelectedCopyData.slope G a q) := by
  classical
  intro i H hH hHb hcenter
  obtain ⟨j, k, hslots, hij, hik, hjk⟩ := exists_partner_and_third q hlarge i
  let M : ℝ≥0∞ := (G.integerSpeed (some (q j).1) * (a (q j).2 - a (q i).2)).natAbs
  have hMfin : M ≠ ∞ := ENNReal.natCast_ne_top _
  have hpair := selected_pair_bound_of_grid G hT ρ a hai q i j hslots
    c hc E hcover len hlenm hlen seq hseq hslot
  exact complementaryKernelAverage_mem_besselClosure_of_pair_domination
    ρ μ π (jointData G ρ hmarg q hproper) hπ T R hT hfactor hmix
    (timeStepAction G a) (parameterTimeStepAction G a) (SelectedCopyData.slope G a q)
    (fun l => mul_ne_zero (G.integerSpeed_ne_zero _) (ha _))
    (timeStepAction_preserving G ρ a hinv) (parameter_timeStep_ae G ρ hmarg a)
    (coordinate_timeStep_ae G ρ hmarg a q) i j k hij hik hjk M hMfin hpair H hH hHb hcenter

/-- The full selected conditional copy law. All large-sublist steps,
including the square/spectral bridge, are proved; only the at-most-two-slot
conditional laws over the full parameter array remain a base input. -/
theorem selected_output_copyLaw_of_small_slots
    (G : Geometry μ π T Y B ι) (hπ : Measurable π) (laws : OriginalLaws μ π T G)
    (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (a : I → ℤ) (ha : ∀ i, a i ≠ 0) (hai : Function.Injective a)
    (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun i => (a i : ℝ)) t) ρ ρ)
    (R : Z ≃ᵐ Z) (hT : Ergodic T μ) (hfactor : Function.Semiconj π T R)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (hsmall : ∀ (A : Type uA) [Fintype A] [DecidableEq A]
      (q : A → ι × I), Function.Injective q →
      (Finset.univ.image (fun j => (q j).2)).card ≤ 2 → OutputCopyLaw G ρ q)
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
  apply selected_output_copyLaw G hπ laws ρ hmarg a ha hai hinv R hT.toMeasurePreserving
    hfactor hmix hsmall ?_ c hc E hE hdisj hcover len hlenm hlen seq hseq hslot q hq
  intro D _ _ _ r _ hlarge hproper
  exact selected_complementaryBessel_of_grid G hπ ρ hmarg a ha hai hinv R hT hfactor hmix
    r hlarge hproper c hc E hcover len hlenm hlen seq hseq hslot

end LinearPointwiseFull.SelectedCopyBessel

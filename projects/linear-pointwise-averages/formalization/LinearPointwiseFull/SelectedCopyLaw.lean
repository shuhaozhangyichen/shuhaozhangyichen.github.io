module

public import LinearPointwiseFull.CopyProductLaw

@[expose] public section

/-!
# Conditional product law of all selected output copies

The induction is over the actual finite sublists of output coordinates. Its
step constructs the complementary kernels, performs successive replacement,
uses the selected-flow estimate, and identifies the full conditional measure.
The two remaining inputs are the laws on at most two original time slots and
the conditional Bessel property of the actual complementary kernels.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace LinearPointwiseFull.SelectedCopyLaw

open AdmissibleGeometry SelectedExtensionFlow SelectedExtension ConditionalJoinings
  CopyReplacement SelectedCopyData SelectedCopyContradiction CopyProductLaw
  SelectedMeasures SelectedMarginals SelectedBoundary FlowAverages

universe uA

variable {X Z Y B ι I C : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [Fintype C]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

def OutputCopyLaw (G : Geometry μ π T Y B ι) (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    {A : Type uA} [Fintype A] [DecidableEq A] (q : A → ι × I) : Prop :=
  ∀ᵐ p ∂ρ.map (parameterArray G.parameter),
    (conditionalLaw ρ (parameterArray G.parameter) p).map
      (fun y j => coordinate G q j y) =
        Measure.pi (fun j => conditionalLaw μ π (label G q j p))

def ProperOutputCopyLaws (G : Geometry μ π T Y B ι) (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    {A : Type uA} [Fintype A] [DecidableEq A] (q : A → ι × I) : Prop :=
  ∀ j, OutputCopyLaw G ρ (fun k : Other j => q k.val)

theorem outputCopyLaw_of_small_and_step
    (G : Geometry μ π T Y B ι) (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (hsmall : ∀ (A : Type uA) [Fintype A] [DecidableEq A]
      (q : A → ι × I), Function.Injective q →
      (Finset.univ.image (fun j => (q j).2)).card ≤ 2 → OutputCopyLaw G ρ q)
    (hstep : ∀ (A : Type uA) [Fintype A] [DecidableEq A] [Nontrivial A]
      (q : A → ι × I), Function.Injective q →
      2 < (Finset.univ.image (fun j => (q j).2)).card →
      ProperOutputCopyLaws G ρ q → OutputCopyLaw G ρ q)
    {A : Type uA} [Fintype A] [DecidableEq A] (q : A → ι × I)
    (hq : Function.Injective q) : OutputCopyLaw G ρ q := by
  classical
  have hall : ∀ n : ℕ, ∀ (D : Type uA) [Fintype D] [DecidableEq D],
      Fintype.card D = n → ∀ r : D → ι × I,
        Function.Injective r → OutputCopyLaw G ρ r := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro D _ _ hcard r hr
      by_cases hsmallr : (Finset.univ.image (fun j => (r j).2)).card ≤ 2
      · exact hsmall D r hr hsmallr
      have hlarge : 2 < (Finset.univ.image (fun j => (r j).2)).card := by omega
      have hcount : (Finset.univ.image (fun j => (r j).2)).card ≤ Fintype.card D := by
        simpa only [Finset.card_univ] using
          (Finset.card_image_le (s := (Finset.univ : Finset D)) (f := fun j => (r j).2))
      haveI : Nontrivial D := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      apply hstep D r hr hlarge
      intro j
      have hlt : Fintype.card (Other j) < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := j) (by simp)
      exact ih (Fintype.card (Other j)) hlt (Other j) rfl
        (fun k : Other j => r k.val) (hr.comp Subtype.val_injective)
  exact hall (Fintype.card A) A rfl q hq

theorem selected_output_copyLaw
    (G : Geometry μ π T Y B ι) (hπ : Measurable π) (laws : OriginalLaws μ π T G)
    (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (a : I → ℤ) (ha : ∀ i, a i ≠ 0) (hai : Function.Injective a)
    (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun i => (a i : ℝ)) t) ρ ρ)
    (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T R)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (hsmall : ∀ (A : Type uA) [Fintype A] [DecidableEq A]
      (q : A → ι × I), Function.Injective q →
      (Finset.univ.image (fun j => (q j).2)).card ≤ 2 → OutputCopyLaw G ρ q)
    (hBessel : ∀ (A : Type uA) [Fintype A] [DecidableEq A] [Nontrivial A]
      (q : A → ι × I), Function.Injective q →
      2 < (Finset.univ.image (fun j => (q j).2)).card →
      ∀ hproper : ProperOutputCopyLaws G ρ q,
        ComplementaryBesselProperty (T := T) ρ
          (jointData G ρ hmarg q hproper) (SelectedCopyData.slope G a q))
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
  classical
  apply outputCopyLaw_of_small_and_step G ρ hsmall ?_ q hq
  intro D _ _ _ r hr hlarge hproper
  exact conditional_product_of_no_goodFamily ρ μ π hπ
    (jointData G ρ hmarg r hproper) (fun ψ hψ hψb f =>
      not_goodFamily_selected_outputs G hπ laws ρ hmarg a ha hai hinv r hr hproper
        R hT hfactor hmix (hBessel D r hr hlarge hproper)
        c hc E hE hdisj hcover len hlenm hlen seq hseq hslot ψ hψ hψb f)

end LinearPointwiseFull.SelectedCopyLaw

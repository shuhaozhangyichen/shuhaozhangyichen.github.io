module

public import LinearPointwiseFull.SelectedCopyData

@[expose] public section

/-!
# Successive replacement contradicts a selected output correlation

Every replacement uses the conditional kernel of the actual selected joint
law. The resulting product is split by one original output label and the
continuous selected-integral theorem applies to that same observation system.
Only the genuine conditional Bessel property is retained as a separate input.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace LinearPointwiseFull.SelectedCopyContradiction

open AdmissibleGeometry SelectedExtensionFlow SelectedExtension ConditionalJoinings
  CopyReplacement RepeatedObservation ConditionalBesselTransfer SharedObservation
  SelectedCopyData SelectedFlowConvergence SelectedMeasures SelectedMarginals
  SelectedBoundary FlowAverages SelectedLaw

variable {X Z Y B ι I A C : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Nontrivial A] [Fintype C]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

theorem not_goodFamily_selected_outputs
    (G : Geometry μ π T Y B ι) (hπ : Measurable π) (laws : OriginalLaws μ π T G)
    (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (a : I → ℤ) (ha : ∀ i, a i ≠ 0) (hai : Function.Injective a)
    (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun i => (a i : ℝ)) t) ρ ρ)
    (q : A → ι × I) (hq : Function.Injective q)
    (hproper : ∀ j, ∀ᵐ p ∂ρ.map (parameterArray G.parameter),
      (conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y (k : Other j) => coordinate G q k.val y) =
        Measure.pi (fun k : Other j => conditionalLaw μ π (label G q k.val p)))
    (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T R)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (hBessel : ComplementaryBesselProperty (T := T) ρ (jointData G ρ hmarg q hproper) (slope G a q))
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
    (ψ : I → B → ℝ) (hψ : ∀ i, Measurable (ψ i)) (hψb : ∀ i b, ‖ψ i b‖ ≤ 1)
    (f : A → X → ℝ) :
    ¬ GoodFamily ρ μ π (jointData G ρ hmarg q hproper) (slotProduct ψ) f := by
  classical
  intro hf
  let d := jointData G ρ hmarg q hproper
  obtain ⟨f', hf', hrep⟩ := exists_successive_replacement ρ μ π d hπ
    (slotProduct ψ) (measurable_slotProduct ψ hψ)
    (SelectedTensor.norm_slotProduct_le_one ψ hψb) f hf
  choose H hHm hHb hHc hHeq using hrep
  let j₀ : A := Classical.arbitrary A
  let i : ι := (q j₀).1
  let J₀ := {j : A // (q j).1 = i}
  let K₀ := {j : A // (q j).1 ≠ i}
  let sys : J₀ → ObservationSystem μ π T := fun j =>
    observationSystem G ρ hmarg a ha hinv q hproper hπ R hT hfactor hmix hBessel j.val
  let input : ∀ j : J₀, (sys j).Y → ℝ := fun j => H j.val
  have hslope (j : J₀) : (sys j).slope = G.integerSpeed (some i) * a (q j.val).2 := by
    change SelectedCopyData.slope G a q j.val = _
    unfold SelectedCopyData.slope
    rw [j.property]
  have hinj : Function.Injective (fun j : J₀ => (sys j).slope) := by
    intro j k hjk
    change (sys j).slope = (sys k).slope at hjk
    rw [hslope j, hslope k] at hjk
    have hslot : (q j.val).2 = (q k.val).2 :=
      hai (mul_left_cancel₀ (G.integerSpeed_ne_zero (some i)) hjk)
    apply Subtype.ext
    apply hq
    exact Prod.ext (j.property.trans k.property.symm) hslot
  have hinput (j : J₀) : Measurable (input j) := hHm j.val
  have hinputb (j : J₀) (y : (sys j).Y) : ‖input j y‖ ≤ 1 := hHb j.val y
  have hcenter : ∃ j : J₀, factorAverage (sys j).mass (sys j).factor (input j)
      =ᵐ[(sys j).mass.map (sys j).factor] 0 := by
    exact ⟨⟨j₀, rfl⟩, hHc j₀⟩
  have hz := integral_selectedLaw_outputProduct_eq_zero G hπ laws i a
    (fun j : J₀ => (q j.val).2) (fun k : K₀ => (q k.val).2) id
    (fun k : K₀ => (q k.val).1) (fun k => k.property)
    (fun k : K₀ => f' k.val) ψ (fun k => hf'.measurable k.val)
    (fun k => hf'.bounded k.val) hψ hψb R hT hfactor sys hslope hinj input hinput hinputb
    hcenter c hc E hE hdisj hcover len hlenm hlen seq hseq ρ hslot
  apply hf'.nonzero
  calc
    (∫ y, fullTest ρ μ π d (slotProduct ψ) f' y ∂ρ) =
        ∫ y, (∏ l, ψ l (G.parameter (y l))) *
          (∏ j : J₀, kernelAverage (sys j).kernel (input j)
            (G.spatial (some i) (y (q j.val).2))) *
          (∏ k : K₀, f' k.val (G.spatial (some (q k.val).1) (y (q k.val).2))) ∂ρ := by
      apply integral_congr_ae
      filter_upwards [] with y
      have hselected :
          (∏ j : J₀, kernelAverage (sys j).kernel (input j)
            (G.spatial (some i) (y (q j.val).2))) =
          ∏ j : J₀, f' j.val (coordinate G q j.val y) := by
        apply Finset.prod_congr rfl
        intro j hj
        change kernelAverage (complementaryKernel ρ μ π d j.val) (H j.val)
          (G.spatial (some i) (y (q j.val).2)) = _
        rw [hHeq j.val]
        congr 1
        dsimp [coordinate]
        rw [j.property]
      rw [hselected]
      have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun j : A => (q j).1 = i)
        (fun j => f' j (coordinate G q j y))
      change (∏ l, ψ l (G.parameter (y l))) * (∏ j, f' j (coordinate G q j y)) = _
      rw [← hsplit]
      simp only [coordinate, mul_assoc]
      congr 3
    _ = 0 := by simpa only [id_eq] using hz

end LinearPointwiseFull.SelectedCopyContradiction

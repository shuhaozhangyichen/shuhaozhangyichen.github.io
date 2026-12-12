module

public import LinearPointwiseFull.SelectedCopyLaw
public import LinearPointwiseFull.OriginalSystemConsequences

@[expose] public section

/-!
# Actual cross-slot density for the selected copy square

The dyadic event partition forces the selected lengths to be positive and
divergent. The original-system pair estimate therefore applies to the same
selected measures used by the copy argument. A sublist meeting three time
slots supplies a different-slot partner and a third omitted coordinate.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal ProbabilityTheory Topology BigOperators

namespace LinearPointwiseFull.SelectedCopyDensity

open AdmissibleGeometry SelectedCopyData SelectedExtensionFlow SelectedMeasures
  SelectedMarginals SelectedBoundary FlowAverages

variable {X C : Type*}

theorem gridLength_lower
    (c : C → ℝ) (hc : ∀ j, 1 ≤ c j) (E : ℕ → C × ℕ → Set X)
    (hcover : ∀ l, ⋃ e, E l e = Set.univ)
    (len : ℕ → X → ℝ≥0)
    (hlen : ∀ l e x, x ∈ E l e → (len l x : ℝ) = c e.1 * (2 : ℝ) ^ (e.2 + l))
    (l : ℕ) (x : X) : (2 : ℝ) ^ l ≤ len l x := by
  have hx : x ∈ ⋃ e, E l e := by rw [hcover]; exact Set.mem_univ x
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
  rw [hlen l e x he]
  calc
    (2 : ℝ) ^ l ≤ (2 : ℝ) ^ (e.2 + l) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left l e.2)
    _ ≤ c e.1 * (2 : ℝ) ^ (e.2 + l) :=
      le_mul_of_one_le_left (by positivity) (hc e.1)

theorem gridLength_ne_zero
    (c : C → ℝ) (hc : ∀ j, 1 ≤ c j) (E : ℕ → C × ℕ → Set X)
    (hcover : ∀ l, ⋃ e, E l e = Set.univ)
    (len : ℕ → X → ℝ≥0)
    (hlen : ∀ l e x, x ∈ E l e → (len l x : ℝ) = c e.1 * (2 : ℝ) ^ (e.2 + l))
    (l : ℕ) (x : X) : len l x ≠ 0 := by
  have hp : (0 : ℝ) < (len l x : ℝ) :=
    lt_of_lt_of_le (by positivity) (gridLength_lower c hc E hcover len hlen l x)
  exact_mod_cast hp.ne'

theorem gridLength_tendsto
    (c : C → ℝ) (hc : ∀ j, 1 ≤ c j) (E : ℕ → C × ℕ → Set X)
    (hcover : ∀ l, ⋃ e, E l e = Set.univ)
    (len : ℕ → X → ℝ≥0)
    (hlen : ∀ l e x, x ∈ E l e → (len l x : ℝ) = c e.1 * (2 : ℝ) ^ (e.2 + l))
    (x : X) : Tendsto (fun l => len l x) atTop atTop :=
  NNReal.tendsto_coe_atTop.mp
    (tendsto_atTop_mono (fun l => gridLength_lower c hc E hcover len hlen l x)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))

section ActualSelectedLaw

variable {Z Y B ι I A : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [Fintype ι] [Fintype I] [Fintype A] [DecidableEq A]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

theorem selected_pair_bound_of_grid
    (G : Geometry μ π T Y B ι) (hT : Ergodic T μ)
    (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (a : I → ℤ) (hai : Function.Injective a) (q : A → ι × I)
    (i j : A) (hij : (q i).2 ≠ (q j).2)
    (c : C → ℝ) (hc : ∀ k, 1 ≤ c k)
    (E : ℕ → C × ℕ → Set X) (hcover : ∀ l, ⋃ e, E l e = Set.univ)
    (len : ℕ → X → ℝ≥0) (hlenm : ∀ l, Measurable (len l))
    (hlen : ∀ l e x, x ∈ E l e → (len l x : ℝ) = c e.1 * (2 : ℝ) ^ (e.2 + l))
    (seq : ℕ → ℕ) (hseq : Tendsto seq atTop atTop)
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume G.mass
        (lengthWeight (fun y => len (seq n) (G.spatial none y)))
        (flowSample G.flow.action (fun k => (a k : ℝ)))) ρ) :
    ρ.map (fun y => (coordinate G q i y, coordinate G q j y)) ≤
      ((G.integerSpeed (some (q j).1) * (a (q j).2 - a (q i).2)).natAbs : ℝ≥0∞) •
        μ.prod μ := by
  exact OriginalSystemConsequences.selectedLaw_pair_le G hT a (q i).2 (q j).2
    (fun h => hij (hai h)) (some (q i).1) (some (q j).1)
    (fun n y => len (seq n) (G.spatial none y))
    (fun n => (hlenm (seq n)).comp (G.spatial_measurable none))
    (fun n y => gridLength_ne_zero c hc E hcover len hlen (seq n) (G.spatial none y))
    (ae_of_all _ (fun y => (gridLength_tendsto c hc E hcover len hlen (G.spatial none y)).comp hseq))
    ρ hslot

end ActualSelectedLaw

theorem exists_partner_and_third {ι I A : Type*} [Fintype A] [DecidableEq I]
    (q : A → ι × I) (hlarge : 2 < (Finset.univ.image (fun k => (q k).2)).card) (i : A) :
    ∃ j k : A, (q i).2 ≠ (q j).2 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  classical
  let s := Finset.univ.image (fun k => (q k).2)
  have hs : 2 < s.card := hlarge
  have hsingle : ({(q i).2} : Finset I).card < s.card := by simp only [Finset.card_singleton]; omega
  obtain ⟨v, hv, hvi⟩ := Finset.exists_mem_notMem_of_card_lt_card hsingle
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  have hji : (q j).2 ≠ (q i).2 := by simpa only [Finset.mem_singleton] using hvi
  have hpair : ({(q i).2, (q j).2} : Finset I).card < s.card := by
    simpa only [Finset.card_pair hji.symm] using hs
  obtain ⟨w, hw, hwij⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
  have hki : (q k).2 ≠ (q i).2 := fun h => hwij (Finset.mem_insert.mpr (Or.inl h))
  have hkj : (q k).2 ≠ (q j).2 := fun h => hwij (Finset.mem_insert.mpr (Or.inr (by simpa only [Finset.mem_singleton] using h)))
  exact ⟨j, k, hji.symm, (fun h => hji (congrArg (fun k => (q k).2) h.symm)),
    (fun h => hki (congrArg (fun k => (q k).2) h.symm)),
    (fun h => hkj (congrArg (fun k => (q k).2) h.symm))⟩

end LinearPointwiseFull.SelectedCopyDensity

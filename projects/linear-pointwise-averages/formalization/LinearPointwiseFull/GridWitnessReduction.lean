module

public import LinearPointwiseFull.InitialAnalyticWitnessPublished
public import LinearPointwiseFull.CenteredPointwiseReduction

@[expose] public section

/-!
# Actual dyadic-grid witnesses for failure of centered pointwise convergence

The grid data retain the natural selected lengths. Their finite mantissas,
residual exponents, measurable event partition, exact real lengths, and
uniform divergent lower bound are all derived from those same lengths.
The witness uses the actual distinct integer slots obtained by adjoining
one and two to the original signed slopes. No extra admissibility or
existence premise is inserted in the reduction.
-/

open MeasureTheory Filter
open scoped NNReal Topology

namespace LinearPointwiseFull.GridWitnessReduction

open NonconvergenceWitness NonconvergenceGrid InitialSlopeSlots AnalyticWitness
  InitialAnalyticWitnessPublished CenteredPointwiseReduction DistalModel

/-- Natural first-hit lengths on one fixed dyadic mantissa grid. -/
structure DyadicSelectors (X : Type*) [MeasurableSpace X] where
  exponent : ℕ
  lengths : ℕ → X → ℕ
  measurable_lengths : ∀ l, Measurable (lengths l)
  lower_lengths : ∀ l x, 2 ^ exponent * 2 ^ l ≤ lengths l x
  grid_lengths : ∀ l x, lengths l x ∈ dyadicGrid (2 ^ exponent)

namespace DyadicSelectors

variable {X : Type*} [MeasurableSpace X] (D : DyadicSelectors X)

/-- The finite coefficient index contains the actual integer mantissas. -/
abbrev Coefficient := Fin (2 ^ D.exponent)

def coefficient : D.Coefficient → ℝ := gridCoefficient (2 ^ D.exponent)

noncomputable def code (l : ℕ) (x : X) : D.Coefficient × ℕ :=
  shiftedGridCode (2 ^ D.exponent) (by positivity) l (D.lengths l x)

def events (l : ℕ) (e : D.Coefficient × ℕ) : Set X :=
  gridEvent (2 ^ D.exponent) (by positivity) D.lengths l e

def length : ℕ → X → ℝ≥0 := gridLength D.lengths

theorem measurable_code (l : ℕ) : Measurable (D.code l) :=
  (measurable_of_countable (shiftedGridCode (2 ^ D.exponent) (by positivity) l)).comp
    (D.measurable_lengths l)

theorem mem_events_iff (l : ℕ) (e : D.Coefficient × ℕ) (x : X) :
    x ∈ D.events l e ↔ D.code l x = e := Iff.rfl

theorem coefficient_lower (q : D.Coefficient) : 1 ≤ D.coefficient q :=
  one_le_gridCoefficient (2 ^ D.exponent) (by positivity) q

theorem measurable_events (l : ℕ) (e : D.Coefficient × ℕ) :
    MeasurableSet (D.events l e) :=
  measurableSet_gridEvent (2 ^ D.exponent) (by positivity) D.lengths
    D.measurable_lengths l e

theorem disjoint_events (l : ℕ) :
    Pairwise (fun e e' => Disjoint (D.events l e) (D.events l e')) :=
  pairwise_disjoint_gridEvent (2 ^ D.exponent) (by positivity) D.lengths l

theorem cover_events (l : ℕ) : ⋃ e, D.events l e = Set.univ :=
  iUnion_gridEvent (2 ^ D.exponent) (by positivity) D.lengths l

theorem measurable_length (l : ℕ) : Measurable (D.length l) :=
  measurable_gridLength D.lengths D.measurable_lengths l

theorem length_on_event (l : ℕ) (e : D.Coefficient × ℕ) (x : X)
    (hx : x ∈ D.events l e) :
    (D.length l x : ℝ) = D.coefficient e.1 * (2 : ℝ) ^ (e.2 + l) :=
  gridLength_eq_on_gridEvent (2 ^ D.exponent) (by positivity) D.lengths
    D.grid_lengths D.lower_lengths l e hx

theorem length_code (l : ℕ) (x : X) :
    (D.length l x : ℝ) = D.coefficient (D.code l x).1 *
      (2 : ℝ) ^ ((D.code l x).2 + l) :=
  D.length_on_event l (D.code l x) x rfl

theorem blockLength_on_event (h : ℝ) (l : ℕ) (e : D.Coefficient × ℕ) (x : X)
    (hx : x ∈ D.events l e) :
    ⌊(D.length l x : ℝ) / h⌋₊ =
      SelectedSampling.dyadicBlockLength (D.coefficient e.1) h (e.2 + l) := by
  rw [D.length_on_event l e x hx]
  rfl

theorem length_lower (l : ℕ) (x : X) : (2 : ℝ) ^ l ≤ D.length l x :=
  gridLength_lower (2 ^ D.exponent) (by positivity) D.lengths D.lower_lengths l x

theorem length_positive (l : ℕ) (x : X) : 0 < (D.length l x : ℝ) :=
  gridLength_positive (2 ^ D.exponent) (by positivity) D.lengths D.lower_lengths l x

theorem length_tendsto (x : X) : Tendsto (fun l => (D.length l x : ℝ)) atTop atTop :=
  tendsto_gridLength (2 ^ D.exponent) (by positivity) D.lengths D.lower_lengths x

end DyadicSelectors

section ActualWitness

variable {X Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
  {d : ℕ} (a : Fin d → ℤ)

/-- The constructed witness retains a single genuine dyadic selector and
concrete distinct nonzero signed slopes. The phase slots do not create
repeated slopes even when one or two already occurs in the input. -/
structure GridWitness where
  selectors : DyadicSelectors X
  slope_injective : Function.Injective (slope a)
  slope_nonzero : ∀ j, slope a j ≠ 0
  witness : Witness (μ := μ) (π := π) (T := T) (slope a) selectors.length

variable [StandardBorelSpace Z] [Nonempty Z]

/-- Failure for one actual centered input produces the fully packaged
witness on the actual suspension, with no extra distal closure premise. -/
theorem nonempty_gridWitness_of_not_tendsto
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S) (hmix : RelativeWeaklyMixing μ π T)
    (hSdistal : Distal (μ.map π) S
      (SuspensionFactor.factor_preserving μ T S hT.toMeasurePreserving π hπ
        (Eventually.of_forall hfactor)))
    (hd : 0 < d) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j))
    (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (hcenter : ∃ j, SelectedExtension.factorAverage μ π (r j) =ᵐ[μ.map π] 0)
    (hnot : ¬ (∀ᵐ x ∂μ, Tendsto (fun N => realMultipleAverage T a r N x)
      atTop (𝓝 (0 : ℝ)))) : Nonempty (GridWitness μ π T a) := by
  obtain ⟨m, N, hNm, hNlower, hNgrid, ⟨w⟩⟩ :=
    exists_initial_witness μ π hπ T S hT hfactor hmix hSdistal
      hd a r ha ha0 hr hrb hcenter hnot
  exact ⟨⟨⟨m, N, hNm, hNlower, hNgrid⟩, slope_injective a,
    slope_ne_zero a ha0, w⟩⟩

/-- Negating the true centered statement produces an actual grid witness;
there is no abstract counterexample predicate in its conclusion. -/
theorem nonempty_gridWitness_of_not_centeredUnitZero
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S) (hmix : RelativeWeaklyMixing μ π T)
    (hSdistal : Distal (μ.map π) S
      (SuspensionFactor.factor_preserving μ T S hT.toMeasurePreserving π hπ
        (Eventually.of_forall hfactor)))
    (hd : 0 < d) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hnot : ¬ CenteredUnitZero μ π T a) : Nonempty (GridWitness μ π T a) := by
  classical
  by_contra hnone
  apply hnot
  intro r hr hrb hc
  by_contra hbad
  exact hnone (nonempty_gridWitness_of_not_tendsto μ π T a hπ S hT hfactor hmix
    hSdistal hd ha ha0 r hr hrb hc hbad)

/-- This is the direct interface for the extremal contradiction: exclude
all genuinely constructed grid witnesses to obtain centered AE zero. -/
theorem centeredUnitZero_of_no_gridWitness
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S) (hmix : RelativeWeaklyMixing μ π T)
    (hSdistal : Distal (μ.map π) S
      (SuspensionFactor.factor_preserving μ T S hT.toMeasurePreserving π hπ
        (Eventually.of_forall hfactor)))
    (hd : 0 < d) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hnone : ¬ Nonempty (GridWitness μ π T a)) : CenteredUnitZero μ π T a := by
  classical
  by_contra hnot
  exact hnone (nonempty_gridWitness_of_not_centeredUnitZero μ π T a hπ S hT
    hfactor hmix hSdistal hd ha ha0 hnot)

/-- An equivalent interface exposing the natural m,N data directly. -/
theorem centeredUnitZero_of_no_selected_witness
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S) (hmix : RelativeWeaklyMixing μ π T)
    (hSdistal : Distal (μ.map π) S
      (SuspensionFactor.factor_preserving μ T S hT.toMeasurePreserving π hπ
        (Eventually.of_forall hfactor)))
    (hd : 0 < d) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hnone : ∀ (m : ℕ) (N : ℕ → X → ℕ),
      (∀ l, Measurable (N l)) → (∀ l x, 2 ^ m * 2 ^ l ≤ N l x) →
      (∀ l x, N l x ∈ dyadicGrid (2 ^ m)) →
      ¬ Nonempty (Witness (μ := μ) (π := π) (T := T) (slope a) (gridLength N))) :
    CenteredUnitZero μ π T a := by
  apply centeredUnitZero_of_no_gridWitness μ π T a hπ S hT hfactor hmix hSdistal hd ha ha0
  rintro ⟨w⟩
  exact hnone w.selectors.exponent w.selectors.lengths w.selectors.measurable_lengths
    w.selectors.lower_lengths w.selectors.grid_lengths ⟨w.witness⟩

end ActualWitness

/-- The structure-theorem factor already contains all the factor and mixing
data. Only the actual grid-witness contradiction remains to be supplied. -/
theorem centeredUnitZero_distalFactor_of_no_gridWitness
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    (hT : Ergodic T μ) (F : DistalFactor μ T)
    {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hnone : ¬ Nonempty (GridWitness μ F.factor T a)) :
    CenteredUnitZero μ F.factor T a := by
  have hD : Distal (μ.map F.factor) F.action
      (SuspensionFactor.factor_preserving μ T F.action hT.toMeasurePreserving F.factor
        F.measurable_factor (Eventually.of_forall F.semiconj)) :=
    (InitialParameterDistal.distal_congr _ _ _ _ _ _ F.marginal rfl).mpr F.distal
  exact centeredUnitZero_of_no_gridWitness μ F.factor T a F.measurable_factor
    F.action hT F.semiconj F.relative_mixing hD hd ha ha0 hnone

end LinearPointwiseFull.GridWitnessReduction

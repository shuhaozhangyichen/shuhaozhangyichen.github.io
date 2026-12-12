module

public import LinearPointwiseFull.SelectedWitnessUpgrade
public import LinearPointwiseFull.SelectedExtensionOutputLaw
public import LinearPointwiseFull.DistalFlowPowers
public import LinearPointwiseFull.ExtremalClosure

@[expose] public section

/-!
# Extremal witnesses built from the actual selected laws

The carriers here are arbitrary standard Borel spaces, the parameter time
map is distal in the concrete tower definition, and all original-system
laws are the actual conditional distributions. A witness contains a real
selected-limit correlation along a subsequence of one fixed selector.

Existence of the selected law and selection of a global extremal witness
are proved below. No field assumes an upgrade, a copy theorem, or the
pointwise theorem. The geometric closure of the new system is a separate
analytic task.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace LinearPointwiseFull.AnalyticWitness

open AdmissibleGeometry DistalModel SelectedExtensionFlow SelectedExtension
  SelectedMeasures SelectedTensor FlowAverages ExtremalCenteredProducts

variable {X Z J : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] [Fintype J] [DecidableEq J]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)

/-- The manuscript's admissible system, with genuine geometric, law and
distal data, on an arbitrary standard Borel carrier. -/
structure System where
  Carrier : Type
  Parameter : Type
  Outputs : Type
  [measurableCarrier : MeasurableSpace Carrier]
  [standardCarrier : StandardBorelSpace Carrier]
  [nonemptyCarrier : Nonempty Carrier]
  [measurableParameter : MeasurableSpace Parameter]
  [standardParameter : StandardBorelSpace Parameter]
  [nonemptyParameter : Nonempty Parameter]
  [finiteOutputs : Fintype Outputs]
  geometry : Geometry μ π T Carrier Parameter Outputs
  original_laws : OriginalLaws μ π T geometry
  parameter_distal : Distal (geometry.mass.map geometry.parameter)
    (geometry.parameter_flow.timeEquiv (geometry.timeStep : ℝ))
    (geometry.parameter_flow.preserving (geometry.timeStep : ℝ))

attribute [instance] System.measurableCarrier System.standardCarrier System.nonemptyCarrier
  System.measurableParameter System.standardParameter System.nonemptyParameter System.finiteOutputs

variable {μ π T}

/-- A selected law along an actual subsequence of the fixed original
selector. Its one-slot marginals and real-flow invariance are included. -/
structure SelectedData (A : System μ π T) (a : J → ℤ) (L : ℕ → X → ℝ≥0) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  mass : Measure (J → A.Carrier)
  [probability : IsProbabilityMeasure mass]
  marginals : ∀ j, MeasurePreserving (fun z : J → A.Carrier => z j) mass A.geometry.mass
  invariant : ∀ t, MeasurePreserving
    (diagonalAction A.geometry.flow (fun j => (a j : ℝ)) t) mass mass
  limit : IsSlotLimit
    (fun n => selectedMeasure volume A.geometry.mass
      (lengthWeight (fun y => L (subsequence n) (A.geometry.spatial none y)))
      (flowSample A.geometry.flow.action (fun j => (a j : ℝ)))) mass

attribute [instance] SelectedData.probability

/-- The selected-law compactness and invariance theorem applies directly
to every actual admissible system with a uniformly diverging selector. -/
theorem exists_selectedData (A : System μ π T) (a : J → ℤ)
    (L : ℕ → X → ℝ≥0) (hLm : ∀ n, Measurable (L n))
    (M : ℕ → ℝ) (hM : ∀ n, 0 < M n) (hMinf : Tendsto M atTop atTop)
    (hML : ∀ n x, M n ≤ (L n x : ℝ)) :
    Nonempty (SelectedData A a L) := by
  obtain ⟨s, ν, hs, hmarg, hinv, hlim⟩ := exists_flow_selected_law A.geometry.mass
    A.geometry.flow.action A.geometry.flow.jointly_measurable
    A.geometry.flow.zero A.geometry.flow.add A.geometry.flow.preserving
    (fun j => (a j : ℝ))
    (fun n y => L n (A.geometry.spatial none y))
    (fun n => (hLm n).comp (A.geometry.spatial_measurable none))
    M hM hMinf (fun n y => hML n _)
  refine ⟨⟨s, hs, ν, fun j => ⟨measurable_pi_apply j, hmarg j⟩,
    fun t => hinv t, ?_⟩⟩
  intro f hf hfb
  exact hlim f hf (fun j => ⟨1, fun y => by simpa only [Real.norm_eq_abs] using hfb j y⟩)

/-- A concrete analytic witness, ranging over all admissible carriers and
all selected subsequences, with a nonzero centered correlation. -/
structure Witness (a : J → ℤ) (L : ℕ → X → ℝ≥0) where
  system : System μ π T
  selected : SelectedData system a L
  active : Finset J
  kind : J → Bool
  correlation : HasCenteredCorrelation system.geometry selected.mass active kind

namespace Witness

variable {a : J → ℤ} {L : ℕ → X → ℝ≥0}

def support (w : Witness (μ := μ) (π := π) (T := T) a L) : ℕ := w.active.card

def outputs (w : Witness (μ := μ) (π := π) (T := T) a L) : ℕ :=
  (w.active.filter (fun j => w.kind j = true)).card

theorem outputs_le_support (w : Witness (μ := μ) (π := π) (T := T) a L) :
    w.outputs ≤ w.support := Finset.card_filter_le _ _

/-- Retain the real system and law and change only the nonzero
correlation being witnessed. -/
def withCorrelation (w : Witness (μ := μ) (π := π) (T := T) a L)
    (s : Finset J) (c : J → Bool)
    (h : HasCenteredCorrelation w.system.geometry w.selected.mass s c) :
    Witness (μ := μ) (π := π) (T := T) a L :=
  ⟨w.system, w.selected, s, c, h⟩

theorem support_pos (w : Witness (μ := μ) (π := π) (T := T) a L) :
    0 < w.support := Finset.card_pos.mpr w.correlation.1

end Witness

/-- Global minimal support and maximal output count are taken across all
actual systems and selected subsequences, not merely one fixed carrier. -/
theorem exists_extremal {a : J → ℤ} {L : ℕ → X → ℝ≥0}
    (hne : Nonempty (Witness (μ := μ) (π := π) (T := T) a L)) :
    ∃ w : Witness (μ := μ) (π := π) (T := T) a L,
      (∀ v : Witness (μ := μ) (π := π) (T := T) a L, w.support ≤ v.support) ∧
      (∀ v : Witness (μ := μ) (π := π) (T := T) a L,
        v.support = w.support → v.outputs ≤ w.outputs) := by
  obtain ⟨w₀⟩ := hne
  obtain ⟨w, _, hmin, hmax⟩ := LinearPointwise.existsExtremalWitness
    (fun _ : Witness (μ := μ) (π := π) (T := T) a L => True)
    Witness.support Witness.outputs ⟨w₀, trivial⟩
    (fun v _ => v.outputs_le_support)
  exact ⟨w, fun v => hmin v trivial, fun v h => hmax v trivial h⟩

/-- Global extremality supplies precisely the local minimality premise
of the centered-product lemmas on the selected law. -/
theorem local_minimal {a : J → ℤ} {L : ℕ → X → ℝ≥0}
    (w : Witness (μ := μ) (π := π) (T := T) a L)
    (hmin : ∀ v : Witness (μ := μ) (π := π) (T := T) a L, w.support ≤ v.support) :
    ∀ s c, HasCenteredCorrelation w.system.geometry w.selected.mass s c →
      w.active.card ≤ s.card := by
  intro s c h
  exact hmin (w.withCorrelation s c h)

/-- Global extremality also supplies the exact local maximality premise,
with the same support bound and actual output count. -/
theorem local_maximal {a : J → ℤ} {L : ℕ → X → ℝ≥0}
    (w : Witness (μ := μ) (π := π) (T := T) a L)
    (hmax : ∀ v : Witness (μ := μ) (π := π) (T := T) a L,
      v.support = w.support → v.outputs ≤ w.outputs) :
    ∀ s c, HasCenteredCorrelation w.system.geometry w.selected.mass s c →
      s.card = w.active.card →
      (s.filter (fun j => c j = true)).card ≤
        (w.active.filter (fun j => w.kind j = true)).card := by
  intro s c h hs
  exact hmax (w.withCorrelation s c h) hs

end LinearPointwiseFull.AnalyticWitness

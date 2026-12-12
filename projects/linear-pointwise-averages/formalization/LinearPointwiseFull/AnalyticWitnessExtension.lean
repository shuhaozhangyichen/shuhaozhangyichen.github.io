module

public import LinearPointwiseFull.AnalyticWitness
public import LinearPointwiseFull.SelectedExtensionDensity

@[expose] public section

/-!
# The actual witness upgrade along the original selector

The new system has the rescaled selected flow and the precise retained
and added spatial outputs. A second selected subsequence is composed with
the first, and the old correlation identity is restricted to that same
subsequence. Thus both limits in the square argument really belong to the
one fixed selector. Only the genuinely outstanding admissibility clauses
are hypotheses; no witness-upgrade conclusion is assumed.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace LinearPointwiseFull.AnalyticWitness

open AdmissibleGeometry DistalModel SelectedExtensionFlow SelectedExtensionGeometry
  SelectedExtension SelectedMeasures SelectedTensor FlowAverages ExtremalCenteredProducts

variable {X Z J : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] [Fintype J] [DecidableEq J]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}
  {a : J → ℤ} {L : ℕ → X → ℝ≥0}

/-- Compose selected subsequences while retaining the actual limiting
measure, marginal identities, and flow invariance. -/
def SelectedData.composeSelector {A : System μ π T}
    (s : ℕ → ℕ) (hs : StrictMono s)
    (D : SelectedData A a (fun n => L (s n))) : SelectedData A a L where
  subsequence := s ∘ D.subsequence
  strictMono := hs.comp D.strictMono
  mass := D.mass
  marginals := D.marginals
  invariant := D.invariant
  limit := D.limit

/-- The exact geometry occurring in the increment of the output count. -/
noncomputable def Witness.extensionGeometry
    (w : Witness (μ := μ) (π := π) (T := T) a L) (ha : ∀ j, a j ≠ 0) (b : J) :
    Geometry μ π T (J → w.system.Carrier) (J → w.system.Parameter)
      (WitnessOutputIndex (ι := w.system.Outputs) w.active b w.kind) :=
  geometry μ π T w.system.geometry a ha b w.selected.mass
    w.selected.marginals w.selected.invariant (witnessSelection w.active b w.kind)

/-- Admissibility is recorded for precisely the constructed new geometry.
The two hypotheses are the remaining original laws and classical distal
closure, not a premise about the new centered correlation. -/
noncomputable def Witness.extensionSystem
    (w : Witness (μ := μ) (π := π) (T := T) a L) (ha : ∀ j, a j ≠ 0) (b : J)
    (hnew : OriginalLaws μ π T (w.extensionGeometry ha b))
    (hdist : Distal ((w.extensionGeometry ha b).mass.map (w.extensionGeometry ha b).parameter)
      ((w.extensionGeometry ha b).parameter_flow.timeEquiv
        ((w.extensionGeometry ha b).timeStep : ℝ))
      ((w.extensionGeometry ha b).parameter_flow.preserving
        ((w.extensionGeometry ha b).timeStep : ℝ))) : System μ π T where
  Carrier := J → w.system.Carrier
  Parameter := J → w.system.Parameter
  Outputs := WitnessOutputIndex (ι := w.system.Outputs) w.active b w.kind
  geometry := w.extensionGeometry ha b
  original_laws := hnew
  parameter_distal := hdist

/-- The new output product law and every finite pair-density bound are
already consequences of extremality and the actual selected limit. Thus
the new original-law record reduces to its two remaining conditional-law
clauses, without asking for either proved clause again. -/
theorem Witness.extensionOriginalLaws
    (w : Witness (μ := μ) (π := π) (T := T) a L)
    (hπ : Measurable π) (hT : Ergodic T μ)
    (ha : ∀ j, a j ≠ 0) (hinj : Function.Injective a)
    (b : J) (hb : b ∈ w.active) (hkind : w.kind b = false)
    (hmin : ∀ v : Witness (μ := μ) (π := π) (T := T) a L, w.support ≤ v.support)
    (hmax : ∀ v : Witness (μ := μ) (π := π) (T := T) a L,
      v.support = w.support → v.outputs ≤ w.outputs)
    (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n x, L n x ≠ 0)
    (hLinf : ∀ x, Tendsto (fun n => L n x) atTop atTop)
    (hsingle : ∀ᵐ z ∂(w.extensionGeometry ha b).mass.map (w.extensionGeometry ha b).parameter,
      (ConditionalJoinings.conditionalLaw (w.extensionGeometry ha b).mass
        (w.extensionGeometry ha b).parameter z).map ((w.extensionGeometry ha b).spatial none) =
        ConditionalJoinings.conditionalLaw μ π ((w.extensionGeometry ha b).parameter_spatial none z))
    (hpair : ∀ i, ∀ᵐ z ∂(w.extensionGeometry ha b).mass.map (w.extensionGeometry ha b).parameter,
      (ConditionalJoinings.conditionalLaw (w.extensionGeometry ha b).mass
        (w.extensionGeometry ha b).parameter z).map
          (fun y => ((w.extensionGeometry ha b).spatial none y,
            (w.extensionGeometry ha b).spatial (some i) y)) =
        (ConditionalJoinings.conditionalLaw μ π ((w.extensionGeometry ha b).parameter_spatial none z)).prod
          (ConditionalJoinings.conditionalLaw μ π
            ((w.extensionGeometry ha b).parameter_spatial (some i) z))) :
    OriginalLaws μ π T (w.extensionGeometry ha b) := by
  refine ⟨?_, hsingle, hpair, ?_⟩
  · exact SelectedExtensionOutputLaw.outputs_of_extremal μ π T w.system.geometry hπ
      w.system.original_laws a ha b w.selected.mass w.selected.marginals w.selected.invariant
      w.active hb w.kind hkind w.support w.outputs rfl rfl
      (local_minimal w hmin) (local_maximal w hmax)
  · exact SelectedExtensionDensity.initial_output_density w.system.geometry a ha b
      w.selected.mass w.selected.marginals w.selected.invariant w.active w.kind hT hinj
      w.system.original_laws.initial_output_density
      (fun n y => L (w.selected.subsequence n) (w.system.geometry.spatial none y))
      (fun n => (hLm _).comp (w.system.geometry.spatial_measurable none))
      (fun n y => hLp _ _)
      (ae_of_all _ (fun y => (hLinf _).comp w.selected.strictMono.tendsto_atTop))
      w.selected.limit

/-- The square argument constructs an actual witness of the same support
with one more output, provided the new system's remaining admissibility
clauses have been proved. Both laws use the same original length selector. -/
theorem exists_upgradedWitness_of_newSystem
    (w : Witness (μ := μ) (π := π) (T := T) a L)
    (ha : ∀ j, a j ≠ 0) (b : J) (hb : b ∈ w.active) (hkind : w.kind b = false)
    (hcard : 1 < w.active.card)
    (hmin : ∀ v : Witness (μ := μ) (π := π) (T := T) a L, w.support ≤ v.support)
    (hnew : OriginalLaws μ π T (w.extensionGeometry ha b))
    (hdist : Distal ((w.extensionGeometry ha b).mass.map (w.extensionGeometry ha b).parameter)
      ((w.extensionGeometry ha b).parameter_flow.timeEquiv
        ((w.extensionGeometry ha b).timeStep : ℝ))
      ((w.extensionGeometry ha b).parameter_flow.preserving
        ((w.extensionGeometry ha b).timeStep : ℝ)))
    (hLm : ∀ n, Measurable (L n)) (hLone : ∀ n x, 1 ≤ L n x)
    (M : ℕ → ℝ) (hM : ∀ n, 0 < M n) (hMinf : Tendsto M atTop atTop)
    (hML : ∀ n x, M n ≤ (L n x : ℝ)) :
    ∃ v : Witness (μ := μ) (π := π) (T := T) a L,
      v.support = w.support ∧ v.outputs = w.outputs + 1 := by
  let A := w.extensionSystem ha b hnew hdist
  obtain ⟨D⟩ := exists_selectedData A a (fun n => L (w.selected.subsequence n))
    (fun n => hLm _) (fun n => M (w.selected.subsequence n))
    (fun n => hM _) (hMinf.comp w.selected.strictMono.tendsto_atTop)
    (fun n x => hML _ _)
  let D' : SelectedData A a L :=
    D.composeSelector w.selected.subsequence w.selected.strictMono
  have hold : IsSlotLimit
      (fun n => selectedMeasure volume w.system.geometry.mass
        (lengthWeight (fun y => L (w.selected.subsequence (D.subsequence n))
          (w.system.geometry.spatial none y)))
        (flowSample w.system.geometry.flow.action (fun j => (a j : ℝ))))
      w.selected.mass := by
    intro f hf hfb
    exact (w.selected.limit f hf hfb).comp D.strictMono.tendsto_atTop
  have hupgrade := SelectedWitnessUpgrade.hasCenteredCorrelation_upgrade_of_correlation
    w.system.geometry a ha b w.selected.mass w.selected.marginals w.selected.invariant
    w.active w.kind w.system.original_laws hnew hb hkind hcard (local_minimal w hmin)
    (fun n y => L (w.selected.subsequence (D.subsequence n))
      (w.system.geometry.spatial none y))
    (fun n => (hLm _).comp (w.system.geometry.spatial_measurable none))
    (fun n y => hLone _ _)
    (fun n => M (w.selected.subsequence (D.subsequence n)))
    ((hMinf.comp w.selected.strictMono.tendsto_atTop).comp D.strictMono.tendsto_atTop)
    (fun n y => hML _ _) D.mass hold D.limit w.correlation
  refine ⟨⟨A, D', w.active, Function.update w.kind b true, hupgrade.1⟩, rfl, ?_⟩
  exact hupgrade.2

end LinearPointwiseFull.AnalyticWitness

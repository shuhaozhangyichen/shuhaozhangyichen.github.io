module

public import LinearPointwiseFull.AnalyticWitnessDistal
public import LinearPointwiseFull.SelectedCopyFromClassical
public import LinearPointwiseFull.AbsoluteDistalDisjointness

@[expose] public section

/-!
# The actual laws needed at the extremal witness

The one-coordinate, same-slot pair, and different-slot pair laws are all
instantiated on the concrete selected system.  The absolute-distal joining
principle is a proved theorem, so none of these statements retains a
classical principle, conditional-independence claim, or copy-law hypothesis.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace LinearPointwiseFull.AnalyticWitnessLaws

open AdmissibleGeometry ConditionalJoinings DistalModel SelectedExtensionFlow SelectedCopyLaw
  SelectedFullParameterLaws SelectedExtensionGeometry AnalyticWitness
  AbsoluteDistalDisjointness

variable {X Z J : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [Fintype J] [DecidableEq J]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}
  {a : J → ℤ} {L : ℕ → X → ℝ≥0}

theorem single_initial_law
    (w : Witness (μ := μ) (π := π) (T := T) a L)
    (hπ : Measurable π) (R : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T R) (hmix : RelativeWeaklyMixing μ π T)
    (ha : ∀ j, a j ≠ 0) (b : J) :
    ∀ᵐ p ∂w.selected.mass.map (parameterArray w.system.geometry.parameter),
      (conditionalLaw w.selected.mass (parameterArray w.system.geometry.parameter) p).map
        (fun y => w.system.geometry.spatial none (y b)) =
        conditionalLaw μ π (w.system.geometry.parameter_spatial none (p b)) := by
  exact single_spatial_full_law w.system.geometry w.selected.mass w.selected.marginals
    a ha w.selected.invariant w.system.parameter_distal hπ R hT.toMeasurePreserving
    hfactor hmix (absoluteDistalDisjointness _ _ _) w.system.original_laws none b

theorem extension_initial_law
    (w : Witness (μ := μ) (π := π) (T := T) a L)
    (hπ : Measurable π) (R : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T R) (hmix : RelativeWeaklyMixing μ π T)
    (ha : ∀ j, a j ≠ 0) (b : J) :
    ∀ᵐ p ∂(w.extensionGeometry ha b).mass.map (w.extensionGeometry ha b).parameter,
      (conditionalLaw (w.extensionGeometry ha b).mass (w.extensionGeometry ha b).parameter p).map
        ((w.extensionGeometry ha b).spatial none) =
        conditionalLaw μ π ((w.extensionGeometry ha b).parameter_spatial none p) := by
  exact single_initial_law w hπ R hT hfactor hmix ha b

theorem extension_initial_output_law
    (w : Witness (μ := μ) (π := π) (T := T) a L)
    (hπ : Measurable π) (R : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T R) (hmix : RelativeWeaklyMixing μ π T)
    (ha : ∀ j, a j ≠ 0) (hinj : Function.Injective a) (b : J)
    (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n x, L n x ≠ 0)
    (hLinf : ∀ x, Tendsto (fun n => L n x) atTop atTop) :
    ∀ i, ∀ᵐ p ∂(w.extensionGeometry ha b).mass.map (w.extensionGeometry ha b).parameter,
      (conditionalLaw (w.extensionGeometry ha b).mass (w.extensionGeometry ha b).parameter p).map
        (fun y => ((w.extensionGeometry ha b).spatial none y,
          (w.extensionGeometry ha b).spatial (some i) y)) =
        (conditionalLaw μ π ((w.extensionGeometry ha b).parameter_spatial none p)).prod
          (conditionalLaw μ π ((w.extensionGeometry ha b).parameter_spatial (some i) p)) := by
  intro i
  cases i with
  | inl k =>
      exact single_pair_full_law w.system.geometry w.selected.mass w.selected.marginals
        a ha w.selected.invariant w.system.parameter_distal hπ R hT.toMeasurePreserving
        hfactor hmix (absoluteDistalDisjointness _ _ _) none (some k) b
        (w.system.original_laws.initial_output k)
  | inr p =>
      exact selectedPair_spatial_full_law w.system.geometry w.selected.mass w.selected.marginals
        a ha w.selected.invariant w.system.parameter_distal hπ R hT.toMeasurePreserving
        hfactor hmix (absoluteDistalDisjointness _ _ _) w.system.original_laws
        none p.val.2 b p.val.1 (fun h => p.property.2.1 (hinj h).symm)
        (fun n y => L (w.selected.subsequence n) (w.system.geometry.spatial none y))
        (fun n => (hLm _).comp (w.system.geometry.spatial_measurable none))
        (fun n y => hLp _ _)
        (ae_of_all _ (fun y => (hLinf _).comp w.selected.strictMono.tendsto_atTop))
        w.selected.limit

theorem extension_original_laws
    (w : Witness (μ := μ) (π := π) (T := T) a L)
    (hπ : Measurable π) (R : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T R) (hmix : RelativeWeaklyMixing μ π T)
    (ha : ∀ j, a j ≠ 0) (hinj : Function.Injective a)
    (b : J) (hb : b ∈ w.active) (hkind : w.kind b = false)
    (hmin : ∀ v : Witness (μ := μ) (π := π) (T := T) a L, w.support ≤ v.support)
    (hmax : ∀ v : Witness (μ := μ) (π := π) (T := T) a L,
      v.support = w.support → v.outputs ≤ w.outputs)
    (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n x, L n x ≠ 0)
    (hLinf : ∀ x, Tendsto (fun n => L n x) atTop atTop) :
    OriginalLaws μ π T (w.extensionGeometry ha b) := by
  exact w.extensionOriginalLaws hπ hT ha hinj b hb hkind hmin hmax hLm hLp hLinf
    (extension_initial_law w hπ R hT hfactor hmix ha b)
    (extension_initial_output_law w hπ R hT hfactor hmix ha hinj b hLm hLp hLinf)

theorem output_copy_law
    (w : Witness (μ := μ) (π := π) (T := T) a L)
    [DecidableEq w.system.Outputs]
    (hπ : Measurable π) (R : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T R) (hmix : RelativeWeaklyMixing μ π T)
    (ha : ∀ j, a j ≠ 0) (hinj : Function.Injective a)
    {C : Type} [Fintype C] (c : C → ℝ) (hc : ∀ k, 1 ≤ c k)
    (E : ℕ → C × ℕ → Set X) (hE : ∀ n e, MeasurableSet (E n e))
    (hdisj : ∀ n, Pairwise (fun e e' => Disjoint (E n e) (E n e')))
    (hcover : ∀ n, ⋃ e, E n e = Set.univ)
    (hLm : ∀ n, Measurable (L n))
    (hlen : ∀ n e x, x ∈ E n e → (L n x : ℝ) = c e.1 * (2 : ℝ) ^ (e.2 + n)) :
    OutputCopyLaw w.system.geometry w.selected.mass
      (fun p : J × w.system.Outputs => (p.2, p.1)) := by
  classical
  exact SelectedCopyFromClassical.selected_output_copyLaw
    (absoluteDistalDisjointness _ _ _) (absoluteDistalDisjointness _ _ _)
    w.system.geometry hπ w.system.original_laws w.selected.mass w.selected.marginals
    a ha hinj w.selected.invariant w.system.parameter_distal R hT hfactor hmix
    c hc E hE hdisj hcover L hLm hlen w.selected.subsequence
    w.selected.strictMono.tendsto_atTop w.selected.limit
    (fun p : J × w.system.Outputs => (p.2, p.1)) Prod.swap_injective

end LinearPointwiseFull.AnalyticWitnessLaws

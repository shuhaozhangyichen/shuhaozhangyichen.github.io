module

public import LinearPointwiseFull.AnalyticWitnessContradiction
public import LinearPointwiseFull.AnalyticWitnessLaws

@[expose] public section

/-!
# Elimination of every actual selected witness

At a globally extremal witness, the all-output case is ruled out by the
proved copy law, and a singleton initial case by its proved marginal law.
Every remaining case produces an actual admissible system and a witness
with unchanged support and one more output, contradicting extremality.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace LinearPointwiseFull.AnalyticWitnessElimination

open AnalyticWitness AnalyticWitnessLaws AnalyticWitnessDistal
  AnalyticWitnessContradiction SelectedAllOutputs SelectedCopyDensity

variable {X Z J C : Type}
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [Fintype J] [DecidableEq J] [Fintype C]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

theorem not_nonempty_witness
    (hπ : Measurable π) (R : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T R)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (a : J → ℤ) (ha : ∀ j, a j ≠ 0) (hinj : Function.Injective a)
    (c : C → ℝ) (hc : ∀ k, 1 ≤ c k)
    (E : ℕ → C × ℕ → Set X) (hE : ∀ n e, MeasurableSet (E n e))
    (hdisj : ∀ n, Pairwise (fun e e' => Disjoint (E n e) (E n e')))
    (hcover : ∀ n, ⋃ e, E n e = Set.univ)
    (L : ℕ → X → ℝ≥0) (hLm : ∀ n, Measurable (L n))
    (hlen : ∀ n e x, x ∈ E n e → (L n x : ℝ) = c e.1 * (2 : ℝ) ^ (e.2 + n)) :
    ¬ Nonempty (Witness (μ := μ) (π := π) (T := T) a L) := by
  classical
  intro hne
  obtain ⟨w, hmin, hmax⟩ := exists_extremal hne
  by_cases hall : ∀ j ∈ w.active, w.kind j = true
  · exact not_hasCenteredCorrelation_all_outputs w.system.geometry w.system.original_laws
      w.selected.mass w.selected.marginals
      (output_copy_law w hπ R hT hfactor hmix ha hinj c hc E hE hdisj hcover hLm hlen)
      w.active w.kind hall w.correlation
  push_neg at hall
  obtain ⟨b, hb, hbf⟩ := hall
  have hkind : w.kind b = false := by
    cases h : w.kind b with
    | false => rfl
    | true => exact (hbf h).elim
  have hLp : ∀ n x, L n x ≠ 0 := gridLength_ne_zero c hc E hcover L hlen
  have hLinf : ∀ x, Tendsto (fun n => L n x) atTop atTop :=
    gridLength_tendsto c hc E hcover L hlen
  have hLone : ∀ n x, (1 : ℝ≥0) ≤ L n x := by
    intro n x
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h2 := gridLength_lower c hc E hcover L hlen n x
    exact_mod_cast h1.trans h2
  by_cases hcard : 1 < w.active.card
  · have hnew := extension_original_laws w hπ R hT hfactor hmix ha hinj b hb hkind
      hmin hmax hLm hLp hLinf
    obtain ⟨v, hvs, hvo⟩ := exists_upgradedWitness_of_newSystem w ha b hb hkind hcard
      hmin hnew (extensionGeometry_parameter_distal w ha b) hLm hLone
      (fun n => (2 : ℝ) ^ n) (fun n => by positivity)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      (gridLength_lower c hc E hcover L hlen)
    have hv := hmax v hvs
    omega
  · have hpos : 0 < w.active.card := w.support_pos
    have hcardOne : w.active.card = 1 := by omega
    obtain ⟨b', hset⟩ := Finset.card_eq_one.mp hcardOne
    have hbb : b = b' := by simpa only [hset, Finset.mem_singleton] using hb
    subst b'
    have hcorr := w.correlation
    rw [hset] at hcorr
    exact not_hasCenteredCorrelation_single_initial w.system.geometry w.system.original_laws
      w.selected.mass w.selected.marginals b w.kind hkind
      (single_initial_law w hπ R hT hfactor hmix ha b) hcorr

end LinearPointwiseFull.AnalyticWitnessElimination

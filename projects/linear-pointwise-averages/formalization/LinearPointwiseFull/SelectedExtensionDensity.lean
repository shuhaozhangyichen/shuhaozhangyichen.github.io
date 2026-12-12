module

public import LinearPointwiseFull.SelectedExtensionGeometry
public import LinearPointwiseFull.OriginalSystemConsequences

@[expose] public section

/-!
# The actual density bound for the witness extension

The retained pairs use the original initial/output domination. Every added
pair uses the proved cross-slot domination for selected laws. Taking a finite
sum gives one finite constant for the entire new output list. No new
conditional product law or admissibility assertion is assumed here.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace LinearPointwiseFull.SelectedExtensionDensity

open AdmissibleGeometry SelectedExtensionFlow SelectedExtensionGeometry
  SelectedLaw SelectedMeasures FlowAverages

variable {X Z Y B ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}
  (G : Geometry μ π T Y B ι)
  {J : Type*} [Fintype J] (a : J → ℤ) (ha : ∀ j, a j ≠ 0) (b : J)
  (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
  (hmarg : ∀ j, MeasurePreserving (fun x : J → Y => x j) ρ G.mass)
  (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun j => (a j : ℝ)) t) ρ ρ)
  (active : Finset J) (useOutputs : J → Bool)

include hmarg in
/-- The retained old initial/output pair has exactly its old distribution. -/
theorem retained_pair_map (i : ι) :
    ρ.map (fun x => (G.spatial none (x b), G.spatial (some i) (x b))) =
      G.mass.map (fun y => (G.spatial none y, G.spatial (some i) y)) := by
  change ρ.map ((fun y => (G.spatial none y, G.spatial (some i) y)) ∘
    (fun x : J → Y => x b)) = _
  rw [← Measure.map_map ((G.spatial_measurable none).prodMk (G.spatial_measurable (some i)))
    (measurable_pi_apply b), (hmarg b).map_eq]

/-- The witness extension's uniform finite domination is a consequence of
old-system domination and actual selected-limit convergence. -/
theorem initial_output_density
    (hT : Ergodic T μ) (ha_inj : Function.Injective a)
    (hold : ∃ C : ℝ≥0, ∀ i,
      G.mass.map (fun y => (G.spatial none y, G.spatial (some i) y)) ≤
        (C : ℝ≥0∞) • μ.prod μ)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂G.mass, Tendsto (fun n => L n y) atTop atTop)
    (hslot : ∀ F : J → Y → ℝ, (∀ l, Measurable (F l)) →
      (∀ l y, ‖F l y‖ ≤ 1) →
      Tendsto (fun n => ∫ x, slotProduct F x
        ∂selectedMeasure volume G.mass (lengthWeight (L n))
          (flowSample G.flow.action (fun l => (a l : ℝ)))) atTop
        (𝓝 (∫ x, slotProduct F x ∂ρ))) :
    ∃ C : ℝ≥0, ∀ i : WitnessOutputIndex (ι := ι) active b useOutputs,
      let G' := geometry μ π T G a ha b ρ hmarg hinv (witnessSelection active b useOutputs)
      G'.mass.map (fun x => (G'.spatial none x, G'.spatial (some i) x)) ≤
        (C : ℝ≥0∞) • μ.prod μ := by
  classical
  obtain ⟨C, hC⟩ := hold
  let d : WitnessOutputIndex (ι := ι) active b useOutputs → ℝ≥0 := fun i =>
    match i with
    | Sum.inl _ => C
    | Sum.inr p => (G.integerSpeed p.val.2 * (a p.val.1 - a b)).natAbs
  refine ⟨∑ i, d i, ?_⟩
  intro i
  have hd : (d i : ℝ≥0∞) ≤ ((∑ k, d k : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast Finset.single_le_sum (fun k _ => (d k).coe_nonneg) (Finset.mem_univ i)
  have hbound : ρ.map (fun x => (G.spatial none (x b),
      G.spatial (witnessSelection active b useOutputs i).2
        (x (witnessSelection active b useOutputs i).1))) ≤
        (d i : ℝ≥0∞) • μ.prod μ := by
    cases i with
    | inl j =>
        change ρ.map (fun x => (G.spatial none (x b), G.spatial (some j) (x b))) ≤
          (C : ℝ≥0∞) • μ.prod μ
        rw [retained_pair_map G b ρ hmarg j]
        exact hC j
    | inr p =>
        change ρ.map (fun x => (G.spatial none (x b), G.spatial p.val.2 (x p.val.1))) ≤
          ((G.integerSpeed p.val.2 * (a p.val.1 - a b)).natAbs : ℝ≥0∞) • μ.prod μ
        apply OriginalSystemConsequences.selectedLaw_pair_le G hT a b p.val.1
          (fun h => p.property.2.1 (ha_inj h).symm) none p.val.2 L hLm hLp hLinf ρ hslot
  change ρ.map (fun x => (G.spatial none (x b),
      G.spatial (witnessSelection active b useOutputs i).2
        (x (witnessSelection active b useOutputs i).1))) ≤ _
  apply hbound.trans
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  gcongr

end LinearPointwiseFull.SelectedExtensionDensity

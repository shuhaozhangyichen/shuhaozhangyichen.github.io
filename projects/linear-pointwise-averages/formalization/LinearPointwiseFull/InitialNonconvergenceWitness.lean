module

public import LinearPointwiseFull.RelativeCenteredL2
public import LinearPointwiseFull.PhaseWitnessWeights

@[expose] public section

/-!
# The initial nonconvergence witness with all finite-stage inputs supplied

Failure of almost-everywhere convergence to zero for a relatively centered
original average produces actual measurable selected lengths, a fixed finite
dyadic grid, continuous phase weights, and a uniformly positive finite
selected integral on the genuine initial suspension. The off-event decay is
proved from the registered classical Kifer input and the actual relative
square. No selected-law limit or witness-upgrade conclusion is assumed.
-/

open MeasureTheory Filter
open scoped Topology BigOperators

namespace LinearPointwiseFull.InitialNonconvergenceWitness

open DistalModel SelectedExtension NonconvergenceWitness NonconvergenceGrid
  RelativeCenteredL2 PhaseWitnessWeights SuspensionWitness

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

/-- The finite-stage initial witness used by the selected-law construction.
The positive lower bound survives every further subsequence. -/
theorem exists_positive_initial_suspension_witness
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S) (hmix : RelativeWeaklyMixing μ π T)
    {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (hcenter : ∃ j, factorAverage μ π (r j) =ᵐ[μ.map π] 0)
    (hnot : ¬ (∀ᵐ x ∂μ, Tendsto (fun N => realMultipleAverage T a r N x)
      atTop (𝓝 (0 : ℝ)))) :
    ∃ (m : ℕ) (N : ℕ → X → ℕ) (σ : ℝ) (α β : C(UnitAddCircle, ℝ)) (η : ℝ),
      (σ = 1 ∨ σ = -1) ∧
      (∀ l, Measurable (N l)) ∧
      (∀ l x, 2 ^ m * 2 ^ l ≤ N l x) ∧
      (∀ l x, N l x ∈ dyadicGrid (2 ^ m)) ∧
      (∀ u, ‖α u‖ ≤ 1) ∧ (∀ u, ‖β u‖ ≤ 1) ∧ 0 < η ∧
      ∀ᶠ l in atTop, η ≤ σ * ∫ ux, (N l ux.2 : ℝ)⁻¹ *
        (∫ t in (0 : ℝ)..(N l ux.2 : ℝ), weightedProduct T a r α β (t, ux))
        ∂(volume : Measure UnitAddCircle).prod μ := by
  obtain ⟨σ, ε, W, m, N, hσ, hε, hW, hWp, hNm, hNlower, hNgrid, hNoff, hNpos⟩ :=
    exists_signed_realMultipleAverage_grid μ T a r hr hrb hnot
  obtain ⟨α, β, hαb, hβb, _, _, hαp, hβp, hsupport⟩ := exists_phase_weights a
  have hzero := centered_realMultipleAverage_dyadic_off_event_zero μ π hπ T S hT
    hfactor hmix hd a r ha ha0 hr hrb hcenter σ W m
  have hlow : ∀ l x, 2 ^ l ≤ N l x := by
    intro l x
    have hp : 1 ≤ (2 ^ m : ℕ) := Nat.one_le_pow m 2 (by decide)
    have hbase : 2 ^ l ≤ 2 ^ m * 2 ^ l := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ l) hp
    exact hbase.trans (hNlower l x)
  obtain ⟨η, hη, hfinite⟩ := eventually_weighted_selected_integral_positive μ T a r hr hrb
    σ hσ W hW hWp ε hε N hNm hlow (fun l => 2 ^ (m + l)) hNpos hNoff hzero
    α β α.continuous.measurable β.continuous.measurable hαb hβb hαp hβp hsupport
  exact ⟨m, N, σ, α, β, η, hσ, hNm, hNlower, hNgrid, hαb, hβb, hη, hfinite⟩

end LinearPointwiseFull.InitialNonconvergenceWitness

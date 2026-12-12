module

public import LinearPointwiseFull.InitialNonconvergenceWitness
public import LinearPointwiseFull.InitialSlopeSlots
public import LinearPointwiseFull.InitialCenteredCorrelation
public import LinearPointwiseFull.AnalyticWitness

@[expose] public section

/-!
# The genuine initial analytic witness

The initial suspension geometry and all original conditional laws are the
proved constructions. Its only remaining geometric input here is the exact
distality of its parameter time-one map. A positive initial finite-stage
integral is transferred to the actual selected law using uniform continuous
phase approximation, then the actual conditional centered expansion gives
a nonempty centered correlation. The slope set contains one and two and is
still globally injective.
-/

open MeasureTheory Filter
open scoped Topology BigOperators NNReal

namespace LinearPointwiseFull.InitialAnalyticWitness

open AdmissibleGeometry DistalModel SelectedExtension SelectedExtensionFlow
  SelectedMeasures SelectedMarginals SelectedBoundary SelectedTensor FlowAverages
  AnalyticWitness NonconvergenceWitness NonconvergenceGrid InitialNonconvergenceWitness
  SuspensionWitness ContinuousPhaseTests InitialSlopeSlots

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

/-- Pack the constructed suspension into an analytic system. The displayed
distal hypothesis is the actual time-one parameter map, not a selected-law
or correlation conclusion. -/
noncomputable def initialSystem
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hπ : Measurable π) (hsem : (π ∘ T) =ᵐ[μ] (S ∘ π))
    (hD : let G := InitialSuspension.geometry μ π T S hT hπ hsem;
      Distal (G.mass.map G.parameter)
        (G.parameter_flow.timeEquiv (G.timeStep : ℝ))
        (G.parameter_flow.preserving (G.timeStep : ℝ))) : System μ π T where
  Carrier := UnitAddCircle × X
  Parameter := UnitAddCircle × Z
  Outputs := Fin 0
  geometry := InitialSuspension.geometry μ π T S hT hπ hsem
  original_laws := InitialSuspension.originalLaws μ π T S hT hπ hsem
  parameter_distal := hD

noncomputable def selectedInitialMeasure (μ : Measure X) (T : X ≃ᵐ X)
    {d : ℕ} (a : Fin d → ℤ) (N : X → ℕ) : Measure (Slot a → UnitAddCircle × X) :=
  selectedMeasure volume ((volume : Measure UnitAddCircle).prod μ)
    (lengthWeight (fun ux : UnitAddCircle × X => (N ux.2 : ℝ≥0)))
    (flowSample (SuspensionFlow.action T) (fun j => (slope a j : ℝ)))

theorem selectedInitialMeasure_probability
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    {d : ℕ} (a : Fin d → ℤ) (N : X → ℕ) (hN : Measurable N) (hNp : ∀ x, N x ≠ 0) :
    IsProbabilityMeasure (selectedInitialMeasure μ T a N) := by
  apply lengthSelectedMeasure_isProbabilityMeasure
  · exact ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0))).comp hN).comp measurable_snd
  · intro ux
    exact_mod_cast hNp ux.2
  · exact measurable_flowSample _ (SuspensionFlow.action_jointly_measurable T) _

/-- The genuine finite selected-measure integral is exactly the previously
proved positive weighted suspension integral. -/
theorem integral_selectedInitialMeasure
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    {d : ℕ} (a : Fin d → ℤ) (ha : Function.Injective a)
    (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (N : X → ℕ) (hN : Measurable N) (hNp : ∀ x, N x ≠ 0)
    (α β : C(UnitAddCircle, ℝ)) (hα : ∀ u, ‖α u‖ ≤ 1) (hβ : ∀ u, ‖β u‖ ≤ 1) :
    (∫ z, weightedPhaseTest Prod.fst (fun j y => liftedInput a r j y.2)
      (phaseTest a α β) z ∂selectedInitialMeasure μ T a N) =
    ∫ ux, (N ux.2 : ℝ)⁻¹ *
      (∫ t in (0 : ℝ)..(N ux.2 : ℝ), weightedProduct T a r α β (t, ux))
      ∂(volume : Measure UnitAddCircle).prod μ := by
  let F := weightedPhaseTest Prod.fst (fun j (y : UnitAddCircle × X) => liftedInput a r j y.2)
    (phaseTest a α β)
  have hF : Measurable F := measurable_weightedPhaseTest _ measurable_fst _
    (fun j => (measurable_liftedInput a r hr j).comp measurable_snd) _
  have hFb : ∀ z, ‖F z‖ ≤ 1 := by
    intro z
    change ‖phaseTest a α β (fun j => (z j).1) *
      SelectedLaw.slotProduct (fun j (y : UnitAddCircle × X) => liftedInput a r j y.2) z‖ ≤ 1
    exact SharedObservation.norm_mul_le_one (norm_phaseTest_le_one a α β hα hβ _)
      (norm_slotProduct_le_one _ (fun j y => norm_liftedInput_le_one a r hrb j y.2) z)
  have hLm : Measurable (fun ux : UnitAddCircle × X => (N ux.2 : ℝ≥0)) :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0))).comp hN).comp measurable_snd
  have hLp : ∀ ux : UnitAddCircle × X, (N ux.2 : ℝ≥0) ≠ 0 := fun ux => by exact_mod_cast hNp ux.2
  change (∫ z, F z ∂selectedMeasure volume ((volume : Measure UnitAddCircle).prod μ)
    (lengthWeight (fun ux : UnitAddCircle × X => (N ux.2 : ℝ≥0)))
    (flowSample (SuspensionFlow.action T) (fun j => (slope a j : ℝ)))) = _
  rw [integral_selectedMeasure_symm volume _ _ (measurable_lengthWeight _ hLm)
    (lintegral_lengthWeight _ hLp) _
    (measurable_flowSample _ (SuspensionFlow.action_jointly_measurable T) _) F hF hFb]
  apply integral_congr_ae
  filter_upwards [] with ux
  rw [weightedTimeAverage_lengthWeight, timeAverage_eq_intervalIntegral]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  exact weightedPhaseTest_flowSample T a ha r α β t ux

/-- Failure of the centered original average gives an actual analytic
witness on a finite distinct nonzero slope set, with the precise fixed
grid selector needed by every subsequent extension. -/
theorem exists_initial_analytic_witness
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S) (hmix : RelativeWeaklyMixing μ π T)
    (hD : let G := InitialSuspension.geometry μ π T S hT.toMeasurePreserving hπ (Filter.Eventually.of_forall hfactor);
      Distal (G.mass.map G.parameter)
        (G.parameter_flow.timeEquiv (G.timeStep : ℝ))
        (G.parameter_flow.preserving (G.timeStep : ℝ)))
    {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (hcenter : ∃ j, factorAverage μ π (r j) =ᵐ[μ.map π] 0)
    (hnot : ¬ (∀ᵐ x ∂μ, Tendsto (fun N => realMultipleAverage T a r N x)
      atTop (𝓝 (0 : ℝ)))) :
    ∃ (m : ℕ) (N : ℕ → X → ℕ),
      (∀ l, Measurable (N l)) ∧ (∀ l x, 2 ^ m * 2 ^ l ≤ N l x) ∧
      (∀ l x, N l x ∈ dyadicGrid (2 ^ m)) ∧
      Nonempty (Witness (μ := μ) (π := π) (T := T) (slope a) (gridLength N)) := by
  obtain ⟨m, N, σ, α, β, η, hσ, hNm, hNl, hNg, hα, hβ, hη, hpositive⟩ :=
    exists_positive_initial_suspension_witness μ π hπ T S hT hfactor hmix
      hd a r ha ha0 hr hrb hcenter hnot
  let A : System μ π T := initialSystem μ π T S hT.toMeasurePreserving hπ
    (Filter.Eventually.of_forall hfactor) hD
  have hLlower := gridLength_lower (2 ^ m) (by positivity) N hNl
  have hNp (l : ℕ) (x : X) : N l x ≠ 0 := by
    have hp : 0 < (gridLength N l x : ℝ) := gridLength_positive (2 ^ m) (by positivity) N hNl l x
    change 0 < ((N l x : ℝ≥0) : ℝ) at hp
    exact_mod_cast hp.ne'
  obtain ⟨D⟩ := exists_selectedData A (slope a) (gridLength N) (measurable_gridLength N hNm)
    (fun l => (2 : ℝ) ^ l) (fun l => by positivity)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)) hLlower
  haveI : IsProbabilityMeasure D.mass := D.probability
  let ρ : Measure (Slot a → UnitAddCircle × X) := D.mass
  haveI : IsProbabilityMeasure ρ := D.probability
  let νs : ℕ → Measure (Slot a → UnitAddCircle × X) := fun l => selectedInitialMeasure μ T a (N l)
  haveI : ∀ l, IsProbabilityMeasure (νs l) := fun l =>
    selectedInitialMeasure_probability μ T a (N l) (hNm l) (hNp l)
  let R : Slot a → X → ℝ := liftedInput a r
  have hR : ∀ j, Measurable (R j) := measurable_liftedInput a r hr
  have hRb : ∀ j x, ‖R j x‖ ≤ 1 := norm_liftedInput_le_one a r hrb
  let F := weightedPhaseTest Prod.fst (fun j (y : UnitAddCircle × X) => R j y.2) (phaseTest a α β)
  have hlim : Tendsto (fun n => ∫ z, F z ∂νs (D.subsequence n)) atTop
      (𝓝 (∫ z, F z ∂ρ)) := by
    exact tendsto_weighted_continuousPhase (fun n => νs (D.subsequence n)) ρ
      D.limit _ measurable_fst _ (fun j => (hR j).comp measurable_snd)
      (fun j y => hRb j y.2) (phaseTest a α β)
  have hfinite (l : ℕ) : (∫ z, F z ∂νs l) =
      ∫ ux, (N l ux.2 : ℝ)⁻¹ *
        (∫ t in (0 : ℝ)..(N l ux.2 : ℝ), weightedProduct T a r α β (t, ux))
        ∂(volume : Measure UnitAddCircle).prod μ :=
    integral_selectedInitialMeasure μ T a ha r hr hrb (N l) (hNm l) (hNp l) α β hα hβ
  have hpos : ∀ᶠ l in atTop, η ≤ σ * ∫ z, F z ∂νs l := by
    simpa only [hfinite] using hpositive
  have hlimitpos : 0 < σ * ∫ z, F z ∂ρ :=
    hη.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds (hlim.const_mul σ)
      (D.strictMono.tendsto_atTop.eventually hpos))
  have hnonzero : (∫ z, F z ∂ρ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hlimitpos
    exact (lt_irrefl 0) hlimitpos
  let Φ : (Slot a → UnitAddCircle × Z) → ℝ :=
    fun b => phaseTest a α β (fun j => (b j).1)
  have hΦ : Measurable Φ := (phaseTest a α β).continuous.measurable.comp
    (measurable_pi_iff.mpr (fun j => measurable_fst.comp (measurable_pi_apply j)))
  have hΦb : ∀ b, ‖Φ b‖ ≤ 1 := fun b => norm_phaseTest_le_one a α β hα hβ _
  have hc : ∃ j, factorAverage μ π (R j) =ᵐ[μ.map π] 0 :=
    liftedInput_centered μ π a ha r hcenter
  obtain ⟨active, hactive⟩ := InitialCenteredCorrelation.exists_centered_support A.geometry hπ
    A.original_laws D.mass D.marginals R hR hRb hc Φ hΦ hΦb hnonzero
  exact ⟨m, N, hNm, hNl, hNg, ⟨⟨A, D, active, (fun _ => false), hactive⟩⟩⟩

end LinearPointwiseFull.InitialAnalyticWitness

module

public import LinearPointwiseFull.RelativeMixingBridge
public import LinearPointwiseFull.RelativeMixingComponentConsequences
public import LinearPointwiseFull.NonconvergenceIntegral

@[expose] public section

/-!
# Classical relative multiple L² decay on the actual original system

Kifer's published centered L² input is invoked only after relative-square
ergodicity is derived from the original ergodic system and the proved
relative-correlation descent machinery. The deterministic off-event integral
then tends to zero by L²-to-L¹ comparison, restriction, and scalar multiplication.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace LinearPointwiseFull.RelativeCenteredL2

open DistalModel ConditionalJoinings ConditionalBessel RelativeMixingBridge
  RelativeMixingComponentConsequences RelativeInvariantDescent RelativeSquareWeakMixing
  SelectedExtension NonconvergenceIntegral

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

omit [StandardBorelSpace X] [Nonempty X] in
theorem integerMeasurableEquiv_one (T : X ≃ᵐ X) : integerMeasurableEquiv T 1 = T := by
  ext x
  simp [coe_integerMeasurableEquiv, integerIterate]

/-- The original relative square really is ergodic; this is not an extra
hypothesis inserted into the selected-law argument. -/
theorem relativeSquare_ergodic
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S) (hmix : RelativeWeaklyMixing μ π T) :
    Ergodic (T.prodCongr T) (relativeJoining μ μ π π) := by
  haveI : IsProbabilityMeasure (relativeJoining μ μ π π) :=
    relativeJoining_isProbabilityMeasure μ μ π π hπ
  have hS : Ergodic S (μ.map π) :=
    (show MeasurePreserving π μ (μ.map π) from ⟨hπ, rfl⟩).ergodic_of_ergodic_semiconj
      hT S.measurable hfactor
  have hm := hasRelativeCorrelationDecay_of_relativeWeaklyMixing μ π hπ T S
    hT.toMeasurePreserving hfactor hmix 1 one_ne_zero
  have hpres := relativeSquare_power_measurePreserving μ π hπ T S
    hT.toMeasurePreserving hfactor 1
  have hsem := relativeSquare_power_factor_semiconj π T S hfactor 1
  have hdesc := squareInvariantDescent_relativeSquare μ π hπ T S
    hT.toMeasurePreserving hfactor 1 hm
  rw [integerMeasurableEquiv_one] at hpres hsem hdesc
  rw [integerMeasurableEquiv_one] at hsem
  apply ergodic_of_base_ergodic (relativeJoining μ μ π π) (fun xy : X × X => π xy.1)
    (hπ.comp measurable_fst) (T.prodCongr T) S hpres hsem hdesc
  simpa only [relativeJoining_map_factor μ μ π π hπ] using hS

/-- Published K2018 now applies to the genuine original average. -/
theorem centered_realMultipleAverage_L2
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S) (hmix : RelativeWeaklyMixing μ π T)
    {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (hcenter : ∃ j, factorAverage μ π (r j) =ᵐ[μ.map π] 0) :
    Tendsto (fun N => eLpNorm (realMultipleAverage T a r N) 2 μ) atTop (𝓝 0) :=
  Published.kifer_relative_weak_mixing_centered_linear_L2 μ π hπ T S
    hT.toMeasurePreserving hfactor (relativeSquare_ergodic μ π hπ T S hT hfactor hmix)
    d hd a r ha ha0 hr hrb hcenter

/-- L² decay implies decay of every restricted signed integral. The set is
fixed while the deterministic averaging length varies. -/
theorem centered_realMultipleAverage_setIntegral_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S) (hmix : RelativeWeaklyMixing μ π T)
    {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (hcenter : ∃ j, factorAverage μ π (r j) =ᵐ[μ.map π] 0)
    (σ : ℝ) (W : Set X) :
    Tendsto (fun N => ∫ x in W, σ * realMultipleAverage T a r N x ∂μ) atTop (𝓝 0) := by
  have hL2 := centered_realMultipleAverage_L2 μ π hπ T S hT hfactor hmix hd a r ha ha0 hr hrb hcenter
  have hL1 : Tendsto (fun N => eLpNorm (realMultipleAverage T a r N) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL2
      (fun _ => zero_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  have hi (N : ℕ) : Integrable (realMultipleAverage T a r N) μ :=
    Integrable.of_bound (measurable_realMultipleAverage T a r hr N).aestronglyMeasurable
      1 (ae_of_all μ (norm_realMultipleAverage_le_one T a r hrb N))
  have hset : Tendsto (fun N => ∫ x in W, realMultipleAverage T a r N x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_L1' (0 : X → ℝ) (Eventually.of_forall hi)
      (by simpa only [sub_zero] using hL1) W
    simpa using h
  simpa only [integral_const_mul, mul_zero] using hset.const_mul σ

/-- This supplies exactly the off-event hypothesis for the first-hit grid,
whose deterministic complement length is 2^(m+l). -/
theorem centered_realMultipleAverage_dyadic_off_event_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S) (hmix : RelativeWeaklyMixing μ π T)
    {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (hcenter : ∃ j, factorAverage μ π (r j) =ᵐ[μ.map π] 0)
    (σ : ℝ) (W : Set X) (m : ℕ) :
    Tendsto (fun l => ∫ x in Wᶜ, σ * realMultipleAverage T a r (2 ^ (m + l)) x ∂μ)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun l : ℕ => 2 ^ (m + l)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)).comp
      (by simpa only [Nat.add_comm] using (tendsto_add_atTop_nat m))
  exact (centered_realMultipleAverage_setIntegral_zero μ π hπ T S hT hfactor hmix
    hd a r ha ha0 hr hrb hcenter σ Wᶜ).comp hpow

end LinearPointwiseFull.RelativeCenteredL2

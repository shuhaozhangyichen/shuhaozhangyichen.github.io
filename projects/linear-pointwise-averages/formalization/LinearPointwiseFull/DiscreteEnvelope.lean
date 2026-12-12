module

public import LinearPointwiseFull.DiscreteCube

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace LinearPointwiseFull.DiscreteEnvelope

open DiscreteMaximal ConditionalRankTest RepeatedObservation SelectedExtension ConditionalJoinings

/-- The number of independently sampled rows in Section 6. -/
noncomputable def rowCount (m : ℕ) : ℕ := ⌈(1 + Real.log m) ^ 2⌉₊

theorem one_le_rowCount (m : ℕ) : 1 ≤ rowCount m := by
  apply Nat.one_le_ceil_iff.mpr
  have h := Real.log_natCast_nonneg m
  positivity

instance rowCount_neZero (m : ℕ) : NeZero (rowCount m) :=
  ⟨Nat.ne_of_gt (one_le_rowCount m)⟩

theorem rowCount_subpolynomial : SubpolynomialGrowth rowCount := by
  intro ε hε
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 hε).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsmall.bound (by norm_num : (0 : ℝ) < 1/5),
    hlog.eventually_ge_atTop 1] with m h hm
  simp only [Function.comp_apply, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h
  have hceil := Nat.ceil_lt_add_one (sq_nonneg (1 + Real.log (m : ℝ)))
  unfold rowCount
  nlinarith [sq_nonneg (Real.log (m : ℝ) - 1)]

theorem rowCount_growth (s : ℕ) : RankGrowth s rowCount :=
  rankGrowth_of_subpolynomial rowCount_subpolynomial s

variable {X Z Ω : Type*} [MeasurableSpace X] [MeasurableSpace Z] [Fintype Ω]
  [StandardBorelSpace X] [Nonempty X]

noncomputable def envelope (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (u : Ω → ℤ → X → ℝ) (m : ℕ) (z : Z) : ℝ :=
  ∑ ω, signMax (conditionalLaw μ π z) (u ω) m (Fin (rowCount m))

theorem envelope_nonneg (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (u : Ω → ℤ → X → ℝ) (m : ℕ) (z : Z) : 0 ≤ envelope μ π u m z :=
  Finset.sum_nonneg (fun ω _ => signMax_nonneg (conditionalLaw μ π z) (u ω) m (Fin (rowCount m)))

theorem pattern_le_envelope (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (u : Ω → ℤ → X → ℝ) (m : ℕ) (z : Z) (ω : Ω) :
    signMax (conditionalLaw μ π z) (u ω) m (Fin (rowCount m)) ≤ envelope μ π u m z := by
  unfold envelope
  exact Finset.single_le_sum
    (fun η _ => signMax_nonneg (conditionalLaw μ π z) (u η) m (Fin (rowCount m)))
    (Finset.mem_univ ω)

theorem measurable_envelope (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (_hπ : Measurable π) (u : Ω → ℤ → X → ℝ)
    (hu : ∀ ω n, Measurable (u ω n)) (_hub : ∀ ω n x, ‖u ω n x‖ ≤ 1) (m : ℕ) :
    Measurable (envelope μ π u m) := by
  exact Finset.measurable_sum _ (fun ω _ =>
    measurable_signMax (conditionalLaw μ π) (u ω) (hu ω) m (Fin (rowCount m)))

theorem integrable_pattern (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (u : ℤ → X → ℝ) (hu : ∀ n, Measurable (u n))
    (hub : ∀ n x, ‖u n x‖ ≤ 1) (m : ℕ) :
    Integrable (fun z => signMax (conditionalLaw μ π z) u m (Fin (rowCount m))) (μ.map π) := by
  refine Integrable.of_bound
    (measurable_signMax (conditionalLaw μ π) u hu m (Fin (rowCount m))).aestronglyMeasurable
    1 (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact abs_signMax_le_one (conditionalLaw μ π z) u hub m (Fin (rowCount m))

theorem integrable_envelope (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (_hπ : Measurable π) (u : Ω → ℤ → X → ℝ)
    (hu : ∀ ω n, Measurable (u ω n)) (hub : ∀ ω n x, ‖u ω n x‖ ≤ 1) (m : ℕ) :
    Integrable (envelope μ π u m) (μ.map π) := by
  exact integrable_finsetSum _ (fun ω _ =>
    integrable_pattern μ π (u ω) (hu ω) (hub ω) m)

theorem integral_envelope_eq (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (_hπ : Measurable π) (u : Ω → ℤ → X → ℝ)
    (hu : ∀ ω n, Measurable (u ω n)) (hub : ∀ ω n x, ‖u ω n x‖ ≤ 1) (m : ℕ) :
    (∫ z, envelope μ π u m z ∂μ.map π) =
      ∑ ω, ∫ z, signMax (conditionalLaw μ π z) (u ω) m (Fin (rowCount m)) ∂μ.map π := by
  exact integral_finsetSum _ (fun ω _ =>
    integrable_pattern μ π (u ω) (hu ω) (hub ω) m)

variable [StandardBorelSpace Z] [Nonempty Z]

/-- All finitely many fixed spatial offsets have a single integrably
vanishing envelope constructed from their own genuine fibre maxima. -/
theorem integral_system_envelope_tendsto_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    {J : Type*} [Fintype J] (sys : J → ObservationSystem μ π T)
    (p : Ω → J → ℤ) (hinj : Function.Injective (fun j => (sys j).slope))
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hcenter : ∃ i, factorAverage (sys i).mass (sys i).factor (g i)
      =ᵐ[(sys i).mass.map (sys i).factor] 0) :
    Tendsto (fun m => ∫ z,
      envelope μ π (fun ω => systemProduct μ π T sys (p ω) g) m z ∂μ.map π)
      atTop (𝓝 0) := by
  have hω (ω : Ω) := integral_signMax_tendsto_zero μ π T hπ S hT
    hfactor sys (p ω) hinj g hg hgb hcenter rowCount (rowCount_growth _)
  have hs := tendsto_finsetSum Finset.univ (fun ω _ => hω ω)
  simp only [Finset.sum_const_zero] at hs
  apply hs.congr
  intro m
  exact (integral_envelope_eq μ π hπ _
    (fun ω => measurable_systemProduct μ π T sys (p ω) g hg)
    (fun ω => norm_systemProduct_le_one μ π T sys (p ω) g hgb) m).symm

/-- The nonnegative integral version used by the actual selected sampling
estimate. Its finiteness follows from the uniform bound on each maximum. -/
theorem lintegral_system_envelope_tendsto_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    {J : Type*} [Fintype J] (sys : J → ObservationSystem μ π T)
    (p : Ω → J → ℤ) (hinj : Function.Injective (fun j => (sys j).slope))
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hcenter : ∃ i, factorAverage (sys i).mass (sys i).factor (g i)
      =ᵐ[(sys i).mass.map (sys i).factor] 0) :
    Tendsto (fun m => ∫⁻ z,
      ENNReal.ofReal (envelope μ π (fun ω => systemProduct μ π T sys (p ω) g) m z)
        ∂μ.map π) atTop (𝓝 0) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (integral_system_envelope_tendsto_zero μ π T hπ S hT hfactor sys p hinj g hg hgb hcenter)
  simp only [Function.comp_def, ENNReal.ofReal_zero] at h
  apply h.congr
  intro m
  exact ofReal_integral_eq_lintegral_ofReal
    (integrable_envelope μ π hπ _
      (fun ω => measurable_systemProduct μ π T sys (p ω) g hg)
      (fun ω => norm_systemProduct_le_one μ π T sys (p ω) g hgb) m)
    (ae_of_all _ (envelope_nonneg μ π _ m))

end LinearPointwiseFull.DiscreteEnvelope

module

public import LinearPointwiseFull.ConditionalClippingFamily

/-!
# Vanishing of actual conditional low-rank projections

The bounded rank-testing theorem is extended to genuine conditional L²
vectors by the constructed common-mask clipping family. Orthogonal projection
identities then give their global mean energy and global mean L¹ norm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology InnerProductSpace
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.ConditionalJoinings
open LinearPointwiseFull.ConditionalRankTest
open LinearPointwiseFull.ConditionalSpectralFamily
open LinearPointwiseFull.QuantitativeClipping
open LinearPointwiseFull.RealSpectralFamily
open LinearPointwiseFull.RankBessel
open LinearPointwiseFull.RepeatedObservation
open LinearPointwiseFull.SelectedExtension

namespace LinearPointwiseFull.LowRankProjection

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

noncomputable def finitePairingAverage (μ : Measure X)
    (v : (m : ℕ) → Fin m → X → ℝ) (u : ℤ → X → ℝ) (m : ℕ) : ℝ :=
  (∑ i : Fin m, ∫ x, v m i x * u (i : ℤ) x ∂μ) / (m : ℝ)

/-- The constructed bounded approximants satisfy the proved actual rank test. -/
theorem BoundedApproximation.pairingAverage_tendsto_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    {J : Type*} [Fintype J] (sys : J → ObservationSystem μ π T) (p : J → ℤ)
    (hinj : Function.Injective (fun j => (sys j).slope))
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hcenter : ∃ i, factorAverage (sys i).mass (sys i).factor (g i)
      =ᵐ[(sys i).mass.map (sys i).factor] 0)
    {v : (m : ℕ) → Fin m → X → ℝ} {δ : ℝ} (F : BoundedApproximation μ π v δ) :
    Tendsto (finitePairingAverage μ F.test (systemProduct μ π T sys p g)) atTop (𝓝 0) := by
  have h := repeated_observation_rank_test_bounded_tests μ π T hπ S hT hfactor sys p
    hinj g hg hgb hcenter (fun m => finiteExtend (F.test m))
    (fun m => measurable_finiteExtend (F.test m) (F.measurable m)) F.bound F.bound_pos
    (fun m => norm_finiteExtend_le (F.test m) F.bound F.bound_pos.le (F.bounded m)) F.budget
    (fun m => (F.rank_le m).mono fun z hz =>
      (finrank_finiteExtend_le (conditionalLaw μ π z) (F.test m) (F.measurable m)
        F.bound F.bound_pos.le (F.bounded m)).trans hz) F.growth
  apply h.congr
  intro m
  rw [sum_integerInterval_eq_sum_fin]
  unfold finitePairingAverage
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [finiteExtend_on]
  rfl

/-- Uniform L¹ approximation controls the actual averaged pairings with any
pointwise unit-bounded measurable input sequence. -/
theorem BoundedApproximation.pairingAverage_error_le
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    {v : (m : ℕ) → Fin m → X → ℝ} (hv : ∀ m i, Measurable (v m i))
    {δ : ℝ} (hδ : 0 < δ) (F : BoundedApproximation μ π v δ)
    (u : ℤ → X → ℝ) (hu : ∀ n, Measurable (u n))
    (hub : ∀ n x, ‖u n x‖ ≤ 1) (m : ℕ) :
    ‖finitePairingAverage μ v u m - finitePairingAverage μ F.test u m‖ ≤ 3 * δ := by
  have hpoint (i : Fin m) :
      ‖(∫ x, v m i x * u (i : ℤ) x ∂μ) -
        (∫ x, F.test m i x * u (i : ℤ) x ∂μ)‖ ≤ 3 * δ := by
    have htest : Integrable (F.test m i) μ :=
      Integrable.of_bound (F.measurable m i).aestronglyMeasurable F.bound
        (ae_of_all _ (F.bounded m i))
    have hvi : Integrable (v m i) μ := by
      convert (F.error_integrable m i).add htest using 1
      ext x
      exact (sub_add_cancel _ _).symm
    have htestu := htest.mul_bdd (hu (i : ℤ)).aestronglyMeasurable (ae_of_all _ (hub (i : ℤ)))
    have hviu := hvi.mul_bdd (hu (i : ℤ)).aestronglyMeasurable (ae_of_all _ (hub (i : ℤ)))
    have hdiff := (F.error_integrable m i).mul_bdd (hu (i : ℤ)).aestronglyMeasurable
      (ae_of_all _ (hub (i : ℤ)))
    have heq : (∫ x, v m i x * u (i : ℤ) x ∂μ) -
        (∫ x, F.test m i x * u (i : ℤ) x ∂μ) =
        ∫ x, (v m i x - F.test m i x) * u (i : ℤ) x ∂μ := by
      rw [← integral_sub hviu htestu]
      congr 1
      ext x
      ring
    rw [heq]
    calc
      _ ≤ ∫ x, ‖(v m i x - F.test m i x) * u (i : ℤ) x‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, |v m i x - F.test m i x| ∂μ := by
        apply integral_mono_ae hdiff.norm (F.error_integrable m i).abs
        apply ae_of_all
        intro x
        change ‖(v m i x - F.test m i x) * u (i : ℤ) x‖ ≤ |v m i x - F.test m i x|
        rw [norm_mul, ← Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hub (i : ℤ) x) (norm_nonneg _)).trans_eq (mul_one _)
      _ ≤ _ := F.error_le m i
  by_cases hm : m = 0
  · subst m
    simp only [finitePairingAverage, Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero,
      zero_div, sub_self, norm_zero]
    positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  unfold finitePairingAverage
  rw [← sub_div, norm_div, Real.norm_of_nonneg hm'.le]
  apply (div_le_iff₀ hm').mpr
  calc
    _ = ‖∑ i : Fin m, ((∫ x, v m i x * u (i : ℤ) x ∂μ) -
        (∫ x, F.test m i x * u (i : ℤ) x ∂μ))‖ := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin m, ‖(∫ x, v m i x * u (i : ℤ) x ∂μ) -
        (∫ x, F.test m i x * u (i : ℤ) x ∂μ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin m, (3 * δ) := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = _ := by simp [mul_comm]

/-- Uniformly small errors against convergent approximants imply convergence. -/
theorem tendsto_zero_of_uniform_approximation (a : ℕ → ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ b : ℕ → ℝ,
      Tendsto b atTop (𝓝 0) ∧ ∀ m, ‖a m - b m‖ ≤ 3 * δ) :
    Tendsto a atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b, hb, herr⟩ := h (ε / 8) (by positivity)
  have hsmall : ∀ᶠ m in atTop, ‖b m‖ < ε / 2 :=
    (tendsto_order.mp (tendsto_norm_zero.comp hb)).2 _ (by positivity)
  filter_upwards [hsmall] with m hm
  rw [dist_zero_right]
  have htri : ‖a m‖ ≤ ‖a m - b m‖ + ‖b m‖ := by
    calc
      ‖a m‖ = ‖(a m - b m) + b m‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith [herr m]

/-- The repeated-observation test against actual conditional L² unit vectors
with the manuscript's logarithmic rank budget. Clipping is proved above. -/
theorem conditionalL2_pairing_tendsto_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    {J : Type*} [Fintype J] (sys : J → ObservationSystem μ π T) (p : J → ℤ)
    (hinj : Function.Injective (fun j => (sys j).slope))
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hcenter : ∃ i, factorAverage (sys i).mass (sys i).factor (g i)
      =ᵐ[(sys i).mass.map (sys i).factor] 0)
    (v : (m : ℕ) → Fin m → X → ℝ) (hv : ∀ m i, Measurable (v m i))
    (hcontrol : ∀ m, ConditionalFiniteControl μ π (v m) (rankBudget m)) :
    Tendsto (finitePairingAverage μ v (systemProduct μ π T sys p g)) atTop (𝓝 0) := by
  apply tendsto_zero_of_uniform_approximation
  intro δ hδ
  obtain ⟨F⟩ := exists_bounded_approximation μ π hπ v hv hcontrol δ hδ
  exact ⟨finitePairingAverage μ F.test (systemProduct μ π T sys p g),
    F.pairingAverage_tendsto_zero μ π T hπ S hT hfactor sys p hinj g hg hgb hcenter,
    F.pairingAverage_error_le μ π hv hδ _
      (measurable_systemProduct μ π T sys p g hg) (norm_systemProduct_le_one μ π T sys p g hgb)⟩


/-- The actual measurable representatives of the spectral projection at the
threshold m/r_m, with the manuscript's rank budget r_m. -/
noncomputable def spectralFamily
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (u : ℤ → X → ℝ)
    (m : ℕ) : Fin m → X → ℝ :=
  conditionalSpectralRepresentative μ π (fun i : Fin m => u (i : ℤ))
    ((m : ℝ) / rankBudget m)

theorem measurable_spectralFamily
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (u : ℤ → X → ℝ) (hu : ∀ n, Measurable (u n)) (hub : ∀ n x, ‖u n x‖ ≤ 1)
    (m : ℕ) (i : Fin m) : Measurable (spectralFamily μ π u m i) :=
  measurable_conditionalSpectralRepresentative μ π hπ (fun i : Fin m => u (i : ℤ))
    (fun i => hu (i : ℤ)) (fun i => hub (i : ℤ)) _ i

/-- Actual spectral projections have unit fibre norms and the required
finite-dimensional rank; both properties are deduced from the Hilbert projection. -/
theorem spectralFamily_conditionalControl
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (u : ℤ → X → ℝ) (hu : ∀ n, Measurable (u n)) (hub : ∀ n x, ‖u n x‖ ≤ 1)
    (m : ℕ) : ConditionalFiniteControl μ π (spectralFamily μ π u m) (rankBudget m) := by
  classical
  have ha := eventually_all.mpr (fun i : Fin m =>
    conditionalSpectralRepresentative_toLp μ π hπ _ (fun i : Fin m => hu (i : ℤ))
      (fun i => hub (i : ℤ)) ((m : ℝ) / rankBudget m) i)
  filter_upwards [ha] with z hz
  let hm (i : Fin m) := (hz i).choose
  have heq (i : Fin m) := (hz i).choose_spec
  refine ⟨hm, ?_, ?_⟩
  · intro i
    change ‖(hm i).toLp (conditionalSpectralRepresentative μ π (fun i : Fin m => u (i : ℤ))
      ((m : ℝ) / rankBudget m) i)‖ ≤ 1
    rw [heq i]
    exact (norm_spectralPart_le _ _ i).trans (norm_kernelVector_le_one _ _ _ _ z i)
  · have heqfun : (fun i => (hm i).toLp (spectralFamily μ π u m i)) =
        spectralPart ((m : ℝ) / rankBudget m)
          (kernelVector (conditionalLaw μ π) (fun i : Fin m => u (i : ℤ))
            (fun i => hu (i : ℤ)) (fun i => hub (i : ℤ)) z) := funext heq
    rw [heqfun]
    by_cases hm0 : m = 0
    · subst m
      exact (finrank_range_le_card (R := ℝ) _).trans (by simp)
    · exact finrank_span_spectralPart_le (Nat.pos_of_ne_zero hm0) (one_le_rankBudget m)
        _ (norm_kernelVector_le_one _ _ _ _ z)

/-- The constructed spectral representatives belong to global L². -/
theorem memLp_spectralFamily
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (u : ℤ → X → ℝ) (hu : ∀ n, Measurable (u n)) (hub : ∀ n x, ‖u n x‖ ≤ 1)
    (m : ℕ) (i : Fin m) : MemLp (spectralFamily μ π u m i) 2 μ := by
  apply memLp_of_fibre_unit_bound μ π hπ _ (measurable_spectralFamily μ π hπ u hu hub m i)
  filter_upwards [spectralFamily_conditionalControl μ π hπ u hu hub m] with z hz
  exact ⟨hz.choose i, hz.choose_spec.1 i⟩

/-- The fibre orthogonal-projection identity, integrated over the actual base
measure, is the global equality between the test pairing and projection energy. -/
theorem spectralFamily_pairing_eq_energy
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (u : ℤ → X → ℝ) (hu : ∀ n, Measurable (u n)) (hub : ∀ n x, ‖u n x‖ ≤ 1)
    (m : ℕ) (i : Fin m) :
    (∫ x, spectralFamily μ π u m i x * u (i : ℤ) x ∂μ) =
      ∫ x, (spectralFamily μ π u m i x) ^ 2 ∂μ := by
  let κ := conditionalLaw μ π
  let v := spectralFamily μ π u m i
  have hv := memLp_spectralFamily μ π hπ u hu hub m i
  have hprod : Integrable (fun x => v x * u (i : ℤ) x) μ :=
    (hv.integrable (by norm_num)).mul_bdd (hu (i : ℤ)).aestronglyMeasurable
      (ae_of_all _ (hub (i : ℤ)))
  have hsq : Integrable (fun x => v x ^ 2) μ := hv.integrable_sq
  have hk : κ ∘ₘ μ.map π = μ := conditionalLaw_comp μ π hπ
  have hprodC : Integrable (fun x => v x * u (i : ℤ) x) (κ ∘ₘ μ.map π) := by
    simpa only [hk] using hprod
  have hsqC : Integrable (fun x => v x ^ 2) (κ ∘ₘ μ.map π) := by
    simpa only [hk] using hsq
  have hid : ∀ᵐ z ∂μ.map π,
      (∫ x, v x * u (i : ℤ) x ∂κ z) = ∫ x, v x ^ 2 ∂κ z := by
    filter_upwards [conditionalSpectralRepresentative_toLp μ π hπ _
      (fun i : Fin m => hu (i : ℤ)) (fun i => hub (i : ℤ)) ((m : ℝ) / rankBudget m) i]
      with z hz
    obtain ⟨hm, heq⟩ := hz
    have hui := memLp_kernel_input κ (fun i : Fin m => u (i : ℤ))
      (fun i => hu (i : ℤ)) (fun i => hub (i : ℤ)) z i
    calc
      _ = ⟪hm.toLp v, hui.toLp (u (i : ℤ))⟫_ℝ := (inner_toLp_eq_integral hm hui).symm
      _ = ‖hm.toLp v‖ ^ 2 := by
        dsimp only [v, spectralFamily]
        rw [heq]
        exact inner_spectralPart_original _ _ i
      _ = _ := norm_toLp_sq hm
  calc
    _ = ∫ z, ∫ x, v x * u (i : ℤ) x ∂κ z ∂μ.map π := by
      simpa only [hk, kernelAverage] using integral_comp_kernel (μ.map π) κ hprodC
    _ = ∫ z, ∫ x, v x ^ 2 ∂κ z ∂μ.map π := integral_congr_ae hid
    _ = _ := by
      simpa only [hk, kernelAverage] using (integral_comp_kernel (μ.map π) κ hsqC).symm

noncomputable def meanSquare (μ : Measure X)
    (v : (m : ℕ) → Fin m → X → ℝ) (m : ℕ) : ℝ :=
  (∑ i : Fin m, ∫ x, (v m i x) ^ 2 ∂μ) / (m : ℝ)

noncomputable def meanL1 (μ : Measure X)
    (v : (m : ℕ) → Fin m → X → ℝ) (m : ℕ) : ℝ :=
  (∑ i : Fin m, ∫ x, |v m i x| ∂μ) / (m : ℝ)

/-- Global mean energy of the actual conditional spectral projection vanishes. -/
theorem spectral_meanSquare_tendsto_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    {J : Type*} [Fintype J] (sys : J → ObservationSystem μ π T) (p : J → ℤ)
    (hinj : Function.Injective (fun j => (sys j).slope))
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hcenter : ∃ i, factorAverage (sys i).mass (sys i).factor (g i)
      =ᵐ[(sys i).mass.map (sys i).factor] 0) :
    Tendsto (meanSquare μ (spectralFamily μ π (systemProduct μ π T sys p g))) atTop (𝓝 0) := by
  let u := systemProduct μ π T sys p g
  have hu := measurable_systemProduct μ π T sys p g hg
  have hub := norm_systemProduct_le_one μ π T sys p g hgb
  have h := conditionalL2_pairing_tendsto_zero μ π T hπ S hT hfactor sys p hinj g hg hgb
    hcenter (spectralFamily μ π u) (measurable_spectralFamily μ π hπ u hu hub)
    (spectralFamily_conditionalControl μ π hπ u hu hub)
  apply h.congr
  intro m
  unfold finitePairingAverage meanSquare
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact spectralFamily_pairing_eq_energy μ π hπ u hu hub m i


/-- Cauchy–Schwarz in the actual probability space and in the finite index
space turns mean squared L² energy into mean L¹ control. -/
theorem meanL1_sq_le_meanSquare
    (μ : Measure X) [IsProbabilityMeasure μ]
    (v : (m : ℕ) → Fin m → X → ℝ) (hmem : ∀ m i, MemLp (v m i) 2 μ) (m : ℕ) :
    (meanL1 μ v m) ^ 2 ≤ meanSquare μ v m := by
  have hpoint (i : Fin m) : (∫ x, |v m i x| ∂μ) ^ 2 ≤ ∫ x, v m i x ^ 2 ∂μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using sq_integral_le_integral_sq μ (hmem m i).norm
  have hcs : (∑ i : Fin m, ∫ x, |v m i x| ∂μ) ^ 2 ≤
      (m : ℝ) * ∑ i : Fin m, ∫ x, v m i x ^ 2 ∂μ := by
    calc
      _ = (∑ i : Fin m, (∫ x, |v m i x| ∂μ) * 1) ^ 2 := by simp only [mul_one]
      _ ≤ (∑ i : Fin m, (∫ x, |v m i x| ∂μ) ^ 2) * ∑ _i : Fin m, (1 : ℝ) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ (∑ i : Fin m, ∫ x, v m i x ^ 2 ∂μ) * (m : ℝ) := by
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun i _ => hpoint i)) (Nat.cast_nonneg m)
      _ = _ := mul_comm _ _
  by_cases hm : m = 0
  · subst m
    simp [meanL1, meanSquare]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  unfold meanL1 meanSquare
  rw [div_pow]
  calc
    _ ≤ ((m : ℝ) * ∑ i : Fin m, ∫ x, v m i x ^ 2 ∂μ) / (m : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ = _ := by field_simp

/-- The square bound gives convergence of the actual global mean L¹ norm. -/
theorem meanL1_tendsto_zero_of_meanSquare
    (μ : Measure X) [IsProbabilityMeasure μ]
    (v : (m : ℕ) → Fin m → X → ℝ) (hmem : ∀ m i, MemLp (v m i) 2 μ)
    (h : Tendsto (meanSquare μ v) atTop (𝓝 0)) :
    Tendsto (meanL1 μ v) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall : ∀ᶠ m in atTop, meanSquare μ v m < ε ^ 2 :=
    (tendsto_order.mp h).2 _ (by positivity)
  filter_upwards [hsmall] with m hm
  rw [Real.dist_eq, sub_zero]
  have hsq := (meanL1_sq_le_meanSquare μ v hmem m).trans_lt hm
  nlinarith [sq_abs (meanL1 μ v m), abs_nonneg (meanL1 μ v m)]

/-- The global mean L¹ norm of the actual conditional spectral projection
vanishes. This is the form used in the selected-event estimate. -/
theorem spectral_meanL1_tendsto_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    {J : Type*} [Fintype J] (sys : J → ObservationSystem μ π T) (p : J → ℤ)
    (hinj : Function.Injective (fun j => (sys j).slope))
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hcenter : ∃ i, factorAverage (sys i).mass (sys i).factor (g i)
      =ᵐ[(sys i).mass.map (sys i).factor] 0) :
    Tendsto (meanL1 μ (spectralFamily μ π (systemProduct μ π T sys p g))) atTop (𝓝 0) :=
  meanL1_tendsto_zero_of_meanSquare μ _
    (memLp_spectralFamily μ π hπ _ (measurable_systemProduct μ π T sys p g hg)
      (norm_systemProduct_le_one μ π T sys p g hgb))
    (spectral_meanSquare_tendsto_zero μ π T hπ S hT hfactor sys p hinj g hg hgb hcenter)

/-- Conditional mean L¹ size of the finite representative family. -/
noncomputable def conditionalMeanL1 (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (v : (m : ℕ) → Fin m → X → ℝ) (m : ℕ) (z : Z) : ℝ :=
  (∑ i : Fin m, ∫ x, |v m i x| ∂conditionalLaw μ π z) / (m : ℝ)

theorem conditionalMeanL1_nonneg
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (v : (m : ℕ) → Fin m → X → ℝ) (m : ℕ) (z : Z) :
    0 ≤ conditionalMeanL1 μ π v m z :=
  div_nonneg (Finset.sum_nonneg (fun i _ => integral_nonneg (fun x => abs_nonneg _)))
    (Nat.cast_nonneg m)

theorem measurable_conditionalMeanL1
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (v : (m : ℕ) → Fin m → X → ℝ) (hv : ∀ m i, Measurable (v m i)) (m : ℕ) :
    Measurable (conditionalMeanL1 μ π v m) := by
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i hi
  have h : Measurable (fun z => ∫ x, ‖v m i x‖ ∂conditionalLaw μ π z) :=
    (hv m i).norm.stronglyMeasurable.integral_kernel.measurable
  simpa only [Real.norm_eq_abs] using h

/-- Reconstruction identifies the base integral of conditional mean L¹ size
with its actual global mean L¹ size. Integrability is proved at the same time. -/
theorem integral_conditionalMeanL1_eq_meanL1
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (v : (m : ℕ) → Fin m → X → ℝ) (hmem : ∀ m i, MemLp (v m i) 2 μ) (m : ℕ) :
    Integrable (conditionalMeanL1 μ π v m) (μ.map π) ∧
      (∫ z, conditionalMeanL1 μ π v m z ∂μ.map π) = meanL1 μ v m := by
  let κ := conditionalLaw μ π
  have hk : κ ∘ₘ μ.map π = μ := conditionalLaw_comp μ π hπ
  have hi (i : Fin m) : Integrable (v m i) (κ ∘ₘ μ.map π) := by
    simpa only [hk] using (hmem m i).integrable (by norm_num)
  have hbase (i : Fin m) : Integrable (fun z => ∫ x, |v m i x| ∂κ z) (μ.map π) := by
    simpa only [Real.norm_eq_abs] using Measure.integrable_integral_norm_of_integrable_comp (hi i)
  refine ⟨(integrable_finsetSum _ (fun i _ => hbase i)).div_const _, ?_⟩
  unfold conditionalMeanL1 meanL1
  rw [integral_div, integral_finsetSum _ (fun i _ => hbase i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi'
  simpa only [hk, kernelAverage] using (integral_comp_kernel (μ.map π) κ (hi i).abs).symm

/-- Exactly the measurable base-field size required by selected averaging:
its integral tends to zero for the actual spectral representatives. -/
theorem integral_conditionalSpectralMeanL1_tendsto_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    {J : Type*} [Fintype J] (sys : J → ObservationSystem μ π T) (p : J → ℤ)
    (hinj : Function.Injective (fun j => (sys j).slope))
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hcenter : ∃ i, factorAverage (sys i).mass (sys i).factor (g i)
      =ᵐ[(sys i).mass.map (sys i).factor] 0) :
    Tendsto (fun m => ∫ z, conditionalMeanL1 μ π
      (spectralFamily μ π (systemProduct μ π T sys p g)) m z ∂μ.map π) atTop (𝓝 0) := by
  have h := spectral_meanL1_tendsto_zero μ π T hπ S hT hfactor sys p hinj g hg hgb hcenter
  apply h.congr
  intro m
  exact (integral_conditionalMeanL1_eq_meanL1 μ π hπ _
    (memLp_spectralFamily μ π hπ _ (measurable_systemProduct μ π T sys p g hg)
      (norm_systemProduct_le_one μ π T sys p g hgb)) m).2.symm

end LinearPointwiseFull.LowRankProjection

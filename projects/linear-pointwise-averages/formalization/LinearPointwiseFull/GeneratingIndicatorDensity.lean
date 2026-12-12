module

public import LinearPointwiseFull.InvariantDescentDensity
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

namespace LinearPointwiseFull.GeneratingIndicatorDensity

open FlowMean InvariantDescentDensity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem ae_eq_zero_of_generating_set_integrals
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ρ : Measure Ω) (C : Set (Set Ω)) (hgen : mΩ = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) (huniv : univ ∈ C)
    {f : Ω → E} (hf : Integrable f ρ)
    (hzero : ∀ s ∈ C, (∫ x in s, f x ∂ρ) = 0) : f =ᵐ[ρ] 0 := by
  have hm : ρ.withDensityᵥ f = 0 := by
    apply VectorMeasure.ext_of_generateFrom C _ hgen hpi
    · rw [withDensityᵥ_apply hf MeasurableSet.univ, VectorMeasure.zero_apply]
      exact hzero univ huniv
    · intro s hs
      have hsm : MeasurableSet s := by
        rw [hgen]
        exact MeasurableSpace.measurableSet_generateFrom hs
      rw [withDensityᵥ_apply hf hsm, VectorMeasure.zero_apply]
      exact hzero s hs
  apply hf.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _)
  simpa only [withDensityᵥ_zero] using hm

theorem lp_eq_zero_of_inner_generators
    (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (C : Set (Set Ω)) (hgen : mΩ = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) (huniv : univ ∈ C)
    (hCm : ∀ s ∈ C, MeasurableSet s) (F : Lp ℝ 2 ρ)
    (hzero : ∀ s (hs : s ∈ C),
      ⟪indicatorConstLp 2 (hCm s hs) (measure_ne_top ρ _) (1 : ℝ), F⟫_ℝ = 0) : F = 0 := by
  have hz : (F : Ω → ℝ) =ᵐ[ρ] 0 := by
    apply ae_eq_zero_of_generating_set_integrals ρ C hgen hpi huniv
      ((Lp.memLp F).integrable one_le_two)
    intro s hs
    have h := hzero s hs
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner] at h
    simpa only [real_inner_comm (1 : ℝ), real_inner_self_eq_norm_sq,
      RCLike.inner_apply, map_one, mul_one] using h
  exact Lp.ext (hz.trans (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := ρ)).symm)

theorem base_measurable_of_centered_generators_condExp_zero
    (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (C : Set (Set Ω)) (hgen : mΩ = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) (huniv : univ ∈ C) (hCm : ∀ s ∈ C, MeasurableSet s)
    (B I : MeasurableSpace Ω) (hB : B ≤ mΩ) (hI : I ≤ mΩ)
    (hzero : ∀ s (hs : s ∈ C),
      let v : Lp ℝ 2 ρ := indicatorConstLp 2 (hCm s hs) (measure_ne_top ρ _) 1
      condExpL2 ℝ ℝ (μ := ρ) hI
        (v - (condExpL2 ℝ ℝ (μ := ρ) hB v : Lp ℝ 2 ρ)) = 0)
    (F : Lp ℝ 2 ρ) (hFinv : (condExpL2 ℝ ℝ (μ := ρ) hI F : Lp ℝ 2 ρ) = F) :
    AEStronglyMeasurable[B] F ρ := by
  have hzeroF : F - (condExpL2 ℝ ℝ hB F : Lp ℝ 2 ρ) = 0 := by
    apply lp_eq_zero_of_inner_generators (mΩ := mΩ) ρ C hgen hpi huniv hCm
    intro s hs
    let v : Lp ℝ 2 ρ := indicatorConstLp 2 (hCm s hs) (measure_ne_top ρ _) 1
    have hi := inner_condExpL2_left_eq_right (E := ℝ) (𝕜 := ℝ) hI
      (f := v - (condExpL2 ℝ ℝ hB v : Lp ℝ 2 ρ)) (g := F)
    rw [hzero s hs, hFinv] at hi
    have hb := inner_condExpL2_left_eq_right (E := ℝ) (𝕜 := ℝ) hB (f := v) (g := F)
    change ⟪v, F - (condExpL2 ℝ ℝ hB F : Lp ℝ 2 ρ)⟫_ℝ = 0
    rw [inner_sub_right, ← hb, ← inner_sub_left]
    simpa using hi.symm
  have heq : F = (condExpL2 ℝ ℝ hB F : Lp ℝ 2 ρ) := sub_eq_zero.mp hzeroF
  rw [heq]
  exact aestronglyMeasurable_condExpL2 hB F

theorem invariant_factor_of_centered_generators_condExp_zero
    {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (C : Set (Set Ω)) (hgen : mΩ = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) (huniv : univ ∈ C) (hCm : ∀ s ∈ C, MeasurableSet s)
    (P : Ω → Z) (hP : Measurable P) (R : Ω → Ω)
    (hzero : ∀ s (hs : s ∈ C),
      let v : Lp ℝ 2 ρ := indicatorConstLp 2 (hCm s hs) (measure_ne_top ρ _) 1
      condExpL2 ℝ ℝ (μ := ρ) (invariantSigma_le R ρ)
        (v - (condExpL2 ℝ ℝ (μ := ρ) hP.comap_le v : Lp ℝ 2 ρ)) = 0)
    (F : Ω → ℂ) (hF : StronglyMeasurable F) (hinv : F ∘ R =ᵐ[ρ] F) :
    ∃ h : Z → ℂ, StronglyMeasurable h ∧ F =ᵐ[ρ] h ∘ P := by
  apply complex_factor_of_l2_invariants ρ P R ?_ F hF hinv
  intro f hfm hf2 hfi
  have hfmI : StronglyMeasurable[invariantSigma R ρ] f :=
    (measurable_invariantSigma R ρ f hfm.measurable hfi).stronglyMeasurable
  have hfix : (condExpL2 ℝ ℝ (invariantSigma_le R ρ) (hf2.toLp f) : Lp ℝ 2 ρ) =
      hf2.toLp f := by
    apply Lp.ext
    exact (hf2.condExpL2_ae_eq_condExp (invariantSigma_le R ρ)).trans
      ((condExp_of_stronglyMeasurable (invariantSigma_le R ρ) hfmI
        (hf2.integrable one_le_two)).eventuallyEq.trans hf2.coeFn_toLp.symm)
  exact (base_measurable_of_centered_generators_condExp_zero ρ C hgen hpi huniv hCm
    _ _ hP.comap_le (invariantSigma_le R ρ) hzero (hf2.toLp f) hfix).congr hf2.coeFn_toLp

end LinearPointwiseFull.GeneratingIndicatorDensity

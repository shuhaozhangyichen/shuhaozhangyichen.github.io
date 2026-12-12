module

public import LinearPointwiseFull.ExternalPublished
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The L2 second slot needed in the spectral square

The registered Host--Assani theorem has a bounded second slot.  This file
derives the required L2 version by explicit truncation.  Pairwise independence
of the first two coordinates supplies an integrable dominating function.
The singular spectral and Kronecker-orthogonality hypotheses are unchanged.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace LinearPointwiseFull.HostJoining

variable {X₁ X₂ X₃ : Type*}
  [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
  [StandardBorelSpace X₁] [StandardBorelSpace X₂] [StandardBorelSpace X₃]

theorem host_singular_joining_L2_second
    (μ₁ : Measure X₁) (μ₂ : Measure X₂) (μ₃ : Measure X₃)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    (T₁ : X₁ ≃ᵐ X₁) (T₂ : X₂ ≃ᵐ X₂) (T₃ : X₃ ≃ᵐ X₃)
    (hT₁ : Ergodic T₁ μ₁) (hT₂ : Ergodic T₂ μ₂) (hT₃ : Ergodic T₃ μ₃)
    (ω : Measure (X₁ × X₂ × X₃)) [IsProbabilityMeasure ω]
    (hω : MeasurePreserving (fun v : X₁ × X₂ × X₃ =>
      (T₁ v.1, T₂ v.2.1, T₃ v.2.2)) ω ω)
    (h₁₂ : ω.map (fun v : X₁ × X₂ × X₃ => (v.1, v.2.1)) = μ₁.prod μ₂)
    (h₁₃ : ω.map (fun v : X₁ × X₂ × X₃ => (v.1, v.2.2)) = μ₁.prod μ₃)
    (h₂₃ : ω.map (fun v : X₁ × X₂ × X₃ => (v.2.1, v.2.2)) = μ₂.prod μ₃)
    (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ) (f₃ : X₃ → ℂ)
    (hf₁sm : StronglyMeasurable f₁) (hf₂sm : StronglyMeasurable f₂)
    (hf₃sm : StronglyMeasurable f₃)
    (hf₁ : MemLp f₁ 2 μ₁) (hf₂ : MemLp f₂ 2 μ₂)
    (C : ℝ) (hbound : ∀ x, ‖f₃ x‖ ≤ C)
    (hs : SingularSpectralVector μ₁ T₁ f₁)
    (hk : OrthogonalToEigenfunctions μ₁ T₁ f₁) :
    (∫ v, f₁ v.1 * f₂ v.2.1 * f₃ v.2.2 ∂ω) = 0 := by
  classical
  let cutoff : ℕ → X₂ → ℂ :=
    fun n => {x | ‖f₂ x‖ ≤ (n : ℝ)}.indicator f₂
  have hcut_sm (n : ℕ) : StronglyMeasurable (cutoff n) :=
    hf₂sm.indicator (measurableSet_le hf₂sm.norm.measurable measurable_const)
  have hcut_norm (n : ℕ) (x : X₂) : ‖cutoff n x‖ ≤ ‖f₂ x‖ :=
    norm_indicator_le_norm_self f₂ x
  have hcut_top (n : ℕ) : MemLp (cutoff n) ⊤ μ₂ := by
    apply memLp_top_of_bound (hcut_sm n).aestronglyMeasurable (n : ℝ)
    apply ae_of_all
    intro x
    by_cases hx : ‖f₂ x‖ ≤ (n : ℝ)
    · simpa only [cutoff,
        Set.indicator_of_mem (s := {x | ‖f₂ x‖ ≤ (n : ℝ)}) hx f₂] using hx
    · simp only [cutoff,
        Set.indicator_of_notMem (s := {x | ‖f₂ x‖ ≤ (n : ℝ)}) hx f₂, norm_zero]
      exact Nat.cast_nonneg n
  have hf₃top : MemLp f₃ ⊤ μ₃ :=
    memLp_top_of_bound hf₃sm.aestronglyMeasurable C (ae_of_all _ hbound)
  have hzero (n : ℕ) :
      (∫ v, f₁ v.1 * cutoff n v.2.1 * f₃ v.2.2 ∂ω) = 0 :=
    Published.host_assani_singular_joining μ₁ μ₂ μ₃ T₁ T₂ T₃ hT₁ hT₂ hT₃
      ω hω h₁₂ h₁₃ h₂₃ f₁ (cutoff n) f₃ hf₁ (hcut_top n) hf₃top hs hk
  have hpair : MeasurePreserving (fun v : X₁ × X₂ × X₃ => (v.1, v.2.1))
      ω (μ₁.prod μ₂) := ⟨measurable_fst.prodMk measurable_snd.fst, h₁₂⟩
  have hproduct : Integrable
      (fun v : X₁ × X₂ × X₃ => ‖f₁ v.1‖ * ‖f₂ v.2.1‖) ω :=
    hpair.integrable_comp_of_integrable
      ((hf₁.integrable one_le_two).norm.mul_prod (hf₂.integrable one_le_two).norm)
  have hlimit : Tendsto
      (fun n : ℕ => ∫ v, f₁ v.1 * cutoff n v.2.1 * f₃ v.2.2 ∂ω) atTop
      (𝓝 (∫ v, f₁ v.1 * f₂ v.2.1 * f₃ v.2.2 ∂ω)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun v : X₁ × X₂ × X₃ => (‖f₁ v.1‖ * ‖f₂ v.2.1‖) * C)
    · intro n
      exact ((hf₁sm.comp_measurable measurable_fst).mul
        ((hcut_sm n).comp_measurable measurable_snd.fst)).mul
          (hf₃sm.comp_measurable measurable_snd.snd) |>.aestronglyMeasurable
    · exact hproduct.mul_const C
    · intro n
      apply ae_of_all
      intro v
      simp only [norm_mul]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hcut_norm n v.2.1) (norm_nonneg _))
        (hbound v.2.2) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · apply ae_of_all
      intro v
      obtain ⟨N, hN⟩ := exists_nat_ge ‖f₂ v.2.1‖
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnorm : ‖f₂ v.2.1‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      simp only [cutoff,
        Set.indicator_of_mem (s := {x | ‖f₂ x‖ ≤ (n : ℝ)}) hnorm f₂]
  have heq : (fun n : ℕ => ∫ v, f₁ v.1 * cutoff n v.2.1 * f₃ v.2.2 ∂ω) =
      (fun _ : ℕ => (0 : ℂ)) := funext hzero
  rw [heq] at hlimit
  exact tendsto_nhds_unique hlimit tendsto_const_nhds

end LinearPointwiseFull.HostJoining

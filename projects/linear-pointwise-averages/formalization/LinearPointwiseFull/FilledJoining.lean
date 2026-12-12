module

public import LinearPointwiseFull.ConditionalJoinings
public import Mathlib.MeasureTheory.Measure.SubFinite
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Filling the bounded-density base of a joining

The correction is an actual nonnegative measure.  With c = 1 / M, alpha the
product base law and beta the original base law, alpha - c • beta is the
measure with density 1 - r / M from the manuscript.  This formulation avoids
choosing a version of the Radon--Nikodym derivative.

The marginal theorem derives every preserved marginal from its original
kernel-mixture identity.  It does not assume a filled marginal or the
conditional spectral conclusion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

namespace LinearPointwiseFull.FilledJoining

variable {Y Z V : Type*}
  [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace V]

/-- The original joining plus the missing part of the product-base mixture. -/
noncomputable def filledMeasure (σ : Measure Y) (α β : Measure Z)
    (κ : Kernel Z Y) (c : ℝ≥0∞) : Measure Y :=
  c • σ + κ ∘ₘ (α - c • β)

theorem kernel_fill_identity (α β : Measure Z) [IsFiniteMeasure β]
    (κ : Kernel Z Y) (c : ℝ≥0∞) (hc : c ≠ ∞) (hdom : c • β ≤ α) :
    c • (κ ∘ₘ β) + κ ∘ₘ (α - c • β) = κ ∘ₘ α := by
  let : IsFiniteMeasure (c • β) := Measure.smul_finite β hc
  rw [← Measure.comp_smul, ← Measure.comp_add, add_comm,
    Measure.sub_add_cancel_of_le hdom]

/-- An actual marginal of the original joining is replaced by the same
conditional kernel mixed over the product base. -/
theorem filledMeasure_map (σ : Measure Y) (α β : Measure Z)
    [IsFiniteMeasure β] (κ : Kernel Z Y) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hdom : c • β ≤ α) (F : Y → V) (hF : Measurable F)
    (hmargin : σ.map F = (κ ∘ₘ β).map F) :
    (filledMeasure σ α β κ c).map F = (κ ∘ₘ α).map F := by
  rw [filledMeasure, Measure.map_add _ _ hF, Measure.map_smul _ hF.aemeasurable,
    hmargin, ← Measure.map_smul _ hF.aemeasurable,
    ← Measure.map_add _ _ hF, kernel_fill_identity α β κ c hc hdom]

/-- The filling has total mass one; no normalization is left implicit. -/
theorem filledMeasure_isProbabilityMeasure
    (σ : Measure Y) [IsProbabilityMeasure σ]
    (α β : Measure Z) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (κ : Kernel Z Y) [IsMarkovKernel κ] (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hdom : c • β ≤ α) :
    IsProbabilityMeasure (filledMeasure σ α β κ c) := by
  let : IsFiniteMeasure (c • β) := Measure.smul_finite β hc
  refine ⟨?_⟩
  have hbase : c + (α - c • β) univ = 1 := by
    have h := congrArg (fun ρ : Measure Z => ρ univ)
      (Measure.sub_add_cancel_of_le hdom)
    simpa only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one, add_comm] using h
  simpa only [filledMeasure, Measure.add_apply, Measure.smul_apply,
    Measure.comp_apply_univ, measure_univ, smul_eq_mul, mul_one] using hbase

/-- The original measure is absolutely continuous with respect to its filling. -/
theorem absolutelyContinuous_filledMeasure
    (σ : Measure Y) (α β : Measure Z) (κ : Kernel Z Y)
    (c : ℝ≥0∞) (hc : c ≠ 0) :
    σ ≪ filledMeasure σ α β κ c := by
  exact (Measure.absolutelyContinuous_smul hc).add_right _

/-- Invariance of both base measures gives invariance of the missing base part. -/
theorem measurePreserving_remainder (α β : Measure Z) [IsFiniteMeasure β]
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hdom : c • β ≤ α) (R : Z → Z)
    (hα : MeasurePreserving R α α) (hβ : MeasurePreserving R β β) :
    MeasurePreserving R (α - c • β) (α - c • β) := by
  let : IsFiniteMeasure (c • β) := Measure.smul_finite β hc
  refine ⟨hα.measurable, ?_⟩
  apply (Measure.add_left_inj (c • β) _ _).mp
  have h := congrArg (fun ρ : Measure Z => ρ.map R)
    (Measure.sub_add_cancel_of_le hdom)
  rw [Measure.map_add _ _ hα.measurable,
    Measure.map_smul _ hα.measurable.aemeasurable, hα.map_eq, hβ.map_eq] at h
  exact h.trans (Measure.sub_add_cancel_of_le hdom).symm

/-- The kernel covariance may fail on an alpha-null set: the correction base
is dominated by alpha, so the same version is valid for the filling. -/
theorem filledMeasure_measurePreserving
    (σ : Measure Y) (α β : Measure Z) [IsFiniteMeasure β]
    (κ : Kernel Z Y) (c : ℝ≥0∞) (hc : c ≠ ∞) (hdom : c • β ≤ α)
    (S : Y → Y) (R : Z → Z)
    (hσ : MeasurePreserving S σ σ)
    (hα : MeasurePreserving R α α) (hβ : MeasurePreserving R β β)
    (hκ : ∀ᵐ z ∂α, κ (R z) = (κ z).map S) :
    MeasurePreserving S (filledMeasure σ α β κ c)
      (filledMeasure σ α β κ c) := by
  have hrem := measurePreserving_remainder α β c hc hdom R hα hβ
  have hκrem : ∀ᵐ z ∂(α - c • β), κ (R z) = (κ z).map S :=
    (Measure.absolutelyContinuous_of_le Measure.sub_le).ae_eq hκ
  have hcorr : MeasurePreserving S (κ ∘ₘ (α - c • β))
      (κ ∘ₘ (α - c • β)) := by
    refine ⟨hσ.measurable, ?_⟩
    rw [Measure.map_comp _ _ hσ.measurable]
    have heq : κ.map S =ᵐ[α - c • β] κ.comap R hα.measurable := by
      filter_upwards [hκrem] with z hz
      simpa only [Kernel.map_apply _ hσ.measurable, Kernel.comap_apply] using hz.symm
    rw [Measure.comp_congr heq,
      ConditionalJoinings.comp_comap_eq _ _ _ hα.measurable, hrem.map_eq]
  exact (hσ.smul_measure c).add_measure hcorr

/-- The measure-difference construction is exactly the density correction in
the manuscript, whenever a measurable density has been chosen. -/
theorem remainder_eq_withDensity (α β : Measure Z) [IsFiniteMeasure β]
    (c : ℝ≥0∞) (hc : c ≠ ∞) (r : Z → ℝ≥0∞) (hr : Measurable r)
    (hβ : α.withDensity r = β) :
    α - c • β = α.withDensity (fun z => 1 - c * r z) := by
  have hscaled : α.withDensity (c • r) = c • β := by
    rw [withDensity_smul c hr, hβ]
  let : IsFiniteMeasure (c • β) := Measure.smul_finite β hc
  let : IsFiniteMeasure (α.withDensity (c • r)) := hscaled.symm ▸ inferInstance
  calc
    α - c • β = α.withDensity 1 - α.withDensity (c • r) := by
      rw [withDensity_one, hscaled]
    _ = α.withDensity (fun z => 1 - c * r z) := by
      have heq : (1 - c • r : Z → ℝ≥0∞) = (fun z => 1 - c * r z) := by
        funext z
        simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      rw [← heq]
      exact (Measure.withDensity_sub (μ := α)
        (f := (1 : Z → ℝ≥0∞)) (g := c • r) measurable_const
        (measurable_const.mul hr)).symm

/-- Bounded domination of the original base law supplies the coefficient
required by the filling, including its strict positivity and finiteness. -/
theorem inverse_smul_le (α β : Measure Z) (M : ℝ≥0∞)
    (hM : M ≠ 0) (hMfin : M ≠ ∞) (hdom : β ≤ M • α) :
    M⁻¹ • β ≤ α := by
  calc
    M⁻¹ • β ≤ M⁻¹ • (M • α) := by
      intro s
      exact mul_le_mul_right (hdom s) M⁻¹
    _ = α := by rw [smul_smul, ENNReal.inv_mul_cancel hM hMfin, one_smul]

theorem filledMeasure_inv_isProbabilityMeasure
    (σ : Measure Y) [IsProbabilityMeasure σ]
    (α β : Measure Z) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (κ : Kernel Z Y) [IsMarkovKernel κ] (M : ℝ≥0∞)
    (hM : M ≠ 0) (hMfin : M ≠ ∞) (hdom : β ≤ M • α) :
    IsProbabilityMeasure (filledMeasure σ α β κ M⁻¹) :=
  filledMeasure_isProbabilityMeasure σ α β κ M⁻¹ (ENNReal.inv_ne_top.mpr hM)
    (inverse_smul_le α β M hM hMfin hdom)

end LinearPointwiseFull.FilledJoining

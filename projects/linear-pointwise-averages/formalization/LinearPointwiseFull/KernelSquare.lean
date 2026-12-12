module

public import LinearPointwiseFull.ConditionalBesselTransfer

/-!
# The square identity for an actual Markov kernel

This is the conditional-product identity used at both square steps of the
manuscript.  Integrability of the product on the square is derived from the
actual marginals and the L2 hypothesis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory
open LinearPointwiseFull.ConditionalBesselTransfer

namespace LinearPointwiseFull.KernelSquare

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

noncomputable def square (μ : Measure A) (K : Kernel A B) : Measure (B × B) :=
  (K ×ₖ K) ∘ₘ μ

instance square_isProbabilityMeasure (μ : Measure A) [IsProbabilityMeasure μ]
    (K : Kernel A B) [IsMarkovKernel K] : IsProbabilityMeasure (square μ K) := by
  unfold square
  infer_instance

theorem square_fst (μ : Measure A) (K : Kernel A B) [IsMarkovKernel K] :
    (square μ K).map Prod.fst = K ∘ₘ μ := by
  rw [square, Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]

theorem square_snd (μ : Measure A) (K : Kernel A B) [IsMarkovKernel K] :
    (square μ K).map Prod.snd = K ∘ₘ μ := by
  rw [square, Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod]

theorem square_swap (μ : Measure A) (K : Kernel A B) [IsMarkovKernel K] :
    (square μ K).map Prod.swap = square μ K := by
  rw [square, Measure.map_comp _ _ measurable_swap]
  apply Measure.comp_congr
  filter_upwards [] with x
  simp only [Kernel.map_apply _ measurable_swap, Kernel.prod_apply, Measure.prod_swap]

theorem square_measurePreserving (μ : Measure A) (K : Kernel A B) [IsMarkovKernel K]
    (R : A → A) (S : B → B) (hR : MeasurePreserving R μ μ) (hS : Measurable S)
    (hK : ∀ᵐ x ∂μ, K (R x) = (K x).map S) :
    MeasurePreserving (Prod.map S S) (square μ K) (square μ K) := by
  refine ⟨hS.prodMap hS, ?_⟩
  rw [square, Measure.map_comp _ _ (hS.prodMap hS)]
  have hprod : (K ×ₖ K).map (Prod.map S S) =ᵐ[μ]
      (K ×ₖ K).comap R hR.measurable := by
    filter_upwards [hK] with x hx
    rw [Kernel.map_apply _ (hS.prodMap hS), Kernel.prod_apply,
      ← Measure.map_prod_map _ _ hS hS, Kernel.comap_apply, Kernel.prod_apply, hx]
  rw [Measure.comp_congr hprod,
    ConditionalJoinings.comp_comap_eq _ _ _ hR.measurable, hR.map_eq]

theorem square_integrable_mul (μ : Measure A) (K : Kernel A B) [IsMarkovKernel K]
    {H : B → ℝ} (hH : MemLp H 2 (K ∘ₘ μ)) :
    Integrable (fun yy : B × B => H yy.1 * H yy.2) (square μ K) := by
  have hfst : MeasurePreserving Prod.fst (square μ K) (K ∘ₘ μ) :=
    ⟨measurable_fst, square_fst μ K⟩
  have hsnd : MeasurePreserving Prod.snd (square μ K) (K ∘ₘ μ) :=
    ⟨measurable_snd, square_snd μ K⟩
  exact (hH.comp_measurePreserving hfst).integrable_mul
    (hH.comp_measurePreserving hsnd)

theorem square_integral_mul (μ : Measure A) (K : Kernel A B) [IsMarkovKernel K]
    {H : B → ℝ} (hH : MemLp H 2 (K ∘ₘ μ)) :
    (∫ yy : B × B, H yy.1 * H yy.2 ∂square μ K) =
      ∫ x, (kernelAverage K H x) ^ 2 ∂μ := by
  have hprod := square_integrable_mul μ K hH
  rw [square, integral_comp_kernel μ (K ×ₖ K) hprod]
  simp only [kernelAverage, Kernel.prod_apply, integral_prod_mul, pow_two]

/-- Vanishing of the actual squared correlation forces the actual conditional
kernel average to vanish, not merely its integral. -/
theorem kernelAverage_ae_zero_of_square_integral_eq_zero
    (μ : Measure A) [IsProbabilityMeasure μ] (K : Kernel A B) [IsMarkovKernel K]
    {H : B → ℝ} (hHsm : StronglyMeasurable H) (hH : MemLp H 2 (K ∘ₘ μ))
    (hzero : (∫ yy : B × B, H yy.1 * H yy.2 ∂square μ K) = 0) :
    kernelAverage K H =ᵐ[μ] 0 := by
  have hq := (kernelAverage_memLp_two μ K hHsm hH).1
  have hqzero : (∫ x, (kernelAverage K H x) ^ 2 ∂μ) = 0 :=
    (square_integral_mul μ K hH).symm.trans hzero
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    hq.integrable_sq).mp hqzero
  filter_upwards [hae] with x hx
  exact sq_eq_zero_iff.mp hx

end LinearPointwiseFull.KernelSquare

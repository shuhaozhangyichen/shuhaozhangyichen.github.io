module

public import LinearPointwiseFull.SquareOrthogonalClosure
public import LinearPointwiseFull.RelativeSquareMarginals

/-!
# Removing the nonnegative filling correction from the first square

The correction is integrated using its actual independent fibre kernel.
Its vanishing leaves a positive multiple of the square norm of the original
conditional average. No squared-norm or cancellation identity is assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory InnerProductSpace

namespace LinearPointwiseFull.FirstSquareCancellation

open ConditionalBesselTransfer FilledJoining KernelSquare RelativeSquareMarginals

variable {V Z C X Y : Type*}
  [MeasurableSpace V] [MeasurableSpace Z] [MeasurableSpace C]
  [MeasurableSpace X] [MeasurableSpace Y]

/-- An integrable test whose correction fibre integral vanishes has zero
original integral whenever its filled integral vanishes. -/
theorem integral_original_eq_zero_of_filled
    (σ : Measure V) (α β : Measure Z) (E : Kernel Z V)
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hcfin : c ≠ ∞)
    (F : V → ℝ) (hF : Integrable F (filledMeasure σ α β E c))
    (hcorr : kernelAverage E F =ᵐ[α] 0)
    (hzero : (∫ v, F v ∂filledMeasure σ α β E c) = 0) :
    (∫ v, F v ∂σ) = 0 := by
  have hleft : Integrable F (c • σ) := hF.left_of_add_measure
  have hright : Integrable F (E ∘ₘ (α - c • β)) := hF.right_of_add_measure
  have hcorrer : kernelAverage E F =ᵐ[α - c • β] 0 :=
    (Measure.absolutelyContinuous_of_le Measure.sub_le).ae_eq hcorr
  have hcorrzero : (∫ v, F v ∂E ∘ₘ (α - c • β)) = 0 := by
    rw [integral_comp_kernel (α - c • β) E hright, integral_congr_ae hcorrer]
    exact integral_zero _ _
  rw [filledMeasure, integral_add_measure hleft hright, integral_smul_measure,
    hcorrzero, add_zero] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (ENNReal.toReal_ne_zero.mpr ⟨hc0, hcfin⟩)

/-- Centering the second-coordinate input kills the fully independent
four-coordinate correction, even when the first input is merely L². -/
theorem independentFourKernel_average_eq_zero
    (α : Measure Z) (H : Kernel Z X) [IsMarkovKernel H]
    (J : Kernel Z Y) [IsMarkovKernel J]
    (h : X → ℝ) (v : Y → ℝ)
    (hcenter : kernelAverage J v =ᵐ[α] 0) :
    kernelAverage (independentFourKernel H J)
      (fun yy : (X × Y) × (X × Y) =>
        (h yy.1.1 * v yy.1.2) * (h yy.2.1 * v yy.2.2)) =ᵐ[α] 0 := by
  filter_upwards [hcenter] with z hz
  simp only [kernelAverage, independentFourKernel, Kernel.prod_apply, Pi.zero_apply]
  change (∫ yy : (X × Y) × (X × Y),
    (h yy.1.1 * v yy.1.2) * (h yy.2.1 * v yy.2.2)
    ∂((H z).prod (J z)).prod ((H z).prod (J z))) = 0
  rw [integral_prod_mul (fun xy : X × Y => h xy.1 * v xy.2)
    (fun xy : X × Y => h xy.1 * v xy.2), integral_prod_mul h v]
  change ((∫ x, h x ∂H z) * kernelAverage J v z) *
    ((∫ x, h x ∂H z) * kernelAverage J v z) = 0
  rw [show kernelAverage J v z = 0 from hz]
  ring

/-- Integrability of the first-square product follows from its two original
coordinate marginals and the bound on the second-coordinate input. -/
theorem integrable_four_product_of_original_marginals
    (τ : Measure ((X × Y) × (X × Y)))
    (μ : Measure X) (hfirst : τ.map (fun yy => yy.1.1) = μ)
    (hsecond : τ.map (fun yy => yy.2.1) = μ)
    (h : X → ℝ) (hh : MemLp h 2 μ)
    (v : Y → ℝ) (hv : Measurable v) (hvb : ∀ y, ‖v y‖ ≤ 1) :
    Integrable (fun yy : (X × Y) × (X × Y) =>
      (h yy.1.1 * v yy.1.2) * (h yy.2.1 * v yy.2.2)) τ := by
  have hA : MeasurePreserving (fun yy : (X × Y) × (X × Y) => yy.1.1) τ μ :=
    ⟨measurable_fst.fst, hfirst⟩
  have hA' : MeasurePreserving (fun yy : (X × Y) × (X × Y) => yy.2.1) τ μ :=
    ⟨measurable_snd.fst, hsecond⟩
  have hprod : Integrable (fun yy : (X × Y) × (X × Y) => h yy.1.1 * h yy.2.1) τ :=
    (hh.comp_measurePreserving hA).integrable_mul (hh.comp_measurePreserving hA')
  have hvprod : Measurable (fun yy : (X × Y) × (X × Y) => v yy.1.2 * v yy.2.2) :=
    (hv.comp measurable_fst.snd).mul (hv.comp measurable_snd.snd)
  have hvprodb (yy : (X × Y) × (X × Y)) : ‖v yy.1.2 * v yy.2.2‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (hvb _) (hvb _) (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  convert hprod.mul_bdd hvprod.aestronglyMeasurable (ae_of_all _ hvprodb) using 1
  funext yy
  ring

/-- The completed cancellation: centering on the correction base and
spectral annihilation in the filled square force the original conditional
product average to vanish. -/
theorem kernelAverage_eq_zero_of_filled_square
    (ρ : Measure C) [IsProbabilityMeasure ρ]
    (K : Kernel C (X × Y)) [IsMarkovKernel K]
    (α β : Measure Z) (H : Kernel Z X) [IsMarkovKernel H]
    (J : Kernel Z Y) [IsMarkovKernel J]
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hcfin : c ≠ ∞)
    (μ : Measure X) (hsource : (K ∘ₘ ρ).map Prod.fst = μ)
    (hfirst : (filledMeasure (square ρ K) α β (independentFourKernel H J) c).map
      (fun yy => yy.1.1) = μ)
    (hsecond : (filledMeasure (square ρ K) α β (independentFourKernel H J) c).map
      (fun yy => yy.2.1) = μ)
    (h : X → ℝ) (hhsm : StronglyMeasurable h) (hh : MemLp h 2 μ)
    (v : Y → ℝ) (hv : Measurable v) (hvb : ∀ y, ‖v y‖ ≤ 1)
    (hcenter : kernelAverage J v =ᵐ[α] 0)
    (hzero : (∫ yy : (X × Y) × (X × Y),
      (h yy.1.1 * v yy.1.2) * (h yy.2.1 * v yy.2.2)
      ∂filledMeasure (square ρ K) α β (independentFourKernel H J) c) = 0) :
    kernelAverage K (fun xy => h xy.1 * v xy.2) =ᵐ[ρ] 0 := by
  have hcorr := independentFourKernel_average_eq_zero α H J h v hcenter
  have hi := integrable_four_product_of_original_marginals
    (filledMeasure (square ρ K) α β (independentFourKernel H J) c)
    μ hfirst hsecond h hh v hv hvb
  have hsquarezero := integral_original_eq_zero_of_filled (square ρ K) α β
    (independentFourKernel H J) c hc0 hcfin _ hi hcorr hzero
  have hsm : StronglyMeasurable (fun xy : X × Y => h xy.1 * v xy.2) :=
    (hhsm.comp_measurable measurable_fst).mul (hv.stronglyMeasurable.comp_measurable measurable_snd)
  have hA : MeasurePreserving Prod.fst (K ∘ₘ ρ) μ := ⟨measurable_fst, hsource⟩
  have hHv : MemLp (fun xy : X × Y => h xy.1 * v xy.2) 2 (K ∘ₘ ρ) := by
    apply (hh.comp_measurePreserving hA).of_le hsm.aestronglyMeasurable
    apply ae_of_all
    intro xy
    change ‖h xy.1 * v xy.2‖ ≤ ‖h xy.1‖
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hvb xy.2) (norm_nonneg _)).trans_eq (mul_one _)
  exact kernelAverage_ae_zero_of_square_integral_eq_zero ρ K hsm hHv hsquarezero

end LinearPointwiseFull.FirstSquareCancellation

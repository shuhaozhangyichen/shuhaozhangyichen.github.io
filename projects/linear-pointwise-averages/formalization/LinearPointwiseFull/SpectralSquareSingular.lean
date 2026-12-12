module

public import LinearPointwiseFull.HostJoining
public import LinearPointwiseFull.SquarePairwise

/-!
# Vanishing of the singular part in the conditional spectral square

The three pairwise-product marginals are proved by SquarePairwise from the
actual conditional kernel.  The registered Host--Assani input is then applied
with its singular function in the first slot.  KernelSquare identifies the
resulting zero integral with the square of the actual kernel average.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.KernelSquare
open LinearPointwiseFull.SquarePairwise

namespace LinearPointwiseFull.SpectralSquareSingular

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
  [StandardBorelSpace X] [StandardBorelSpace W]

theorem kernelAverage_singular_ae_zero
    (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure W) [IsProbabilityMeasure η]
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (H : Kernel X X) [IsMarkovKernel H]
    (hglob : K ∘ₘ μ = μ.prod η)
    (hfst : ∀ᵐ x ∂μ, (K x).fst = H x)
    (hsnd : ∀ᵐ x ∂μ, (K x).map Prod.snd = η)
    (hstable : ∀ᵐ x ∂μ, ∀ᵐ yw ∂K x, H yw.1 = H x)
    (U : X ≃ᵐ X) (R : W ≃ᵐ W)
    (hU : MeasurePreserving U μ μ) (hR : Ergodic R η)
    (hγ : Ergodic (U.prodCongr U) (μ ⊗ₘ H))
    (hK : ∀ᵐ x ∂μ, K (U x) = (K x).map (Prod.map U R))
    (f : X → ℝ) (g : W → ℝ)
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C)
    (hg : MemLp g 2 η)
    (hs : SingularSpectralVector η R (fun w => (g w : ℂ)))
    (hk : OrthogonalToEigenfunctions η R (fun w => (g w : ℂ))) :
    kernelAverage K (fun yw : X × W => f yw.1 * g yw.2) =ᵐ[μ] 0 := by
  have hpair := hostMeasure_pairwise μ η K H hglob hfst hsnd hstable
  have hinv := hostMeasure_measurePreserving μ K U R hU hK
  have hgCsm : StronglyMeasurable (fun w => (g w : ℂ)) :=
    Complex.continuous_ofReal.comp_stronglyMeasurable hgsm
  have hfprodsm : StronglyMeasurable (fun xx : X × X => (f xx.1 * f xx.2 : ℝ)) :=
    (hf.comp_measurable measurable_fst).mul (hf.comp_measurable measurable_snd)
  have hfCsm : StronglyMeasurable
      (fun xx : X × X => ((f xx.1 * f xx.2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp_stronglyMeasurable hfprodsm
  have hfCbound (xx : X × X) : ‖((f xx.1 * f xx.2 : ℝ) : ℂ)‖ ≤ C ^ 2 := by
    simpa only [Complex.norm_real, norm_mul, pow_two] using
      mul_le_mul (hbound xx.1) (hbound xx.2) (norm_nonneg _) hC
  have hhost := HostJoining.host_singular_joining_L2_second
    η η (μ ⊗ₘ H) R R (U.prodCongr U) hR hR hγ
    (hostMeasure μ K) hinv hpair.1 hpair.2.1 hpair.2.2
    (fun w => (g w : ℂ)) (fun w => (g w : ℂ))
    (fun xx : X × X => ((f xx.1 * f xx.2 : ℝ) : ℂ))
    hgCsm hgCsm hfCsm hg.ofReal hg.ofReal (C ^ 2) hfCbound hs hk
  have hzero : (∫ v : W × W × (X × X),
      g v.1 * g v.2.1 * (f v.2.2.1 * f v.2.2.2) ∂hostMeasure μ K) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← integral_complex_ofReal]
    simpa only [Complex.ofReal_mul] using hhost
  have hHsm : StronglyMeasurable (fun yw : X × W => f yw.1 * g yw.2) :=
    (hf.comp_measurable measurable_fst).mul (hgsm.comp_measurable measurable_snd)
  have hH : MemLp (fun yw : X × W => f yw.1 * g yw.2) 2 (K ∘ₘ μ) := by
    rw [hglob]
    exact productSequence_memLp_two μ η hf hgsm hbound hg
  apply kernelAverage_ae_zero_of_square_integral_eq_zero μ K hHsm hH
  have hcoords : Measurable
      (fun yy : (X × W) × (X × W) => (yy.1.2, yy.2.2, (yy.1.1, yy.2.1))) :=
    measurable_fst.snd.prodMk
      (measurable_snd.snd.prodMk (measurable_fst.fst.prodMk measurable_snd.fst))
  have htest : StronglyMeasurable
      (fun v : W × W × (X × X) => g v.1 * g v.2.1 * (f v.2.2.1 * f v.2.2.2)) :=
    ((hgsm.comp_measurable measurable_fst).mul
      (hgsm.comp_measurable measurable_snd.fst)).mul
        ((hf.comp_measurable measurable_snd.snd.fst).mul
          (hf.comp_measurable measurable_snd.snd.snd))
  rw [hostMeasure, integral_map hcoords.aemeasurable htest.aestronglyMeasurable] at hzero
  calc
    (∫ yy : (X × W) × (X × W),
        (f yy.1.1 * g yy.1.2) * (f yy.2.1 * g yy.2.2) ∂square μ K) =
        ∫ yy : (X × W) × (X × W),
          g yy.1.2 * g yy.2.2 * (f yy.1.1 * f yy.2.1) ∂square μ K := by
      apply integral_congr_ae
      filter_upwards [] with yy
      ring
    _ = 0 := hzero

theorem conditionalKernelAverage_singular_ae_zero
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (hπ : Measurable π)
    (η : Measure W) [IsProbabilityMeasure η]
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (hglob : K ∘ₘ μ = μ.prod η)
    (hfst : ∀ᵐ x ∂μ,
      (K x).fst = ConditionalJoinings.conditionalLaw μ π (π x))
    (hsnd : ∀ᵐ x ∂μ, (K x).map Prod.snd = η)
    (U : X ≃ᵐ X) (R : W ≃ᵐ W)
    (hU : MeasurePreserving U μ μ) (hR : Ergodic R η)
    (hγ : Ergodic (U.prodCongr U) (ConditionalJoinings.relativeJoining μ μ π π))
    (hK : ∀ᵐ x ∂μ, K (U x) = (K x).map (Prod.map U R))
    (f : X → ℝ) (g : W → ℝ)
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C)
    (hg : MemLp g 2 η)
    (hs : SingularSpectralVector η R (fun w => (g w : ℂ)))
    (hk : OrthogonalToEigenfunctions η R (fun w => (g w : ℂ))) :
    kernelAverage K (fun yw : X × W => f yw.1 * g yw.2) =ᵐ[μ] 0 := by
  have hγ' : Ergodic (U.prodCongr U)
      (μ ⊗ₘ (ConditionalJoinings.conditionalLaw μ π).comap π hπ) := by
    rwa [compProd_conditionalLaw_eq_relativeJoining μ π hπ]
  exact kernelAverage_singular_ae_zero μ η K
    ((ConditionalJoinings.conditionalLaw μ π).comap π hπ) hglob
    hfst hsnd (conditionalKernel_stable μ π hπ K hfst)
    U R hU hR hγ' hK f g hf hgsm C hC hbound hg hs hk

end LinearPointwiseFull.SpectralSquareSingular

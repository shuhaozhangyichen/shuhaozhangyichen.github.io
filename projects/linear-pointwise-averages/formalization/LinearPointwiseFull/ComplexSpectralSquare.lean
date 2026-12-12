module

public import LinearPointwiseFull.SpectralSquareSingular

/-!
# Complex singular spectral vectors and the real conditional average

The cyclic spectral theorem supplies complex vectors.  Host is applied with
the conjugate vector in its second slot.  The real part of the resulting
integral is the sum of the two nonnegative real conditional-square integrals.
This proves the vanishing needed for real Bessel approximation without an
extra axiom asserting real-valued spectral projections.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.KernelSquare
open LinearPointwiseFull.SquarePairwise

namespace LinearPointwiseFull.ComplexSpectralSquare

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem square_integrable_mul_conj
    (μ : Measure A) (K : Kernel A B) [IsMarkovKernel K]
    {F : B → ℂ} (hF : MemLp F 2 (K ∘ₘ μ)) :
    Integrable (fun yy : B × B => F yy.1 * star (F yy.2)) (square μ K) := by
  have hfst : MeasurePreserving Prod.fst (square μ K) (K ∘ₘ μ) :=
    ⟨measurable_fst, square_fst μ K⟩
  have hsnd : MeasurePreserving Prod.snd (square μ K) (K ∘ₘ μ) :=
    ⟨measurable_snd, square_snd μ K⟩
  exact (hF.comp_measurePreserving hfst).integrable_mul
    (hF.star.comp_measurePreserving hsnd)

theorem kernelAverage_re_ae_zero_of_complex_square_eq_zero
    (μ : Measure A) [IsProbabilityMeasure μ] (K : Kernel A B) [IsMarkovKernel K]
    {F : B → ℂ} (hFsm : StronglyMeasurable F) (hF : MemLp F 2 (K ∘ₘ μ))
    (hzero : (∫ yy : B × B, F yy.1 * star (F yy.2) ∂square μ K) = 0) :
    kernelAverage K (fun y => (F y).re) =ᵐ[μ] 0 := by
  have hprod := square_integrable_mul_conj μ K hF
  have hre := square_integrable_mul μ K (H := fun y => (F y).re) hF.re
  have him := square_integrable_mul μ K (H := fun y => (F y).im) hF.im
  have hrealzero : (∫ yy : B × B,
      (F yy.1).re * (F yy.2).re + (F yy.1).im * (F yy.2).im ∂square μ K) = 0 := by
    have h := integral_re hprod
    rw [hzero] at h
    simpa only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      mul_neg, sub_neg_eq_add, RCLike.re_eq_complex_re, Complex.zero_re] using h
  rw [integral_add hre him,
    square_integral_mul μ K (H := fun y => (F y).re) hF.re,
    square_integral_mul μ K (H := fun y => (F y).im) hF.im] at hrealzero
  have hre0 : (∫ x, (kernelAverage K (fun y => (F y).re) x) ^ 2 ∂μ) = 0 :=
    (add_eq_zero_iff_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (integral_nonneg (fun _ => sq_nonneg _))).mp hrealzero |>.1
  apply kernelAverage_ae_zero_of_square_integral_eq_zero μ K
    (Complex.continuous_re.comp_stronglyMeasurable hFsm) hF.re
  exact (square_integral_mul μ K (H := fun y => (F y).re) hF.re).trans hre0

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
  [StandardBorelSpace X] [StandardBorelSpace W]

theorem kernelAverage_re_singular_ae_zero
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
    (f : X → ℝ) (g : W → ℂ)
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C)
    (hg : MemLp g 2 η)
    (hs : SingularSpectralVector η R g)
    (hk : OrthogonalToEigenfunctions η R g) :
    kernelAverage K (fun yw : X × W => f yw.1 * (g yw.2).re) =ᵐ[μ] 0 := by
  have hpair := hostMeasure_pairwise μ η K H hglob hfst hsnd hstable
  have hinv := hostMeasure_measurePreserving μ K U R hU hK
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
    g (fun w => star (g w)) (fun xx : X × X => ((f xx.1 * f xx.2 : ℝ) : ℂ))
    hgsm hgsm.star hfCsm hg hg.star (C ^ 2) hfCbound hs hk
  let F : X × W → ℂ := fun yw => (f yw.1 : ℂ) * g yw.2
  have hFsm : StronglyMeasurable F :=
    (Complex.continuous_ofReal.comp_stronglyMeasurable
      (hf.comp_measurable measurable_fst)).mul (hgsm.comp_measurable measurable_snd)
  have hF : MemLp F 2 (K ∘ₘ μ) := by
    rw [hglob]
    have hfn : MemLp (fun yw : X × W => (f yw.1 : ℂ)) ⊤ (μ.prod η) :=
      memLp_top_of_bound
        (Complex.continuous_ofReal.comp_stronglyMeasurable
          (hf.comp_measurable measurable_fst)).aestronglyMeasurable C
        (ae_of_all _ (fun yw => by simpa only [Complex.norm_real] using hbound yw.1))
    have hp : MeasurePreserving (Prod.snd : X × W → W) (μ.prod η) η :=
      ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    exact hfn.mul (hg.comp_measurePreserving hp)
  have hzero : (∫ yy : (X × W) × (X × W), F yy.1 * star (F yy.2) ∂square μ K) = 0 := by
    have hcoords : Measurable
        (fun yy : (X × W) × (X × W) => (yy.1.2, yy.2.2, (yy.1.1, yy.2.1))) :=
      measurable_fst.snd.prodMk
        (measurable_snd.snd.prodMk (measurable_fst.fst.prodMk measurable_snd.fst))
    have htest : StronglyMeasurable
        (fun v : W × W × (X × X) => g v.1 * star (g v.2.1) *
          ((f v.2.2.1 * f v.2.2.2 : ℝ) : ℂ)) :=
      ((hgsm.comp_measurable measurable_fst).mul
        (hgsm.star.comp_measurable measurable_snd.fst)).mul
          (hfCsm.comp_measurable measurable_snd.snd)
    rw [hostMeasure, integral_map hcoords.aemeasurable htest.aestronglyMeasurable] at hhost
    convert hhost using 1
    apply integral_congr_ae
    filter_upwards [] with yy
    simp only [F, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hq := kernelAverage_re_ae_zero_of_complex_square_eq_zero μ K hFsm hF hzero
  simpa only [F, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    using hq

theorem conditionalKernelAverage_re_singular_ae_zero
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (η : Measure W) [IsProbabilityMeasure η]
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (hglob : K ∘ₘ μ = μ.prod η)
    (hfst : ∀ᵐ x ∂μ, (K x).fst = ConditionalJoinings.conditionalLaw μ π (π x))
    (hsnd : ∀ᵐ x ∂μ, (K x).map Prod.snd = η)
    (U : X ≃ᵐ X) (R : W ≃ᵐ W)
    (hU : MeasurePreserving U μ μ) (hR : Ergodic R η)
    (hγ : Ergodic (U.prodCongr U) (ConditionalJoinings.relativeJoining μ μ π π))
    (hK : ∀ᵐ x ∂μ, K (U x) = (K x).map (Prod.map U R))
    (f : X → ℝ) (g : W → ℂ)
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C)
    (hg : MemLp g 2 η) (hs : SingularSpectralVector η R g)
    (hk : OrthogonalToEigenfunctions η R g) :
    kernelAverage K (fun yw : X × W => f yw.1 * (g yw.2).re) =ᵐ[μ] 0 := by
  have hγ' : Ergodic (U.prodCongr U)
      (μ ⊗ₘ (ConditionalJoinings.conditionalLaw μ π).comap π hπ) := by
    rwa [compProd_conditionalLaw_eq_relativeJoining μ π hπ]
  exact kernelAverage_re_singular_ae_zero μ η K
    ((ConditionalJoinings.conditionalLaw μ π).comap π hπ) hglob hfst hsnd
    (conditionalKernel_stable μ π hπ K hfst) U R hU hR hγ' hK
    f g hf hgsm C hC hbound hg hs hk

end LinearPointwiseFull.ComplexSpectralSquare

module

public import LinearPointwiseFull.ConditionalJoinings
public import LinearPointwiseFull.ExternalPublished
public import Mathlib.Dynamics.Ergodic.Function

/-!
# Eigenfunctions descend under relative-square invariant descent

The hypothesis is a concrete measure-theoretic formulation of relative weak
mixing: invariant measurable functions on the actual relatively independent
square descend to its common base.  No spectral or Bessel conclusion is part
of this hypothesis.  The proof below uses the invariant rank-one tensor
`f(x) * conj(f(y))` and proves that `f` is constant on almost every fibre.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory
open scoped InnerProductSpace
open LinearPointwiseFull.ConditionalJoinings

namespace LinearPointwiseFull.RelativeInvariantDescent

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- A rank-one tensor that is constant on a probability product forces
its original vector to be almost everywhere constant. -/
theorem ae_constant_of_tensor_constant
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℂ) (c : ℂ)
    (htensor : ∀ᵐ xy ∂μ.prod μ, f xy.1 * star (f xy.2) = c) :
    ∃ d : ℂ, f =ᵐ[μ] fun _ => d := by
  by_cases hz : f =ᵐ[μ] 0
  · exact ⟨0, hz⟩
  have hswap : MeasurePreserving (Prod.swap : X × X → X × X) (μ.prod μ) (μ.prod μ) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have hsections : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, f x * star (f y) = c :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae htensor)
  have hex : ∃ y, (∀ᵐ x ∂μ, f x * star (f y) = c) ∧ f y ≠ 0 := by
    by_contra! hn
    apply hz
    filter_upwards [hsections] with y hy
    exact hn y hy
  obtain ⟨y, hy, hfy⟩ := hex
  refine ⟨c / star (f y), ?_⟩
  filter_upwards [hy] with x hx
  exact (eq_div_iff (star_ne_zero.mpr hfy)).mpr hx

theorem ae_eq_integral_of_tensor_constant
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℂ) (c : ℂ)
    (htensor : ∀ᵐ xy ∂μ.prod μ, f xy.1 * star (f xy.2) = c) :
    f =ᵐ[μ] fun _ => ∫ x, f x ∂μ := by
  obtain ⟨d, hd⟩ := ae_constant_of_tensor_constant μ f c htensor
  have hi : (∫ x, f x ∂μ) = d := by
    rw [integral_congr_ae hd]
    simp
  simpa only [hi] using hd

section RelativeSquare

variable [StandardBorelSpace X] [Nonempty X]

/-- Invariant functions on the actual relative square are functions of the
common base coordinate.  This is the invariant-function version of relative
weak mixing; passing from a different definition is a separate theorem. -/
def SquareInvariantDescent
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (R : X ≃ᵐ X) : Prop :=
  ∀ F : X × X → ℂ, StronglyMeasurable F →
    (∀ᵐ xy ∂relativeJoining μ μ π π, F (R xy.1, R xy.2) = F xy) →
    ∃ h : Z → ℂ, StronglyMeasurable h ∧
      (∀ᵐ xy ∂relativeJoining μ μ π π, F xy = h (π xy.1))

variable [StandardBorelSpace Z] [Nonempty Z]

/-- Every modulus-one eigenfunction descends to the base.  The base
representative is the actual conditional-kernel integral. -/
theorem eigen_ae_eq_conditionalMean
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (R : X ≃ᵐ X) (hdesc : SquareInvariantDescent μ π R)
    {f : X → ℂ} (hf : StronglyMeasurable f) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (heigen : ∀ᵐ x ∂μ, f (R x) = ζ * f x) :
    f =ᵐ[μ] fun x => ∫ y, f y ∂conditionalLaw μ π (π x) := by
  let κ := conditionalLaw μ π
  let F : X × X → ℂ := fun xy => f xy.1 * star (f xy.2)
  have hF : StronglyMeasurable F :=
    (hf.comp_measurable measurable_fst).mul
      (hf.comp_measurable measurable_snd).star
  have hfst : MeasurePreserving (Prod.fst : X × X → X)
      (relativeJoining μ μ π π) μ :=
    ⟨measurable_fst, relativeJoining_fst μ μ π π hπ⟩
  have hsnd : MeasurePreserving (Prod.snd : X × X → X)
      (relativeJoining μ μ π π) μ :=
    ⟨measurable_snd, relativeJoining_snd μ μ π π hπ rfl⟩
  have hunit : ζ * star ζ = 1 := by
    change ζ * (starRingEnd ℂ) ζ = 1
    rw [Complex.mul_conj]
    have hnorm : Complex.normSq ζ = 1 := by
      rw [Complex.normSq_eq_norm_sq, hζ]
      norm_num
    simp only [hnorm, Complex.ofReal_one]
  have hFinv : ∀ᵐ xy ∂relativeJoining μ μ π π,
      F (R xy.1, R xy.2) = F xy := by
    filter_upwards [hfst.quasiMeasurePreserving.ae heigen,
      hsnd.quasiMeasurePreserving.ae heigen] with xy hx hy
    change f (R xy.1) * star (f (R xy.2)) = f xy.1 * star (f xy.2)
    rw [hx, hy, star_mul]
    calc
      (ζ * f xy.1) * (star (f xy.2) * star ζ) =
          (ζ * star ζ) * (f xy.1 * star (f xy.2)) := by ring
      _ = f xy.1 * star (f xy.2) := by rw [hunit, one_mul]
  obtain ⟨h, hh, hFbase⟩ := hdesc F hF hFinv
  have hlocal : ∀ᵐ z ∂μ.map π, ∀ᵐ xy ∂(κ z).prod (κ z),
      f xy.1 * star (f xy.2) = h (π xy.1) := by
    have ht := Measure.ae_ae_of_ae_comp hFbase
    simpa only [relativeJoining, relativeKernel, Kernel.prod_apply, κ, F] using ht
  have hfibres := conditionalLaw_ae_fibre μ π hπ
  have hmeans : ∀ᵐ z ∂μ.map π, f =ᵐ[κ z] fun _ => ∫ y, f y ∂κ z := by
    filter_upwards [hlocal, hfibres] with z hz hfibre
    have hfirst : MeasurePreserving (Prod.fst : X × X → X)
        ((κ z).prod (κ z)) (κ z) := by
      refine ⟨measurable_fst, ?_⟩
      simp only [Measure.map_fst_prod, measure_univ, one_smul]
    apply ae_eq_integral_of_tensor_constant (κ z) f (h z)
    filter_upwards [hz, hfirst.quasiMeasurePreserving.ae hfibre] with xy hxy hπx
    simpa only [hπx] using hxy
  have hglobal : ∀ᵐ x ∂κ ∘ₘ μ.map π, f x = ∫ y, f y ∂κ (π x) := by
    apply Measure.ae_comp_of_ae_ae
      (measurableSet_eq_fun hf.measurable ((hf.integral_kernel.measurable).comp hπ))
    filter_upwards [hmeans, hfibres] with z hz hfibre
    filter_upwards [hz, hfibre] with x hx hπx
    change f x = ∫ y, f y ∂κ (π x)
    rw [hπx]
    exact hx
  change ∀ᵐ x ∂μ, f x = ∫ y, f y ∂conditionalLaw μ π (π x)
  simpa only [κ, conditionalLaw_comp μ π hπ] using hglobal

/-! The conclusion is independent of the initially chosen measurable version. -/

theorem eigen_aestronglyMeasurable_base
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (R : X ≃ᵐ X) (hR : MeasurePreserving R μ μ)
    (hdesc : SquareInvariantDescent μ π R)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (heigen : ∀ᵐ x ∂μ, f (R x) = ζ * f x) :
    AEStronglyMeasurable[(inferInstance : MeasurableSpace Z).comap π] f μ := by
  let g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  have heigeng : ∀ᵐ x ∂μ, g (R x) = ζ * g x := by
    filter_upwards [heigen, hfg, hR.quasiMeasurePreserving.ae hfg] with x hx hfx hRx
    rw [← hRx, hx, hfx]
  have heq := eigen_ae_eq_conditionalMean μ π hπ R hdesc hg hζ heigeng
  have hm : StronglyMeasurable[(inferInstance : MeasurableSpace Z).comap π]
      (fun x => ∫ y, g y ∂conditionalLaw μ π (π x)) :=
    hg.integral_kernel.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  exact hm.aestronglyMeasurable.congr (hfg.trans heq).symm

/-- Conditional centering gives the exact spectral orthogonality used by
Host's theorem, with no boundedness requirement on its eigenfunction test. -/
theorem orthogonalToEigenfunctions_of_condExp_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (R : X ≃ᵐ X) (hR : MeasurePreserving R μ μ)
    (hdesc : SquareInvariantDescent μ π R)
    {f : X → ℂ} (hf : MemLp f 2 μ)
    (hcenter : μ[f | (inferInstance : MeasurableSpace Z).comap π] =ᵐ[μ] 0) :
    OrthogonalToEigenfunctions μ R f := by
  intro ζ g hζ hg heig
  have hgm := eigen_aestronglyMeasurable_base μ π hπ R hR hdesc
    hg.aestronglyMeasurable hζ heig
  have hzero : condExpL2 ℂ ℂ hπ.comap_le (hf.toLp f) = 0 := by
    apply Subtype.ext
    apply Lp.ext
    exact ((hf.condExpL2_ae_eq_condExp (𝕜 := ℂ) hπ.comap_le).trans hcenter).trans
      (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)).symm
  have hglp : AEStronglyMeasurable[(inferInstance : MeasurableSpace Z).comap π]
      (hg.toLp g) μ := hgm.congr hg.coeFn_toLp.symm
  have hi := inner_condExpL2_eq_inner_fun (E := ℂ) (𝕜 := ℂ) hπ.comap_le
    (hf.toLp f) (hg.toLp g) hglp
  rw [hzero] at hi
  have hifg : ⟪hf.toLp f, hg.toLp g⟫_ℂ = 0 := by simpa using hi.symm
  have higf : ⟪hg.toLp g, hf.toLp f⟫_ℂ = 0 := inner_eq_zero_symm.mp hifg
  rw [L2.inner_def] at higf
  calc
    (∫ x, f x * star (g x) ∂μ) =
        ∫ x, ⟪(hg.toLp g) x, (hf.toLp f) x⟫_ℂ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
      simp only [hx, hy, RCLike.inner_apply, mul_comm]
      rfl
    _ = 0 := higf

/-- If the base is ergodic, an invariant measurable function on the
extension is constant.  Thus invariant descent has its usual ergodicity
consequence; the proof uses the actual factor map and its pushforward. -/
theorem invariant_ae_constant_of_base_ergodic
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (R : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hR : MeasurePreserving R μ μ)
    (hfactor : Function.Semiconj π R S)
    (hdesc : SquareInvariantDescent μ π R) (hS : Ergodic S (μ.map π))
    {f : X → ℂ} (hf : StronglyMeasurable f)
    (hinv : ∀ᵐ x ∂μ, f (R x) = f x) :
    ∃ c : ℂ, f =ᵐ[μ] fun _ => c := by
  let m : Z → ℂ := fun z => ∫ y, f y ∂conditionalLaw μ π z
  have hm : StronglyMeasurable m := hf.integral_kernel
  have hfm : f =ᵐ[μ] fun x => m (π x) :=
    eigen_ae_eq_conditionalMean μ π hπ R hdesc hf (by simp : ‖(1 : ℂ)‖ = 1)
      (by simpa only [one_mul] using hinv)
  have hminv : m ∘ S =ᵐ[μ.map π] m := by
    apply (ae_map_iff hπ.aemeasurable
      (measurableSet_eq_fun (hm.measurable.comp S.measurable) hm.measurable)).mpr
    filter_upwards [hfm, hR.quasiMeasurePreserving.ae hfm, hinv] with x hx hRx hi
    change m (S (π x)) = m (π x)
    rw [← hfactor x, ← hRx, hi, hx]
  obtain ⟨c, hc⟩ := hS.ae_eq_const_of_ae_eq_comp_ae hm.aestronglyMeasurable hminv
  refine ⟨c, ?_⟩
  exact hfm.trans (ae_of_ae_map hπ.aemeasurable hc)

/-- Relative invariant descent over an ergodic base makes the extension
ergodic, as an actual `Ergodic` proposition. -/
theorem ergodic_of_base_ergodic
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (R : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hR : MeasurePreserving R μ μ)
    (hfactor : Function.Semiconj π R S)
    (hdesc : SquareInvariantDescent μ π R) (hS : Ergodic S (μ.map π)) :
    Ergodic R μ := by
  classical
  apply Ergodic.of_preimage_eq hR
  intro E hE hEinv
  let f : X → ℂ := E.indicator (fun _ => 1)
  have hf : StronglyMeasurable f := stronglyMeasurable_const.indicator hE
  have hinv : ∀ᵐ x ∂μ, f (R x) = f x := by
    filter_upwards [] with x
    have hx : R x ∈ E ↔ x ∈ E := by
      change x ∈ R ⁻¹' E ↔ x ∈ E
      rw [hEinv]
    by_cases hmem : x ∈ E
    · simp only [f, indicator_of_mem hmem, indicator_of_mem (hx.mpr hmem)]
    · simp only [f, indicator_of_notMem hmem, indicator_of_notMem (mt hx.mp hmem)]
  obtain ⟨c, hc⟩ := invariant_ae_constant_of_base_ergodic μ π hπ R S hR hfactor
    hdesc hS hf hinv
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hcz : c = 0
  · right
    filter_upwards [hc] with x hx
    intro hmem
    simp only [f, indicator_of_mem hmem, hcz] at hx
    exact one_ne_zero hx
  · left
    filter_upwards [hc] with x hx
    by_contra hn
    simp only [f, indicator_of_notMem hn] at hx
    exact hcz hx.symm

end RelativeSquare

end LinearPointwiseFull.RelativeInvariantDescent

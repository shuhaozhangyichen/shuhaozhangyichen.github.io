module

public import LinearPointwiseFull.RelativeInvariantDescent
public import LinearPointwiseFull.RelativeMixingPowers
public import LinearPointwiseFull.FlowMean

/-!
# Conditional correlation decay from actual invariant descent

This is the reverse implication used for a conditional product system.  It
uses the actual relative square, its invariant conditional expectation, and
bounded convergence of Birkhoff averages.  Neither a mixing conclusion nor
a vanishing test integral is included among the input data.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace LinearPointwiseFull.RelativeMixingFromDescent

open ConditionalJoinings ConditionalBessel ConditionalCorrelation SelectedExtension
  FlowMean RelativeInvariantDescent

theorem condExp_invariant_eq_zero_of_base_descent
    {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Ω → B) (hP : Measurable P)
    (R : Ω → Ω) (hR : MeasurePreserving R ν ν)
    (hdesc : ∀ F : Ω → ℂ, StronglyMeasurable F → F ∘ R =ᵐ[ν] F →
      ∃ h : B → ℂ, StronglyMeasurable h ∧ F =ᵐ[ν] h ∘ P)
    (g : Ω → ℝ) (hg : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1)
    (hcenter : ν[g | (inferInstance : MeasurableSpace B).comap P] =ᵐ[ν] 0) :
    ν[g | invariantSigma R ν] =ᵐ[ν] 0 := by
  let G : Ω → ℝ := ν[g | invariantSigma R ν]
  have hgm : StronglyMeasurable G :=
    stronglyMeasurable_condExp.mono (invariantSigma_le R ν)
  have hlim := ae_birkhoffAverage_tendsto_condExp ν R hR g hg zero_le_one
    (fun x => by simpa only [Real.norm_eq_abs] using hgb x)
  have hGb : ∀ᵐ x ∂ν, ‖G x‖ ≤ 1 := by
    filter_upwards [hlim] with x hx
    exact le_of_tendsto hx.norm (Eventually.of_forall (fun n => by
      simpa only [Real.norm_eq_abs] using abs_birkhoffAverage_le R g zero_le_one
        (fun y => by simpa only [Real.norm_eq_abs] using hgb y) n x))
  have hb : Bornology.IsBounded (range g) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, fun z hz => by
      obtain ⟨x, rfl⟩ := hz
      exact hgb x⟩
  have hGinv : G ∘ R =ᵐ[ν] G := by
    filter_upwards [hlim, hR.quasiMeasurePreserving.ae hlim] with x hx hRx
    exact sub_eq_zero.mp (tendsto_nhds_unique (hRx.sub hx)
      (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hb R x))
  obtain ⟨h, hh, hGeq⟩ := hdesc (fun x => (G x : ℂ))
    (Complex.continuous_ofReal.comp_stronglyMeasurable hgm)
    (hGinv.fun_comp Complex.ofReal)
  have hGbase : AEStronglyMeasurable[(inferInstance : MeasurableSpace B).comap P] G ν := by
    have hm : StronglyMeasurable[(inferInstance : MeasurableSpace B).comap P]
        (fun x => (h (P x)).re) :=
      (Complex.continuous_re.comp_stronglyMeasurable hh).comp_measurable
        (Measurable.of_comap_le le_rfl)
    apply hm.aestronglyMeasurable.congr
    filter_upwards [hGeq] with x hx
    exact (congrArg Complex.re hx).symm
  have hgi : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable 1
    (Eventually.of_forall hgb)
  have hgGi : Integrable (g * G) ν := Integrable.of_bound
    (hg.stronglyMeasurable.mul hgm).aestronglyMeasurable 1 (by
      filter_upwards [hGb] with x hx
      simpa only [Pi.mul_apply, norm_mul, one_mul] using
        mul_le_mul (hgb x) hx (norm_nonneg _) zero_le_one)
  have hGGi : Integrable (fun x => (G x)^2) ν := Integrable.of_bound
    (hgm.pow 2).aestronglyMeasurable 1 (by
      filter_upwards [hGb] with x hx
      simpa only [pow_two, norm_mul, one_mul] using
        mul_le_mul hx hx (norm_nonneg _) zero_le_one)
  have hgGzero : (∫ x, g x * G x ∂ν) = 0 := by
    have hce := condExp_mul_of_aestronglyMeasurable_right hGbase hgGi hgi
    calc
      _ = ∫ x, ν[g * G | (inferInstance : MeasurableSpace B).comap P] x ∂ν :=
        (integral_condExp hP.comap_le).symm
      _ = ∫ x, (0 : ℝ) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hce, hcenter] with x hx hz
        simpa only [hx, Pi.mul_apply, hz, Pi.zero_apply, zero_mul]
      _ = 0 := integral_zero _ _
  have hGGzero : (∫ x, (G x)^2 ∂ν) = 0 := by
    have hce := condExp_mul_of_stronglyMeasurable_right
      (show StronglyMeasurable[invariantSigma R ν] G from stronglyMeasurable_condExp)
      hgGi hgi
    calc
      _ = ∫ x, ν[g * G | invariantSigma R ν] x ∂ν := by
        apply integral_congr_ae
        filter_upwards [hce] with x hx
        simpa only [Pi.mul_apply, pow_two] using hx.symm
      _ = ∫ x, g x * G x ∂ν := integral_condExp (invariantSigma_le R ν)
      _ = 0 := hgGzero
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun x => sq_nonneg (G x))) hGGi).mp hGGzero
  filter_upwards [hz] with x hx
  exact sq_eq_zero_iff.mp hx

theorem tendsto_correlation_cesaro_zero_of_condExp_zero
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (R : Ω → Ω)
    (hR : MeasurePreserving R ν ν) (g : Ω → ℝ) (hg : Measurable g)
    (hgb : ∀ x, ‖g x‖ ≤ 1)
    (hzero : ν[g | invariantSigma R ν] =ᵐ[ν] 0) :
    Tendsto (fun H => (∑ n ∈ Finset.range H,
      ∫ x, g x * g (R^[n + 1] x) ∂ν) / (H : ℝ)) atTop (𝓝 0) := by
  have hlim := ae_birkhoffAverage_tendsto_condExp ν R hR g hg zero_le_one
    (fun x => by simpa only [Real.norm_eq_abs] using hgb x)
  have hlim0 : ∀ᵐ x ∂ν, Tendsto (fun H => birkhoffAverage ℝ R g H (R x))
      atTop (𝓝 0) := by
    filter_upwards [hR.quasiMeasurePreserving.ae hlim,
      hR.quasiMeasurePreserving.ae hzero] with x hx hz
    simpa only [hz, Pi.zero_apply] using hx
  have hlimInt : Tendsto (fun H => ∫ x, g x * birkhoffAverage ℝ R g H (R x) ∂ν)
      atTop (𝓝 0) := by
    have hl := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
      (fun H => (hg.mul ((measurable_birkhoffAverage R hR.measurable g hg H).comp
        hR.measurable)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun H => Eventually.of_forall (fun x => by
        change ‖g x * birkhoffAverage ℝ R g H (R x)‖ ≤ 1
        rw [norm_mul]
        exact (mul_le_mul (hgb x) (by
          simpa only [Real.norm_eq_abs] using abs_birkhoffAverage_le R g zero_le_one
            (fun y => by simpa only [Real.norm_eq_abs] using hgb y) H (R x))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
      (show ∀ᵐ x ∂ν, Tendsto (fun H => g x * birkhoffAverage ℝ R g H (R x))
        atTop (𝓝 (0 : ℝ)) from by
        filter_upwards [hlim0] with x hx
        simpa only [mul_zero] using tendsto_const_nhds.mul hx)
    simpa only [integral_zero, Pi.mul_apply, Function.comp_apply] using hl
  have heq (H : ℕ) : (∫ x, g x * birkhoffAverage ℝ R g H (R x) ∂ν) =
      (∑ n ∈ Finset.range H, ∫ x, g x * g (R^[n + 1] x) ∂ν) / (H : ℝ) := by
    have hi (n : ℕ) : Integrable (fun x => g x * g (R^[n + 1] x)) ν :=
      Integrable.of_bound (hg.mul (hg.comp (hR.measurable.iterate (n + 1)))).aestronglyMeasurable 1
        (Eventually.of_forall (fun x => by
          rw [norm_mul]
          exact (mul_le_mul (hgb _) (hgb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
    have hfun : (fun x => g x * birkhoffAverage ℝ R g H (R x)) =
        fun x => (H : ℝ)⁻¹ * ∑ n ∈ Finset.range H, g x * g (R^[n + 1] x) := by
      funext x
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul,
        Function.iterate_succ_apply, ← Finset.mul_sum]
      ring
    rw [hfun, integral_const_mul, integral_finsetSum (Finset.range H) (fun n _ => hi n)]
    ring
  simpa only [heq] using hlimInt

section RelativeSquare

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

theorem relativeJoining_tensor_selfCorrelation_eq
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (g : X → ℝ) (hg : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1)
    (n : ℕ) :
    (∫ xy, (g xy.1 * g xy.2) *
      ((fun w : X × X => g w.1 * g w.2) ((Prod.map T T)^[n] xy))
      ∂relativeJoining μ μ π π) = correlationSquare μ π T g (n : ℤ) := by
  let ρ := relativeJoining μ μ π π
  letI : IsProbabilityMeasure ρ := relativeJoining_isProbabilityMeasure μ μ π π hπ
  have hiter (k : ℕ) (xy : X × X) :
      (Prod.map T T)^[k] xy = (T^[k] xy.1, T^[k] xy.2) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, Prod.map_apply]
  let q : X → ℝ := fun x => g (integerIterate T (n : ℤ) x) * g x
  have hqm : Measurable q := (hg.comp (measurable_integerIterate T n)).mul hg
  have hqb : ∀ x, ‖q x‖ ≤ 1 := fun x => by
    rw [norm_mul]
    exact (mul_le_mul (hgb _) (hgb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hi : Integrable (fun xy : X × X => q xy.1 * q xy.2) ρ :=
    Integrable.of_bound ((hqm.comp measurable_fst).mul
      (hqm.comp measurable_snd)).aestronglyMeasurable 1
      (Eventually.of_forall (fun xy => by
        rw [norm_mul]
        exact (mul_le_mul (hqb _) (hqb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  calc
    _ = ∫ xy, q xy.1 * q xy.2 ∂ρ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun xy => by
        dsimp only
        rw [hiter]
        dsimp only [q]
        simp only [integerIterate_ofNat]
        ring)
    _ = ∫ z, (∫ x, q x ∂conditionalLaw μ π z) *
        (∫ x, q x ∂conditionalLaw μ π z) ∂μ.map π :=
      relativeJoining_integral_mul μ μ π π q q hi
    _ = _ := by simp only [correlationSquare, correlation, factorAverage, q, pow_two]

theorem relativeWeaklyMixing_of_preserving_squareInvariantDescent
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X)
    (hT2 : MeasurePreserving (Prod.map T T) (relativeJoining μ μ π π)
      (relativeJoining μ μ π π))
    (hdesc : SquareInvariantDescent μ π T) :
    DistalModel.RelativeWeaklyMixing μ π T := by
  intro g hg hgb hcenter
  let ρ := relativeJoining μ μ π π
  letI : IsProbabilityMeasure ρ := relativeJoining_isProbabilityMeasure μ μ π π hπ
  let P : X × X → Z := fun xy => π xy.1
  have hP : Measurable P := hπ.comp measurable_fst
  let G : X × X → ℝ := fun xy => g xy.1 * g xy.2
  have hGm : Measurable G := (hg.comp measurable_fst).mul (hg.comp measurable_snd)
  have hGb : ∀ xy, ‖G xy‖ ≤ 1 := fun xy => by
    rw [norm_mul]
    exact (mul_le_mul (hgb _) (hgb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hbase : ρ[G | (inferInstance : MeasurableSpace Z).comap P] =ᵐ[ρ] 0 := by
    have hce := relativeJoining_condExp_mul_of_bound μ μ π π hπ hπ rfl
      hg.stronglyMeasurable hg.stronglyMeasurable zero_le_one hgb hgb
    have hmap : MeasurePreserving P ρ (μ.map π) :=
      ⟨hP, relativeJoining_map_factor μ μ π π hπ⟩
    filter_upwards [hce, hmap.quasiMeasurePreserving.ae hcenter] with xy hxy hz
    rw [hxy]
    change factorAverage μ π g (P xy) * factorAverage μ π g (P xy) = 0
    simp only [hz, Pi.zero_apply, zero_mul]
  have hzero : ρ[G | invariantSigma (Prod.map T T) ρ] =ᵐ[ρ] 0 := by
    apply condExp_invariant_eq_zero_of_base_descent ρ P hP (Prod.map T T) hT2
      ?_ G hGm hGb hbase
    intro F hF hFinv
    exact hdesc F hF hFinv
  have hlim := tendsto_correlation_cesaro_zero_of_condExp_zero ρ (Prod.map T T)
    hT2 G hGm hGb hzero
  simpa only [G, ρ, relativeJoining_tensor_selfCorrelation_eq μ π hπ T g hg hgb] using hlim

theorem relativeWeaklyMixing_of_squareInvariantDescent
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hsem : Function.Semiconj π T S) (hdesc : SquareInvariantDescent μ π T) :
    DistalModel.RelativeWeaklyMixing μ π T :=
  relativeWeaklyMixing_of_preserving_squareInvariantDescent μ π hπ T
    (relativeJoining_measurePreserving μ μ π π hπ hπ rfl T T S hT hT
      (Eventually.of_forall hsem) (Eventually.of_forall hsem)) hdesc

end RelativeSquare

end LinearPointwiseFull.RelativeMixingFromDescent

module

public import LinearPointwiseFull.ConditionalSpectralFamily
public import LinearPointwiseFull.RankBessel
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Measurable Gram--Schmidt representatives on conditional fibres

The construction retains zero residuals. Thus it is a finite deterministic
recursion, with no selection of a basis from a variable Hilbert space.
Its nonzero normalized vectors are the usual orthonormal family on each
fibre, and its span is exactly the span of the original actual L² vectors.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open scoped BigOperators ENNReal InnerProductSpace

namespace LinearPointwiseFull.ConditionalGramSchmidt

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {m : ℕ}

noncomputable def coefficient (κ : Kernel Z X) (f g : X → ℝ) (z : Z) : ℝ :=
  (∫ x, f x * g x ∂κ z) / (∫ x, f x ^ 2 ∂κ z)

noncomputable def residual (κ : Kernel Z X) (π : X → Z)
    (v : Fin m → X → ℝ) (n : Fin m) (x : X) : ℝ :=
  v n x - ∑ i : Finset.Iio n,
    coefficient κ (residual κ π v i) (v n) (π x) * residual κ π v i x
termination_by n.val
decreasing_by
  all_goals
    have hi : (i : Fin m) < n := Finset.mem_Iio.mp i.property
    exact hi

theorem residual_eq (κ : Kernel Z X) (π : X → Z)
    (v : Fin m → X → ℝ) (n : Fin m) :
    residual κ π v n = fun x => v n x - ∑ i : Finset.Iio n,
      coefficient κ (residual κ π v i) (v n) (π x) * residual κ π v i x := by
  funext x
  rw [residual]

theorem measurable_coefficient (κ : Kernel Z X) (f g : X → ℝ)
    (hf : Measurable f) (hg : Measurable g) : Measurable (coefficient κ f g) := by
  exact ((hf.mul hg).stronglyMeasurable.integral_kernel.measurable).div
    ((hf.pow_const 2).stronglyMeasurable.integral_kernel.measurable)

theorem measurable_residual (κ : Kernel Z X) (π : X → Z) (hπ : Measurable π)
    (v : Fin m → X → ℝ) (hv : ∀ i, Measurable (v i)) (n : Fin m) :
    Measurable (residual κ π v n) := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    rw [residual_eq]
    apply (hv n).sub
    apply Finset.measurable_sum
    intro i _
    have hi := ih i (Finset.mem_Iio.mp i.property)
    exact ((measurable_coefficient κ _ _ hi (hv n)).comp hπ).mul hi

noncomputable def normalized (κ : Kernel Z X) (π : X → Z)
    (v : Fin m → X → ℝ) (n : Fin m) (x : X) : ℝ :=
  (Real.sqrt (∫ y, residual κ π v n y ^ 2 ∂κ (π x)))⁻¹ * residual κ π v n x

theorem measurable_normalized (κ : Kernel Z X) (π : X → Z) (hπ : Measurable π)
    (v : Fin m → X → ℝ) (hv : ∀ i, Measurable (v i)) (n : Fin m) :
    Measurable (normalized κ π v n) := by
  have hr := measurable_residual κ π hπ v hv n
  exact (((hr.pow_const 2).stronglyMeasurable.integral_kernel.measurable.comp hπ).sqrt.inv).mul hr

theorem coefficient_eq_inner_div (κ : Kernel Z X) (f g : X → ℝ) (z : Z)
    (hf : MemLp f 2 (κ z)) (hg : MemLp g 2 (κ z)) :
    coefficient κ f g z =
      ⟪hf.toLp f, hg.toLp g⟫_ℝ / ‖hf.toLp f‖ ^ 2 := by
  rw [RankBessel.inner_toLp_eq_integral hf hg, RankBessel.norm_toLp_sq hf]
  rfl

/-- The globally measurable residual represents the actual Gram--Schmidt
vector on every fibre on which the factor map is constant almost everywhere. -/
theorem residual_ae_gramSchmidt (κ : Kernel Z X) (π : X → Z)
    (v : Fin m → X → ℝ) (z : Z)
    (hsupport : ∀ᵐ x ∂κ z, π x = z) (hv : ∀ i, MemLp (v i) 2 (κ z)) (n : Fin m) :
    ⇑(gramSchmidt ℝ (fun i => (hv i).toLp (v i)) n) =ᵐ[κ z] residual κ π v n := by
  let V : Fin m → Lp ℝ 2 (κ z) := fun i => (hv i).toLp (v i)
  change ⇑(gramSchmidt ℝ V n) =ᵐ[κ z] _
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    have hri (i : Finset.Iio n) :
        MemLp (residual κ π v i) 2 (κ z) :=
      (Lp.memLp (gramSchmidt ℝ V i)).ae_eq (ih i (Finset.mem_Iio.mp i.property))
    have heqi (i : Finset.Iio n) :
        (hri i).toLp (residual κ π v i) = gramSchmidt ℝ V i := by
      apply Lp.ext
      exact (hri i).coeFn_toLp.trans (ih i (Finset.mem_Iio.mp i.property)).symm
    have hc (i : Finset.Iio n) : coefficient κ (residual κ π v i) (v n) z =
        ⟪gramSchmidt ℝ V i, V n⟫_ℝ / ‖gramSchmidt ℝ V i‖ ^ 2 := by
      rw [coefficient_eq_inner_div κ _ _ z (hri i) (hv n), heqi i]
    let c : Finset.Iio n → ℝ := fun i => coefficient κ (residual κ π v i) (v n) z
    have hgs : gramSchmidt ℝ V n = V n - ∑ i : Finset.Iio n, c i • gramSchmidt ℝ V i := by
      rw [gramSchmidt]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Submodule.starProjection_singleton]
      rw [show c i = _ from hc i]
      rfl
    have hsmul : ∀ᵐ x ∂κ z, ∀ i : Finset.Iio n,
        (c i • gramSchmidt ℝ V i : Lp ℝ 2 (κ z)) x = c i * residual κ π v i x := by
      apply eventually_all.mpr
      intro i
      filter_upwards [Lp.coeFn_smul (c i) (gramSchmidt ℝ V i),
        ih i (Finset.mem_Iio.mp i.property)] with x hx hi
      simpa only [Pi.smul_apply, smul_eq_mul, hi] using hx
    have hsum := Lp.coeFn_fun_finsetSum Finset.univ
      (fun i : Finset.Iio n => c i • gramSchmidt ℝ V i)
    have hsub := Lp.coeFn_sub (V n)
      (∑ i : Finset.Iio n, c i • gramSchmidt ℝ V i)
    filter_upwards [hsupport, hsmul, hsum, hsub, (hv n).coeFn_toLp] with x hx hs hsumx hsubx hvx
    rw [hgs, hsubx]
    change V n x - (∑ i : Finset.Iio n, c i • gramSchmidt ℝ V i : Lp ℝ 2 (κ z)) x = _
    rw [show V n x = v n x from hvx, hsumx]
    rw [residual]
    simp only [hs, hx, c]

theorem residual_toLp (κ : Kernel Z X) (π : X → Z)
    (v : Fin m → X → ℝ) (z : Z)
    (hsupport : ∀ᵐ x ∂κ z, π x = z) (hv : ∀ i, MemLp (v i) 2 (κ z)) (n : Fin m) :
    ∃ hmem : MemLp (residual κ π v n) 2 (κ z),
      hmem.toLp (residual κ π v n) = gramSchmidt ℝ (fun i => (hv i).toLp (v i)) n := by
  have heq := residual_ae_gramSchmidt κ π v z hsupport hv n
  have hmem := (Lp.memLp (gramSchmidt ℝ (fun i => (hv i).toLp (v i)) n)).ae_eq heq
  refine ⟨hmem, ?_⟩
  exact Lp.ext (hmem.coeFn_toLp.trans heq.symm)

theorem normalized_ae_gramSchmidtNormed (κ : Kernel Z X) (π : X → Z)
    (v : Fin m → X → ℝ) (z : Z)
    (hsupport : ∀ᵐ x ∂κ z, π x = z) (hv : ∀ i, MemLp (v i) 2 (κ z)) (n : Fin m) :
    ⇑(gramSchmidtNormed ℝ (fun i => (hv i).toLp (v i)) n) =ᵐ[κ z] normalized κ π v n := by
  let V : Fin m → Lp ℝ 2 (κ z) := fun i => (hv i).toLp (v i)
  obtain ⟨hmem, heq⟩ := residual_toLp κ π v z hsupport hv n
  have hnorm : Real.sqrt (∫ x, residual κ π v n x ^ 2 ∂κ z) = ‖gramSchmidt ℝ V n‖ := by
    rw [← RankBessel.norm_toLp_sq hmem, heq, Real.sqrt_sq (norm_nonneg _)]
  have hsmul := Lp.coeFn_smul (‖gramSchmidt ℝ V n‖⁻¹) (gramSchmidt ℝ V n)
  filter_upwards [hsupport, hsmul, residual_ae_gramSchmidt κ π v z hsupport hv n] with x hx hs hr
  change (‖gramSchmidt ℝ V n‖⁻¹ • gramSchmidt ℝ V n : Lp ℝ 2 (κ z)) x = _
  rw [hs]
  change ‖gramSchmidt ℝ V n‖⁻¹ * gramSchmidt ℝ V n x = _
  rw [hr]
  simp only [normalized, hx, hnorm]

theorem normalized_toLp (κ : Kernel Z X) (π : X → Z)
    (v : Fin m → X → ℝ) (z : Z)
    (hsupport : ∀ᵐ x ∂κ z, π x = z) (hv : ∀ i, MemLp (v i) 2 (κ z)) (n : Fin m) :
    ∃ hmem : MemLp (normalized κ π v n) 2 (κ z),
      hmem.toLp (normalized κ π v n) =
        gramSchmidtNormed ℝ (fun i => (hv i).toLp (v i)) n := by
  have heq := normalized_ae_gramSchmidtNormed κ π v z hsupport hv n
  have hmem := (Lp.memLp (gramSchmidtNormed ℝ (fun i => (hv i).toLp (v i)) n)).ae_eq heq
  refine ⟨hmem, ?_⟩
  exact Lp.ext (hmem.coeFn_toLp.trans heq.symm)

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem gramSchmidtNormed_inner_eq_zero (v : Fin m → H) {i j : Fin m} (hij : i ≠ j) :
    ⟪gramSchmidtNormed ℝ v i, gramSchmidtNormed ℝ v j⟫_ℝ = 0 := by
  simp only [gramSchmidtNormed, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, gramSchmidt_orthogonal ℝ v hij, mul_zero]

theorem sum_norm_gramSchmidtNormed_sq_le_finrank (v : Fin m → H) :
    ∑ i, ‖gramSchmidtNormed ℝ v i‖ ^ 2 ≤
      (Module.finrank ℝ (Submodule.span ℝ (Set.range v)) : ℝ) := by
  classical
  let V := Submodule.span ℝ (Set.range v)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let e := gramSchmidtNormed ℝ v
  have he_mem (i : Fin m) : e i ∈ V := by
    have hspan : Submodule.span ℝ (Set.range e) = V :=
      (span_gramSchmidtNormed_range v).trans (span_gramSchmidt ℝ v)
    rw [← hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  let J := { i : Fin m // e i ≠ 0 }
  let eV : J → V := fun i => ⟨e i, he_mem i⟩
  have ho : Orthonormal ℝ eV := by
    exact gramSchmidtNormed_orthonormal' v
  have hcard : Fintype.card J ≤ Module.finrank ℝ V :=
    ho.linearIndependent.fintype_card_le_finrank
  have he_norm (i : Fin m) : ‖e i‖ ^ 2 = if e i = 0 then 0 else 1 := by
    split_ifs with hi
    · simp [hi]
    · rw [gramSchmidtNormed_unit_length' hi]
      norm_num
  calc
    _ = (Fintype.card J : ℝ) := by
      change (∑ i, ‖e i‖ ^ 2) = _
      simp only [he_norm]
      simp only [J, Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (Module.finrank ℝ V : ℝ) := by exact_mod_cast hcard

theorem sum_inner_gramSchmidtNormed_smul (v : Fin m → H) (n : Fin m) :
    ∑ i, ⟪gramSchmidtNormed ℝ v i, v n⟫_ℝ • gramSchmidtNormed ℝ v i = v n := by
  classical
  let e := gramSchmidtNormed ℝ v
  have hn : v n ∈ Submodule.span ℝ (Set.range e) := by
    rw [show Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range v) from
      (span_gramSchmidtNormed_range v).trans (span_gramSchmidt ℝ v)]
    exact Submodule.subset_span ⟨n, rfl⟩
  have hf : ∀ w ∈ Submodule.span ℝ (Set.range e), ∑ i, ⟪e i, w⟫_ℝ • e i = w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      by_cases hj : e j = 0
      · simp [hj]
      · rw [Finset.sum_eq_single j]
        · rw [real_inner_self_eq_norm_sq, gramSchmidtNormed_unit_length' hj]
          simp
        · intro i _ hij
          rw [gramSchmidtNormed_inner_eq_zero v hij]
          simp
        · simp
    | zero => simp
    | add x y hx hy ihx ihy => simp only [inner_add_right, add_smul, Finset.sum_add_distrib, ihx, ihy]
    | smul c x hx ih =>
      simp only [inner_smul_right, mul_smul, ← Finset.smul_sum, ih]
  exact hf (v n) hn

theorem sum_inner_gramSchmidtNormed_sq (v : Fin m → H) (n : Fin m) :
    ∑ i, ⟪gramSchmidtNormed ℝ v i, v n⟫_ℝ ^ 2 = ‖v n‖ ^ 2 := by
  have h := congrArg (fun w => ⟪w, v n⟫_ℝ) (sum_inner_gramSchmidtNormed_smul v n)
  simpa only [sum_inner, real_inner_smul_left, ← pow_two, real_inner_self_eq_norm_sq] using h

end Hilbert

noncomputable def frameEnergy (κ : Kernel Z X) (π : X → Z)
    (v : Fin m → X → ℝ) (x : X) : ℝ := ∑ i, normalized κ π v i x ^ 2

theorem frameEnergy_nonneg (κ : Kernel Z X) (π : X → Z)
    (v : Fin m → X → ℝ) (x : X) : 0 ≤ frameEnergy κ π v x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem measurable_frameEnergy (κ : Kernel Z X) (π : X → Z) (hπ : Measurable π)
    (v : Fin m → X → ℝ) (hv : ∀ i, Measurable (v i)) :
    Measurable (frameEnergy κ π v) :=
  Finset.measurable_sum _ (fun i _ => (measurable_normalized κ π hπ v hv i).pow_const 2)

theorem frameEnergy_integrable (κ : Kernel Z X) (π : X → Z)
    (v : Fin m → X → ℝ) (z : Z)
    (hsupport : ∀ᵐ x ∂κ z, π x = z) (hv : ∀ i, MemLp (v i) 2 (κ z)) :
    Integrable (frameEnergy κ π v) (κ z) := by
  apply integrable_finsetSum
  intro i _
  exact (normalized_toLp κ π v z hsupport hv i).choose.integrable_sq

theorem integral_frameEnergy_le_finrank (κ : Kernel Z X) (π : X → Z)
    (v : Fin m → X → ℝ) (z : Z)
    (hsupport : ∀ᵐ x ∂κ z, π x = z) (hv : ∀ i, MemLp (v i) 2 (κ z)) :
    (∫ x, frameEnergy κ π v x ∂κ z) ≤
      (Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (hv i).toLp (v i))) : ℝ) := by
  let V := fun i => (hv i).toLp (v i)
  calc
    _ = ∑ i, ‖gramSchmidtNormed ℝ V i‖ ^ 2 := by
      change (∫ x, ∑ i, normalized κ π v i x ^ 2 ∂κ z) = _
      rw [integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro i _
        obtain ⟨hm, heq⟩ := normalized_toLp κ π v z hsupport hv i
        rw [← RankBessel.norm_toLp_sq hm, heq]
      · intro i _
        exact (normalized_toLp κ π v z hsupport hv i).choose.integrable_sq
    _ ≤ _ := sum_norm_gramSchmidtNormed_sq_le_finrank V

theorem ae_sq_le_norm_sq_mul_frameEnergy (κ : Kernel Z X) (π : X → Z)
    (v : Fin m → X → ℝ) (z : Z)
    (hsupport : ∀ᵐ x ∂κ z, π x = z) (hv : ∀ i, MemLp (v i) 2 (κ z)) (n : Fin m) :
    ∀ᵐ x ∂κ z, (v n x) ^ 2 ≤ ‖(hv n).toLp (v n)‖ ^ 2 * frameEnergy κ π v x := by
  let V := fun i => (hv i).toLp (v i)
  let e := gramSchmidtNormed ℝ V
  let a := fun i => ⟪e i, V n⟫_ℝ
  have hsmul : ∀ᵐ x ∂κ z, ∀ i : Fin m,
      (a i • e i : Lp ℝ 2 (κ z)) x = a i * normalized κ π v i x := by
    apply eventually_all.mpr
    intro i
    filter_upwards [Lp.coeFn_smul (a i) (e i),
      normalized_ae_gramSchmidtNormed κ π v z hsupport hv i] with x hx hi
    change e i x = normalized κ π v i x at hi
    simpa only [Pi.smul_apply, smul_eq_mul, hi] using hx
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin m => a i • e i)
  have hrepr : ∑ i : Fin m, a i • e i = V n := sum_inner_gramSchmidtNormed_smul V n
  have ha : ∑ i : Fin m, a i ^ 2 = ‖V n‖ ^ 2 := sum_inner_gramSchmidtNormed_sq V n
  filter_upwards [hsmul, hsum, (hv n).coeFn_toLp] with x hs hsumx hvx
  have hx : ∑ i : Fin m, a i * normalized κ π v i x = v n x := by
    rw [hrepr] at hsumx
    simpa only [hs, show V n x = v n x from hvx] using hsumx.symm
  calc
    (v n x) ^ 2 = (∑ i : Fin m, a i * normalized κ π v i x) ^ 2 := by rw [hx]
    _ ≤ (∑ i : Fin m, a i ^ 2) * ∑ i : Fin m, normalized κ π v i x ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i => normalized κ π v i x)
    _ = ‖(hv n).toLp (v n)‖ ^ 2 * frameEnergy κ π v x := by rw [ha]; rfl

theorem ae_sq_le_frameEnergy (κ : Kernel Z X) (π : X → Z)
    (v : Fin m → X → ℝ) (z : Z)
    (hsupport : ∀ᵐ x ∂κ z, π x = z) (hv : ∀ i, MemLp (v i) 2 (κ z))
    (hnorm : ∀ i, ‖(hv i).toLp (v i)‖ ≤ 1) :
    ∀ᵐ x ∂κ z, ∀ i, (v i x) ^ 2 ≤ frameEnergy κ π v x := by
  apply eventually_all.mpr
  intro i
  filter_upwards [ae_sq_le_norm_sq_mul_frameEnergy κ π v z hsupport hv i] with x hx
  have hsq : ‖(hv i).toLp (v i)‖ ^ 2 ≤ 1 := by nlinarith [hnorm i, norm_nonneg ((hv i).toLp (v i))]
  exact hx.trans ((mul_le_mul_of_nonneg_right hsq (frameEnergy_nonneg κ π v x)).trans_eq (one_mul _))

end LinearPointwiseFull.ConditionalGramSchmidt

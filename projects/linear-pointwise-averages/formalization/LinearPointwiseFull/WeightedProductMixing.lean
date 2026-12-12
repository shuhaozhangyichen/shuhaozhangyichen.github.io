module

public import LinearPointwiseFull.FiniteProductInvariantDescent

/-!
# Base-weighted finite conditional products

The common parameter is allowed to move.  Its two factors in a correlation
are bounded by one; they do not have to be invariant.  This gives the actual
correlation-energy bound needed for parameter rectangles in the density step.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace LinearPointwiseFull.WeightedProductMixing

open ConditionalJoinings ConditionalCorrelation ConditionalBessel SelectedExtension
  InvariantVanishing FlowMean ProductInvariantVanishing AEFactorDynamics
  FiniteProductInvariantDescent RelativeWeakMixingDescent

noncomputable def weightedTensor {ι X Ω B : Type*} [Fintype ι]
    (P : Ω → B) (p : ι → Ω → X) (Φ : B → ℝ) (f : ι → X → ℝ) (ω : Ω) : ℝ :=
  Φ (P ω) * tensor p f ω

theorem measurable_weightedTensor
    {ι X Ω B : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
    (P : Ω → B) (p : ι → Ω → X) (Φ : B → ℝ) (f : ι → X → ℝ)
    (hP : Measurable P) (hp : ∀ i, Measurable (p i))
    (hΦ : Measurable Φ) (hf : ∀ i, Measurable (f i)) :
    Measurable (weightedTensor P p Φ f) :=
  (hΦ.comp hP).mul (measurable_tensor p f hp hf)

theorem norm_weightedTensor_le_one
    {ι X Ω B : Type*} [Fintype ι]
    (P : Ω → B) (p : ι → Ω → X) (Φ : B → ℝ) (f : ι → X → ℝ)
    (hΦb : ∀ z, ‖Φ z‖ ≤ 1) (hfb : ∀ i x, ‖f i x‖ ≤ 1) (ω : Ω) :
    ‖weightedTensor P p Φ f ω‖ ≤ 1 := by
  rw [weightedTensor, norm_mul]
  exact (mul_le_mul (hΦb _) (norm_tensor_le_one p f hfb ω)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem weightedTensor_correlation_sq_le_coordinate
    {ι X Z Ω B : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Ω] [Nonempty Ω]
    (μ : Measure X) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Z) (P : Ω → B) (hP : Measurable P)
    (p : ι → Ω → X) (b : ι → B → Z) (hp : ∀ i, Measurable (p i))
    (hb : ∀ i, MeasurePreserving (b i) (ν.map P) (μ.map π))
    (hproduct : ∀ᵐ z ∂ν.map P,
      (conditionalLaw ν P z).map (fun ω i => p i ω) =
        Measure.pi (fun i => conditionalLaw μ π (b i z)))
    (R : Ω → Ω) (hR : MeasurePreserving R ν ν) (S : B → B) (hS : Measurable S)
    (hPS : P ∘ R =ᵐ[ν] S ∘ P) (T : X ≃ᵐ X) (k : ι → ℤ)
    (hsem : ∀ i, (p i ∘ R) =ᵐ[ν] (integerIterate T (k i) ∘ p i))
    (Φ : B → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ z, ‖Φ z‖ ≤ 1)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i x, ‖f i x‖ ≤ 1)
    (j : ι) (n : ℕ) :
    (∫ ω, weightedTensor P p Φ f ω * weightedTensor P p Φ f (R^[n] ω) ∂ν)^2 ≤
      correlationSquare μ π T (f j) (k j * (n : ℤ)) := by
  let F : Ω → ℝ := tensor p f
  let Q : Ω → ℝ := fun ω => F (R^[n] ω) * F ω
  let A : B → ℝ := factorAverage ν P Q
  let W : B → ℝ := fun z => Φ z * Φ (S^[n] z)
  let D : B → ℝ := fun z => W z * A z
  have hFm : Measurable F := measurable_tensor p f hp hf
  have hFb : ∀ ω, ‖F ω‖ ≤ 1 := norm_tensor_le_one p f hfb
  have hQm : StronglyMeasurable Q :=
    ((hFm.comp (hR.measurable.iterate n)).mul hFm).stronglyMeasurable
  have hQb : ∀ ω, ‖Q ω‖ ≤ 1 := fun ω => by
    rw [norm_mul]
    exact (mul_le_mul (hFb _) (hFb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hQi : Integrable Q ν :=
    Integrable.of_bound hQm.aestronglyMeasurable 1 (Eventually.of_forall hQb)
  have hAm : StronglyMeasurable A := stronglyMeasurable_factorAverage ν P hQm
  have hAb : ∀ z, ‖A z‖ ≤ 1 := norm_factorAverage_le ν P hQb
  have hWm : StronglyMeasurable W := (hΦ.mul (hΦ.comp (hS.iterate n))).stronglyMeasurable
  have hWb : ∀ z, ‖W z‖ ≤ 1 := fun z => by
    rw [norm_mul]
    exact (mul_le_mul (hΦb _) (hΦb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hDm : StronglyMeasurable D := hWm.mul hAm
  have hDb : ∀ z, ‖D z‖ ≤ 1 := fun z => by
    rw [norm_mul]
    exact (mul_le_mul (hWb _) (hAb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hDLp : MemLp D 2 (ν.map P) :=
    MemLp.of_bound hDm.aestronglyMeasurable 1 (Eventually.of_forall hDb)
  have hWQi : Integrable (fun ω => W (P ω) * Q ω) ν :=
    Integrable.of_bound ((hWm.comp_measurable hP).mul hQm).aestronglyMeasurable 1
      (Eventually.of_forall (fun ω => by
        rw [norm_mul]
        exact (mul_le_mul (hWb _) (hQb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  have heq : (∫ ω, weightedTensor P p Φ f ω * weightedTensor P p Φ f (R^[n] ω) ∂ν) =
      ∫ z, D z ∂ν.map P := by
    calc
      _ = ∫ ω, W (P ω) * Q ω ∂ν := by
        apply integral_congr_ae
        filter_upwards [ae_semiconj_iterate ν R hR S P hPS n] with ω hω
        dsimp only [weightedTensor, W, Q, F]
        change P (R^[n] ω) = S^[n] (P ω) at hω
        rw [hω]
        ring
      _ = _ := weighted_factorAverage ν P hP hQm hQi hWm hWQi
  have hfac := AEProductInvariantVanishing.factorAverage_tensor_correlation_eq
    μ ν π P hP p b hp hproduct R hR T k hsem f hf n
  have hpt : ∀ᵐ z ∂ν.map P, (D z)^2 ≤
      (correlation μ π T (f j) (k j * (n : ℤ)) (b j z))^2 := by
    filter_upwards [hfac] with z hz
    have hDA : ‖D z‖ ≤ ‖A z‖ := by
      change ‖W z * A z‖ ≤ ‖A z‖
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hWb z) (norm_nonneg _)).trans_eq (one_mul _)
    have hDA2 : (D z)^2 ≤ (A z)^2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg (D z)) (norm_nonneg (A z))).mpr hDA
    apply hDA2.trans
    change A z = _ at hz
    rw [hz]
    exact prod_sq_le_coordinate _ (fun i => norm_correlation_le_one μ π T (hfb i) _ _) j
  have hlefti : Integrable (fun z => (D z)^2) (ν.map P) :=
    (memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).mp hDLp
  have hrightm : StronglyMeasurable (fun z =>
      (correlation μ π T (f j) (k j * (n : ℤ)) (b j z))^2) :=
    ((stronglyMeasurable_correlation μ π T (hf j).stronglyMeasurable _).comp_measurable
      (hb j).measurable).pow 2
  have hrighti : Integrable (fun z =>
      (correlation μ π T (f j) (k j * (n : ℤ)) (b j z))^2) (ν.map P) :=
    Integrable.of_bound hrightm.aestronglyMeasurable 1 (Eventually.of_forall (fun z => by
      have h := norm_correlation_le_one μ π T (hfb j) (k j * (n : ℤ)) (b j z)
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow 2)))
  have hmap : (∫ z, (correlation μ π T (f j) (k j * (n : ℤ)) (b j z))^2 ∂ν.map P) =
      correlationSquare μ π T (f j) (k j * (n : ℤ)) := by
    have hm := integral_map (μ := ν.map P)
      (f := fun z => (correlation μ π T (f j) (k j * (n : ℤ)) z)^2)
      (hb j).measurable.aemeasurable
      ((stronglyMeasurable_correlation μ π T (hf j).stronglyMeasurable _).pow 2).aestronglyMeasurable
    rw [(hb j).map_eq] at hm
    exact hm.symm
  rw [heq]
  exact (sq_integral_le_integral_sq (ν.map P) hDLp).trans
    ((integral_mono_ae hlefti hrighti hpt).trans_eq hmap)

theorem condExp_weightedTensor_eq_zero_of_coordinate_energy
    {ι X Z Ω B : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Ω] [Nonempty Ω]
    (μ : Measure X) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Z) (P : Ω → B) (hP : Measurable P)
    (p : ι → Ω → X) (b : ι → B → Z) (hp : ∀ i, Measurable (p i))
    (hb : ∀ i, MeasurePreserving (b i) (ν.map P) (μ.map π))
    (hproduct : ∀ᵐ z ∂ν.map P,
      (conditionalLaw ν P z).map (fun ω i => p i ω) =
        Measure.pi (fun i => conditionalLaw μ π (b i z)))
    (R : Ω → Ω) (hR : MeasurePreserving R ν ν) (S : B → B) (hS : Measurable S)
    (hPS : P ∘ R =ᵐ[ν] S ∘ P) (T : X ≃ᵐ X) (k : ι → ℤ)
    (hsem : ∀ i, (p i ∘ R) =ᵐ[ν] (integerIterate T (k i) ∘ p i))
    (Φ : B → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ z, ‖Φ z‖ ≤ 1)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i x, ‖f i x‖ ≤ 1)
    (j : ι)
    (hmix : Tendsto (fun H => (∑ n ∈ Finset.range H,
      correlationSquare μ π T (f j) (k j * (n + 1 : ℕ))) / (H : ℝ)) atTop (𝓝 0)) :
    ν[weightedTensor P p Φ f | invariantSigma R ν] =ᵐ[ν] 0 := by
  apply condExp_invariant_eq_zero_of_correlation_cesaro ν R hR (weightedTensor P p Φ f)
    (measurable_weightedTensor P p Φ f hP hp hΦ hf) zero_le_one
    (fun ω => by simpa only [Real.norm_eq_abs] using norm_weightedTensor_le_one P p Φ f hΦb hfb ω)
  exact tendsto_cesaro_zero_of_square_majorant
    (fun n => ∫ ω, weightedTensor P p Φ f ω * weightedTensor P p Φ f (R^[n] ω) ∂ν)
    (fun n => correlationSquare μ π T (f j) (k j * (n : ℤ)))
    (fun n => weightedTensor_correlation_sq_le_coordinate μ ν π P hP p b hp hb hproduct
      R hR S hS hPS T k hsem Φ hΦ hΦb f hf hfb j n) hmix

theorem condExp_weightedTensor_eq_of_centered_coordinate_tests
    {ι X Ω B : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
    (ν : Measure Ω) [IsFiniteMeasure ν] (P : Ω → B) (hP : Measurable P)
    (p : ι → Ω → X) (hp : ∀ i, Measurable (p i)) (R : Ω → Ω)
    (Φ : B → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ z, ‖Φ z‖ ≤ 1)
    (u m : ι → X → ℝ) (hu : ∀ i, Measurable (u i)) (hm : ∀ i, Measurable (m i))
    (hub : ∀ i x, ‖u i x‖ ≤ 1) (hmb : ∀ i x, ‖m i x‖ ≤ 1)
    (hcenter : ∀ i x, ‖(u i - m i) x‖ ≤ 1)
    (hkill : ∀ (f : ι → X → ℝ), (∀ i, Measurable (f i)) →
      (∀ i x, ‖f i x‖ ≤ 1) → ∀ j, f j = u j - m j →
      ν[weightedTensor P p Φ f | invariantSigma R ν] =ᵐ[ν] 0) :
    ν[weightedTensor P p Φ u | invariantSigma R ν] =ᵐ[ν]
      ν[weightedTensor P p Φ m | invariantSigma R ν] := by
  classical
  let v : Finset ι → ι → X → ℝ := fun s i => if i ∈ s then m i else u i
  have hvm (s : Finset ι) : ∀ i, Measurable (v s i) := by
    intro i; dsimp only [v]; split_ifs <;> first | exact hm i | exact hu i
  have hvb (s : Finset ι) : ∀ i x, ‖v s i x‖ ≤ 1 := by
    intro i x; dsimp only [v]; split_ifs <;> first | exact hmb i x | exact hub i x
  have hvi (s : Finset ι) : Integrable (weightedTensor P p Φ (v s)) ν :=
    Integrable.of_bound (measurable_weightedTensor P p Φ (v s) hP hp hΦ (hvm s)).aestronglyMeasurable 1
      (Eventually.of_forall (norm_weightedTensor_le_one P p Φ (v s) hΦb (hvb s)))
  have hreplace : ∀ s : Finset ι, ν[weightedTensor P p Φ u | invariantSigma R ν] =ᵐ[ν]
      ν[weightedTensor P p Φ (v s) | invariantSigma R ν] := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have he : v ∅ = u := by funext i; simp [v]
      rw [he]
    | @insert j s hj ih =>
      let d : ι → X → ℝ := fun i => if i = j then u i - m i else v s i
      have hdm : ∀ i, Measurable (d i) := by
        intro i; dsimp only [d]; split_ifs <;> first | exact (hu i).sub (hm i) | exact hvm s i
      have hdb : ∀ i x, ‖d i x‖ ≤ 1 := by
        intro i x; dsimp only [d]; split_ifs <;> first | exact hcenter i x | exact hvb s i x
      have hd : ν[weightedTensor P p Φ d | invariantSigma R ν] =ᵐ[ν] 0 :=
        hkill d hdm hdb j (by simp [d])
      have hdiff : tensor p (v s) - tensor p (v (insert j s)) = tensor p d := by
        rw [tensor_sub_eq_tensor_of_eq_off_coordinate p (v s) (v (insert j s)) j (by
          intro i hij; simp only [v, Finset.mem_insert, hij, false_or])]
        congr 1
        funext i
        by_cases hij : i = j
        · subst i; simp [d, v, hj]
        · simp only [d, if_neg hij]
      have hwdiff : weightedTensor P p Φ (v s) - weightedTensor P p Φ (v (insert j s)) =
          weightedTensor P p Φ d := by
        funext ω
        simpa only [Pi.sub_apply, weightedTensor, mul_sub] using
          congrArg (fun x => Φ (P ω) * x) (congrFun hdiff ω)
      have hce := condExp_sub (hvi s) (hvi (insert j s)) (invariantSigma R ν)
      rw [hwdiff] at hce
      filter_upwards [ih, hce, hd] with ω hω hceω hdω
      rw [hω]
      exact sub_eq_zero.mp (by simpa only [Pi.sub_apply, Pi.zero_apply, hdω] using hceω.symm)
  have he : v Finset.univ = m := by funext i; simp [v]
  simpa only [he] using hreplace Finset.univ

theorem condExp_centered_weightedTensor_eq_zero
    {ι X Z Ω B : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
    [StandardBorelSpace Ω] [Nonempty Ω]
    (μ : Measure X) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Z) (hπ : Measurable π) (P : Ω → B) (hP : Measurable P)
    (p : ι → Ω → X) (b : ι → B → Z) (hp : ∀ i, Measurable (p i))
    (hb : ∀ i, MeasurePreserving (b i) (ν.map P) (μ.map π))
    (hπp : ∀ i, π ∘ p i =ᵐ[ν] b i ∘ P)
    (hproduct : ∀ᵐ z ∂ν.map P,
      (conditionalLaw ν P z).map (fun ω i => p i ω) =
        Measure.pi (fun i => conditionalLaw μ π (b i z)))
    (R : Ω → Ω) (hR : MeasurePreserving R ν ν) (S : B → B) (hS : Measurable S)
    (hPS : P ∘ R =ᵐ[ν] S ∘ P) (T : X ≃ᵐ X) (k : ι → ℤ)
    (hsem : ∀ i, (p i ∘ R) =ᵐ[ν] (integerIterate T (k i) ∘ p i))
    (hmix : ∀ i, HasRelativeCorrelationDecay μ π T (k i))
    (Φ : B → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ z, ‖Φ z‖ ≤ 1)
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hu01 : ∀ i x, u i x ∈ Icc (0 : ℝ) 1) :
    ν[weightedTensor P p Φ u -
      ν[weightedTensor P p Φ u | (inferInstance : MeasurableSpace B).comap P] |
      invariantSigma R ν] =ᵐ[ν] 0 := by
  let m : ι → X → ℝ := fun i x => factorAverage μ π (u i) (π x)
  have hm : ∀ i, Measurable (m i) := fun i =>
    (stronglyMeasurable_factorAverage μ π (hu i).stronglyMeasurable).measurable.comp hπ
  have hub : ∀ i x, ‖u i x‖ ≤ 1 := fun i x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu01 i x).1]
    exact (hu01 i x).2
  have hm01 : ∀ i x, m i x ∈ Icc (0 : ℝ) 1 := fun i x =>
    factorAverage_unit_interval μ π (u i) (hu i) (hu01 i) (π x)
  have hmb : ∀ i x, ‖m i x‖ ≤ 1 := fun i x => norm_factorAverage_le μ π (hub i) (π x)
  have hcenter : ∀ i x, ‖(u i - m i) x‖ ≤ 1 := by
    intro i x
    rw [Real.norm_eq_abs, Pi.sub_apply]
    exact abs_le.mpr ⟨by linarith [(hu01 i x).1, (hm01 i x).2],
      by linarith [(hu01 i x).2, (hm01 i x).1]⟩
  have hreplace : ν[weightedTensor P p Φ u | invariantSigma R ν] =ᵐ[ν]
      ν[weightedTensor P p Φ m | invariantSigma R ν] := by
    apply condExp_weightedTensor_eq_of_centered_coordinate_tests ν P hP p hp R Φ hΦ hΦb
      u m hu hm hub hmb hcenter
    intro f hf hfb j hfj
    apply condExp_weightedTensor_eq_zero_of_coordinate_energy μ ν π P hP p b hp hb hproduct
      R hR S hS hPS T k hsem Φ hΦ hΦb f hf hfb j
    rw [hfj]
    exact hmix j (u j - m j) ((hu j).sub (hm j)) (hcenter j)
      (conditional_center_condExp_zero μ π hπ (u j) (hu j) (hub j))
  have hti : Integrable (tensor p u) ν := Integrable.of_bound
    (measurable_tensor p u hp hu).aestronglyMeasurable 1
      (Eventually.of_forall (norm_tensor_le_one p u hub))
  have hwi : Integrable (weightedTensor P p Φ u) ν := Integrable.of_bound
    (measurable_weightedTensor P p Φ u hP hp hΦ hu).aestronglyMeasurable 1
      (Eventually.of_forall (norm_weightedTensor_le_one P p Φ u hΦb hub))
  have hbase : ν[weightedTensor P p Φ u | (inferInstance : MeasurableSpace B).comap P] =ᵐ[ν]
      weightedTensor P p Φ m := by
    have hfac := factorAverage_tensor_eq μ ν π P p b hp hproduct u hu
    have hfacP := ae_of_ae_map hP.aemeasurable hfac
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (hΦ.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl) :
        StronglyMeasurable[(inferInstance : MeasurableSpace B).comap P] (Φ ∘ P)) hwi hti
    filter_upwards [hpull, factorAverage_condExp ν P hP hti, hfacP, ae_all_iff.mpr hπp]
      with ω hpullω hω hfacω hπpω
    change ν[(Φ ∘ P) * tensor p u | (inferInstance : MeasurableSpace B).comap P] ω = _
    rw [hpullω]
    change Φ (P ω) * ν[tensor p u | (inferInstance : MeasurableSpace B).comap P] ω = _
    rw [hω, hfacω]
    congr 1
    unfold tensor
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (factorAverage μ π (u i)) (hπpω i).symm
  filter_upwards [condExp_sub hwi integrable_condExp (invariantSigma R ν),
    hreplace, condExp_congr_ae (m := invariantSigma R ν) hbase] with ω hω hreplaceω hbaseω
  rw [hω, Pi.sub_apply, hreplaceω, hbaseω]
  exact sub_self _

end LinearPointwiseFull.WeightedProductMixing

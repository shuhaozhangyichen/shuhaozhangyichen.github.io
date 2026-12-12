module

public import LinearPointwiseFull.CoordinateBoxDensity
public import LinearPointwiseFull.RelativeWeakMixingDescent
public import LinearPointwiseFull.AEProductInvariantVanishing

/-!
# Invariant descent for finite conditional products

Each tensor factor is replaced by its actual conditional mean, one coordinate
at a time.  The difference has a centered coordinate, so its invariant
conditional expectation vanishes by the proved correlation-energy estimate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace LinearPointwiseFull.FiniteProductInvariantDescent

open ConditionalJoinings ConditionalBessel ConditionalCorrelation SelectedExtension
  FlowMean ProductInvariantVanishing RelativeWeakMixingDescent CoordinateBoxDensity

theorem tensor_sub_eq_tensor_of_eq_off_coordinate
    {ι X Ω : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Ω → X)
    (f g : ι → X → ℝ) (j : ι) (hoff : ∀ i, i ≠ j → f i = g i) :
    tensor p f - tensor p g =
      tensor p (fun i => if i = j then f i - g i else f i) := by
  classical
  funext ω
  let d : ι → X → ℝ := fun i => if i = j then f i - g i else f i
  have hfg : (∏ i ∈ Finset.univ.erase j, f i (p i ω)) =
      ∏ i ∈ Finset.univ.erase j, g i (p i ω) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [hoff i (Finset.ne_of_mem_erase hi)]
  have hdf : (∏ i ∈ Finset.univ.erase j, d i (p i ω)) =
      ∏ i ∈ Finset.univ.erase j, f i (p i ω) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [d, if_neg (Finset.ne_of_mem_erase hi)]
  change (∏ i, f i (p i ω)) - (∏ i, g i (p i ω)) = ∏ i, d i (p i ω)
  rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (p i ω)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => g i (p i ω)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => d i (p i ω)) (Finset.mem_univ j), hdf, ← hfg]
  simp only [d, if_pos rfl, Pi.sub_apply]
  ring

theorem condExp_tensor_eq_of_centered_coordinate_tests
    {ι X Ω : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (p : ι → Ω → X)
    (hp : ∀ i, Measurable (p i)) (R : Ω → Ω)
    (u m : ι → X → ℝ) (hu : ∀ i, Measurable (u i)) (hm : ∀ i, Measurable (m i))
    (hub : ∀ i x, ‖u i x‖ ≤ 1) (hmb : ∀ i x, ‖m i x‖ ≤ 1)
    (hcenter : ∀ i x, ‖(u i - m i) x‖ ≤ 1)
    (hkill : ∀ (f : ι → X → ℝ), (∀ i, Measurable (f i)) →
      (∀ i x, ‖f i x‖ ≤ 1) → ∀ j, f j = u j - m j →
      ν[tensor p f | invariantSigma R ν] =ᵐ[ν] 0) :
    ν[tensor p u | invariantSigma R ν] =ᵐ[ν]
      ν[tensor p m | invariantSigma R ν] := by
  classical
  let v : Finset ι → ι → X → ℝ := fun s i => if i ∈ s then m i else u i
  have hvm (s : Finset ι) : ∀ i, Measurable (v s i) := by
    intro i; dsimp only [v]; split_ifs <;> first | exact hm i | exact hu i
  have hvb (s : Finset ι) : ∀ i x, ‖v s i x‖ ≤ 1 := by
    intro i x; dsimp only [v]; split_ifs <;> first | exact hmb i x | exact hub i x
  have hvi (s : Finset ι) : Integrable (tensor p (v s)) ν :=
    Integrable.of_bound (measurable_tensor p (v s) hp (hvm s)).aestronglyMeasurable 1
      (Eventually.of_forall (norm_tensor_le_one p (v s) (hvb s)))
  have hreplace : ∀ s : Finset ι, ν[tensor p u | invariantSigma R ν] =ᵐ[ν]
      ν[tensor p (v s) | invariantSigma R ν] := by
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
      have hd : ν[tensor p d | invariantSigma R ν] =ᵐ[ν] 0 :=
        hkill d hdm hdb j (by simp [d])
      have hdiff : tensor p (v s) - tensor p (v (insert j s)) = tensor p d := by
        rw [tensor_sub_eq_tensor_of_eq_off_coordinate p (v s) (v (insert j s)) j (by
          intro i hij; simp only [v, Finset.mem_insert, hij, false_or])]
        congr 1
        funext i
        by_cases hij : i = j
        · subst i; simp [d, v, hj]
        · simp only [d, if_neg hij]
      have hce := condExp_sub (hvi s) (hvi (insert j s)) (invariantSigma R ν)
      rw [hdiff] at hce
      filter_upwards [ih, hce, hd] with ω hω hceω hdω
      rw [hω]
      exact sub_eq_zero.mp (by simpa only [Pi.sub_apply, Pi.zero_apply, hdω] using hceω.symm)
  have he : v Finset.univ = m := by funext i; simp [v]
  simpa only [he] using hreplace Finset.univ

theorem condExp_centered_tensor_eq_zero
    {ι X Z Ω B : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
    [StandardBorelSpace Ω] [Nonempty Ω]
    (μ : Measure X) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Z) (hπ : Measurable π) (P : Ω → B) (hP : Measurable P)
    (p : ι → Ω → X) (b : ι → B → Z) (hp : ∀ i, Measurable (p i))
    (hb : ∀ i, MeasurePreserving (b i) (ν.map P) (μ.map π))
    (hπp : ∀ i, (π ∘ p i) =ᵐ[ν] (b i ∘ P))
    (hproduct : ∀ᵐ z ∂ν.map P,
      (conditionalLaw ν P z).map (fun ω i => p i ω) =
        Measure.pi (fun i => conditionalLaw μ π (b i z)))
    (R : Ω → Ω) (hR : MeasurePreserving R ν ν) (T : X ≃ᵐ X) (k : ι → ℤ)
    (hsem : ∀ i, (p i ∘ R) =ᵐ[ν] (integerIterate T (k i) ∘ p i))
    (hmix : ∀ i, HasRelativeCorrelationDecay μ π T (k i))
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hu01 : ∀ i x, u i x ∈ Icc (0 : ℝ) 1) :
    ν[tensor p u - ν[tensor p u | (inferInstance : MeasurableSpace B).comap P] |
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
  have hreplace : ν[tensor p u | invariantSigma R ν] =ᵐ[ν]
      ν[tensor p m | invariantSigma R ν] := by
    apply condExp_tensor_eq_of_centered_coordinate_tests ν p hp R u m hu hm hub hmb hcenter
    intro f hf hfb j hfj
    apply AEProductInvariantVanishing.condExp_tensor_eq_zero_of_coordinate_energy
      μ ν π P hP p b hp hb hproduct R hR T k hsem f hf hfb j
    rw [hfj]
    exact hmix j (u j - m j) ((hu j).sub (hm j)) (hcenter j)
      (conditional_center_condExp_zero μ π hπ (u j) (hu j) (hub j))
  have hti : Integrable (tensor p u) ν := Integrable.of_bound
    (measurable_tensor p u hp hu).aestronglyMeasurable 1
      (Eventually.of_forall (norm_tensor_le_one p u hub))
  have hbase : ν[tensor p u | (inferInstance : MeasurableSpace B).comap P] =ᵐ[ν]
      tensor p m := by
    have hfac := factorAverage_tensor_eq μ ν π P p b hp hproduct u hu
    have hfacP := ae_of_ae_map hP.aemeasurable hfac
    filter_upwards [factorAverage_condExp ν P hP hti, hfacP, ae_all_iff.mpr hπp]
      with ω hω hfacω hπpω
    rw [hω, hfacω]
    unfold tensor
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (factorAverage μ π (u i)) (hπpω i).symm
  filter_upwards [condExp_sub hti integrable_condExp (invariantSigma R ν),
    hreplace, condExp_congr_ae (m := invariantSigma R ν) hbase] with ω hω hreplaceω hbaseω
  rw [hω, Pi.sub_apply, hreplaceω, hbaseω]
  exact sub_self _

theorem invariant_factor_of_conditional_product
    {ι X Z Ω B : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Z] [mΩ : MeasurableSpace Ω] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
    [StandardBorelSpace Ω] [Nonempty Ω]
    (μ : Measure X) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Z) (hπ : Measurable π) (P : Ω → B) (hP : Measurable P)
    (p : ι → Ω → X) (b : ι → B → Z) (hp : ∀ i, Measurable (p i))
    (hgen : mΩ = (inferInstance : MeasurableSpace (ι → X)).comap (fun ω i => p i ω))
    (hb : ∀ i, MeasurePreserving (b i) (ν.map P) (μ.map π))
    (hπp : ∀ i, (π ∘ p i) =ᵐ[ν] (b i ∘ P))
    (hproduct : ∀ᵐ z ∂ν.map P,
      (conditionalLaw ν P z).map (fun ω i => p i ω) =
        Measure.pi (fun i => conditionalLaw μ π (b i z)))
    (R : Ω → Ω) (hR : MeasurePreserving R ν ν) (T : X ≃ᵐ X) (k : ι → ℤ)
    (hsem : ∀ i, (p i ∘ R) =ᵐ[ν] (integerIterate T (k i) ∘ p i))
    (hmix : ∀ i, HasRelativeCorrelationDecay μ π T (k i))
    (F : Ω → ℂ) (hF : StronglyMeasurable F) (hinv : F ∘ R =ᵐ[ν] F) :
    ∃ h : B → ℂ, StronglyMeasurable h ∧ F =ᵐ[ν] h ∘ P := by
  classical
  apply invariant_factor_of_coordinateBoxes ν p hp hgen P hP R ?_ F hF hinv
  intro s hs
  let A := (fun ω i => p i ω) ⁻¹' Set.pi univ s
  have hA : MeasurableSet A := (Measurable.of_eval hp) (MeasurableSet.univ_pi hs)
  let v : Lp ℝ 2 ν := indicatorConstLp 2 hA (measure_ne_top ν _) 1
  let u : ι → X → ℝ := fun i => (s i).indicator (fun _ => 1)
  have hu : ∀ i, Measurable (u i) := fun i => measurable_const.indicator (hs i)
  have hu01 : ∀ i x, u i x ∈ Icc (0 : ℝ) 1 := by
    intro i x; by_cases hx : x ∈ s i <;> simp [u, hx]
  have hv : (v : Ω → ℝ) =ᵐ[ν] tensor p u := by
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := ν)
      (hs := hA) (hμs := measure_ne_top ν _) (c := (1 : ℝ))] with ω hω
    rw [hω]
    by_cases hall : ∀ i, p i ω ∈ s i
    · rw [indicator_of_mem (show ω ∈ A from fun i _ => hall i)]
      symm
      exact Finset.prod_eq_one (fun i _ => indicator_of_mem (hall i) _)
    · have hnot : ω ∉ A := fun h => hall (fun i => h i (mem_univ i))
      rw [indicator_of_notMem hnot]
      symm
      obtain ⟨j, hj⟩ := not_forall.mp hall
      exact Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)
  have hce := condExp_centered_tensor_eq_zero μ ν π hπ P hP p b hp hb hπp hproduct
    R hR T k hsem hmix u hu hu01
  have hCB : (condExpL2 ℝ ℝ hP.comap_le v : Ω → ℝ) =ᵐ[ν]
      ν[tensor p u | (inferInstance : MeasurableSpace B).comap P] := by
    have h := (Lp.memLp v).condExpL2_ae_eq_condExp (𝕜 := ℝ) hP.comap_le
    rw [Lp.toLp_coeFn] at h
    exact h.trans (condExp_congr_ae hv)
  let G : Lp ℝ 2 ν := v - (condExpL2 ℝ ℝ hP.comap_le v : Lp ℝ 2 ν)
  have hG : (G : Ω → ℝ) =ᵐ[ν]
      tensor p u - ν[tensor p u | (inferInstance : MeasurableSpace B).comap P] :=
    (Lp.coeFn_sub v (condExpL2 ℝ ℝ hP.comap_le v)).trans (hv.sub hCB)
  change condExpL2 ℝ ℝ (invariantSigma_le R ν) G = 0
  apply Subtype.ext
  apply Lp.ext
  have hproj := (Lp.memLp G).condExpL2_ae_eq_condExp (𝕜 := ℝ) (invariantSigma_le R ν)
  rw [Lp.toLp_coeFn] at hproj
  exact ((hproj.trans (condExp_congr_ae hG)).trans hce).trans
    (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := ν)).symm

end LinearPointwiseFull.FiniteProductInvariantDescent

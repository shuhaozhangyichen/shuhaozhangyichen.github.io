module

public import LinearPointwiseFull.FlowAverages
public import Mathlib.Dynamics.BirkhoffSum.NormedSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

@[expose] public section

/-!
# Identification of the two-slot integrated limit

The invariant sigma-algebra consists of measurable sets invariant modulo the
underlying measure. The bounded discrete pointwise theorem, its endpoint
estimate, and conditional-expectation uniqueness identify the average limit.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace LinearPointwiseFull.FlowMean

open FlowAverages SelectedMarginals SelectedBoundary SelectedMeasures SelectedLaw

/-- Measurable sets that are invariant modulo the underlying measure. -/
@[instance_reducible]
def invariantSigma {Y : Type*} [MeasurableSpace Y] (T : Y → Y) (μ : Measure Y) :
    MeasurableSpace Y where
  MeasurableSet' s := MeasurableSet s ∧ T ⁻¹' s =ᵐ[μ] s
  measurableSet_empty := ⟨MeasurableSet.empty, by simp⟩
  measurableSet_compl := by
    intro s hs
    refine ⟨hs.1.compl, ?_⟩
    filter_upwards [hs.2] with y hy
    simpa only [Set.mem_preimage, Set.mem_compl_iff] using congrArg Not hy
  measurableSet_iUnion := by
    intro s hs
    refine ⟨MeasurableSet.iUnion (fun n => (hs n).1), ?_⟩
    filter_upwards [ae_all_iff.mpr (fun n => (hs n).2)] with y hy
    simp only [Set.mem_preimage, Set.mem_iUnion]
    congr 1
    funext n
    exact hy n

theorem invariantSigma_le {Y : Type*} [MeasurableSpace Y] (T : Y → Y) (μ : Measure Y) :
    invariantSigma T μ ≤ ‹MeasurableSpace Y› := fun _ hs => hs.1

theorem invariants_le_invariantSigma {Y : Type*} [MeasurableSpace Y]
    (T : Y → Y) (μ : Measure Y) : MeasurableSpace.invariants T ≤ invariantSigma T μ := by
  intro s hs
  exact ⟨hs.1, Filter.Eventually.of_forall (fun y => congrArg (fun s : Set Y => y ∈ s) hs.2)⟩

theorem measurable_invariantSigma {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (T : Y → Y) (μ : Measure Y) (g : Y → Z) (hg : Measurable g)
    (hinv : g ∘ T =ᵐ[μ] g) : Measurable[invariantSigma T μ] g := by
  intro s hs
  refine ⟨hg hs, ?_⟩
  filter_upwards [hinv] with y hy
  exact congrArg (fun z => z ∈ s) hy

theorem measurable_birkhoffAverage {Y : Type*} [MeasurableSpace Y]
    (T : Y → Y) (hT : Measurable T) (f : Y → ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffAverage ℝ T f n) := by
  apply measurable_const.mul
  apply Finset.measurable_fun_sum
  intro k _
  exact hf.comp (hT.iterate k)

theorem abs_birkhoffAverage_le {Y : Type*} (T : Y → Y) (f : Y → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, |f y| ≤ C) (n : ℕ) (y : Y) :
    |birkhoffAverage ℝ T f n y| ≤ C := by
  by_cases hn : n = 0
  · simp [birkhoffAverage, hn, hC]
  have hnreal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hnreal.le)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |f (T^[k] y)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hf _)) (by positivity)
    _ = C := by simp [mul_comm, ne_of_gt hnreal]

theorem integral_birkhoffAverage {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (T : Y → Y) (hT : MeasurePreserving T μ μ)
    (f : Y → ℝ) (hf : Measurable f) {C : ℝ} (hfb : ∀ y, |f y| ≤ C)
    (n : ℕ) (hn : n ≠ 0) :
    (∫ y, birkhoffAverage ℝ T f n y ∂μ) = ∫ y, f y ∂μ := by
  have hi (k : ℕ) : Integrable (fun y => f (T^[k] y)) μ :=
    Integrable.of_bound (hf.comp (hT.measurable.iterate k)).aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using hfb _))
  have heq (k : ℕ) : (∫ y, f (T^[k] y) ∂μ) = ∫ y, f y ∂μ := by
    rw [← integral_map (hT.iterate k).measurable.aemeasurable hf.aestronglyMeasurable,
      (hT.iterate k).map_eq]
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum (Finset.range n) (fun k _ => hi k)]
  simp_rw [heq]
  simp [mul_comm, hn]

/-- Bounded pointwise averages converge to the conditional expectation on
the invariant sigma-algebra. This is derived from the imported pointwise
theorem and the defining integral characterization of conditional expectation. -/
theorem ae_birkhoffAverage_tendsto_condExp
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (T : Y → Y) (hT : MeasurePreserving T μ μ)
    (f : Y → ℝ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ y, |f y| ≤ C) :
    ∀ᵐ y ∂μ, Tendsto (fun n : ℕ => birkhoffAverage ℝ T f n y)
      atTop (𝓝 ((μ[f | invariantSigma T μ]) y)) := by
  have hex : ∀ᵐ y ∂μ, ∃ l : ℝ, Tendsto
      (fun n : ℕ => birkhoffAverage ℝ T f n y) atTop (𝓝 l) := by
    simpa only [birkhoffAverage, birkhoffSum, smul_eq_mul, mul_one] using
      ae_bilinear_real_convergence μ T id hT (MeasurePreserving.id μ) rfl
        f (fun _ => 1) hf measurable_const hfb (fun _ => by norm_num : ∀ y : Y, |(1 : ℝ)| ≤ 1)
  obtain ⟨g, hg, hglim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun n => (measurable_birkhoffAverage T hT.measurable f hf n).aestronglyMeasurable) hex
  have hgb : ∀ᵐ y ∂μ, |g y| ≤ C := by
    filter_upwards [hglim] with y hy
    exact le_of_tendsto hy.abs (Filter.Eventually.of_forall (fun n => abs_birkhoffAverage_le T f hC hfb n y))
  have hgi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C (by
    simpa only [Real.norm_eq_abs] using hgb)
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using hfb y))
  have hbounded : Bornology.IsBounded (Set.range f) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, fun z hz => by
      obtain ⟨y, rfl⟩ := hz
      simpa only [Real.norm_eq_abs] using hfb y⟩
  have hginv : g ∘ T =ᵐ[μ] g := by
    filter_upwards [hglim, hT.quasiMeasurePreserving.ae hglim] with y hy hTy
    have heq : g (T y) - g y = 0 := tendsto_nhds_unique (hTy.sub hy)
      (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hbounded T y)
    exact sub_eq_zero.mp heq
  have hgm : StronglyMeasurable[invariantSigma T μ] g :=
    (measurable_invariantSigma T μ g hg.measurable hginv).stronglyMeasurable
  have hce : g =ᵐ[μ] μ[f | invariantSigma T μ] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq (invariantSigma_le T μ) hfi
      (fun s _ _ => hgi.integrableOn) ?_ hgm.aestronglyMeasurable
    intro s hs _
    have hTr : MeasurePreserving T (μ.restrict s) (μ.restrict s) := by
      have h := hT.restrict_preimage hs.1
      rwa [Measure.restrict_congr_set hs.2] at h
    have ht : Tendsto (fun n : ℕ => ∫ y, birkhoffAverage ℝ T f (n + 1) y ∂μ.restrict s)
        atTop (𝓝 (∫ y in s, g y ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun n => (measurable_birkhoffAverage T hT.measurable f hf (n + 1)).aestronglyMeasurable)
        (integrable_const C) ?_ ?_
      · exact fun n => Filter.Eventually.of_forall (fun y => by
          simpa only [Real.norm_eq_abs] using abs_birkhoffAverage_le T f hC hfb (n + 1) y)
      · filter_upwards [ae_restrict_of_ae hglim] with y hy
        exact hy.comp (tendsto_add_atTop_nat 1)
    simp_rw [integral_birkhoffAverage (μ.restrict s) T hTr f hf hfb _ (Nat.succ_ne_zero _)] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  filter_upwards [hglim, hce] with y hy hcey
  rwa [hcey] at hy

noncomputable def phaseMean {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (S : ℝ → Y → Y) (a b : ℝ) (f g : Y → ℝ) (s : ℝ) : ℝ :=
  ∫ y, f (S (a * s) y) *
    (μ[(fun z => g (S (b * s) z)) | invariantSigma (S (b - a)) μ]) y ∂μ

/-- Invariance moves the first orbit to the starting point, leaving the
difference transformation in the second slot. -/
theorem integral_phaseAverage_eq_birkhoff
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y)
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (a b : ℝ) (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ D)
    (n : ℕ) (s : ℝ) :
    (∫ y, phaseAverage (fun ty : ℝ × Y => f (S (a * ty.1) ty.2) *
        g (S (b * ty.1) ty.2)) n (s, y) ∂μ) =
      ∫ y, f (S (a * s) y) *
        birkhoffAverage ℝ (S (b - a)) (fun z => g (S (b * s) z)) n y ∂μ := by
  let U : Y → ℝ := fun y => f (S (a * s) y)
  let V : Y → ℝ := fun y => g (S (b * s) y)
  have hUm : Measurable U := hf.comp (hpres _).measurable
  have hVm : Measurable V := hg.comp (hpres _).measurable
  have hUiV (k : ℕ) : Integrable (fun y => U y * V ((S (b - a))^[k] y)) μ :=
    Integrable.of_bound
      (hUm.mul (hVm.comp ((hpres _).measurable.iterate k))).aestronglyMeasurable (C * D)
      (Filter.Eventually.of_forall (fun y => by
        simpa only [Real.norm_eq_abs] using
          (abs_mul _ _).trans_le (mul_le_mul (hfb _) (hgb _) (abs_nonneg _) hC)))
  have hOrig (k : ℕ) : Integrable (fun y =>
      f (S (a * ((k : ℝ) + s)) y) * g (S (b * ((k : ℝ) + s)) y)) μ :=
    Integrable.of_bound
      ((hf.comp (hpres _).measurable).mul (hg.comp (hpres _).measurable)).aestronglyMeasurable
      (C * D) (Filter.Eventually.of_forall (fun y => by
        simpa only [Real.norm_eq_abs] using
          (abs_mul _ _).trans_le (mul_le_mul (hfb _) (hgb _) (abs_nonneg _) hC)))
  have heq (k : ℕ) : (∫ y, f (S (a * ((k : ℝ) + s)) y) *
      g (S (b * ((k : ℝ) + s)) y) ∂μ) = ∫ y, U y * V ((S (b - a))^[k] y) ∂μ := by
    have hpt (y : Y) : U (S (a * (k : ℝ)) y) *
        V ((S (b - a))^[k] (S (a * (k : ℝ)) y)) =
        f (S (a * ((k : ℝ) + s)) y) * g (S (b * ((k : ℝ) + s)) y) := by
      simp only [U, V, iterate_flow S hzero hadd, ← hadd]
      rw [show a * s + a * (k : ℝ) = a * ((k : ℝ) + s) by ring,
        show b * s + ((k : ℝ) * (b - a) + a * (k : ℝ)) = b * ((k : ℝ) + s) by ring]
    have hmap := integral_map (μ := μ) (f := fun y => U y * V ((S (b - a))^[k] y))
      (hpres (a * (k : ℝ))).measurable.aemeasurable
      (hUm.mul (hVm.comp ((hpres (b - a)).measurable.iterate k))).aestronglyMeasurable
    rw [(hpres _).map_eq] at hmap
    simpa only [hpt] using hmap.symm
  have hright : (fun y => U y * birkhoffAverage ℝ (S (b - a)) V n y) =
      fun y => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, U y * V ((S (b - a))^[k] y) := by
    funext y
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← Finset.mul_sum]
    ring
  change _ = ∫ y, U y * birkhoffAverage ℝ (S (b - a)) V n y ∂μ
  rw [hright]
  simp only [phaseAverage]
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum (Finset.range n) (fun k _ => hOrig k),
    integral_finsetSum (Finset.range n) (fun k _ => hUiV k)]
  simp_rw [heq]

/-- The integrated phase limit is the actual conditional expectation for
the difference transformation. -/
theorem tendsto_integral_phaseAverage_phaseMean
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y)
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (a b : ℝ) (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ D) (s : ℝ) :
    Tendsto (fun n => ∫ y, phaseAverage (fun ty : ℝ × Y =>
      f (S (a * ty.1) ty.2) * g (S (b * ty.1) ty.2)) n (s, y) ∂μ)
      atTop (𝓝 (phaseMean μ S a b f g s)) := by
  simp_rw [integral_phaseAverage_eq_birkhoff μ S hzero hadd hpres a b f g hf hg hC hfb hgb]
  apply tendsto_integral_of_dominated_convergence (fun _ => C * D)
    (fun n => ((hf.comp (hpres _).measurable).mul
      (measurable_birkhoffAverage (S (b - a)) (hpres _).measurable
        (fun z => g (S (b * s) z)) (hg.comp (hpres _).measurable) n)).aestronglyMeasurable)
    (integrable_const (C * D)) ?_ ?_
  · intro n
    apply Filter.Eventually.of_forall
    intro y
    simpa only [Real.norm_eq_abs, Pi.mul_apply, Function.comp_def] using
      (abs_mul _ _).trans_le (mul_le_mul (hfb _)
        (abs_birkhoffAverage_le (S (b - a)) (fun z => g (S (b * s) z)) hD
          (fun z => hgb _) n y) (abs_nonneg _) hC)
  · filter_upwards [ae_birkhoffAverage_tendsto_condExp μ (S (b - a)) (hpres _)
      (fun z => g (S (b * s) z)) (hg.comp (hpres _).measurable) hD (fun z => hgb _)] with y hy
    exact tendsto_const_nhds.mul hy

theorem integral_timeAverage_eq_integral_phaseAverage
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (H : ℝ × Y → ℝ) (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ty, |H ty| ≤ C) (n : ℕ) :
    (∫ y, (n : ℝ)⁻¹ * (∫ t in (0 : ℝ)..(n : ℝ), H (t, y)) ∂μ) =
      ∫ s in Set.Icc (0 : ℝ) 1, ∫ y, phaseAverage H n (s, y) ∂μ := by
  let ρ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hi : Integrable (phaseAverage H n) (ρ.prod μ) :=
    Integrable.of_bound (measurable_phaseAverage H hH n).aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun sy => by
        simpa only [Real.norm_eq_abs] using abs_phaseAverage_le H hC hb n sy))
  rw [integral_integral_swap (f := fun s y => phaseAverage H n (s, y)) hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => (integral_phaseAverage_eq H hH hb n y).symm)

/-- Unit-block integration identifies the integer-length two-slot limit. -/
theorem tendsto_integral_nat_timeAverage_phaseMean
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2))
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (a b : ℝ) (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ D) :
    Tendsto (fun n : ℕ => ∫ y, (n : ℝ)⁻¹ * (∫ t in (0 : ℝ)..(n : ℝ),
      f (S (a * t) y) * g (S (b * t) y)) ∂μ) atTop
      (𝓝 (∫ s in Set.Icc (0 : ℝ) 1, phaseMean μ S a b f g s)) := by
  let H : ℝ × Y → ℝ := fun ty => f (S (a * ty.1) ty.2) * g (S (b * ty.1) ty.2)
  have hHm : Measurable H :=
    (hf.comp (hS.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd))).mul
      (hg.comp (hS.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)))
  have hHb : ∀ ty, |H ty| ≤ C * D := fun ty =>
    (abs_mul _ _).trans_le (mul_le_mul (hfb _) (hgb _) (abs_nonneg _) hC)
  change Tendsto (fun n : ℕ => ∫ y, (n : ℝ)⁻¹ * (∫ t in (0 : ℝ)..(n : ℝ), H (t, y)) ∂μ)
    atTop _
  simp_rw [integral_timeAverage_eq_integral_phaseAverage μ H hHm (mul_nonneg hC hD) hHb]
  apply tendsto_integral_of_dominated_convergence (fun _ => C * D)
    (fun n => (measurable_phaseAverage H hHm n).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (integrable_const (C * D)) ?_ ?_
  · intro n
    exact Filter.Eventually.of_forall (fun s => by
      simpa using
        norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => phaseAverage H n (s, y)) (C := C * D)
        (Filter.Eventually.of_forall (fun y => by
          simpa only [Real.norm_eq_abs] using abs_phaseAverage_le H (mul_nonneg hC hD) hHb n (s, y))))
  · exact Filter.Eventually.of_forall (tendsto_integral_phaseAverage_phaseMean μ S hzero hadd hpres
      a b f g hf hg hC hD hfb hgb)

/-- The full real-time pointwise limit has the integral given by the
conditional-expectation phase formula. -/
theorem integral_limit_eq_phaseMean
    {ι Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2))
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (a : ι → ℝ) (i j : ι) (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ D)
    (G : Y → ℝ)
    (hG : ∀ᵐ y ∂μ, Tendsto
      (fun A : ℝ≥0 => timeAverage (flowSample S a) (fun x => f (x i) * g (x j)) A y)
      atTop (𝓝 (G y))) :
    (∫ y, G y ∂μ) = ∫ s in Set.Icc (0 : ℝ) 1, phaseMean μ S (a i) (a j) f g s := by
  let F : (ι → Y) → ℝ := fun x => f (x i) * g (x j)
  have hF : Measurable F := (hf.comp (measurable_pi_apply i)).mul (hg.comp (measurable_pi_apply j))
  have hFb : ∀ x, |F x| ≤ C * D := fun x =>
    (abs_mul _ _).trans_le (mul_le_mul (hfb _) (hgb _) (abs_nonneg _) hC)
  have ht : Tendsto (fun n : ℕ => ∫ y, timeAverage (flowSample S a) F (n : ℝ≥0) y ∂μ)
      atTop (𝓝 (∫ y, G y ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C * D)
      (fun n => (stronglyMeasurable_timeAverage (flowSample S a)
        (measurable_flowSample S hS a) F hF (n : ℝ≥0)).aestronglyMeasurable)
      (integrable_const (C * D)) ?_ ?_
    · exact fun n => Filter.Eventually.of_forall (fun y => by
        simpa only [Real.norm_eq_abs] using
          abs_timeAverage_le (flowSample S a) F (mul_nonneg hC hD) hFb (n : ℝ≥0) y)
    · filter_upwards [hG] with y hy
      exact hy.comp tendsto_natCast_atTop_atTop
  have hm := tendsto_integral_nat_timeAverage_phaseMean μ S hS hzero hadd hpres
    (a i) (a j) f g hf hg hC hD hfb hgb
  have hm' : Tendsto (fun n : ℕ => ∫ y, timeAverage (flowSample S a) F (n : ℝ≥0) y ∂μ)
      atTop (𝓝 (∫ s in Set.Icc (0 : ℝ) 1, phaseMean μ S (a i) (a j) f g s)) := by
    simpa only [timeAverage_eq_intervalIntegral, F, flowSample, NNReal.coe_natCast] using hm
  exact tendsto_nhds_unique ht hm'

/-- Reparametrizing the flow rescales the averaging length exactly. -/
theorem timeAverage_rescale {ι Y : Type*} (S : ℝ → Y → Y) (a : ι → ℝ)
    (F : (ι → Y) → ℝ) (h : ℝ≥0) (hh : h ≠ 0) (A : ℝ≥0) (y : Y) :
    timeAverage (flowSample (fun t => S ((h : ℝ) * t)) a) F A y =
      timeAverage (flowSample S a) F (h * A) y := by
  have hhreal : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  have heq (t : ℝ) : flowSample (fun r => S ((h : ℝ) * r)) a (t, y) =
      flowSample S a ((h : ℝ) * t, y) := by
    funext i
    simp only [flowSample]
    congr 1
    ring
  simp_rw [timeAverage_eq_intervalIntegral, heq]
  rw [intervalIntegral.integral_comp_mul_left (fun t => F (flowSample S a (t, y))) hhreal]
  simp only [mul_zero, NNReal.coe_mul, smul_eq_mul, mul_inv_rev]
  ring

/-- The phase formula can use any positive time step. Writing the phase as
`h*s`, `0 ≤ s ≤ 1`, keeps its normalization explicit and gives the invariant
sigma-algebra of `S (h * (b-a))` required by the manuscript. -/
theorem integral_limit_eq_scaled_phaseMean
    {ι Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2))
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (a : ι → ℝ) (i j : ι) (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ D)
    (G : Y → ℝ)
    (hG : ∀ᵐ y ∂μ, Tendsto
      (fun A : ℝ≥0 => timeAverage (flowSample S a) (fun x => f (x i) * g (x j)) A y)
      atTop (𝓝 (G y))) (h : ℝ≥0) (hh : 0 < h) :
    (∫ y, G y ∂μ) = ∫ s in Set.Icc (0 : ℝ) 1,
      phaseMean μ (fun t => S ((h : ℝ) * t)) (a i) (a j) f g s := by
  let Sh : ℝ → Y → Y := fun t => S ((h : ℝ) * t)
  have hSh : Measurable (fun ty : ℝ × Y => Sh ty.1 ty.2) :=
    hS.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have hShzero : ∀ y, Sh 0 y = y := by simpa only [Sh, mul_zero] using hzero
  have hShadd : ∀ s t y, Sh (s + t) y = Sh s (Sh t y) := by
    intro s t y
    simp only [Sh, mul_add, hadd]
  apply integral_limit_eq_phaseMean μ Sh hSh hShzero hShadd (fun t => hpres _) a i j f g hf hg
    hC hD hfb hgb G
  filter_upwards [hG] with y hy
  have ht : Tendsto (fun A : ℝ≥0 => h * A) atTop atTop := tendsto_id.const_mul_atTop hh
  simpa only [Sh, timeAverage_rescale S a (fun x => f (x i) * g (x j)) h (ne_of_gt hh),
    Function.comp_def] using hy.comp ht

/-- The actual length-selected measures satisfy the two-slot conditional-
expectation formula, for arbitrary measurable selectors diverging almost
everywhere and for every positive discrete time step. -/
theorem tendsto_selected_bilinear_phaseMean
    {ι Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2))
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (a : ι → ℝ) (i j : ι) (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ D)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂μ, Tendsto (fun n => L n y) atTop atTop) (h : ℝ≥0) (hh : 0 < h) :
    Tendsto (fun n => ∫ x, f (x i) * g (x j)
      ∂selectedMeasure volume μ (lengthWeight (L n)) (flowSample S a)) atTop
      (𝓝 (∫ s in Set.Icc (0 : ℝ) 1,
        phaseMean μ (fun t => S ((h : ℝ) * t)) (a i) (a j) f g s)) := by
  let F : (ι → Y) → ℝ := fun x => f (x i) * g (x j)
  have hF : Measurable F := (hf.comp (measurable_pi_apply i)).mul (hg.comp (measurable_pi_apply j))
  have hFb : ∀ x, |F x| ≤ C * D := fun x =>
    (abs_mul _ _).trans_le (mul_le_mul (hfb _) (hgb _) (abs_nonneg _) hC)
  have ht : ∀ᵐ y ∂μ, ∃ l : ℝ,
      Tendsto (fun A : ℝ≥0 => timeAverage (flowSample S a) F A y) atTop (𝓝 l) := by
    simpa only [timeAverage_eq_intervalIntegral, flowSample, F] using
      ae_bilinear_timeAverage_convergence μ S hS hzero hadd hpres
        (a i) (a j) f g hf hg hC hD hfb hgb
  obtain ⟨G, _, hG, _⟩ := exists_measurable_timeAverage_limit μ (flowSample S a)
    (measurable_flowSample S hS a) F hF (mul_nonneg hC hD) hFb ht
  have heq := integral_limit_eq_scaled_phaseMean μ S hS hzero hadd hpres a i j f g hf hg
    hC hD hfb hgb G hG h hh
  rw [← heq]
  exact tendsto_integral_lengthSelectedMeasure_of_timeAverage μ L hLm hLp hLinf
    (flowSample S a) (measurable_flowSample S hS a) F hF
    (fun x => by simpa only [Real.norm_eq_abs] using hFb x) G hG

/-- Vanishing of an invariant conditional expectation is preserved by a
commuting measure-preserving map. The proof uses the actual orbit averages. -/
theorem condExp_comp_eq_zero_of_commute
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (R Q : Y → Y) (hR : MeasurePreserving R μ μ) (hQ : MeasurePreserving Q μ μ)
    (hRQ : Function.Commute Q R)
    (g : Y → ℝ) (hg : Measurable g) {D : ℝ} (hD : 0 ≤ D) (hgb : ∀ y, |g y| ≤ D)
    (hzero : μ[g | invariantSigma R μ] =ᵐ[μ] 0) :
    μ[g ∘ Q | invariantSigma R μ] =ᵐ[μ] 0 := by
  have hlim := ae_birkhoffAverage_tendsto_condExp μ R hR g hg hD hgb
  have hlim0 : ∀ᵐ y ∂μ, Tendsto (fun n => birkhoffAverage ℝ R g n y) atTop (𝓝 0) := by
    filter_upwards [hlim, hzero] with y hy hzy
    simpa only [hzy, Pi.zero_apply] using hy
  have hcomp := ae_birkhoffAverage_tendsto_condExp μ R hR (g ∘ Q)
    (hg.comp hQ.measurable) hD (fun y => hgb _)
  filter_upwards [hcomp, hQ.quasiMeasurePreserving.ae hlim0] with y hcy hy
  have heq (n : ℕ) : birkhoffAverage ℝ R (g ∘ Q) n y = birkhoffAverage ℝ R g n (Q y) := by
    simp only [birkhoffAverage, birkhoffSum, Function.comp_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg g ((hRQ.iterate_right k) y)
  simp_rw [heq] at hcy
  exact tendsto_nhds_unique hcy hy

noncomputable def pairSlots {ι Y : Type*} (i j : ι) (f g : Y → ℝ) : ι → Y → ℝ := by
  classical
  exact fun k y => (if k = i then f y else 1) * (if k = j then g y else 1)

theorem slotProduct_pairSlots {ι Y : Type*} [Fintype ι]
    (i j : ι) (f g : Y → ℝ) (x : ι → Y) :
    slotProduct (pairSlots i j f g) x = f (x i) * g (x j) := by
  classical
  simp only [slotProduct, pairSlots, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

theorem measurable_pairSlots {ι Y : Type*} [MeasurableSpace Y]
    (i j : ι) (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g) (k : ι) :
    Measurable (pairSlots i j f g k) := by
  classical
  unfold pairSlots
  split_ifs <;> fun_prop

theorem bounded_pairSlots {ι Y : Type*} (i j : ι) (f g : Y → ℝ)
    {C D : ℝ} (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ D) (k : ι) :
    ∃ B : ℝ, ∀ y, |pairSlots i j f g k y| ≤ B := by
  classical
  refine ⟨max C 1 * max D 1, ?_⟩
  intro y
  unfold pairSlots
  rw [abs_mul]
  have hf : |if k = i then f y else 1| ≤ max C 1 := by
    split_ifs
    · exact (hfb y).trans (le_max_left C 1)
    · simp
  have hg : |if k = j then g y else 1| ≤ max D 1 := by
    split_ifs
    · exact (hgb y).trans (le_max_left D 1)
    · simp
  exact mul_le_mul hf hg (abs_nonneg _) (le_trans zero_le_one (le_max_right C 1))

/-- Pair tests follow from the unit-bounded slot-product convergence interface
used by `SelectedTensor.IsSlotLimit`, including coinciding coordinates. -/
theorem tendsto_pair_of_slotLimit
    {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]
    (μs : ℕ → Measure (ι → Y)) (ν : Measure (ι → Y))
    (hslot : ∀ F : ι → Y → ℝ, (∀ k, Measurable (F k)) →
      (∀ k y, ‖F k y‖ ≤ 1) →
      Tendsto (fun n => ∫ x, slotProduct F x ∂μs n) atTop (𝓝 (∫ x, slotProduct F x ∂ν)))
    (i j : ι) (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ D) :
    Tendsto (fun n => ∫ x, f (x i) * g (x j) ∂μs n) atTop
      (𝓝 (∫ x, f (x i) * g (x j) ∂ν)) := by
  have ht := tendsto_bounded_slotProduct_of_unit μs ν
    (fun F hF hFb => hslot F hF (fun k y => by simpa only [Real.norm_eq_abs] using hFb k y))
    (pairSlots i j f g) (measurable_pairSlots i j f g hf hg) (bounded_pairSlots i j f g hfb hgb)
  simpa only [slotProduct_pairSlots] using ht

/-- The two-slot marginal identity for an actual selected law. Only convergence
of slot-product tests is assumed, not convergence of arbitrary joint tests. -/
theorem integral_selectedLaw_pair_eq_phaseMean
    {ι Y : Type*} [Fintype ι] [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2))
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (a : ι → ℝ) (i j : ι) (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ D)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂μ, Tendsto (fun n => L n y) atTop atTop)
    (ν : Measure (ι → Y))
    (hslot : ∀ F : ι → Y → ℝ, (∀ k, Measurable (F k)) →
      (∀ k y, ‖F k y‖ ≤ 1) →
      Tendsto (fun n => ∫ x, slotProduct F x
        ∂selectedMeasure volume μ (lengthWeight (L n)) (flowSample S a)) atTop
        (𝓝 (∫ x, slotProduct F x ∂ν))) (h : ℝ≥0) (hh : 0 < h) :
    (∫ x, f (x i) * g (x j) ∂ν) = ∫ s in Set.Icc (0 : ℝ) 1,
      phaseMean μ (fun t => S ((h : ℝ) * t)) (a i) (a j) f g s := by
  exact tendsto_nhds_unique
    (tendsto_pair_of_slotLimit _ ν hslot i j f g hf hg hfb hgb)
    (tendsto_selected_bilinear_phaseMean μ S hS hzero hadd hpres a i j f g hf hg
      hC hD hfb hgb L hLm hLp hLinf h hh)

/-- The centred-test consequence needed in the small-marginal lemma.
The centering premise is the invariant conditional expectation in the
original probability system; the selected-law conclusion is proved here. -/
theorem integral_selectedLaw_pair_eq_zero_of_centered
    {ι Y : Type*} [Fintype ι] [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2))
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (a : ι → ℝ) (i j : ι) (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ D)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂μ, Tendsto (fun n => L n y) atTop atTop)
    (ν : Measure (ι → Y))
    (hslot : ∀ F : ι → Y → ℝ, (∀ k, Measurable (F k)) →
      (∀ k y, ‖F k y‖ ≤ 1) →
      Tendsto (fun n => ∫ x, slotProduct F x
        ∂selectedMeasure volume μ (lengthWeight (L n)) (flowSample S a)) atTop
        (𝓝 (∫ x, slotProduct F x ∂ν))) (h : ℝ≥0) (hh : 0 < h)
    (hcenter : μ[g | invariantSigma (S ((h : ℝ) * (a j - a i))) μ] =ᵐ[μ] 0) :
    (∫ x, f (x i) * g (x j) ∂ν) = 0 := by
  rw [integral_selectedLaw_pair_eq_phaseMean μ S hS hzero hadd hpres a i j f g hf hg
    hC hD hfb hgb L hLm hLp hLinf ν hslot h hh]
  have hp (s : ℝ) : phaseMean μ (fun t => S ((h : ℝ) * t)) (a i) (a j) f g s = 0 := by
    have hcomm : Function.Commute (S ((h : ℝ) * (a j * s)))
        (S ((h : ℝ) * (a j - a i))) := by
      intro y
      simp only [← hadd, add_comm]
    have hc := condExp_comp_eq_zero_of_commute μ (S ((h : ℝ) * (a j - a i)))
      (S ((h : ℝ) * (a j * s))) (hpres _) (hpres _) hcomm g hg hD hgb hcenter
    unfold phaseMean
    calc
      _ = ∫ _y : Y, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hc] with y hy
        simpa only [Function.comp_def, Pi.zero_apply, hy, mul_zero] using
          congrArg (fun r : ℝ => f (S ((h : ℝ) * (a i * s)) y) * r) hy
      _ = 0 := integral_zero _ _
  simp_rw [hp]
  exact integral_zero _ _

end LinearPointwiseFull.FlowMean

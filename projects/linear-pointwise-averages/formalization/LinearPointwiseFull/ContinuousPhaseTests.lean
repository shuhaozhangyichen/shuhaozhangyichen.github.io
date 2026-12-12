module

public import LinearPointwiseFull.SelectedTensor
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section

/-!
# Continuous phase weights in a selected slot limit

Uniform approximation by finite sums of continuous phase tensors extends
one fixed slot limit to a continuous joint phase weight times any fixed
bounded measurable spatial slot product. No convergence for arbitrary
jointly measurable tests is assumed.
-/

open MeasureTheory Filter
open scoped Topology BigOperators

namespace LinearPointwiseFull.ContinuousPhaseTests

open SelectedLaw SelectedTensor

variable {J K Y : Type*} [Fintype J] [DecidableEq J]
  [MetricSpace K] [CompactSpace K]

noncomputable def phaseTensor (f : J → C(K, ℝ)) : C(J → K, ℝ) where
  toFun z := ∏ j, f j (z j)
  continuous_toFun := continuous_finsetProd _ (fun j _ =>
    (f j).continuous.comp (continuous_apply j))

theorem phaseTensor_mul (f g : J → C(K, ℝ)) :
    phaseTensor (fun j => f j * g j) = phaseTensor f * phaseTensor g := by
  ext z
  exact Finset.prod_mul_distrib

noncomputable def tensorSpan : Submodule ℝ C(J → K, ℝ) :=
  Submodule.span ℝ (Set.range (phaseTensor (J := J) (K := K)))

theorem tensorSpan_mul {f g : C(J → K, ℝ)}
    (hf : f ∈ tensorSpan) (hg : g ∈ tensorSpan) : f * g ∈ tensorSpan := by
  change f ∈ Submodule.span ℝ (Set.range phaseTensor) at hf
  change g ∈ Submodule.span ℝ (Set.range phaseTensor) at hg
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨F, rfl⟩ := hf
    obtain ⟨G, rfl⟩ := hg
    rw [← phaseTensor_mul]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero_left => simp [tensorSpan]
  | zero_right => simp [tensorSpan]
  | add_left f g h hf hg hh ihf ihg =>
    rw [add_mul]
    exact (tensorSpan (J := J) (K := K)).add_mem ihf ihg
  | add_right f g h hf hg hh ihg ihh =>
    rw [mul_add]
    exact (tensorSpan (J := J) (K := K)).add_mem ihg ihh
  | smul_left c f g hf hg ih =>
    rw [smul_mul_assoc]
    exact (tensorSpan (J := J) (K := K)).smul_mem c ih
  | smul_right c f g hf hg ih =>
    rw [mul_smul_comm]
    exact (tensorSpan (J := J) (K := K)).smul_mem c ih

theorem tensorSpan_one : (1 : C(J → K, ℝ)) ∈ tensorSpan := by
  have heq : phaseTensor (fun _ : J => (1 : C(K, ℝ))) = 1 := by
    ext z
    simp [phaseTensor]
  rw [← heq]
  exact Submodule.subset_span ⟨_, rfl⟩

noncomputable def tensorAlgebra : Subalgebra ℝ C(J → K, ℝ) :=
  (tensorSpan (J := J) (K := K)).toSubalgebra tensorSpan_one
    (fun _ _ => tensorSpan_mul)

theorem tensorAlgebra_separatesPoints :
    (tensorAlgebra (J := J) (K := K)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
    by_contra h
    apply hxy
    funext j
    exact not_not.mp (not_exists.mp h j)
  let f : C(K, ℝ) := ⟨fun u => dist u (x j), continuous_id.dist continuous_const⟩
  let F : J → C(K, ℝ) := fun i => if i = j then f else 1
  refine ⟨phaseTensor F, ⟨phaseTensor F, Submodule.subset_span ⟨F, rfl⟩, rfl⟩, ?_⟩
  change (∏ i, F i (x i)) ≠ ∏ i, F i (y i)
  have hF (i : J) (u : K) : F i u = if i = j then f u else 1 := by
    by_cases hi : i = j <;> simp [F, hi]
  simp_rw [hF]
  simpa [f, dist_eq_zero, eq_comm] using hj

section Integrals

variable [MeasurableSpace K] [BorelSpace K] [MeasurableSpace Y]

noncomputable def weightedPhaseTest (p : Y → K) (r : J → Y → ℝ)
    (g : C(J → K, ℝ)) (z : J → Y) : ℝ :=
  g (fun j => p (z j)) * slotProduct r z

theorem measurable_weightedPhaseTest (p : Y → K) (hp : Measurable p)
    (r : J → Y → ℝ) (hr : ∀ j, Measurable (r j)) (g : C(J → K, ℝ)) :
    Measurable (weightedPhaseTest p r g) :=
  (g.continuous.measurable.comp (measurable_pi_iff.mpr
    (fun j => hp.comp (measurable_pi_apply j)))).mul (measurable_slotProduct r hr)

theorem norm_weightedPhaseTest_le (p : Y → K) (r : J → Y → ℝ)
    (hrb : ∀ j y, ‖r j y‖ ≤ 1) (g : C(J → K, ℝ)) (z : J → Y) :
    ‖weightedPhaseTest p r g z‖ ≤ ‖g‖ := by
  rw [weightedPhaseTest, norm_mul]
  exact (mul_le_mul (g.norm_coe_le_norm _) (norm_slotProduct_le_one r hrb z)
    (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)

theorem integrable_weightedPhaseTest (ν : Measure (J → Y)) [IsFiniteMeasure ν]
    (p : Y → K) (hp : Measurable p) (r : J → Y → ℝ)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j y, ‖r j y‖ ≤ 1)
    (g : C(J → K, ℝ)) : Integrable (weightedPhaseTest p r g) ν :=
  Integrable.of_bound (measurable_weightedPhaseTest p hp r hr g).aestronglyMeasurable
    ‖g‖ (ae_of_all _ (norm_weightedPhaseTest_le p r hrb g))

theorem integral_weightedPhaseTest_sub_le
    (ν : Measure (J → Y)) [IsProbabilityMeasure ν]
    (p : Y → K) (hp : Measurable p) (r : J → Y → ℝ)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j y, ‖r j y‖ ≤ 1)
    (f g : C(J → K, ℝ)) :
    |(∫ z, weightedPhaseTest p r f z ∂ν) - ∫ z, weightedPhaseTest p r g z ∂ν| ≤ ‖f - g‖ := by
  rw [← integral_sub (integrable_weightedPhaseTest ν p hp r hr hrb f)
    (integrable_weightedPhaseTest ν p hp r hr hrb g)]
  have heq : (fun z => weightedPhaseTest p r f z - weightedPhaseTest p r g z) =
      weightedPhaseTest p r (f - g) := by
    funext z
    simp only [weightedPhaseTest, ContinuousMap.sub_apply, sub_mul]
  rw [heq]
  simpa [Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (ae_of_all ν (norm_weightedPhaseTest_le p r hrb (f - g)))

theorem tendsto_weighted_phaseTensor
    (νs : ℕ → Measure (J → Y)) (ν : Measure (J → Y))
    (hlim : IsSlotLimit νs ν) (p : Y → K) (hp : Measurable p)
    (r : J → Y → ℝ) (hr : ∀ j, Measurable (r j))
    (hrb : ∀ j y, ‖r j y‖ ≤ 1) (f : J → C(K, ℝ)) :
    Tendsto (fun n => ∫ z, weightedPhaseTest p r (phaseTensor f) z ∂νs n) atTop
      (𝓝 (∫ z, weightedPhaseTest p r (phaseTensor f) z ∂ν)) := by
  have heq : weightedPhaseTest p r (phaseTensor f) =
      slotProduct (fun j y => f j (p y) * r j y) := by
    funext z
    exact (Finset.prod_mul_distrib).symm
  rw [heq]
  apply tendsto_bounded_slotProduct_of_unit νs ν
    (fun g hgm hgb => hlim g hgm (fun j y => by simpa only [Real.norm_eq_abs] using hgb j y))
    _ (fun j => ((f j).continuous.measurable.comp hp).mul (hr j))
  intro j
  refine ⟨‖f j‖, fun y => ?_⟩
  change |f j (p y) * r j y| ≤ ‖f j‖
  rw [← Real.norm_eq_abs, norm_mul]
  exact (mul_le_mul ((f j).norm_coe_le_norm _) (hrb j y)
    (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)

theorem tendsto_weighted_tensorSpan
    (νs : ℕ → Measure (J → Y)) (ν : Measure (J → Y))
    [∀ n, IsProbabilityMeasure (νs n)] [IsProbabilityMeasure ν]
    (hlim : IsSlotLimit νs ν) (p : Y → K) (hp : Measurable p)
    (r : J → Y → ℝ) (hr : ∀ j, Measurable (r j))
    (hrb : ∀ j y, ‖r j y‖ ≤ 1) (f : C(J → K, ℝ)) (hf : f ∈ tensorSpan) :
    Tendsto (fun n => ∫ z, weightedPhaseTest p r f z ∂νs n) atTop
      (𝓝 (∫ z, weightedPhaseTest p r f z ∂ν)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨F, rfl⟩ := hf
    exact tendsto_weighted_phaseTensor νs ν hlim p hp r hr hrb F
  | zero => simpa [weightedPhaseTest] using (tendsto_const_nhds (x := (0 : ℝ)))
  | add f g hf hg ihf ihg =>
    have heq : weightedPhaseTest p r (f + g) =
        fun z => weightedPhaseTest p r f z + weightedPhaseTest p r g z := by
      funext z
      simp only [weightedPhaseTest, ContinuousMap.add_apply, add_mul]
    rw [heq]
    simpa only [integral_add (integrable_weightedPhaseTest _ p hp r hr hrb f)
      (integrable_weightedPhaseTest _ p hp r hr hrb g)] using ihf.add ihg
  | smul c f hf ih =>
    have heq : weightedPhaseTest p r (c • f) =
        fun z => c * weightedPhaseTest p r f z := by
      funext z
      simp only [weightedPhaseTest, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
    rw [heq]
    simpa only [integral_const_mul] using ih.const_mul c

/-- A genuine slot limit controls every continuous joint phase weight,
with arbitrary fixed bounded measurable single-slot factors. -/
theorem tendsto_weighted_continuousPhase
    (νs : ℕ → Measure (J → Y)) (ν : Measure (J → Y))
    [∀ n, IsProbabilityMeasure (νs n)] [IsProbabilityMeasure ν]
    (hlim : IsSlotLimit νs ν) (p : Y → K) (hp : Measurable p)
    (r : J → Y → ℝ) (hr : ∀ j, Measurable (r j))
    (hrb : ∀ j y, ‖r j y‖ ≤ 1) (f : C(J → K, ℝ)) :
    Tendsto (fun n => ∫ z, weightedPhaseTest p r f z ∂νs n) atTop
      (𝓝 (∫ z, weightedPhaseTest p r f z ∂ν)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (tensorAlgebra (J := J) (K := K)) tensorAlgebra_separatesPoints f (ε / 3) (by positivity)
  have hgl := tendsto_weighted_tensorSpan νs ν hlim p hp r hr hrb g.val g.property
  have hevent := (Metric.tendsto_nhds.mp hgl) (ε / 3) (by positivity)
  filter_upwards [hevent] with n hn
  rw [Real.dist_eq] at hn ⊢
  have he1 := integral_weightedPhaseTest_sub_le (νs n) p hp r hr hrb f g.val
  have he2 := integral_weightedPhaseTest_sub_le ν p hp r hr hrb g.val f
  rw [norm_sub_rev] at he1
  have htri := abs_sub_le (∫ z, weightedPhaseTest p r f z ∂νs n)
    (∫ z, weightedPhaseTest p r g.val z ∂νs n) (∫ z, weightedPhaseTest p r f z ∂ν)
  have htri2 := abs_sub_le (∫ z, weightedPhaseTest p r g.val z ∂νs n)
    (∫ z, weightedPhaseTest p r g.val z ∂ν) (∫ z, weightedPhaseTest p r f z ∂ν)
  linarith

end Integrals

end LinearPointwiseFull.ContinuousPhaseTests

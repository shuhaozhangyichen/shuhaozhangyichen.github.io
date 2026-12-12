module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic

/-!
# Passing a selected joining limit to measurable slot tests

Only products of one-coordinate functions are considered here.  In particular,
none of the statements asserts convergence for arbitrary measurable functions
of all coordinates jointly.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology BigOperators

namespace LinearPointwiseFull.SelectedLaw

theorem abs_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, |f i| ≤ 1) (hg : ∀ i ∈ s, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, |f i| ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, |g i| ≤ 1 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hp : |∏ i ∈ s, f i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun i hi => abs_nonneg _) hfs
    have hga : |g a| ≤ 1 := hg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      |f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i|
          = |(f a - g a) * (∏ i ∈ s, f i) +
              g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)| := by congr 1; ring
      _ ≤ |(f a - g a) * (∏ i ∈ s, f i)| +
            |g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)| := abs_add_le _ _
      _ = |f a - g a| * |∏ i ∈ s, f i| +
            |g a| * |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| := by rw [abs_mul, abs_mul]
      _ ≤ |f a - g a| * 1 + 1 * |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| := by
        gcongr
      _ ≤ |f a - g a| + ∑ i ∈ s, |f i - g i| := by
        simpa using add_le_add_left (ih hfs hgs) |f a - g a|

theorem integrable_of_abs_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ := by
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC x))

section Measurable

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

def slotProduct (f : ι → X → ℝ) (x : ι → X) : ℝ := ∏ i, f i (x i)

theorem measurable_slotProduct (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (slotProduct f) := by
  exact Finset.measurable_prod _ (fun i hi => (hf i).comp (measurable_pi_apply i))

omit [MeasurableSpace X] in
theorem abs_slotProduct_le_one (f : ι → X → ℝ) (hf : ∀ i x, |f i x| ≤ 1)
    (x : ι → X) : |slotProduct f x| ≤ 1 := by
  rw [slotProduct, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i hi => abs_nonneg _) (fun i hi => hf i (x i))

theorem integrable_slotProduct (μ : Measure (ι → X)) [IsFiniteMeasure μ]
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) (hfbound : ∀ i x, |f i x| ≤ 1) :
    Integrable (slotProduct f) μ :=
  integrable_of_abs_le μ _ (measurable_slotProduct f hf) (abs_slotProduct_le_one f hfbound)

theorem integral_slotProduct_sub_le
    (μ : Measure (ι → X)) [IsFiniteMeasure μ]
    (f g : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hfbound : ∀ i x, |f i x| ≤ 1) (hgbound : ∀ i x, |g i x| ≤ 1) :
    |(∫ x, slotProduct f x ∂μ) - ∫ x, slotProduct g x ∂μ| ≤
      ∑ i, ∫ x, |f i (x i) - g i (x i)| ∂μ := by
  have hfi := integrable_slotProduct μ f hf hfbound
  have hgi := integrable_slotProduct μ g hg hgbound
  have hi : ∀ i, Integrable (fun x : ι → X => |f i (x i) - g i (x i)|) μ := by
    intro i
    exact ((integrable_of_abs_le μ _ ((hf i).comp (measurable_pi_apply i))
      (fun x => hfbound i (x i))).sub
      (integrable_of_abs_le μ _ ((hg i).comp (measurable_pi_apply i))
        (fun x => hgbound i (x i)))).abs
  rw [← integral_sub hfi hgi, ← integral_finsetSum _ (fun i hi' => hi i)]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono (hfi.sub hgi).abs (integrable_finsetSum _ (fun i hi' => hi i))
  intro x
  exact abs_prod_sub_prod_le_sum Finset.univ (fun i => f i (x i)) (fun i => g i (x i))
    (fun i hi => hfbound i (x i)) (fun i hi => hgbound i (x i))

end Measurable

def clipUnit (a : ℝ) : ℝ := max (-1) (min 1 a)

theorem abs_clipUnit_le_one (a : ℝ) : |clipUnit a| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem abs_sub_clipUnit_le (a b : ℝ) (ha : |a| ≤ 1) :
    |a - clipUnit b| ≤ |a - b| := by
  rcases abs_le.mp ha with ⟨haL, haU⟩
  by_cases hlo : b ≤ -1
  · simp only [clipUnit, min_eq_right (show b ≤ 1 by linarith), max_eq_left hlo]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · by_cases hhi : 1 ≤ b
    · simp only [clipUnit, min_eq_left hhi, max_eq_right (show (-1 : ℝ) ≤ 1 by norm_num)]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp only [clipUnit, min_eq_right (le_of_not_ge hhi),
        max_eq_right (le_of_not_ge hlo), le_refl]

theorem continuous_clipUnit : Continuous clipUnit :=
  continuous_const.max (continuous_const.min continuous_id)

/-- An actual continuous approximation, clipped to the same unit bound as the
measurable input.  Its existence uses regularity of the marginal measure. -/
theorem exists_continuous_unit_approximation
    {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (f : X → ℝ) (hf : Measurable f) (hbound : ∀ x, |f x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, |g x| ≤ 1) ∧
      (∫ x, |f x - g x| ∂μ) ≤ ε := by
  have hfi := integrable_of_abs_le μ f hf hbound
  obtain ⟨g, hg, hgi⟩ := hfi.exists_boundedContinuous_integral_sub_le hε
  let h : X → ℝ := fun x => clipUnit (g x)
  have hc : Continuous h := continuous_clipUnit.comp g.continuous
  have hb : ∀ x, |h x| ≤ 1 := fun x => abs_clipUnit_le_one _
  refine ⟨h, hc, hb, ?_⟩
  have hhi := integrable_of_abs_le μ h hc.measurable hb
  apply (integral_mono (hfi.sub hhi).abs (hfi.sub hgi).norm ?_).trans hg
  intro x
  simpa [Real.norm_eq_abs] using abs_sub_clipUnit_le (f x) (g x) (hbound x)

/-- For a fixed subsequence, continuous slot-product convergence and setwise
convergence of its individual marginals imply measurable slot-product
convergence.  No common subsequence is chosen separately for individual tests. -/
theorem tendsto_measurable_slotProduct_of_continuous
    {ι X : Type*} [Fintype ι] [TopologicalSpace X] [NormalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μs : ℕ → Measure (ι → X)) (μ : Measure (ι → X))
    [∀ n, IsFiniteMeasure (μs n)] [IsFiniteMeasure μ]
    [∀ i, (μ.map (fun x : ι → X => x i)).WeaklyRegular]
    (hmarg : ∀ (i : ι) (u : X → ℝ), Measurable u →
      (∃ C : ℝ, ∀ x, |u x| ≤ C) →
      Tendsto (fun n => ∫ x, u (x i) ∂μs n) atTop (𝓝 (∫ x, u (x i) ∂μ)))
    (hcont : ∀ (g : ι → X → ℝ), (∀ i, Continuous (g i)) →
      (∀ i x, |g i x| ≤ 1) →
      Tendsto (fun n => ∫ x, slotProduct g x ∂μs n) atTop
        (𝓝 (∫ x, slotProduct g x ∂μ)))
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i))
    (hbound : ∀ i x, |f i x| ≤ 1) :
    Tendsto (fun n => ∫ x, slotProduct f x ∂μs n) atTop
      (𝓝 (∫ x, slotProduct f x ∂μ)) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c : ℝ := Fintype.card ι
  have hc : 0 ≤ c := Nat.cast_nonneg _
  let δ : ℝ := ε / (4 * (c + 1))
  have hden : 0 < 4 * (c + 1) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hδmul : (4 * (c + 1)) * δ = ε := by
    dsimp [δ]
    exact mul_div_cancel₀ ε (ne_of_gt hden)
  have happ : ∀ i : ι, ∃ g : X → ℝ, Continuous g ∧ (∀ x, |g x| ≤ 1) ∧
      (∫ x, |f i x - g x| ∂μ.map (fun y : ι → X => y i)) ≤ δ := by
    intro i
    exact exists_continuous_unit_approximation _ (f i) (hf i) (hbound i) hδ
  choose g hgc hgb hge using happ
  have hgm : ∀ i, Measurable (g i) := fun i => (hgc i).measurable
  have hem (i : ι) : Measurable (fun x => |f i x - g i x|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hf i).sub (hgm i)).norm
  have heb (i : ι) (x : X) : |(|f i x - g i x|)| ≤ 2 := by
    rw [abs_abs]
    calc
      |f i x - g i x| ≤ |f i x| + |g i x| := by simpa using abs_sub_le (f i x) 0 (g i x)
      _ ≤ 2 := by linarith [hbound i x, hgb i x]
  have he (i : ι) : (∫ x : ι → X, |f i (x i) - g i (x i)| ∂μ) ≤ δ := by
    have hi := hge i
    rw [integral_map (measurable_pi_apply i).aemeasurable (hem i).aestronglyMeasurable] at hi
    exact hi
  let D : ℝ := ∑ i, ∫ x : ι → X, |f i (x i) - g i (x i)| ∂μ
  have hD : D ≤ c * δ := by
    calc
      D ≤ ∑ i : ι, δ := Finset.sum_le_sum (fun i hi => he i)
      _ = c * δ := by simp [c]
  have herr (i : ι) :
      Tendsto (fun n => ∫ x : ι → X, |f i (x i) - g i (x i)| ∂μs n)
        atTop (𝓝 (∫ x : ι → X, |f i (x i) - g i (x i)| ∂μ)) :=
    hmarg i _ (hem i) ⟨2, heb i⟩
  have hsum : Tendsto (fun n => ∑ i, ∫ x : ι → X, |f i (x i) - g i (x i)| ∂μs n)
      atTop (𝓝 D) := tendsto_finsetSum _ (fun i hi => herr i)
  have hevent : ∀ᶠ n in atTop,
      (∑ i, ∫ x : ι → X, |f i (x i) - g i (x i)| ∂μs n) < D + δ :=
    hsum.eventually_lt_const (lt_add_of_pos_right D hδ)
  have hcevent := (Metric.tendsto_nhds.mp (hcont g hgc hgb)) δ hδ
  filter_upwards [hevent, hcevent] with n hn hcn
  rw [Real.dist_eq] at hcn ⊢
  have hb1 := integral_slotProduct_sub_le (μs n) f g hf hgm hbound hgb
  have hb2 := integral_slotProduct_sub_le μ f g hf hgm hbound hgb
  have htri :
      |(∫ x, slotProduct f x ∂μs n) - ∫ x, slotProduct f x ∂μ| ≤
        |(∫ x, slotProduct f x ∂μs n) - ∫ x, slotProduct g x ∂μs n| +
        |(∫ x, slotProduct g x ∂μs n) - ∫ x, slotProduct g x ∂μ| +
        |(∫ x, slotProduct f x ∂μ) - ∫ x, slotProduct g x ∂μ| := by
    calc
      _ ≤ |(∫ x, slotProduct f x ∂μs n) - ∫ x, slotProduct g x ∂μs n| +
            |(∫ x, slotProduct g x ∂μs n) - ∫ x, slotProduct f x ∂μ| := abs_sub_le _ _ _
      _ ≤ _ := by
        have ht := abs_sub_le (∫ x, slotProduct g x ∂μs n)
          (∫ x, slotProduct g x ∂μ) (∫ x, slotProduct f x ∂μ)
        rw [abs_sub_comm (∫ x, slotProduct g x ∂μ) (∫ x, slotProduct f x ∂μ)] at ht
        linarith
  dsimp [D] at hD
  dsimp [D] at hn
  nlinarith

/-- A single subsequence works for every bounded measurable slot product on a
compact metric realization. Its limit has the prescribed one-slot marginals. -/
theorem exists_compact_selected_law
    {ι X : Type*} [Fintype ι] [MetricSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μs : ℕ → ProbabilityMeasure (ι → X)) (ν : ι → ProbabilityMeasure X)
    (hmarg : ∀ (i : ι) (u : X → ℝ), Measurable u →
      (∃ C : ℝ, ∀ x, |u x| ≤ C) →
      Tendsto (fun n => ∫ x, u (x i) ∂(μs n : Measure (ι → X))) atTop
        (𝓝 (∫ x, u x ∂(ν i : Measure X)))) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (ι → X)),
      StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ) ∧
      (∀ i, (μ : Measure (ι → X)).map (fun x => x i) = (ν i : Measure X)) ∧
      ∀ (f : ι → X → ℝ), (∀ i, Measurable (f i)) → (∀ i x, |f i x| ≤ 1) →
        Tendsto (fun n => ∫ x, slotProduct f x ∂(μs (φ n) : Measure (ι → X))) atTop
          (𝓝 (∫ x, slotProduct f x ∂(μ : Measure (ι → X)))) := by
  classical
  obtain ⟨μ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq μs
  have hm (i : ι) : μ.map (fun x => x i) = ν i := by
    have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (μs ∘ φ) μ hlim (continuous_apply i)
    have h₂ : Tendsto (fun n => (μs (φ n)).map (fun x => x i)) atTop (𝓝 (ν i)) := by
      apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      intro g
      have hb : ∃ C : ℝ, ∀ x, |g x| ≤ C :=
        ⟨‖g‖, fun x => by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x⟩
      have ht := (hmarg i g g.continuous.measurable hb).comp hφ.tendsto_atTop
      have heq (n : ℕ) :
          (∫ x : X, g x ∂((μs (φ n)).map (fun y => y i) : Measure X)) =
            ∫ x : ι → X, g (x i) ∂(μs (φ n) : Measure (ι → X)) := by
        exact integral_map (measurable_pi_apply i).aemeasurable
          g.continuous.measurable.aestronglyMeasurable
      simp_rw [heq]
      exact ht
    exact tendsto_nhds_unique h₁ h₂
  have hmap (i : ι) :
      (μ : Measure (ι → X)).map (fun x => x i) = (ν i : Measure X) :=
    congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) (hm i)
  refine ⟨φ, μ, hφ, hlim, hmap, ?_⟩
  intro f hf hfbound
  apply tendsto_measurable_slotProduct_of_continuous
    (fun n => (μs (φ n) : Measure (ι → X))) (μ : Measure (ι → X)) ?_ ?_ f hf hfbound
  · intro i u hu hb
    have ht := (hmarg i u hu hb).comp hφ.tendsto_atTop
    rw [← hmap i,
      integral_map (measurable_pi_apply i).aemeasurable hu.aestronglyMeasurable] at ht
    exact ht
  · intro g hgc hgb
    have hp : Continuous (slotProduct g) :=
      continuous_finsetProd _ (fun i hi => (hgc i).comp (continuous_apply i))
    let G : BoundedContinuousFunction (ι → X) ℝ :=
      .ofNormedAddCommGroup (slotProduct g) hp 1
        (fun x => by simpa only [Real.norm_eq_abs] using abs_slotProduct_le_one g hgb x)
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) G

theorem tendsto_bounded_slotProduct_of_unit
    {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μs : ℕ → Measure (ι → X)) (μ : Measure (ι → X))
    (hunit : ∀ (f : ι → X → ℝ), (∀ i, Measurable (f i)) → (∀ i x, |f i x| ≤ 1) →
      Tendsto (fun n => ∫ x, slotProduct f x ∂μs n) atTop (𝓝 (∫ x, slotProduct f x ∂μ)))
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) :
    Tendsto (fun n => ∫ x, slotProduct f x ∂μs n) atTop (𝓝 (∫ x, slotProduct f x ∂μ)) := by
  classical
  choose C hC using hb
  let c : ι → ℝ := fun i => max 1 (C i)
  have hpos (i : ι) : 0 < c i := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let g : ι → X → ℝ := fun i x => f i x / c i
  have hg : ∀ i, Measurable (g i) := fun i => (hf i).div_const _
  have hgb (i : ι) (x : X) : |g i x| ≤ 1 := by
    dsimp [g]
    rw [abs_div, abs_of_pos (hpos i)]
    exact (div_le_one (hpos i)).mpr ((hC i x).trans (le_max_right _ _))
  have hprod : slotProduct f = fun x => (∏ i, c i) * slotProduct g x := by
    funext x
    calc
      slotProduct f x = ∏ i, c i * g i (x i) := by
        apply Finset.prod_congr rfl
        intro i hi
        exact (mul_div_cancel₀ (f i (x i)) (ne_of_gt (hpos i))).symm
      _ = _ := Finset.prod_mul_distrib
  have ht := (hunit g hg hgb).const_mul (∏ i, c i)
  simpa only [hprod, integral_const_mul] using ht

def coordinateMap {ι X Y : Type*} (j : X → Y) (x : ι → X) : ι → Y := fun i => j (x i)

theorem measurable_coordinateMap {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (j : X → Y) (hj : Measurable j) : Measurable (coordinateMap (ι := ι) j) :=
  measurable_pi_iff.mpr (fun i => hj.comp (measurable_pi_apply i))

theorem integral_slotProduct_map
    {ι X Y : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (ι → X)) (j : X → Y) (hj : Measurable j)
    (f : ι → Y → ℝ) (hf : ∀ i, Measurable (f i)) :
    (∫ y, slotProduct f y ∂μ.map (coordinateMap j)) =
      ∫ x, slotProduct (fun i a => f i (j a)) x ∂μ :=
  integral_map (measurable_coordinateMap j hj).aemeasurable
    (measurable_slotProduct f hf).aestronglyMeasurable

theorem map_eval_coordinateMap
    {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (ι → X)) (j : X → Y) (hj : Measurable j) (i : ι) :
    (μ.map (coordinateMap j)).map (fun x => x i) = (μ.map (fun x => x i)).map j := by
  rw [Measure.map_map (measurable_pi_apply i) (measurable_coordinateMap j hj),
    Measure.map_map hj (measurable_pi_apply i)]
  rfl

/-- A fixed compact metric Borel realization, used only for extraction of a
common subsequence. The selected law itself is subsequently pulled back. -/
abbrev CompactModel := Set.Icc (-(Real.pi / 2)) (Real.pi / 2)

noncomputable def compactEmbedding (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    (x : X) : CompactModel :=
  ⟨Real.arctan (embeddingReal X x),
    (Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

theorem measurableEmbedding_compactEmbedding (X : Type*)
    [MeasurableSpace X] [StandardBorelSpace X] : MeasurableEmbedding (compactEmbedding X) := by
  have hm : Measurable (compactEmbedding X) :=
    (Real.continuous_arctan.measurable.comp (measurable_embeddingReal X)).subtype_mk
  apply hm.measurableEmbedding
  intro x y h
  apply (measurableEmbedding_embeddingReal X).injective
  apply Real.arctan_injective
  exact congrArg (fun z : CompactModel => (z : ℝ)) h

/-- On a standard Borel space, setwise convergence of each individual marginal
gives a single selected-law subsequence for all bounded measurable slot
products. No topology or continuity of the original dynamics is assumed. -/
theorem exists_selected_law
    {ι X : Type*} [Fintype ι] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μs : ℕ → ProbabilityMeasure (ι → X)) (ν : ι → ProbabilityMeasure X)
    (hmarg : ∀ (i : ι) (u : X → ℝ), Measurable u →
      (∃ C : ℝ, ∀ x, |u x| ≤ C) →
      Tendsto (fun n => ∫ x, u (x i) ∂(μs n : Measure (ι → X))) atTop
        (𝓝 (∫ x, u x ∂(ν i : Measure X)))) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (ι → X)), StrictMono φ ∧
      (∀ i, (μ : Measure (ι → X)).map (fun x => x i) = (ν i : Measure X)) ∧
      ∀ (f : ι → X → ℝ), (∀ i, Measurable (f i)) →
        (∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) →
        Tendsto (fun n => ∫ x, slotProduct f x ∂(μs (φ n) : Measure (ι → X))) atTop
          (𝓝 (∫ x, slotProduct f x ∂(μ : Measure (ι → X)))) := by
  classical
  let j : X → CompactModel := compactEmbedding X
  have hj : MeasurableEmbedding j := measurableEmbedding_compactEmbedding X
  let r : CompactModel → X := hj.invFun
  have hr : Measurable r := hj.measurable_invFun
  have hri (x : X) : r (j x) = x := hj.leftInverse_invFun x
  let μK : ℕ → ProbabilityMeasure (ι → CompactModel) :=
    fun n => (μs n).map (coordinateMap j)
  let νK : ι → ProbabilityMeasure CompactModel := fun i => (ν i).map j
  have hmargK : ∀ (i : ι) (u : CompactModel → ℝ), Measurable u →
      (∃ C : ℝ, ∀ x, |u x| ≤ C) →
      Tendsto (fun n => ∫ x, u (x i) ∂(μK n : Measure (ι → CompactModel))) atTop
        (𝓝 (∫ x, u x ∂(νK i : Measure CompactModel))) := by
    intro i u hu hb
    obtain ⟨C, hC⟩ := hb
    have ht := hmarg i (fun x => u (j x)) (hu.comp hj.measurable)
      ⟨C, fun x => hC (j x)⟩
    have hleft (n : ℕ) :
        (∫ x : ι → CompactModel, u (x i) ∂(μK n : Measure (ι → CompactModel))) =
          ∫ x : ι → X, u (j (x i)) ∂(μs n : Measure (ι → X)) := by
      exact integral_map (measurable_coordinateMap j hj.measurable).aemeasurable
        (hu.comp (measurable_pi_apply i)).aestronglyMeasurable
    have hright : (∫ x, u x ∂(νK i : Measure CompactModel)) =
        ∫ x, u (j x) ∂(ν i : Measure X) :=
      integral_map hj.measurable.aemeasurable hu.aestronglyMeasurable
    simp_rw [hleft, hright]
    exact ht
  obtain ⟨φ, κ, hφ, hweak, hκmap, hκslot⟩ := exists_compact_selected_law μK νK hmargK
  let μ : ProbabilityMeasure (ι → X) := κ.map (coordinateMap r)
  refine ⟨φ, μ, hφ, ?_, ?_⟩
  · intro i
    change (((κ : Measure (ι → CompactModel)).map (coordinateMap r)).map (fun x => x i)) = _
    rw [map_eval_coordinateMap _ r hr, hκmap i]
    change ((ν i : Measure X).map j).map r = _
    rw [Measure.map_map hr hj.measurable]
    have hid : r ∘ j = id := funext hri
    rw [hid, Measure.map_id]
  · intro f hf hb
    apply tendsto_bounded_slotProduct_of_unit
      (fun n => (μs (φ n) : Measure (ι → X))) (μ : Measure (ι → X)) ?_ f hf hb
    intro g hgm hgb
    let G : ι → CompactModel → ℝ := fun i y => g i (r y)
    have hGm : ∀ i, Measurable (G i) := fun i => (hgm i).comp hr
    have hGb : ∀ i y, |G i y| ≤ 1 := fun i y => hgb i (r y)
    have ht := hκslot G hGm hGb
    have hleft (n : ℕ) :
        (∫ x, slotProduct G x ∂(μK (φ n) : Measure (ι → CompactModel))) =
          ∫ x, slotProduct g x ∂(μs (φ n) : Measure (ι → X)) := by
      change (∫ x, slotProduct G x ∂(μs (φ n) : Measure (ι → X)).map (coordinateMap j)) = _
      rw [integral_slotProduct_map _ j hj.measurable G hGm]
      simp only [G, hri]
    have hright : (∫ x, slotProduct G x ∂(κ : Measure (ι → CompactModel))) =
        ∫ x, slotProduct g x ∂(μ : Measure (ι → X)) := by
      symm
      exact integral_slotProduct_map (κ : Measure (ι → CompactModel)) r hr g hgm
    simpa only [hleft, hright] using ht

theorem slotProduct_indicators
    {ι X : Type*} [Fintype ι] (s : ι → Set X) :
    slotProduct (fun i => (s i).indicator (1 : X → ℝ)) =
      (Set.pi Set.univ s).indicator (1 : (ι → X) → ℝ) := by
  classical
  funext x
  by_cases hx : ∀ i, x i ∈ s i
  · have hx' : x ∈ Set.pi Set.univ s := by simpa only [Set.mem_univ_pi] using hx
    rw [Set.indicator_of_mem hx']
    simp only [slotProduct, Set.indicator_of_mem (hx _), Pi.one_apply, Finset.prod_const_one]
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    have hx' : x ∉ Set.pi Set.univ s := by
      intro h
      exact hi (Set.mem_univ_pi.mp h i)
    rw [Set.indicator_of_notMem hx']
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

/-- Bounded slot products determine a finite measure. This uses the measurable
rectangle pi-system, not approximation of arbitrary joint measurable tests. -/
theorem measure_eq_of_slotProduct_integrals
    {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ ν : Measure (ι → X)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (f : ι → X → ℝ), (∀ i, Measurable (f i)) → (∀ i x, |f i x| ≤ 1) →
      (∫ x, slotProduct f x ∂μ) = ∫ x, slotProduct f x ∂ν) : μ = ν := by
  classical
  let C : Set (Set (ι → X)) :=
    Set.pi Set.univ '' Set.pi Set.univ (fun _ : ι => {s : Set X | MeasurableSet s})
  apply Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ)
    (by simpa only [C] using (generateFrom_pi (α := fun _ : ι => X)).symm)
    isPiSystem_pi (Set.iUnion_const Set.univ) ?_ (fun _ => measure_ne_top μ _) ?_
  · intro n
    refine ⟨fun _ => Set.univ, ?_, ?_⟩
    · simp
    · simp
  · rintro s ⟨t, ht, rfl⟩
    have htm : ∀ i, MeasurableSet (t i) := by simpa only [Set.mem_univ_pi, Set.mem_ofPred_eq] using ht
    have hi := h (fun i => (t i).indicator (1 : X → ℝ))
      (fun i => measurable_const.indicator (htm i))
      (fun i x => by by_cases hx : x ∈ t i <;> simp [hx])
    rw [slotProduct_indicators, integral_indicator_one (MeasurableSet.pi Set.countable_univ
      (fun i hi => htm i)), integral_indicator_one (MeasurableSet.pi Set.countable_univ
      (fun i hi => htm i))] at hi
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp hi

def coordinateAction {ι X : Type*} (S : ι → X → X) (x : ι → X) : ι → X := fun i => S i (x i)

theorem measurable_coordinateAction {ι X : Type*} [MeasurableSpace X]
    (S : ι → X → X) (hS : ∀ i, Measurable (S i)) : Measurable (coordinateAction S) :=
  measurable_pi_iff.mpr (fun i => (hS i).comp (measurable_pi_apply i))

theorem measurePreserving_of_slotProduct_integrals
    {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure (ι → X)) [IsFiniteMeasure μ]
    (S : ι → X → X) (hS : ∀ i, Measurable (S i))
    (h : ∀ (f : ι → X → ℝ), (∀ i, Measurable (f i)) → (∀ i x, |f i x| ≤ 1) →
      (∫ x, slotProduct f (coordinateAction S x) ∂μ) = ∫ x, slotProduct f x ∂μ) :
    MeasurePreserving (coordinateAction S) μ μ := by
  have hSm := measurable_coordinateAction S hS
  refine ⟨hSm, ?_⟩
  apply measure_eq_of_slotProduct_integrals _ _
  intro f hf hb
  rw [integral_map hSm.aemeasurable (measurable_slotProduct f hf).aestronglyMeasurable]
  exact h f hf hb

/-- The interval-translation error passes to a selected law. It suffices to
control the finite-measure error for unit-bounded slot products. -/
theorem measurePreserving_of_selected_limits
    {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μs : ℕ → Measure (ι → X)) (μ : Measure (ι → X)) [IsFiniteMeasure μ]
    (hlim : ∀ (f : ι → X → ℝ), (∀ i, Measurable (f i)) → (∀ i x, |f i x| ≤ 1) →
      Tendsto (fun n => ∫ x, slotProduct f x ∂μs n) atTop (𝓝 (∫ x, slotProduct f x ∂μ)))
    (S : ι → X → X) (hS : ∀ i, Measurable (S i))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hboundary : ∀ (f : ι → X → ℝ), (∀ i, Measurable (f i)) → (∀ i x, |f i x| ≤ 1) →
      ∀ n, |(∫ x, slotProduct f (coordinateAction S x) ∂μs n) -
        ∫ x, slotProduct f x ∂μs n| ≤ ε n) :
    MeasurePreserving (coordinateAction S) μ μ := by
  apply measurePreserving_of_slotProduct_integrals μ S hS
  intro f hf hb
  have ht := (hlim (fun i x => f i (S i x))
      (fun i => (hf i).comp (hS i)) (fun i x => hb i (S i x))).sub (hlim f hf hb)
  have hz : Tendsto (fun n => (∫ x, slotProduct f (coordinateAction S x) ∂μs n) -
        ∫ x, slotProduct f x ∂μs n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hε
    simpa only [Real.norm_eq_abs] using hboundary f hf hb n
  exact sub_eq_zero.mp (tendsto_nhds_unique ht hz)

/-- Simultaneous construction, marginal identities and invariance. A prescribed
subsequence can be supplied as `μs`; no selector is changed during extraction. -/
theorem exists_invariant_selected_law
    {ι X : Type*} [Fintype ι] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μs : ℕ → ProbabilityMeasure (ι → X)) (ν : ι → ProbabilityMeasure X)
    (hmarg : ∀ (i : ι) (u : X → ℝ), Measurable u →
      (∃ C : ℝ, ∀ x, |u x| ≤ C) →
      Tendsto (fun n => ∫ x, u (x i) ∂(μs n : Measure (ι → X))) atTop
        (𝓝 (∫ x, u x ∂(ν i : Measure X))))
    (S : ι → X → X) (hS : ∀ i, Measurable (S i))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hboundary : ∀ (f : ι → X → ℝ), (∀ i, Measurable (f i)) → (∀ i x, |f i x| ≤ 1) →
      ∀ n, |(∫ x, slotProduct f (coordinateAction S x) ∂(μs n : Measure (ι → X))) -
        ∫ x, slotProduct f x ∂(μs n : Measure (ι → X))| ≤ ε n) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (ι → X)), StrictMono φ ∧
      (∀ i, (μ : Measure (ι → X)).map (fun x => x i) = (ν i : Measure X)) ∧
      MeasurePreserving (coordinateAction S) (μ : Measure (ι → X)) (μ : Measure (ι → X)) ∧
      ∀ (f : ι → X → ℝ), (∀ i, Measurable (f i)) →
        (∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) →
        Tendsto (fun n => ∫ x, slotProduct f x ∂(μs (φ n) : Measure (ι → X))) atTop
          (𝓝 (∫ x, slotProduct f x ∂(μ : Measure (ι → X)))) := by
  obtain ⟨φ, μ, hφ, hm, hlim⟩ := exists_selected_law μs ν hmarg
  refine ⟨φ, μ, hφ, hm, ?_, hlim⟩
  apply measurePreserving_of_selected_limits
    (fun n => (μs (φ n) : Measure (ι → X))) (μ : Measure (ι → X))
    (fun f hf hb => hlim f hf (fun i => ⟨1, hb i⟩)) S hS
    (ε ∘ φ) (hε.comp hφ.tendsto_atTop)
  intro f hf hb n
  exact hboundary f hf hb (φ n)

end LinearPointwiseFull.SelectedLaw

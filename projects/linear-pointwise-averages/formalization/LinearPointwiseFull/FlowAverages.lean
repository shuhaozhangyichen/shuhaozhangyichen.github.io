module

public import LinearPointwiseFull.SelectedBoundary
public import LinearPointwiseFull.BilinearInput
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-!
# Full real-time one- and two-slot averages

The real-time result is obtained from the already proved discrete
two-commuting theorem by integrating the phase in `t = n + s`. No additional
ergodic-theorem axiom is introduced.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace LinearPointwiseFull.FlowAverages

open SelectedMarginals SelectedBoundary

theorem intervalIntegrable_of_bound (f : ℝ → ℝ) (hf : Measurable f)
    {C : ℝ} (hb : ∀ t, |f t| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  have hi : IntervalIntegrable (fun _ : ℝ => C) volume a b := intervalIntegrable_const
  exact hi.mono_fun' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => by simpa only [Real.norm_eq_abs] using hb t))

theorem abs_intervalIntegral_le (f : ℝ → ℝ) {C : ℝ} (hb : ∀ t, |f t| ≤ C)
    (a b : ℝ) : |∫ t in a..b, f t| ≤ C * |b - a| := by
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (C := C) (a := a) (b := b)
      (fun t _ => by simpa only [Real.norm_eq_abs] using hb t))

/-- Integer lengths determine the full positive-real-length limit of a bounded
measurable time average. The last incomplete block has length at most one. -/
theorem tendsto_intervalAverage_of_nat
    (f : ℝ → ℝ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t, |f t| ≤ C)
    {l : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(n : ℝ), f t)
      atTop (𝓝 l)) :
    Tendsto (fun a : ℝ≥0 => (a : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(a : ℝ), f t)
      atTop (𝓝 l) := by
  have hco : Tendsto (fun a : ℝ≥0 => (a : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hfloor : Tendsto (fun a : ℝ≥0 => ⌊(a : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hco
  have hratio : Tendsto (fun a : ℝ≥0 => (⌊(a : ℝ)⌋₊ : ℝ) / (a : ℝ)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hco
  have hrem : Tendsto (fun a : ℝ≥0 => (a : ℝ)⁻¹ *
      ∫ t in (⌊(a : ℝ)⌋₊ : ℝ)..(a : ℝ), f t) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun a => ?_) (hco.const_div_atTop C)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr a.coe_nonneg)]
    calc
      _ ≤ (a : ℝ)⁻¹ * (C * |(a : ℝ) - (⌊(a : ℝ)⌋₊ : ℝ)|) :=
        mul_le_mul_of_nonneg_left (abs_intervalIntegral_le f hb _ _) (by positivity)
      _ ≤ (a : ℝ)⁻¹ * (C * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Nat.abs_sub_floor_le a.coe_nonneg) hC) (by positivity)
      _ = C / (a : ℝ) := by ring
  have ht := (hratio.mul (h.comp hfloor)).add hrem
  simp only [one_mul, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ≥0)] with a ha
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have ha0 : (a : ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha1)
  have hn0 : (⌊(a : ℝ)⌋₊ : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Nat.floor_pos.mpr ha1.le))
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_bound f hf hb 0 (⌊(a : ℝ)⌋₊ : ℝ))
    (intervalIntegrable_of_bound f hf hb (⌊(a : ℝ)⌋₊ : ℝ) (a : ℝ))
  dsimp only [Function.comp_def]
  rw [div_eq_mul_inv]
  field_simp
  nlinarith [hadd]

noncomputable def phaseAverage {Y : Type*} (H : ℝ × Y → ℝ) (n : ℕ)
    (sy : ℝ × Y) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, H ((k : ℝ) + sy.1, sy.2)

theorem measurable_phaseAverage {Y : Type*} [MeasurableSpace Y]
    (H : ℝ × Y → ℝ) (hH : Measurable H) (n : ℕ) :
    Measurable (phaseAverage H n) := by
  apply measurable_const.mul
  apply Finset.measurable_fun_sum
  intro k _
  exact hH.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)

theorem abs_phaseAverage_le {Y : Type*} (H : ℝ × Y → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ ty, |H ty| ≤ C) (n : ℕ) (sy : ℝ × Y) :
    |phaseAverage H n sy| ≤ C := by
  by_cases hn : n = 0
  · simp [phaseAverage, hn, hC]
  have hnreal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold phaseAverage
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hnreal.le)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |H ((k : ℝ) + sy.1, sy.2)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hb _)) (by positivity)
    _ = C := by simp [mul_comm, ne_of_gt hnreal]

theorem integral_phaseAverage_eq {Y : Type*} [MeasurableSpace Y]
    (H : ℝ × Y → ℝ) (hH : Measurable H) {C : ℝ} (hb : ∀ ty, |H ty| ≤ C)
    (n : ℕ) (y : Y) :
    (∫ s in Set.Icc (0 : ℝ) 1, phaseAverage H n (s, y)) =
      (n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(n : ℝ), H (t, y) := by
  have hm : Measurable (fun t : ℝ => H (t, y)) := hH.comp measurable_prodMk_right
  have hi := intervalIntegrable_of_bound (fun t => H (t, y)) hm (fun t => hb (t, y))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  unfold phaseAverage
  rw [intervalIntegral.integral_const_mul]
  congr 1
  dsimp only
  rw [intervalIntegral.integral_finsetSum (s := Finset.range n)
    (f := fun k : ℕ => fun s : ℝ => H ((k : ℝ) + s, y)) (fun k _ =>
    intervalIntegrable_of_bound (fun s => H ((k : ℝ) + s, y))
      (hm.comp (measurable_const.add measurable_id)) (fun s => hb _) 0 1)]
  have hs (k : ℕ) : (∫ s in (0 : ℝ)..1, H ((k : ℝ) + s, y)) =
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), H (t, y) := by
    rw [show (fun s : ℝ => H ((k : ℝ) + s, y)) =
      (fun s => H (s + (k : ℝ), y)) by ext s; rw [add_comm]]
    rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => H (t, y)) (k : ℝ)]
    simp [Nat.cast_add, add_comm]
  simp_rw [hs]
  simpa using intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ))
    (fun k _ => hi (k : ℝ) ((k + 1 : ℕ) : ℝ))

/-- A phasewise discrete pointwise theorem yields the full real-time theorem.
The measurable convergence event is used to interchange the two almost-everywhere
quantifiers before integrating the phase. -/
theorem ae_exists_timeAverage_limit_of_phase
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (H : ℝ × Y → ℝ) (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ty, |H ty| ≤ C)
    (hphase : ∀ s : ℝ, ∀ᵐ y ∂μ, ∃ l : ℝ,
      Tendsto (fun n => phaseAverage H n (s, y)) atTop (𝓝 l)) :
    ∀ᵐ y ∂μ, ∃ l : ℝ, Tendsto
      (fun a : ℝ≥0 => (a : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(a : ℝ), H (t, y))
      atTop (𝓝 l) := by
  let ρ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hswap : ∀ᵐ y ∂μ, ∀ᵐ s ∂ρ, ∃ l : ℝ,
      Tendsto (fun n => phaseAverage H n (s, y)) atTop (𝓝 l) :=
    (Measure.ae_ae_comm (measurableSet_exists_tendsto (measurable_phaseAverage H hH))).mp
      (Filter.Eventually.of_forall hphase)
  filter_upwards [hswap] with y hy
  obtain ⟨g, hg, hglim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun n => ((measurable_phaseAverage H hH n).comp measurable_prodMk_right).aestronglyMeasurable) hy
  have hnat : Tendsto (fun n => ∫ s, phaseAverage H n (s, y) ∂ρ)
      atTop (𝓝 (∫ s, g s ∂ρ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => ((measurable_phaseAverage H hH n).comp measurable_prodMk_right).aestronglyMeasurable)
      (integrable_const C) ?_ hglim
    exact fun n => Filter.Eventually.of_forall (fun s => by
      simpa only [Real.norm_eq_abs, Function.comp_def] using abs_phaseAverage_le H hC hb n (s, y))
  have hnat' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(n : ℝ), H (t, y))
      atTop (𝓝 (∫ s, g s ∂ρ)) := by
    simpa only [ρ, integral_phaseAverage_eq H hH hb] using hnat
  exact ⟨_, tendsto_intervalAverage_of_nat (fun t => H (t, y))
    (hH.comp measurable_prodMk_right) hC (fun t => hb _) hnat'⟩

/-- Real-valued form of the imported, kernel-checked two-commuting theorem. -/
theorem ae_bilinear_real_convergence
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (T U : Y → Y) (hT : MeasurePreserving T μ μ) (hU : MeasurePreserving U μ μ)
    (hTU : T ∘ U = U ∘ T)
    (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ D) :
    ∀ᵐ y ∂μ, ∃ l : ℝ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] y) * g (U^[k] y))
      atTop (𝓝 l) := by
  have hf' : MemLp (fun y => (f y : ℂ)) ⊤ μ :=
    memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hfb y))
  have hg' : MemLp (fun y => (g y : ℂ)) ⊤ μ :=
    memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hg).aestronglyMeasurable D
      (Filter.Eventually.of_forall (fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hgb y))
  have ht := pointwise_convergence_two_commuting hT hU hTU
    (by simp : (1 : ℝ≥0∞) ≤ ⊤) (by simp : (1 : ℝ≥0∞) ≤ ⊤) (by simp) hf' hg'
  filter_upwards [ht] with y hy
  obtain ⟨l, hl⟩ := hy
  refine ⟨l.re, ?_⟩
  have heq (n : ℕ) : (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n,
      (f (T^[k] y) : ℂ) * (g (U^[k] y) : ℂ) =
      ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] y) * g (U^[k] y) : ℝ) := by
    push_cast
    rfl
  simp_rw [heq] at hl
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto l).comp hl

theorem iterate_flow {Y : Type*} (S : ℝ → Y → Y)
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (a : ℝ) (n : ℕ) (y : Y) : (S a)^[n] y = S ((n : ℝ) * a) y := by
  induction n with
  | zero => simpa using (hzero y).symm
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, ← hadd]
      congr 1
      push_cast
      ring

/-- Bounded measurable two-slot averages along a jointly measurable
probability-preserving real flow converge for all positive real lengths.
Integer slopes are included; the proof also permits arbitrary real slopes. -/
theorem ae_bilinear_timeAverage_convergence
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2))
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (a b : ℝ) (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ D) :
    ∀ᵐ y ∂μ, ∃ l : ℝ, Tendsto
      (fun A : ℝ≥0 => (A : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(A : ℝ),
        f (S (a * t) y) * g (S (b * t) y)) atTop (𝓝 l) := by
  let H : ℝ × Y → ℝ := fun ty => f (S (a * ty.1) ty.2) * g (S (b * ty.1) ty.2)
  have hHm : Measurable H :=
    (hf.comp (hS.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd))).mul
      (hg.comp (hS.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)))
  have hHb : ∀ ty, |H ty| ≤ C * D := by
    intro ty
    exact (abs_mul _ _).trans_le (mul_le_mul (hfb _) (hgb _) (abs_nonneg _) hC)
  apply ae_exists_timeAverage_limit_of_phase μ H hHm (mul_nonneg hC hD) hHb
  intro s
  have hcomm : (S a) ∘ (S b) = (S b) ∘ (S a) := by
    funext y
    simp only [Function.comp_apply, ← hadd, add_comm a b]
  have hp := ae_bilinear_real_convergence μ (S a) (S b) (hpres a) (hpres b) hcomm
    (fun y => f (S (a * s) y)) (fun y => g (S (b * s) y))
    (hf.comp (hpres _).measurable) (hg.comp (hpres _).measurable)
    (fun y => hfb _) (fun y => hgb _)
  filter_upwards [hp] with y hy
  obtain ⟨l, hl⟩ := hy
  refine ⟨l, ?_⟩
  have heq (n : ℕ) : phaseAverage H n (s, y) =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        f (S (a * s) ((S a)^[k] y)) * g (S (b * s) ((S b)^[k] y)) := by
    unfold phaseAverage H
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [iterate_flow S hzero hadd, iterate_flow S hzero hadd, ← hadd, ← hadd]
    rw [show a * ((k : ℝ) + s) = a * s + (k : ℝ) * a by ring,
      show b * ((k : ℝ) + s) = b * s + (k : ℝ) * b by ring]
  simpa only [heq] using hl

theorem ae_single_timeAverage_convergence
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2))
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (a : ℝ) (f : Y → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ y, |f y| ≤ C) :
    ∀ᵐ y ∂μ, ∃ l : ℝ, Tendsto
      (fun A : ℝ≥0 => (A : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(A : ℝ), f (S (a * t) y))
      atTop (𝓝 l) := by
  simpa only [mul_one] using ae_bilinear_timeAverage_convergence μ S hS hzero hadd hpres
    a 0 f (fun _ => 1) hf measurable_const hC (by norm_num : (0 : ℝ) ≤ 1)
    hfb (fun _ => by norm_num : ∀ y : Y, |(1 : ℝ)| ≤ 1)

theorem stronglyMeasurable_timeAverage
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (sample : ℝ × Y → X) (hsample : Measurable sample)
    (F : X → ℝ) (hF : Measurable F) (A : ℝ≥0) :
    StronglyMeasurable (timeAverage sample F A) := by
  unfold timeAverage
  exact stronglyMeasurable_const.mul (hF.comp hsample).stronglyMeasurable.integral_prod_left'

theorem abs_timeAverage_le {Y X : Type*} (sample : ℝ × Y → X) (F : X → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hFb : ∀ x, |F x| ≤ C) (A : ℝ≥0) (y : Y) :
    |timeAverage sample F A y| ≤ C := by
  by_cases hA : A = 0
  · simp [timeAverage, hA, hC]
  have hAr : (A : ℝ) ≠ 0 := by exact_mod_cast hA
  rw [timeAverage_eq_intervalIntegral, abs_mul, abs_of_nonneg (inv_nonneg.mpr A.coe_nonneg)]
  calc
    _ ≤ (A : ℝ)⁻¹ * (C * |(A : ℝ) - 0|) := mul_le_mul_of_nonneg_left
      (abs_intervalIntegral_le (fun t => F (sample (t, y))) (fun t => hFb _) 0 (A : ℝ))
      (by positivity)
    _ = C := by rw [sub_zero, abs_of_nonneg A.coe_nonneg]; field_simp

/-- The full-length almost-everywhere limit can be chosen as a measurable
function, with its bound inherited from the actual finite averages. -/
theorem exists_measurable_timeAverage_limit
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] (μ : Measure Y)
    (sample : ℝ × Y → X) (hsample : Measurable sample)
    (F : X → ℝ) (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C) (hFb : ∀ x, |F x| ≤ C)
    (htime : ∀ᵐ y ∂μ, ∃ l : ℝ,
      Tendsto (fun A : ℝ≥0 => timeAverage sample F A y) atTop (𝓝 l)) :
    ∃ g : Y → ℝ, StronglyMeasurable g ∧
      (∀ᵐ y ∂μ, Tendsto (fun A : ℝ≥0 => timeAverage sample F A y) atTop (𝓝 (g y))) ∧
      (∀ᵐ y ∂μ, |g y| ≤ C) := by
  have hnat : ∀ᵐ y ∂μ, ∃ l : ℝ,
      Tendsto (fun n : ℕ => timeAverage sample F (n : ℝ≥0) y) atTop (𝓝 l) := by
    filter_upwards [htime] with y hy
    obtain ⟨l, hl⟩ := hy
    exact ⟨l, hl.comp tendsto_natCast_atTop_atTop⟩
  obtain ⟨g, hg, hglim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun n => (stronglyMeasurable_timeAverage sample hsample F hF (n : ℝ≥0)).aestronglyMeasurable) hnat
  refine ⟨g, hg, ?_, ?_⟩
  · filter_upwards [htime, hglim] with y hy hgy
    obtain ⟨l, hl⟩ := hy
    have heq : l = g y := tendsto_nhds_unique (hl.comp tendsto_natCast_atTop_atTop) hgy
    rwa [heq] at hl
  · filter_upwards [hglim] with y hy
    exact le_of_tendsto hy.abs (Filter.Eventually.of_forall
      (fun n => abs_timeAverage_le sample F hC hFb (n : ℝ≥0) y))

def flowSample {ι Y : Type*} (S : ℝ → Y → Y) (a : ι → ℝ) (ty : ℝ × Y) : ι → Y :=
  fun i => S (a i * ty.1) ty.2

theorem measurable_flowSample {ι Y : Type*} [MeasurableSpace Y]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2)) (a : ι → ℝ) :
    Measurable (flowSample S a) := by
  apply Measurable.of_eval
  intro i
  exact hS.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)

theorem integral_single_timeAverage
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (a : ℝ) (f : Y → ℝ) (hf : Measurable f) {C : ℝ} (hfb : ∀ y, |f y| ≤ C)
    (A : ℝ≥0) (hA : A ≠ 0) :
    (∫ y, timeAverage (fun ty : ℝ × Y => S (a * ty.1) ty.2) f A y ∂μ) = ∫ y, f y ∂μ := by
  have hfun : Measurable (fun ty : ℝ × Y => f (S (a * ty.1) ty.2)) :=
    hf.comp (hS.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd))
  let : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (A : ℝ))) := by
    rw [Set.uIoc_of_le A.coe_nonneg]
    infer_instance
  have hi : Integrable (fun ty : ℝ × Y => f (S (a * ty.1) ty.2))
      ((volume.restrict (Set.uIoc (0 : ℝ) (A : ℝ))).prod μ) :=
    Integrable.of_bound hfun.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun ty => by simpa only [Real.norm_eq_abs] using hfb _))
  have hInt (t : ℝ) : (∫ y, f (S (a * t) y) ∂μ) = ∫ y, f y ∂μ := by
    rw [← integral_map (hpres _).measurable.aemeasurable hf.aestronglyMeasurable, (hpres _).map_eq]
  simp_rw [timeAverage_eq_intervalIntegral]
  rw [integral_const_mul, ← intervalIntegral_integral_swap hi]
  simp_rw [hInt]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  have hAr : (A : ℝ) ≠ 0 := by exact_mod_cast hA
  rw [← mul_assoc, inv_mul_cancel₀ hAr, one_mul]

/-- The ordinary one-slot theorem has the correct integral, without any
assumed selected-law marginal. -/
theorem exists_single_timeAverage_limit_integral
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2))
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (a : ℝ) (f : Y → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ y, |f y| ≤ C) :
    ∃ g : Y → ℝ, StronglyMeasurable g ∧
      (∀ᵐ y ∂μ, Tendsto
        (fun A : ℝ≥0 => timeAverage (fun ty : ℝ × Y => S (a * ty.1) ty.2) f A y)
        atTop (𝓝 (g y))) ∧
      (∀ᵐ y ∂μ, |g y| ≤ C) ∧ (∫ y, g y ∂μ) = ∫ y, f y ∂μ := by
  let sample : ℝ × Y → Y := fun ty => S (a * ty.1) ty.2
  have hs : Measurable sample := hS.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have htime : ∀ᵐ y ∂μ, ∃ l : ℝ,
      Tendsto (fun A : ℝ≥0 => timeAverage sample f A y) atTop (𝓝 l) := by
    simpa only [timeAverage_eq_intervalIntegral, sample] using
      ae_single_timeAverage_convergence μ S hS hzero hadd hpres a f hf hC hfb
  obtain ⟨g, hg, hglim, hgb⟩ := exists_measurable_timeAverage_limit μ sample hs f hf hC hfb htime
  refine ⟨g, hg, hglim, hgb, ?_⟩
  have ht : Tendsto (fun n : ℕ => ∫ y, timeAverage sample f (n + 1 : ℕ) y ∂μ)
      atTop (𝓝 (∫ y, g y ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (stronglyMeasurable_timeAverage sample hs f hf (n + 1 : ℕ)).aestronglyMeasurable)
      (integrable_const C) ?_ ?_
    · exact fun n => Filter.Eventually.of_forall (fun y => by
        simpa only [Real.norm_eq_abs] using abs_timeAverage_le sample f hC hfb (n + 1 : ℕ) y)
    · filter_upwards [hglim] with y hy
      exact hy.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have heq (n : ℕ) : (∫ y, timeAverage sample f (n + 1 : ℕ) y ∂μ) = ∫ y, f y ∂μ :=
    integral_single_timeAverage μ S hS hpres a f hf hfb (n + 1 : ℕ) (by positivity)
  simp_rw [heq] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Selectors depending measurably on the starting point do not change the
integrated two-slot limit. There is one limit for every such selector sequence. -/
theorem exists_bilinear_selected_limit
    {ι Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2))
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (a : ι → ℝ) (i j : ι) (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ D) :
    ∃ l : ℝ, ∀ (L : ℕ → Y → ℝ≥0),
      (∀ n, Measurable (L n)) → (∀ n y, L n y ≠ 0) →
      (∀ᵐ y ∂μ, Tendsto (fun n => L n y) atTop atTop) →
      Tendsto (fun n => ∫ x, f (x i) * g (x j)
        ∂SelectedMeasures.selectedMeasure volume μ
          (SelectedMeasures.lengthWeight (L n)) (flowSample S a)) atTop (𝓝 l) := by
  let F : (ι → Y) → ℝ := fun x => f (x i) * g (x j)
  have hF : Measurable F :=
    (hf.comp (measurable_pi_apply i)).mul (hg.comp (measurable_pi_apply j))
  have hFb : ∀ x, |F x| ≤ C * D := fun x =>
    (abs_mul _ _).trans_le (mul_le_mul (hfb _) (hgb _) (abs_nonneg _) hC)
  have ht : ∀ᵐ y ∂μ, ∃ l : ℝ,
      Tendsto (fun A : ℝ≥0 => timeAverage (flowSample S a) F A y) atTop (𝓝 l) := by
    simpa only [timeAverage_eq_intervalIntegral, flowSample, F] using
      ae_bilinear_timeAverage_convergence μ S hS hzero hadd hpres
        (a i) (a j) f g hf hg hC hD hfb hgb
  obtain ⟨G, _, hG, _⟩ := exists_measurable_timeAverage_limit μ (flowSample S a)
    (measurable_flowSample S hS a) F hF (mul_nonneg hC hD) hFb ht
  refine ⟨∫ y, G y ∂μ, ?_⟩
  intro L hLm hLp hLinf
  exact tendsto_integral_lengthSelectedMeasure_of_timeAverage μ L hLm hLp hLinf
    (flowSample S a) (measurable_flowSample S hS a) F hF
    (fun x => by simpa only [Real.norm_eq_abs] using hFb x) G hG

/-- The concrete selected law of flow slots, now with its one-slot input
proved from the imported discrete theorem rather than supplied as a premise. -/
theorem exists_flow_selected_law
    {ι Y : Type*} [Fintype ι] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2))
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ) (a : ι → ℝ)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n))
    (M : ℕ → ℝ) (hM : ∀ n, 0 < M n) (hMinf : Tendsto M atTop atTop)
    (hML : ∀ n y, M n ≤ (L n y : ℝ)) :
    ∃ (φ : ℕ → ℕ) (νlim : ProbabilityMeasure (ι → Y)), StrictMono φ ∧
      (∀ i, (νlim : Measure (ι → Y)).map (fun x => x i) = μ) ∧
      (∀ s, MeasurePreserving (SelectedLaw.coordinateAction (fun i => S (a i * s)))
        (νlim : Measure (ι → Y)) (νlim : Measure (ι → Y))) ∧
      ∀ (f : ι → Y → ℝ), (∀ i, Measurable (f i)) →
        (∀ i, ∃ C : ℝ, ∀ y, |f i y| ≤ C) →
        Tendsto (fun n => ∫ x, SelectedLaw.slotProduct f x
          ∂SelectedMeasures.selectedMeasure volume μ
            (SelectedMeasures.lengthWeight (L (φ n))) (flowSample S a)) atTop
          (𝓝 (∫ x, SelectedLaw.slotProduct f x ∂(νlim : Measure (ι → Y)))) := by
  apply exists_flow_invariant_lengthSelected_law μ L hLm M hM hMinf hML
    (flowSample S a) (measurable_flowSample S hS a) (fun _ => ⟨μ, inferInstance⟩)
      ?_ (fun s i => S (a i * s)) (fun s i => (hpres _).measurable) ?_
  · intro i f hf hfb
    obtain ⟨C, hC⟩ := hfb
    obtain ⟨g, _, hg, _, hgi⟩ := exists_single_timeAverage_limit_integral μ S hS hzero hadd hpres
      (a i) f hf (le_max_right C 0) (fun y => (hC y).trans (le_max_left C 0))
    refine ⟨g, ?_, hgi⟩
    simpa only [timeAverage, flowSample] using hg
  · intro s t y
    funext i
    simp only [flowSample, SelectedLaw.coordinateAction, ← hadd]
    congr 1
    ring

end LinearPointwiseFull.FlowAverages

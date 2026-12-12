module

public import LinearPointwiseFull.FlowMean
public import Mathlib.Dynamics.Ergodic.Function

@[expose] public section

/-!
# The power bound used in cross-slot pair domination

For a nonnegative observable, the average along every `k`th iterate is bounded
by `k` times the average along all iterates. Ergodicity therefore gives the
invariant conditional-expectation bound without a separate cyclic-component
decomposition input.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace LinearPointwiseFull.PowerDensity

open FlowAverages FlowMean

theorem ae_birkhoffAverage_tendsto_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hT : Ergodic T μ)
    (f : X → ℝ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ x, |f x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let G : X → ℝ := μ[f | invariantSigma T μ]
  have hlim := ae_birkhoffAverage_tendsto_condExp μ T hT.toMeasurePreserving f hf hC hfb
  have hbounded : Bornology.IsBounded (Set.range f) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, fun z hz => by
      obtain ⟨x, rfl⟩ := hz
      simpa only [Real.norm_eq_abs] using hfb x⟩
  have hinv : G ∘ T =ᵐ[μ] G := by
    filter_upwards [hlim, hT.toMeasurePreserving.quasiMeasurePreserving.ae hlim] with x hx hTx
    apply sub_eq_zero.mp
    exact tendsto_nhds_unique (hTx.sub hx)
      (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hbounded T x)
  have hGm : AEStronglyMeasurable G μ :=
    (stronglyMeasurable_condExp.mono (invariantSigma_le T μ)).aestronglyMeasurable
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hGm hinv
  have hci : c = ∫ x, f x ∂μ := by
    have heq : (∫ x, G x ∂μ) = c := by
      rw [integral_congr_ae hc]
      change (∫ _x : X, c ∂μ) = c
      simp
    rw [← heq]
    exact integral_condExp (μ := μ) (f := f) (invariantSigma_le T μ)
  filter_upwards [hlim, hc] with x hx hcx
  simpa only [G, hcx, Function.const_apply, hci] using hx

/-- The finite positive-power comparison. No ergodicity is used here. -/
theorem birkhoffAverage_iterate_le
    {X : Type*} (T : X → X) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x)
    (k : ℕ) (hk : 0 < k) (n : ℕ) (x : X) :
    birkhoffAverage ℝ (T^[k]) g n x ≤ (k : ℝ) * birkhoffAverage ℝ T g (k * n) x := by
  classical
  by_cases hn : n = 0
  · simp [hn, birkhoffAverage]
  have hsub : (Finset.range n).image (fun j => k * j) ⊆ Finset.range (k * n) := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hr) hk)
  have hsum : (∑ j ∈ Finset.range n, g ((T^[k])^[j] x)) ≤
      ∑ j ∈ Finset.range (k * n), g (T^[j] x) := by
    have hi := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hg (T^[j] x))
    rw [Finset.sum_image (fun r _ s _ hrs => Nat.eq_of_mul_eq_mul_left hk hrs)] at hi
    simpa only [Function.iterate_mul] using hi
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range (k * n), g (T^[j] x) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by push_cast; field_simp

theorem condExp_iterate_le_mul_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hT : Ergodic T μ)
    (g : X → ℝ) (hg : Measurable g) {D : ℝ} (hD : 0 ≤ D)
    (hgb : ∀ x, |g x| ≤ D) (hgn : ∀ x, 0 ≤ g x) (k : ℕ) (hk : 0 < k) :
    ∀ᵐ x ∂μ, (μ[g | invariantSigma (T^[k]) μ]) x ≤ (k : ℝ) * ∫ z, g z ∂μ := by
  have hpow := ae_birkhoffAverage_tendsto_condExp μ (T^[k])
    (hT.toMeasurePreserving.iterate k) g hg hD hgb
  have hbase := ae_birkhoffAverage_tendsto_integral μ T hT g hg hD hgb
  have hn : Tendsto (fun n : ℕ => k * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  filter_upwards [hpow, hbase] with x hxpow hxbase
  exact le_of_tendsto_of_tendsto hxpow ((hxbase.comp hn).const_mul (k : ℝ))
    (Filter.Eventually.of_forall (fun n => birkhoffAverage_iterate_le T g hgn k hk n x))

/-- The signed-power estimate in the manuscript, with the explicit constant
`|k|`, proved from ergodicity of `T` and of its inverse. -/
theorem condExp_integerIterate_le_natAbs_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : Ergodic T μ)
    (g : X → ℝ) (hg : Measurable g) {D : ℝ} (hD : 0 ≤ D)
    (hgb : ∀ x, |g x| ≤ D) (hgn : ∀ x, 0 ≤ g x) (k : ℤ) (hk : k ≠ 0) :
    ∀ᵐ x ∂μ, (μ[g | invariantSigma (integerIterate T k) μ]) x ≤
      (k.natAbs : ℝ) * ∫ z, g z ∂μ := by
  cases k with
  | ofNat n =>
      have hn : 0 < n := Nat.pos_of_ne_zero (by intro hn; apply hk; rw [hn]; rfl)
      simpa only [integerIterate, Int.natAbs] using
        condExp_iterate_le_mul_integral μ T hT g hg hD hgb hgn n hn
  | negSucc n =>
      simpa only [integerIterate, Int.natAbs_negSucc] using
        condExp_iterate_le_mul_integral μ T.symm hT.symm g hg hD hgb hgn (n + 1) (Nat.succ_pos _)

/-- The invariant projection commutes with an actual measure-preserving
factor map. This follows by comparing the same orbit averages. -/
theorem condExp_comp_factor
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (ν : Measure Y) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (R : Y → Y) (T : X → X) (hR : MeasurePreserving R ν ν) (hT : MeasurePreserving T μ μ)
    (p : Y → X) (hp : MeasurePreserving p ν μ) (hsem : Function.Semiconj p R T)
    (g : X → ℝ) (hg : Measurable g) {D : ℝ} (hD : 0 ≤ D) (hgb : ∀ x, |g x| ≤ D) :
    ν[g ∘ p | invariantSigma R ν] =ᵐ[ν] (μ[g | invariantSigma T μ]) ∘ p := by
  have hlimY := ae_birkhoffAverage_tendsto_condExp ν R hR (g ∘ p) (hg.comp hp.measurable)
    hD (fun y => hgb _)
  have hlimX := ae_birkhoffAverage_tendsto_condExp μ T hT g hg hD hgb
  filter_upwards [hlimY, hp.quasiMeasurePreserving.ae hlimX] with y hy hx
  have heq (n : ℕ) : birkhoffAverage ℝ R (g ∘ p) n y = birkhoffAverage ℝ T g n (p y) := by
    simp only [birkhoffAverage, birkhoffSum, Function.comp_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg g ((hsem.iterate_right k) y)
  simp_rw [heq] at hy
  exact tendsto_nhds_unique hy hx

end LinearPointwiseFull.PowerDensity

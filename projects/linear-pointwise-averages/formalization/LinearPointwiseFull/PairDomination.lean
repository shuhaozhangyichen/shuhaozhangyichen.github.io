module

public import LinearPointwiseFull.PowerDensity
public import LinearPointwiseFull.RectangleDomination

@[expose] public section

/-!
# Cross-slot domination of the actual selected law

The bound uses the signed-power conditional-expectation estimate, the actual
factor maps of the flow, and the two-slot phase formula. The conclusion is a
measure inequality on the full product sigma-algebra.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace LinearPointwiseFull.PairDomination

open FlowAverages FlowMean SelectedLaw SelectedMarginals SelectedBoundary SelectedMeasures
  PowerDensity RectangleDomination

theorem condExp_factor_integerIterate_le
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (ν : Measure Y) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (R : Y → Y) (hR : MeasurePreserving R ν ν)
    (T : X ≃ᵐ X) (hT : Ergodic T μ)
    (p : Y → X) (hp : MeasurePreserving p ν μ)
    (k : ℤ) (hk : k ≠ 0) (hsem : Function.Semiconj p R (integerIterate T k))
    (g : X → ℝ) (hg : Measurable g) {D : ℝ} (hD : 0 ≤ D)
    (hgb : ∀ x, |g x| ≤ D) (hgn : ∀ x, 0 ≤ g x) :
    ∀ᵐ y ∂ν, (ν[g ∘ p | invariantSigma R ν]) y ≤
      (k.natAbs : ℝ) * ∫ x, g x ∂μ := by
  have hfactor := condExp_comp_factor ν μ R (integerIterate T k) hR
    (measurePreserving_integerIterate T hT.toMeasurePreserving k) p hp hsem g hg hD hgb
  have hbound := hp.quasiMeasurePreserving.ae
    (condExp_integerIterate_le_natAbs_integral μ T hT g hg hD hgb hgn k hk)
  filter_upwards [hfactor, hbound] with y hfy hby
  simpa only [hfy, Function.comp_apply] using hby

/-- Conditional expectation onto the invariant sigma-algebra commutes with
any commuting probability-preserving map. -/
theorem condExp_comp_of_commute
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (R Q : Y → Y) (hR : MeasurePreserving R μ μ) (hQ : MeasurePreserving Q μ μ)
    (hRQ : Function.Commute Q R)
    (g : Y → ℝ) (hg : Measurable g) {D : ℝ} (hD : 0 ≤ D) (hgb : ∀ y, |g y| ≤ D) :
    μ[g ∘ Q | invariantSigma R μ] =ᵐ[μ] (μ[g | invariantSigma R μ]) ∘ Q :=
  condExp_comp_factor μ μ R R hR hR Q hQ hRQ g hg hD hgb

/-- The pointwise phase bound, before integration in the phase variable. -/
theorem phaseMean_le_of_condExp_le
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y)
    (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) μ μ)
    (a b : ℝ) (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    {C D K : ℝ} (hD : 0 ≤ D)
    (hfb : ∀ y, |f y| ≤ C) (hgb : ∀ y, |g y| ≤ D)
    (hfn : ∀ y, 0 ≤ f y) (hgn : ∀ y, 0 ≤ g y)
    (hbound : ∀ᵐ y ∂μ, (μ[g | invariantSigma (S (b - a)) μ]) y ≤ K)
    (s : ℝ) : phaseMean μ S a b f g s ≤ K * ∫ y, f y ∂μ := by
  have hcomm : Function.Commute (S (b * s)) (S (b - a)) := by
    intro y
    simp only [← hadd, add_comm]
  have hce := condExp_comp_of_commute μ (S (b - a)) (S (b * s))
    (hpres _) (hpres _) hcomm g hg hD hgb
  have hceBound : ∀ᵐ y ∂μ,
      (μ[(fun z => g (S (b * s) z)) | invariantSigma (S (b - a)) μ]) y ≤ K := by
    filter_upwards [hce, (hpres (b * s)).quasiMeasurePreserving.ae hbound] with y hcy hby
    change (μ[(fun z => g (S (b * s) z)) | invariantSigma (S (b - a)) μ]) y =
      (μ[g | invariantSigma (S (b - a)) μ]) (S (b * s) y) at hcy
    rw [hcy]
    exact hby
  have hceNonneg : ∀ᵐ y ∂μ, 0 ≤
      (μ[(fun z => g (S (b * s) z)) | invariantSigma (S (b - a)) μ]) y :=
    condExp_nonneg (Filter.Eventually.of_forall (fun y => hgn _))
  have hfi : Integrable (fun y => f (S (a * s) y)) μ :=
    Integrable.of_bound (hf.comp (hpres _).measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using hfb _))
  have hi := integral_mono_of_nonneg (μ := μ)
    (f := fun y => f (S (a * s) y) *
      (μ[(fun z => g (S (b * s) z)) | invariantSigma (S (b - a)) μ]) y)
    (g := fun y => f (S (a * s) y) * K)
    (by filter_upwards [hceNonneg] with y hy; exact mul_nonneg (hfn _) hy)
    (hfi.mul_const K)
    (by filter_upwards [hceBound] with y hy; exact mul_le_mul_of_nonneg_left hy (hfn _))
  change phaseMean μ S a b f g s ≤ _ at hi
  have hfint : (∫ y, f (S (a * s) y) ∂μ) = ∫ y, f y ∂μ := by
    rw [← integral_map (hpres _).measurable.aemeasurable hf.aestronglyMeasurable,
      (hpres _).map_eq]
  rw [integral_mul_const, hfint, mul_comm] at hi
  exact hi

theorem phaseMean_nonneg
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (S : ℝ → Y → Y) (a b : ℝ) (f g : Y → ℝ)
    (hfn : ∀ y, 0 ≤ f y) (hgn : ∀ y, 0 ≤ g y) (s : ℝ) :
    0 ≤ phaseMean μ S a b f g s := by
  apply integral_nonneg_of_ae
  filter_upwards [condExp_nonneg (μ := μ) (m := invariantSigma (S (b - a)) μ)
    (Filter.Eventually.of_forall (fun y => hgn (S (b * s) y)))] with y hy
  exact mul_nonneg (hfn _) hy

/-- A selected-law pair test is controlled by a genuine signed-power factor
of the difference transformation. The selectors are arbitrary measurable
lengths diverging almost everywhere. -/
theorem integral_selectedLaw_pair_le_power
    {ι Y X : Type*} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace X]
    (ν : Measure Y) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2))
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) ν ν)
    (T : X ≃ᵐ X) (hT : Ergodic T μ)
    (p q : Y → X) (hp : MeasurePreserving p ν μ) (hq : MeasurePreserving q ν μ)
    (a : ι → ℝ) (i j : ι) (h : ℝ≥0) (hh : 0 < h)
    (k : ℤ) (hk : k ≠ 0)
    (hsem : Function.Semiconj q (S ((h : ℝ) * (a j - a i))) (integerIterate T k))
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfb : ∀ x, |f x| ≤ C) (hgb : ∀ x, |g x| ≤ D)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂ν, Tendsto (fun n => L n y) atTop atTop)
    (ρ : Measure (ι → Y))
    (hslot : ∀ F : ι → Y → ℝ, (∀ l, Measurable (F l)) →
      (∀ l y, ‖F l y‖ ≤ 1) →
      Tendsto (fun n => ∫ x, slotProduct F x
        ∂selectedMeasure volume ν (lengthWeight (L n)) (flowSample S a)) atTop
        (𝓝 (∫ x, slotProduct F x ∂ρ))) :
    (∫ x, f (p (x i)) * g (q (x j)) ∂ρ) ≤
      (k.natAbs : ℝ) * (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  have hbound := condExp_factor_integerIterate_le ν μ
    (S ((h : ℝ) * (a j - a i))) (hpres _) T hT q hq k hk hsem g hg hD hgb hgn
  have hEq := integral_selectedLaw_pair_eq_phaseMean ν S hS hzero hadd hpres a i j
    (f ∘ p) (g ∘ q) (hf.comp hp.measurable) (hg.comp hq.measurable)
    hC hD (fun y => hfb _) (fun y => hgb _) L hLm hLp hLinf ρ hslot h hh
  change (∫ x, f (p (x i)) * g (q (x j)) ∂ρ) = _ at hEq
  rw [hEq]
  have hpint : (∫ y, (f ∘ p) y ∂ν) = ∫ x, f x ∂μ := by
    change (∫ y, f (p y) ∂ν) = _
    rw [← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable, hp.map_eq]
  have hle (s : ℝ) : phaseMean ν (fun t => S ((h : ℝ) * t)) (a i) (a j)
      (f ∘ p) (g ∘ q) s ≤ (k.natAbs : ℝ) * (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
    have hb := phaseMean_le_of_condExp_le ν (fun t => S ((h : ℝ) * t))
      (by intro s t y; simp only [mul_add, hadd]) (fun t => hpres _) (a i) (a j)
      (f ∘ p) (g ∘ q) (hf.comp hp.measurable) (hg.comp hq.measurable)
      hD (fun y => hfb _) (fun y => hgb _) (fun y => hfn _) (fun y => hgn _)
      hbound s
    rw [hpint] at hb
    convert hb using 1 <;> ring
  have hnonneg (s : ℝ) : 0 ≤ phaseMean ν (fun t => S ((h : ℝ) * t)) (a i) (a j)
      (f ∘ p) (g ∘ q) s :=
    phaseMean_nonneg ν _ _ _ _ _ (fun y => hfn _) (fun y => hgn _) s
  have hm := integral_mono_of_nonneg
    (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    (Filter.Eventually.of_forall hnonneg)
    (integrable_const ((k.natAbs : ℝ) * (∫ x, f x ∂μ) * ∫ x, g x ∂μ))
    (Filter.Eventually.of_forall hle)
  simpa using hm


/-- Rectangle tests with nonnegative unit-bounded functions imply the full
product-measure domination of an actual joint pushforward. -/
theorem map_pair_le_smul_prod_of_integral
    {W X : Type*} [MeasurableSpace W] [MeasurableSpace X]
    (ρ : Measure W) (μ : Measure X) [IsFiniteMeasure ρ] [IsProbabilityMeasure μ]
    (p q : W → X) (hp : Measurable p) (hq : Measurable q) (c : ℕ)
    (hbound : ∀ (f g : X → ℝ), Measurable f → Measurable g →
      (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      (∫ w, f (p w) * g (q w) ∂ρ) ≤ (c : ℝ) * (∫ x, f x ∂μ) * ∫ x, g x ∂μ) :
    ρ.map (fun w => (p w, q w)) ≤ (c : ℝ≥0∞) • μ.prod μ := by
  classical
  have hpair : Measurable (fun w => (p w, q w)) := hp.prodMk hq
  let : IsFiniteMeasure ((c : ℝ≥0∞) • μ.prod μ) := ⟨by simp⟩
  apply measure_le_of_rectangles
  intro s hs t ht
  have hfb : ∀ x, |s.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
  have hgb : ∀ x, |t.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ t <;> simp [Set.indicator, hx]
  have hfn : ∀ x, 0 ≤ s.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
  have hgn : ∀ x, 0 ≤ t.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ t <;> simp [Set.indicator, hx]
  have h := hbound (s.indicator (fun _ => (1 : ℝ))) (t.indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator hs) (measurable_const.indicator ht) hfb hgb hfn hgn
  have hfun : (fun w => s.indicator (fun _ => (1 : ℝ)) (p w) *
      t.indicator (fun _ => (1 : ℝ)) (q w)) =
      ((fun w => (p w, q w)) ⁻¹' (s ×ˢ t)).indicator (fun _ => (1 : ℝ)) := by
    funext w
    by_cases hps : p w ∈ s <;> by_cases hqt : q w ∈ t <;>
      simp [Set.indicator, Set.mem_prod, hps, hqt]
  rw [hfun] at h
  change (∫ w, ((fun w => (p w, q w)) ⁻¹' (s ×ˢ t)).indicator (1 : W → ℝ) w ∂ρ) ≤
    (c : ℝ) * (∫ x, s.indicator (1 : X → ℝ) x ∂μ) *
      (∫ x, t.indicator (1 : X → ℝ) x ∂μ) at h
  rw [integral_indicator_one ((hs.prod ht).preimage hpair),
    integral_indicator_one hs, integral_indicator_one ht] at h
  have hreal : ((ρ.map (fun w => (p w, q w))) (s ×ˢ t)).toReal ≤
      (((c : ℝ≥0∞) • μ.prod μ) (s ×ˢ t)).toReal := by
    simpa only [Measure.map_apply hpair (hs.prod ht), Measure.smul_apply, smul_eq_mul,
      Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def, mul_assoc] using h
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- The cross-slot joint law is dominated on the entire product sigma-algebra.
The finite constant is the absolute value of the signed power in the actual
factor relation for the difference transformation. -/
theorem selectedLaw_pair_le_power_smul_prod
    {ι Y X : Type*} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace X]
    (ν : Measure Y) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (S : ℝ → Y → Y) (hS : Measurable (fun ty : ℝ × Y => S ty.1 ty.2))
    (hzero : ∀ y, S 0 y = y) (hadd : ∀ s t y, S (s + t) y = S s (S t y))
    (hpres : ∀ t, MeasurePreserving (S t) ν ν)
    (T : X ≃ᵐ X) (hT : Ergodic T μ)
    (p q : Y → X) (hp : MeasurePreserving p ν μ) (hq : MeasurePreserving q ν μ)
    (a : ι → ℝ) (i j : ι) (h : ℝ≥0) (hh : 0 < h)
    (k : ℤ) (hk : k ≠ 0)
    (hsem : Function.Semiconj q (S ((h : ℝ) * (a j - a i))) (integerIterate T k))
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂ν, Tendsto (fun n => L n y) atTop atTop)
    (ρ : Measure (ι → Y)) [IsFiniteMeasure ρ]
    (hslot : ∀ F : ι → Y → ℝ, (∀ l, Measurable (F l)) →
      (∀ l y, ‖F l y‖ ≤ 1) →
      Tendsto (fun n => ∫ x, slotProduct F x
        ∂selectedMeasure volume ν (lengthWeight (L n)) (flowSample S a)) atTop
        (𝓝 (∫ x, slotProduct F x ∂ρ))) :
    ρ.map (fun x => (p (x i), q (x j))) ≤ (k.natAbs : ℝ≥0∞) • μ.prod μ := by
  apply map_pair_le_smul_prod_of_integral ρ μ (fun x => p (x i)) (fun x => q (x j))
    (hp.measurable.comp (measurable_pi_apply i)) (hq.measurable.comp (measurable_pi_apply j))
  intro f g hf hg hfb hgb hfn hgn
  exact integral_selectedLaw_pair_le_power ν μ S hS hzero hadd hpres T hT p q hp hq a i j h hh
    k hk hsem f g hf hg zero_le_one zero_le_one hfb hgb hfn hgn L hLm hLp hLinf ρ hslot

end LinearPointwiseFull.PairDomination

module
public import LinearPointwiseFull.PairDomination
public import LinearPointwiseFull.AEFactorDynamics
@[expose] public section

/-! The cross-slot density estimate with the almost-everywhere factor
relation actually allowed in the manuscript. -/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators
namespace LinearPointwiseFull.AEPairDomination
open FlowAverages FlowMean SelectedLaw SelectedMarginals SelectedBoundary SelectedMeasures
  PairDomination AEFactorDynamics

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
    (hsem : (q ∘ S ((h : ℝ) * (a j - a i))) =ᵐ[ν] (integerIterate T k ∘ q))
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
  have hbound := condExp_factor_integerIterate_le_ae ν μ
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
    (hsem : (q ∘ S ((h : ℝ) * (a j - a i))) =ᵐ[ν] (integerIterate T k ∘ q))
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


end LinearPointwiseFull.AEPairDomination

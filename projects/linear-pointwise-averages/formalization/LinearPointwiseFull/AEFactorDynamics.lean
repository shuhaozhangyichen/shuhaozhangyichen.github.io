module

public import LinearPointwiseFull.PowerDensity
public import LinearPointwiseFull.SelectedExtension

@[expose] public section

/-!
# Almost-everywhere factor equations and orbit averages

The manuscript permits each fixed-time factor equation modulo null sets.
Countable iteration yields one common conull set for all discrete times;
comparison of the actual Birkhoff averages then identifies conditional means.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace LinearPointwiseFull.AEFactorDynamics

open FlowMean PowerDensity ConditionalJoinings SelectedExtension

theorem ae_semiconj_iterate
    {Y X : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (R : Y → Y) (hR : MeasurePreserving R ν ν) (T : X → X) (p : Y → X)
    (hsem : (p ∘ R) =ᵐ[ν] (T ∘ p)) (n : ℕ) :
    (p ∘ R^[n]) =ᵐ[ν] (T^[n] ∘ p) := by
  induction n with
  | zero => exact Filter.Eventually.of_forall (fun _ => rfl)
  | succ n ih =>
      filter_upwards [hR.quasiMeasurePreserving.ae ih, hsem] with y hy hsy
      change p (R^[n] (R y)) = T^[n] (p (R y)) at hy
      change p (R y) = T (p y) at hsy
      simpa only [Function.comp_apply, Function.iterate_succ_apply, hsy] using hy

/-- Conditional expectation commutes with a probability-preserving factor
whose intertwining equation holds almost everywhere. -/
theorem condExp_comp_factor_ae
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (ν : Measure Y) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (R : Y → Y) (T : X → X) (hR : MeasurePreserving R ν ν) (hT : MeasurePreserving T μ μ)
    (p : Y → X) (hp : MeasurePreserving p ν μ)
    (hsem : (p ∘ R) =ᵐ[ν] (T ∘ p))
    (g : X → ℝ) (hg : Measurable g) {D : ℝ} (hD : 0 ≤ D) (hgb : ∀ x, |g x| ≤ D) :
    ν[g ∘ p | invariantSigma R ν] =ᵐ[ν] (μ[g | invariantSigma T μ]) ∘ p := by
  have hlimY := ae_birkhoffAverage_tendsto_condExp ν R hR (g ∘ p) (hg.comp hp.measurable)
    hD (fun y => hgb _)
  have hlimX := ae_birkhoffAverage_tendsto_condExp μ T hT g hg hD hgb
  have horbit : ∀ᵐ y ∂ν, ∀ n : ℕ, p (R^[n] y) = T^[n] (p y) :=
    ae_all_iff.mpr (fun n => ae_semiconj_iterate ν R hR T p hsem n)
  filter_upwards [hlimY, hp.quasiMeasurePreserving.ae hlimX, horbit] with y hy hx horbity
  have heq (n : ℕ) : birkhoffAverage ℝ R (g ∘ p) n y = birkhoffAverage ℝ T g n (p y) := by
    simp only [birkhoffAverage, birkhoffSum, Function.comp_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [horbity k]
  simp_rw [heq] at hy
  exact tendsto_nhds_unique hy hx

theorem condExp_factor_integerIterate_le_ae
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (ν : Measure Y) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (R : Y → Y) (hR : MeasurePreserving R ν ν)
    (T : X ≃ᵐ X) (hT : Ergodic T μ)
    (p : Y → X) (hp : MeasurePreserving p ν μ)
    (k : ℤ) (hk : k ≠ 0) (hsem : (p ∘ R) =ᵐ[ν] (integerIterate T k ∘ p))
    (g : X → ℝ) (hg : Measurable g) {D : ℝ} (hD : 0 ≤ D)
    (hgb : ∀ x, |g x| ≤ D) (hgn : ∀ x, 0 ≤ g x) :
    ∀ᵐ y ∂ν, (ν[g ∘ p | invariantSigma R ν]) y ≤
      (k.natAbs : ℝ) * ∫ x, g x ∂μ := by
  have hfactor := condExp_comp_factor_ae ν μ R (integerIterate T k) hR
    (measurePreserving_integerIterate T hT.toMeasurePreserving k) p hp hsem g hg hD hgb
  have hbound := hp.quasiMeasurePreserving.ae
    (condExp_integerIterate_le_natAbs_integral μ T hT g hg hD hgb hgn k hk)
  filter_upwards [hfactor, hbound] with y hfy hby
  simpa only [hfy, Function.comp_apply] using hby

/-- Fibre integration respects one original almost-everywhere equality. -/
theorem factorAverage_congr_ae
    {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B]
    [StandardBorelSpace Y] [Nonempty Y]
    (ν : Measure Y) [IsFiniteMeasure ν] (P : Y → B) (hP : Measurable P)
    {f g : Y → ℝ} (hfg : f =ᵐ[ν] g) :
    factorAverage ν P f =ᵐ[ν.map P] factorAverage ν P g := by
  have hcomp : ∀ᵐ y ∂conditionalLaw ν P ∘ₘ ν.map P, f y = g y := by
    rwa [conditionalLaw_comp ν P hP]
  filter_upwards [Measure.ae_ae_of_ae_comp hcomp] with b hb
  exact integral_congr_ae hb

end LinearPointwiseFull.AEFactorDynamics

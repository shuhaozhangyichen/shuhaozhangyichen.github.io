module

public import LinearPointwiseFull.InvariantDescentDensity
public import LinearPointwiseFull.ProductInvariantVanishing

/-!
# Conditional correlation decay implies relative-square invariant descent

The mixing input is decay of the actual conditional correlation energies.
The relative square and every conditional expectation below are constructed
from the original measure and factor map.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace LinearPointwiseFull.RelativeWeakMixingDescent

open ConditionalJoinings ConditionalBessel ConditionalCorrelation SelectedExtension
  FlowMean ProductInvariantVanishing RelativeInvariantDescent InvariantDescentDensity

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

/-- Relative mixing at the signed step `a`, expressed solely through actual
conditional correlation energies of centered bounded functions. -/
def HasRelativeCorrelationDecay (μ : Measure X) [IsFiniteMeasure μ]
    (π : X → Z) (T : X ≃ᵐ X) (a : ℤ) : Prop :=
  ∀ f : X → ℝ, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
    μ[f | (inferInstance : MeasurableSpace Z).comap π] =ᵐ[μ] 0 →
    Tendsto (fun H => (∑ n ∈ Finset.range H,
      correlationSquare μ π T f (a * (n + 1 : ℕ))) / (H : ℝ)) atTop (𝓝 0)

theorem relativeJoining_pair_conditional_product
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π) :
    ∀ᵐ z ∂(relativeJoining μ μ π π).map (fun xy : X × X => π xy.1),
      (conditionalLaw (relativeJoining μ μ π π) (fun xy : X × X => π xy.1) z).map
        (fun xy : X × X => ![xy.1, xy.2]) =
      Measure.pi (fun _ : Fin 2 => conditionalLaw μ π z) := by
  rw [relativeJoining_map_factor μ μ π π hπ]
  filter_upwards [relativeJoining_conditionalLaw μ μ π π hπ hπ rfl] with z hz
  rw [hz, relativeKernel_apply]
  exact (MeasurePreserving.symm MeasurableEquiv.finTwoArrow
    (measurePreserving_finTwoArrow (conditionalLaw μ π z))).map_eq

theorem condExp_pairTensor_eq_zero_of_coordinate_energy
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ)
    (hR : MeasurePreserving (Prod.map (integerIterate T a) (integerIterate T a))
      (relativeJoining μ μ π π) (relativeJoining μ μ π π))
    (f : Fin 2 → X → ℝ) (hf : ∀ i, Measurable (f i))
    (hfb : ∀ i x, ‖f i x‖ ≤ 1) (j : Fin 2)
    (hmix : Tendsto (fun H => (∑ n ∈ Finset.range H,
      correlationSquare μ π T (f j) (a * (n + 1 : ℕ))) / (H : ℝ)) atTop (𝓝 0)) :
    (relativeJoining μ μ π π)[fun xy => f 0 xy.1 * f 1 xy.2 |
      invariantSigma (Prod.map (integerIterate T a) (integerIterate T a))
        (relativeJoining μ μ π π)] =ᵐ[relativeJoining μ μ π π] 0 := by
  let ρ := relativeJoining μ μ π π
  let P : X × X → Z := fun xy => π xy.1
  let p : Fin 2 → X × X → X := ![Prod.fst, Prod.snd]
  letI : IsProbabilityMeasure ρ := relativeJoining_isProbabilityMeasure μ μ π π hπ
  have hp : ∀ i, Measurable (p i) := by
    intro i; fin_cases i <;> first | exact measurable_fst | exact measurable_snd
  have hb : ∀ _i : Fin 2, MeasurePreserving (id : Z → Z) (ρ.map P) (μ.map π) := by
    intro i
    constructor
    · exact measurable_id
    · rw [Measure.map_id]
      exact relativeJoining_map_factor μ μ π π hπ
  have hprod : ∀ᵐ z ∂ρ.map P,
      (conditionalLaw ρ P z).map (fun xy i => p i xy) =
        Measure.pi (fun _ : Fin 2 => conditionalLaw μ π z) := by
    have hcoords : (fun xy i => p i xy) = (fun xy : X × X => ![xy.1, xy.2]) := by
      funext xy i; fin_cases i <;> rfl
    rw [hcoords]
    exact relativeJoining_pair_conditional_product μ π hπ
  have hsem : ∀ i : Fin 2, Function.Semiconj (p i)
      (Prod.map (integerIterate T a) (integerIterate T a)) (integerIterate T a) := by
    intro i; fin_cases i <;> intro xy <;> rfl
  have h := condExp_tensor_eq_zero_of_coordinate_energy μ ρ π P
    (hπ.comp measurable_fst) p (fun _ => id) hp hb hprod _ hR T (fun _ => a)
      hsem f hf hfb j hmix
  have hfun : tensor p f = (fun xy : X × X => f 0 xy.1 * f 1 xy.2) := by
    funext xy
    simp only [tensor, Fin.prod_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hfun] at h
  exact h

theorem factorAverage_unit_interval
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z)
    (u : X → ℝ) (humeas : Measurable u) (hu : ∀ x, u x ∈ Icc (0 : ℝ) 1) (z : Z) :
    factorAverage μ π u z ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun x => (hu x).1), ?_⟩
  have hb : ∀ x, ‖u x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu x).1]
    exact (hu x).2
  exact (le_abs_self _).trans (norm_factorAverage_le μ π hb z)

theorem conditional_center_condExp_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (u : X → ℝ) (hum : Measurable u) (hub : ∀ x, ‖u x‖ ≤ 1) :
    μ[(u - fun x => factorAverage μ π u (π x)) |
      (inferInstance : MeasurableSpace Z).comap π] =ᵐ[μ] 0 := by
  let m : X → ℝ := fun x => factorAverage μ π u (π x)
  have hui : Integrable u μ := Integrable.of_bound hum.aestronglyMeasurable 1
    (Eventually.of_forall hub)
  have hmm : StronglyMeasurable[(inferInstance : MeasurableSpace Z).comap π] m :=
    (stronglyMeasurable_factorAverage μ π hum.stronglyMeasurable).comp_measurable
      (Measurable.of_comap_le le_rfl)
  have hmi : Integrable m μ := Integrable.of_bound
    (hmm.mono hπ.comap_le).aestronglyMeasurable 1
      (Eventually.of_forall (fun x => norm_factorAverage_le μ π hub (π x)))
  have hce := condExp_sub hui hmi ((inferInstance : MeasurableSpace Z).comap π)
  have hself := condExp_of_stronglyMeasurable hπ.comap_le hmm hmi
  filter_upwards [hce, factorAverage_condExp μ π hπ hui] with x hx hux
  change μ[u - m | _] x = 0
  rw [hx, Pi.sub_apply, hself, hux]
  exact sub_self _

set_option maxHeartbeats 800000 in
/-- The centered rectangle splits into two genuine tensors with a centered
original coordinate.  This proves its actual invariant projection vanishes. -/
theorem centered_rectangle_condExpL2_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ)
    (hR : MeasurePreserving (Prod.map (integerIterate T a) (integerIterate T a))
      (relativeJoining μ μ π π) (relativeJoining μ μ π π))
    (hmix : HasRelativeCorrelationDecay μ π T a)
    (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    let ρ := relativeJoining μ μ π π
    let v : Lp ℝ 2 ρ := indicatorConstLp 2 (hs.prod ht) (measure_ne_top ρ _) 1
    condExpL2 ℝ ℝ (μ := ρ)
      (invariantSigma_le (Prod.map (integerIterate T a) (integerIterate T a)) ρ)
      (v - (condExpL2 ℝ ℝ (μ := ρ) (hπ.comp measurable_fst).comap_le v : Lp ℝ 2 ρ)) = 0 := by
  classical
  let ρ := relativeJoining μ μ π π
  let R := Prod.map (integerIterate T a) (integerIterate T a)
  letI : IsProbabilityMeasure ρ := relativeJoining_isProbabilityMeasure μ μ π π hπ
  let u : X → ℝ := s.indicator (fun _ => 1)
  let w : X → ℝ := t.indicator (fun _ => 1)
  let m : X → ℝ := fun x => factorAverage μ π u (π x)
  let n : X → ℝ := fun x => factorAverage μ π w (π x)
  have hum : Measurable u := measurable_const.indicator hs
  have hwm : Measurable w := measurable_const.indicator ht
  have hu01 : ∀ x, u x ∈ Icc (0 : ℝ) 1 := by
    intro x; by_cases hx : x ∈ s <;> simp [u, hx]
  have hw01 : ∀ x, w x ∈ Icc (0 : ℝ) 1 := by
    intro x; by_cases hx : x ∈ t <;> simp [w, hx]
  have hub : ∀ x, ‖u x‖ ≤ 1 := fun x =>
    (norm_indicator_le_norm_self _ _).trans (by norm_num)
  have hwb : ∀ x, ‖w x‖ ≤ 1 := fun x =>
    (norm_indicator_le_norm_self _ _).trans (by norm_num)
  have hmm : Measurable m :=
    (stronglyMeasurable_factorAverage μ π hum.stronglyMeasurable).measurable.comp hπ
  have hnm : Measurable n :=
    (stronglyMeasurable_factorAverage μ π hwm.stronglyMeasurable).measurable.comp hπ
  have hm01 : ∀ x, m x ∈ Icc (0 : ℝ) 1 := fun x =>
    factorAverage_unit_interval μ π u hum hu01 (π x)
  have hn01 : ∀ x, n x ∈ Icc (0 : ℝ) 1 := fun x =>
    factorAverage_unit_interval μ π w hwm hw01 (π x)
  have hmb : ∀ x, ‖m x‖ ≤ 1 := fun x => norm_factorAverage_le μ π hub (π x)
  have hnb : ∀ x, ‖n x‖ ≤ 1 := fun x => norm_factorAverage_le μ π hwb (π x)
  have huc : ∀ x, ‖(u - m) x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, Pi.sub_apply]
    exact abs_le.mpr ⟨by linarith [(hu01 x).1, (hm01 x).2],
      by linarith [(hu01 x).2, (hm01 x).1]⟩
  have hwc : ∀ x, ‖(w - n) x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, Pi.sub_apply]
    exact abs_le.mpr ⟨by linarith [(hw01 x).1, (hn01 x).2],
      by linarith [(hw01 x).2, (hn01 x).1]⟩
  let F₁ : X × X → ℝ := fun xy => (u - m) xy.1 * w xy.2
  let F₂ : X × X → ℝ := fun xy => m xy.1 * (w - n) xy.2
  have hF₁ : ρ[F₁ | invariantSigma R ρ] =ᵐ[ρ] 0 := by
    have h := condExp_pairTensor_eq_zero_of_coordinate_energy μ π hπ T a hR
      ![u - m, w] (by intro i; fin_cases i; exact hum.sub hmm; exact hwm)
      (by intro i; fin_cases i; exact huc; exact hwb) 0
      (hmix (u - m) (hum.sub hmm) huc (conditional_center_condExp_zero μ π hπ u hum hub))
    exact h
  have hF₂ : ρ[F₂ | invariantSigma R ρ] =ᵐ[ρ] 0 := by
    have h := condExp_pairTensor_eq_zero_of_coordinate_energy μ π hπ T a hR
      ![m, w - n] (by intro i; fin_cases i; exact hmm; exact hwm.sub hnm)
      (by intro i; fin_cases i; exact hmb; exact hwc) 1
      (hmix (w - n) (hwm.sub hnm) hwc (conditional_center_condExp_zero μ π hπ w hwm hwb))
    exact h
  have hF₁i : Integrable F₁ ρ := Integrable.of_bound
    (((hum.sub hmm).comp measurable_fst).mul (hwm.comp measurable_snd)).aestronglyMeasurable 1
      (Eventually.of_forall (fun xy => by
        change ‖(u - m) xy.1 * w xy.2‖ ≤ 1
        rw [norm_mul]
        exact (mul_le_mul (huc _) (hwb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  have hF₂i : Integrable F₂ ρ := Integrable.of_bound
    ((hmm.comp measurable_fst).mul ((hwm.sub hnm).comp measurable_snd)).aestronglyMeasurable 1
      (Eventually.of_forall (fun xy => by
        change ‖m xy.1 * (w - n) xy.2‖ ≤ 1
        rw [norm_mul]
        exact (mul_le_mul (hmb _) (hwc _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  have hsum : ρ[F₁ + F₂ | invariantSigma R ρ] =ᵐ[ρ] 0 := by
    filter_upwards [condExp_add hF₁i hF₂i (invariantSigma R ρ), hF₁, hF₂] with xy hxy h₁ h₂
    simpa only [Pi.add_apply, Pi.zero_apply, h₁, h₂, add_zero] using hxy
  let v : Lp ℝ 2 ρ := indicatorConstLp 2 (hs.prod ht) (measure_ne_top ρ _) 1
  have hv : (v : X × X → ℝ) =ᵐ[ρ] fun xy => u xy.1 * w xy.2 := by
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := ρ)
      (hs := hs.prod ht) (hμs := measure_ne_top ρ _) (c := (1 : ℝ))] with xy hxy
    change v xy = _
    rw [hxy]
    by_cases hx : xy.1 ∈ s <;> by_cases hy : xy.2 ∈ t <;> simp [u, w, hx, hy]
  have hCB : (condExpL2 ℝ ℝ (hπ.comp measurable_fst).comap_le v : X × X → ℝ)
      =ᵐ[ρ] fun xy => m xy.1 * n xy.1 := by
    have hlp := (Lp.memLp v).condExpL2_ae_eq_condExp (𝕜 := ℝ) (hπ.comp measurable_fst).comap_le
    rw [Lp.toLp_coeFn] at hlp
    exact (hlp.trans (condExp_congr_ae hv)).trans
      (relativeJoining_condExp_mul_of_bound μ μ π π hπ hπ rfl
        hum.stronglyMeasurable hwm.stronglyMeasurable zero_le_one hub hwb)
  let G : Lp ℝ 2 ρ := v - (condExpL2 ℝ ℝ (hπ.comp measurable_fst).comap_le v : Lp ℝ 2 ρ)
  have hG : (G : X × X → ℝ) =ᵐ[ρ] F₁ + F₂ := by
    filter_upwards [Lp.coeFn_sub v (condExpL2 ℝ ℝ (hπ.comp measurable_fst).comap_le v),
      hv, hCB, relativeJoining_ae_same_fibre μ μ π π hπ hπ rfl] with xy hxy huv hcb hfibre
    change G xy = F₁ xy + F₂ xy
    change G xy = v xy - (condExpL2 ℝ ℝ (hπ.comp measurable_fst).comap_le v : Lp ℝ 2 ρ) xy at hxy
    rw [hxy, huv, hcb]
    have hnn : n xy.1 = n xy.2 := congrArg (factorAverage μ π w) hfibre
    dsimp only [F₁, F₂, Pi.sub_apply]
    rw [hnn]
    ring
  change condExpL2 ℝ ℝ (invariantSigma_le R ρ) G = 0
  apply Subtype.ext
  apply Lp.ext
  have hproj := (Lp.memLp G).condExpL2_ae_eq_condExp (𝕜 := ℝ) (invariantSigma_le R ρ)
  rw [Lp.toLp_coeFn] at hproj
  exact ((hproj.trans (condExp_congr_ae hG)).trans hsum).trans
    (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := ρ)).symm

theorem squareInvariantDescent_of_preserving_relativeSquare
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ)
    (hR : MeasurePreserving (Prod.map (integerIterate T a) (integerIterate T a))
      (relativeJoining μ μ π π) (relativeJoining μ μ π π))
    (hmix : HasRelativeCorrelationDecay μ π T a) :
    SquareInvariantDescent μ π (integerMeasurableEquiv T a) := by
  intro F hF hinv
  exact invariant_factor_of_centered_rectangle_condExp_zero
    (relativeJoining μ μ π π) (fun xy : X × X => π xy.1) (hπ.comp measurable_fst)
    (Prod.map (integerIterate T a) (integerIterate T a))
    (centered_rectangle_condExpL2_zero μ π hπ T a hR hmix) F hF
    (by
      filter_upwards [hinv] with xy hxy
      rcases xy with ⟨x, y⟩
      simpa only [coe_integerMeasurableEquiv, Function.comp_apply, Prod.map_apply] using hxy)

/-- The actual RWM energy condition implies invariant descent on the actual
relative square, including arbitrary unbounded measurable complex invariants. -/
theorem squareInvariantDescent_of_relativeCorrelationDecay
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S) (a : ℤ)
    (hmix : HasRelativeCorrelationDecay μ π T a) :
    SquareInvariantDescent μ π (integerMeasurableEquiv T a) := by
  have hTa : MeasurePreserving (integerMeasurableEquiv T a) μ μ := by
    simpa only [coe_integerMeasurableEquiv] using measurePreserving_integerIterate T hT a
  have hπa : ∀ᵐ x ∂μ, π (integerMeasurableEquiv T a x) =
      integerMeasurableEquiv S a (π x) := by
    simpa only [coe_integerMeasurableEquiv] using
      Eventually.of_forall (factor_semiconj_integer π T S hfactor a)
  exact squareInvariantDescent_of_preserving_relativeSquare μ π hπ T a
    (by
      simpa only [coe_integerMeasurableEquiv] using
        (relativeJoining_measurePreserving μ μ π π hπ hπ rfl
          (integerMeasurableEquiv T a) (integerMeasurableEquiv T a)
          (integerMeasurableEquiv S a) hTa hTa hπa hπa)) hmix

end LinearPointwiseFull.RelativeWeakMixingDescent

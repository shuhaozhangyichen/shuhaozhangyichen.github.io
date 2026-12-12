module

public import LinearPointwiseFull.DistalPointwise
public import LinearPointwiseFull.CenteredKernelInputs
public import LinearPointwiseFull.ErgodicReduction

@[expose] public section

/-!
# From the genuinely centered pointwise theorem to the full ergodic core

For the actual conditional law, each unit input is its conditional mean
plus twice its half residual. The proved ordered product identity gives
exactly one mixed average per slot; that slot is centered and all inputs
still have norm at most one. The resulting error tends to zero on one
conull set. The complete mean term converges by the registered distal
pointwise theorem. A positive scalar normalization then removes the unit
bound. The centered pointwise theorem is an explicit mathematical premise
here and is not registered as an external input.
-/

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal NNReal

namespace LinearPointwiseFull.CenteredPointwiseReduction

open SelectedExtension CenteredKernelInputs DistalModel

section FixedFactor

variable {X Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)

/-- The centered analytic statement for the actual factor and slope family.
Only one input is required to have zero conditional mean. -/
def CenteredUnitZero {d : ℕ} (a : Fin d → ℤ) : Prop :=
  ∀ (r : Fin d → X → ℝ), (∀ j, Measurable (r j)) →
    (∀ j x, ‖r j x‖ ≤ 1) →
    (∃ j, factorAverage μ π (r j) =ᵐ[μ.map π] 0) →
    ∀ᵐ x ∂μ, Tendsto (fun N => realMultipleAverage T a r N x) atTop (𝓝 (0 : ℝ))

/-- The actual average difference is a finite sum of averages having a
specified centered slot. This identity includes length zero. -/
theorem realMultipleAverage_sub_factorPart {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (N : ℕ) (x : X) :
    realMultipleAverage T a r N x -
      realMultipleAverage T a (fun j => factorPart μ π (r j)) N x =
      2 * ∑ i : Fin d, realMultipleAverage T a
        (mixedInput r (fun j => factorPart μ π (r j))
          (fun j => centeredHalf μ π (r j)) i) N x := by
  classical
  have hprod (n : ℕ) :
      (∏ j : Fin d, r j (integerIterate T (a j * (n + 1 : ℕ)) x)) -
        (∏ j : Fin d, factorPart μ π (r j)
          (integerIterate T (a j * (n + 1 : ℕ)) x)) =
      2 * ∑ i : Fin d, ∏ j : Fin d,
        mixedInput r (fun j => factorPart μ π (r j))
          (fun j => centeredHalf μ π (r j)) i j
          (integerIterate T (a j * (n + 1 : ℕ)) x) := by
    have h := prod_sub_prod_eq_twice_sum_mixed
      (fun j => r j (integerIterate T (a j * (n + 1 : ℕ)) x))
      (fun j => factorPart μ π (r j) (integerIterate T (a j * (n + 1 : ℕ)) x))
      (fun j => centeredHalf μ π (r j) (integerIterate T (a j * (n + 1 : ℕ)) x))
      (fun j => by dsimp [centeredHalf]; ring)
    simpa only [mixedScalar, mixedInput, ite_apply] using h
  unfold realMultipleAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [hprod]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  ring

variable [StandardBorelSpace Z] [Nonempty Z]

/-- Under the centered theorem, subtracting the genuine conditional means
changes the averages by a sequence tending to zero almost everywhere. -/
theorem tendsto_sub_factorPart_zero (hπ : Measurable π) {d : ℕ}
    (a : Fin d → ℤ) (hcenter : CenteredUnitZero μ π T a)
    (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j))
    (hrb : ∀ j x, ‖r j x‖ ≤ 1) :
    ∀ᵐ x ∂μ, Tendsto (fun N => realMultipleAverage T a r N x -
      realMultipleAverage T a (fun j => factorPart μ π (r j)) N x)
      atTop (𝓝 (0 : ℝ)) := by
  let m : Fin d → X → ℝ := fun j => factorPart μ π (r j)
  let c : Fin d → X → ℝ := fun j => centeredHalf μ π (r j)
  have hm (j) : Measurable (m j) := measurable_factorPart μ π hπ (r j) (hr j)
  have hc (j) : Measurable (c j) := measurable_centeredHalf μ π hπ (r j) (hr j)
  have hmb (j) (x) : ‖m j x‖ ≤ 1 := norm_factorPart_le_one μ π (r j) (hrb j) x
  have hcb (j) (x) : ‖c j x‖ ≤ 1 := norm_centeredHalf_le_one μ π (r j) (hrb j) x
  have hconv (i : Fin d) : ∀ᵐ x ∂μ,
      Tendsto (fun N => realMultipleAverage T a (mixedInput r m c i) N x)
        atTop (𝓝 (0 : ℝ)) := by
    apply hcenter (mixedInput r m c i)
      (measurable_mixedInput r m c hr hm hc i)
      (norm_mixedInput_le_one r m c hrb hmb hcb i)
    refine ⟨i, ?_⟩
    rw [mixedInput_self]
    exact factorAverage_centeredHalf_eq_zero μ π hπ (r i) (hr i) (hrb i)
  have hall := ae_all_iff.mpr hconv
  filter_upwards [hall] with x hx
  have hs := (tendsto_finsetSum Finset.univ (fun i _ => hx i)).const_mul (2 : ℝ)
  simpa only [realMultipleAverage_sub_factorPart, m, c, Finset.sum_const_zero,
    mul_zero] using hs

end FixedFactor

section DistalFactor

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)

/-- The full mean term is the pullback of the actual distal factor average. -/
theorem realConvergesAE_factorPart (hT : Ergodic T μ) (F : DistalFactor μ T)
    {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j))
    (hrb : ∀ j x, ‖r j x‖ ≤ 1) :
    RealConvergesAE μ T a (fun j => factorPart μ F.factor (r j)) := by
  apply (realConvergesAE_iff T a _).mpr
  exact DistalPointwise.convergesAE_factor_inputs μ T hT F hd a
    (fun j z => (factorAverage μ F.factor (r j) z : ℂ)) ha ha0 (fun j => by
      apply memLp_top_of_bound
        (Complex.continuous_ofReal.measurable.comp
          (stronglyMeasurable_factorAverage μ F.factor (hr j).stronglyMeasurable).measurable
            ).aestronglyMeasurable 1
      exact Eventually.of_forall fun z => by
        simpa only [Function.comp_apply, Complex.norm_real] using
          norm_factorAverage_le μ F.factor (hrb j) z)

/-- The genuine centered zero theorem and distal convergence imply
convergence for every unit-bounded real input family. -/
theorem realConvergesAE_unit_of_centered (hT : Ergodic T μ) (F : DistalFactor μ T)
    {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hcenter : CenteredUnitZero μ F.factor T a)
    (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j))
    (hrb : ∀ j x, ‖r j x‖ ≤ 1) : RealConvergesAE μ T a r := by
  have herror := tendsto_sub_factorPart_zero μ F.factor T F.measurable_factor a hcenter r hr hrb
  have hmean := realConvergesAE_factorPart μ T hT F hd a ha ha0 r hr hrb
  filter_upwards [herror, hmean] with x hx hm
  obtain ⟨L, hL⟩ := hm
  refine ⟨L, ?_⟩
  simpa only [sub_add_cancel, zero_add] using hx.add hL

/-- Multiplying every input by the same constant multiplies each finite
average by its d-th power, including the length-zero average. -/
theorem realMultipleAverage_const_mul {d : ℕ} (a : Fin d → ℤ)
    (r : Fin d → X → ℝ) (C : ℝ) (N : ℕ) (x : X) :
    realMultipleAverage T a (fun j x => C * r j x) N x =
      C ^ d * realMultipleAverage T a r N x := by
  simp only [realMultipleAverage, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
  ring

/-- Positive scalar normalization removes any finite uniform bound. -/
theorem realConvergesAE_bounded_of_centered (hT : Ergodic T μ) (F : DistalFactor μ T)
    {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hcenter : CenteredUnitZero μ F.factor T a)
    (r : Fin d → X → ℝ) (C : NNReal) (hr : ∀ j, Measurable (r j))
    (hrb : ∀ j x, ‖r j x‖ ≤ (C : ℝ)) : RealConvergesAE μ T a r := by
  let B : ℝ := (C : ℝ) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let q : Fin d → X → ℝ := fun j x => r j x / B
  have hq (j) : Measurable (q j) := (hr j).div_const B
  have hqb (j) (x) : ‖q j x‖ ≤ 1 := by
    change ‖r j x / B‖ ≤ 1
    rw [norm_div, Real.norm_of_nonneg hB.le]
    apply (div_le_iff₀ hB).mpr
    have h : ‖r j x‖ ≤ B := (hrb j x).trans (by dsimp [B]; linarith)
    simpa only [one_mul] using h
  have hconv := realConvergesAE_unit_of_centered μ T hT F hd a ha ha0 hcenter q hq hqb
  have heq : (fun j x => B * q j x) = r := by
    funext j x
    dsimp [q]
    field_simp
  filter_upwards [hconv] with x hx
  obtain ⟨L, hL⟩ := hx
  refine ⟨B ^ d * L, ?_⟩
  have h := hL.const_mul (B ^ d)
  simpa only [← realMultipleAverage_const_mul T a q B, heq] using h

/-- The classical structure theorem chooses the factor. The only remaining
analytic premise is the centered zero statement for its actual conditional
law; all unit bounds, means, and finite expansions are discharged here. -/
theorem ergodicDistinctBoundedRealPointwiseStatement_of_centered
    (hcenter : ∀ (ν : Measure X) [IsProbabilityMeasure ν] (R : X ≃ᵐ X),
      Ergodic R ν → ∀ (F : DistalFactor ν R) (d : ℕ) (a : Fin d → ℤ),
      0 < d → Function.Injective a → (∀ j, a j ≠ 0) →
        CenteredUnitZero ν F.factor R a) :
    ErgodicDistinctBoundedRealPointwiseStatement X := by
  intro ν hν R hR d a r C hd ha ha0 hr hrb
  letI : IsProbabilityMeasure ν := hν
  let F := DistalPointwise.factor ν R hR
  exact realConvergesAE_bounded_of_centered ν R hR F hd a ha ha0
    (hcenter ν R hR F d a hd ha ha0) r C hr hrb

end DistalFactor

/-- The already proved standardization, ergodic, real-input, and slope
reductions compose with the present centered reduction. The premise is
only the genuine unit-bounded centered zero theorem on standard Borel
ergodic systems. -/
theorem fullPointwiseStatement_of_standard_centered
    {X : Type*} [MeasurableSpace X]
    (hcenter : ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
      (ν : Measure Y) [IsProbabilityMeasure ν] (R : Y ≃ᵐ Y),
      Ergodic R ν → ∀ (F : DistalFactor ν R) (d : ℕ) (a : Fin d → ℤ),
      0 < d → Function.Injective a → (∀ j, a j ≠ 0) →
        CenteredUnitZero ν F.factor R a) : FullPointwiseStatement X := by
  apply fullPointwiseStatement_of_standard_ergodic_distinct_bounded_real
  intro Y _ _ ν hν R hR d a r C hd ha ha0 hr hrb
  letI : IsProbabilityMeasure ν := hν
  letI : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  let F := DistalPointwise.factor ν R hR
  exact realConvergesAE_bounded_of_centered ν R hR F hd a ha ha0
    (hcenter Y ν R hR F d a hd ha ha0) r C hr hrb

end LinearPointwiseFull.CenteredPointwiseReduction

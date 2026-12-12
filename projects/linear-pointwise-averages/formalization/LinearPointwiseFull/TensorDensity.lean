module

public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rectangle tests determine the full L² space of an actual joining

The measure is arbitrary: it need not be a product measure.  The proof
uses uniqueness of the vector measure with density on the generating
rectangle π-system.  This supplies the density step from invariant tensor
tests to invariant-function descent without postulating tensor density.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

namespace LinearPointwiseFull.TensorDensity

variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]

theorem ae_eq_zero_of_rectangle_integrals
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ρ : Measure (X × Y)) {f : X × Y → E} (hf : Integrable f ρ)
    (hrect : ∀ (s : Set X) (t : Set Y), MeasurableSet s → MeasurableSet t →
      (∫ xy in s ×ˢ t, f xy ∂ρ) = 0) :
    f =ᵐ[ρ] 0 := by
  have hmeasure : ρ.withDensityᵥ f = 0 := by
    apply VectorMeasure.ext_of_generateFrom _ _
      generateFrom_prod.symm isPiSystem_prod
    · rw [withDensityᵥ_apply hf MeasurableSet.univ, VectorMeasure.zero_apply]
      simpa only [univ_prod_univ] using hrect univ univ MeasurableSet.univ MeasurableSet.univ
    · rintro _ ⟨s, hs, t, ht, rfl⟩
      rw [withDensityᵥ_apply hf (hs.prod ht), VectorMeasure.zero_apply]
      exact hrect s t hs ht
  apply hf.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _)
  simpa only [withDensityᵥ_zero] using hmeasure

theorem lp_eq_zero_of_inner_rectangles
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (F : Lp ℝ 2 ρ)
    (hrect : ∀ (s : Set X) (t : Set Y) (hs : MeasurableSet s) (ht : MeasurableSet t),
      ⟪indicatorConstLp 2 (hs.prod ht) (measure_ne_top ρ _) (1 : ℝ), F⟫_ℝ = 0) :
    F = 0 := by
  have hz : (F : X × Y → ℝ) =ᵐ[ρ] 0 := by
    apply ae_eq_zero_of_rectangle_integrals ρ ((Lp.memLp F).integrable one_le_two)
    intro s t hs ht
    have h := hrect s t hs ht
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner] at h
    simpa only [real_inner_comm (1 : ℝ), real_inner_self_eq_norm_sq,
      RCLike.inner_apply, map_one, mul_one] using h
  exact Lp.ext (hz.trans (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := ρ)).symm)

/-- To prove that every invariant L² function lies in the base subspace,
it suffices to kill the invariant projection of each base-centered rectangle
indicator.  Both projections are the actual `condExpL2` operators. -/
theorem base_measurable_of_centered_rectangle_condExp_zero
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    (B I : MeasurableSpace (X × Y))
    (hB : B ≤ @Prod.instMeasurableSpace X Y mX mY)
    (hI : I ≤ @Prod.instMeasurableSpace X Y mX mY)
    (hrect : ∀ (s : Set X) (t : Set Y) (hs : MeasurableSet s) (ht : MeasurableSet t),
      let v : Lp ℝ 2 ρ := indicatorConstLp 2 (hs.prod ht) (measure_ne_top ρ _) 1
      condExpL2 ℝ ℝ (μ := ρ) hI
        (v - (condExpL2 ℝ ℝ (μ := ρ) hB v : Lp ℝ 2 ρ)) = 0)
    (F : Lp ℝ 2 ρ)
    (hFinv : (condExpL2 ℝ ℝ (μ := ρ) hI F : Lp ℝ 2 ρ) = F) :
    AEStronglyMeasurable[B] F ρ := by
  have hzero : F - (condExpL2 ℝ ℝ hB F : Lp ℝ 2 ρ) = 0 := by
    apply lp_eq_zero_of_inner_rectangles
    intro s t hs ht
    let v : Lp ℝ 2 ρ := indicatorConstLp 2 (hs.prod ht) (measure_ne_top ρ _) 1
    have hi := inner_condExpL2_left_eq_right (E := ℝ) (𝕜 := ℝ) hI
      (f := v - (condExpL2 ℝ ℝ hB v : Lp ℝ 2 ρ)) (g := F)
    rw [hrect s t hs ht, hFinv] at hi
    have hb := inner_condExpL2_left_eq_right (E := ℝ) (𝕜 := ℝ) hB (f := v) (g := F)
    change ⟪v, F - (condExpL2 ℝ ℝ hB F : Lp ℝ 2 ρ)⟫_ℝ = 0
    rw [inner_sub_right, ← hb, ← inner_sub_left]
    simpa using hi.symm
  have heq : F = (condExpL2 ℝ ℝ hB F : Lp ℝ 2 ρ) := sub_eq_zero.mp hzero
  rw [heq]
  exact aestronglyMeasurable_condExpL2 hB F

end LinearPointwiseFull.TensorDensity

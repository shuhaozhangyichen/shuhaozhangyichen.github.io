module

public import LinearPointwiseFull.AEFactorDynamics
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Finite centred expansion inside actual conditional measures

If every nonempty centred subproduct has zero conditional average, then a
product of original tests has the product of their actual means. The proof
uses the finite powerset expansion and the genuine conditional fibre law.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.ConditionalCenteredExpansion

open ConditionalJoinings SelectedExtension

variable {J Ω B : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace Ω]

/-- Integration of the exact powerset expansion. -/
theorem integral_prod_eq_of_centered_subproducts
    (ν : Measure Ω) [IsProbabilityMeasure ν] (s : Finset J) (m : J → ℝ)
    (H : J → Ω → ℝ) (hH : ∀ j, Measurable (H j)) (hHb : ∀ j x, ‖H j x‖ ≤ 1)
    (hzero : ∀ K : Finset J, K ⊆ s → K.Nonempty → (∫ x, ∏ j ∈ K, H j x ∂ν) = 0) :
    (∫ x, ∏ j ∈ s, (m j + 2 * H j x) ∂ν) = ∏ j ∈ s, m j := by
  let A : Finset J → ℝ := fun K => (2 : ℝ)^K.card * ∏ j ∈ s \ K, m j
  have hi (K : Finset J) : Integrable (fun x => ∏ j ∈ K, H j x) ν := by
    apply Integrable.of_bound (Finset.measurable_prod K (fun j _ => hH j)).aestronglyMeasurable 1
    apply ae_of_all
    intro x
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hHb j x)
  have hexp (x : Ω) : (∏ j ∈ s, (m j + 2 * H j x)) =
      ∑ K ∈ s.powerset, A K * ∏ j ∈ K, H j x := by
    calc
      _ = ∏ j ∈ s, (2 * H j x + m j) := by
        apply Finset.prod_congr rfl
        intro j hj
        ring
      _ = ∑ K ∈ s.powerset, (∏ j ∈ K, 2 * H j x) * ∏ j ∈ s \ K, m j :=
        Finset.prod_add _ _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        dsimp [A]
        ring
  simp_rw [hexp]
  rw [integral_finsetSum s.powerset (fun K _ => (hi K).const_mul (A K))]
  simp_rw [integral_const_mul]
  rw [Finset.sum_eq_single ∅]
  · simp [A]
  · intro K hK hKne
    rw [hzero K (Finset.mem_powerset.mp hK) (Finset.nonempty_iff_ne_empty.mpr hKne), mul_zero]
  · simp

/-- The conditional product formula follows from the proved zero averages of
centred subproducts. The mean functions are allowed to depend on the full
parameter value; no conditional-product measure is assumed. -/
theorem factorAverage_prod_eq_of_centered_subproducts
    [MeasurableSpace B] [StandardBorelSpace Ω] [Nonempty Ω]
    [StandardBorelSpace B] [Nonempty B]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Ω → B) (hP : Measurable P)
    (s : Finset J) (F H : J → Ω → ℝ) (M : J → B → ℝ)
    (hH : ∀ j, Measurable (H j)) (hHb : ∀ j x, ‖H j x‖ ≤ 1)
    (hdecomp : ∀ j, F j =ᵐ[ν] fun x => M j (P x) + 2 * H j x)
    (hzero : ∀ K : Finset J, K ⊆ s → K.Nonempty →
      factorAverage ν P (fun x => ∏ j ∈ K, H j x) =ᵐ[ν.map P] 0) :
    factorAverage ν P (fun x => ∏ j ∈ s, F j x) =ᵐ[ν.map P]
      fun b => ∏ j ∈ s, M j b := by
  have hdec : ∀ᵐ x ∂ν, ∀ j, F j x = M j (P x) + 2 * H j x := ae_all_iff.mpr hdecomp
  have hcomp : ∀ᵐ x ∂conditionalLaw ν P ∘ₘ ν.map P,
      ∀ j, F j x = M j (P x) + 2 * H j x := by
    rwa [conditionalLaw_comp ν P hP]
  have hdecb := Measure.ae_ae_of_ae_comp hcomp
  let Sub : Type _ := {K : Finset J // K ⊆ s ∧ K.Nonempty}
  have hall : ∀ᵐ b ∂ν.map P, ∀ K : Sub,
      factorAverage ν P (fun x => ∏ j ∈ K.val, H j x) b = 0 := by
    exact ae_all_iff.mpr (fun K => hzero K.val K.property.1 K.property.2)
  filter_upwards [conditionalLaw_ae_fibre ν P hP, hdecb, hall] with b hb hdb hzb
  change (∫ x, ∏ j ∈ s, F j x ∂conditionalLaw ν P b) = _
  calc
    _ = ∫ x, ∏ j ∈ s, (M j b + 2 * H j x) ∂conditionalLaw ν P b := by
      apply integral_congr_ae
      filter_upwards [hb, hdb] with x hx hdx
      apply Finset.prod_congr rfl
      intro j hj
      rw [hdx j, hx]
    _ = _ := integral_prod_eq_of_centered_subproducts (conditionalLaw ν P b) s
      (fun j => M j b) H hH hHb
      (fun K hK hKne => hzb ⟨K, hK, hKne⟩)

end LinearPointwiseFull.ConditionalCenteredExpansion

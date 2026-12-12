module

public import LinearPointwiseFull.ObservationInductionStep

/-!
# The repeated-observation conditional-rank testing theorem

The finite-family induction is discharged here. No testing-average
conclusion remains among the assumptions. All spaces, kernels, ranks,
centered inputs and relative mixing conditions are the actual objects from
the preceding modules.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.ConditionalRankTest
open LinearPointwiseFull.SharedObservation
open LinearPointwiseFull.SelectedExtension
open LinearPointwiseFull.RankDifferencing

namespace LinearPointwiseFull.RepeatedObservation

universe uX uZ uJ uY uP

variable {X : Type uX} {Z : Type uZ} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
variable (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)

/-- Strong induction on the actual number of observations. The base case
is the proved Bessel-closure estimate; the step freezes a different slot
from the known centered one. -/
theorem centeredTesting_of_card
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S) (N : ℕ) :
    ∀ (J : Type uJ) [Fintype J] [LinearOrder J]
      (sys : J → ObservationSystem.{uX,uZ,uY,uP} μ π T), Fintype.card J = N →
      ∀ (p : J → ℤ), Function.Injective (fun j => (sys j).slope) →
        CenteredTesting μ π T sys p := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro J instJ instOrder sys hcard p hinj g hg hgb hcenter F hF
    obtain ⟨ic, hic⟩ := hcenter
    by_cases hsmall : N ≤ 1
    · have hall : ∀ i j : J, i = j := Fintype.card_le_one_iff.mp (hcard ▸ hsmall)
      letI : Subsingleton J := ⟨hall⟩
      have hzero : Fintype.card J - 1 = 0 := by omega
      rw [hzero] at hF
      have hbase := rankTestFamily_one_input μ π hπ T S hT hfactor
        (sys ic).slope (p ic) F hF
        (memLp_boundedKernelAverage μ (sys ic).kernel (g ic) (hg ic) (hgb ic))
        ((sys ic).centered_bessel (g ic) (hg ic) (hgb ic) hic)
      apply hbase.congr
      intro m
      unfold systemAverage
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change F.test m n x *
        kernelAverage (sys ic).kernel (g ic) (integerIterate T ((sys ic).slope * n + p ic) x) =
        F.test m n x * ∏ j, kernelAverage (sys j).kernel (g j)
          (integerIterate T ((sys j).slope * n + p j) x)
      rw [Fintype.prod_subsingleton _ ic]
    · have hcardgt : 1 < Fintype.card J := by omega
      letI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hcardgt
      obtain ⟨i₀, hi₀⟩ := exists_ne ic
      let J' := {j : J // j ≠ i₀}
      let sys' : J' → ObservationSystem μ π T := fun j => sys j.val
      let p' : J' → ℤ := fun j => p j.val
      let g' : ∀ j : J', (sys' j).Y → ℝ := fun j => g j.val
      let ic' : J' := ⟨ic, Ne.symm hi₀⟩
      have hlt : Fintype.card J' < N := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := i₀) (by simp)
      have hIH : CenteredTesting μ π T sys' p' :=
        ih (Fintype.card J') hlt J' sys' rfl p' (fun a b hab => Subtype.ext (hinj hab))
      have hsep : ∀ j : J', (sys' j).slope ≠ (sys i₀).slope := by
        intro j hj
        exact j.property (hinj hj)
      have hsize : Fintype.card J' = Fintype.card J - 1 := by
        simp [J', Fintype.card_subtype_compl (fun j : J => j = i₀)]
      rw [← hsize] at hF
      have hstep := frozen_observation_step μ π T sys' p' hπ S hT hfactor hIH
        (sys i₀).slope (p i₀) hsep (kernelAverage (sys i₀).kernel (g i₀))
        (stronglyMeasurable_kernelAverage (sys i₀).kernel (hg i₀).stronglyMeasurable).measurable
        (norm_kernelAverage_le_one (sys i₀).kernel (g i₀) (hgb i₀))
        g' (fun j => hg j.val) (fun j y => hgb j.val y) ic' hic F hF
      apply hstep.congr
      intro m
      unfold observedAverage systemAverage
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change F.test m n x *
        (kernelAverage (sys i₀).kernel (g i₀) (integerIterate T ((sys i₀).slope * n + p i₀) x) *
          ∏ j : J', kernelAverage (sys j.val).kernel (g j.val)
            (integerIterate T ((sys j.val).slope * n + p j.val) x)) =
        F.test m n x * ∏ j, kernelAverage (sys j).kernel (g j)
          (integerIterate T ((sys j).slope * n + p j) x)
      congr 1
      exact (Fintype.prod_eq_mul_prod_subtype_ne
        (fun j => kernelAverage (sys j).kernel (g j)
          (integerIterate T ((sys j).slope * n + p j) x)) i₀).symm

/-- The normalized repeated-observation testing theorem for every finite
family of distinct nonzero slopes. All induction assumptions are discharged. -/
theorem centeredTesting_finite
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    {J : Type uJ} [Fintype J]
    (sys : J → ObservationSystem.{uX,uZ,uY,uP} μ π T) (p : J → ℤ)
    (hinj : Function.Injective (fun j => (sys j).slope)) :
    CenteredTesting μ π T sys p := by
  classical
  letI : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  exact centeredTesting_of_card μ π T hπ S hT hfactor (Fintype.card J) J sys rfl p hinj

/-- Direct function-level statement with the manuscript's logarithmic
conditional-rank hypothesis. The average in the conclusion is the actual
product of the given conditional kernel outputs along signed powers. -/
theorem repeated_observation_rank_test
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    {J : Type uJ} [Fintype J]
    (sys : J → ObservationSystem.{uX,uZ,uY,uP} μ π T) (p : J → ℤ)
    (hinj : Function.Injective (fun j => (sys j).slope))
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hcenter : ∃ i, factorAverage (sys i).mass (sys i).factor (g i)
      =ᵐ[(sys i).mass.map (sys i).factor] 0)
    (F : ℕ → ℤ → X → ℝ) (hF : ∀ m n, Measurable (F m n))
    (hFb : ∀ m n x, ‖F m n x‖ ≤ 1) (R : ℕ → ℕ)
    (hRank : ∀ m, ∀ᵐ z ∂μ.map π,
      conditionalTestRank μ π (integerInterval m) (F m) (hF m) (hFb m) z ≤ R m)
    (hR : LogSubpolynomialRank R) :
    Tendsto (fun m => (∑ n ∈ integerInterval m, ∫ x, F m n x *
      ∏ j, kernelAverage (sys j).kernel (g j)
        (integerIterate T ((sys j).slope * n + p j) x) ∂μ) / (m : ℝ)) atTop (𝓝 0) := by
  let tests : RankTestFamily μ π := ⟨F, hF, hFb, R, hRank⟩
  exact centeredTesting_finite μ π T hπ S hT hfactor sys p hinj g hg hgb hcenter tests
    (rankGrowth_of_subpolynomial hR.subpolynomialGrowth _)

end LinearPointwiseFull.RepeatedObservation

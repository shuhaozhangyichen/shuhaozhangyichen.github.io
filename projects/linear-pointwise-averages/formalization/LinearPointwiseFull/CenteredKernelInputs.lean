module

public import LinearPointwiseFull.SelectedExtension
public import LinearPointwiseFull.SharedObservation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Bounded canonical means and centered residuals

The canonical conditional mean is bounded at every factor point because
its conditional law is Markov. Centering follows from the proved fibre
support of that law, not from a chosen representative assumed to be centered.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.SelectedExtension
open LinearPointwiseFull.SharedObservation

namespace LinearPointwiseFull.CenteredKernelInputs

variable {Y P : Type*} [MeasurableSpace Y] [MeasurableSpace P]
  [StandardBorelSpace Y] [Nonempty Y]

noncomputable def factorPart (η : Measure Y) [IsFiniteMeasure η]
    (π : Y → P) (g : Y → ℝ) (y : Y) : ℝ := factorAverage η π g (π y)

noncomputable def centeredHalf (η : Measure Y) [IsFiniteMeasure η]
    (π : Y → P) (g : Y → ℝ) (y : Y) : ℝ := (g y - factorPart η π g y) / 2

theorem measurable_factorPart (η : Measure Y) [IsFiniteMeasure η]
    (π : Y → P) (hπ : Measurable π) (g : Y → ℝ) (hg : Measurable g) :
    Measurable (factorPart η π g) :=
  (stronglyMeasurable_factorAverage η π hg.stronglyMeasurable).measurable.comp hπ

theorem norm_factorPart_le_one (η : Measure Y) [IsFiniteMeasure η]
    (π : Y → P) (g : Y → ℝ) (hg : ∀ y, ‖g y‖ ≤ 1) (y : Y) :
    ‖factorPart η π g y‖ ≤ 1 := norm_factorAverage_le η π hg (π y)

theorem measurable_centeredHalf (η : Measure Y) [IsFiniteMeasure η]
    (π : Y → P) (hπ : Measurable π) (g : Y → ℝ) (hg : Measurable g) :
    Measurable (centeredHalf η π g) :=
  (hg.sub (measurable_factorPart η π hπ g hg)).div_const 2

theorem norm_centeredHalf_le_one (η : Measure Y) [IsFiniteMeasure η]
    (π : Y → P) (g : Y → ℝ) (hg : ∀ y, ‖g y‖ ≤ 1) (y : Y) :
    ‖centeredHalf η π g y‖ ≤ 1 := by
  change ‖(g y - factorPart η π g y) / 2‖ ≤ 1
  rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have h := (norm_sub_le (g y) (factorPart η π g y)).trans
    (add_le_add (hg y) (norm_factorPart_le_one η π g hg y))
  linarith

variable [StandardBorelSpace P] [Nonempty P]

theorem factorAverage_factorPart_eq (η : Measure Y) [IsFiniteMeasure η]
    (π : Y → P) (hπ : Measurable π) (g : Y → ℝ) :
    factorAverage η π (factorPart η π g) =ᵐ[η.map π] factorAverage η π g := by
  filter_upwards [ConditionalJoinings.conditionalLaw_ae_fibre η π hπ] with z hz
  change (∫ y, factorAverage η π g (π y) ∂ConditionalJoinings.conditionalLaw η π z) = _
  calc
    _ = ∫ _y, factorAverage η π g z ∂ConditionalJoinings.conditionalLaw η π z := by
      apply integral_congr_ae
      filter_upwards [hz] with y hy
      rw [hy]
    _ = factorAverage η π g z := by simp

/-- The normalized residual is centered on one conull base set. -/
theorem factorAverage_centeredHalf_eq_zero (η : Measure Y) [IsFiniteMeasure η]
    (π : Y → P) (hπ : Measurable π) (g : Y → ℝ) (hg : Measurable g)
    (hgb : ∀ y, ‖g y‖ ≤ 1) :
    factorAverage η π (centeredHalf η π g) =ᵐ[η.map π] 0 := by
  filter_upwards [factorAverage_factorPart_eq η π hπ g] with z hz
  have hi : Integrable g (ConditionalJoinings.conditionalLaw η π z) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hgb)
  have hm : Integrable (factorPart η π g) (ConditionalJoinings.conditionalLaw η π z) :=
    Integrable.of_bound (measurable_factorPart η π hπ g hg).aestronglyMeasurable 1
      (ae_of_all _ (norm_factorPart_le_one η π g hgb))
  change (∫ y, (g y - factorPart η π g y) / 2 ∂ConditionalJoinings.conditionalLaw η π z) = 0
  rw [integral_div, integral_sub hi hm]
  change (factorAverage η π g z - factorAverage η π (factorPart η π g) z) / 2 = 0
  rw [hz, sub_self, zero_div]

/-- Exact linear decomposition at every point of any actual Markov kernel. -/
theorem kernelAverage_centered_decomposition
    {X : Type*} [MeasurableSpace X]
    (K : Kernel X Y) [IsMarkovKernel K]
    (η : Measure Y) [IsFiniteMeasure η]
    (π : Y → P) (hπ : Measurable π) (g : Y → ℝ) (hg : Measurable g)
    (hgb : ∀ y, ‖g y‖ ≤ 1) (x : X) :
    kernelAverage K g x = 2 * kernelAverage K (centeredHalf η π g) x +
      kernelAverage K (factorPart η π g) x := by
  have hc : Integrable (centeredHalf η π g) (K x) :=
    Integrable.of_bound (measurable_centeredHalf η π hπ g hg).aestronglyMeasurable 1
      (ae_of_all _ (norm_centeredHalf_le_one η π g hgb))
  have hm : Integrable (factorPart η π g) (K x) :=
    Integrable.of_bound (measurable_factorPart η π hπ g hg).aestronglyMeasurable 1
      (ae_of_all _ (norm_factorPart_le_one η π g hgb))
  change (∫ y, g y ∂K x) = 2 * (∫ y, centeredHalf η π g y ∂K x) +
    ∫ y, factorPart η π g y ∂K x
  rw [← integral_const_mul, ← integral_add (hc.const_mul 2) hm]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [centeredHalf]
  ring


section Telescoping

variable {J : Type*} [Fintype J] [LinearOrder J]

/-- Earlier factors use their conditional means, the selected factor uses
its centered residual, and later factors retain their original input. -/
def mixedScalar (A B C : J → ℝ) (i j : J) : ℝ :=
  if j < i then B j else if j = i then C j else A j

theorem prod_mixedScalar (A B C : J → ℝ) (i : J) :
    (∏ j, mixedScalar A B C i j) =
      C i * (∏ j ∈ Finset.univ with j < i, B j) *
        ∏ j ∈ Finset.univ with i < j, A j := by
  have heq (j : J) : mixedScalar A B C i j =
      (if j < i then B j else 1) * (if j = i then C j else 1) *
        (if i < j then A j else 1) := by
    rcases lt_trichotomy j i with h | h | h
    · simp [mixedScalar, h, h.ne, h.not_gt]
    · simp [mixedScalar, h]
    · simp [mixedScalar, h, h.ne', h.not_gt]
  simp_rw [heq]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  ring

/-- Telescoping removes the full conditional-mean product using only as
many terms as there are inputs. Every term has a specified centered slot. -/
theorem prod_sub_prod_eq_twice_sum_mixed (A B C : J → ℝ)
    (hA : ∀ j, A j = 2 * C j + B j) :
    (∏ j, A j) - (∏ j, B j) = 2 * ∑ i, ∏ j, mixedScalar A B C i j := by
  have h := Finset.prod_sub_ordered Finset.univ A (fun j => A j - B j)
  simp only [sub_sub_cancel] at h
  have hs : (∑ i, (A i - B i) * (∏ j ∈ Finset.univ with j < i, B j) *
      ∏ j ∈ Finset.univ with i < j, A j) =
      2 * ∑ i, ∏ j, mixedScalar A B C i j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hA i, prod_mixedScalar]
    ring
  rw [hs] at h
  linarith

variable {Yj : J → Type*}

def mixedInput (A B C : ∀ j, Yj j → ℝ) (i j : J) : Yj j → ℝ :=
  if j < i then B j else if j = i then C j else A j

theorem mixedInput_self (A B C : ∀ j, Yj j → ℝ) (i : J) :
    mixedInput A B C i i = C i := by simp [mixedInput]

theorem norm_mixedInput_le_one (A B C : ∀ j, Yj j → ℝ)
    (hA : ∀ j y, ‖A j y‖ ≤ 1) (hB : ∀ j y, ‖B j y‖ ≤ 1)
    (hC : ∀ j y, ‖C j y‖ ≤ 1) (i j : J) (y : Yj j) :
    ‖mixedInput A B C i j y‖ ≤ 1 := by
  unfold mixedInput
  split_ifs
  · exact hB j y
  · exact hC j y
  · exact hA j y

theorem measurable_mixedInput [∀ j, MeasurableSpace (Yj j)]
    (A B C : ∀ j, Yj j → ℝ)
    (hA : ∀ j, Measurable (A j)) (hB : ∀ j, Measurable (B j))
    (hC : ∀ j, Measurable (C j)) (i j : J) :
    Measurable (mixedInput A B C i j) := by
  unfold mixedInput
  split_ifs
  · exact hB j
  · exact hC j
  · exact hA j

end Telescoping

end LinearPointwiseFull.CenteredKernelInputs

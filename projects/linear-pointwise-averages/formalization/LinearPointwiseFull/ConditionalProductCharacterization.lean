module

public import LinearPointwiseFull.FiniteProductKernel
public import LinearPointwiseFull.SelectedExtension
public import Mathlib.Probability.Kernel.CompProdEqIff

@[expose] public section

/-!
# Conditional product laws from bounded coordinate tests

Finite products determine the actual conditional kernel on one common
conull parameter set. The proof passes through measurable rectangles and
kernel uniqueness, rather than interchanging an uncountable family of null
sets.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.ConditionalProductCharacterization

open SelectedLaw ConditionalJoinings SelectedExtension

variable {J B X : Type*} [Fintype J] [MeasurableSpace B] [MeasurableSpace X]
  [StandardBorelSpace X]

/-- Equality of all bounded tensor integrals determines two probability
kernels almost everywhere on one common set. -/
theorem kernel_ae_eq_of_tensor_integrals
    (η : Measure B) [IsFiniteMeasure η]
    (κ ηK : Kernel B (J → X)) [IsMarkovKernel κ] [IsMarkovKernel ηK]
    (h : ∀ f : J → X → ℝ, (∀ j, Measurable (f j)) → (∀ j x, ‖f j x‖ ≤ 1) →
      (fun b => ∫ x, slotProduct f x ∂κ b) =ᵐ[η] fun b => ∫ x, slotProduct f x ∂ηK b) :
    κ =ᵐ[η] ηK := by
  classical
  have hrect (s : J → Set X) (hs : ∀ j, MeasurableSet (s j)) :
      (fun b => κ b (Set.pi Set.univ s)) =ᵐ[η] fun b => ηK b (Set.pi Set.univ s) := by
    have htest := h (fun j => (s j).indicator (1 : X → ℝ))
      (fun j => measurable_const.indicator (hs j))
      (fun j x => by by_cases hx : x ∈ s j <;> simp [hx])
    have hm := MeasurableSet.pi Set.countable_univ (fun j hj => hs j)
    filter_upwards [htest] with b hb
    rw [slotProduct_indicators, integral_indicator_one hm, integral_indicator_one hm] at hb
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hb
  have hset (s : Set (J → X)) (hs : MeasurableSet s) :
      (fun b => κ b s) =ᵐ[η] fun b => ηK b s := by
    let C : Set (Set (J → X)) :=
      Set.pi Set.univ '' Set.pi Set.univ (fun _ : J => {s : Set X | MeasurableSet s})
    have hgen : (inferInstance : MeasurableSpace (J → X)) = MeasurableSpace.generateFrom C := by
      simpa only [C] using (generateFrom_pi (α := fun _ : J => X)).symm
    induction s, hs using MeasurableSpace.induction_on_inter hgen isPiSystem_pi with
    | empty => simp
    | basic s hs =>
        rcases hs with ⟨t, ht, rfl⟩
        apply hrect t
        simpa only [Set.mem_univ_pi, Set.mem_ofPred_eq] using ht
    | compl s hs ih =>
        filter_upwards [ih] with b hb
        rw [measure_compl hs (measure_ne_top _ _), measure_compl hs (measure_ne_top _ _),
          measure_univ, measure_univ, hb]
    | iUnion s hdisj hs ih =>
        have hall : ∀ᵐ b ∂η, ∀ n, κ b (s n) = ηK b (s n) := ae_all_iff.mpr ih
        filter_upwards [hall] with b hb
        simp only [measure_iUnion hdisj hs]
        exact tsum_congr hb
  apply Kernel.ae_eq_of_compProd_eq
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht]
  exact lintegral_congr_ae (ae_restrict_of_ae (hset t ht))

/-- A product formula for genuine conditional averages implies the full
conditional product law, with a common exceptional set for all Borel tests. -/
theorem conditionalLaw_map_eq_pi_of_tensor_moments
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (P : Ω → B)
    (q : Ω → J → X) (hq : Measurable q)
    (κ : J → Kernel B X) [∀ j, IsMarkovKernel (κ j)]
    (hmoment : ∀ f : J → X → ℝ, (∀ j, Measurable (f j)) → (∀ j x, ‖f j x‖ ≤ 1) →
      factorAverage ν P (fun x => ∏ j, f j (q x j)) =ᵐ[ν.map P]
        fun b => ∏ j, ∫ x, f j x ∂κ j b) :
    ∀ᵐ b ∂ν.map P, (conditionalLaw ν P b).map q = Measure.pi (fun j => κ j b) := by
  let L := (conditionalLaw ν P).map q
  let R := FiniteProductKernel.pi κ
  letI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ hq
  have hEq : L =ᵐ[ν.map P] R := by
    apply kernel_ae_eq_of_tensor_integrals (ν.map P) L R
    intro f hf hfb
    filter_upwards [hmoment f hf hfb] with b hb
    change (∫ x, slotProduct f x ∂(conditionalLaw ν P).map q b) =
      ∫ x, slotProduct f x ∂FiniteProductKernel.pi κ b
    rw [Kernel.map_apply _ hq, integral_map hq.aemeasurable
      (measurable_slotProduct f hf).aestronglyMeasurable]
    exact hb.trans (FiniteProductKernel.integral_pi_tensor κ b f).symm
  filter_upwards [hEq] with b hb
  simpa only [L, R, Kernel.map_apply _ hq, FiniteProductKernel.pi_apply] using hb

end LinearPointwiseFull.ConditionalProductCharacterization

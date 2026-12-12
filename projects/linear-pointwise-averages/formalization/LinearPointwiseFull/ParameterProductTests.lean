module

public import LinearPointwiseFull.GeneratingIndicatorDensity
public import LinearPointwiseFull.SelectedExtension
public import LinearPointwiseFull.SelectedLaw

@[expose] public section

/-!
# Product tests detect conditional correlations over a parameter array

The parameter law can be any joining. Rectangle indicators form a generating
pi-system, so vanishing against all unit-bounded parameter products gives
the actual zero conditional expectation. The converse extracts one product
test from any nonzero bounded parameter-weighted correlation.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators

namespace LinearPointwiseFull.ParameterProductTests

open SelectedExtension SelectedLaw GeneratingIndicatorDensity

variable {Ω B I : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [Fintype I]
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem factorAverage_eq_zero_of_parameter_products
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → I → B) (hp : Measurable p)
    (f : Ω → ℝ) (hf : Measurable f) (hfb : ∀ ω, ‖f ω‖ ≤ 1)
    (hzero : ∀ ψ : I → B → ℝ, (∀ i, Measurable (ψ i)) → (∀ i b, ‖ψ i b‖ ≤ 1) →
      (∫ ω, slotProduct ψ (p ω) * f ω ∂μ) = 0) :
    factorAverage μ p f =ᵐ[μ.map p] 0 := by
  let g := factorAverage μ p f
  have hg : Measurable g := (stronglyMeasurable_factorAverage μ p hf.stronglyMeasurable).measurable
  have hgb : ∀ z, ‖g z‖ ≤ 1 := norm_factorAverage_le μ p hfb
  have hgi : Integrable g (μ.map p) := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ hgb)
  let C : Set (Set (I → B)) :=
    Set.pi Set.univ '' Set.pi Set.univ (fun _ : I => {s : Set B | MeasurableSet s})
  have hgen : (inferInstance : MeasurableSpace (I → B)) = MeasurableSpace.generateFrom C := by
    simpa only [C] using (generateFrom_pi (α := fun _ : I => B)).symm
  have hu : Set.univ ∈ C := by
    refine ⟨fun _ => Set.univ, ?_, by simp⟩
    exact fun _ _ => MeasurableSet.univ
  apply ae_eq_zero_of_generating_set_integrals (μ.map p) C hgen isPiSystem_pi hu hgi
  rintro _ ⟨s, hs, rfl⟩
  have hsm : ∀ i, MeasurableSet (s i) := fun i => hs i (Set.mem_univ i)
  have hm : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hsm
  let ψ : I → B → ℝ := fun i => (s i).indicator 1
  have hψm : ∀ i, Measurable (ψ i) := fun i => measurable_const.indicator (hsm i)
  have hψb : ∀ i b, ‖ψ i b‖ ≤ 1 := by
    intro i b
    by_cases hb : b ∈ s i <;> simp [ψ, hb]
  have htest := hzero ψ hψm hψb
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hfb)
  have hw := weighted_factorAverage μ p hp hf.stronglyMeasurable hfi
    (measurable_slotProduct ψ hψm).stronglyMeasurable
    (hfi.bdd_mul ((measurable_slotProduct ψ hψm).comp hp).aestronglyMeasurable
      (ae_of_all _ (fun ω => by
        simpa only [Real.norm_eq_abs] using abs_slotProduct_le_one ψ
          (fun i b => by simpa only [Real.norm_eq_abs] using hψb i b) (p ω))))
  have hzg : (∫ z, slotProduct ψ z * g z ∂μ.map p) = 0 := hw.symm.trans htest
  have heq : (fun z => slotProduct ψ z * g z) = (Set.pi Set.univ s).indicator g := by
    funext z
    rw [show slotProduct ψ z = (Set.pi Set.univ s).indicator (1 : (I → B) → ℝ) z from
      congrFun (slotProduct_indicators s) z]
    by_cases hz : z ∈ Set.pi Set.univ s <;> simp [hz]
  rwa [heq, integral_indicator hm] at hzg

theorem integral_parameter_test_eq_zero_of_products
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → I → B) (hp : Measurable p)
    (f : Ω → ℝ) (hf : Measurable f) (hfb : ∀ ω, ‖f ω‖ ≤ 1)
    (hzero : ∀ ψ : I → B → ℝ, (∀ i, Measurable (ψ i)) → (∀ i b, ‖ψ i b‖ ≤ 1) →
      (∫ ω, slotProduct ψ (p ω) * f ω ∂μ) = 0)
    (Φ : (I → B) → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ z, ‖Φ z‖ ≤ 1) :
    (∫ ω, Φ (p ω) * f ω ∂μ) = 0 := by
  have hc := factorAverage_eq_zero_of_parameter_products μ p hp f hf hfb hzero
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hfb)
  rw [weighted_factorAverage μ p hp hf.stronglyMeasurable hfi hΦ.stronglyMeasurable
    (hfi.bdd_mul (hΦ.comp hp).aestronglyMeasurable (ae_of_all _ (fun ω => hΦb (p ω))))]
  calc
    _ = ∫ _ : I → B, (0 : ℝ) ∂μ.map p := by
      apply integral_congr_ae
      filter_upwards [hc] with z hz
      simp only [Pi.zero_apply] at hz
      rw [hz, mul_zero]
    _ = 0 := integral_zero _ _

/-- An arbitrary nonzero parameter-weighted correlation has one nonzero
product-parameter test, with every factor bounded by one. -/
theorem exists_parameter_product_of_nonzero
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → I → B) (hp : Measurable p)
    (f : Ω → ℝ) (hf : Measurable f) (hfb : ∀ ω, ‖f ω‖ ≤ 1)
    (Φ : (I → B) → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ z, ‖Φ z‖ ≤ 1)
    (hne : (∫ ω, Φ (p ω) * f ω ∂μ) ≠ 0) :
    ∃ ψ : I → B → ℝ, (∀ i, Measurable (ψ i)) ∧ (∀ i b, ‖ψ i b‖ ≤ 1) ∧
      (∫ ω, slotProduct ψ (p ω) * f ω ∂μ) ≠ 0 := by
  classical
  by_contra h
  apply hne
  apply integral_parameter_test_eq_zero_of_products μ p hp f hf hfb _ Φ hΦ hΦb
  intro ψ hψm hψb
  by_contra hψ
  exact h ⟨ψ, hψm, hψb, hψ⟩

end LinearPointwiseFull.ParameterProductTests

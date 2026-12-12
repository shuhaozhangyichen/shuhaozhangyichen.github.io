module

public import LinearPointwiseFull.FiniteInvariantPartition
public import LinearPointwiseFull.ConditionalBessel

/-! # Actual finite ergodic components of a nonzero integer power -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.PowerErgodicComponents

open FlowMean PowerDensity ConditionalJoinings ConditionalBessel FiniteInvariantPartition

variable {X : Type*} [MeasurableSpace X]

theorem invariant_set_mass_bound
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : Ergodic T μ)
    (a : ℤ) (ha : a ≠ 0) (E : Set X) (hE : MeasurableSet E)
    (hEinv : integerMeasurableEquiv T a ⁻¹' E = E) (hEn : μ E ≠ 0) :
    1 ≤ (a.natAbs : ℝ) * μ.real E := by
  classical
  let u : X → ℝ := E.indicator (fun _ => 1)
  have hum : Measurable u := measurable_const.indicator hE
  have hui : Integrable u μ := (integrable_const 1).indicator hE
  have hmem (x : X) : integerIterate T a x ∈ E ↔ x ∈ E := by
    simpa only [mem_preimage, coe_integerMeasurableEquiv] using
      (show x ∈ integerMeasurableEquiv T a ⁻¹' E ↔ x ∈ E by rw [hEinv])
  have huinv : u ∘ integerIterate T a =ᵐ[μ] u := Eventually.of_forall (by
    intro x
    simp only [Function.comp_apply, u, indicator_apply, hmem])
  have huI := (measurable_invariantSigma (integerIterate T a) μ u hum huinv).stronglyMeasurable
  have hce := condExp_of_stronglyMeasurable (invariantSigma_le (integerIterate T a) μ) huI hui
  have hub : ∀ x, |u x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ E <;> simp [u, hx]
  have hun : ∀ x, 0 ≤ u x := by
    intro x
    by_cases hx : x ∈ E <;> simp [u, hx]
  have hbound := condExp_integerIterate_le_natAbs_integral μ T hT u hum
    (by norm_num : (0 : ℝ) ≤ 1) hub hun a ha
  rw [hce] at hbound
  obtain ⟨x, hxE, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hEn (ae_restrict_of_ae hbound)
  have hint : (∫ y, u y ∂μ) = μ.real E := by
    rw [show u = E.indicator (fun _ : X => (1 : ℝ)) from rfl, integral_indicator hE]
    simp
  simpa only [u, indicator_of_mem hxE, hint] using hx

theorem normalized_restrict_probability
    (μ : Measure X) [IsFiniteMeasure μ] (E : Set X) (hEn : μ E ≠ 0) :
    IsProbabilityMeasure ((μ E)⁻¹ • μ.restrict E) := by
  constructor
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    smul_eq_mul, ENNReal.inv_mul_cancel hEn (measure_ne_top μ E)]

theorem normalized_atom_ergodic
    (μ : Measure X) [IsFiniteMeasure μ] (R : X → X) (hR : MeasurePreserving R μ μ)
    (E : Set X) (hE : MeasurableSet E) (hEinv : R ⁻¹' E = E)
    (hatom : ∀ A : Set X, MeasurableSet A → R ⁻¹' A = A →
      μ (E ∩ A) = 0 ∨ μ (E \ A) = 0) :
    Ergodic R ((μ E)⁻¹ • μ.restrict E) := by
  have hRres : MeasurePreserving R (μ.restrict E) (μ.restrict E) := by
    simpa only [hEinv] using hR.restrict_preimage hE
  apply Ergodic.of_preimage_eq (hRres.smul_measure (μ E)⁻¹)
  intro A hA hAi
  rw [eventuallyEmptyOrUniv_iff]
  rcases hatom A hA hAi with hz | hz
  · right
    apply measure_eq_zero_iff_ae_notMem.mp
    rw [Measure.smul_apply, Measure.restrict_apply hA, inter_comm A E, hz, smul_zero]
  · left
    apply mem_ae_iff.mpr
    change ((μ E)⁻¹ • μ.restrict E) Aᶜ = 0
    rw [Measure.smul_apply, Measure.restrict_apply hA.compl, inter_comm Aᶜ E]
    change (μ E)⁻¹ • μ (E \ A) = 0
    rw [hz, smul_zero]

/-- A nonzero power of an ergodic invertible probability system has at most
`|a|` invariant ergodic components, with their actual normalized restrictions. -/
theorem exists_finite_ergodic_components
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : Ergodic T μ)
    (a : ℤ) (ha : a ≠ 0) :
    ∃ C : Finset (Set X), InvariantFamily μ (integerMeasurableEquiv T a) C ∧
      C.card ≤ a.natAbs ∧
      (∀ᵐ x ∂μ, ∃! i : (C : Set (Set X)), x ∈ (i : Set X)) ∧
      ∀ E ∈ C, IsProbabilityMeasure ((μ E)⁻¹ • μ.restrict E) ∧
        Ergodic (integerMeasurableEquiv T a) ((μ E)⁻¹ • μ.restrict E) := by
  obtain ⟨C, hC, hcard, hpart, hatom⟩ := exists_finite_invariant_atoms μ
    (integerMeasurableEquiv T a) a.natAbs (invariant_set_mass_bound μ T hT a ha)
  refine ⟨C, hC, hcard, hpart, fun E hE => ?_⟩
  refine ⟨normalized_restrict_probability μ E (hC.nonnull E hE), ?_⟩
  apply normalized_atom_ergodic μ (integerMeasurableEquiv T a)
    (by simpa only [coe_integerMeasurableEquiv] using
      measurePreserving_integerIterate T hT.toMeasurePreserving a)
    E (hC.measurable E hE) (hC.invariant E hE) (hatom E hE)

end LinearPointwiseFull.PowerErgodicComponents

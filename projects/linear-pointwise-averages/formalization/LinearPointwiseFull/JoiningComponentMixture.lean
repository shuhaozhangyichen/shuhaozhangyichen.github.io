module

public import LinearPointwiseFull.JoiningComponents
public import LinearPointwiseFull.JoiningMixtures

/-! # Recombining the actual base-component restrictions of a joining -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace LinearPointwiseFull.JoiningComponentMixture

open ConditionalJoinings ConditionalComponents JoiningDisintegration
  JoiningComponents JoiningMixtures ConditionalBesselTransfer

variable {Ω X Y W Z P ι : Type*}
  [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace W] [MeasurableSpace Z] [MeasurableSpace P] [Fintype ι]

theorem measure_eq_sum_restrict_of_ae_partition
    (ρ : Measure Ω) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hpart : ∀ᵐ x ∂ρ, ∃! i, x ∈ A i) : ρ = ∑ i, ρ.restrict (A i) := by
  have hd : Pairwise (fun i j => AEDisjoint ρ (A i) (A j)) := by
    intro i j hij
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hpart] with x hx
    obtain ⟨k, hk, huniq⟩ := hx
    rintro ⟨hi, hj⟩
    exact hij ((huniq i hi).trans (huniq j hj).symm)
  have hu : (⋃ i, A i) =ᵐ[ρ] (univ : Set Ω) := by
    filter_upwards [hpart] with x hx
    apply propext
    constructor
    · intro _; exact mem_univ x
    · intro _
      obtain ⟨i, hi, _⟩ := hx
      exact mem_iUnion.mpr ⟨i, hi⟩
  calc
    ρ = ρ.restrict (⋃ i, A i) := by rw [Measure.restrict_congr_set hu, Measure.restrict_univ]
    _ = Measure.sum (fun i => ρ.restrict (A i)) :=
      Measure.restrict_iUnion_ae hd (fun i => (hA i).nullMeasurableSet)
    _ = ∑ i, ρ.restrict (A i) := Measure.sum_fintype _

/-- Restriction and normalization only in the first coordinate's base. -/
noncomputable def firstComponent
    (τ : Measure (X × Y)) (μ : Measure X) (π : X → Z) (E : Set Z) : Measure (X × Y) :=
  ((μ.map π) E)⁻¹ • τ.restrict ((fun xy => π xy.1) ⁻¹' E)

theorem firstComponent_first
    (τ : Measure (X × Y)) (μ : Measure X) (π : X → Z) (hπ : Measurable π)
    (hfst : τ.map Prod.fst = μ) (E : Set Z) (hE : MeasurableSet E) :
    (firstComponent τ μ π E).map Prod.fst = originalComponent μ π E := by
  unfold firstComponent originalComponent
  have heq : (fun xy : X × Y => π xy.1) ⁻¹' E = Prod.fst ⁻¹' (π ⁻¹' E) := rfl
  rw [heq, Measure.map_smul _ measurable_fst.aemeasurable,
    ← Measure.restrict_map measurable_fst (hπ hE), hfst]

theorem firstComponent_probability
    (τ : Measure (X × Y)) (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (hπ : Measurable π) (hfst : τ.map Prod.fst = μ)
    (E : Set Z) (hE : MeasurableSet E) (hEn : (μ.map π) E ≠ 0) :
    IsProbabilityMeasure (firstComponent τ μ π E) := by
  haveI : IsProbabilityMeasure (originalComponent μ π E) :=
    originalComponent_probability μ π hπ E hE hEn
  haveI : IsProbabilityMeasure ((firstComponent τ μ π E).map Prod.fst) := by
    rw [firstComponent_first τ μ π hπ hfst E hE]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable

section ConditionalKernel

variable [StandardBorelSpace Y] [Nonempty Y]

theorem firstComponent_joiningKernel
    (τ : Measure (X × Y)) [IsProbabilityMeasure τ]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (hfst : τ.map Prod.fst = μ) (E : Set Z) (hE : MeasurableSet E)
    (hEn : (μ.map π) E ≠ 0) :
    letI := firstComponent_probability τ μ π hπ hfst E hE hEn
    joiningKernel (firstComponent τ μ π E) =ᵐ[originalComponent μ π E] joiningKernel τ := by
  letI := firstComponent_probability τ μ π hπ hfst E hE hEn
  letI := originalComponent_probability μ π hπ E hE hEn
  have hrec : originalComponent μ π E ⊗ₘ joiningKernel τ = firstComponent τ μ π E := by
    unfold originalComponent firstComponent
    rw [Measure.compProd_smul_left,
      ← restrict_compProd_base μ (joiningKernel τ) (π ⁻¹' E) (hπ hE),
      joiningKernel_reconstruct τ μ hfst]
    congr 2
    ext xy
    simp only [mem_prod, mem_preimage, mem_univ, and_true]
  have h := joiningKernel_map (firstComponent τ μ π E) (originalComponent μ π E)
    (firstComponent_first τ μ π hπ hfst E hE) id measurable_id (joiningKernel τ) (by
      have heq : (fun xy : X × Y => (xy.1, id xy.2)) = id := by funext xy; rfl
      rw [heq, Measure.map_id]
      exact hrec.symm)
  simpa only [Kernel.map_id] using h

 theorem firstComponent_joiningAverage
    (τ : Measure (X × Y)) [IsProbabilityMeasure τ]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (hfst : τ.map Prod.fst = μ) (E : Set Z) (hE : MeasurableSet E)
    (hEn : (μ.map π) E ≠ 0) (F : Y → ℝ) :
    letI := firstComponent_probability τ μ π hπ hfst E hE hEn
    kernelAverage (joiningKernel (firstComponent τ μ π E)) F
      =ᵐ[originalComponent μ π E] kernelAverage (joiningKernel τ) F := by
  letI := firstComponent_probability τ μ π hπ hfst E hE hEn
  filter_upwards [firstComponent_joiningKernel τ μ π hπ hfst E hE hEn] with x hx
  exact congrArg (fun ρ : Measure Y => ∫ y, F y ∂ρ) hx

end ConditionalKernel

section TwoComponents

variable (τ : Measure (X × (X × W))) [IsProbabilityMeasure τ]
  (μ : Measure X) [IsProbabilityMeasure μ] (η : Measure W) [IsProbabilityMeasure η]
  (π : X → Z) (ψ : W → P) (hπ : Measurable π) (hψ : Measurable ψ)
  (E : Set Z) (hE : MeasurableSet E)

include hψ in
theorem complementary_base_marginal
    (hAW : τ.map (fun xyw => (xyw.1, xyw.2.2)) = μ.prod η) :
    τ.map (fun xyw => ψ xyw.2.2) = η.map ψ := by
  have hp : Measurable (fun xyw : X × (X × W) => (xyw.1, xyw.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  calc
    _ = (τ.map (fun xyw => (xyw.1, xyw.2.2))).map (ψ ∘ Prod.snd) :=
      (Measure.map_map (hψ.comp measurable_snd) hp).symm
    _ = (μ.prod η).map (ψ ∘ Prod.snd) := by rw [hAW]
    _ = η.map ψ := by
      rw [← Measure.map_map hψ measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

 theorem component_univ_eq_firstComponent :
    component τ μ η π ψ E univ = firstComponent τ μ π E := by
  unfold component firstComponent
  simp only [measure_univ, inv_one, mul_one, mem_univ, and_true]
  rfl

include hψ in
theorem component_eq_sum_complementary
    (hAW : τ.map (fun xyw => (xyw.1, xyw.2.2)) = μ.prod η)
    (F : ι → Set P) (hF : ∀ i, MeasurableSet (F i))
    (hFn : ∀ i, (η.map ψ) (F i) ≠ 0)
    (hpart : ∀ᵐ p ∂η.map ψ, ∃! i, p ∈ F i) :
    firstComponent τ μ π E = ∑ i, (η.map ψ) (F i) • component τ μ η π ψ E (F i) := by
  let A : Set (X × (X × W)) := (fun xyw => π xyw.1) ⁻¹' E
  let B : ι → Set (X × (X × W)) := fun i => (fun xyw => ψ xyw.2.2) ⁻¹' F i
  have hB (i : ι) : MeasurableSet (B i) :=
    (hψ.comp (measurable_snd.comp measurable_snd)) (hF i)
  have hpartτ : ∀ᵐ xyw ∂τ, ∃! i, xyw ∈ B i := by
    have hmap := complementary_base_marginal τ μ η ψ hψ hAW
    rw [← hmap] at hpart
    exact ae_of_ae_map (hψ.comp (measurable_snd.comp measurable_snd)).aemeasurable hpart
  have hsplit := measure_eq_sum_restrict_of_ae_partition (τ.restrict A) B hB
    (ae_restrict_of_ae hpartτ)
  calc
    firstComponent τ μ π E = ((μ.map π) E)⁻¹ • τ.restrict A := rfl
    _ = ∑ i, ((μ.map π) E)⁻¹ • (τ.restrict A).restrict (B i) := by
      conv_lhs => rw [hsplit, Finset.smul_sum]
    _ = ∑ i, (η.map ψ) (F i) • component τ μ η π ψ E (F i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Measure.restrict_restrict (hB i)]
      unfold component
      rw [smul_smul, mul_left_comm, ENNReal.mul_inv_cancel (hFn i)
        (measure_ne_top (η.map ψ) (F i)), mul_one]
      have hset : B i ∩ A = {xyw | π xyw.1 ∈ E ∧ ψ xyw.2.2 ∈ F i} := by
        ext xyw
        exact and_comm
      rw [hset]

end TwoComponents

end LinearPointwiseFull.JoiningComponentMixture

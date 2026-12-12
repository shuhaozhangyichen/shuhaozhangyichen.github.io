module

public import LinearPointwiseFull.ConditionalJoinings

@[expose] public section

/-! Conditioning an independent product on the full first coordinate and
a factor of the second leaves the original conditional law of the second. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory

namespace LinearPointwiseFull.ProductConditionalLaw

open ConditionalJoinings

theorem product_factor_map
    {A X Z : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Z]
    (σ : Measure A) (μ : Measure X) [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
    (π : X → Z) (hπ : Measurable π) :
    (σ.prod μ).map (fun ax : A × X => (ax.1, π ax.2)) = σ.prod (μ.map π) :=
  ((MeasurePreserving.id σ).prod (show MeasurePreserving π μ (μ.map π) from ⟨hπ, rfl⟩)).map_eq

theorem conditional_product_reconstruct
    {A X Z : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace X] [Nonempty X]
    (σ : Measure A) (μ : Measure X) [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
    (π : X → Z) (hπ : Measurable π) :
    (σ.prod (μ.map π)) ⊗ₘ (conditionalLaw μ π).prodMkLeft A =
      (σ.prod μ).map (fun ax : A × X => ((ax.1, π ax.2), ax.2)) := by
  apply Measure.ext_prod₃'
  intro r s t hr hs ht
  rw [Measure.compProd_apply_prod (hr.prod hs) ht,
    Measure.map_apply (f := fun ax : A × X => ((ax.1, π ax.2), ax.2))
      ((measurable_fst.prodMk (hπ.comp measurable_snd)).prodMk measurable_snd)
      ((hr.prod hs).prod ht)]
  simp only [Kernel.prodMkLeft_apply]
  rw [setLIntegral_prod (fun az : A × Z => conditionalLaw μ π az.2 t)
    (((conditionalLaw μ π).measurable_coe ht).comp measurable_snd).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  have hcond := congrArg (fun ρ : Measure (Z × X) => ρ (s ×ˢ t))
    (conditionalLaw_reconstruct μ π hπ)
  rw [Measure.compProd_apply_prod hs ht,
    Measure.map_apply (f := fun x => (π x, x)) (hπ.prodMk measurable_id) (hs.prod ht)] at hcond
  rw [hcond]
  have hset : (fun ax : A × X => ((ax.1, π ax.2), ax.2)) ⁻¹' ((r ×ˢ s) ×ˢ t) =
      r ×ˢ ((fun x => (π x, x)) ⁻¹' (s ×ˢ t)) := by
    ext ax
    simp only [Set.mem_preimage, Set.mem_prod, and_assoc]
  rw [hset, Measure.prod_prod]
  exact mul_comm _ _

theorem condDistrib_product_factor
    {A X Z : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace X] [Nonempty X]
    (σ : Measure A) (μ : Measure X) [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
    (π : X → Z) (hπ : Measurable π) :
    condDistrib (Prod.snd : A × X → X) (fun ax : A × X => (ax.1, π ax.2)) (σ.prod μ) =ᵐ[
      (σ.prod μ).map (fun ax : A × X => (ax.1, π ax.2))] (conditionalLaw μ π).prodMkLeft A := by
  apply condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_fst.prodMk (hπ.comp measurable_snd)).aemeasurable measurable_snd.aemeasurable
  change (σ.prod μ).map (fun ax : A × X => ((ax.1, π ax.2), ax.2)) =
    (σ.prod μ).map (fun ax : A × X => (ax.1, π ax.2)) ⊗ₘ _
  rw [product_factor_map σ μ π hπ]
  exact (conditional_product_reconstruct σ μ π hπ).symm

theorem conditionalLaw_product_factor_snd
    {A X Z : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace X] [Nonempty X]
    (σ : Measure A) (μ : Measure X) [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
    (π : X → Z) (hπ : Measurable π) :
    ∀ᵐ az ∂(σ.prod μ).map (fun ax : A × X => (ax.1, π ax.2)),
      (conditionalLaw (σ.prod μ) (fun ax : A × X => (ax.1, π ax.2)) az).map Prod.snd =
        conditionalLaw μ π az.2 := by
  have hmap := condDistrib_comp (μ := σ.prod μ)
    (X := fun ax : A × X => (ax.1, π ax.2)) (Y := (id : A × X → A × X))
    (measurable_fst.prodMk (hπ.comp measurable_snd)).aemeasurable aemeasurable_id measurable_snd
  have hcond := condDistrib_product_factor σ μ π hπ
  filter_upwards [hmap, hcond] with az hz hc
  change condDistrib (Prod.snd : A × X → X) (fun ax : A × X => (ax.1, π ax.2))
      (σ.prod μ) az = _ at hz
  rw [hc] at hz
  simpa only [conditionalLaw, Kernel.map_apply, measurable_snd, Kernel.prodMkLeft_apply] using hz.symm

theorem probabilityMeasure_eq_of_subsingleton
    {A : Type*} [MeasurableSpace A] [Subsingleton A]
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s hs
  by_cases he : s = ∅
  · simp [he]
  · have hu : s = Set.univ := by
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr he
      apply Set.eq_univ_of_forall
      intro y
      simpa only [Subsingleton.elim y x] using hx
    simp [hu]

end LinearPointwiseFull.ProductConditionalLaw

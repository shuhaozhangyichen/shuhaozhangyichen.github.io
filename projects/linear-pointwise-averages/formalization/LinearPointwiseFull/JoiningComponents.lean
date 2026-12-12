module

public import LinearPointwiseFull.JoiningConditionalSpectral
public import LinearPointwiseFull.ConditionalComponents
public import LinearPointwiseFull.PowerErgodicComponents

/-!
# Actual component restrictions of the filled joining

Both component cuts are performed on the original joining.  Product laws
are then derived by restriction and pushforward.  In particular the first
coordinate and the second copy retain exactly the same conditional fibres;
no component-product identity is assumed for a newly introduced joining.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace LinearPointwiseFull.JoiningComponents

open ConditionalJoinings ConditionalComponents JoiningDisintegration
  PowerErgodicComponents ConditionalBessel

variable {Ω V W X Z P : Type*}
  [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace W]
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace P]

/-- Two independent marginal events have independent normalized restrictions. -/
theorem normalized_restrict_map_pair
    (τ : Measure Ω) (μ : Measure V) (η : Measure W) [SFinite μ] [SFinite η]
    (A : Ω → V) (B : Ω → W) (hA : Measurable A) (hB : Measurable B)
    (hlaw : τ.map (fun ω => (A ω, B ω)) = μ.prod η)
    (E : Set V) (F : Set W) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (c d : ℝ≥0∞) (hc : c ≠ ∞) (hd : d ≠ ∞) :
    ((c * d) • τ.restrict ((fun ω => (A ω, B ω)) ⁻¹' (E ×ˢ F))).map
        (fun ω => (A ω, B ω)) = (c • μ.restrict E).prod (d • η.restrict F) := by
  rw [Measure.map_smul _ (hA.prodMk hB).aemeasurable,
    ← Measure.restrict_map (hA.prodMk hB) (hE.prod hF), hlaw,
    ← Measure.prod_restrict, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

/-- The normalized restriction of a joining to two independent base events. -/
noncomputable def component
    (τ : Measure (X × (X × W))) (μ : Measure X) (η : Measure W)
    (π : X → Z) (ψ : W → P) (E : Set Z) (F : Set P) : Measure (X × (X × W)) :=
  (((μ.map π) E)⁻¹ * ((η.map ψ) F)⁻¹) •
    τ.restrict {xyw | π xyw.1 ∈ E ∧ ψ xyw.2.2 ∈ F}

noncomputable def originalComponent
    (μ : Measure X) (π : X → Z) (E : Set Z) : Measure X :=
  ((μ.map π) E)⁻¹ • μ.restrict (π ⁻¹' E)

noncomputable def complementaryComponent
    (η : Measure W) (ψ : W → P) (F : Set P) : Measure W :=
  ((η.map ψ) F)⁻¹ • η.restrict (ψ ⁻¹' F)

section Probability

variable (τ : Measure (X × (X × W))) [IsProbabilityMeasure τ]
  (μ : Measure X) (η : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  (π : X → Z) (ψ : W → P) (hπ : Measurable π) (hψ : Measurable ψ)
  (E : Set Z) (F : Set P) (hE : MeasurableSet E) (hF : MeasurableSet F)
  (hEn : (μ.map π) E ≠ 0) (hFn : (η.map ψ) F ≠ 0)

include hπ hE hEn in
theorem originalComponent_probability :
    IsProbabilityMeasure (originalComponent μ π E) := by
  unfold originalComponent
  rw [Measure.map_apply hπ hE]
  exact normalized_restrict_probability μ (π ⁻¹' E) (by rwa [Measure.map_apply hπ hE] at hEn)

include hψ hF hFn in
theorem complementaryComponent_probability :
    IsProbabilityMeasure (complementaryComponent η ψ F) := by
  unfold complementaryComponent
  rw [Measure.map_apply hψ hF]
  exact normalized_restrict_probability η (ψ ⁻¹' F) (by rwa [Measure.map_apply hψ hF] at hFn)

include hπ hψ hE hF hEn hFn in
theorem component_first_complementary
    (hlaw : τ.map (fun xyw => (xyw.1, xyw.2.2)) = μ.prod η) :
    (component τ μ η π ψ E F).map (fun xyw => (xyw.1, xyw.2.2)) =
      (originalComponent μ π E).prod (complementaryComponent η ψ F) := by
  exact normalized_restrict_map_pair τ μ η _ _ measurable_fst
    (measurable_snd.comp measurable_snd) hlaw (π ⁻¹' E) (ψ ⁻¹' F)
    (hπ hE) (hψ hF) _ _ (ENNReal.inv_ne_top.mpr hEn) (ENNReal.inv_ne_top.mpr hFn)

include hπ hψ hE hF hEn hFn in
theorem component_probability
    (hlaw : τ.map (fun xyw => (xyw.1, xyw.2.2)) = μ.prod η) :
    IsProbabilityMeasure (component τ μ η π ψ E F) := by
  letI := originalComponent_probability μ π hπ E hE hEn
  letI := complementaryComponent_probability η ψ hψ F hF hFn
  have h := component_first_complementary τ μ η π ψ hπ hψ E F hE hF hEn hFn hlaw
  constructor
  have hh := congrArg (fun ρ : Measure (X × W) => ρ univ) h
  have hm : Measurable (fun xyw : X × (X × W) => (xyw.1, xyw.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ] at hh
  exact hh.trans (measure_univ)

include hπ hψ hE hF hEn hFn in
theorem component_first
    (hlaw : τ.map (fun xyw => (xyw.1, xyw.2.2)) = μ.prod η) :
    (component τ μ η π ψ E F).map Prod.fst = originalComponent μ π E := by
  letI := complementaryComponent_probability η ψ hψ F hF hFn
  have h := congrArg (fun ρ : Measure (X × W) => ρ.map Prod.fst)
    (component_first_complementary τ μ η π ψ hπ hψ E F hE hF hEn hFn hlaw)
  have hm : Measurable (fun xyw : X × (X × W) => (xyw.1, xyw.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [Measure.map_map measurable_fst hm, Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h

include hπ hψ hE hF hEn hFn in
theorem component_second_complementary
    (hlaw : τ.map Prod.snd = μ.prod η)
    (hsame : ∀ᵐ xyw ∂τ, π xyw.1 = π xyw.2.1) :
    (component τ μ η π ψ E F).map Prod.snd =
      (originalComponent μ π E).prod (complementaryComponent η ψ F) := by
  have hset : {xyw : X × (X × W) | π xyw.1 ∈ E ∧ ψ xyw.2.2 ∈ F} =ᵐ[τ]
      Prod.snd ⁻¹' ((π ⁻¹' E) ×ˢ (ψ ⁻¹' F)) := by
    filter_upwards [hsame] with xyw hxyw
    simp only [mem_setOf_eq, mem_preimage, mem_prod, hxyw]
  unfold component
  rw [Measure.restrict_congr_set hset, Measure.map_smul _ measurable_snd.aemeasurable,
    ← Measure.restrict_map measurable_snd ((hπ hE).prod (hψ hF)), hlaw,
    ← Measure.prod_restrict]
  unfold originalComponent complementaryComponent
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

section RelativeSquare

variable [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace Z] [Nonempty Z]

include hπ hψ hE hF hEn hFn in
theorem component_original_pair
    (hlaw : τ.map (fun xyw => ((xyw.1, xyw.2.1), ψ xyw.2.2)) =
      (relativeJoining μ μ π π).prod (η.map ψ)) :
    letI := originalComponent_probability μ π hπ E hE hEn
    (component τ μ η π ψ E F).map (fun xyw => (xyw.1, xyw.2.1)) =
      relativeJoining (originalComponent μ π E) (originalComponent μ π E) π π := by
  let γ := relativeJoining μ μ π π
  let c := ((μ.map π) E)⁻¹
  let d := ((η.map ψ) F)⁻¹
  have hc : c ≠ ∞ := ENNReal.inv_ne_top.mpr hEn
  have hd : d ≠ ∞ := ENNReal.inv_ne_top.mpr hFn
  haveI : IsProbabilityMeasure (η.map ψ) :=
    inferInstance
  haveI : IsProbabilityMeasure (d • (η.map ψ).restrict F) :=
    normalized_restrict_probability (η.map ψ) F hFn
  haveI : IsProbabilityMeasure (originalComponent μ π E) :=
    originalComponent_probability μ π hπ E hE hEn
  haveI : IsProbabilityMeasure (c • μ.restrict (π ⁻¹' E)) :=
    originalComponent_probability μ π hπ E hE hEn
  have hpair : Measurable (fun xyw : X × (X × W) => (xyw.1, xyw.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hw : Measurable (fun xyw : X × (X × W) => ψ xyw.2.2) :=
    hψ.comp (measurable_snd.comp measurable_snd)
  have h := normalized_restrict_map_pair τ γ (η.map ψ) _ _ hpair hw hlaw
    ((fun xy : X × X => π xy.1) ⁻¹' E) F ((hπ.comp measurable_fst) hE) hF c d hc hd
  have hf := congrArg (fun ρ : Measure ((X × X) × P) => ρ.map Prod.fst) h
  rw [Measure.map_map measurable_fst (hpair.prodMk hw), Measure.map_fst_prod,
    measure_univ, one_smul] at hf
  change (component τ μ η π ψ E F).map (fun xyw => (xyw.1, xyw.2.1)) =
    c • γ.restrict ((fun xy : X × X => π xy.1) ⁻¹' E) at hf
  rw [hf]
  exact (relativeJoining_scaled_restrict μ π hπ E hE c hc).symm

include hπ hψ in
theorem same_base_of_original_pair_base_product
    (hlaw : τ.map (fun xyw => ((xyw.1, xyw.2.1), ψ xyw.2.2)) =
      (relativeJoining μ μ π π).prod (η.map ψ)) :
    ∀ᵐ xyw ∂τ, π xyw.1 = π xyw.2.1 := by
  haveI : IsProbabilityMeasure (η.map ψ) :=
    inferInstance
  have hpair : Measurable (fun xyw : X × (X × W) => (xyw.1, xyw.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hw : Measurable (fun xyw : X × (X × W) => ψ xyw.2.2) :=
    hψ.comp (measurable_snd.comp measurable_snd)
  have hAA := congrArg (fun ρ : Measure ((X × X) × P) => ρ.map Prod.fst) hlaw
  rw [Measure.map_map measurable_fst (hpair.prodMk hw), Measure.map_fst_prod,
    measure_univ, one_smul] at hAA
  have hs : ∀ᵐ xy ∂τ.map (fun xyw => (xyw.1, xyw.2.1)), π xy.1 = π xy.2 := by
    change τ.map (fun xyw => (xyw.1, xyw.2.1)) = relativeJoining μ μ π π at hAA
    rw [hAA]
    exact relativeJoining_ae_same_fibre μ μ π π hπ hπ rfl
  exact (ae_map_iff hpair.aemeasurable
    (measurableSet_eq_fun (hπ.comp measurable_fst) (hπ.comp measurable_snd))).mp hs

include hπ hψ hE hF hEn hFn in
theorem component_marginal_laws
    (hYW : τ.map Prod.snd = μ.prod η)
    (hAW : τ.map (fun xyw => (xyw.1, xyw.2.2)) = μ.prod η)
    (hAAW : τ.map (fun xyw => ((xyw.1, xyw.2.1), ψ xyw.2.2)) =
      (relativeJoining μ μ π π).prod (η.map ψ)) :
    letI := originalComponent_probability μ π hπ E hE hEn
    (component τ μ η π ψ E F).map Prod.fst = originalComponent μ π E ∧
    (component τ μ η π ψ E F).map Prod.snd =
      (originalComponent μ π E).prod (complementaryComponent η ψ F) ∧
    (component τ μ η π ψ E F).map (fun xyw => (xyw.1, xyw.2.1)) =
      relativeJoining (originalComponent μ π E) (originalComponent μ π E) π π ∧
    (component τ μ η π ψ E F).map (fun xyw => (xyw.1, xyw.2.2)) =
      (originalComponent μ π E).prod (complementaryComponent η ψ F) := by
  refine ⟨component_first τ μ η π ψ hπ hψ E F hE hF hEn hFn hAW,
    component_second_complementary τ μ η π ψ hπ hψ E F hE hF hEn hFn hYW ?_,
    component_original_pair τ μ η π ψ hπ hψ E F hE hF hEn hFn hAAW,
    component_first_complementary τ μ η π ψ hπ hψ E F hE hF hEn hFn hAW⟩
  exact same_base_of_original_pair_base_product τ μ η π ψ hπ hψ hAAW

end RelativeSquare

include hπ hψ hE hF in
theorem component_measurePreserving
    (U : X ≃ᵐ X) (R : W ≃ᵐ W) (S : Z ≃ᵐ Z) (V : P ≃ᵐ P)
    (hτ : MeasurePreserving (U.prodCongr (U.prodCongr R)) τ τ)
    (hπU : Function.Semiconj π U S) (hψR : Function.Semiconj ψ R V)
    (hEinv : S ⁻¹' E = E) (hFinv : V ⁻¹' F = F) :
    MeasurePreserving (U.prodCongr (U.prodCongr R))
      (component τ μ η π ψ E F) (component τ μ η π ψ E F) := by
  let A : Set (X × (X × W)) := {xyw | π xyw.1 ∈ E ∧ ψ xyw.2.2 ∈ F}
  have hA : MeasurableSet A :=
    ((hπ.comp measurable_fst) hE).inter
      ((hψ.comp (measurable_snd.comp measurable_snd)) hF)
  have hi : (U.prodCongr (U.prodCongr R)) ⁻¹' A = A := by
    ext xyw
    change (π (U xyw.1) ∈ E ∧ ψ (R xyw.2.2) ∈ F) ↔ _
    rw [hπU xyw.1, hψR xyw.2.2]
    change (xyw.1 ∈ π ⁻¹' (S ⁻¹' E) ∧ xyw.2.2 ∈ ψ ⁻¹' (V ⁻¹' F)) ↔ _
    rw [hEinv, hFinv]
    rfl
  have hr := hτ.restrict_preimage hA
  rw [hi] at hr
  exact hr.smul_measure _

section KernelLaws

variable [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Z] [Nonempty Z]

include hπ hψ hE hF hEn hFn in
theorem component_kernel_laws
    (hYW : τ.map Prod.snd = μ.prod η)
    (hAW : τ.map (fun xyw => (xyw.1, xyw.2.2)) = μ.prod η)
    (hAAW : τ.map (fun xyw => ((xyw.1, xyw.2.1), ψ xyw.2.2)) =
      (relativeJoining μ μ π π).prod (η.map ψ)) :
    letI := originalComponent_probability μ π hπ E hE hEn
    letI := complementaryComponent_probability η ψ hψ F hF hFn
    letI := component_probability τ μ η π ψ hπ hψ E F hE hF hEn hFn hAW
    joiningKernel (component τ μ η π ψ E F) ∘ₘ originalComponent μ π E =
      (originalComponent μ π E).prod (complementaryComponent η ψ F) ∧
      (∀ᵐ x ∂originalComponent μ π E,
        (joiningKernel (component τ μ η π ψ E F) x).fst =
          conditionalLaw (originalComponent μ π E) π (π x)) ∧
      (∀ᵐ x ∂originalComponent μ π E,
        (joiningKernel (component τ μ η π ψ E F) x).map Prod.snd =
          complementaryComponent η ψ F) ∧
      (∀ᵐ z ∂(originalComponent μ π E).map π,
        joiningKernel (component τ μ η π ψ E F) ∘ₘ
          conditionalLaw (originalComponent μ π E) π z =
          (conditionalLaw (originalComponent μ π E) π z).prod
            (complementaryComponent η ψ F)) := by
  letI := originalComponent_probability μ π hπ E hE hEn
  letI := complementaryComponent_probability η ψ hψ F hF hFn
  letI := component_probability τ μ η π ψ hπ hψ E F hE hF hEn hFn hAW
  obtain ⟨hA, hYW', hAA, hAW'⟩ :=
    component_marginal_laws τ μ η π ψ hπ hψ E F hE hF hEn hFn hYW hAW hAAW
  exact joiningKernel_component_laws (component τ μ η π ψ E F)
    (originalComponent μ π E) (complementaryComponent η ψ F) π hπ hA hYW' hAA hAW'

end KernelLaws

end Probability

end LinearPointwiseFull.JoiningComponents

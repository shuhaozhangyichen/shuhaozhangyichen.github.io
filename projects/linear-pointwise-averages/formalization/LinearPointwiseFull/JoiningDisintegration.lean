module

public import LinearPointwiseFull.SquarePairwise

/-!
# The conditional kernel of an actual joining

The kernel is Mathlib's regular conditional distribution.  Its marginal,
reconstruction, and equivariance identities are proved from the joining's
actual pushforward laws; no kernel with these properties is postulated.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory
open LinearPointwiseFull.ConditionalJoinings
open LinearPointwiseFull.ConditionalBessel

namespace LinearPointwiseFull.JoiningDisintegration

variable {X Y V : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace V]
  [StandardBorelSpace Y] [Nonempty Y]

noncomputable def joiningKernel (τ : Measure (X × Y)) [IsFiniteMeasure τ] : Kernel X Y :=
  condDistrib Prod.snd Prod.fst τ

instance joiningKernel_markov (τ : Measure (X × Y)) [IsFiniteMeasure τ] :
    IsMarkovKernel (joiningKernel τ) := by
  unfold joiningKernel
  infer_instance

theorem joiningKernel_reconstruct (τ : Measure (X × Y)) [IsFiniteMeasure τ]
    (μ : Measure X) (hfst : τ.map Prod.fst = μ) :
    μ ⊗ₘ joiningKernel τ = τ := by
  rw [← hfst, joiningKernel,
    compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable]
  exact Measure.map_id

theorem joiningKernel_comp (τ : Measure (X × Y)) [IsFiniteMeasure τ]
    (μ : Measure X) (hfst : τ.map Prod.fst = μ) :
    joiningKernel τ ∘ₘ μ = τ.map Prod.snd := by
  rw [← hfst, joiningKernel]
  exact condDistrib_comp_map measurable_fst.aemeasurable measurable_snd.aemeasurable

theorem joiningKernel_map [StandardBorelSpace V] [Nonempty V]
    (τ : Measure (X × Y)) [IsFiniteMeasure τ]
    (μ : Measure X) (hfst : τ.map Prod.fst = μ)
    (F : Y → V) (hF : Measurable F) (J : Kernel X V) [IsFiniteKernel J]
    (hjoint : τ.map (fun xy => (xy.1, F xy.2)) = μ ⊗ₘ J) :
    (joiningKernel τ).map F =ᵐ[μ] J := by
  have hm := condDistrib_comp (μ := τ) (X := Prod.fst) (Y := Prod.snd)
    measurable_fst.aemeasurable measurable_snd.aemeasurable hF
  have hu := condDistrib_ae_eq_of_measure_eq_compProd
    (μ := τ) (X := Prod.fst) (Y := F ∘ Prod.snd)
    measurable_fst.aemeasurable (hF.comp measurable_snd).aemeasurable
    (κ := J) (by simpa only [hfst, Function.comp_apply] using hjoint)
  rw [hfst] at hm hu
  exact hm.symm.trans hu

theorem joiningKernel_equivariant
    (τ : Measure (X × Y)) [IsFiniteMeasure τ]
    (μ : Measure X) [IsFiniteMeasure μ] (hfst : τ.map Prod.fst = μ)
    (U : X ≃ᵐ X) (V : Y ≃ᵐ Y)
    (hμ : MeasurePreserving U μ μ)
    (hτ : MeasurePreserving (U.prodCongr V) τ τ) :
    ∀ᵐ x ∂μ, joiningKernel τ (U x) = (joiningKernel τ x).map V := by
  have htransport := map_compProd_equiv μ (joiningKernel τ) U V V.measurable
  rw [joiningKernel_reconstruct τ μ hfst, hμ.map_eq] at htransport
  change τ.map (U.prodCongr V) = _ at htransport
  rw [hτ.map_eq] at htransport
  have hcond := condDistrib_ae_eq_of_measure_eq_compProd
    (μ := τ) (X := Prod.fst) (Y := Prod.snd)
    measurable_fst.aemeasurable measurable_snd.aemeasurable
    (κ := ((joiningKernel τ).map V).comap U.symm U.symm.measurable) (by
      change τ.map id = _
      rw [Measure.map_id, hfst]
      exact htransport)
  rw [hfst] at hcond
  have hcondU := hμ.quasiMeasurePreserving.ae hcond
  filter_upwards [hcondU] with x hx
  simpa only [joiningKernel, Kernel.comap_apply, U.symm_apply_apply,
    Kernel.map_apply _ V.measurable] using hx

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem integerIterate_prodCongr (U : X ≃ᵐ X) (V : Y ≃ᵐ Y) (n : ℤ) :
    integerIterate (U.prodCongr V) n =
      Prod.map (integerIterate U n) (integerIterate V n) := by
  funext xy
  apply Prod.ext
  · exact factor_semiconj_integer Prod.fst (U.prodCongr V) U (fun _ => rfl) n xy
  · exact factor_semiconj_integer Prod.snd (U.prodCongr V) V (fun _ => rfl) n xy

theorem integerIterate_power (U : X ≃ᵐ X) (a n : ℤ) :
    integerIterate (integerMeasurableEquiv U a) n = integerIterate U (a * n) := by
  simp only [integerIterate_eq_zpow]
  change ⇑(((U.toEquiv : Equiv.Perm X) ^ a) ^ n) = ⇑((U.toEquiv : Equiv.Perm X) ^ (a * n))
  rw [zpow_mul]

theorem joiningKernel_equivariant_integer
    (τ : Measure (X × Y)) [IsFiniteMeasure τ]
    (μ : Measure X) [IsFiniteMeasure μ] (hfst : τ.map Prod.fst = μ)
    (U : X ≃ᵐ X) (V : Y ≃ᵐ Y)
    (hμ : MeasurePreserving U μ μ)
    (hτ : MeasurePreserving (U.prodCongr V) τ τ) (n : ℤ) :
    ∀ᵐ x ∂μ, joiningKernel τ (integerIterate U n x) =
      (joiningKernel τ x).map (integerIterate V n) := by
  have hμn : MeasurePreserving (integerMeasurableEquiv U n) μ μ := by
    simpa only [coe_integerMeasurableEquiv] using measurePreserving_integerIterate U hμ n
  have hτn : MeasurePreserving
      ((integerMeasurableEquiv U n).prodCongr (integerMeasurableEquiv V n)) τ τ := by
    change MeasurePreserving (Prod.map (integerMeasurableEquiv U n)
      (integerMeasurableEquiv V n)) τ τ
    simpa only [integerIterate_prodCongr, coe_integerMeasurableEquiv] using
      measurePreserving_integerIterate (U.prodCongr V) hτ n
  simpa only [coe_integerMeasurableEquiv] using joiningKernel_equivariant
    τ μ hfst (integerMeasurableEquiv U n) (integerMeasurableEquiv V n) hμn hτn

section FibreProduct

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace W] [Nonempty W]

omit [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace W] [Nonempty W] in
theorem product_map_factor (μ : Measure X) (η : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (π : X → Z) (hπ : Measurable π) :
    (μ.prod η).map (fun yw : X × W => π yw.1) = μ.map π := by
  change (μ.prod η).map (π ∘ Prod.fst) = _
  rw [← Measure.map_map hπ measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]

omit [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace W] [Nonempty W] in
theorem conditionalLaw_product_reconstruct
    (μ : Measure X) (η : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (π : X → Z) (hπ : Measurable π) :
    μ.map π ⊗ₘ (conditionalLaw μ π ×ₖ Kernel.const Z η) =
      (μ.prod η).map (fun yw : X × W => (π yw.1, yw)) := by
  apply Measure.ext_prod₃
  intro r s t hr hs ht
  rw [Measure.compProd_apply_prod hr (hs.prod ht),
    Measure.map_apply (f := fun yw : X × W => (π yw.1, yw))
      ((hπ.comp measurable_fst).prodMk measurable_id) (hr.prod (hs.prod ht))]
  simp only [Kernel.prod_apply_prod, Kernel.const_apply]
  rw [lintegral_mul_const _ ((conditionalLaw μ π).measurable_coe hs)]
  have hcond := congrArg (fun ν : Measure (Z × X) => ν (r ×ˢ s))
    (conditionalLaw_reconstruct μ π hπ)
  rw [Measure.compProd_apply_prod hr hs,
    Measure.map_apply (f := fun x : X => (π x, x))
      (hπ.prodMk measurable_id) (hr.prod hs)] at hcond
  rw [hcond]
  have heq : (fun yw : X × W => (π yw.1, yw)) ⁻¹' (r ×ˢ (s ×ˢ t)) =
      ((fun x => (π x, x)) ⁻¹' (r ×ˢ s)) ×ˢ t := by
    ext yw
    simp only [mem_preimage, mem_prod, and_assoc]
  rw [heq]
  exact (Measure.prod_prod _ _).symm

omit [StandardBorelSpace W] [Nonempty W] in
theorem kernel_ae_same_factor
    (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (hπ : Measurable π)
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (hfst : ∀ᵐ x ∂μ, (K x).fst = conditionalLaw μ π (π x)) :
    ∀ᵐ x ∂μ, ∀ᵐ yw ∂K x, π yw.1 = π x := by
  have hfibre := ae_of_ae_map hπ.aemeasurable (conditionalLaw_ae_fibre μ π hπ)
  filter_upwards [hfst, hfibre] with x hx hxfibre
  rw [← hx, Measure.fst] at hxfibre
  exact (ae_map_iff measurable_fst.aemeasurable
    (measurableSet_eq_fun hπ measurable_const)).mp hxfibre

/-- The fibrewise product reconstruction is forced by the global product
law and the actual first conditional marginal. -/
theorem kernel_comp_conditionalLaw_product
    (μ : Measure X) (η : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (π : X → Z) (hπ : Measurable π)
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (hglob : K ∘ₘ μ = μ.prod η)
    (hfst : ∀ᵐ x ∂μ, (K x).fst = conditionalLaw μ π (π x)) :
    ∀ᵐ z ∂μ.map π, K ∘ₘ conditionalLaw μ π z =
      (conditionalLaw μ π z).prod η := by
  let H := conditionalLaw μ π
  let P : X × W → Z × (X × W) := fun yw => (π yw.1, yw)
  have hP : Measurable P := (hπ.comp measurable_fst).prodMk measurable_id
  have hgraph : μ.map π ⊗ₘ (K ∘ₖ H) = (μ.prod η).map P := by
    calc
      μ.map π ⊗ₘ (K ∘ₖ H) = (Kernel.id ∥ₖ K) ∘ₘ (μ.map π ⊗ₘ H) :=
        Measure.parallelComp_comp_compProd.symm
      _ = (Kernel.id ∥ₖ K) ∘ₘ (μ.map (fun x => (π x, x))) := by
        rw [conditionalLaw_reconstruct μ π hπ]
      _ = ((Kernel.id ∥ₖ K).comap (fun x => (π x, x))
          (hπ.prodMk measurable_id)) ∘ₘ μ := by
        rw [← Measure.deterministic_comp_eq_map (f := fun x : X => (π x, x))
          (hπ.prodMk measurable_id),
          Measure.comp_assoc, Kernel.comp_deterministic_eq_comap]
      _ = (K.map P) ∘ₘ μ := by
        apply Measure.comp_congr
        filter_upwards [kernel_ae_same_factor μ π hπ K hfst] with x hx
        rw [Kernel.comap_apply, Kernel.parallelComp_apply, Kernel.id_apply,
          Kernel.map_apply _ hP, Measure.dirac_prod]
        apply Measure.map_congr
        filter_upwards [hx] with yw hyw
        exact Prod.ext hyw.symm rfl
      _ = (K ∘ₘ μ).map P := (Measure.map_comp μ K hP).symm
      _ = (μ.prod η).map P := by rw [hglob]
  have hbase := product_map_factor μ η π hπ
  have hleft := conditionalLaw_unique (μ.prod η) (fun yw : X × W => π yw.1)
    (hπ.comp measurable_fst) (K ∘ₖ H) (by
      rw [hbase]
      exact hgraph.symm)
  have hright := conditionalLaw_unique (μ.prod η) (fun yw : X × W => π yw.1)
    (hπ.comp measurable_fst) (H ×ₖ Kernel.const Z η) (by
      rw [hbase]
      exact (conditionalLaw_product_reconstruct μ η π hπ).symm)
  rw [hbase] at hleft hright
  filter_upwards [hleft.symm.trans hright] with z hz
  simpa only [Kernel.comp_apply, Kernel.prod_apply, Kernel.const_apply, H] using hz

theorem joiningKernel_component_laws
    (τ : Measure (X × (X × W))) [IsProbabilityMeasure τ]
    (μ : Measure X) (η : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (π : X → Z) (hπ : Measurable π)
    (hA : τ.map Prod.fst = μ)
    (hYW : τ.map Prod.snd = μ.prod η)
    (hAA : τ.map (fun xyw => (xyw.1, xyw.2.1)) = relativeJoining μ μ π π)
    (hAW : τ.map (fun xyw => (xyw.1, xyw.2.2)) = μ.prod η) :
    joiningKernel τ ∘ₘ μ = μ.prod η ∧
      (∀ᵐ x ∂μ, (joiningKernel τ x).fst = conditionalLaw μ π (π x)) ∧
      (∀ᵐ x ∂μ, (joiningKernel τ x).map Prod.snd = η) ∧
      (∀ᵐ z ∂μ.map π, joiningKernel τ ∘ₘ conditionalLaw μ π z =
        (conditionalLaw μ π z).prod η) := by
  have hglob : joiningKernel τ ∘ₘ μ = μ.prod η :=
    (joiningKernel_comp τ μ hA).trans hYW
  have hfirst := joiningKernel_map τ μ hA Prod.fst measurable_fst
    ((conditionalLaw μ π).comap π hπ)
    (hAA.trans (SquarePairwise.compProd_conditionalLaw_eq_relativeJoining μ π hπ).symm)
  have hfst : ∀ᵐ x ∂μ, (joiningKernel τ x).fst = conditionalLaw μ π (π x) := by
    filter_upwards [hfirst] with x hx
    simpa only [Kernel.map_apply _ measurable_fst, Kernel.comap_apply, Measure.fst] using hx
  have hsecond := joiningKernel_map τ μ hA Prod.snd measurable_snd
    (Kernel.const X η) (by simpa only [Measure.compProd_const] using hAW)
  have hsnd : ∀ᵐ x ∂μ, (joiningKernel τ x).map Prod.snd = η := by
    filter_upwards [hsecond] with x hx
    simpa only [Kernel.map_apply _ measurable_snd, Kernel.const_apply] using hx
  exact ⟨hglob, hfst, hsnd,
    kernel_comp_conditionalLaw_product μ η π hπ (joiningKernel τ) hglob hfst⟩

end FibreProduct

end LinearPointwiseFull.JoiningDisintegration

module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

@[expose] public section

/-!
# Relative independent joinings from actual measures

The conditional kernels here are Mathlib's regular conditional distributions
of the identity map over a measurable factor. They are not postulated data.
The product construction therefore starts with actual measures and factor maps.
Standard Borel hypotheses are local to this disintegration construction; this
module does not restrict the target of the manuscript's main theorem.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

namespace LinearPointwiseFull.ConditionalJoinings

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

section ConditionalLaw

variable [StandardBorelSpace X] [Nonempty X]
variable (μ : Measure X) [IsFiniteMeasure μ] (p : X → Z)

/-- The actual conditional distribution of a point over its factor value. -/
noncomputable def conditionalLaw : Kernel Z X := condDistrib id p μ

instance conditionalLaw_markov : IsMarkovKernel (conditionalLaw μ p) := by
  unfold conditionalLaw
  infer_instance

theorem conditionalLaw_reconstruct (hp : Measurable p) :
    μ.map p ⊗ₘ conditionalLaw μ p = μ.map (fun x => (p x, x)) := by
  exact compProd_map_condDistrib hp.aemeasurable aemeasurable_id

theorem conditionalLaw_comp (hp : Measurable p) :
    conditionalLaw μ p ∘ₘ μ.map p = μ := by
  simpa [conditionalLaw] using condDistrib_comp_map hp.aemeasurable
    (aemeasurable_id : AEMeasurable (id : X → X) μ)

/-- Uniqueness is equality of measures on one common conull set, not a
different null set for each measurable test set. -/
theorem conditionalLaw_unique (hp : Measurable p) (κ : Kernel Z X)
    [IsFiniteKernel κ]
    (hκ : μ.map (fun x => (p x, x)) = μ.map p ⊗ₘ κ) :
    conditionalLaw μ p =ᵐ[μ.map p] κ :=
  condDistrib_ae_eq_of_measure_eq_compProd hp.aemeasurable aemeasurable_id hκ

theorem measurable_conditionalLaw_apply {s : Set X} (hs : MeasurableSet s) :
    Measurable (fun z => conditionalLaw μ p z s) :=
  Kernel.measurable_coe _ hs

theorem stronglyMeasurable_conditionalLaw_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun z => ∫ x, f x ∂conditionalLaw μ p z) :=
  hf.integral_kernel

theorem conditionalLaw_condExp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hp : Measurable p) {f : X → E}
    (hf : Integrable f μ) :
    μ[f | (inferInstance : MeasurableSpace Z).comap p] =ᵐ[μ]
      fun x => ∫ y, f y ∂conditionalLaw μ p (p x) :=
  condExp_ae_eq_integral_condDistrib_id hp hf

/-- The conditional distribution is supported on the actual factor fibre. -/
theorem conditionalLaw_map_factor [StandardBorelSpace Z] [Nonempty Z]
    (hp : Measurable p) :
    ∀ᵐ z ∂μ.map p, (conditionalLaw μ p z).map p = Measure.dirac z := by
  have h₁ := condDistrib_comp (μ := μ) (X := p) (Y := (id : X → X))
    hp.aemeasurable aemeasurable_id hp
  have h₂ := condDistrib_self (μ := μ) hp.aemeasurable
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  simpa [conditionalLaw, Kernel.map_apply, Kernel.id_apply, hp, Function.comp_def]
    using hz₁.symm.trans hz₂

theorem conditionalLaw_ae_fibre [StandardBorelSpace Z] [Nonempty Z]
    (hp : Measurable p) :
    ∀ᵐ z ∂μ.map p, ∀ᵐ x ∂conditionalLaw μ p z, p x = z := by
  filter_upwards [conditionalLaw_map_factor μ p hp] with z hz
  apply (ae_map_iff hp.aemeasurable (measurableSet_singleton z)).mp
  rw [hz]
  exact (ae_dirac_iff (measurableSet_singleton z)).2 (Set.mem_singleton z)

end ConditionalLaw

section RelativeProduct

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
variable (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable (p : X → Z) (q : Y → Z)

/-- At each base point, independently sample the two actual conditional laws. -/
noncomputable def relativeKernel : Kernel Z (X × Y) :=
  conditionalLaw μ p ×ₖ conditionalLaw ν q

instance relativeKernel_markov : IsMarkovKernel (relativeKernel μ ν p q) := by
  unfold relativeKernel
  infer_instance

/-- The relative product on the two original spaces, using the first base law.
The common-base hypothesis is required in the right-marginal theorem. -/
noncomputable def relativeJoining : Measure (X × Y) :=
  relativeKernel μ ν p q ∘ₘ μ.map p

/-- The same construction retaining its base coordinate. -/
noncomputable def relativeJoiningWithBase : Measure (Z × (X × Y)) :=
  μ.map p ⊗ₘ relativeKernel μ ν p q

instance relativeJoining_finite : IsFiniteMeasure (relativeJoining μ ν p q) := by
  unfold relativeJoining
  infer_instance

instance relativeJoiningWithBase_finite :
    IsFiniteMeasure (relativeJoiningWithBase μ ν p q) := by
  unfold relativeJoiningWithBase
  infer_instance

theorem relativeKernel_apply (z : Z) :
    relativeKernel μ ν p q z =
      (conditionalLaw μ p z).prod (conditionalLaw ν q z) :=
  Kernel.prod_apply _ _ _

theorem relativeKernel_apply_rectangle (z : Z) (s : Set X) (t : Set Y) :
    relativeKernel μ ν p q z (s ×ˢ t) =
      conditionalLaw μ p z s * conditionalLaw ν q z t :=
  Kernel.prod_apply_prod

theorem relativeJoining_fst (hp : Measurable p) :
    (relativeJoining μ ν p q).fst = μ := by
  rw [relativeJoining, Measure.fst, Measure.map_comp _ _ measurable_fst,
    ← Kernel.fst_eq, relativeKernel, Kernel.fst_prod]
  exact conditionalLaw_comp μ p hp

theorem relativeJoining_snd (hq : Measurable q) (hbase : μ.map p = ν.map q) :
    (relativeJoining μ ν p q).snd = ν := by
  rw [relativeJoining, Measure.snd, Measure.map_comp _ _ measurable_snd,
    ← Kernel.snd_eq, relativeKernel, Kernel.snd_prod, hbase]
  exact conditionalLaw_comp ν q hq

theorem relativeJoiningWithBase_fst :
    (relativeJoiningWithBase μ ν p q).fst = μ.map p :=
  Measure.fst_compProd _ _

theorem relativeJoiningWithBase_snd :
    (relativeJoiningWithBase μ ν p q).snd = relativeJoining μ ν p q :=
  Measure.snd_compProd _ _

theorem relativeJoining_isProbabilityMeasure [IsProbabilityMeasure μ]
    (hp : Measurable p) : IsProbabilityMeasure (relativeJoining μ ν p q) := by
  let : IsProbabilityMeasure (μ.map p) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  unfold relativeJoining
  infer_instance

theorem relativeJoiningWithBase_isProbabilityMeasure [IsProbabilityMeasure μ]
    (hp : Measurable p) : IsProbabilityMeasure (relativeJoiningWithBase μ ν p q) := by
  let : IsProbabilityMeasure (μ.map p) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  unfold relativeJoiningWithBase
  infer_instance

theorem relativeJoining_rectangle {s : Set X} {t : Set Y}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    relativeJoining μ ν p q (s ×ˢ t) =
      ∫⁻ z, conditionalLaw μ p z s * conditionalLaw ν q z t ∂μ.map p := by
  rw [relativeJoining, Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _)]
  simp_rw [relativeKernel_apply_rectangle]

theorem relativeJoiningWithBase_rectangle {r : Set Z} {s : Set X} {t : Set Y}
    (hr : MeasurableSet r) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    relativeJoiningWithBase μ ν p q (r ×ˢ (s ×ˢ t)) =
      ∫⁻ z in r, conditionalLaw μ p z s * conditionalLaw ν q z t ∂μ.map p := by
  rw [relativeJoiningWithBase, Measure.compProd_apply_prod hr (hs.prod ht)]
  simp_rw [relativeKernel_apply_rectangle]

theorem measurable_relativeKernel_apply {s : Set (X × Y)} (hs : MeasurableSet s) :
    Measurable (fun z => relativeKernel μ ν p q z s) :=
  Kernel.measurable_coe _ hs

theorem relativeKernel_integral_mul {𝕜 : Type*} [RCLike 𝕜]
    (f : X → 𝕜) (g : Y → 𝕜) (z : Z) :
    ∫ xy, f xy.1 * g xy.2 ∂relativeKernel μ ν p q z =
      (∫ x, f x ∂conditionalLaw μ p z) * (∫ y, g y ∂conditionalLaw ν q z) := by
  rw [relativeKernel_apply]
  exact integral_prod_mul f g

theorem relativeJoiningWithBase_integral_mul {𝕜 : Type*} [RCLike 𝕜]
    (f : X → 𝕜) (g : Y → 𝕜)
    (hfg : Integrable (fun zxy : Z × (X × Y) => f zxy.2.1 * g zxy.2.2)
      (relativeJoiningWithBase μ ν p q)) :
    ∫ zxy, f zxy.2.1 * g zxy.2.2 ∂relativeJoiningWithBase μ ν p q =
      ∫ z, (∫ x, f x ∂conditionalLaw μ p z) * (∫ y, g y ∂conditionalLaw ν q z)
        ∂μ.map p := by
  rw [relativeJoiningWithBase, Measure.integral_compProd hfg]
  simp_rw [relativeKernel_integral_mul]

theorem relativeJoining_integral_mul {𝕜 : Type*} [RCLike 𝕜]
    (f : X → 𝕜) (g : Y → 𝕜)
    (hfg : Integrable (fun xy : X × Y => f xy.1 * g xy.2)
      (relativeJoining μ ν p q)) :
    ∫ xy, f xy.1 * g xy.2 ∂relativeJoining μ ν p q =
      ∫ z, (∫ x, f x ∂conditionalLaw μ p z) * (∫ y, g y ∂conditionalLaw ν q z)
        ∂μ.map p := by
  rw [relativeJoining, Measure.comp_eq_comp_const_apply] at hfg ⊢
  rw [Kernel.integral_comp hfg]
  simp_rw [Kernel.const_apply, relativeKernel_integral_mul]

/-- Disintegration of the constructed joint measure recovers the conditional
product as an equality of measures on one common conull set. -/
theorem relativeJoiningWithBase_condDistrib :
    condDistrib (Prod.snd : Z × (X × Y) → X × Y) Prod.fst
      (relativeJoiningWithBase μ ν p q) =ᵐ[μ.map p] relativeKernel μ ν p q := by
  have hfst : (relativeJoiningWithBase μ ν p q).map Prod.fst = μ.map p :=
    relativeJoiningWithBase_fst μ ν p q
  have h := condDistrib_ae_eq_of_measure_eq_compProd
    (μ := relativeJoiningWithBase μ ν p q)
    (X := (Prod.fst : Z × (X × Y) → Z)) (Y := Prod.snd)
    measurable_fst.aemeasurable measurable_snd.aemeasurable
    (κ := relativeKernel μ ν p q) (by
      change (relativeJoiningWithBase μ ν p q).map id = _
      rw [Measure.map_id, hfst]
      rfl)
  simpa only [hfst] using h

/-- The relative product has the actual conditional-expectation product
formula, in addition to its unconditional rectangle formula. -/
theorem relativeJoiningWithBase_condExp_mul {𝕜 : Type*} [RCLike 𝕜]
    {f : X → 𝕜} {g : Y → 𝕜} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g)
    (hfg : Integrable (fun zxy : Z × (X × Y) => f zxy.2.1 * g zxy.2.2)
      (relativeJoiningWithBase μ ν p q)) :
    (relativeJoiningWithBase μ ν p q)[fun zxy => f zxy.2.1 * g zxy.2.2 |
      (inferInstance : MeasurableSpace Z).comap Prod.fst]
      =ᵐ[relativeJoiningWithBase μ ν p q]
      fun zxy => (∫ x, f x ∂conditionalLaw μ p zxy.1) *
        (∫ y, g y ∂conditionalLaw ν q zxy.1) := by
  have hcd := relativeJoiningWithBase_condDistrib μ ν p q
  have hfst : (relativeJoiningWithBase μ ν p q).map Prod.fst = μ.map p :=
    relativeJoiningWithBase_fst μ ν p q
  rw [← hfst] at hcd
  have hcd' := ae_of_ae_map measurable_fst.aemeasurable hcd
  have hce := condExp_ae_eq_integral_condDistrib
    (μ := relativeJoiningWithBase μ ν p q)
    (X := (Prod.fst : Z × (X × Y) → Z)) (Y := Prod.snd)
    measurable_fst measurable_snd.aemeasurable
    ((hf.comp_measurable measurable_fst).mul (hg.comp_measurable measurable_snd)) hfg
  simp only [Pi.mul_apply, Function.comp_apply] at hce
  filter_upwards [hce, hcd'] with zxy hce' hcd''
  rw [hce', hcd'', relativeKernel_integral_mul]

theorem relativeJoiningWithBase_ae_fibres [StandardBorelSpace Z] [Nonempty Z]
    (hp : Measurable p) (hq : Measurable q) (hbase : μ.map p = ν.map q) :
    ∀ᵐ zxy ∂relativeJoiningWithBase μ ν p q,
      p zxy.2.1 = zxy.1 ∧ q zxy.2.2 = zxy.1 := by
  have hright := conditionalLaw_ae_fibre ν q hq
  rw [← hbase] at hright
  apply Measure.ae_compProd_of_ae_ae
    ((measurableSet_eq_fun (hp.comp measurable_snd.fst) measurable_fst).inter
      (measurableSet_eq_fun (hq.comp measurable_snd.snd) measurable_fst))
  filter_upwards [conditionalLaw_ae_fibre μ p hp, hright] with z hz₁ hz₂
  rw [relativeKernel_apply]
  apply (Measure.ae_prod_iff_ae_ae
    ((measurableSet_eq_fun (hp.comp measurable_fst) measurable_const).inter
      (measurableSet_eq_fun (hq.comp measurable_snd) measurable_const))).mpr
  filter_upwards [hz₁] with x hx
  filter_upwards [hz₂] with y hy
  exact ⟨hx, hy⟩

theorem relativeJoining_ae_same_fibre [StandardBorelSpace Z] [Nonempty Z]
    (hp : Measurable p) (hq : Measurable q) (hbase : μ.map p = ν.map q) :
    ∀ᵐ xy ∂relativeJoining μ ν p q, p xy.1 = q xy.2 := by
  rw [← relativeJoiningWithBase_snd μ ν p q, Measure.snd]
  apply (ae_map_iff measurable_snd.aemeasurable
    (measurableSet_eq_fun (hp.comp measurable_fst) (hq.comp measurable_snd))).mpr
  filter_upwards [relativeJoiningWithBase_ae_fibres μ ν p q hp hq hbase] with zxy hzxy
  exact hzxy.1.trans hzxy.2.symm

/-- The common base is an actual factor of the measure on the original pair. -/
theorem relativeJoining_map_factor (hp : Measurable p) :
    (relativeJoining μ ν p q).map (fun xy : X × Y => p xy.1) = μ.map p := by
  change (relativeJoining μ ν p q).map (p ∘ Prod.fst) = μ.map p
  rw [← Measure.map_map (f := (Prod.fst : X × Y → X)) (g := p) hp measurable_fst,
    ← Measure.fst, relativeJoining_fst μ ν p q hp]

/-- Recovering the retained base coordinate from the original first point
recovers the full joint measure, not just its one-coordinate marginals. -/
theorem relativeJoining_map_factor_pair [StandardBorelSpace Z] [Nonempty Z]
    (hp : Measurable p) (hq : Measurable q) (hbase : μ.map p = ν.map q) :
    (relativeJoining μ ν p q).map (fun xy : X × Y => (p xy.1, xy)) =
      relativeJoiningWithBase μ ν p q := by
  rw [← relativeJoiningWithBase_snd μ ν p q, Measure.snd,
    Measure.map_map (f := (Prod.snd : Z × (X × Y) → X × Y))
      (g := fun xy : X × Y => (p xy.1, xy))
      ((hp.comp measurable_fst).prodMk measurable_id) measurable_snd]
  calc
    (relativeJoiningWithBase μ ν p q).map
        ((fun xy : X × Y => (p xy.1, xy)) ∘ Prod.snd) =
        (relativeJoiningWithBase μ ν p q).map id := by
      apply Measure.map_congr
      filter_upwards [relativeJoiningWithBase_ae_fibres μ ν p q hp hq hbase]
        with zxy hzxy
      exact Prod.ext hzxy.1 rfl
    _ = relativeJoiningWithBase μ ν p q := Measure.map_id

/-- The original pair has the product of the two extracted conditional laws
as its own conditional law over the factor `p ∘ Prod.fst`. -/
theorem relativeJoining_conditionalLaw [StandardBorelSpace Z] [Nonempty Z]
    (hp : Measurable p) (hq : Measurable q) (hbase : μ.map p = ν.map q) :
    conditionalLaw (relativeJoining μ ν p q) (fun xy : X × Y => p xy.1)
      =ᵐ[μ.map p] relativeKernel μ ν p q := by
  have h := conditionalLaw_unique (relativeJoining μ ν p q)
    (fun xy : X × Y => p xy.1) (hp.comp measurable_fst)
    (relativeKernel μ ν p q) (by
      rw [relativeJoining_map_factor_pair μ ν p q hp hq hbase,
        relativeJoining_map_factor μ ν p q hp]
      rfl)
  simpa only [relativeJoining_map_factor μ ν p q hp] using h

/-- Conditional independence on the actual two-coordinate joining. -/
theorem relativeJoining_condExp_mul [StandardBorelSpace Z] [Nonempty Z]
    (hp : Measurable p) (hq : Measurable q) (hbase : μ.map p = ν.map q)
    {𝕜 : Type*} [RCLike 𝕜] (f : X → 𝕜) (g : Y → 𝕜)
    (hfg : Integrable (fun xy : X × Y => f xy.1 * g xy.2) (relativeJoining μ ν p q)) :
    (relativeJoining μ ν p q)[fun xy => f xy.1 * g xy.2 |
      (inferInstance : MeasurableSpace Z).comap (fun xy : X × Y => p xy.1)]
      =ᵐ[relativeJoining μ ν p q]
      fun xy => (∫ x, f x ∂conditionalLaw μ p (p xy.1)) *
        (∫ y, g y ∂conditionalLaw ν q (p xy.1)) := by
  have hce := conditionalLaw_condExp (relativeJoining μ ν p q)
    (fun xy : X × Y => p xy.1) (hp.comp measurable_fst) hfg
  have hκ := relativeJoining_conditionalLaw μ ν p q hp hq hbase
  rw [← relativeJoining_map_factor μ ν p q hp] at hκ
  have hκ' := ae_of_ae_map (hp.comp measurable_fst).aemeasurable hκ
  simp only [Function.comp_apply] at hκ'
  filter_upwards [hce, hκ'] with xy hxy hκxy
  rw [hxy, hκxy, relativeKernel_integral_mul]

/-- Measurability of the product of the conditional integrals. -/
theorem stronglyMeasurable_conditional_product {𝕜 : Type*} [RCLike 𝕜]
    {f : X → 𝕜} {g : Y → 𝕜} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun z => (∫ x, f x ∂conditionalLaw μ p z) *
      (∫ y, g y ∂conditionalLaw ν q z)) :=
  hf.integral_kernel.mul hg.integral_kernel

/-- Bounded measurable inputs satisfy the needed integrability hypothesis;
the conditional-independence formula does not assume that hypothesis as an
unverified property of the constructed joining. -/
theorem relativeJoining_condExp_mul_of_bound [StandardBorelSpace Z] [Nonempty Z]
    (hp : Measurable p) (hq : Measurable q) (hbase : μ.map p = ν.map q)
    {𝕜 : Type*} [RCLike 𝕜] {f : X → 𝕜} {g : Y → 𝕜}
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hfbound : ∀ x, ‖f x‖ ≤ C) (hgbound : ∀ y, ‖g y‖ ≤ D) :
    (relativeJoining μ ν p q)[fun xy => f xy.1 * g xy.2 |
      (inferInstance : MeasurableSpace Z).comap (fun xy : X × Y => p xy.1)]
      =ᵐ[relativeJoining μ ν p q]
      fun xy => (∫ x, f x ∂conditionalLaw μ p (p xy.1)) *
        (∫ y, g y ∂conditionalLaw ν q (p xy.1)) := by
  apply relativeJoining_condExp_mul μ ν p q hp hq hbase f g
  apply Integrable.of_bound
    ((hf.comp_measurable measurable_fst).mul
      (hg.comp_measurable measurable_snd)).aestronglyMeasurable (C * D)
  filter_upwards [] with xy
  simpa only [Pi.mul_apply, Function.comp_apply, norm_mul] using
    mul_le_mul (hfbound xy.1) (hgbound xy.2) (norm_nonneg _) hC

end RelativeProduct

section Transport

/-- Change variables in the base measure of a kernel composition. -/
theorem comp_comap_eq (η : Measure Z) (κ : Kernel Z X) (R : Z → Z)
    (hR : Measurable R) :
    κ.comap R hR ∘ₘ η = κ ∘ₘ η.map R := by
  rw [← Measure.deterministic_comp_eq_map hR, Measure.comp_assoc,
    Kernel.comp_deterministic_eq_comap]

/-- Transport of an actual disintegration under an invertible base change. -/
theorem map_compProd_equiv (η : Measure Z) [SFinite η] (κ : Kernel Z X)
    [IsSFiniteKernel κ] (R : Z ≃ᵐ Z) (T : X → X) (hT : Measurable T) :
    (η ⊗ₘ κ).map (Prod.map R T) =
      η.map R ⊗ₘ (κ.map T).comap R.symm R.symm.measurable := by
  rw [Measure.compProd_eq_comp_prod,
    Measure.map_comp _ _ (R.measurable.prodMap hT),
    Measure.compProd_eq_comp_prod,
    ← comp_comap_eq η (Kernel.id ×ₖ (κ.map T).comap R.symm R.symm.measurable)
      R R.measurable]
  apply Measure.comp_congr
  filter_upwards [] with z
  simp only [Kernel.map_apply _ (R.measurable.prodMap hT), Kernel.prod_apply,
    Kernel.id_apply, Kernel.comap_apply, Kernel.map_apply _ hT, R.symm_apply_apply]
  rw [← Measure.map_prod_map _ _ R.measurable hT, Measure.map_dirac' R.measurable]

/-- A measurable factor of a preserving transformation preserves its actual
pushforward measure. The intertwining relation may hold only almost everywhere. -/
theorem factor_measurePreserving (μ : Measure X) (p : X → Z) (hp : Measurable p)
    (T : X ≃ᵐ X) (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : ∀ᵐ x ∂μ, p (T x) = R (p x)) :
    MeasurePreserving R (μ.map p) (μ.map p) := by
  refine ⟨R.measurable, ?_⟩
  rw [Measure.map_map R.measurable hp]
  calc
    μ.map (R ∘ p) = μ.map (p ∘ T) := by
      apply Measure.map_congr
      filter_upwards [hfactor] with x hx
      exact hx.symm
    _ = (μ.map T).map p := (Measure.map_map hp T.measurable).symm
    _ = μ.map p := by rw [hT.map_eq]

variable [StandardBorelSpace X] [Nonempty X]

/-- Equivariance of the actual conditional measures, proved from uniqueness
of disintegration. Equality holds as measures on one conull base set. -/
theorem conditionalLaw_equivariant (μ : Measure X) [IsFiniteMeasure μ]
    (p : X → Z) (hp : Measurable p) (T : X ≃ᵐ X) (R : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ)
    (hfactor : ∀ᵐ x ∂μ, p (T x) = R (p x)) :
    ∀ᵐ z ∂μ.map p,
      conditionalLaw μ p (R z) = (conditionalLaw μ p z).map T := by
  have hR := factor_measurePreserving μ p hp T R hT hfactor
  have hgraph :
      (μ.map (fun x => (p x, x))).map (Prod.map R T) =
        μ.map (fun x => (p x, x)) := by
    rw [Measure.map_map (f := fun x : X => (p x, x))
      (g := Prod.map R T) (R.measurable.prodMap T.measurable) (hp.prodMk measurable_id)]
    calc
      μ.map ((Prod.map R T) ∘ (fun x => (p x, x))) =
          μ.map ((fun x => (p x, x)) ∘ T) := by
        apply Measure.map_congr
        filter_upwards [hfactor] with x hx
        exact Prod.ext hx.symm rfl
      _ = (μ.map T).map (fun x => (p x, x)) :=
        (Measure.map_map (f := (T : X → X)) (g := fun x : X => (p x, x))
          (hp.prodMk measurable_id) T.measurable).symm
      _ = μ.map (fun x => (p x, x)) := by rw [hT.map_eq]
  have htransport := map_compProd_equiv (μ.map p) (conditionalLaw μ p) R T T.measurable
  rw [conditionalLaw_reconstruct μ p hp, hgraph, hR.map_eq] at htransport
  have hcond := conditionalLaw_unique μ p hp _ htransport
  have hcondR := hR.quasiMeasurePreserving.ae hcond
  filter_upwards [hcondR] with z hz
  simpa only [Kernel.comap_apply, R.symm_apply_apply, Kernel.map_apply _ T.measurable]
    using hz

/-- Countably many preserving factor maps share a single exceptional null set.
In particular this interface can be used for the family of all signed powers. -/
theorem conditionalLaw_equivariant_family {ι : Type*} [Countable ι]
    (μ : Measure X) [IsFiniteMeasure μ] (p : X → Z) (hp : Measurable p)
    (T : ι → X ≃ᵐ X) (R : ι → Z ≃ᵐ Z)
    (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (hfactor : ∀ i, ∀ᵐ x ∂μ, p (T i x) = R i (p x)) :
    ∀ᵐ z ∂μ.map p, ∀ i,
      conditionalLaw μ p (R i z) = (conditionalLaw μ p z).map (T i) := by
  rw [ae_all_iff]
  exact fun i => conditionalLaw_equivariant μ p hp (T i) (R i) (hT i) (hfactor i)

variable [StandardBorelSpace Y] [Nonempty Y]

/-- The actual relative product is preserved by the product transformation.
Only the original marginal measures are assumed invariant. -/
theorem relativeJoining_measurePreserving
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p : X → Z) (q : Y → Z) (hp : Measurable p) (hq : Measurable q)
    (hbase : μ.map p = ν.map q) (T : X ≃ᵐ X) (U : Y ≃ᵐ Y) (R : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hU : MeasurePreserving U ν ν)
    (hpT : ∀ᵐ x ∂μ, p (T x) = R (p x))
    (hqU : ∀ᵐ y ∂ν, q (U y) = R (q y)) :
    MeasurePreserving (Prod.map T U) (relativeJoining μ ν p q)
      (relativeJoining μ ν p q) := by
  have hR := factor_measurePreserving μ p hp T R hT hpT
  have hleft := conditionalLaw_equivariant μ p hp T R hT hpT
  have hright := conditionalLaw_equivariant ν q hq U R hU hqU
  rw [← hbase] at hright
  have hkernel :
      (relativeKernel μ ν p q).map (Prod.map T U) =ᵐ[μ.map p]
        (relativeKernel μ ν p q).comap R R.measurable := by
    filter_upwards [hleft, hright] with z hz₁ hz₂
    rw [Kernel.map_apply _ (T.measurable.prodMap U.measurable), relativeKernel_apply,
      ← Measure.map_prod_map _ _ T.measurable U.measurable,
      Kernel.comap_apply, relativeKernel_apply, hz₁, hz₂]
  refine ⟨T.measurable.prodMap U.measurable, ?_⟩
  rw [relativeJoining, Measure.map_comp _ _ (T.measurable.prodMap U.measurable),
    Measure.comp_congr hkernel, comp_comap_eq, hR.map_eq]

end Transport

end LinearPointwiseFull.ConditionalJoinings

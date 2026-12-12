module

public import LinearPointwiseFull.SelectedSmallMarginals
public import LinearPointwiseFull.FiniteProductKernel
public import LinearPointwiseFull.ConditionalProductCharacterization
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-!
# The actual two-slot output law

The two-slot moment identity determines the joint law by a generating
rectangle argument. Conditional-kernel uniqueness then gives one common
exceptional set, before any enlargement of the conditioning parameter.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace LinearPointwiseFull.SmallMarginalLaw

open SelectedLaw ConditionalJoinings SelectedExtension SelectedSmallMarginals

variable {D X B Ω Z : Type*} [Fintype D]
  [MeasurableSpace X] [MeasurableSpace B]

def pairTest (Φ Ψ : B → ℝ) (u v : D → X → ℝ)
    (z : (B × B) × ((D → X) × (D → X))) : ℝ :=
  (Φ z.1.1 * slotProduct u z.2.1) * (Ψ z.1.2 * slotProduct v z.2.2)

theorem measurable_pairTest (Φ Ψ : B → ℝ) (u v : D → X → ℝ)
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i)) :
    Measurable (pairTest Φ Ψ u v) :=
  ((hΦ.comp measurable_fst.fst).mul
    ((measurable_slotProduct u hu).comp measurable_snd.fst)).mul
      ((hΨ.comp measurable_fst.snd).mul
        ((measurable_slotProduct v hv).comp measurable_snd.snd))

theorem norm_pairTest_le_one (Φ Ψ : B → ℝ) (u v : D → X → ℝ)
    (hΦ : ∀ b, ‖Φ b‖ ≤ 1) (hΨ : ∀ b, ‖Ψ b‖ ≤ 1)
    (hu : ∀ i x, ‖u i x‖ ≤ 1) (hv : ∀ i x, ‖v i x‖ ≤ 1)
    (z : (B × B) × ((D → X) × (D → X))) : ‖pairTest Φ Ψ u v z‖ ≤ 1 := by
  have hU : ‖slotProduct u z.2.1‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using abs_slotProduct_le_one u
      (fun i x => by simpa only [Real.norm_eq_abs] using hu i x) z.2.1
  have hV : ‖slotProduct v z.2.2‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using abs_slotProduct_le_one v
      (fun i x => by simpa only [Real.norm_eq_abs] using hv i x) z.2.2
  unfold pairTest
  rw [norm_mul, norm_mul, norm_mul]
  have h1 : ‖Φ z.1.1‖ * ‖slotProduct u z.2.1‖ ≤ 1 :=
    (mul_le_mul (hΦ _) hU (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h2 : ‖Ψ z.1.2‖ * ‖slotProduct v z.2.2‖ ≤ 1 :=
    (mul_le_mul (hΨ _) hV (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    zero_le_one).trans_eq (one_mul 1)

theorem pairTest_indicators (E F : Set B) (s t : D → Set X) :
    pairTest (E.indicator 1) (F.indicator 1)
      (fun i => (s i).indicator 1) (fun i => (t i).indicator 1) =
        ((E ×ˢ F) ×ˢ (Set.pi univ s ×ˢ Set.pi univ t)).indicator 1 := by
  classical
  funext z
  simp only [pairTest, slotProduct_indicators]
  by_cases hE : z.1.1 ∈ E <;> by_cases hF : z.1.2 ∈ F <;>
    by_cases hs : z.2.1 ∈ Set.pi univ s <;> by_cases ht : z.2.2 ∈ Set.pi univ t <;>
      simp [hE, hF, hs, ht]

/-- Nonnegative coordinate tests suffice to identify the full joint law. -/
theorem measure_eq_of_pairTest_integrals
    (η θ : Measure ((B × B) × ((D → X) × (D → X))))
    [IsProbabilityMeasure η] [IsProbabilityMeasure θ]
    (h : ∀ (Φ Ψ : B → ℝ) (u v : D → X → ℝ),
      Measurable Φ → Measurable Ψ → (∀ b, ‖Φ b‖ ≤ 1) → (∀ b, ‖Ψ b‖ ≤ 1) →
      (∀ i, Measurable (u i)) → (∀ i, Measurable (v i)) →
      (∀ i x, u i x ∈ Icc (0 : ℝ) 1) → (∀ i x, v i x ∈ Icc (0 : ℝ) 1) →
      (∫ z, pairTest Φ Ψ u v z ∂η) = ∫ z, pairTest Φ Ψ u v z ∂θ) : η = θ := by
  classical
  let CB : Set (Set (B × B)) :=
    Set.image2 (· ×ˢ ·) {E : Set B | MeasurableSet E} {F : Set B | MeasurableSet F}
  let CX : Set (Set (D → X)) :=
    Set.pi univ '' Set.pi univ (fun _ : D => {s : Set X | MeasurableSet s})
  let CS : Set (Set ((D → X) × (D → X))) := Set.image2 (· ×ˢ ·) CX CX
  let C : Set (Set ((B × B) × ((D → X) × (D → X)))) :=
    Set.image2 (· ×ˢ ·) CB CS
  have hBg : MeasurableSpace.generateFrom CB = (inferInstance : MeasurableSpace (B × B)) :=
    generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet
      MeasurableSpace.generateFrom_measurableSet isCountablySpanning_measurableSet
        isCountablySpanning_measurableSet
  have hXs : IsCountablySpanning CX :=
    IsCountablySpanning.pi fun _ => isCountablySpanning_measurableSet
  have hSg : MeasurableSpace.generateFrom CS =
      (inferInstance : MeasurableSpace ((D → X) × (D → X))) :=
    generateFrom_eq_prod generateFrom_pi generateFrom_pi hXs hXs
  have hCg : MeasurableSpace.generateFrom C =
      (inferInstance : MeasurableSpace ((B × B) × ((D → X) × (D → X)))) :=
    generateFrom_eq_prod hBg hSg
      (isCountablySpanning_measurableSet.prod isCountablySpanning_measurableSet) (hXs.prod hXs)
  have hCpi : IsPiSystem C :=
    (MeasurableSpace.isPiSystem_measurableSet.prod
      MeasurableSpace.isPiSystem_measurableSet).prod (isPiSystem_pi.prod isPiSystem_pi)
  apply ext_of_generate_finite C hCg.symm hCpi ?_ (by simp)
  rintro _ ⟨_, ⟨E, hE, F, hF, rfl⟩, _,
    ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
  have hsm : ∀ i, MeasurableSet (s i) := fun i => hs i (mem_univ i)
  have htm : ∀ i, MeasurableSet (t i) := fun i => ht i (mem_univ i)
  have hm := (hE.prod hF).prod ((MeasurableSet.univ_pi hsm).prod (MeasurableSet.univ_pi htm))
  have hi := h (E.indicator 1) (F.indicator 1)
    (fun i => (s i).indicator 1) (fun i => (t i).indicator 1)
    (measurable_const.indicator hE) (measurable_const.indicator hF)
    (fun b => by by_cases hb : b ∈ E <;> simp [hb])
    (fun b => by by_cases hb : b ∈ F <;> simp [hb])
    (fun i => measurable_const.indicator (hsm i))
    (fun i => measurable_const.indicator (htm i))
    (fun i x => by by_cases hx : x ∈ s i <;> simp [hx])
    (fun i x => by by_cases hx : x ∈ t i <;> simp [hx])
  rw [pairTest_indicators, integral_indicator_one hm, integral_indicator_one hm] at hi
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hi

section ConditionalLaw

variable [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace X] [Nonempty X]

noncomputable def pairOutputKernel (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (b c : D → B → Z)
    (hb : ∀ i, Measurable (b i)) (hc : ∀ i, Measurable (c i)) :
    Kernel (B × B) ((D → X) × (D → X)) :=
  let κ := FiniteProductKernel.pi (fun i => (conditionalLaw μ π).comap (b i) (hb i))
  let η := FiniteProductKernel.pi (fun i => (conditionalLaw μ π).comap (c i) (hc i))
  κ.prodMkRight B ×ₖ η.prodMkLeft B

instance pairOutputKernel_markov (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (b c : D → B → Z)
    (hb : ∀ i, Measurable (b i)) (hc : ∀ i, Measurable (c i)) :
    IsMarkovKernel (pairOutputKernel μ π b c hb hc) := by
  unfold pairOutputKernel
  infer_instance

@[simp] theorem pairOutputKernel_apply (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (b c : D → B → Z)
    (hb : ∀ i, Measurable (b i)) (hc : ∀ i, Measurable (c i)) (z : B × B) :
    pairOutputKernel μ π b c hb hc z =
      (Measure.pi (fun i => conditionalLaw μ π (b i z.1))).prod
        (Measure.pi (fun i => conditionalLaw μ π (c i z.2))) := by
  simp only [pairOutputKernel, Kernel.prod_apply, Kernel.prodMkRight_apply,
    Kernel.prodMkLeft_apply, FiniteProductKernel.pi_apply, Kernel.comap_apply]

theorem integral_pairTest_compProd
    (μ : Measure X) [IsProbabilityMeasure μ] (η : Measure (B × B)) [IsProbabilityMeasure η]
    (π : X → Z) (b c : D → B → Z)
    (hb : ∀ i, Measurable (b i)) (hc : ∀ i, Measurable (c i))
    (Φ Ψ : B → ℝ) (u v : D → X → ℝ)
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hΦb : ∀ z, ‖Φ z‖ ≤ 1) (hΨb : ∀ z, ‖Ψ z‖ ≤ 1)
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i))
    (hub : ∀ i x, ‖u i x‖ ≤ 1) (hvb : ∀ i x, ‖v i x‖ ≤ 1) :
    (∫ z, pairTest Φ Ψ u v z ∂η ⊗ₘ pairOutputKernel μ π b c hb hc) =
      ∫ z, (Φ z.1 * productMean μ π b u z.1) *
        (Ψ z.2 * productMean μ π c v z.2) ∂η := by
  have hI : Integrable (pairTest Φ Ψ u v) (η ⊗ₘ pairOutputKernel μ π b c hb hc) :=
    Integrable.of_bound (measurable_pairTest Φ Ψ u v hΦ hΨ hu hv).aestronglyMeasurable 1
      (ae_of_all _ (norm_pairTest_le_one Φ Ψ u v hΦb hΨb hub hvb))
  rw [Measure.integral_compProd hI]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [pairOutputKernel_apply]
  change (∫ x, (Φ z.1 * slotProduct u x.1) * (Ψ z.2 * slotProduct v x.2)
    ∂(Measure.pi (fun i => conditionalLaw μ π (b i z.1))).prod
      (Measure.pi (fun i => conditionalLaw μ π (c i z.2)))) = _
  rw [integral_prod_mul (fun x => Φ z.1 * slotProduct u x)
    (fun x => Ψ z.2 * slotProduct v x), integral_const_mul, integral_const_mul]
  simp only [slotProduct, integral_fintype_prod_eq_prod, productMean, factorAverage]

variable [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [StandardBorelSpace B] [Nonempty B]

/-- The two-parameter tensor moment identity gives the actual conditional
law of both output lists, with a common exceptional set. -/
theorem conditionalLaw_pair_outputs_of_moments
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (π : X → Z) (b c : D → B → Z)
    (hb : ∀ i, Measurable (b i)) (hc : ∀ i, Measurable (c i))
    (P Q : Ω → B) (hP : Measurable P) (hQ : Measurable Q)
    (p q : D → Ω → X) (hp : ∀ i, Measurable (p i)) (hq : ∀ i, Measurable (q i))
    (hmoment : ∀ (Φ Ψ : B → ℝ) (u v : D → X → ℝ),
      Measurable Φ → Measurable Ψ → (∀ z, ‖Φ z‖ ≤ 1) → (∀ z, ‖Ψ z‖ ≤ 1) →
      (∀ i, Measurable (u i)) → (∀ i, Measurable (v i)) →
      (∀ i x, u i x ∈ Icc (0 : ℝ) 1) → (∀ i x, v i x ∈ Icc (0 : ℝ) 1) →
      (∫ ω, (Φ (P ω) * ProductInvariantVanishing.tensor p u ω) *
        (Ψ (Q ω) * ProductInvariantVanishing.tensor q v ω) ∂ν) =
        ∫ ω, (Φ (P ω) * productMean μ π b u (P ω)) *
          (Ψ (Q ω) * productMean μ π c v (Q ω)) ∂ν) :
    ∀ᵐ z ∂ν.map (fun ω => (P ω, Q ω)),
      (conditionalLaw ν (fun ω => (P ω, Q ω)) z).map
        (fun ω => (fun i => p i ω, fun i => q i ω)) =
        (Measure.pi (fun i => conditionalLaw μ π (b i z.1))).prod
          (Measure.pi (fun i => conditionalLaw μ π (c i z.2))) := by
  let F : Ω → (B × B) × ((D → X) × (D → X)) :=
    fun ω => ((P ω, Q ω), (fun i => p i ω, fun i => q i ω))
  have hO : Measurable (fun ω => (fun i => p i ω, fun i => q i ω)) :=
    (Measurable.of_eval hp).prodMk (Measurable.of_eval hq)
  have hF : Measurable F := (hP.prodMk hQ).prodMk hO
  letI : IsProbabilityMeasure (ν.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (ν.map (fun ω => (P ω, Q ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hP.prodMk hQ).aemeasurable).mpr inferInstance
  have hjoint : ν.map F =
      ν.map (fun ω => (P ω, Q ω)) ⊗ₘ pairOutputKernel μ π b c hb hc := by
    apply measure_eq_of_pairTest_integrals
    intro Φ Ψ u v hΦ hΨ hΦb hΨb hu hv hu01 hv01
    have hub : ∀ i x, ‖u i x‖ ≤ 1 := fun i x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu01 i x).1]; exact (hu01 i x).2
    have hvb : ∀ i x, ‖v i x‖ ≤ 1 := fun i x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hv01 i x).1]; exact (hv01 i x).2
    have hm : Measurable (fun z : B × B =>
        (Φ z.1 * productMean μ π b u z.1) * (Ψ z.2 * productMean μ π c v z.2)) :=
      ((hΦ.comp measurable_fst).mul
        ((measurable_productMean μ π b hb u hu).comp measurable_fst)).mul
          ((hΨ.comp measurable_snd).mul
            ((measurable_productMean μ π c hc v hv).comp measurable_snd))
    rw [integral_map hF.aemeasurable
      (measurable_pairTest Φ Ψ u v hΦ hΨ hu hv).aestronglyMeasurable,
      integral_pairTest_compProd μ _ π b c hb hc Φ Ψ u v hΦ hΨ hΦb hΨb hu hv hub hvb,
      integral_map (hP.prodMk hQ).aemeasurable hm.aestronglyMeasurable]
    exact hmoment Φ Ψ u v hΦ hΨ hΦb hΨb hu hv hu01 hv01
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd
    (hP.prodMk hQ).aemeasurable hO.aemeasurable hjoint
  have hmap := condDistrib_comp (μ := ν) (X := fun ω => (P ω, Q ω))
    (Y := (id : Ω → Ω)) (hP.prodMk hQ).aemeasurable aemeasurable_id hO
  filter_upwards [hcd, hmap] with z hz hzm
  simpa only [conditionalLaw, Kernel.map_apply _ hO, pairOutputKernel_apply] using hzm.symm.trans hz

end ConditionalLaw

end LinearPointwiseFull.SmallMarginalLaw

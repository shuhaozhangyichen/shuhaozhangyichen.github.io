module

public import LinearPointwiseFull.KernelSquare

/-!
# Pairwise product marginals of the second conditional square

The inputs are identities for the actual kernel K.  The stability hypothesis
says that its first-coordinate fibre kernel H is constant along that fibre.
In the manuscript H x is the conditional law on the fibre of pi x.
No pairwise independence of the squared joining is assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory
open LinearPointwiseFull.KernelSquare

namespace LinearPointwiseFull.SquarePairwise

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]

theorem square_secondCoordinates
    (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure W) [IsProbabilityMeasure η]
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (hsnd : ∀ᵐ x ∂μ, (K x).map Prod.snd = η) :
    (square μ K).map (Prod.map Prod.snd Prod.snd) = η.prod η := by
  rw [square, Measure.map_comp _ _ (measurable_snd.prodMap measurable_snd),
    ← Kernel.map_prod_map K K measurable_snd measurable_snd]
  have hconst : (K.map Prod.snd) ×ₖ (K.map Prod.snd) =ᵐ[μ]
      Kernel.const X (η.prod η) := by
    filter_upwards [hsnd] with x hx
    simp only [Kernel.prod_apply, Kernel.map_apply _ measurable_snd, Kernel.const_apply, hx]
  rw [Measure.comp_congr hconst, Measure.const_comp, measure_univ, one_smul]

theorem square_mixedCoordinates
    (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure W) [IsProbabilityMeasure η]
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (H : Kernel X X) [IsMarkovKernel H]
    (hglob : K ∘ₘ μ = μ.prod η)
    (hfst : ∀ᵐ x ∂μ, (K x).fst = H x)
    (hstable : ∀ᵐ x ∂μ, ∀ᵐ yw ∂K x, H yw.1 = H x) :
    (square μ K).map
        (fun yy : (X × W) × (X × W) => (yy.1.2, yy.1.1, yy.2.1)) =
      η.prod (μ ⊗ₘ H) := by
  apply Measure.ext_prod₃
  intro s t u hs ht hu
  have hmap : Measurable
      (fun yy : (X × W) × (X × W) => (yy.1.2, yy.1.1, yy.2.1)) :=
    measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd.fst)
  have hpre :
      (fun yy : (X × W) × (X × W) => (yy.1.2, yy.1.1, yy.2.1)) ⁻¹'
        (s ×ˢ t ×ˢ u) = (t ×ˢ s) ×ˢ (u ×ˢ univ) := by
    ext yy
    simp only [mem_preimage, mem_prod, mem_univ, and_true]
    tauto
  rw [Measure.map_apply hmap (hs.prod (ht.prod hu)), hpre, square,
    Measure.bind_apply ((ht.prod hs).prod (hu.prod MeasurableSet.univ))
      (Kernel.aemeasurable _)]
  simp_rw [Kernel.prod_apply_prod]
  rw [Measure.prod_prod]
  let test : X × W → ℝ≥0∞ := (t ×ˢ s).indicator (fun yw => H yw.1 u)
  have htest : Measurable test :=
    ((H.measurable_coe hu).comp measurable_fst).indicator (ht.prod hs)
  calc
    (∫⁻ x, K x (t ×ˢ s) * K x (u ×ˢ univ) ∂μ) =
        ∫⁻ x, K x (t ×ˢ s) * H x u ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hfst] with x hx
      have hproj : K x (u ×ˢ univ) = H x u := by
        rw [prod_univ, ← Measure.fst_apply hu, hx]
      rw [hproj]
    _ = ∫⁻ yw, test yw ∂K ∘ₘ μ := by
      rw [Measure.lintegral_bind K.aemeasurable htest.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [hstable] with x hx
      have hreplace : test =ᵐ[K x] (t ×ˢ s).indicator (fun _ => H x u) := by
        filter_upwards [hx] with yw hy
        by_cases hmem : yw ∈ t ×ˢ s
        · simp only [test, indicator_of_mem hmem, hy]
        · simp only [test, indicator_of_notMem hmem]
      rw [lintegral_congr_ae hreplace, lintegral_indicator (ht.prod hs)]
      simp only [lintegral_const, Measure.restrict_apply_univ, mul_comm]
    _ = ∫⁻ yw, test yw ∂μ.prod η := by rw [hglob]
    _ = η s * (μ ⊗ₘ H) (t ×ˢ u) := by
      dsimp only [test]
      rw [lintegral_indicator (ht.prod hs), ← Measure.prod_restrict,
        lintegral_prod (μ := μ.restrict t) (ν := η.restrict s)
          (fun yw : X × W => H yw.1 u)
          (((H.measurable_coe hu).comp measurable_fst).aemeasurable)]
      simp only [lintegral_const, Measure.restrict_apply_univ]
      rw [lintegral_mul_const _ (H.measurable_coe hu),
        Measure.compProd_apply_prod ht hu, mul_comm]

/-- The actual three-coordinate joining used in the Host application. -/
noncomputable def hostMeasure (μ : Measure X) (K : Kernel X (X × W)) :
    Measure (W × W × (X × X)) :=
  (square μ K).map
    (fun yy : (X × W) × (X × W) => (yy.1.2, yy.2.2, (yy.1.1, yy.2.1)))

instance hostMeasure_isProbabilityMeasure
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel X (X × W)) [IsMarkovKernel K] :
    IsProbabilityMeasure (hostMeasure μ K) := by
  unfold hostMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.snd.prodMk
      (measurable_snd.snd.prodMk
        (measurable_fst.fst.prodMk measurable_snd.fst))).aemeasurable).mpr inferInstance

theorem hostMeasure_pairwise
    (μ : Measure X) [IsProbabilityMeasure μ]
    (η : Measure W) [IsProbabilityMeasure η]
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (H : Kernel X X) [IsMarkovKernel H]
    (hglob : K ∘ₘ μ = μ.prod η)
    (hfst : ∀ᵐ x ∂μ, (K x).fst = H x)
    (hsnd : ∀ᵐ x ∂μ, (K x).map Prod.snd = η)
    (hstable : ∀ᵐ x ∂μ, ∀ᵐ yw ∂K x, H yw.1 = H x) :
    (hostMeasure μ K).map (fun v => (v.1, v.2.1)) = η.prod η ∧
    (hostMeasure μ K).map (fun v => (v.1, v.2.2)) = η.prod (μ ⊗ₘ H) ∧
    (hostMeasure μ K).map (fun v => (v.2.1, v.2.2)) = η.prod (μ ⊗ₘ H) := by
  have hcoord : Measurable
      (fun yy : (X × W) × (X × W) => (yy.1.2, yy.2.2, (yy.1.1, yy.2.1))) :=
    measurable_fst.snd.prodMk
      (measurable_snd.snd.prodMk (measurable_fst.fst.prodMk measurable_snd.fst))
  have hpair : Measurable
      (fun yy : (X × W) × (X × W) => (yy.1.1, yy.2.1)) :=
    measurable_fst.fst.prodMk measurable_snd.fst
  have hmixed : Measurable
      (fun yy : (X × W) × (X × W) => (yy.1.2, yy.1.1, yy.2.1)) :=
    measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd.fst)
  have h13 := square_mixedCoordinates μ η K H hglob hfst hstable
  have hγ : (square μ K).map
      (fun yy : (X × W) × (X × W) => (yy.1.1, yy.2.1)) = μ ⊗ₘ H := by
    have h := congrArg (fun ρ : Measure (W × X × X) => ρ.map Prod.snd) h13
    rw [Measure.map_map measurable_snd hmixed] at h
    change (square μ K).map
      (fun yy : (X × W) × (X × W) => (yy.1.1, yy.2.1)) =
        (η.prod (μ ⊗ₘ H)).snd at h
    simpa only [Measure.snd_prod] using h
  have hγsymm : (μ ⊗ₘ H).map Prod.swap = μ ⊗ₘ H := by
    calc
      (μ ⊗ₘ H).map Prod.swap =
          ((square μ K).map
            (fun yy : (X × W) × (X × W) => (yy.1.1, yy.2.1))).map Prod.swap := by
        rw [hγ]
      _ = ((square μ K).map Prod.swap).map
          (fun yy : (X × W) × (X × W) => (yy.1.1, yy.2.1)) := by
        rw [Measure.map_map measurable_swap hpair, Measure.map_map hpair measurable_swap]
        rfl
      _ = μ ⊗ₘ H := by rw [square_swap, hγ]
  have h23 : (square μ K).map
      (fun yy : (X × W) × (X × W) => (yy.2.2, yy.1.1, yy.2.1)) =
      η.prod (μ ⊗ₘ H) := by
    calc
      (square μ K).map
          (fun yy : (X × W) × (X × W) => (yy.2.2, yy.1.1, yy.2.1)) =
          ((square μ K).map Prod.swap).map
            (fun yy : (X × W) × (X × W) => (yy.1.2, yy.2.1, yy.1.1)) := by
        rw [Measure.map_map
          (measurable_fst.snd.prodMk (measurable_snd.fst.prodMk measurable_fst.fst))
          measurable_swap]
        rfl
      _ = ((square μ K).map
          (fun yy : (X × W) × (X × W) => (yy.1.2, yy.1.1, yy.2.1))).map
            (Prod.map id Prod.swap) := by
        rw [square_swap, Measure.map_map (measurable_id.prodMap measurable_swap) hmixed]
        rfl
      _ = (η.prod (μ ⊗ₘ H)).map (Prod.map id Prod.swap) := by rw [h13]
      _ = η.prod (μ ⊗ₘ H) := by
        rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id, hγsymm]
  constructor
  · rw [hostMeasure, Measure.map_map
      (measurable_fst.prodMk measurable_snd.fst) hcoord]
    exact square_secondCoordinates μ η K hsnd
  constructor
  · rw [hostMeasure, Measure.map_map
      (measurable_fst.prodMk measurable_snd.snd) hcoord]
    exact h13
  · rw [hostMeasure, Measure.map_map
      (measurable_snd.fst.prodMk measurable_snd.snd) hcoord]
    exact h23

theorem hostMeasure_measurePreserving
    (μ : Measure X) (K : Kernel X (X × W)) [IsMarkovKernel K]
    (U : X ≃ᵐ X) (R : W ≃ᵐ W) (hU : MeasurePreserving U μ μ)
    (hK : ∀ᵐ x ∂μ, K (U x) = (K x).map (Prod.map U R)) :
    MeasurePreserving
      (fun v : W × W × (X × X) => (R v.1, R v.2.1, (U v.2.2.1, U v.2.2.2)))
      (hostMeasure μ K) (hostMeasure μ K) := by
  let S : (X × W) ≃ᵐ (X × W) := U.prodCongr R
  let V : (W × W × (X × X)) ≃ᵐ (W × W × (X × X)) :=
    R.prodCongr (R.prodCongr (U.prodCongr U))
  have hsq : MeasurePreserving (S.prodCongr S) (square μ K) (square μ K) :=
    square_measurePreserving μ K U (Prod.map U R) hU (U.measurable.prodMap R.measurable) hK
  exact ConditionalJoinings.factor_measurePreserving (square μ K)
    (fun yy : (X × W) × (X × W) => (yy.1.2, yy.2.2, (yy.1.1, yy.2.1)))
    (measurable_fst.snd.prodMk
      (measurable_snd.snd.prodMk (measurable_fst.fst.prodMk measurable_snd.fst)))
    (S.prodCongr S) V hsq (ae_of_all _ (fun _ => rfl))

theorem conditionalKernel_stable
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (hπ : Measurable π)
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (hfst : ∀ᵐ x ∂μ,
      (K x).fst = ConditionalJoinings.conditionalLaw μ π (π x)) :
    ∀ᵐ x ∂μ, ∀ᵐ yw ∂K x,
      ConditionalJoinings.conditionalLaw μ π (π yw.1) =
        ConditionalJoinings.conditionalLaw μ π (π x) := by
  have hfibre := ae_of_ae_map hπ.aemeasurable
    (ConditionalJoinings.conditionalLaw_ae_fibre μ π hπ)
  filter_upwards [hfst, hfibre] with x hx hxfibre
  rw [← hx, Measure.fst] at hxfibre
  have hlocal := (ae_map_iff measurable_fst.aemeasurable
    (measurableSet_eq_fun hπ measurable_const)).mp hxfibre
  filter_upwards [hlocal] with yw hyw
  rw [hyw]

/-- Sampling the second point from the actual fibre of the first point is
exactly the relatively independent square, as an equality of measures. -/
theorem compProd_conditionalLaw_eq_relativeJoining
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π) :
    μ ⊗ₘ (ConditionalJoinings.conditionalLaw μ π).comap π hπ =
      ConditionalJoinings.relativeJoining μ μ π π := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht,
    ConditionalJoinings.relativeJoining_rectangle μ μ π π hs ht]
  simp only [Kernel.comap_apply]
  let κ := ConditionalJoinings.conditionalLaw μ π
  let test : X → ℝ≥0∞ := s.indicator (fun x => κ (π x) t)
  have htest : Measurable test := ((κ.measurable_coe ht).comp hπ).indicator hs
  have hμ : κ ∘ₘ μ.map π = μ := ConditionalJoinings.conditionalLaw_comp μ π hπ
  calc
    (∫⁻ x in s, κ (π x) t ∂μ) = ∫⁻ x, test x ∂μ := (lintegral_indicator hs _).symm
    _ = ∫⁻ x, test x ∂κ ∘ₘ μ.map π := by rw [hμ]
    _ = ∫⁻ z, ∫⁻ x, test x ∂κ z ∂μ.map π :=
      Measure.lintegral_bind κ.aemeasurable htest.aemeasurable
    _ = ∫⁻ z, κ z s * κ z t ∂μ.map π := by
      apply lintegral_congr_ae
      filter_upwards [ConditionalJoinings.conditionalLaw_ae_fibre μ π hπ] with z hz
      have heq : test =ᵐ[κ z] s.indicator (fun _ => κ z t) := by
        filter_upwards [hz] with x hx
        by_cases hmem : x ∈ s
        · simp only [test, indicator_of_mem hmem, hx]
        · simp only [test, indicator_of_notMem hmem]
      rw [lintegral_congr_ae heq, lintegral_indicator hs]
      simp only [lintegral_const, Measure.restrict_apply_univ, mul_comm]

end LinearPointwiseFull.SquarePairwise

module

public import LinearPointwiseFull.SquarePairwise
public import LinearPointwiseFull.FilledJoining

/-!
# Marginals of the first relative square

These identities precede the bounded-density filling.  On each joint base
fibre the two original coordinate laws are fixed; their joint law is a
product only after averaging over the finer conditioning variable.  The
mixed three-coordinate marginals of the square are derived from precisely
these data.  Independence of the two full copies is not assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory
open LinearPointwiseFull.KernelSquare
open LinearPointwiseFull.ConditionalJoinings

namespace LinearPointwiseFull.RelativeSquareMarginals

variable {C X Y Z : Type*}
  [MeasurableSpace C] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem square_firstCoordinates
    (ρ : Measure C) [IsProbabilityMeasure ρ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel C (X × Y)) [IsMarkovKernel K]
    (hfst : ∀ᵐ c ∂ρ, (K c).map Prod.fst = μ) :
    (square ρ K).map (Prod.map Prod.fst Prod.fst) = μ.prod μ := by
  rw [square, Measure.map_comp _ _ (measurable_fst.prodMap measurable_fst),
    ← Kernel.map_prod_map K K measurable_fst measurable_fst]
  have hconst : (K.map Prod.fst) ×ₖ (K.map Prod.fst) =ᵐ[ρ]
      Kernel.const C (μ.prod μ) := by
    filter_upwards [hfst] with c hc
    simp only [Kernel.prod_apply, Kernel.map_apply _ measurable_fst, Kernel.const_apply, hc]
  rw [Measure.comp_congr hconst, Measure.const_comp, measure_univ, one_smul]

theorem square_secondCoordinates
    (ρ : Measure C) [IsProbabilityMeasure ρ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (K : Kernel C (X × Y)) [IsMarkovKernel K]
    (hsnd : ∀ᵐ c ∂ρ, (K c).map Prod.snd = ν) :
    (square ρ K).map (Prod.map Prod.snd Prod.snd) = ν.prod ν := by
  rw [square, Measure.map_comp _ _ (measurable_snd.prodMap measurable_snd),
    ← Kernel.map_prod_map K K measurable_snd measurable_snd]
  have hconst : (K.map Prod.snd) ×ₖ (K.map Prod.snd) =ᵐ[ρ]
      Kernel.const C (ν.prod ν) := by
    filter_upwards [hsnd] with c hc
    simp only [Kernel.prod_apply, Kernel.map_apply _ measurable_snd, Kernel.const_apply, hc]
  rw [Measure.comp_congr hconst, Measure.const_comp, measure_univ, one_smul]

theorem square_mixedCoordinates
    (ρ : Measure C) [IsProbabilityMeasure ρ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (K : Kernel C (X × Y)) [IsMarkovKernel K]
    (hsnd : ∀ᵐ c ∂ρ, (K c).map Prod.snd = ν)
    (hjoint : K ∘ₘ ρ = μ.prod ν) :
    (square ρ K).map (fun yy => (yy.1.1, yy.1.2, yy.2.2)) =
      μ.prod (ν.prod ν) := by
  apply Measure.ext_prod₃
  intro s t u hs ht hu
  have hm : Measurable
      (fun yy : (X × Y) × (X × Y) => (yy.1.1, yy.1.2, yy.2.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)
  have hpre :
      (fun yy : (X × Y) × (X × Y) => (yy.1.1, yy.1.2, yy.2.2)) ⁻¹'
        (s ×ˢ t ×ˢ u) = (s ×ˢ t) ×ˢ (univ ×ˢ u) := by
    ext yy
    simp only [mem_preimage, mem_prod, mem_univ, true_and]
    tauto
  rw [Measure.map_apply hm (hs.prod (ht.prod hu)), hpre, square,
    Measure.bind_apply ((hs.prod ht).prod (MeasurableSet.univ.prod hu))
      (Kernel.aemeasurable _)]
  simp_rw [Kernel.prod_apply_prod]
  calc
    (∫⁻ c, K c (s ×ˢ t) * K c (univ ×ˢ u) ∂ρ) =
        ∫⁻ c, K c (s ×ˢ t) * ν u ∂ρ := by
      apply lintegral_congr_ae
      filter_upwards [hsnd] with c hc
      have hproj : K c (univ ×ˢ u) = ν u := by
        rw [univ_prod, ← Measure.map_apply measurable_snd hu, hc]
      rw [hproj]
    _ = (K ∘ₘ ρ) (s ×ˢ t) * ν u := by
      rw [lintegral_mul_const _ (K.measurable_coe (hs.prod ht)),
        Measure.bind_apply (hs.prod ht) K.aemeasurable]
    _ = (μ.prod (ν.prod ν)) (s ×ˢ t ×ˢ u) := by
      rw [hjoint]
      simp only [Measure.prod_prod]
      exact mul_assoc _ _ _

theorem square_otherMixedCoordinates
    (ρ : Measure C) [IsProbabilityMeasure ρ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (K : Kernel C (X × Y)) [IsMarkovKernel K]
    (hsnd : ∀ᵐ c ∂ρ, (K c).map Prod.snd = ν)
    (hjoint : K ∘ₘ ρ = μ.prod ν) :
    (square ρ K).map (fun yy => (yy.2.1, yy.1.2, yy.2.2)) =
      μ.prod (ν.prod ν) := by
  have hm := square_mixedCoordinates ρ μ ν K hsnd hjoint
  have hswap :
      (square ρ K).map (fun yy => (yy.2.1, yy.2.2, yy.1.2)) =
        μ.prod (ν.prod ν) := by
    calc
      _ = ((square ρ K).map Prod.swap).map
          (fun yy => (yy.1.1, yy.1.2, yy.2.2)) := by
        rw [Measure.map_map
          (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd))
          measurable_swap]
        rfl
      _ = μ.prod (ν.prod ν) := by rw [square_swap, hm]
  calc
    _ = ((square ρ K).map (fun yy => (yy.2.1, yy.2.2, yy.1.2))).map
        (Prod.map id Prod.swap) := by
      rw [Measure.map_map (measurable_id.prodMap measurable_swap)
        (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst.snd))]
      rfl
    _ = μ.prod (ν.prod ν) := by
      rw [hswap, ← Measure.map_prod_map _ _ measurable_id measurable_swap,
        Measure.map_id, Measure.prod_swap]

/-! The next step keeps the joint base visible. -/

noncomputable def squareOverBase
    (L : Kernel Z C) (K : Kernel C (X × Y)) : Kernel Z ((X × Y) × (X × Y)) :=
  (K ×ₖ K) ∘ₖ L

instance squareOverBase_markov
    (L : Kernel Z C) [IsMarkovKernel L]
    (K : Kernel C (X × Y)) [IsMarkovKernel K] :
    IsMarkovKernel (squareOverBase L K) := by
  unfold squareOverBase
  infer_instance

theorem squareOverBase_apply (L : Kernel Z C) (K : Kernel C (X × Y)) (z : Z) :
    squareOverBase L K z = square (L z) K := rfl

/-- Four actual kernel equalities over the joint base.  In particular, the
mixed equalities follow from the original two-coordinate law, not from a
four-coordinate independence premise. -/
theorem squareOverBase_marginals
    (β : Measure Z)
    (L : Kernel Z C) [IsMarkovKernel L]
    (K : Kernel C (X × Y)) [IsMarkovKernel K]
    (H : Kernel Z X) [IsMarkovKernel H]
    (J : Kernel Z Y) [IsMarkovKernel J]
    (hfst : ∀ᵐ z ∂β, ∀ᵐ c ∂L z, (K c).map Prod.fst = H z)
    (hsnd : ∀ᵐ z ∂β, ∀ᵐ c ∂L z, (K c).map Prod.snd = J z)
    (hjoint : ∀ᵐ z ∂β, K ∘ₘ L z = (H z).prod (J z)) :
    ((squareOverBase L K).map (Prod.map Prod.fst Prod.fst) =ᵐ[β] H ×ₖ H) ∧
    ((squareOverBase L K).map (Prod.map Prod.snd Prod.snd) =ᵐ[β] J ×ₖ J) ∧
    ((squareOverBase L K).map (fun yy => (yy.1.1, yy.1.2, yy.2.2)) =ᵐ[β]
      H ×ₖ (J ×ₖ J)) ∧
    ((squareOverBase L K).map (fun yy => (yy.2.1, yy.1.2, yy.2.2)) =ᵐ[β]
      H ×ₖ (J ×ₖ J)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hfst] with z hz
    simpa only [Kernel.map_apply _ (measurable_fst.prodMap measurable_fst),
      Kernel.prod_apply, squareOverBase_apply] using square_firstCoordinates (L z) (H z) K hz
  · filter_upwards [hsnd] with z hz
    simpa only [Kernel.map_apply _ (measurable_snd.prodMap measurable_snd),
      Kernel.prod_apply, squareOverBase_apply] using square_secondCoordinates (L z) (J z) K hz
  · filter_upwards [hsnd, hjoint] with z hz hj
    simpa only [Kernel.map_apply _
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)),
      Kernel.prod_apply, squareOverBase_apply] using square_mixedCoordinates (L z) (H z) (J z) K hz hj
  · filter_upwards [hsnd, hjoint] with z hz hj
    simpa only [Kernel.map_apply _
      (measurable_snd.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)),
      Kernel.prod_apply, squareOverBase_apply] using square_otherMixedCoordinates (L z) (H z) (J z) K hz hj

section ActualConditionalLaw

variable [StandardBorelSpace C] [Nonempty C] [StandardBorelSpace Z] [Nonempty Z]

/-- Disintegrating the finer conditioning variable over the joint base
turns the given conditional marginal laws into constant fibre laws. -/
theorem conditionalLaw_fibre_marginal
    (ρ : Measure C) [IsFiniteMeasure ρ] (p : C → Z) (hp : Measurable p)
    (K : Kernel C X) (H : Kernel Z X)
    (hK : ∀ᵐ c ∂ρ, K c = H (p c)) :
    ∀ᵐ z ∂ρ.map p, ∀ᵐ c ∂conditionalLaw ρ p z, K c = H z := by
  have hlocal : ∀ᵐ z ∂ρ.map p, ∀ᵐ c ∂conditionalLaw ρ p z,
      K c = H (p c) := by
    apply Measure.ae_ae_of_ae_comp
    rwa [conditionalLaw_comp ρ p hp]
  filter_upwards [hlocal, conditionalLaw_ae_fibre ρ p hp] with z hz hzp
  filter_upwards [hz, hzp] with c hc hcp
  simpa only [hcp] using hc

/-- The first square is decomposed over the original joint base using
Mathlib's actual regular conditional distribution. -/
theorem square_disintegrate
    (ρ : Measure C) [IsFiniteMeasure ρ] (p : C → Z) (hp : Measurable p)
    (K : Kernel C (X × Y)) :
    square ρ K = squareOverBase (conditionalLaw ρ p) K ∘ₘ ρ.map p := by
  calc
    square ρ K = (K ×ₖ K) ∘ₘ (conditionalLaw ρ p ∘ₘ ρ.map p) := by
      rw [conditionalLaw_comp ρ p hp]
      rfl
    _ = squareOverBase (conditionalLaw ρ p) K ∘ₘ ρ.map p := Measure.comp_assoc

theorem actual_squareOverBase_marginals
    (ρ : Measure C) [IsFiniteMeasure ρ] (p : C → Z) (hp : Measurable p)
    (K : Kernel C (X × Y)) [IsMarkovKernel K]
    (H : Kernel Z X) [IsMarkovKernel H]
    (J : Kernel Z Y) [IsMarkovKernel J]
    (hfst : ∀ᵐ c ∂ρ, (K c).map Prod.fst = H (p c))
    (hsnd : ∀ᵐ c ∂ρ, (K c).map Prod.snd = J (p c))
    (hjoint : ∀ᵐ z ∂ρ.map p,
      K ∘ₘ conditionalLaw ρ p z = (H z).prod (J z)) :
    ((squareOverBase (conditionalLaw ρ p) K).map (Prod.map Prod.fst Prod.fst)
      =ᵐ[ρ.map p] H ×ₖ H) ∧
    ((squareOverBase (conditionalLaw ρ p) K).map (Prod.map Prod.snd Prod.snd)
      =ᵐ[ρ.map p] J ×ₖ J) ∧
    ((squareOverBase (conditionalLaw ρ p) K).map
      (fun yy => (yy.1.1, yy.1.2, yy.2.2)) =ᵐ[ρ.map p] H ×ₖ (J ×ₖ J)) ∧
    ((squareOverBase (conditionalLaw ρ p) K).map
      (fun yy => (yy.2.1, yy.1.2, yy.2.2)) =ᵐ[ρ.map p] H ×ₖ (J ×ₖ J)) := by
  apply squareOverBase_marginals (ρ.map p) (conditionalLaw ρ p) K H J _ _ hjoint
  · have hK : ∀ᵐ c ∂ρ, (K.map Prod.fst) c = H (p c) := by
      simpa only [Kernel.map_apply _ measurable_fst] using hfst
    simpa only [Kernel.map_apply _ measurable_fst] using
      conditionalLaw_fibre_marginal ρ p hp (K.map Prod.fst) H hK
  · have hK : ∀ᵐ c ∂ρ, (K.map Prod.snd) c = J (p c) := by
      simpa only [Kernel.map_apply _ measurable_snd] using hsnd
    simpa only [Kernel.map_apply _ measurable_snd] using
      conditionalLaw_fibre_marginal ρ p hp (K.map Prod.snd) J hK

end ActualConditionalLaw

section Filling

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]

/-- The fully independent four-coordinate reference kernel used only for
the missing-density correction. -/
noncomputable def independentFourKernel (H : Kernel Z X) (J : Kernel Z Y) :
    Kernel Z ((X × Y) × (X × Y)) :=
  (H ×ₖ J) ×ₖ (H ×ₖ J)

instance independentFourKernel_markov
    (H : Kernel Z X) [IsMarkovKernel H] (J : Kernel Z Y) [IsMarkovKernel J] :
    IsMarkovKernel (independentFourKernel H J) := by
  unfold independentFourKernel
  infer_instance

theorem independentFourKernel_firstCoordinates
    (H : Kernel Z X) [IsMarkovKernel H] (J : Kernel Z Y) [IsMarkovKernel J] :
    (independentFourKernel H J).map (Prod.map Prod.fst Prod.fst) = H ×ₖ H := by
  rw [independentFourKernel, ← Kernel.map_prod_map _ _ measurable_fst measurable_fst]
  simp only [← Kernel.fst_eq, Kernel.fst_prod]

theorem independentFourKernel_secondCoordinates
    (H : Kernel Z X) [IsMarkovKernel H] (J : Kernel Z Y) [IsMarkovKernel J] :
    (independentFourKernel H J).map (Prod.map Prod.snd Prod.snd) = J ×ₖ J := by
  rw [independentFourKernel, ← Kernel.map_prod_map _ _ measurable_snd measurable_snd]
  simp only [← Kernel.snd_eq, Kernel.snd_prod]

theorem independentFourKernel_mixedCoordinates
    (H : Kernel Z X) [IsMarkovKernel H] (J : Kernel Z Y) [IsMarkovKernel J] :
    (independentFourKernel H J).map (fun yy => (yy.1.1, yy.1.2, yy.2.2)) =
      H ×ₖ (J ×ₖ J) := by
  ext z : 1
  apply Measure.ext_prod₃
  intro s t u hs ht hu
  have hm : Measurable
      (fun yy : (X × Y) × (X × Y) => (yy.1.1, yy.1.2, yy.2.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)
  have hpre :
      (fun yy : (X × Y) × (X × Y) => (yy.1.1, yy.1.2, yy.2.2)) ⁻¹'
        (s ×ˢ t ×ˢ u) = (s ×ˢ t) ×ˢ (univ ×ˢ u) := by
    ext yy
    simp only [mem_preimage, mem_prod, mem_univ, true_and]
    tauto
  rw [Kernel.map_apply _ hm, Measure.map_apply hm (hs.prod (ht.prod hu)), hpre]
  simp only [independentFourKernel, Kernel.prod_apply, Measure.prod_prod,
    measure_univ, one_mul, mul_assoc]

theorem independentFourKernel_otherMixedCoordinates
    (H : Kernel Z X) [IsMarkovKernel H] (J : Kernel Z Y) [IsMarkovKernel J] :
    (independentFourKernel H J).map (fun yy => (yy.2.1, yy.1.2, yy.2.2)) =
      H ×ₖ (J ×ₖ J) := by
  ext z : 1
  apply Measure.ext_prod₃
  intro s t u hs ht hu
  have hm : Measurable
      (fun yy : (X × Y) × (X × Y) => (yy.2.1, yy.1.2, yy.2.2)) :=
    measurable_snd.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)
  have hpre :
      (fun yy : (X × Y) × (X × Y) => (yy.2.1, yy.1.2, yy.2.2)) ⁻¹'
        (s ×ˢ t ×ˢ u) = (univ ×ˢ t) ×ˢ (s ×ˢ u) := by
    ext yy
    simp only [mem_preimage, mem_prod, mem_univ, true_and]
    tauto
  rw [Kernel.map_apply _ hm, Measure.map_apply hm (hs.prod (ht.prod hu)), hpre]
  simp only [independentFourKernel, Kernel.prod_apply, Measure.prod_prod,
    measure_univ, one_mul, mul_assoc, mul_comm, mul_left_comm]

/-- Filling commutes with every preserved base-and-coordinate marginal.
The base coordinate is retained, so this also controls its later component
restrictions, not just the unconditional law. -/
theorem filled_withBase_map
    (α β : Measure Z) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (Q E : Kernel Z V) [IsMarkovKernel Q] [IsMarkovKernel E]
    (R : Kernel Z U) [IsMarkovKernel R]
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hdom : c • β ≤ α)
    (F : V → U) (hF : Measurable F)
    (hQ : Q.map F =ᵐ[β] R) (hE : E.map F = R) :
    (FilledJoining.filledMeasure (β ⊗ₘ Q) α β (Kernel.id ×ₖ E) c).map
      (Prod.map id F) = α ⊗ₘ R := by
  have hmargin : (β ⊗ₘ Q).map (Prod.map id F) =
      ((Kernel.id ×ₖ E) ∘ₘ β).map (Prod.map id F) := by
    rw [← Measure.compProd_eq_comp_prod,
      ← Measure.compProd_map hF, ← Measure.compProd_map hF, hE]
    exact Measure.compProd_congr hQ
  rw [FilledJoining.filledMeasure_map (β ⊗ₘ Q) α β (Kernel.id ×ₖ E) c hc hdom
    (Prod.map id F) (measurable_id.prodMap hF) hmargin,
    ← Measure.compProd_eq_comp_prod, ← Measure.compProd_map hF, hE]

/-- The four preserved marginals after replacing the joint base by `α`.
Taking `α = ν.prod ν` gives exactly the product base used in the manuscript. -/
theorem filledSquareWithBase_marginals
    (α β : Measure Z) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (L : Kernel Z C) [IsMarkovKernel L]
    (K : Kernel C (X × Y)) [IsMarkovKernel K]
    (H : Kernel Z X) [IsMarkovKernel H]
    (J : Kernel Z Y) [IsMarkovKernel J]
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hdom : c • β ≤ α)
    (hfst : ∀ᵐ z ∂β, ∀ᵐ c ∂L z, (K c).map Prod.fst = H z)
    (hsnd : ∀ᵐ z ∂β, ∀ᵐ c ∂L z, (K c).map Prod.snd = J z)
    (hjoint : ∀ᵐ z ∂β, K ∘ₘ L z = (H z).prod (J z)) :
    let σ := FilledJoining.filledMeasure (β ⊗ₘ squareOverBase L K) α β
      (Kernel.id ×ₖ independentFourKernel H J) c
    σ.map (Prod.map id (Prod.map Prod.fst Prod.fst)) = α ⊗ₘ (H ×ₖ H) ∧
    σ.map (Prod.map id (Prod.map Prod.snd Prod.snd)) = α ⊗ₘ (J ×ₖ J) ∧
    σ.map (Prod.map id (fun yy => (yy.1.1, yy.1.2, yy.2.2))) = α ⊗ₘ (H ×ₖ (J ×ₖ J)) ∧
    σ.map (Prod.map id (fun yy => (yy.2.1, yy.1.2, yy.2.2))) = α ⊗ₘ (H ×ₖ (J ×ₖ J)) := by
  obtain ⟨hAA, hBB, hABB, hABB'⟩ := squareOverBase_marginals β L K H J hfst hsnd hjoint
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact filled_withBase_map α β (squareOverBase L K) (independentFourKernel H J)
      (H ×ₖ H) c hc hdom _ (measurable_fst.prodMap measurable_fst)
      hAA (independentFourKernel_firstCoordinates H J)
  · exact filled_withBase_map α β (squareOverBase L K) (independentFourKernel H J)
      (J ×ₖ J) c hc hdom _ (measurable_snd.prodMap measurable_snd)
      hBB (independentFourKernel_secondCoordinates H J)
  · exact filled_withBase_map α β (squareOverBase L K) (independentFourKernel H J)
      (H ×ₖ (J ×ₖ J)) c hc hdom _
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd))
      hABB (independentFourKernel_mixedCoordinates H J)
  · exact filled_withBase_map α β (squareOverBase L K) (independentFourKernel H J)
      (H ×ₖ (J ×ₖ J)) c hc hdom _
      (measurable_snd.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd))
      hABB' (independentFourKernel_otherMixedCoordinates H J)

end Filling

end LinearPointwiseFull.RelativeSquareMarginals

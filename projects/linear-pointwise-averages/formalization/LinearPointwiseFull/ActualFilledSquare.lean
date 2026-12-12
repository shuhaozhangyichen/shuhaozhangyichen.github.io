module

public import LinearPointwiseFull.RelativeSquareMarginals
public import LinearPointwiseFull.RelativeJoiningSpectral

@[expose] public section

/-!
# The filled four-coordinate square from the original conditional kernel

The base correction is an actual nonnegative measure. The four coordinates
are reordered only after constructing the square and filling its base law.
The hypotheses concern the original conditional kernel, its two marginal
laws and its product reconstruction over the joint base.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace LinearPointwiseFull.ActualFilledSquare

open ConditionalJoinings KernelSquare RelativeSquareMarginals FilledJoining

variable {C X Z : Type*} [MeasurableSpace C] [MeasurableSpace X] [MeasurableSpace Z]

/-- A preserved original kernel marginal survives the nonnegative base
correction, even when its reference-kernel identity holds only a.e. -/
theorem filled_from_kernel_map {V W B : Type*}
    [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace B]
    (σ : Measure V) (α β : Measure B) [IsFiniteMeasure β]
    (Q E : Kernel B V) (R : Kernel B W)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hdom : c • β ≤ α)
    (hσ : σ = Q ∘ₘ β) (F : V → W) (hF : Measurable F)
    (hQ : Q.map F =ᵐ[β] R) (hEβ : E.map F =ᵐ[β] R) (hEα : E.map F =ᵐ[α] R) :
    (filledMeasure σ α β E c).map F = R ∘ₘ α := by
  have hm : σ.map F = (E ∘ₘ β).map F := by
    rw [hσ, Measure.map_comp _ _ hF, Measure.map_comp _ _ hF]
    exact (Measure.comp_congr hQ).trans (Measure.comp_congr hEβ).symm
  rw [filledMeasure_map σ α β E c hc hdom F hF hm, Measure.map_comp _ _ hF]
  exact Measure.comp_congr hEα

/-- Retaining a deterministic base value in an actual measure map. -/
theorem map_pair_of_ae_const {V U P : Type*}
    [MeasurableSpace V] [MeasurableSpace U] [MeasurableSpace P]
    (ν : Measure V) [SFinite ν] (F : V → U) (hF : Measurable F)
    (p : V → P) (z : P) (hp : ∀ᵐ v ∂ν, p v = z) :
    ν.map (fun v => (F v, p v)) = (ν.map F).prod (Measure.dirac z) := by
  rw [Measure.prod_dirac, Measure.map_map measurable_prodMk_right hF]
  apply Measure.map_congr
  filter_upwards [hp] with v hv
  exact Prod.ext rfl hv

/-- The first two spatial copies remain conditionally independent when
the second point's fixed base coordinate is retained. -/
theorem square_firstPair_with_factor
    [StandardBorelSpace Z] [Nonempty Z]
    (ρ : Measure C) [IsProbabilityMeasure ρ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel C (X × X)) [IsMarkovKernel K]
    (π : X → Z) (hπ : Measurable π) (z : Z)
    (hfst : ∀ᵐ c ∂ρ, (K c).map Prod.fst = μ)
    (hbase : ∀ᵐ c ∂ρ, (K c).map (fun xy => π xy.2) = Measure.dirac z) :
    (square ρ K).map (fun yy => ((yy.1.1, yy.2.1), π yy.1.2)) =
      (μ.prod μ).prod (Measure.dirac z) := by
  have hlocal : ∀ᵐ c ∂ρ, ∀ᵐ xy ∂K c, π xy.2 = z := by
    filter_upwards [hbase] with c hc
    apply (ae_map_iff (hπ.comp measurable_snd).aemeasurable
      (measurableSet_eq_fun measurable_id measurable_const)).mp
    change ∀ᵐ y ∂(K c).map (fun xy => π xy.2), y = z
    rw [hc]
    exact (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).mpr rfl
  have hcomp : ∀ᵐ xy ∂K ∘ₘ ρ, π xy.2 = z :=
    Measure.ae_comp_of_ae_ae (measurableSet_eq_fun (hπ.comp measurable_snd) measurable_const) hlocal
  have hsame : ∀ᵐ yy ∂square ρ K, π yy.1.2 = z :=
    (show MeasurePreserving Prod.fst (square ρ K) (K ∘ₘ ρ) from
      ⟨measurable_fst, square_fst ρ K⟩).quasiMeasurePreserving.ae hcomp
  rw [map_pair_of_ae_const (square ρ K) (fun yy => (yy.1.1, yy.2.1))
    (measurable_fst.fst.prodMk measurable_snd.fst) (fun yy => π yy.1.2) z hsame]
  exact congrArg (fun ν : Measure (X × X) => ν.prod (Measure.dirac z))
    (square_firstCoordinates ρ μ K hfst)

/-- Reorder `((A,B),(A',B'))` as `(A,A',(B,B'))`. -/
def reorder : ((X × X) × (X × X)) ≃ᵐ (X × (X × (X × X))) where
  toFun yy := (yy.1.1, yy.2.1, (yy.1.2, yy.2.2))
  invFun v := ((v.1, v.2.2.1), (v.2.1, v.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_fst.fst.prodMk
    (measurable_snd.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd))
  measurable_invFun := (measurable_fst.prodMk measurable_snd.snd.fst).prodMk
    (measurable_snd.fst.prodMk measurable_snd.snd.snd)

section Conditional

variable [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace Z] [Nonempty Z]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)

noncomputable def firstLaw : Kernel (Z × Z) X :=
  (conditionalLaw μ π).comap Prod.fst measurable_fst

noncomputable def secondLaw : Kernel (Z × Z) X :=
  (conditionalLaw μ π).comap Prod.snd measurable_snd

instance firstLaw_markov : IsMarkovKernel (firstLaw μ π) := by unfold firstLaw; infer_instance
instance secondLaw_markov : IsMarkovKernel (secondLaw μ π) := by unfold secondLaw; infer_instance

/-- Integrating the three-coordinate reference kernel over the independent
joint base gives its actual product marginal. -/
theorem reference_mixed_marginal (hπ : Measurable π) :
    ((firstLaw μ π) ×ₖ ((secondLaw μ π) ×ₖ (secondLaw μ π))) ∘ₘ
      (μ.map π).prod (μ.map π) = μ.prod (relativeJoining μ μ π π) := by
  apply Measure.ext_prod₃
  intro s t u hs ht hu
  rw [Measure.bind_apply (hs.prod (ht.prod hu)) (Kernel.aemeasurable _)]
  simp only [Kernel.prod_apply_prod, firstLaw, secondLaw, Kernel.comap_apply]
  have hi := lintegral_prod_mul (μ := μ.map π) (ν := μ.map π)
    ((conditionalLaw μ π).measurable_coe hs).aemeasurable
    (((conditionalLaw μ π).measurable_coe ht).mul
      ((conditionalLaw μ π).measurable_coe hu)).aemeasurable
  simp only [Pi.mul_apply] at hi
  rw [hi, Measure.prod_prod, relativeJoining_rectangle μ μ π π ht hu]
  have h := congrArg (fun ν : Measure X => ν s) (conditionalLaw_comp μ π hπ)
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)] at h
  rw [h]

noncomputable def pairBaseLaw : Kernel (Z × Z) ((X × X) × Z) :=
  ((firstLaw μ π) ×ₖ (firstLaw μ π)) ×ₖ Kernel.deterministic Prod.snd measurable_snd

instance pairBaseLaw_markov : IsMarkovKernel (pairBaseLaw μ π) := by
  unfold pairBaseLaw; infer_instance

theorem reference_pairBase_marginal (hπ : Measurable π) :
    pairBaseLaw μ π ∘ₘ (μ.map π).prod (μ.map π) =
      (relativeJoining μ μ π π).prod (μ.map π) := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _)]
  simp only [pairBaseLaw, Kernel.prod_apply, firstLaw, Kernel.comap_apply,
    Kernel.deterministic_apply, Measure.prod_prod]
  have hi := lintegral_prod_mul (μ := μ.map π) (ν := μ.map π)
    (((conditionalLaw μ π) ×ₖ (conditionalLaw μ π)).measurable_coe hs).aemeasurable
    ((Kernel.id : Kernel Z Z).measurable_coe ht).aemeasurable
  simp only [Kernel.prod_apply, Kernel.id_apply] at hi
  change (∫⁻ z, ((conditionalLaw μ π z.1).prod (conditionalLaw μ π z.1)) s *
      (Measure.dirac z.2) t ∂(μ.map π).prod (μ.map π)) = _ at hi ⊢
  rw [hi]
  congr 1
  · rw [relativeJoining, Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp only [relativeKernel_apply]
  · simpa only [Kernel.id_apply, Measure.id_comp] using
      (Measure.bind_apply (m := μ.map π) ht
        (Kernel.aemeasurable (Kernel.id : Kernel Z Z))).symm

theorem independentFour_pairBase
    (β : Measure (Z × Z)) (hbase : β.map Prod.snd = μ.map π)
    (hπ : Measurable π) :
    (independentFourKernel (firstLaw μ π) (secondLaw μ π)).map
      (fun yy => ((yy.1.1, yy.2.1), π yy.1.2)) =ᵐ[β] pairBaseLaw μ π := by
  have hfibre : ∀ᵐ z ∂β, (conditionalLaw μ π z.2).map π = Measure.dirac z.2 := by
    have h := conditionalLaw_map_factor μ π hπ
    rw [← hbase] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  filter_upwards [hfibre] with z hz
  let m := (conditionalLaw μ π z.1).prod (conditionalLaw μ π z.2)
  have hm : m.map (fun xy => π xy.2) = Measure.dirac z.2 := by
    change m.map (π ∘ Prod.snd) = _
    rw [← Measure.map_map hπ measurable_snd]
    change ((conditionalLaw μ π z.1).prod (conditionalLaw μ π z.2)).snd.map π = _
    rw [Measure.snd_prod]
    exact hz
  have h := square_firstPair_with_factor (Measure.dirac ()) (conditionalLaw μ π z.1)
    (Kernel.const Unit m) π hπ z.2
    (ae_of_all _ fun _ => by simp [m]) (ae_of_all _ fun _ => hm)
  rw [Kernel.map_apply _ (by fun_prop)]
  simpa only [
    independentFourKernel, Kernel.prod_apply, firstLaw, secondLaw, Kernel.comap_apply,
    pairBaseLaw, Kernel.deterministic_apply, square, Kernel.prod_const,
    Measure.const_comp, measure_univ, one_smul, m] using h

section Actual

variable [StandardBorelSpace C] [Nonempty C]
  (ρ : Measure C) [IsProbabilityMeasure ρ]
  (p : C → Z × Z) (hp : Measurable p)
  (K : Kernel C (X × X)) [IsMarkovKernel K]

include hp in
/-- The actual first square with its joint base disintegrated. -/
theorem actual_pairBase_marginal
    (hπ : Measurable π) (hbase : (ρ.map p).map Prod.snd = μ.map π)
    (hfst : ∀ᵐ c ∂ρ, (K c).map Prod.fst = conditionalLaw μ π (p c).1)
    (hsnd : ∀ᵐ c ∂ρ, (K c).map Prod.snd = conditionalLaw μ π (p c).2) :
    (squareOverBase (conditionalLaw ρ p) K).map
      (fun yy => ((yy.1.1, yy.2.1), π yy.1.2)) =ᵐ[ρ.map p] pairBaseLaw μ π := by
  have hfst' : ∀ᵐ z ∂ρ.map p, ∀ᵐ c ∂conditionalLaw ρ p z,
      (K c).map Prod.fst = conditionalLaw μ π z.1 := by
    have h := conditionalLaw_fibre_marginal ρ p hp (K.map Prod.fst) (firstLaw μ π) (by
      simpa only [Kernel.map_apply _ measurable_fst, firstLaw, Kernel.comap_apply] using hfst)
    simpa only [Kernel.map_apply _ measurable_fst, firstLaw, Kernel.comap_apply] using h
  have hsnd' : ∀ᵐ z ∂ρ.map p, ∀ᵐ c ∂conditionalLaw ρ p z,
      (K c).map Prod.snd = conditionalLaw μ π z.2 := by
    have h := conditionalLaw_fibre_marginal ρ p hp (K.map Prod.snd) (secondLaw μ π) (by
      simpa only [Kernel.map_apply _ measurable_snd, secondLaw, Kernel.comap_apply] using hsnd)
    simpa only [Kernel.map_apply _ measurable_snd, secondLaw, Kernel.comap_apply] using h
  have hfibre : ∀ᵐ z ∂ρ.map p, (conditionalLaw μ π z.2).map π = Measure.dirac z.2 := by
    have h := conditionalLaw_map_factor μ π hπ
    rw [← hbase] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  filter_upwards [hfst', hsnd', hfibre] with z hf hs hz
  have hbaseK : ∀ᵐ c ∂conditionalLaw ρ p z,
      (K c).map (fun xy => π xy.2) = Measure.dirac z.2 := by
    filter_upwards [hs] with c hc
    change (K c).map (π ∘ Prod.snd) = _
    rw [← Measure.map_map hπ measurable_snd, hc, hz]
  rw [Kernel.map_apply _ (by fun_prop)]
  simpa only [
    squareOverBase_apply, pairBaseLaw, Kernel.prod_apply, firstLaw,
    Kernel.comap_apply, Kernel.deterministic_apply] using
    square_firstPair_with_factor (conditionalLaw ρ p z) (conditionalLaw μ π z.1) K π hπ z.2 hf hbaseK

/-- The actual density-filled square, with the coordinate order required
by the proved conditional spectral theorem. -/
noncomputable def filledSquare (c : ℝ≥0∞) : Measure (X × (X × (X × X))) :=
  (filledMeasure (square ρ K) ((μ.map π).prod (μ.map π)) (ρ.map p)
    (independentFourKernel (firstLaw μ π) (secondLaw μ π)) c).map reorder

include hp in
theorem filledSquare_probability (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hdom : c • ρ.map p ≤ (μ.map π).prod (μ.map π)) (hπ : Measurable π) :
    IsProbabilityMeasure (filledSquare μ π ρ p K c) := by
  haveI : IsProbabilityMeasure (μ.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure (ρ.map p) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  haveI := filledMeasure_isProbabilityMeasure (square ρ K) ((μ.map π).prod (μ.map π))
    (ρ.map p) (independentFourKernel (firstLaw μ π) (secondLaw μ π)) c hc hdom
  exact (Measure.isProbabilityMeasure_map_iff reorder.measurable.aemeasurable).mpr inferInstance

include hp in
/-- All three concrete marginal identities needed for the conditional
spectral theorem, derived from the original kernel and its base density. -/
theorem filledSquare_marginals (hπ : Measurable π)
    (hbase : (ρ.map p).map Prod.snd = μ.map π)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hdom : c • ρ.map p ≤ (μ.map π).prod (μ.map π))
    (hfst : ∀ᵐ v ∂ρ, (K v).map Prod.fst = conditionalLaw μ π (p v).1)
    (hsnd : ∀ᵐ v ∂ρ, (K v).map Prod.snd = conditionalLaw μ π (p v).2)
    (hjoint : ∀ᵐ z ∂ρ.map p,
      K ∘ₘ conditionalLaw ρ p z = (conditionalLaw μ π z.1).prod (conditionalLaw μ π z.2)) :
    (filledSquare μ π ρ p K c).map Prod.snd = μ.prod (relativeJoining μ μ π π) ∧
    (filledSquare μ π ρ p K c).map (fun v => (v.1, v.2.2)) =
      μ.prod (relativeJoining μ μ π π) ∧
    (filledSquare μ π ρ p K c).map (fun v => ((v.1, v.2.1), π v.2.2.1)) =
      (relativeJoining μ μ π π).prod (μ.map π) := by
  haveI : IsProbabilityMeasure (μ.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  let α := (μ.map π).prod (μ.map π)
  let β := ρ.map p
  let Q := squareOverBase (conditionalLaw ρ p) K
  let E := independentFourKernel (firstLaw μ π) (secondLaw μ π)
  let σ := filledMeasure (square ρ K) α β E c
  have hσ : square ρ K = Q ∘ₘ β := square_disintegrate ρ p hp K
  have hQ := actual_squareOverBase_marginals ρ p hp K (firstLaw μ π) (secondLaw μ π)
    hfst hsnd hjoint
  have hmix (F : ((X × X) × (X × X)) → X × (X × X)) (hF : Measurable F)
      (hQF : Q.map F =ᵐ[β] (firstLaw μ π) ×ₖ ((secondLaw μ π) ×ₖ (secondLaw μ π)))
      (hEF : E.map F = (firstLaw μ π) ×ₖ ((secondLaw μ π) ×ₖ (secondLaw μ π))) :
      σ.map F = μ.prod (relativeJoining μ μ π π) := by
    exact (filled_from_kernel_map (square ρ K) α β Q E _ c hc hdom hσ F hF hQF
      (ae_of_all _ fun _ => congrArg (fun κ : Kernel (Z × Z) (X × (X × X)) => κ _) hEF)
      (ae_of_all _ fun _ => congrArg (fun κ : Kernel (Z × Z) (X × (X × X)) => κ _) hEF)).trans
      (reference_mixed_marginal μ π hπ)
  refine ⟨?_, ?_, ?_⟩
  · rw [filledSquare, Measure.map_map measurable_snd reorder.measurable]
    change σ.map (fun yy => (yy.2.1, yy.1.2, yy.2.2)) = _
    exact hmix _ (by fun_prop) hQ.2.2.2
      (independentFourKernel_otherMixedCoordinates (firstLaw μ π) (secondLaw μ π))
  · rw [filledSquare, Measure.map_map (measurable_fst.prodMk measurable_snd.snd) reorder.measurable]
    change σ.map (fun yy => (yy.1.1, yy.1.2, yy.2.2)) = _
    exact hmix _ (by fun_prop) hQ.2.2.1
      (independentFourKernel_mixedCoordinates (firstLaw μ π) (secondLaw μ π))
  · rw [filledSquare, Measure.map_map (show Measurable
      (fun v : X × (X × (X × X)) => ((v.1, v.2.1), π v.2.2.1)) from by fun_prop)
      reorder.measurable]
    change σ.map (fun yy => ((yy.1.1, yy.2.1), π yy.1.2)) = _
    exact (filled_from_kernel_map (square ρ K) α β Q E (pairBaseLaw μ π) c hc hdom hσ
      _ (by fun_prop) (actual_pairBase_marginal μ π ρ p hp K hπ hbase hfst hsnd)
      (independentFour_pairBase μ π β hbase hπ)
      (independentFour_pairBase μ π α (by simp [α]) hπ)).trans
      (reference_pairBase_marginal μ π hπ)

theorem filledSquare_eq_add (c : ℝ≥0∞) :
    filledSquare μ π ρ p K c =
      c • (square ρ K).map reorder +
        ((independentFourKernel (firstLaw μ π) (secondLaw μ π)).map reorder) ∘ₘ
          ((μ.map π).prod (μ.map π) - c • ρ.map p) := by
  rw [filledSquare, filledMeasure, Measure.map_add _ _ reorder.measurable,
    Measure.map_smul _ reorder.measurable.aemeasurable,
    Measure.map_comp _ _ reorder.measurable]

theorem square_absolutelyContinuous_filledSquare (c : ℝ≥0∞) (hc : c ≠ 0) :
    (square ρ K).map reorder ≪ filledSquare μ π ρ p K c := by
  exact (absolutelyContinuous_filledMeasure (square ρ K)
    ((μ.map π).prod (μ.map π)) (ρ.map p)
    (independentFourKernel (firstLaw μ π) (secondLaw μ π)) c hc).map reorder.measurable

include hp in
/-- Invariance of the filled square follows from covariance of the original
conditional kernel and of the two original factor transformations. -/
theorem filledSquare_measurePreserving (hπ : Measurable π)
    (Ua Ub : X ≃ᵐ X) (Sa Sb : Z ≃ᵐ Z)
    (hUa : MeasurePreserving Ua μ μ) (hUb : MeasurePreserving Ub μ μ)
    (hfactorA : ∀ᵐ x ∂μ, π (Ua x) = Sa (π x))
    (hfactorB : ∀ᵐ x ∂μ, π (Ub x) = Sb (π x))
    (R : C ≃ᵐ C) (hR : MeasurePreserving R ρ ρ)
    (hpR : ∀ᵐ v ∂ρ, p (R v) = (Sa.prodCongr Sb) (p v))
    (hKR : ∀ᵐ v ∂ρ, K (R v) = (K v).map (Ua.prodCongr Ub))
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hdom : c • ρ.map p ≤ (μ.map π).prod (μ.map π)) :
    MeasurePreserving (Ua.prodCongr (Ua.prodCongr (Ub.prodCongr Ub)))
      (filledSquare μ π ρ p K c) (filledSquare μ π ρ p K c) := by
  let ν := μ.map π
  let α := ν.prod ν
  let β := ρ.map p
  let E := independentFourKernel (firstLaw μ π) (secondLaw μ π)
  let U := Ua.prodCongr Ub
  let V := U.prodCongr U
  let B := Sa.prodCongr Sb
  let W := Ua.prodCongr (Ua.prodCongr (Ub.prodCongr Ub))
  have hSa := factor_measurePreserving μ π hπ Ua Sa hUa hfactorA
  have hSb := factor_measurePreserving μ π hπ Ub Sb hUb hfactorB
  have hα : MeasurePreserving B α α := hSa.prod hSb
  have hβ : MeasurePreserving B β β := factor_measurePreserving ρ p hp R B hR hpR
  have hσ : MeasurePreserving V (square ρ K) (square ρ K) :=
    square_measurePreserving ρ K R U hR U.measurable hKR
  have hE : ∀ᵐ z ∂α, E (B z) = (E z).map V := by
    have hleft := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae
      (conditionalLaw_equivariant μ π hπ Ua Sa hUa hfactorA)
    have hright := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae
      (conditionalLaw_equivariant μ π hπ Ub Sb hUb hfactorB)
    filter_upwards [hleft, hright] with z hzA hzB
    simp only [E, independentFourKernel, Kernel.prod_apply, firstLaw, secondLaw,
      Kernel.comap_apply]
    change (((conditionalLaw μ π) (Sa z.1)).prod ((conditionalLaw μ π) (Sb z.2))).prod
      (((conditionalLaw μ π) (Sa z.1)).prod ((conditionalLaw μ π) (Sb z.2))) =
      (((conditionalLaw μ π z.1).prod (conditionalLaw μ π z.2)).prod
        ((conditionalLaw μ π z.1).prod (conditionalLaw μ π z.2))).map
          (Prod.map (Prod.map Ua Ub) (Prod.map Ua Ub))
    rw [hzA, hzB, ← Measure.map_prod_map _ _
      (Ua.measurable.prodMap Ub.measurable) (Ua.measurable.prodMap Ub.measurable),
      ← Measure.map_prod_map _ _ Ua.measurable Ub.measurable]
  have hfill := filledMeasure_measurePreserving (square ρ K) α β E c hc hdom
    V B hσ hα hβ hE
  refine ⟨W.measurable, ?_⟩
  change ((filledMeasure (square ρ K) α β E c).map reorder).map W =
    (filledMeasure (square ρ K) α β E c).map reorder
  rw [Measure.map_map W.measurable reorder.measurable]
  have hcomm : (W : X × (X × (X × X)) → X × (X × (X × X))) ∘ reorder =
      reorder ∘ V := rfl
  rw [hcomm, ← Measure.map_map reorder.measurable V.measurable, hfill.map_eq]

end Actual

end Conditional

end LinearPointwiseFull.ActualFilledSquare

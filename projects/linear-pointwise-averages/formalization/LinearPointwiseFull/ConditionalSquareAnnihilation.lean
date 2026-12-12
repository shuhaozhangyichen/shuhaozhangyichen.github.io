module

public import LinearPointwiseFull.ActualFilledSquare
public import LinearPointwiseFull.FirstSquareCancellation

/-!
# The completed spectral-to-conditional-orthogonality argument

The filled square is constructed from the original conditional kernel.
Its true marginals feed the proved spectral transfer, and the nonnegative
filling correction is removed before applying the actual square identity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory InnerProductSpace

namespace LinearPointwiseFull.ConditionalSquareAnnihilation

open ConditionalJoinings ConditionalBessel ConditionalBesselTransfer SelectedExtension
  RelativeSquareMarginals ActualFilledSquare FilledJoining KernelSquare
  SquareOrthogonalClosure FirstSquareCancellation

variable {C X Z : Type*} [MeasurableSpace C] [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace C] [Nonempty C] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace Z] [Nonempty Z]

/-- Conditional orthogonality on the original first square. The hypotheses
are the original kernel laws, finite base domination and genuine dynamics. -/
theorem kernelAverage_product_eq_zero_of_relativeWeaklyMixing
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (ρ : Measure C) [IsProbabilityMeasure ρ]
    (p : C → Z × Z) (hp : Measurable p)
    (K : Kernel C (X × X)) [IsMarkovKernel K]
    (hsource : (K ∘ₘ ρ).map Prod.fst = μ)
    (hbase : (ρ.map p).map Prod.snd = μ.map π)
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hcfin : c ≠ ∞)
    (hdom : c • ρ.map p ≤ (μ.map π).prod (μ.map π))
    (hfst : ∀ᵐ z ∂ρ, (K z).map Prod.fst = conditionalLaw μ π (p z).1)
    (hsnd : ∀ᵐ z ∂ρ, (K z).map Prod.snd = conditionalLaw μ π (p z).2)
    (hjoint : ∀ᵐ z ∂ρ.map p,
      K ∘ₘ conditionalLaw ρ p z = (conditionalLaw μ π z.1).prod (conditionalLaw μ π z.2))
    (hinv : MeasurePreserving ((integerMeasurableEquiv T a).prodCongr
      ((integerMeasurableEquiv T a).prodCongr
        ((integerMeasurableEquiv T b).prodCongr (integerMeasurableEquiv T b))))
      (filledSquare μ π ρ p K c) (filledSquare μ π ρ p K c))
    (h : X → ℝ) (hhsm : StronglyMeasurable h) (hh : MemLp h 2 μ)
    (horth : hh.toLp h ∈ (besselClosure μ π T a)ᗮ)
    (v : X → ℝ) (hv : Measurable v) (hvb : ∀ x, ‖v x‖ ≤ 1)
    (hvcenter : factorAverage μ π v =ᵐ[μ.map π] 0) :
    kernelAverage K (fun xy => h xy.1 * v xy.2) =ᵐ[ρ] 0 := by
  let τ := filledSquare μ π ρ p K c
  let η := relativeJoining μ μ π π
  haveI : IsProbabilityMeasure (μ.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure η := relativeJoining_isProbabilityMeasure μ μ π π hπ
  haveI : IsProbabilityMeasure τ := filledSquare_probability μ π ρ p hp K c hcfin hdom hπ
  obtain ⟨hYW, hAW, hAAW⟩ :=
    filledSquare_marginals μ π ρ p hp K hπ hbase c hcfin hdom hfst hsnd hjoint
  have hτfirst : τ.map Prod.fst = μ := by
    have he := congrArg (fun ξ : Measure (X × (X × X)) => ξ.map Prod.fst) hAW
    rw [Measure.map_map measurable_fst (measurable_fst.prodMk measurable_snd.snd)] at he
    change τ.map Prod.fst = (μ.prod η).fst at he
    simpa only [Measure.fst_prod] using he
  have hτsecond : τ.map (fun xyw => xyw.2.1) = μ := by
    have he := congrArg (fun ξ : Measure (X × (X × X)) => ξ.map Prod.fst) hYW
    rw [Measure.map_map measurable_fst measurable_snd] at he
    change τ.map (fun xyw => xyw.2.1) = (μ.prod η).fst at he
    simpa only [Measure.fst_prod] using he
  let g : X × X → ℝ := fun w => v w.1 * v w.2
  have hgsm : StronglyMeasurable g :=
    (hv.stronglyMeasurable.comp_measurable measurable_fst).mul
      (hv.stronglyMeasurable.comp_measurable measurable_snd)
  have hgb (w : X × X) : ‖g w‖ ≤ 1 := by
    change ‖v w.1 * v w.2‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (hvb w.1) (hvb w.2) (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hg : MemLp g 2 η := MemLp.of_bound hgsm.aestronglyMeasurable 1 (ae_of_all _ hgb)
  have hηbase : η.map (fun w : X × X => π w.1) = μ.map π :=
    relativeJoining_map_factor μ μ π π hπ
  have hvη : ∀ᵐ w ∂η, factorAverage μ π v (π w.1) = 0 := by
    have hz := hvcenter
    rw [← hηbase] at hz
    exact ae_of_ae_map (hπ.comp measurable_fst).aemeasurable hz
  have hgcenter : η[g | (inferInstance : MeasurableSpace Z).comap
      (fun w : X × X => π w.1)] =ᵐ[η] 0 := by
    have he := relativeJoining_condExp_mul_of_bound μ μ π π hπ hπ rfl
      hv.stronglyMeasurable hv.stronglyMeasurable (C := 1) (D := 1) zero_le_one hvb hvb
    filter_upwards [he, hvη] with w hw hvw
    change η[g | (inferInstance : MeasurableSpace Z).comap
      (fun w : X × X => π w.1)] w = 0
    change η[g | (inferInstance : MeasurableSpace Z).comap
      (fun w : X × X => π w.1)] w =
      factorAverage μ π v (π w.1) * factorAverage μ π v (π w.1) at hw
    rw [hw, hvw, zero_mul]
  have hz : (∫ xyw, h xyw.1 * h xyw.2.1 * g xyw.2.2 ∂τ) = 0 := by
    apply integral_square_eq_zero_of_transfer_mem τ μ hτfirst hτsecond
      (besselClosure μ π T a) h hhsm hh horth g hgsm 1 zero_le_one hgb
    intro f hf C hC hbound
    exact RelativeJoiningSpectral.joiningKernelAverage_mem_besselClosure
      μ π hπ T S hT hfactor hmix a b ha hb τ hYW hAW hAAW hinv
      hf hgsm hC hbound hg hgcenter
  let σ := filledMeasure (square ρ K) ((μ.map π).prod (μ.map π)) (ρ.map p)
    (independentFourKernel (firstLaw μ π) (secondLaw μ π)) c
  have hσfirst : σ.map (fun yy => yy.1.1) = μ := by
    change (σ.map reorder).map Prod.fst = μ at hτfirst
    rw [Measure.map_map measurable_fst reorder.measurable] at hτfirst
    exact hτfirst
  have hσsecond : σ.map (fun yy => yy.2.1) = μ := by
    change (σ.map reorder).map (fun xyw => xyw.2.1) = μ at hτsecond
    rw [Measure.map_map measurable_snd.fst reorder.measurable] at hτsecond
    exact hτsecond
  have hσzero : (∫ yy : (X × X) × (X × X),
      (h yy.1.1 * v yy.1.2) * (h yy.2.1 * v yy.2.2) ∂σ) = 0 := by
    have hsm : StronglyMeasurable (fun xyw : X × (X × (X × X)) =>
        h xyw.1 * h xyw.2.1 * g xyw.2.2) :=
      ((hhsm.comp_measurable measurable_fst).mul
        (hhsm.comp_measurable measurable_snd.fst)).mul
        (hgsm.comp_measurable measurable_snd.snd)
    change (∫ xyw, h xyw.1 * h xyw.2.1 * g xyw.2.2 ∂σ.map reorder) = 0 at hz
    rw [integral_map reorder.measurable.aemeasurable hsm.aestronglyMeasurable] at hz
    convert hz using 1
    congr 1
    funext yy
    change (h yy.1.1 * v yy.1.2) * (h yy.2.1 * v yy.2.2) =
      h yy.1.1 * h yy.2.1 * (v yy.1.2 * v yy.2.2)
    ring
  have hvα : kernelAverage (secondLaw μ π) v =ᵐ[(μ.map π).prod (μ.map π)] 0 := by
    have hαsnd : ((μ.map π).prod (μ.map π)).map Prod.snd = μ.map π := by
      change ((μ.map π).prod (μ.map π)).snd = _
      simp only [Measure.snd_prod]
    have he := hvcenter
    rw [← hαsnd] at he
    exact ae_of_ae_map measurable_snd.aemeasurable he
  exact kernelAverage_eq_zero_of_filled_square ρ K
    ((μ.map π).prod (μ.map π)) (ρ.map p) (firstLaw μ π) (secondLaw μ π)
    c hc0 hcfin μ hsource hσfirst hσsecond h hhsm hh v hv hvb hvα hσzero

end LinearPointwiseFull.ConditionalSquareAnnihilation

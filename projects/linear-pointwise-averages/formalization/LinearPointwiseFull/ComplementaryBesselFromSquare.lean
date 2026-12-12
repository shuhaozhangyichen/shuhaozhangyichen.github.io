module

public import LinearPointwiseFull.ConditionalSquareLemma
public import LinearPointwiseFull.CopyPairInput

/-!
# Closing the conditional Bessel port for the actual complementary kernel

The finer conditioning factor, its two original fibre laws, the joint-base
product and its covariance all come from the finite joining's proper
sublists. A genuine finite domination of one spatial pair is the sole
additional joining input. The full square lemma then applies to every
bounded complementary input, not just tensor functions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory InnerProductSpace

namespace LinearPointwiseFull.ComplementaryBesselFromSquare

open ConditionalJoinings ConditionalBessel ConditionalBesselTransfer SelectedExtension
  CopyReplacement CopyPairConditioning CopyPairBase CopyPairDynamics CopyPairInput
  SharedObservation RepeatedObservation

variable {Ω X Z P A : Type*} [Fintype A] [DecidableEq A]
  [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace P]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace P] [Nonempty P]

/-- Actual complementary-kernel Bessel closure, derived from proper
sublists and one finitely dominated original spatial pair. -/
theorem complementaryKernelAverage_mem_besselClosure_of_pair_domination
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (d : JointData (ι := A) (P := P) ν μ π)
    (hπ : Measurable π) (T : X ≃ᵐ X) (R : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T R)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (U : Ω ≃ᵐ Ω) (S : P ≃ᵐ P) (b : A → ℤ) (hb : ∀ j, b j ≠ 0)
    (hU : MeasurePreserving U ν ν)
    (hp : ∀ᵐ ω ∂ν, d.parameter (U ω) = S (d.parameter ω))
    (hx : ∀ j, ∀ᵐ ω ∂ν, d.coordinate j (U ω) = integerIterate T (b j) (d.coordinate j ω))
    (i j k : A) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (M : ℝ≥0∞) (hMfin : M ≠ ∞)
    (hpair : ν.map (pairCoordinate ν μ π d i j) ≤ M • μ.prod μ)
    (G : ReducedSpace (P := P) (X := X) i → ℝ)
    (hG : Measurable G) (hGb : ∀ y, ‖G y‖ ≤ 1)
    (hcenter : factorAverage (reducedMass ν μ π d i) Prod.fst G
      =ᵐ[(reducedMass ν μ π d i).map Prod.fst] 0) :
    (memLp_boundedKernelAverage μ (complementaryKernel ν μ π d i) G hG hGb).toLp
      (kernelAverage (complementaryKernel ν μ π d i) G) ∈ besselClosure μ π T (b i) := by
  let C := conditioning ν μ π d i j
  let p := pairBase ν μ π d i j
  let H : ConditioningSpace (P := P) (X := X) i j × X → ℝ :=
    G ∘ assembleComplement i j
  have hH : Measurable H := hG.comp (measurable_assembleComplement i j)
  have hHb : ∀ y, ‖H y‖ ≤ 1 := fun y => hGb _
  have hMlower : (1 : ℝ≥0∞) ≤ M := by
    have h := hpair univ
    simpa only [Measure.map_apply (measurable_pairCoordinate ν μ π d i j) MeasurableSet.univ,
      preimage_univ, measure_univ, Measure.smul_apply, smul_eq_mul, mul_one] using h
  have hM0 : M ≠ 0 := ne_of_gt (zero_lt_one.trans_le hMlower)
  have hdom : M⁻¹ • (ν.map C).map p ≤ (μ.map π).prod (μ.map π) :=
    FilledJoining.inverse_smul_le _ _ M hM0 hMfin (pairBase_density ν μ π d hπ i j M hpair)
  obtain ⟨hq, hsub⟩ := ConditionalSquareLemma.factorAverage_sub_base_mem_besselClosure
    ν μ π hπ T R hT hfactor hmix (b i) (b j) (hb i) (hb j)
    (d.coordinate i) (d.coordinate j) (d.coordinate_measurable i) (d.coordinate_measurable j)
    (d.marginal i) (d.marginal j) C (measurable_conditioning ν μ π d i j)
    p (measurable_pairBase ν μ π d i j) (d.factor_ae i) (d.factor_ae j)
    (pairKernel_first ν μ π d i j hij) (pairKernel_second ν μ π d i j hij)
    (pairKernel_base_product ν μ π d i j k hij hik hjk)
    M⁻¹ (ENNReal.inv_ne_zero.mpr hMfin) (ENNReal.inv_ne_top.mpr hM0) hdom
    (conditioningAction T S b i j)
    (conditioningAction_preserving ν μ π d T U S b hU hp hx i j)
    (pairBase_covariance ν μ π d T R hfactor U S b hU hp hx i j)
    (pairKernel_covariance ν μ π d T U S b hU hp hx i j) H hH hHb
  have hinput : (fun ω => H (C ω, d.coordinate j ω)) = G ∘ dropCoordinate ν μ π d i := by
    funext ω
    exact congrArg G (assembleComplement_factor ν μ π d i j ω)
  have heq : factorAverage ν (d.coordinate i) (fun ω => H (C ω, d.coordinate j ω)) =
      kernelAverage (complementaryKernel ν μ π d i) G := by
    rw [hinput, complementaryKernel,
      kernelAverage_map_conditionalLaw ν (d.coordinate i) (dropCoordinate ν μ π d i)
        (measurable_dropCoordinate ν μ π d i) G hG]
  have hq' := memLp_boundedKernelAverage μ (complementaryKernel ν μ π d i) G hG hGb
  have hLp : hq.toLp (factorAverage ν (d.coordinate i)
      (fun ω => H (C ω, d.coordinate j ω))) =
      hq'.toLp (kernelAverage (complementaryKernel ν μ π d i) G) := by
    exact hq.toLp_congr hq' (Filter.Eventually.of_forall (fun x => congrFun heq x))
  rw [hLp] at hsub
  exact ConditionalSquareLemma.mem_of_sub_condExp_mem_of_factorAverage_eq_zero μ π hπ
    (besselClosure μ π T (b i)) _ hq'
    (complementaryKernelAverage_base_centered ν μ π d hπ i G hG hGb hcenter) hsub

end LinearPointwiseFull.ComplementaryBesselFromSquare

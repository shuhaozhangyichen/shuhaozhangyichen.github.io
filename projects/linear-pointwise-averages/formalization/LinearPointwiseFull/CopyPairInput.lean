module

public import LinearPointwiseFull.CopyPairDynamics

@[expose] public section

/-!
# A complementary input as a function of the finer factor and one coordinate

The missing distinguished coordinate is restored explicitly. Centering over
the original parameter transfers to the original base of its true kernel
average, without assuming centering over the finer conditioning factor.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace LinearPointwiseFull.CopyPairInput

open ConditionalJoinings ConditionalBesselTransfer SelectedExtension CopyReplacement CopyPairConditioning

variable {Ω X Z P A : Type*} [Fintype A] [DecidableEq A]
  [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace P]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace P] [Nonempty P]

def assembleComplement (i j : A)
    (cb : ConditioningSpace (P := P) (X := X) i j × X) : ReducedSpace (P := P) (X := X) i :=
  (cb.1.1, fun k : Other i => if hk : k.val = j then cb.2 else cb.1.2 ⟨k.val, k.property, hk⟩)

theorem measurable_assembleComplement (i j : A) :
    Measurable (assembleComplement (P := P) (X := X) i j) := by
  apply measurable_fst.fst.prodMk
  apply Measurable.of_eval
  intro k
  by_cases hk : k.val = j
  · simpa only [assembleComplement, dif_pos hk] using
      (measurable_snd : Measurable (fun cb : ConditioningSpace (P := P) (X := X) i j × X => cb.2))
  · simpa only [assembleComplement, dif_neg hk, Function.comp_def] using
      (measurable_pi_apply (⟨k.val, k.property, hk⟩ : Remaining i j)).comp measurable_fst.snd

variable (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ]
  (π : X → Z) (d : JointData (ι := A) (P := P) ν μ π)

theorem assembleComplement_factor (i j : A) (ω : Ω) :
    assembleComplement i j (conditioning ν μ π d i j ω, d.coordinate j ω) =
      dropCoordinate ν μ π d i ω := by
  apply Prod.ext
  · rfl
  · funext k
    by_cases hk : k.val = j
    · simp [assembleComplement, conditioning, dropCoordinate, hk]
    · simp [assembleComplement, conditioning, dropCoordinate, hk]

theorem complementaryInput_parameter_centered (i : A)
    (G : ReducedSpace (P := P) (X := X) i → ℝ) (hG : Measurable G)
    (hcenter : factorAverage (reducedMass ν μ π d i) Prod.fst G
      =ᵐ[(reducedMass ν μ π d i).map Prod.fst] 0) :
    factorAverage ν d.parameter (G ∘ dropCoordinate ν μ π d i) =ᵐ[ν.map d.parameter] 0 := by
  have hnat := factorAverage_map_comp ν (dropCoordinate ν μ π d i)
    (measurable_dropCoordinate ν μ π d i) Prod.fst measurable_fst G hG
  rw [reducedMass_parameter ν μ π d i] at hcenter
  exact hnat.symm.trans hcenter

theorem complementaryKernelAverage_base_centered (hπ : Measurable π) (i : A)
    (G : ReducedSpace (P := P) (X := X) i → ℝ) (hG : Measurable G)
    (hGb : ∀ y, ‖G y‖ ≤ 1)
    (hcenter : factorAverage (reducedMass ν μ π d i) Prod.fst G
      =ᵐ[(reducedMass ν μ π d i).map Prod.fst] 0) :
    factorAverage μ π (kernelAverage (complementaryKernel ν μ π d i) G) =ᵐ[μ.map π] 0 := by
  rw [complementaryKernel, kernelAverage_map_conditionalLaw ν (d.coordinate i)
    (dropCoordinate ν μ π d i) (measurable_dropCoordinate ν μ π d i) G hG]
  exact factorAverage_centered_transfer ν μ (d.coordinate i) (d.coordinate_measurable i)
    (d.marginal i) d.parameter d.parameter_measurable π hπ (d.label i) (d.label_measurable i)
    (d.factor_ae i) (G ∘ dropCoordinate ν μ π d i)
    (hG.comp (measurable_dropCoordinate ν μ π d i)) (fun ω => hGb _)
    (complementaryInput_parameter_centered ν μ π d i G hG hcenter)

end LinearPointwiseFull.CopyPairInput

module

public import LinearPointwiseFull.CopyConditionalExpectation

/-!
# Complementary factors of a genuine finite coordinate joining

The proper-sublist hypothesis is an equality of actual conditional pushforward
measures with the product of the original conditional measures.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
open LinearPointwiseFull.ConditionalJoinings
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.SelectedExtension
open LinearPointwiseFull.SharedObservation

namespace LinearPointwiseFull.CopyReplacement

variable {ι Ω X P Z : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace Z]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace P] [Nonempty P] [StandardBorelSpace Z] [Nonempty Z]

abbrev Other (i : ι) := {j : ι // j ≠ i}
abbrev ReducedSpace (i : ι) := P × (Other i → X)

/-- Genuine joint coordinates, common parameter, and conditional proper laws. -/
structure JointData (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) where
  parameter : Ω → P
  coordinate : ι → Ω → X
  label : ι → P → Z
  parameter_measurable : Measurable parameter
  coordinate_measurable : ∀ i, Measurable (coordinate i)
  label_measurable : ∀ i, Measurable (label i)
  marginal : ∀ i, ν.map (coordinate i) = μ
  factor_ae : ∀ i, ∀ᵐ ω ∂ν, π (coordinate i ω) = label i (parameter ω)
  proper_law : ∀ i, ∀ᵐ p ∂ν.map parameter,
    (conditionalLaw ν parameter p).map (fun ω => fun j : Other i => coordinate j.1 ω) =
      Measure.pi (fun j : Other i => conditionalLaw μ π (label j.1 p))

variable (ν : Measure Ω) [IsProbabilityMeasure ν]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
  (d : JointData (ι := ι) (P := P) ν μ π)

/-- Forget precisely the selected coordinate, retaining the common parameter. -/
def dropCoordinate (i : ι) (ω : Ω) : ReducedSpace (P := P) (X := X) i :=
  (d.parameter ω, fun j => d.coordinate j ω)

theorem measurable_dropCoordinate (i : ι) : Measurable (dropCoordinate ν μ π d i) :=
  d.parameter_measurable.prodMk (Measurable.of_eval (fun j => d.coordinate_measurable j))

noncomputable def reducedMass (i : ι) : Measure (ReducedSpace (P := P) (X := X) i) :=
  ν.map (dropCoordinate ν μ π d i)

noncomputable instance reducedMass_probability (i : ι) :
    IsProbabilityMeasure (reducedMass ν μ π d i) := by unfold reducedMass; infer_instance

noncomputable def complementaryKernel (i : ι) : Kernel X (ReducedSpace (P := P) (X := X) i) :=
  (conditionalLaw ν (d.coordinate i)).map (dropCoordinate ν μ π d i)

noncomputable instance complementaryKernel_markov (i : ι) :
    IsMarkovKernel (complementaryKernel ν μ π d i) :=
  Kernel.IsMarkovKernel.map _ (measurable_dropCoordinate ν μ π d i)

theorem complementaryKernel_marginal (i : ι) :
    complementaryKernel ν μ π d i ∘ₘ μ = reducedMass ν μ π d i :=
  map_conditionalLaw_marginal ν μ (d.coordinate i) (d.coordinate_measurable i)
    (d.marginal i) _ (measurable_dropCoordinate ν μ π d i)

/-- The actual two-coordinate joining underlying the complementary kernel. -/
theorem complementaryKernel_jointLaw (i : ι) :
    μ ⊗ₘ complementaryKernel ν μ π d i =
      ν.map (fun ω => (d.coordinate i ω, dropCoordinate ν μ π d i ω)) := by
  unfold complementaryKernel
  have hrec := conditionalLaw_reconstruct ν (d.coordinate i) (d.coordinate_measurable i)
  rw [d.marginal i] at hrec
  rw [Measure.compProd_map (measurable_dropCoordinate ν μ π d i), hrec]
  exact Measure.map_map (measurable_id.prodMap (measurable_dropCoordinate ν μ π d i))
    ((d.coordinate_measurable i).prodMk measurable_id)

theorem reducedMass_parameter (i : ι) :
    (reducedMass ν μ π d i).map Prod.fst = ν.map d.parameter := by
  unfold reducedMass
  rw [Measure.map_map measurable_fst (measurable_dropCoordinate ν μ π d i)]
  rfl

theorem parameter_label_law (hπ : Measurable π) (i : ι) :
    (ν.map d.parameter).map (d.label i) = μ.map π := by
  rw [Measure.map_map (d.label_measurable i) d.parameter_measurable]
  calc
    _ = ν.map (π ∘ d.coordinate i) := by
      apply Measure.map_congr
      filter_upwards [d.factor_ae i] with ω hω
      exact hω.symm
    _ = (ν.map (d.coordinate i)).map π := (Measure.map_map hπ (d.coordinate_measurable i)).symm
    _ = _ := by rw [d.marginal i]

/-- The input used at one replacement step, on the actual complementary factor. -/
def complementaryInput (Φ : P → ℝ) (f : ι → X → ℝ) (i : ι)
    (y : ReducedSpace (P := P) (X := X) i) : ℝ :=
  Φ y.1 * ∏ j : Other i, f j (y.2 j)

theorem measurable_complementaryInput (Φ : P → ℝ) (hΦ : Measurable Φ)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) (i : ι) :
    Measurable (complementaryInput Φ f i) :=
  (hΦ.comp measurable_fst).mul (Finset.measurable_prod _
    (fun j _ => (hf j).comp ((measurable_pi_apply j).comp measurable_snd)))

theorem norm_complementaryInput_le_one (Φ : P → ℝ) (hΦb : ∀ p, ‖Φ p‖ ≤ 1)
    (f : ι → X → ℝ) (hfb : ∀ i x, ‖f i x‖ ≤ 1) (i : ι)
    (y : ReducedSpace (P := P) (X := X) i) : ‖complementaryInput Φ f i y‖ ≤ 1 := by
  rw [complementaryInput, norm_mul, norm_prod]
  have hprod : (∏ j : Other i, ‖f j (y.2 j)‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hfb j _)
  exact (mul_le_mul (hΦb y.1) hprod (Finset.prod_nonneg (fun j _ => norm_nonneg _)) (by norm_num)).trans_eq (one_mul 1)

/-- The proper conditional law gives the actual conditional product integral. -/
theorem complementaryInput_factorAverage
    (Φ : P → ℝ) (hΦ : Measurable Φ) (f : ι → X → ℝ)
    (hf : ∀ i, Measurable (f i)) (i : ι) :
    factorAverage ν d.parameter
        (complementaryInput Φ f i ∘ dropCoordinate ν μ π d i) =ᵐ[ν.map d.parameter]
      (fun p => Φ p * ∏ j : Other i, factorAverage μ π (f j) (d.label j p)) := by
  let rest : Ω → Other i → X := fun ω j => d.coordinate j ω
  have hrest : Measurable rest := Measurable.of_eval (fun j => d.coordinate_measurable j)
  have hprod : Measurable (fun y : Other i → X => ∏ j : Other i, f j.1 (y j)) :=
    Finset.measurable_prod _ (fun j _ => (hf j).comp (measurable_pi_apply j))
  filter_upwards [d.proper_law i, conditionalLaw_ae_fibre ν d.parameter d.parameter_measurable]
    with p hlaw hsupport
  change (∫ ω, Φ (d.parameter ω) * ∏ j : Other i, f j (d.coordinate j ω)
    ∂conditionalLaw ν d.parameter p) = _
  calc
    _ = ∫ ω, Φ p * ∏ j : Other i, f j (d.coordinate j ω) ∂conditionalLaw ν d.parameter p := by
      apply integral_congr_ae
      filter_upwards [hsupport] with ω hω
      rw [hω]
    _ = Φ p * ∫ ω, ∏ j : Other i, f j (d.coordinate j ω) ∂conditionalLaw ν d.parameter p :=
      integral_const_mul _ _
    _ = Φ p * ∫ y : Other i → X, ∏ j : Other i, f j.1 (y j)
        ∂(conditionalLaw ν d.parameter p).map rest := by
      congr 1
      exact (integral_map hrest.aemeasurable hprod.aestronglyMeasurable).symm
    _ = _ := by
      change Φ p * (∫ y : Other i → X, ∏ j : Other i, f j.1 (y j)
        ∂(conditionalLaw ν d.parameter p).map (fun ω => fun j : Other i => d.coordinate j ω)) = _
      rw [hlaw, integral_fintype_prod_eq_prod]
      rfl

/-- Centering of the original factors and a nonempty complement force the
conditional mean of the actual replacement input to vanish. -/
theorem complementaryInput_centered_full [Nontrivial ι]
    (hπ : Measurable π) (Φ : P → ℝ) (hΦ : Measurable Φ) (f : ι → X → ℝ)
    (hf : ∀ i, Measurable (f i))
    (hc : ∀ i, factorAverage μ π (f i) =ᵐ[μ.map π] 0) (i : ι) :
    factorAverage ν d.parameter
      (complementaryInput Φ f i ∘ dropCoordinate ν μ π d i) =ᵐ[ν.map d.parameter] 0 := by
  have hlabels : ∀ᵐ p ∂ν.map d.parameter, ∀ j,
      factorAverage μ π (f j) (d.label j p) = 0 := by
    apply eventually_all.mpr
    intro j
    have h := hc j
    rw [← parameter_label_law ν μ π d hπ j] at h
    exact ae_of_ae_map (d.label_measurable j).aemeasurable h
  filter_upwards [complementaryInput_factorAverage ν μ π d Φ hΦ f hf i, hlabels] with p hp hz
  rw [hp]
  obtain ⟨j, hj⟩ := exists_ne i
  have hzero : (∏ j : Other i, factorAverage μ π (f j) (d.label j p)) = 0 :=
    Finset.prod_eq_zero (i := ⟨j, hj⟩) (Finset.mem_univ _) (hz j)
  rw [hzero, mul_zero]
  rfl

theorem complementaryInput_centered [Nontrivial ι]
    (hπ : Measurable π) (Φ : P → ℝ) (hΦ : Measurable Φ) (f : ι → X → ℝ)
    (hf : ∀ i, Measurable (f i))
    (hc : ∀ i, factorAverage μ π (f i) =ᵐ[μ.map π] 0) (i : ι) :
    factorAverage (reducedMass ν μ π d i) Prod.fst (complementaryInput Φ f i)
      =ᵐ[(reducedMass ν μ π d i).map Prod.fst] 0 := by
  rw [reducedMass_parameter ν μ π d i]
  have h := factorAverage_map_comp ν _ (measurable_dropCoordinate ν μ π d i)
    Prod.fst measurable_fst (complementaryInput Φ f i) (measurable_complementaryInput Φ hΦ f hf i)
  exact h.trans (complementaryInput_centered_full ν μ π d hπ Φ hΦ f hf hc i)

end LinearPointwiseFull.CopyReplacement

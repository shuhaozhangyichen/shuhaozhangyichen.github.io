module

public import LinearPointwiseFull.AdmissibleGeometry
public import LinearPointwiseFull.AEPairDomination
public import LinearPointwiseFull.AEProductInvariantVanishing

@[expose] public section

/-!
# Concrete consequences of the original system's geometric data

The finite cross-slot density estimate and the vanishing of centred
one-slot/tensor tests are derived for the actual geometry, including its
almost-everywhere suspension-coordinate equations. The conditional-law
upgrade over the entire selected parameter array remains a separate step.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace LinearPointwiseFull.OriginalSystemConsequences

open AdmissibleGeometry FlowAverages FlowMean SelectedLaw SelectedMeasures
  ProductInvariantVanishing ConditionalCorrelation InvariantVanishing AEFactorDynamics

variable {X Z Y B ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

theorem selectedLaw_pair_le
    (G : Geometry μ π T Y B ι) (hT : Ergodic T μ)
    {J : Type*} [Fintype J] (a : J → ℤ) (i j : J) (ha : a i ≠ a j)
    (γ δ : Option ι)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂G.mass, Tendsto (fun n => L n y) atTop atTop)
    (ρ : Measure (J → Y)) [IsFiniteMeasure ρ]
    (hslot : ∀ F : J → Y → ℝ, (∀ l, Measurable (F l)) →
      (∀ l y, ‖F l y‖ ≤ 1) →
      Tendsto (fun n => ∫ x, slotProduct F x
        ∂selectedMeasure volume G.mass (lengthWeight (L n))
          (flowSample G.flow.action (fun l => (a l : ℝ)))) atTop
        (𝓝 (∫ x, slotProduct F x ∂ρ))) :
    ρ.map (fun x => (G.spatial γ (x i), G.spatial δ (x j))) ≤
      ((G.integerSpeed δ * (a j - a i)).natAbs : ℝ≥0∞) • μ.prod μ := by
  have hh : (0 : ℝ≥0) < (G.timeStep : ℝ≥0) := by exact_mod_cast G.timeStep_positive
  have hk : G.integerSpeed δ * (a j - a i) ≠ 0 :=
    mul_ne_zero (G.integerSpeed_ne_zero δ) (sub_ne_zero.mpr ha.symm)
  have hsem : (G.spatial δ ∘ G.flow.action
      (((G.timeStep : ℝ≥0) : ℝ) * ((a j : ℝ) - (a i : ℝ)))) =ᵐ[G.mass]
      (integerIterate T (G.integerSpeed δ * (a j - a i)) ∘ G.spatial δ) := by
    simpa only [NNReal.coe_natCast, Int.cast_sub] using G.spatial_integerTime δ (a j - a i)
  exact AEPairDomination.selectedLaw_pair_le_power_smul_prod G.mass μ G.flow.action
    G.flow.jointly_measurable G.flow.zero G.flow.add G.flow.preserving T hT
    (G.spatial γ) (G.spatial δ) (G.spatial_preserving γ) (G.spatial_preserving δ)
    (fun l => (a l : ℝ)) i j (G.timeStep : ℝ≥0) hh _ hk hsem L hLm hLp hLinf ρ hslot

section Standard

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]

/-- The full output tensor has zero invariant projection when one coordinate
has the required relative correlation decay. This is deduced from `outputs`
of the original system, not a selected-law product hypothesis. -/
theorem outputTensor_invariant_eq_zero
    (G : Geometry μ π T Y B ι) (hπ : Measurable π) (hLaw : OriginalLaws μ π T G)
    (d : ℤ) (f : ι → X → ℝ) (hf : ∀ l, Measurable (f l)) (hfb : ∀ l x, ‖f l x‖ ≤ 1)
    (j : ι)
    (hmix : Tendsto (fun H => (∑ n ∈ Finset.range H,
      correlationSquare μ π T (f j) ((G.integerSpeed (some j) * d) * (n + 1 : ℕ))) /
        (H : ℝ)) atTop (𝓝 0)) :
    G.mass[tensor (fun l => G.spatial (some l)) f |
      invariantSigma (G.flow.action ((G.timeStep : ℝ) * (d : ℝ))) G.mass] =ᵐ[G.mass] 0 := by
  exact AEProductInvariantVanishing.condExp_tensor_eq_zero_of_coordinate_energy μ G.mass π
    G.parameter G.parameter_measurable (fun l => G.spatial (some l))
    (fun l => G.parameter_spatial (some l)) (fun l => G.spatial_measurable (some l))
    (fun l => G.parameter_spatial_preserving hπ (some l)) hLaw.outputs
    (G.flow.action ((G.timeStep : ℝ) * (d : ℝ))) (G.flow.preserving _) T
    (fun l => G.integerSpeed (some l) * d)
    (fun l => G.spatial_integerTime (some l) d) f hf hfb j hmix

/-- The corresponding initial-coordinate assertion needs only its genuine
probability-preserving factor map. -/
theorem initial_invariant_eq_zero
    (G : Geometry μ π T Y B ι) (hπ : Measurable π) (hT : MeasurePreserving T μ μ)
    (d : ℤ) (f : X → ℝ) (hf : Measurable f) (hfb : ∀ x, ‖f x‖ ≤ 1)
    (hmix : Tendsto (fun H => (∑ n ∈ Finset.range H,
      correlationSquare μ π T f ((G.integerSpeed none * d) * (n + 1 : ℕ))) / (H : ℝ))
      atTop (𝓝 0)) :
    G.mass[f ∘ G.spatial none |
      invariantSigma (G.flow.action ((G.timeStep : ℝ) * (d : ℝ))) G.mass] =ᵐ[G.mass] 0 := by
  have hc := condExp_integerIterate_eq_zero_of_relative_correlation μ π hπ T hT
    f hf hfb (G.integerSpeed none * d) hmix
  have hpull := condExp_comp_factor_ae G.mass μ
    (G.flow.action ((G.timeStep : ℝ) * (d : ℝ))) (integerIterate T (G.integerSpeed none * d))
    (G.flow.preserving _) (measurePreserving_integerIterate T hT _) (G.spatial none)
    (G.spatial_preserving none) (G.spatial_integerTime none d) f hf zero_le_one
    (fun x => by simpa only [Real.norm_eq_abs] using hfb x)
  filter_upwards [hpull, (G.spatial_preserving none).quasiMeasurePreserving.ae hc] with y hy hcy
  exact hy.trans hcy

/-- The two-slot centred-output conclusion of the small-marginal argument,
with its centering proved from a coordinate's relative mixing energy. -/
theorem selectedLaw_pair_outputTensor_eq_zero
    (G : Geometry μ π T Y B ι) (hπ : Measurable π) (hLaw : OriginalLaws μ π T G)
    {J : Type*} [Fintype J] (a : J → ℤ) (i j : J)
    (U : Y → ℝ) (hU : Measurable U) (hUb : ∀ y, ‖U y‖ ≤ 1)
    (f : ι → X → ℝ) (hf : ∀ l, Measurable (f l)) (hfb : ∀ l x, ‖f l x‖ ≤ 1)
    (l : ι)
    (hmix : Tendsto (fun H => (∑ n ∈ Finset.range H,
      correlationSquare μ π T (f l) ((G.integerSpeed (some l) * (a j - a i)) * (n + 1 : ℕ))) /
        (H : ℝ)) atTop (𝓝 0))
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂G.mass, Tendsto (fun n => L n y) atTop atTop)
    (ρ : Measure (J → Y))
    (hslot : ∀ F : J → Y → ℝ, (∀ m, Measurable (F m)) →
      (∀ m y, ‖F m y‖ ≤ 1) →
      Tendsto (fun n => ∫ x, slotProduct F x
        ∂selectedMeasure volume G.mass (lengthWeight (L n))
          (flowSample G.flow.action (fun m => (a m : ℝ)))) atTop
        (𝓝 (∫ x, slotProduct F x ∂ρ))) :
    (∫ x, U (x i) * tensor (fun l => G.spatial (some l)) f (x j) ∂ρ) = 0 := by
  have hh : (0 : ℝ≥0) < (G.timeStep : ℝ≥0) := by exact_mod_cast G.timeStep_positive
  have hc := outputTensor_invariant_eq_zero G hπ hLaw (a j - a i) f hf hfb l hmix
  apply integral_selectedLaw_pair_eq_zero_of_centered G.mass G.flow.action
    G.flow.jointly_measurable G.flow.zero G.flow.add G.flow.preserving (fun m => (a m : ℝ)) i j
    U (tensor (fun l => G.spatial (some l)) f) hU
    (measurable_tensor _ f (fun l => G.spatial_measurable (some l)) hf)
    zero_le_one zero_le_one (fun y => by simpa only [Real.norm_eq_abs] using hUb y)
    (fun y => by simpa only [Real.norm_eq_abs] using norm_tensor_le_one _ f hfb y)
    L hLm hLp hLinf ρ hslot (G.timeStep : ℝ≥0) hh
  simpa only [NNReal.coe_natCast, Int.cast_sub] using hc

end Standard

end LinearPointwiseFull.OriginalSystemConsequences

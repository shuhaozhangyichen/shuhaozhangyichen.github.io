module

public import LinearPointwiseFull.ExtremalBlockMoments
public import LinearPointwiseFull.WitnessOutputReindex
public import LinearPointwiseFull.ConditionalProductCharacterization

@[expose] public section

/-!
# The new extension's output law follows from extremality

This is the output-law clause for the actual constructed Geometry. Every
tensor on its exact output index set is decomposed into initial/output slot
blocks. Their means factor by the proved extremal centred expansion, and
kernel uniqueness gives the full conditional product distribution.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.SelectedExtensionOutputLaw

open AdmissibleGeometry SelectedExtensionFlow SelectedExtensionGeometry
  SelectedExtension ConditionalJoinings SelectedLaw SelectedWitnessTests
  SelectedWitnessCoordinates WitnessOutputReindex CanonicalSpatialCentering
  ExtremalCenteredProducts ExtremalBlockMoments ConditionalProductCharacterization

variable {X Z Y B ι J : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι] [Fintype J] [DecidableEq J]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
  [StandardBorelSpace B] [Nonempty B]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
  (T : X ≃ᵐ X) (G : Geometry μ π T Y B ι)

/-- Minimal support and maximal output count prove the actual new-output
conditional product law. It is not an assumption of the copied geometry. -/
theorem outputs_of_extremal
    (hπ : Measurable π) (hLaw : OriginalLaws μ π T G)
    (a : J → ℤ) (ha : ∀ j, a j ≠ 0) (b : J)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ j, MeasurePreserving (fun x : J → Y => x j) ρ G.mass)
    (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun j => (a j : ℝ)) t) ρ ρ)
    (active : Finset J) (hb : b ∈ active) (kind : J → Bool) (hkind : kind b = false)
    (k r : ℕ) (hcard : active.card = k)
    (hcount : (active.filter (fun j => kind j = true)).card = r)
    (hminimal : ∀ s c, HasCenteredCorrelation G ρ s c → k ≤ s.card)
    (hmaximal : ∀ s c, HasCenteredCorrelation G ρ s c → s.card = k →
      (s.filter (fun j => c j = true)).card ≤ r) :
    let G' := geometry μ π T G a ha b ρ hmarg hinv (witnessSelection active b kind)
    ∀ᵐ z ∂G'.mass.map G'.parameter,
      (conditionalLaw G'.mass G'.parameter z).map (fun x i => G'.spatial (some i) x) =
        Measure.pi (fun i => conditionalLaw μ π (G'.parameter_spatial (some i) z)) := by
  classical
  let W := WitnessOutputIndex (ι := ι) active b kind
  let P := parameterArray (J := J) G.parameter
  let q := outputCoordinates G.spatial active b kind
  let c := Function.update kind b true
  let κ : W → Kernel (J → B) X := fun w => (conditionalLaw μ π).comap
    (fun z => G.parameter_spatial (witnessSelection active b kind w).2
      (z (witnessSelection active b kind w).1))
    ((G.parameter_spatial_measurable _).comp (measurable_pi_apply _))
  have hq : Measurable q := Measurable.of_eval (fun w =>
    (G.spatial_measurable (witnessSelection active b kind w).2).comp
      (measurable_pi_apply (witnessSelection active b kind w).1))
  have hcount' : r < (active.filter (fun j => c j = true)).card := by
    rw [show (active.filter (fun j => c j = true)).card =
      (active.filter (fun j => kind j = true)).card + 1 from
      output_count_update active b hb kind hkind, hcount]
    omega
  have hmom : ∀ f : W → X → ℝ, (∀ w, Measurable (f w)) → (∀ w x, ‖f w x‖ ≤ 1) →
      factorAverage ρ P (fun x => ∏ w, f w (q x w)) =ᵐ[ρ.map P]
        fun z => ∏ w, ∫ x, f w x ∂κ w z := by
    intro f hf hfb
    let e := extendWitnessTest active b kind f
    let f0 : J → X → ℝ := fun j => e (j, none)
    let f1 : J → ι → X → ℝ := fun j i => e (j, some i)
    have he : ∀ v, Measurable (e v) := measurable_extendWitnessTest active b kind f hf
    have heb : ∀ v x, ‖e v x‖ ≤ 1 := norm_extendWitnessTest_le_one active b kind f hfb
    have hblocks := factorAverage_rawChoice_product μ π G hπ hLaw ρ hmarg active c k r
      hcard hcount' hminimal hmaximal f0 (fun j => he _) (fun j => heb _)
      f1 (fun j i => he _) (fun j i => heb _)
    have hraw : (fun x => ∏ j ∈ active, rawChoice μ π G c f0 f1 j (x j)) =
        (fun x => ∏ w : W, f w (q x w)) := by
      funext x
      have h := prod_witness_eq_blocks active b hb kind
        (fun v => e v (G.spatial v.2 (x v.1)))
      simpa only [rawChoice, chosenTest, slotProduct, f0, f1, e, c, q,
        outputCoordinates, extendWitnessTest_selection] using h.symm
    have hmean (z : J → B) : (∏ j ∈ active, meanChoice μ π G c f0 f1 j (z j)) =
        ∏ w : W, ∫ x, f w x ∂κ w z := by
      have h := prod_witness_eq_blocks active b hb kind
        (fun v => factorAverage μ π (e v) (G.parameter_spatial v.2 (z v.1)))
      simpa only [meanChoice, singleParameterMean, tensorParameterMean, f0, f1, e, c,
        extendWitnessTest_selection, factorAverage, κ, Kernel.comap_apply] using h.symm
    rw [hraw] at hblocks
    filter_upwards [hblocks] with z hz
    exact hz.trans (hmean z)
  have hresult := conditionalLaw_map_eq_pi_of_tensor_moments ρ P q hq κ hmom
  change ∀ᵐ z ∂ρ.map P, (conditionalLaw ρ P z).map q =
    Measure.pi (fun w : W => conditionalLaw μ π
      (G.parameter_spatial (witnessSelection active b kind w).2
        (z (witnessSelection active b kind w).1)))
  simpa only [κ, Kernel.comap_apply] using hresult

end LinearPointwiseFull.SelectedExtensionOutputLaw

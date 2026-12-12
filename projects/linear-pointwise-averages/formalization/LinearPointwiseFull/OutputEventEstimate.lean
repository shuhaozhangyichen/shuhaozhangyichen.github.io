module

public import LinearPointwiseFull.ParameterizedEventEstimate
public import LinearPointwiseFull.AdmissibleGeometry
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.OutputEventEstimate

open ConditionalJoinings ConditionalSpectralFamily AdmissibleGeometry

variable {ι X Ω : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace X] [MeasurableSpace Ω]

def splitCoordinate (i : ι) (x : ι → X) : X × ({j : ι // j ≠ i} → X) :=
  (x i, fun j => x j)

theorem measurable_splitCoordinate (i : ι) : Measurable (splitCoordinate (X := X) i) := by
  exact (measurable_pi_apply i).prodMk
    (measurable_pi_iff.mpr (fun j => measurable_pi_apply (j : ι)))

theorem splitCoordinate_preserving (m : ι → Measure X)
    [∀ i, IsProbabilityMeasure (m i)] (i : ι) :
    MeasurePreserving (splitCoordinate i) (Measure.pi m)
      ((m i).prod (Measure.pi (fun j : {j : ι // j ≠ i} => m j))) := by
  classical
  letI : Fintype {j : ι // j = i} := Subtype.fintype (fun j => j = i)
  have hsplit := measurePreserving_piEquivPiSubtypeProd m (fun j => j = i)
  have heval := measurePreserving_eval (fun j : {j : ι // j = i} => m j) ⟨i, rfl⟩
  have h := (heval.prod (MeasurePreserving.id
    (Measure.pi (fun j : {j : ι // j ≠ i} => m j)))).comp hsplit
  exact h

/-- A full product law splits into the chosen coordinate and the actual
pushforward to all remaining coordinates. -/
theorem split_map_of_product_law (τ : Measure Ω)
    (x : Ω → ι → X) (hx : Measurable x)
    (m : ι → Measure X) [∀ i, IsProbabilityMeasure (m i)]
    (hproduct : τ.map x = Measure.pi m) (i : ι) :
    τ.map (fun y => (x y i, fun j : {j : ι // j ≠ i} => x y j)) =
      (m i).prod (τ.map (fun y (j : {j : ι // j ≠ i}) => x y j)) := by
  have hq : Measurable (fun y : Ω => (x y i, fun j : {j : ι // j ≠ i} => x y j)) := by
    fun_prop
  have hs : τ.map (fun y => (x y i, fun j : {j : ι // j ≠ i} => x y j)) =
      (m i).prod (Measure.pi (fun j : {j : ι // j ≠ i} => m j)) := by
    calc
      _ = (τ.map x).map (splitCoordinate i) :=
        (Measure.map_map (measurable_splitCoordinate i) hx).symm
      _ = _ := by rw [hproduct, (splitCoordinate_preserving m i).map_eq]
  have hrest : τ.map (fun y (j : {j : ι // j ≠ i}) => x y j) =
      Measure.pi (fun j : {j : ι // j ≠ i} => m j) := by
    have h := congrArg (Measure.map Prod.snd) hs
    rw [Measure.map_map measurable_snd hq, Measure.map_snd_prod,
      measure_univ, one_smul] at h
    exact h
  rw [hrest]
  exact hs

section Geometry

variable {Z Y B : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
  (T : X ≃ᵐ X) (G : Geometry μ π T Y B ι)

def otherOutputs (i : ι) (y : Y) : {j : ι // j ≠ i} → X :=
  fun j => G.spatial (some j) y

theorem measurable_otherOutputs (i : ι) : Measurable (otherOutputs μ π T G i) :=
  measurable_pi_iff.mpr (fun j => G.spatial_measurable (some j))

/-- The actual original-system output laws give the spectral event bound,
with event mass supplied by its canonical conditional law over all parameters.
There is no selected-law independence hypothesis here. -/
theorem original_output_event_bound (hπ : Measurable π) (hL : OriginalLaws μ π T G)
    (i : ι) (s : Set X) (hs : MeasurableSet s)
    {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (u : Fin m → X → ℝ) (hu : ∀ n, Measurable (u n))
    (hub : ∀ n x, ‖u n x‖ ≤ 1)
    (v : B → Fin m → ({j : ι // j ≠ i} → X) → ℝ)
    (hv : ∀ b n, Measurable (v b n)) (hvb : ∀ b n y, ‖v b n y‖ ≤ 1) :
    ∀ᵐ b ∂G.mass.map G.parameter,
      |∫ y in G.spatial none ⁻¹' s,
        ProductGram.productAverage u (v b) (G.spatial (some i) y, otherOutputs μ π T G i y)
          ∂conditionalLaw G.mass G.parameter b| ≤
        (conditionalLaw G.mass G.parameter b (G.spatial none ⁻¹' s)).toReal *
          ((m : ℝ)⁻¹ * ∑ n : Fin m,
            ∫ x, |conditionalSpectralRepresentative μ π u ((m : ℝ) / d) n x|
              ∂conditionalLaw μ π (G.parameter_spatial (some i) b)) +
        Real.sqrt ((conditionalLaw G.mass G.parameter b (G.spatial none ⁻¹' s)).toReal /
          (d : ℝ)) := by
  let K := conditionalLaw G.mass G.parameter
  let α := K.map (G.spatial none)
  let η := K.map (otherOutputs μ π T G i)
  have hx : Measurable (fun y j => G.spatial (some j) y) :=
    measurable_pi_iff.mpr (fun j => G.spatial_measurable (some j))
  have hother := measurable_otherOutputs μ π T G i
  letI : IsMarkovKernel α := Kernel.IsMarkovKernel.map K (G.spatial_measurable none)
  letI : IsMarkovKernel η := Kernel.IsMarkovKernel.map K hother
  have hout : ∀ᵐ b ∂G.mass.map G.parameter,
      (K b).map (fun y => (G.spatial (some i) y, otherOutputs μ π T G i y)) =
        (conditionalLaw μ π (G.parameter_spatial (some i) b)).prod (η b) := by
    filter_upwards [hL.outputs] with b hb
    rw [show η b = (K b).map (otherOutputs μ π T G i) from Kernel.map_apply _ hother _]
    exact split_map_of_product_law (K b) _ hx
      (fun j => conditionalLaw μ π (G.parameter_spatial (some j) b)) hb i
  have hp : ∀ᵐ b ∂G.mass.map G.parameter,
      (K b).map (fun y => (G.spatial none y, G.spatial (some i) y)) =
        (α b).prod (conditionalLaw μ π (G.parameter_spatial (some i) b)) := by
    filter_upwards [hL.initial_output i, hL.initial] with b hb hi
    rw [show α b = (K b).map (G.spatial none) from
      Kernel.map_apply _ (G.spatial_measurable none) _, hi]
    exact hb
  exact ParameterizedEventEstimate.selected_event_spectral_estimate μ π hπ
    (G.mass.map G.parameter) (G.parameter_spatial (some i))
    (G.parameter_spatial_preserving hπ (some i)) K α η
    (fun y => (G.spatial (some i) y, otherOutputs μ π T G i y))
    ((G.spatial_measurable (some i)).prodMk hother)
    (G.spatial none) (G.spatial_measurable none) hout hp s hs hm hd u hu hub v hv hvb

end Geometry

end LinearPointwiseFull.OutputEventEstimate

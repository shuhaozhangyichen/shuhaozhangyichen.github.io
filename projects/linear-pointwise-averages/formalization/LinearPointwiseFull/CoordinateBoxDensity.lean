module

public import LinearPointwiseFull.GeneratingIndicatorDensity
public import LinearPointwiseFull.ProductInvariantVanishing

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace BigOperators

namespace LinearPointwiseFull.CoordinateBoxDensity

open FlowMean GeneratingIndicatorDensity

variable {ι X Ω : Type*} [Finite ι] [MeasurableSpace X] [mΩ : MeasurableSpace Ω]

def coordinateBoxes (p : ι → Ω → X) : Set (Set Ω) :=
  Set.preimage (fun ω i => p i ω) ''
    (Set.pi univ '' Set.pi univ (fun _i : ι => {s : Set X | MeasurableSet s}))

theorem coordinateBoxes_generate
    (p : ι → Ω → X)
    (hgen : mΩ = (inferInstance : MeasurableSpace (ι → X)).comap (fun ω i => p i ω)) :
    mΩ = MeasurableSpace.generateFrom (coordinateBoxes p) := by
  rw [hgen, ← generateFrom_pi, MeasurableSpace.comap_generateFrom]
  rfl

theorem coordinateBoxes_piSystem (p : ι → Ω → X) : IsPiSystem (coordinateBoxes p) := by
  exact isPiSystem_pi.comap (fun ω i => p i ω)

theorem coordinateBoxes_univ (p : ι → Ω → X) : univ ∈ coordinateBoxes p := by
  refine ⟨univ, ?_, by simp⟩
  exact ⟨fun _ => univ, fun _ _ => MeasurableSet.univ, by simp⟩

theorem coordinateBoxes_measurable (p : ι → Ω → X) (hp : ∀ i, Measurable (p i)) :
    ∀ s ∈ coordinateBoxes p, MeasurableSet s := by
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  exact (Measurable.of_eval hp) (MeasurableSet.univ_pi fun i => hs i (mem_univ i))

theorem invariant_factor_of_coordinateBoxes
    {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (p : ι → Ω → X) (hp : ∀ i, Measurable (p i))
    (hgen : mΩ = (inferInstance : MeasurableSpace (ι → X)).comap (fun ω i => p i ω))
    (P : Ω → Z) (hP : Measurable P) (R : Ω → Ω)
    (hzero : ∀ (s : ι → Set X) (hs : ∀ i, MeasurableSet (s i)),
      let A := (fun ω i => p i ω) ⁻¹' Set.pi univ s
      let hA : MeasurableSet A := (Measurable.of_eval hp) (MeasurableSet.univ_pi hs)
      let v : Lp ℝ 2 ρ := indicatorConstLp 2 hA (measure_ne_top ρ _) 1
      condExpL2 ℝ ℝ (μ := ρ) (invariantSigma_le R ρ)
        (v - (condExpL2 ℝ ℝ (μ := ρ) hP.comap_le v : Lp ℝ 2 ρ)) = 0)
    (F : Ω → ℂ) (hF : StronglyMeasurable F) (hinv : F ∘ R =ᵐ[ρ] F) :
    ∃ h : Z → ℂ, StronglyMeasurable h ∧ F =ᵐ[ρ] h ∘ P := by
  apply invariant_factor_of_centered_generators_condExp_zero ρ (coordinateBoxes p)
    (coordinateBoxes_generate p hgen) (coordinateBoxes_piSystem p)
    (coordinateBoxes_univ p) (coordinateBoxes_measurable p hp) P hP R ?_ F hF hinv
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  exact hzero s (fun i => hs i (mem_univ i))

end LinearPointwiseFull.CoordinateBoxDensity

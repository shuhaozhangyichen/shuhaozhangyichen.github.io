module

public import LinearPointwiseFull.CoordinateBoxDensity

/-! # Parameter times coordinate boxes determine invariant descent -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

namespace LinearPointwiseFull.BaseCoordinateBoxDensity

open FlowMean GeneratingIndicatorDensity

theorem invariant_factor_of_base_coordinateBoxes
    {ι X Ω B Z : Type*} [Finite ι] [MeasurableSpace X]
    [mΩ : MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace Z]
    (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (P : Ω → Z) (hP : Measurable P) (Q : Ω → B) (hQ : Measurable Q) (p : ι → Ω → X) (hp : ∀ i, Measurable (p i))
    (hgen : mΩ = (inferInstance : MeasurableSpace (B × (ι → X))).comap
      (fun ω => (Q ω, fun i => p i ω)))
    (R : Ω → Ω)
    (hzero : ∀ (E : Set B) (hE : MeasurableSet E)
      (s : ι → Set X) (hs : ∀ i, MeasurableSet (s i)),
      let A := (fun ω => (Q ω, fun i => p i ω)) ⁻¹' (E ×ˢ Set.pi univ s)
      let hA : MeasurableSet A :=
        (hQ.prodMk (Measurable.of_eval hp)) (hE.prod (MeasurableSet.univ_pi hs))
      let v : Lp ℝ 2 ρ := indicatorConstLp 2 hA (measure_ne_top ρ _) 1
      condExpL2 ℝ ℝ (μ := ρ) (invariantSigma_le R ρ)
        (v - (condExpL2 ℝ ℝ (μ := ρ) hP.comap_le v : Lp ℝ 2 ρ)) = 0)
    (F : Ω → ℂ) (hF : StronglyMeasurable F) (hinv : F ∘ R =ᵐ[ρ] F) :
    ∃ h : Z → ℂ, StronglyMeasurable h ∧ F =ᵐ[ρ] h ∘ P := by
  let boxes : Set (Set (ι → X)) :=
    Set.pi univ '' Set.pi univ (fun _i : ι => {s : Set X | MeasurableSet s})
  let D : Set (Set (B × (ι → X))) :=
    Set.image2 (· ×ˢ ·) {E : Set B | MeasurableSet E} boxes
  let C : Set (Set Ω) := Set.preimage (fun ω => (Q ω, fun i => p i ω)) '' D
  have hDgen : MeasurableSpace.generateFrom D =
      (inferInstance : MeasurableSpace (B × (ι → X))) :=
    generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet generateFrom_pi
      isCountablySpanning_measurableSet
        (IsCountablySpanning.pi fun _ => isCountablySpanning_measurableSet)
  have hCgen : mΩ = MeasurableSpace.generateFrom C := by
    rw [hgen, ← hDgen, MeasurableSpace.comap_generateFrom]
  have hCpi : IsPiSystem C :=
    ((MeasurableSpace.isPiSystem_measurableSet : IsPiSystem {E : Set B | MeasurableSet E}).prod
      (isPiSystem_pi : IsPiSystem boxes)).comap (fun ω => (Q ω, fun i => p i ω))
  have hCuniv : univ ∈ C := by
    refine ⟨univ, ?_, by simp⟩
    refine ⟨univ, MeasurableSet.univ, univ, ?_, by simp⟩
    exact ⟨fun _ => univ, fun _ _ => MeasurableSet.univ, by simp⟩
  have hCm : ∀ A ∈ C, MeasurableSet A := by
    rintro _ ⟨_, ⟨E, hE, _, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
    exact (hQ.prodMk (Measurable.of_eval hp))
      (hE.prod (MeasurableSet.univ_pi fun i => hs i (mem_univ i)))
  apply invariant_factor_of_centered_generators_condExp_zero ρ C hCgen hCpi hCuniv hCm
    P hP R ?_ F hF hinv
  rintro _ ⟨_, ⟨E, hE, _, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
  exact hzero E hE s (fun i => hs i (mem_univ i))

end LinearPointwiseFull.BaseCoordinateBoxDensity

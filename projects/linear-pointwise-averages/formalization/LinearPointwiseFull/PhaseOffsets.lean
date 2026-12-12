module

public import LinearPointwiseFull.AdmissibleGeometry
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators

namespace LinearPointwiseFull.PhaseOffsets

variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def offset (q : J → ℝ) (u s : ℝ) : J → ℤ := fun j => ⌊u + q j * s⌋

/-- A finite box containing all phase-offset patterns. It need not be the
smallest such box; including unused patterns only enlarges a finite sum. -/
noncomputable def offsetBox (q : J → ℝ) (h : ℝ) : Finset (J → ℤ) :=
  Fintype.piFinset (fun j => Finset.Icc ⌊-(|q j| * h)⌋ ⌊1 + |q j| * h⌋)

theorem offset_mem_box (q : J → ℝ) (h : ℝ) (u s : ℝ)
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) h) :
    offset q u s ∈ offsetBox q h := by
  apply Fintype.mem_piFinset.mpr
  intro j
  apply Finset.mem_Icc.mpr
  have hp : |q j * s| ≤ |q j| * h := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)
  have hb := abs_le.mp hp
  exact ⟨Int.floor_mono (by linarith [hu.1]), Int.floor_mono (by linarith [hu.2])⟩

theorem measurable_offset (q : J → ℝ) : Measurable (fun us : ℝ × ℝ => offset q us.1 us.2) := by
  apply measurable_pi_iff.mpr
  intro j
  exact Int.measurable_floor.comp (measurable_fst.add (measurable_const.mul measurable_snd))

section Geometry

open AdmissibleGeometry

variable {X Z Y B ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}
  (G : Geometry μ π T Y B ι)

/-- At a fixed block and phase the actual flow coordinate is the stated
integer iterate with the actual floor offset. Equivariance is used only
almost everywhere at this fixed time. -/
theorem spatial_blockTime (i : Option ι) (a : ℤ) (n : ℕ) (s : ℝ) :
    ∀ᵐ y ∂G.mass,
      G.spatial i (G.flow.action ((a : ℝ) * ((G.timeStep : ℝ) * n + s)) y) =
        integerIterate T (G.integerSpeed i * a * (n : ℤ) +
          ⌊G.phase i y + (G.speed i : ℝ) * (a : ℝ) * s⌋) (G.spatial i y) := by
  filter_upwards [G.coordinate_equivariant i
    ((a : ℝ) * ((G.timeStep : ℝ) * n + s))] with y hy
  have heq := congrArg Prod.fst hy
  change G.spatial i (G.flow.action ((a : ℝ) * ((G.timeStep : ℝ) * n + s)) y) =
    integerIterate T
      ⌊G.phase i y + (G.speed i : ℝ) * ((a : ℝ) * ((G.timeStep : ℝ) * n + s))⌋
      (G.spatial i y) at heq
  have hr : G.phase i y + (G.speed i : ℝ) *
      ((a : ℝ) * ((G.timeStep : ℝ) * n + s)) =
      G.phase i y + (G.speed i : ℝ) * (a : ℝ) * s +
        ((G.integerSpeed i * a * (n : ℤ) : ℤ) : ℝ) := by
    push_cast
    rw [← G.speed_timeStep_real i]
    ring
  rw [hr, Int.floor_add_intCast] at heq
  simpa only [add_comm] using heq

end Geometry

end LinearPointwiseFull.PhaseOffsets

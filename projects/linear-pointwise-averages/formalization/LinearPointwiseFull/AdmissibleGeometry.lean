module

public import LinearPointwiseFull.ProductInvariantVanishing
public import LinearPointwiseFull.PairDomination

@[expose] public section

/-!
# Original-system geometric and conditional-law data

This file records the actual flow, suspension-coordinate cocycle, rational
speeds, parameter factor, and the three original-system laws in the
manuscript's definition. It does not assert a selected-law product formula,
a copy theorem, or admissibility of a new extension.

The distal condition on the parameter time-step is intentionally separate:
this record is the geometric part of admissibility, not a replacement for
a mathematical definition of relative distality or its classical theorems.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace LinearPointwiseFull.AdmissibleGeometry

open ConditionalJoinings

/-- A jointly measurable probability-preserving real action. -/
structure ProbabilityFlow (Y : Type*) [MeasurableSpace Y] (ν : Measure Y) where
  action : ℝ → Y → Y
  zero : ∀ y, action 0 y = y
  add : ∀ s t y, action (s + t) y = action s (action t y)
  jointly_measurable : Measurable (fun ty : ℝ × Y => action ty.1 ty.2)
  preserving : ∀ t, MeasurePreserving (action t) ν ν

namespace ProbabilityFlow

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- Every time map has its actual inverse at the opposite time. -/
def timeEquiv (S : ProbabilityFlow Y ν) (t : ℝ) : Y ≃ᵐ Y where
  toFun := S.action t
  invFun := S.action (-t)
  left_inv y := by rw [← S.add, neg_add_cancel, S.zero]
  right_inv y := by rw [← S.add, add_neg_cancel, S.zero]
  measurable_toFun := (S.preserving t).measurable
  measurable_invFun := (S.preserving (-t)).measurable

@[simp] theorem timeEquiv_apply (S : ProbabilityFlow Y ν) (t : ℝ) (y : Y) :
    S.timeEquiv t y = S.action t y := rfl

theorem action_commute (S : ProbabilityFlow Y ν) (s t : ℝ) :
    Function.Commute (S.action s) (S.action t) := by
  intro y
  rw [← S.add, ← S.add, add_comm]

theorem iterate_action (S : ProbabilityFlow Y ν) (t : ℝ) (n : ℕ) (y : Y) :
    (S.action t)^[n] y = S.action ((n : ℝ) * t) y :=
  FlowAverages.iterate_flow S.action S.zero S.add t n y

end ProbabilityFlow

/-- Lebesgue probability measure on the phase interval, represented on ℝ. -/
noncomputable def phaseMeasure : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

instance phaseMeasure_probability : IsProbabilityMeasure phaseMeasure := by
  constructor
  simp [phaseMeasure]

/-- The explicit suspension formula. Coordinates below have phase in [0,1). -/
noncomputable def suspensionMap {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (t : ℝ) (xu : X × ℝ) : X × ℝ :=
  (integerIterate T ⌊xu.2 + t⌋ xu.1, Int.fract (xu.2 + t))

theorem suspensionMap_integer {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (a : ℤ) (x : X) (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    suspensionMap T (a : ℝ) (x, u) = (integerIterate T a x, u) := by
  have hfloor : ⌊u⌋ = (0 : ℤ) := Int.floor_eq_zero_iff.mpr hu
  simp only [suspensionMap, Int.floor_add_intCast, hfloor, zero_add,
    Int.fract_add_intCast, Int.fract_eq_self.mpr hu]

/-- The geometric part of an original system. `none` is the distinguished
initial coordinate and `some i` are its finitely many outputs. -/
structure Geometry
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (π : X → Z) (T : X ≃ᵐ X)
    (Y B ι : Type*) [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι] where
  mass : Measure Y
  [probability : IsProbabilityMeasure mass]
  flow : ProbabilityFlow Y mass
  parameter : Y → B
  parameter_measurable : Measurable parameter
  parameter_flow : ProbabilityFlow B (mass.map parameter)
  parameter_equivariant : ∀ t,
    (parameter ∘ flow.action t) =ᵐ[mass] (parameter_flow.action t ∘ parameter)
  spatial : Option ι → Y → X
  phase : Option ι → Y → ℝ
  speed : Option ι → ℚ
  initial_speed : speed none = 1
  speed_nonzero : ∀ i, speed i ≠ 0
  phase_range : ∀ i y, phase i y ∈ Set.Ico (0 : ℝ) 1
  coordinate_preserving : ∀ i,
    MeasurePreserving (fun y => (spatial i y, phase i y)) mass (μ.prod phaseMeasure)
  coordinate_equivariant : ∀ i t,
    (fun y => (spatial i (flow.action t y), phase i (flow.action t y))) =ᵐ[mass]
      fun y => suspensionMap T ((speed i : ℝ) * t) (spatial i y, phase i y)
  parameter_spatial : Option ι → B → Z
  parameter_phase : Option ι → B → ℝ
  parameter_spatial_measurable : ∀ i, Measurable (parameter_spatial i)
  parameter_phase_measurable : ∀ i, Measurable (parameter_phase i)
  parameter_spatial_eq : ∀ i,
    (parameter_spatial i ∘ parameter) =ᵐ[mass] (π ∘ spatial i)
  parameter_phase_eq : ∀ i,
    (parameter_phase i ∘ parameter) =ᵐ[mass] phase i
  timeStep : ℕ
  timeStep_positive : 0 < timeStep
  integerSpeed : Option ι → ℤ
  speed_timeStep : ∀ i, (timeStep : ℚ) * speed i = (integerSpeed i : ℚ)

attribute [instance] Geometry.probability

/-- These are exactly the original-system conditional laws and initial/output
density bound. They say nothing about a selected limit or copied coordinates. -/
structure OriginalLaws
    {X Z Y B ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
    (G : Geometry μ π T Y B ι) : Prop where
  outputs : ∀ᵐ b ∂G.mass.map G.parameter,
    (conditionalLaw G.mass G.parameter b).map (fun y i => G.spatial (some i) y) =
      Measure.pi (fun i => conditionalLaw μ π (G.parameter_spatial (some i) b))
  initial : ∀ᵐ b ∂G.mass.map G.parameter,
    (conditionalLaw G.mass G.parameter b).map (G.spatial none) =
      conditionalLaw μ π (G.parameter_spatial none b)
  initial_output : ∀ i, ∀ᵐ b ∂G.mass.map G.parameter,
    (conditionalLaw G.mass G.parameter b).map (fun y => (G.spatial none y, G.spatial (some i) y)) =
      (conditionalLaw μ π (G.parameter_spatial none b)).prod
        (conditionalLaw μ π (G.parameter_spatial (some i) b))
  initial_output_density : ∃ C : ℝ≥0, ∀ i,
    G.mass.map (fun y => (G.spatial none y, G.spatial (some i) y)) ≤
      (C : ℝ≥0∞) • μ.prod μ


namespace Geometry

variable {X Z Y B ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}
  (G : Geometry μ π T Y B ι)

theorem spatial_preserving (i : Option ι) : MeasurePreserving (G.spatial i) G.mass μ := by
  exact measurePreserving_fst.comp (G.coordinate_preserving i)

theorem phase_preserving (i : Option ι) : MeasurePreserving (G.phase i) G.mass phaseMeasure := by
  exact measurePreserving_snd.comp (G.coordinate_preserving i)

theorem spatial_measurable (i : Option ι) : Measurable (G.spatial i) :=
  (G.spatial_preserving i).measurable

theorem phase_measurable (i : Option ι) : Measurable (G.phase i) :=
  (G.phase_preserving i).measurable

/-- The factor diagram is only required almost everywhere, as in the paper. -/
theorem parameter_spatial_preserving (hπ : Measurable π) (i : Option ι) :
    MeasurePreserving (G.parameter_spatial i) (G.mass.map G.parameter) (μ.map π) := by
  constructor
  · exact G.parameter_spatial_measurable i
  · rw [Measure.map_map (G.parameter_spatial_measurable i) G.parameter_measurable]
    calc
      G.mass.map (G.parameter_spatial i ∘ G.parameter) = G.mass.map (π ∘ G.spatial i) :=
        Measure.map_congr (G.parameter_spatial_eq i)
      _ = (G.mass.map (G.spatial i)).map π :=
        (Measure.map_map hπ (G.spatial_measurable i)).symm
      _ = μ.map π := by rw [(G.spatial_preserving i).map_eq]

theorem integerSpeed_ne_zero (i : Option ι) : G.integerSpeed i ≠ 0 := by
  intro hi
  have hh : (G.timeStep : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt G.timeStep_positive)
  have hs := G.speed_timeStep i
  rw [hi, Int.cast_zero] at hs
  exact (mul_ne_zero hh (G.speed_nonzero i)) hs

theorem initial_integerSpeed : G.integerSpeed none = (G.timeStep : ℤ) := by
  have hs := G.speed_timeStep none
  rw [G.initial_speed, mul_one] at hs
  exact_mod_cast hs.symm

theorem speed_timeStep_real (i : Option ι) :
    (G.timeStep : ℝ) * (G.speed i : ℝ) = (G.integerSpeed i : ℝ) := by
  exact_mod_cast G.speed_timeStep i

/-- Every integer multiple of the common phase period fixes the phase and
acts by the stated integer power on the spatial coordinate. -/
theorem coordinate_integerTime (i : Option ι) (a : ℤ) :
    (fun y => (G.spatial i (G.flow.action ((G.timeStep : ℝ) * (a : ℝ)) y),
      G.phase i (G.flow.action ((G.timeStep : ℝ) * (a : ℝ)) y))) =ᵐ[G.mass]
    fun y => (integerIterate T (G.integerSpeed i * a) (G.spatial i y), G.phase i y) := by
  have ht : (G.speed i : ℝ) * ((G.timeStep : ℝ) * (a : ℝ)) =
      ((G.integerSpeed i * a : ℤ) : ℝ) := by
    rw [Int.cast_mul, ← G.speed_timeStep_real i]
    ring
  filter_upwards [G.coordinate_equivariant i ((G.timeStep : ℝ) * (a : ℝ))] with y hy
  rw [ht, suspensionMap_integer T (G.integerSpeed i * a) (G.spatial i y) (G.phase i y)
    (G.phase_range i y)] at hy
  exact hy

theorem spatial_integerTime (i : Option ι) (a : ℤ) :
    (G.spatial i ∘ G.flow.action ((G.timeStep : ℝ) * (a : ℝ))) =ᵐ[G.mass]
      (integerIterate T (G.integerSpeed i * a) ∘ G.spatial i) := by
  filter_upwards [G.coordinate_integerTime i a] with y hy
  exact congrArg Prod.fst hy

theorem phase_integerTime (i : Option ι) (a : ℤ) :
    (G.phase i ∘ G.flow.action ((G.timeStep : ℝ) * (a : ℝ))) =ᵐ[G.mass] G.phase i := by
  filter_upwards [G.coordinate_integerTime i a] with y hy
  exact congrArg Prod.snd hy

theorem spatial_timeStep (i : Option ι) :
    (G.spatial i ∘ G.flow.action (G.timeStep : ℝ)) =ᵐ[G.mass]
      (integerIterate T (G.integerSpeed i) ∘ G.spatial i) := by
  simpa only [Int.cast_one, mul_one] using G.spatial_integerTime i 1

theorem phase_timeStep (i : Option ι) :
    (G.phase i ∘ G.flow.action (G.timeStep : ℝ)) =ᵐ[G.mass] G.phase i := by
  simpa only [Int.cast_one, mul_one] using G.phase_integerTime i 1

end Geometry

end LinearPointwiseFull.AdmissibleGeometry

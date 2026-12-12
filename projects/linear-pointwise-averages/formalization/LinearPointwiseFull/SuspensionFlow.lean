module

public import LinearPointwiseFull.AdmissibleGeometry
public import LinearPointwiseFull.AEFactorDynamics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-!
# The actual unit-roof suspension flow

The state space is the measurably equivalent model `UnitAddCircle × X`.
Its phase coordinate is the canonical representative in [0,1); its spatial
coordinate follows the exact integer-floor cocycle in the manuscript.
Preservation of probability is proved as a skew product over Haar rotation.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace LinearPointwiseFull.SuspensionFlow

open AdmissibleGeometry ConditionalBessel

instance circle_probability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

noncomputable def phaseRep (u : UnitAddCircle) : ℝ :=
  ((AddCircle.measurableEquivIco (1 : ℝ) 0 u : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)

theorem phaseRep_measurable : Measurable phaseRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

theorem phaseRep_range (u : UnitAddCircle) : phaseRep u ∈ Set.Ico (0 : ℝ) 1 := by
  simpa only [phaseRep, zero_add] using (AddCircle.measurableEquivIco (1 : ℝ) 0 u).property

@[simp] theorem phaseRep_coe (x : ℝ) : phaseRep (x : UnitAddCircle) = Int.fract x := by
  change ((AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle)) : ℝ) = Int.fract x
  simpa only [div_one, mul_one] using AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) x

@[simp] theorem coe_phaseRep (u : UnitAddCircle) : (phaseRep u : UnitAddCircle) = u := by
  exact AddCircle.coe_equivIco

theorem phaseRep_add (u : UnitAddCircle) (t : ℝ) :
    phaseRep (u + (t : UnitAddCircle)) = Int.fract (phaseRep u + t) := by
  rw [← phaseRep_coe]
  congr 1
  simp

/-- Haar probability on the circle is sent to actual Lebesgue probability
on [0,1) by the chosen representative. -/
theorem phaseRep_preserving :
    MeasurePreserving phaseRep (volume : Measure UnitAddCircle) phaseMeasure := by
  have hmk : MeasurePreserving ((↑) : ℝ → UnitAddCircle) phaseMeasure volume := by
    simpa only [phaseMeasure, zero_add, restrict_Ico_eq_restrict_Ioc] using
      UnitAddCircle.measurePreserving_mk (0 : ℝ)
  constructor
  · exact phaseRep_measurable
  · rw [← hmk.map_eq, Measure.map_map phaseRep_measurable hmk.measurable]
    have heq : (phaseRep ∘ ((↑) : ℝ → UnitAddCircle)) =ᵐ[phaseMeasure] id := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      change phaseRep (x : UnitAddCircle) = x
      rw [phaseRep_coe, Int.fract_eq_self.mpr hx]
    rw [Measure.map_congr heq, Measure.map_id]

theorem measurable_integerIterate_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) :
    Measurable (fun kx : ℤ × X => integerIterate T kx.1 kx.2) :=
  measurable_from_prod_countable_right (fun k => measurable_integerIterate T k)

noncomputable def action {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (t : ℝ) (ux : UnitAddCircle × X) : UnitAddCircle × X :=
  (ux.1 + (t : UnitAddCircle), integerIterate T ⌊phaseRep ux.1 + t⌋ ux.2)

theorem action_zero {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (ux : UnitAddCircle × X) : action T 0 ux = ux := by
  have hz : ⌊phaseRep ux.1⌋ = (0 : ℤ) := Int.floor_eq_zero_iff.mpr (phaseRep_range _)
  simp [action, hz]

/-- The integer floor cocycle is an exact identity, including endpoint cases. -/
theorem floor_cocycle (u : UnitAddCircle) (s t : ℝ) :
    ⌊phaseRep u + (s + t)⌋ =
      ⌊phaseRep (u + (t : UnitAddCircle)) + s⌋ + ⌊phaseRep u + t⌋ := by
  rw [phaseRep_add]
  have hsum : phaseRep u + (s + t) =
      (Int.fract (phaseRep u + t) + s) + (⌊phaseRep u + t⌋ : ℝ) := by
    have h := Int.fract_add_floor (phaseRep u + t)
    linarith
  rw [hsum, Int.floor_add_intCast]

theorem action_add {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (s t : ℝ) (ux : UnitAddCircle × X) :
    action T (s + t) ux = action T s (action T t ux) := by
  apply Prod.ext
  · simp [action, add_comm, add_left_comm, add_assoc]
  · change integerIterate T ⌊phaseRep ux.1 + (s + t)⌋ ux.2 =
      integerIterate T ⌊phaseRep (ux.1 + (t : UnitAddCircle)) + s⌋
        (integerIterate T ⌊phaseRep ux.1 + t⌋ ux.2)
    rw [floor_cocycle, integerIterate_add]

theorem action_jointly_measurable {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) :
    Measurable (fun tu : ℝ × (UnitAddCircle × X) => action T tu.1 tu.2) := by
  apply Measurable.prodMk
  · exact (measurable_fst.comp measurable_snd).add
      (AddCircle.measurable_mk'.comp measurable_fst)
  · exact (measurable_integerIterate_apply T).comp
      (((phaseRep_measurable.comp (measurable_fst.comp measurable_snd)).add
        measurable_fst).floor.prodMk (measurable_snd.comp measurable_snd))

theorem action_preserving {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (t : ℝ) :
    MeasurePreserving (action T t) ((volume : Measure UnitAddCircle).prod μ)
      ((volume : Measure UnitAddCircle).prod μ) := by
  have hrot : MeasurePreserving (fun u : UnitAddCircle => u + (t : UnitAddCircle)) volume volume :=
    measurePreserving_add_right volume (t : UnitAddCircle)
  change MeasurePreserving (fun ux : UnitAddCircle × X =>
    (ux.1 + (t : UnitAddCircle), integerIterate T ⌊phaseRep ux.1 + t⌋ ux.2)) _ _
  apply hrot.skew_product (g := fun u x => integerIterate T ⌊phaseRep u + t⌋ x)
  · exact (measurable_integerIterate_apply T).comp
      (((phaseRep_measurable.comp measurable_fst).add measurable_const).floor.prodMk measurable_snd)
  · exact Filter.Eventually.of_forall (fun u =>
      (measurePreserving_integerIterate T hT ⌊phaseRep u + t⌋).map_eq)

noncomputable def flow {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) :
    ProbabilityFlow (UnitAddCircle × X) ((volume : Measure UnitAddCircle).prod μ) where
  action := action T
  zero := action_zero T
  add := action_add T
  jointly_measurable := action_jointly_measurable T
  preserving := action_preserving μ T hT

/-- The circle model has exactly the manuscript's suspension coordinates. -/
theorem coordinate_action {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (t : ℝ) (ux : UnitAddCircle × X) :
    ((action T t ux).2, phaseRep (action T t ux).1) =
      suspensionMap T t (ux.2, phaseRep ux.1) := by
  simp only [action, suspensionMap, phaseRep_add]

theorem coordinate_preserving {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun ux : UnitAddCircle × X => (ux.2, phaseRep ux.1))
      ((volume : Measure UnitAddCircle).prod μ) (μ.prod phaseMeasure) := by
  exact (Measure.measurePreserving_swap (μ := phaseMeasure) (ν := μ)).comp
    (phaseRep_preserving.prod (MeasurePreserving.id μ))


/-- The constructed state space is explicitly measurably isomorphic to
`X × [0,1)`, with `0+1` retained in the subtype to match Mathlib's chart. -/
noncomputable def intervalChart (X : Type*) [MeasurableSpace X] :
    (UnitAddCircle × X) ≃ᵐ (X × Set.Ico (0 : ℝ) (0 + 1)) :=
  ((AddCircle.measurableEquivIco (1 : ℝ) 0).prodCongr (MeasurableEquiv.refl X)).trans
    MeasurableEquiv.prodComm

@[simp] theorem intervalChart_spatial {X : Type*} [MeasurableSpace X]
    (ux : UnitAddCircle × X) : (intervalChart X ux).1 = ux.2 := rfl

@[simp] theorem intervalChart_phase {X : Type*} [MeasurableSpace X]
    (ux : UnitAddCircle × X) : ((intervalChart X ux).2 : ℝ) = phaseRep ux.1 := rfl


/-- Integer suspension times fix the phase exactly. -/
theorem action_integer {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (a : ℤ) (ux : UnitAddCircle × X) :
    action T (a : ℝ) ux = (ux.1, integerIterate T a ux.2) := by
  have hfloor : ⌊phaseRep ux.1⌋ = (0 : ℤ) := Int.floor_eq_zero_iff.mpr (phaseRep_range _)
  have hcast : ((a : ℝ) : UnitAddCircle) = 0 := by
    simpa using (AddCircle.coe_fract (a : ℝ)).symm
  simp only [action, hcast, add_zero, Int.floor_add_intCast, hfloor, zero_add]

@[simp] theorem action_one {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (ux : UnitAddCircle × X) : action T 1 ux = (ux.1, T ux.2) := by
  simpa only [Int.cast_one, integerIterate, Function.iterate_one] using action_integer T 1 ux

end LinearPointwiseFull.SuspensionFlow

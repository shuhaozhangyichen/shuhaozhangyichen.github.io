module

public import LinearPointwiseFull.SelectedExtensionFlow

@[expose] public section

/-!
# Geometric construction of the witness extension

Every new output is a specified old spatial coordinate at a specified slot.
The construction proves its flow, parameter factor, suspension speed, and
common positive integer period. The conditional laws of the extension are
not fields of this construction and must be proved by the small/copy and
extremal arguments.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace LinearPointwiseFull.SelectedExtensionGeometry

open AdmissibleGeometry SelectedExtensionFlow

theorem natAbs_div_eq_sign (a : ℤ) (ha : a ≠ 0) :
    (a.natAbs : ℚ) / (a : ℚ) = (a.sign : ℚ) := by
  apply (div_eq_iff (by exact_mod_cast ha : (a : ℚ) ≠ 0)).mpr
  have h := congrArg (fun z : ℤ => (z : ℚ)) (Int.sign_mul_self_eq_natAbs a).symm
  simpa only [Int.cast_natCast, Int.cast_mul] using h

noncomputable def geometry
    {X Z Y B ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
    (G : Geometry μ π T Y B ι)
    {J : Type*} [Fintype J] (a : J → ℤ) (ha : ∀ j, a j ≠ 0) (b : J)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ j, MeasurePreserving (fun x : J → Y => x j) ρ G.mass)
    (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun j => (a j : ℝ)) t) ρ ρ)
    {K : Type*} [Fintype K] (selection : K → J × Option ι) :
    Geometry μ π T (J → Y) (J → B) K := by
  let idx : Option K → J × Option ι := fun k => Option.casesOn k (b, none) selection
  let c : J → ℝ := fun j => (a j : ℝ) / (a b : ℝ)
  let SF : ProbabilityFlow (J → Y) ρ := rescaledFlow G.flow a b ρ hinv
  let PP : (J → Y) → (J → B) := parameterArray G.parameter
  have hPP : Measurable PP := measurable_parameterArray G.parameter G.parameter_measurable
  have hbasepres (t : ℝ) : MeasurePreserving (diagonalAction G.parameter_flow c t)
      (ρ.map PP) (ρ.map PP) :=
    parameterArray_preserving G.mass (G.mass.map G.parameter) G.flow G.parameter_flow G.parameter
      G.parameter_measurable G.parameter_equivariant ρ hmarg c t
      (rescaled_preserving G.flow a b ρ hinv t)
  have hspeed (k : Option K) :
      (((a b).natAbs * G.timeStep : ℕ) : ℚ) *
        (G.speed (idx k).2 * (a (idx k).1 : ℚ) / (a b : ℚ)) =
        ((G.integerSpeed (idx k).2 * (a (idx k).1 * (a b).sign) : ℤ) : ℚ) := by
    calc
      _ = ((G.timeStep : ℚ) * G.speed (idx k).2) * (a (idx k).1 : ℚ) *
          ((a b).natAbs : ℚ) / (a b : ℚ) := by push_cast; ring
      _ = (G.integerSpeed (idx k).2 : ℚ) * (a (idx k).1 : ℚ) *
          (((a b).natAbs : ℚ) / (a b : ℚ)) := by rw [G.speed_timeStep]; ring
      _ = _ := by rw [natAbs_div_eq_sign (a b) (ha b)]; push_cast; ring
  refine {
    mass := ρ
    flow := SF
    parameter := PP
    parameter_measurable := hPP
    parameter_flow := {
      action := diagonalAction G.parameter_flow c
      zero := diagonalAction_zero G.parameter_flow c
      add := diagonalAction_add G.parameter_flow c
      jointly_measurable := diagonalAction_jointly_measurable G.parameter_flow c
      preserving := hbasepres }
    parameter_equivariant := ?_
    spatial := fun k x => G.spatial (idx k).2 (x (idx k).1)
    phase := fun k x => G.phase (idx k).2 (x (idx k).1)
    speed := fun k => G.speed (idx k).2 * (a (idx k).1 : ℚ) / (a b : ℚ)
    initial_speed := ?_
    speed_nonzero := ?_
    phase_range := fun k x => G.phase_range (idx k).2 (x (idx k).1)
    coordinate_preserving := fun k => (G.coordinate_preserving (idx k).2).comp (hmarg (idx k).1)
    coordinate_equivariant := ?_
    parameter_spatial := fun k z => G.parameter_spatial (idx k).2 (z (idx k).1)
    parameter_phase := fun k z => G.parameter_phase (idx k).2 (z (idx k).1)
    parameter_spatial_measurable := fun k =>
      (G.parameter_spatial_measurable (idx k).2).comp (measurable_pi_apply (idx k).1)
    parameter_phase_measurable := fun k =>
      (G.parameter_phase_measurable (idx k).2).comp (measurable_pi_apply (idx k).1)
    parameter_spatial_eq := ?_
    parameter_phase_eq := ?_
    timeStep := (a b).natAbs * G.timeStep
    timeStep_positive := Nat.mul_pos (Int.natAbs_pos.mpr (ha b)) G.timeStep_positive
    integerSpeed := fun k => G.integerSpeed (idx k).2 * (a (idx k).1 * (a b).sign)
    speed_timeStep := hspeed }
  · intro t
    exact parameterArray_equivariant_ae G.mass (G.mass.map G.parameter) G.flow G.parameter_flow
      G.parameter G.parameter_equivariant ρ hmarg c t
  · change G.speed none * (a b : ℚ) / (a b : ℚ) = 1
    rw [G.initial_speed, one_mul, div_self (by exact_mod_cast ha b)]
  · intro k
    exact div_ne_zero (mul_ne_zero (G.speed_nonzero _) (by exact_mod_cast ha (idx k).1))
      (by exact_mod_cast ha b)
  · intro k t
    have h := (hmarg (idx k).1).quasiMeasurePreserving.ae
      (G.coordinate_equivariant (idx k).2 (c (idx k).1 * t))
    filter_upwards [h] with x hx
    change (G.spatial (idx k).2 (G.flow.action (c (idx k).1 * t) (x (idx k).1)),
      G.phase (idx k).2 (G.flow.action (c (idx k).1 * t) (x (idx k).1))) = _
    rw [hx]
    congr 1
    dsimp [c]
    push_cast
    ring
  · intro k
    exact (hmarg (idx k).1).quasiMeasurePreserving.ae (G.parameter_spatial_eq (idx k).2)
  · intro k
    exact (hmarg (idx k).1).quasiMeasurePreserving.ae (G.parameter_phase_eq (idx k).2)


section Coordinates

variable {X Z Y B ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace B] [Fintype ι]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}
  (G : Geometry μ π T Y B ι)
  {J : Type*} [Fintype J] (a : J → ℤ) (ha : ∀ j, a j ≠ 0) (b : J)
  (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
  (hmarg : ∀ j, MeasurePreserving (fun x : J → Y => x j) ρ G.mass)
  (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun j => (a j : ℝ)) t) ρ ρ)
  {K : Type*} [Fintype K] (selection : K → J × Option ι)

@[simp] theorem initial_spatial (x : J → Y) :
    (geometry μ π T G a ha b ρ hmarg hinv selection).spatial none x = G.spatial none (x b) := rfl

@[simp] theorem output_spatial (k : K) (x : J → Y) :
    (geometry μ π T G a ha b ρ hmarg hinv selection).spatial (some k) x =
      G.spatial (selection k).2 (x (selection k).1) := rfl

@[simp] theorem output_speed (k : K) :
    (geometry μ π T G a ha b ρ hmarg hinv selection).speed (some k) =
      G.speed (selection k).2 * (a (selection k).1 : ℚ) / (a b : ℚ) := rfl

@[simp] theorem common_period :
    (geometry μ π T G a ha b ρ hmarg hinv selection).timeStep = (a b).natAbs * G.timeStep := rfl

theorem anchor_preserving :
    MeasurePreserving (fun x : J → Y => x b)
      (geometry μ π T G a ha b ρ hmarg hinv selection).mass G.mass := hmarg b

theorem anchor_equivariant (t : ℝ) :
    Function.Semiconj (fun x : J → Y => x b)
      ((geometry μ π T G a ha b ρ hmarg hinv selection).flow.action t) (G.flow.action t) := by
  exact anchor_semiconj G.flow a b (ha b) t

/-- At the new common period, every old parameter coordinate runs by the
integer multiple `a_j * sign(a_b)` of the old common period. -/
theorem parameter_action_period (z : J → B) (j : J) :
    (geometry μ π T G a ha b ρ hmarg hinv selection).parameter_flow.action
      (((a b).natAbs * G.timeStep : ℕ) : ℝ) z j =
    G.parameter_flow.action (((a j * (a b).sign : ℤ) : ℝ) * (G.timeStep : ℝ)) (z j) := by
  change G.parameter_flow.action
    ((a j : ℝ) / (a b : ℝ) * (((a b).natAbs * G.timeStep : ℕ) : ℝ)) (z j) = _
  have habs : ((a b).natAbs : ℝ) / (a b : ℝ) = ((a b).sign : ℝ) := by
    apply (div_eq_iff (by exact_mod_cast ha b : (a b : ℝ) ≠ 0)).mpr
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.sign_mul_self_eq_natAbs (a b)).symm
    simpa only [Int.cast_natCast, Int.cast_mul] using h
  congr 1
  calc
    _ = (a j : ℝ) * (((a b).natAbs : ℝ) / (a b : ℝ)) * (G.timeStep : ℝ) := by
      push_cast
      ring
    _ = _ := by rw [habs]; push_cast; ring

end Coordinates

/-- The extra output entries at non-anchor active slots. The Boolean value
`true` chooses the old output list; `false` chooses the initial point. -/
def ExtraOutputIndex {J ι : Type*} (active : Finset J) (b : J) (useOutputs : J → Bool) : Type _ :=
  {p : J × Option ι // p.1 ∈ active ∧ p.1 ≠ b ∧ p.2.isSome = useOutputs p.1}

noncomputable instance extraOutputIndex_fintype
    {J ι : Type*} [Fintype J] [Fintype ι]
    (active : Finset J) (b : J) (useOutputs : J → Bool) :
    Fintype (ExtraOutputIndex (ι := ι) active b useOutputs) := by
  classical
  unfold ExtraOutputIndex
  infer_instance

/-- The exact output index set in the witness extension: all retained old
outputs at the anchor, together with the chosen lists away from it. -/
abbrev WitnessOutputIndex {J ι : Type*} (active : Finset J) (b : J) (useOutputs : J → Bool) :=
  ι ⊕ ExtraOutputIndex (ι := ι) active b useOutputs

def witnessSelection {J ι : Type*} (active : Finset J) (b : J) (useOutputs : J → Bool) :
    WitnessOutputIndex (ι := ι) active b useOutputs → J × Option ι
  | Sum.inl i => (b, some i)
  | Sum.inr p => p.val

theorem witnessSelection_injective
    {J ι : Type*} (active : Finset J) (b : J) (useOutputs : J → Bool) :
    Function.Injective (witnessSelection (ι := ι) active b useOutputs) := by
  intro u v huv
  cases u with
  | inl i =>
      cases v with
      | inl j =>
          have h := congrArg Prod.snd huv
          exact congrArg Sum.inl (Option.some.inj h)
      | inr p =>
          have h := congrArg Prod.fst huv
          exact False.elim (p.property.2.1 h.symm)
  | inr p =>
      cases v with
      | inl i =>
          have h := congrArg Prod.fst huv
          exact False.elim (p.property.2.1 h)
      | inr q =>
          exact congrArg Sum.inr (Subtype.ext huv)

end LinearPointwiseFull.SelectedExtensionGeometry

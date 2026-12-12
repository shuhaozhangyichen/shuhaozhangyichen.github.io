module

public import LinearPointwiseFull.ComplementaryRelativeMixing
public import LinearPointwiseFull.SelectedOutputCentering

@[expose] public section

/-!
# Complementary observation systems of an actual selected output sublist

Coordinates, base labels, marginals and the signed time-step action are
constructed from the original geometry and the selected law. The conditional
laws of proper sublists and the separate conditional Bessel statement are
explicit inputs; the observation-system structure is not assumed.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace LinearPointwiseFull.SelectedCopyData

open AdmissibleGeometry SelectedExtensionFlow SelectedExtension ConditionalJoinings
  CopyReplacement RepeatedObservation ConditionalBesselTransfer SharedObservation

variable {X Z Y B ι I A : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [Fintype ι] [Fintype I] [Fintype A] [DecidableEq A]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

def coordinate (G : Geometry μ π T Y B ι) (q : A → ι × I) (j : A) (y : I → Y) : X :=
  G.spatial (some (q j).1) (y (q j).2)

def label (G : Geometry μ π T Y B ι) (q : A → ι × I) (j : A) (p : I → B) : Z :=
  G.parameter_spatial (some (q j).1) (p (q j).2)

def slope (G : Geometry μ π T Y B ι) (a : I → ℤ) (q : A → ι × I) (j : A) : ℤ :=
  G.integerSpeed (some (q j).1) * a (q j).2

theorem coordinate_measurable (G : Geometry μ π T Y B ι) (q : A → ι × I) (j : A) :
    Measurable (coordinate G q j) :=
  (G.spatial_measurable (some (q j).1)).comp (measurable_pi_apply _)

theorem label_measurable (G : Geometry μ π T Y B ι) (q : A → ι × I) (j : A) :
    Measurable (label G q j) :=
  (G.parameter_spatial_measurable (some (q j).1)).comp (measurable_pi_apply _)

theorem coordinate_preserving (G : Geometry μ π T Y B ι)
    (ρ : Measure (I → Y))
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (q : A → ι × I) (j : A) : MeasurePreserving (coordinate G q j) ρ μ :=
  (G.spatial_preserving (some (q j).1)).comp (hmarg (q j).2)

theorem coordinate_factor_ae (G : Geometry μ π T Y B ι)
    (ρ : Measure (I → Y))
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (q : A → ι × I) (j : A) :
    ∀ᵐ y ∂ρ, π (coordinate G q j y) = label G q j (parameterArray G.parameter y) := by
  filter_upwards [(hmarg (q j).2).quasiMeasurePreserving.ae
    (G.parameter_spatial_eq (some (q j).1))] with y hy
  exact hy.symm

noncomputable def jointData (G : Geometry μ π T Y B ι)
    (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (q : A → ι × I)
    (hproper : ∀ j, ∀ᵐ p ∂ρ.map (parameterArray G.parameter),
      (conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y (k : Other j) => coordinate G q k.val y) =
        Measure.pi (fun k : Other j => conditionalLaw μ π (label G q k.val p))) :
    JointData (ι := A) (P := I → B) ρ μ π where
  parameter := parameterArray G.parameter
  coordinate := coordinate G q
  label := label G q
  parameter_measurable := measurable_parameterArray G.parameter G.parameter_measurable
  coordinate_measurable := coordinate_measurable G q
  label_measurable := label_measurable G q
  marginal j := (coordinate_preserving G ρ hmarg q j).map_eq
  factor_ae := coordinate_factor_ae G ρ hmarg q
  proper_law := hproper

noncomputable def timeStepAction (G : Geometry μ π T Y B ι) (a : I → ℤ) :
    (I → Y) ≃ᵐ (I → Y) :=
  MeasurableEquiv.piCongrRight (fun i => G.flow.timeEquiv ((a i : ℝ) * G.timeStep))

noncomputable def parameterTimeStepAction (G : Geometry μ π T Y B ι) (a : I → ℤ) :
    (I → B) ≃ᵐ (I → B) :=
  MeasurableEquiv.piCongrRight (fun i => G.parameter_flow.timeEquiv ((a i : ℝ) * G.timeStep))

theorem timeStepAction_preserving (G : Geometry μ π T Y B ι)
    (ρ : Measure (I → Y)) (a : I → ℤ)
    (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun i => (a i : ℝ)) t) ρ ρ) :
    MeasurePreserving (timeStepAction G a) ρ ρ := hinv (G.timeStep : ℝ)

theorem parameter_timeStep_ae (G : Geometry μ π T Y B ι)
    (ρ : Measure (I → Y))
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass) (a : I → ℤ) :
    ∀ᵐ y ∂ρ, parameterArray G.parameter (timeStepAction G a y) =
      parameterTimeStepAction G a (parameterArray G.parameter y) :=
  parameterArray_equivariant_ae G.mass (G.mass.map G.parameter) G.flow G.parameter_flow
    G.parameter G.parameter_equivariant ρ hmarg (fun i => (a i : ℝ)) (G.timeStep : ℝ)

theorem coordinate_timeStep_ae (G : Geometry μ π T Y B ι)
    (ρ : Measure (I → Y))
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (a : I → ℤ) (q : A → ι × I) (j : A) :
    ∀ᵐ y ∂ρ, coordinate G q j (timeStepAction G a y) =
      integerIterate T (slope G a q j) (coordinate G q j y) := by
  filter_upwards [(hmarg (q j).2).quasiMeasurePreserving.ae
    (G.spatial_integerTime (some (q j).1) (a (q j).2))] with y hy
  change G.spatial (some (q j).1)
    (G.flow.action ((a (q j).2 : ℝ) * G.timeStep) (y (q j).2)) = _
  simpa only [Function.comp_apply, slope, coordinate, mul_comm (G.timeStep : ℝ)] using hy

/-- This precise property is supplied by the conditional-square argument.
It concerns the actual complementary kernel, and asserts no rank or selected
average convergence conclusion. -/
def ComplementaryBesselProperty
    (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (d : JointData (ι := A) (P := I → B) ρ μ π) (b : A → ℤ) : Prop :=
  ∀ j (H : ReducedSpace (P := I → B) (X := X) j → ℝ)
    (hH : Measurable H) (hHb : ∀ x, ‖H x‖ ≤ 1),
    factorAverage (reducedMass ρ μ π d j) Prod.fst H
      =ᵐ[(reducedMass ρ μ π d j).map Prod.fst] 0 →
    (memLp_boundedKernelAverage μ (complementaryKernel ρ μ π d j) H hH hHb).toLp
      (kernelAverage (complementaryKernel ρ μ π d j) H) ∈
        ConditionalBessel.besselClosure μ π T (b j)

noncomputable def observationSystem (G : Geometry μ π T Y B ι)
    (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (a : I → ℤ) (ha : ∀ i, a i ≠ 0)
    (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun i => (a i : ℝ)) t) ρ ρ)
    (q : A → ι × I)
    (hproper : ∀ j, ∀ᵐ p ∂ρ.map (parameterArray G.parameter),
      (conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y (k : Other j) => coordinate G q k.val y) =
        Measure.pi (fun k : Other j => conditionalLaw μ π (label G q k.val p)))
    (hπ : Measurable π) (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T R) (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (hBessel : ComplementaryBesselProperty (T := T) ρ (jointData G ρ hmarg q hproper) (slope G a q))
    (j : A) : ObservationSystem μ π T :=
  complementaryObservationSystem_of_relativeWeaklyMixing ρ μ π (jointData G ρ hmarg q hproper)
    hπ T R hT hfactor hmix (timeStepAction G a) (parameterTimeStepAction G a)
    (slope G a q) (fun j => mul_ne_zero (G.integerSpeed_ne_zero _) (ha _))
    (timeStepAction_preserving G ρ a hinv) (parameter_timeStep_ae G ρ hmarg a)
    (coordinate_timeStep_ae G ρ hmarg a q) hBessel j

end LinearPointwiseFull.SelectedCopyData

module

public import LinearPointwiseFull.FullParameterConditionalLift
public import LinearPointwiseFull.SelectedCopyData
public import LinearPointwiseFull.DistalFlowPowers
public import LinearPointwiseFull.ExternalPublished

@[expose] public section

/-!
# Full-parameter lifting for actual selected spatial coordinates

The full selected parameter measure is an actual invariant finite joining
of signed powers of the original distal parameter system. Any finite group
of actual spatial coordinates whose coarse conditional law is a product
therefore has the same product law over the full parameter array, using the
explicit classical disjointness principles.
-/

open MeasureTheory ProbabilityTheory Filter

namespace LinearPointwiseFull.SelectedParameterLift

open AdmissibleGeometry SelectedExtensionFlow SelectedCopyData ConditionalJoinings
  DistalModel DistalClassicalInterfaces DistalFlowPowers FullParameterConditionalLift
  RelativeMixingBridge

variable {X Z Y B C ι I A : Type*}
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  [Fintype ι] [Fintype I] [Fintype A]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

theorem parameterTimeStep_preserving
    (G : Geometry μ π T Y B ι) (ρ : Measure (I → Y))
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (a : I → ℤ)
    (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun i => (a i : ℝ)) t) ρ ρ) :
    MeasurePreserving (parameterTimeStepAction G a)
      (ρ.map (parameterArray G.parameter)) (ρ.map (parameterArray G.parameter)) :=
  factor_measurePreserving ρ (parameterArray G.parameter)
    (measurable_parameterArray G.parameter G.parameter_measurable)
    (timeStepAction G a) (parameterTimeStepAction G a)
    (timeStepAction_preserving G ρ a hinv) (parameter_timeStep_ae G ρ hmarg a)

theorem parameterArray_eval_preserving
    (G : Geometry μ π T Y B ι) (ρ : Measure (I → Y))
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass) (i : I) :
    MeasurePreserving (fun p : I → B => p i)
      (ρ.map (parameterArray G.parameter)) (G.mass.map G.parameter) := by
  refine ⟨measurable_pi_apply i, ?_⟩
  rw [Measure.map_map (measurable_pi_apply i)
    (measurable_parameterArray G.parameter G.parameter_measurable)]
  change ρ.map (G.parameter ∘ (fun y : I → Y => y i)) = _
  rw [← Measure.map_map G.parameter_measurable (measurable_pi_apply i), (hmarg i).map_eq]

/-- The full selected parameter is distal under its actual integer-time
map; the only external input here is the registered finite-joining closure. -/
theorem parameterTimeStep_distal
    (G : Geometry μ π T Y B ι) (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (a : I → ℤ)
    (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun i => (a i : ℝ)) t) ρ ρ)
    (hD : Distal (G.mass.map G.parameter)
      (G.parameter_flow.timeEquiv (G.timeStep : ℝ))
      (G.parameter_flow.preserving (G.timeStep : ℝ))) :
    Distal (ρ.map (parameterArray G.parameter)) (parameterTimeStepAction G a)
      (parameterTimeStep_preserving G ρ hmarg a hinv) := by
  letI : IsProbabilityMeasure (G.mass.map G.parameter) :=
    (Measure.isProbabilityMeasure_map_iff G.parameter_measurable.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (ρ.map (parameterArray G.parameter)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_parameterArray G.parameter G.parameter_measurable).aemeasurable).mpr inferInstance
  exact Published.kklr_distal_finite_joining (fun _ : I => G.mass.map G.parameter)
    (fun _ => inferInstance)
    (fun i => G.parameter_flow.timeEquiv ((a i : ℝ) * G.timeStep))
    (fun i => G.parameter_flow.preserving ((a i : ℝ) * G.timeStep))
    (fun i => distal_integer_time G.parameter_flow (G.timeStep : ℝ) hD (a i))
    (ρ.map (parameterArray G.parameter)) inferInstance
    (fun i => (parameterArray_eval_preserving G ρ hmarg i).map_eq)
    (parameterTimeStep_preserving G ρ hmarg a hinv)

def spatialCoordinate (G : Geometry μ π T Y B ι) (q : A → Option ι × I)
    (j : A) (y : I → Y) : X := G.spatial (q j).1 (y (q j).2)

def spatialLabel (G : Geometry μ π T Y B ι) (q : A → Option ι × I)
    (j : A) (p : I → B) : Z := G.parameter_spatial (q j).1 (p (q j).2)

def spatialSlope (G : Geometry μ π T Y B ι) (q : A → Option ι × I)
    (a : I → ℤ) (j : A) : ℤ := G.integerSpeed (q j).1 * a (q j).2

theorem spatialCoordinate_measurable (G : Geometry μ π T Y B ι)
    (q : A → Option ι × I) (j : A) : Measurable (spatialCoordinate G q j) :=
  (G.spatial_measurable (q j).1).comp (measurable_pi_apply _)

theorem spatialLabel_preserving (G : Geometry μ π T Y B ι)
    (ρ : Measure (I → Y))
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (hπ : Measurable π) (q : A → Option ι × I) (j : A) :
    MeasurePreserving (spatialLabel G q j) (ρ.map (parameterArray G.parameter)) (μ.map π) :=
  (G.parameter_spatial_preserving hπ (q j).1).comp
    (parameterArray_eval_preserving G ρ hmarg (q j).2)

theorem spatialCoordinate_factor (G : Geometry μ π T Y B ι)
    (ρ : Measure (I → Y))
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (q : A → Option ι × I) (j : A) :
    ∀ᵐ y ∂ρ, π (spatialCoordinate G q j y) =
      spatialLabel G q j (parameterArray G.parameter y) := by
  filter_upwards [(hmarg (q j).2).quasiMeasurePreserving.ae
    (G.parameter_spatial_eq (q j).1)] with y hy
  exact hy.symm

theorem spatialCoordinate_timeStep (G : Geometry μ π T Y B ι)
    (ρ : Measure (I → Y))
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (q : A → Option ι × I) (a : I → ℤ) (j : A) :
    ∀ᵐ y ∂ρ, spatialCoordinate G q j (timeStepAction G a y) =
      integerIterate T (spatialSlope G q a j) (spatialCoordinate G q j y) := by
  filter_upwards [(hmarg (q j).2).quasiMeasurePreserving.ae
    (G.spatial_integerTime (q j).1 (a (q j).2))] with y hy
  change G.spatial (q j).1
    (G.flow.action ((a (q j).2 : ℝ) * G.timeStep) (y (q j).2)) = _
  simpa only [Function.comp_apply, spatialSlope, spatialCoordinate,
    mul_comm (G.timeStep : ℝ)] using hy

/-- A finite group may contain the initial coordinate or outputs. Its
coarse factor is arbitrary as long as it contains the actual base labels
and intertwines the actual parameter action. -/
theorem spatial_product_full_parameter
    (hdisjoint : AbsoluteDistalDisjointnessPrinciple (C × (A → X)) (I → B) C)
    (G : Geometry μ π T Y B ι) (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
    (a : I → ℤ) (ha : ∀ i, a i ≠ 0)
    (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun i => (a i : ℝ)) t) ρ ρ)
    (hD : Distal (G.mass.map G.parameter)
      (G.parameter_flow.timeEquiv (G.timeStep : ℝ))
      (G.parameter_flow.preserving (G.timeStep : ℝ)))
    (hπ : Measurable π) (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T R) (hmix : RelativeWeaklyMixing μ π T)
    (q : A → Option ι × I)
    (ψ : (I → B) → C) (hψ : Measurable ψ) (V : C ≃ᵐ C)
    (hψV : ∀ p, ψ (parameterTimeStepAction G a p) = V (ψ p))
    (b : A → C → Z) (hb : ∀ j, Measurable (b j))
    (hlabel : ∀ j p, b j (ψ p) = spatialLabel G q j p)
    (hproduct : ∀ᵐ c ∂ρ.map (ψ ∘ parameterArray G.parameter),
      (conditionalLaw ρ (ψ ∘ parameterArray G.parameter) c).map
        (fun y j => spatialCoordinate G q j y) =
        Measure.pi (fun j => conditionalLaw μ π (b j c))) :
    ∀ᵐ p ∂ρ.map (parameterArray G.parameter),
      (conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y j => spatialCoordinate G q j y) =
        Measure.pi (fun j => conditionalLaw μ π (spatialLabel G q j p)) := by
  let P := parameterArray (J := I) G.parameter
  have hP := measurable_parameterArray (J := I) G.parameter G.parameter_measurable
  have hbpres : ∀ j, MeasurePreserving (b j) (ρ.map (ψ ∘ P)) (μ.map π) := by
    intro j
    refine ⟨hb j, ?_⟩
    rw [Measure.map_map (hb j) (hψ.comp hP)]
    have heq : b j ∘ (ψ ∘ P) = spatialLabel G q j ∘ P :=
      funext (fun y => hlabel j (P y))
    rw [heq]
    exact (Measure.map_map (spatialLabel_preserving G ρ hmarg hπ q j).measurable hP).symm.trans
      (spatialLabel_preserving G ρ hmarg hπ q j).map_eq
  have hQR : ∀ᵐ y ∂ρ, (ψ ∘ P) (timeStepAction G a y) =
      V ((ψ ∘ P) y) := by
    filter_upwards [parameter_timeStep_ae G ρ hmarg a] with y hy
    change ψ (P (timeStepAction G a y)) = V (ψ (P y))
    exact (congrArg ψ hy).trans (hψV (P y))
  have hbase : ∀ j, ∀ᵐ y ∂ρ,
      π (spatialCoordinate G q j y) = b j ((ψ ∘ P) y) := by
    intro j
    filter_upwards [spatialCoordinate_factor G ρ hmarg q j] with y hy
    exact hy.trans (hlabel j (P y)).symm
  have h := conditionalLaw_product_of_distal_extension hdisjoint ρ μ π hπ
    (ψ ∘ P) P (spatialCoordinate G q) (hψ.comp hP) hP
    (spatialCoordinate_measurable G q) ψ hψ (ae_of_all _ (fun _ => rfl))
    b hbpres hbase hproduct (timeStepAction G a) (timeStepAction_preserving G ρ a hinv)
    V (parameterTimeStepAction G a) T (spatialSlope G q a) hQR
    (parameter_timeStep_ae G ρ hmarg a) (spatialCoordinate_timeStep G ρ hmarg q a)
    (fun j => hasRelativeCorrelationDecay_of_relativeWeaklyMixing μ π hπ T R hT hfactor hmix _
      (mul_ne_zero (G.integerSpeed_ne_zero _) (ha _)))
    (parameterTimeStep_distal G ρ hmarg a hinv hD)
  simpa only [hlabel] using h

end LinearPointwiseFull.SelectedParameterLift

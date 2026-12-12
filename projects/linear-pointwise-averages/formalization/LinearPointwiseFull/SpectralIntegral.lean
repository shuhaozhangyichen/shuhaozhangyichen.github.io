module

public import LinearPointwiseFull.SelectedEvent
public import LinearPointwiseFull.ConditionalSpectralFamily

@[expose] public section

/-!
# Spectral splitting of the actual event integral

The residual functions are the original functions minus representatives of
their genuine finite-rank L² spectral projections. Their real integral Gram
matrix is identified with the Hilbert-space residual Gram matrix before the
trace estimate is applied. This connects the spectral construction to the
actual product measure and the event submeasure.
-/

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal BigOperators InnerProductSpace

namespace LinearPointwiseFull.SpectralIntegral

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {m r : ℕ}

theorem realGram_toLp (u : Fin m → X → ℝ) (hu : ∀ i, MemLp (u i) 2 μ) :
    ProductGram.realGram μ u = Matrix.gram ℝ (fun i => (hu i).toLp (u i)) := by
  ext i j
  rw [Matrix.gram_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hu i).coeFn_toLp, (hu j).coeFn_toLp] with x hi hj
  simp [hi, hj, mul_comm]

/-- No norm bound on the first family is needed for the threshold residual
estimate; the spectral threshold is exactly `m/r`. -/
theorem actual_residual_trace_bound (hm : 0 < m) (hr : 0 < r)
    (u p : Fin m → X → ℝ) (v : Fin m → Y → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ) (hp : ∀ i, MemLp (p i) 2 μ)
    (hv : ∀ i, MemLp (v i) 2 ν)
    (hproj : ∀ i, (hp i).toLp (p i) =
      RealSpectralFamily.spectralPart ((m : ℝ) / r)
        (fun j => (hu j).toLp (u j)) i)
    (hvnorm : ∀ i, ‖(hv i).toLp (v i)‖ ≤ 1) :
    ((m : ℝ) ^ 2)⁻¹ * Matrix.trace
      (ProductGram.realGram μ (fun i => u i - p i) * ProductGram.realGram ν v) ≤
        1 / (r : ℝ) := by
  have hres : (fun i => ((hu i).sub (hp i)).toLp (u i - p i)) =
      RealSpectralFamily.spectralRemainder ((m : ℝ) / r)
        (fun j => (hu j).toLp (u j)) := by
    funext i
    rw [MemLp.toLp_sub (hu i) (hp i), hproj i]
    rfl
  rw [realGram_toLp _ (fun i => (hu i).sub (hp i)), realGram_toLp v hv, hres]
  simpa only [div_eq_mul_inv, mul_comm] using
    RealSpectralFamily.spectral_family_residual_trace_bound hm hr
      (fun j => (hu j).toLp (u j)) (fun j => (hv j).toLp (v j)) hvnorm

theorem integral_actual_residual_sq_le
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : 0 < m) (hr : 0 < r)
    (u p : Fin m → X → ℝ) (v : Fin m → Y → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ) (hp : ∀ i, MemLp (p i) 2 μ)
    (hv : ∀ i, MemLp (v i) 2 ν)
    (hproj : ∀ i, (hp i).toLp (p i) =
      RealSpectralFamily.spectralPart ((m : ℝ) / r)
        (fun j => (hu j).toLp (u j)) i)
    (hvnorm : ∀ i, ‖(hv i).toLp (v i)‖ ≤ 1) :
    (∫ z, ProductGram.productAverage (fun i => u i - p i) v z ^ 2 ∂μ.prod ν) ≤
      1 / (r : ℝ) := by
  rw [ProductGram.integral_productAverage_sq_eq_trace _ v
    (fun i => (hu i).sub (hp i)) hv]
  exact actual_residual_trace_bound hm hr u p v hu hp hv hproj hvnorm

theorem abs_integral_actual_residual_le
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {σ : Measure (X × Y)} [IsFiniteMeasure σ] (hle : σ ≤ μ.prod ν)
    (hm : 0 < m) (hr : 0 < r)
    (u p : Fin m → X → ℝ) (v : Fin m → Y → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ) (hp : ∀ i, MemLp (p i) 2 μ)
    (hv : ∀ i, MemLp (v i) 2 ν)
    (hproj : ∀ i, (hp i).toLp (p i) =
      RealSpectralFamily.spectralPart ((m : ℝ) / r)
        (fun j => (hu j).toLp (u j)) i)
    (hvnorm : ∀ i, ‖(hv i).toLp (v i)‖ ≤ 1) :
    |∫ z, ProductGram.productAverage (fun i => u i - p i) v z ∂σ| ≤
      Real.sqrt ((σ Set.univ).toReal / (r : ℝ)) := by
  rw [← SelectedEvent.integral_density_mul hle]
  exact SelectedEvent.abs_integral_density_productAverage_le_sqrt_div hle
    _ v (fun i => (hu i).sub (hp i)) hv
    (actual_residual_trace_bound hm hr u p v hu hp hv hproj hvnorm)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem productAverage_split (u p : Fin m → X → ℝ) (v : Fin m → Y → ℝ) :
    ProductGram.productAverage u v = fun z =>
      ProductGram.productAverage p v z +
        ProductGram.productAverage (fun i => u i - p i) v z := by
  funext z
  simp only [ProductGram.productAverage, Pi.sub_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The single-event estimate used in the manuscript. Both contributions
are evaluated against the same actual event submeasure. -/
theorem event_spectral_split_bound
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {σ : Measure (X × Y)} [IsFiniteMeasure σ] (hle : σ ≤ μ.prod ν)
    {c : ℝ≥0∞} (hmap : σ.map Prod.fst = c • μ)
    (hm : 0 < m) (hr : 0 < r)
    (u p : Fin m → X → ℝ) (v : Fin m → Y → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ) (hp : ∀ i, MemLp (p i) 2 μ)
    (hpm : ∀ i, Measurable (p i)) (hv : ∀ i, MemLp (v i) 2 ν)
    (hproj : ∀ i, (hp i).toLp (p i) =
      RealSpectralFamily.spectralPart ((m : ℝ) / r)
        (fun j => (hu j).toLp (u j)) i)
    (hvnorm : ∀ i, ‖(hv i).toLp (v i)‖ ≤ 1)
    (hvbound : ∀ i y, |v i y| ≤ 1) :
    |∫ z, ProductGram.productAverage u v z ∂σ| ≤
      c.toReal * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ x, |p i x| ∂μ) +
        Real.sqrt ((σ Set.univ).toReal / (r : ℝ)) := by
  have hprojected := SelectedEvent.abs_integral_density_productAverage_le
    hle hmap p v hp hpm hv hvbound
  rw [SelectedEvent.integral_density_mul hle] at hprojected
  have hresidual := abs_integral_actual_residual_le hle hm hr u p v hu hp hv hproj hvnorm
  rw [productAverage_split u p v]
  rw [integral_add
    ((ProductGram.integrable_productAverage p v hp hv).mono_measure hle)
    ((ProductGram.integrable_productAverage (fun i => u i - p i) v
      (fun i => (hu i).sub (hp i)) hv).mono_measure hle)]
  exact (abs_add_le _ _).trans (add_le_add hprojected hresidual)

/-- The bound after constructing the event submeasure from the original
system. The event is measurable in the initial coordinate, and the only
independence assumptions are the original output product law and the
initial--first-output pair law. -/
theorem selectedEvent_spectral_bound
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (τ : Measure Ω) [IsFiniteMeasure τ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (α : Measure A) [IsFiniteMeasure α]
    (q : Ω → X × Y) (hq : Measurable q) (a : Ω → A) (ha : Measurable a)
    (houtput : τ.map q = μ.prod ν)
    (hpair : τ.map (fun y => (a y, (q y).1)) = α.prod μ)
    (s : Set A) (hs : MeasurableSet s)
    (hm : 0 < m) (hr : 0 < r)
    (u p : Fin m → X → ℝ) (v : Fin m → Y → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ) (hp : ∀ i, MemLp (p i) 2 μ)
    (hpm : ∀ i, Measurable (p i)) (hv : ∀ i, MemLp (v i) 2 ν)
    (hproj : ∀ i, (hp i).toLp (p i) =
      RealSpectralFamily.spectralPart ((m : ℝ) / r)
        (fun j => (hu j).toLp (u j)) i)
    (hvnorm : ∀ i, ‖(hv i).toLp (v i)‖ ≤ 1)
    (hvbound : ∀ i y, |v i y| ≤ 1) :
    |∫ y in a ⁻¹' s, ProductGram.productAverage u v (q y) ∂τ| ≤
      (α s).toReal * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ x, |p i x| ∂μ) +
        Real.sqrt ((α s).toReal / (r : ℝ)) := by
  let σ := SelectedEvent.eventMeasure τ q (a ⁻¹' s)
  have hle : σ ≤ μ.prod ν := by
    rw [← houtput]
    exact SelectedEvent.eventMeasure_le τ q (a ⁻¹' s) hq
  have hmap : σ.map Prod.fst = (α s) • μ :=
    SelectedEvent.eventMeasure_map_coordinate τ q hq a ha Prod.fst measurable_fst
      α μ hpair s hs
  have hmapa : τ.map a = α := by
    calc
      τ.map a = (τ.map (fun y => (a y, (q y).1))).map Prod.fst := by
        rw [Measure.map_map measurable_fst (ha.prodMk hq.fst)]
        rfl
      _ = α := by rw [hpair, Measure.map_fst_prod, measure_univ, one_smul]
  have hmass : σ Set.univ = α s := by
    change ((τ.restrict (a ⁻¹' s)).map q) Set.univ = _
    rw [Measure.map_apply hq MeasurableSet.univ]
    simp only [Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [← Measure.map_apply ha hs, hmapa]
  have hbound := event_spectral_split_bound hle hmap hm hr u p v hu hp hpm hv
    hproj hvnorm hvbound
  rw [hmass] at hbound
  have hF := (ProductGram.integrable_productAverage u v hu hv).mono_measure hle
  have heq : (∫ z, ProductGram.productAverage u v z ∂σ) =
      ∫ y in a ⁻¹' s, ProductGram.productAverage u v (q y) ∂τ :=
    integral_map hq.aemeasurable hF.aestronglyMeasurable
  rw [heq] at hbound
  exact hbound

end LinearPointwiseFull.SpectralIntegral

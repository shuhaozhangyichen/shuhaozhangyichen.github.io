module

public import LinearPointwiseFull.ConditionalJoinings
public import LinearPointwiseFull.ProductGram
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

@[expose] public section

/-!
# Actual event submeasures in the selected-integral argument

The density used in the copy argument is constructed from the restriction
of the original measure to the selected event and its actual output map.
The range bound, mass, integral identity, and independent coordinate marginal
are proved from those measures. No density or marginal conclusion is a field
of an abstract model.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.SelectedEvent

variable {Y X A B : Type*}
  [MeasurableSpace Y] [MeasurableSpace X]
  [MeasurableSpace A] [MeasurableSpace B]

/-- The actual output submeasure of a measurable selected event. -/
noncomputable def eventMeasure (μ : Measure Y) (q : Y → X) (E : Set Y) : Measure X :=
  (μ.restrict E).map q

instance eventMeasure_finite (μ : Measure Y) [IsFiniteMeasure μ]
    (q : Y → X) (E : Set Y) : IsFiniteMeasure (eventMeasure μ q E) := by
  unfold eventMeasure
  infer_instance

theorem eventMeasure_le (μ : Measure Y) (q : Y → X) (E : Set Y)
    (hq : Measurable q) : eventMeasure μ q E ≤ μ.map q :=
  Measure.map_mono Measure.restrict_le_self hq

/-- A fixed real representative of the Radon--Nikodym density. -/
noncomputable def density (σ ν : Measure X) (x : X) : ℝ :=
  (σ.rnDeriv ν x).toReal

theorem measurable_density (σ ν : Measure X) : Measurable (density σ ν) :=
  (Measure.measurable_rnDeriv σ ν).ennreal_toReal

theorem density_nonneg (σ ν : Measure X) (x : X) : 0 ≤ density σ ν x :=
  ENNReal.toReal_nonneg

theorem density_ae_range {σ ν : Measure X} [SigmaFinite ν] (hle : σ ≤ ν) :
    ∀ᵐ x ∂ν, 0 ≤ density σ ν x ∧ density σ ν x ≤ 1 := by
  filter_upwards [Measure.rnDeriv_le_one_of_le hle] with x hx
  exact ⟨density_nonneg σ ν x, by
    simpa only [density, Pi.one_apply, ENNReal.toReal_one] using
      ENNReal.toReal_mono (by simp) hx⟩

theorem integral_density_mul {σ ν : Measure X}
    [IsFiniteMeasure σ] [IsFiniteMeasure ν] (hle : σ ≤ ν) (F : X → ℝ) :
    (∫ x, density σ ν x * F x ∂ν) = ∫ x, F x ∂σ :=
  integral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_of_le hle)

theorem integrable_density_mul_iff {σ ν : Measure X}
    [IsFiniteMeasure σ] [IsFiniteMeasure ν] (hle : σ ≤ ν) (F : X → ℝ) :
    Integrable (fun x => density σ ν x * F x) ν ↔ Integrable F σ :=
  integrable_toReal_rnDeriv_mul_iff (Measure.absolutelyContinuous_of_le hle)

theorem integral_density {σ ν : Measure X}
    [IsFiniteMeasure σ] [IsFiniteMeasure ν] (hle : σ ≤ ν) :
    (∫ x, density σ ν x ∂ν) = (σ univ).toReal := by
  simpa [Measure.real] using integral_density_mul hle (fun _ => 1)

/-- The density of the actual selected-event output measure. -/
noncomputable def eventDensity (μ : Measure Y) (q : Y → X) (E : Set Y) : X → ℝ :=
  density (eventMeasure μ q E) (μ.map q)

theorem eventDensity_ae_range (μ : Measure Y) [IsFiniteMeasure μ]
    (q : Y → X) (E : Set Y) (hq : Measurable q) :
    ∀ᵐ x ∂μ.map q, 0 ≤ eventDensity μ q E x ∧ eventDensity μ q E x ≤ 1 :=
  density_ae_range (eventMeasure_le μ q E hq)

theorem integral_eventDensity (μ : Measure Y) [IsFiniteMeasure μ]
    (q : Y → X) (E : Set Y) (hq : Measurable q) :
    (∫ x, eventDensity μ q E x ∂μ.map q) = (μ E).toReal := by
  rw [eventDensity, integral_density (eventMeasure_le μ q E hq)]
  rw [eventMeasure, Measure.map_apply hq MeasurableSet.univ]
  simp

theorem integral_eventDensity_mul (μ : Measure Y) [IsFiniteMeasure μ]
    (q : Y → X) (E : Set Y) (hq : Measurable q)
    (F : X → ℝ) (hF : StronglyMeasurable F) :
    (∫ x, eventDensity μ q E x * F x ∂μ.map q) = ∫ y in E, F (q y) ∂μ := by
  rw [eventDensity, integral_density_mul (eventMeasure_le μ q E hq)]
  exact integral_map hq.aemeasurable hF.aestronglyMeasurable

/-- Restricting an independent pair to an event in its first coordinate
leaves the second marginal equal to its original law times the event mass. -/
theorem map_event_of_joint_product (μ : Measure Y) [IsFiniteMeasure μ]
    (a : Y → A) (b : Y → B) (ha : Measurable a) (hb : Measurable b)
    (α : Measure A) (β : Measure B) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hjoint : μ.map (fun y => (a y, b y)) = α.prod β)
    (s : Set A) (hs : MeasurableSet s) :
    (μ.restrict (a ⁻¹' s)).map b = (α s) • β := by
  apply Measure.ext
  intro t ht
  rw [Measure.map_apply hb ht, Measure.restrict_apply (hb ht)]
  have heq : b ⁻¹' t ∩ a ⁻¹' s = (fun y => (a y, b y)) ⁻¹' (s ×ˢ t) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_prod]
    exact and_comm
  rw [heq, ← Measure.map_apply (ha.prodMk hb) (hs.prod ht), hjoint,
    Measure.prod_prod, Measure.smul_apply, smul_eq_mul]

/-- The same marginal identity after passing through the full output map. -/
theorem eventMeasure_map_coordinate (μ : Measure Y) [IsFiniteMeasure μ]
    (q : Y → X) (hq : Measurable q) (a : Y → A) (ha : Measurable a)
    (r : X → B) (hr : Measurable r)
    (α : Measure A) (β : Measure B) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hjoint : μ.map (fun y => (a y, r (q y))) = α.prod β)
    (s : Set A) (hs : MeasurableSet s) :
    (eventMeasure μ q (a ⁻¹' s)).map r = (α s) • β := by
  rw [eventMeasure, Measure.map_map hr hq]
  exact map_event_of_joint_product μ a (r ∘ q) ha (hr.comp hq) α β hjoint s hs

/-- Integrating a coordinate test against the constructed density uses the
actual pushed-forward submeasure, including its event-mass multiplier. -/
theorem integral_density_coordinate {σ ν : Measure X}
    [IsFiniteMeasure σ] [IsFiniteMeasure ν] (hle : σ ≤ ν)
    (r : X → B) (hr : Measurable r) (β : Measure B)
    (c : ℝ≥0∞) (hmap : σ.map r = c • β)
    (F : B → ℝ) (hF : StronglyMeasurable F) :
    (∫ x, density σ ν x * F (r x) ∂ν) = c.toReal * ∫ b, F b ∂β := by
  rw [integral_density_mul hle]
  rw [← integral_map hr.aemeasurable hF.aestronglyMeasurable, hmap,
    integral_smul_measure, smul_eq_mul]

omit [MeasurableSpace Y] [MeasurableSpace X] in
/-- Pointwise domination of the tensor average by the first-coordinate
absolute-value average, when all second-coordinate tests have bound one. -/
theorem abs_productAverage_le {m : ℕ} (u : Fin m → X → ℝ)
    (v : Fin m → Y → ℝ) (hv : ∀ i y, |v i y| ≤ 1) (z : X × Y) :
    |ProductGram.productAverage u v z| ≤
      (m : ℝ)⁻¹ * ∑ i : Fin m, |u i z.1| := by
  rw [ProductGram.productAverage, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by positivity))
  calc
    |∑ i : Fin m, u i z.1 * v i z.2| ≤ ∑ i : Fin m, |u i z.1 * v i z.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, |u i z.1| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (hv i z.2) (abs_nonneg (u i z.1))

/-- The projected contribution carries the event mass `c`; no uniform
pointwise bound on the projected functions is needed. -/
theorem abs_integral_density_productAverage_le
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {σ : Measure (X × Y)} [IsFiniteMeasure σ] (hle : σ ≤ μ.prod ν)
    {c : ℝ≥0∞} (hmap : σ.map Prod.fst = c • μ)
    {m : ℕ} (u : Fin m → X → ℝ) (v : Fin m → Y → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ) (hum : ∀ i, Measurable (u i))
    (hv : ∀ i, MemLp (v i) 2 ν) (hvbound : ∀ i y, |v i y| ≤ 1) :
    |∫ z, density σ (μ.prod ν) z * ProductGram.productAverage u v z ∂μ.prod ν| ≤
      c.toReal * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ x, |u i x| ∂μ) := by
  rw [integral_density_mul hle]
  have hi : ∀ i : Fin m, Integrable (fun z : X × Y => |u i z.1|) σ :=
    fun i => (((hu i).integrable (by norm_num)).abs.comp_fst ν).mono_measure hle
  have hsum : Integrable (fun z : X × Y =>
      (m : ℝ)⁻¹ * ∑ i : Fin m, |u i z.1|) σ :=
    (integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul _
  calc
    |∫ z, ProductGram.productAverage u v z ∂σ| ≤
        ∫ z, |ProductGram.productAverage u v z| ∂σ := abs_integral_le_integral_abs
    _ ≤ ∫ z, (m : ℝ)⁻¹ * ∑ i : Fin m, |u i z.1| ∂σ :=
      integral_mono ((ProductGram.integrable_productAverage u v hu hv).mono_measure hle).abs
        hsum (abs_productAverage_le u v hvbound)
    _ = c.toReal * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ x, |u i x| ∂μ) := by
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hi i)]
      have hterm : ∀ i : Fin m, (∫ z : X × Y, |u i z.1| ∂σ) =
          c.toReal * ∫ x, |u i x| ∂μ := by
        intro i
        have hmeas : StronglyMeasurable (fun x => |u i x|) := by
          simpa only [Real.norm_eq_abs] using (hum i).stronglyMeasurable.norm
        rw [← integral_map measurable_fst.aemeasurable
          hmeas.aestronglyMeasurable, hmap,
          integral_smul_measure, smul_eq_mul]
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      ring

/-- The residual estimate for the constructed density. Its mass is the
actual submeasure mass, rather than a separately supplied weight parameter. -/
theorem abs_integral_density_productAverage_le_sqrt_div
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {σ : Measure (X × Y)} [IsFiniteMeasure σ] (hle : σ ≤ μ.prod ν)
    {m : ℕ} (u : Fin m → X → ℝ) (v : Fin m → Y → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 ν)
    {r : ℝ} (htrace : ((m : ℝ) ^ 2)⁻¹ *
      Matrix.trace (ProductGram.realGram μ u * ProductGram.realGram ν v) ≤ 1 / r) :
    |∫ z, density σ (μ.prod ν) z * ProductGram.productAverage u v z ∂μ.prod ν| ≤
      Real.sqrt ((σ univ).toReal / r) :=
  ProductGram.weighted_productAverage_le_sqrt_div u v hu hv
    (measurable_density σ (μ.prod ν)).aestronglyMeasurable (density_ae_range hle)
    (integral_density hle) htrace

end LinearPointwiseFull.SelectedEvent

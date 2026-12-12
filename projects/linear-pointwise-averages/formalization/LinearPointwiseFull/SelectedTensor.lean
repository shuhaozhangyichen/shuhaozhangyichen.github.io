module

public import LinearPointwiseFull.SelectedMeasures
public import LinearPointwiseFull.SelectedLaw

@[expose] public section

/-!
# The row and column tests in the selected extension

The tests appearing in the squared conditional expectation are genuine finite
products of single-slot tests.  The identities here track both copies explicitly.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

namespace LinearPointwiseFull.SelectedTensor

open SelectedLaw SelectedMeasures SelectedExtension

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Y]

def mulAt (f : ι → Y → ℝ) (b : ι) (h : Y → ℝ) (i : ι) (y : Y) : ℝ :=
  f i y * if i = b then h y else 1

theorem slotProduct_mulAt (f : ι → Y → ℝ) (b : ι) (h : Y → ℝ) (y : ι → Y) :
    slotProduct (mulAt f b h) y = slotProduct f y * h (y b) := by
  change (∏ i, f i (y i) * (if i = b then h (y i) else 1)) = _
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true, slotProduct]

theorem measurable_mulAt (f : ι → Y → ℝ) (b : ι) (h : Y → ℝ)
    (hf : ∀ i, Measurable (f i)) (hh : Measurable h) (i : ι) :
    Measurable (mulAt f b h i) := by
  change Measurable (fun y => f i y * (if i = b then h y else 1))
  by_cases hi : i = b
  · simp only [ite_eq_left hi]
    exact (hf i).mul hh
  · simp only [ite_eq_right hi, mul_one]
    exact hf i

theorem norm_mulAt_le_one (f : ι → Y → ℝ) (b : ι) (h : Y → ℝ)
    (hf : ∀ i y, ‖f i y‖ ≤ 1) (hh : ∀ y, ‖h y‖ ≤ 1) (i : ι) (y : Y) :
    ‖mulAt f b h i y‖ ≤ 1 := by
  by_cases hi : i = b
  · change ‖f i y * (if i = b then h y else 1)‖ ≤ 1
    rw [ite_eq_left hi, norm_mul]
    exact (mul_le_mul (hf i y) (hh y) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  · simpa only [mulAt, ite_eq_right hi, mul_one] using hf i y

theorem norm_slotProduct_le_one (f : ι → Y → ℝ)
    (hf : ∀ i y, ‖f i y‖ ≤ 1) (y : ι → Y) :
    ‖slotProduct f y‖ ≤ 1 := by
  simpa only [Real.norm_eq_abs] using
    abs_slotProduct_le_one f (fun i y => by simpa only [Real.norm_eq_abs] using hf i y) y

/-- A slot family on the new system. Its product is the column test times
the old-system test in row b. -/
def rowColumnSlots (f : ι → Y → ℝ) (b : ι) : ι → (ι → Y) → ℝ :=
  mulAt (fun i z => f i (z b)) b (slotProduct f)

theorem slotProduct_rowColumnSlots (f : ι → Y → ℝ) (b : ι)
    (z : ι → ι → Y) :
    slotProduct (rowColumnSlots f b) z =
      slotProduct f (fun i => z i b) * slotProduct f (z b) := by
  exact slotProduct_mulAt (fun i z => f i (z b)) b (slotProduct f) z

theorem measurable_rowColumnSlots (f : ι → Y → ℝ) (b : ι)
    (hf : ∀ i, Measurable (f i)) (i : ι) :
    Measurable (rowColumnSlots f b i) :=
  measurable_mulAt _ b _ (fun i => (hf i).comp (measurable_pi_apply b))
    (measurable_slotProduct f hf) i

theorem norm_rowColumnSlots_le_one (f : ι → Y → ℝ) (b : ι)
    (hf : ∀ i y, ‖f i y‖ ≤ 1) (i : ι) (z : ι → Y) :
    ‖rowColumnSlots f b i z‖ ≤ 1 :=
  norm_mulAt_le_one (fun i (z : ι → Y) => f i (z b)) b (slotProduct f) (fun i z => hf i (z b))
    (norm_slotProduct_le_one f hf) i z

section SelectedIntegrals

variable {Time : Type*} [MeasurableSpace Time]

def orbitSample (S : Time → ι → Y ≃ᵐ Y) (ty : Time × Y) : ι → Y :=
  fun i => S ty.1 i ty.2

theorem measurable_orbitSample (S : Time → ι → Y ≃ᵐ Y)
    (hS : ∀ i, Measurable (fun ty : Time × Y => S ty.1 i ty.2)) :
    Measurable (orbitSample S) :=
  Measurable.of_eval hS

def factorWeight (w : Time × Y → ℝ≥0) (b : ι) (tz : Time × (ι → Y)) : ℝ≥0 :=
  w (tz.1, tz.2 b)

theorem measurable_factorWeight (w : Time × Y → ℝ≥0) (b : ι)
    (hw : Measurable w) : Measurable (factorWeight w b) :=
  hw.comp (measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd))

variable [StandardBorelSpace Y] [Nonempty Y]

/-- The finite row-column identity is proved for the actual weighted selected
measures.  The conditional expectation is formed from μ and the b-coordinate.
The variable cutoff is part of w and stays inside the integral throughout. -/
theorem finite_square_identity
    (τ : Measure Time) [SFinite τ]
    (μ : Measure (ι → Y)) [IsProbabilityMeasure μ] (b : ι)
    (S : Time → ι → Y ≃ᵐ Y)
    (R : Time → ι → (ι → Y) ≃ᵐ (ι → Y))
    (hS : ∀ i, Measurable (fun ty : Time × Y => S ty.1 i ty.2))
    (hR : ∀ i, Measurable (fun tz : Time × (ι → Y) => R tz.1 i tz.2))
    (hpres : ∀ t, MeasurePreserving (R t b) μ μ)
    (hfactor : ∀ t i z, R t i z b = S t i (z b))
    (w : Time × Y → ℝ≥0) (hw : Measurable w)
    (hnorm : ∀ y, (∫⁻ t, (w (t, y) : ℝ≥0∞) ∂τ) = 1)
    (hwb : ∀ t y, (w (t, y) : ℝ) ≤ 1)
    (f : ι → Y → ℝ) (hf : ∀ i, Measurable (f i))
    (hfb : ∀ i y, ‖f i y‖ ≤ 1) :
    (∫ z, slotProduct (rowColumnSlots f b) z
      ∂selectedMeasure τ μ (factorWeight w b) (orbitSample R)) =
    ∫ y, slotProduct (mulAt f b (factorAverage μ (fun z => z b) (slotProduct f))) y
      ∂selectedMeasure τ (μ.map (fun z => z b)) w (orbitSample S) := by
  let p : (ι → Y) → Y := fun z => z b
  let Q : (ι → Y) → ℝ := slotProduct f
  let g : Y → ℝ := factorAverage μ p Q
  let A : Time → Y → ℝ := fun t y =>
    (w (t, y) : ℝ) * Q (orbitSample S (t, y))
  have hp : Measurable p := measurable_pi_apply b
  have hQ : Measurable Q := measurable_slotProduct f hf
  have hQb : ∀ z, ‖Q z‖ ≤ 1 := norm_slotProduct_le_one f hfb
  have hg : Measurable g := (stronglyMeasurable_factorAverage μ p hQ.stronglyMeasurable).measurable
  have hgb : ∀ y, ‖g y‖ ≤ 1 := norm_factorAverage_le μ p hQb
  have hA (t : Time) : StronglyMeasurable (A t) := by
    apply Measurable.stronglyMeasurable
    exact ((hw.comp (measurable_const.prodMk measurable_id)).coe_nnreal_real).mul
      (hQ.comp (Measurable.of_eval fun i => (S t i).measurable))
  have hAb : ∀ t y, ‖A t y‖ ≤ 1 := by
    intro t y
    change ‖(w (t, y) : ℝ) * Q (orbitSample S (t, y))‖ ≤ 1
    rw [norm_mul, Real.norm_of_nonneg (w (t, y)).coe_nonneg]
    exact (mul_le_mul (hwb t y) (hQb _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  have hnew := integral_selectedMeasure τ μ (factorWeight w b)
    (measurable_factorWeight w b hw) (fun z => hnorm (z b))
    (orbitSample R) (measurable_orbitSample R hR)
    (slotProduct (rowColumnSlots f b))
    (measurable_slotProduct _ (measurable_rowColumnSlots f b hf))
    (norm_slotProduct_le_one _ (norm_rowColumnSlots_le_one f b hfb))
  have hold := integral_selectedMeasure τ (μ.map p) w hw hnorm
    (orbitSample S) (measurable_orbitSample S hS)
    (slotProduct (mulAt f b g))
    (measurable_slotProduct _ (measurable_mulAt f b g hf hg))
    (norm_slotProduct_le_one _ (norm_mulAt_le_one f b g hfb hgb))
  calc
    _ = ∫ t, ∫ z, A t (p z) * Q (R t b z) ∂μ ∂τ := by
      rw [hnew]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => integral_congr_ae
        (Filter.Eventually.of_forall fun z => by
          dsimp only []
          rw [slotProduct_rowColumnSlots]
          simp only [factorWeight, orbitSample, hfactor]
          dsimp [A, p, Q, orbitSample]
          rw [show orbitSample S (t, z b) = (fun i => S t i (z b)) from rfl]
          ring)
    _ = ∫ t, ∫ y, A t y * g (S t b y) ∂μ.map p ∂τ :=
      integrated_weighted_factorAverage_comp τ μ p hp
        (fun t => R t b) (fun t => S t b) hpres
        (fun t => Filter.Eventually.of_forall fun z => hfactor t b z)
        hQ.stronglyMeasurable hA hQb hAb
    _ = _ := by
      rw [hold]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => integral_congr_ae
        (Filter.Eventually.of_forall fun y => by
          dsimp only []
          rw [slotProduct_mulAt]
          dsimp [A, orbitSample]
          ring)

end SelectedIntegrals

/-- Convergence for all bounded single-slot product tests, normalized to unit
bound.  The selected-law existence theorem supplies this along one subsequence. -/
def IsSlotLimit (μs : ℕ → Measure (ι → Y)) (μ : Measure (ι → Y)) : Prop :=
  ∀ f : ι → Y → ℝ, (∀ i, Measurable (f i)) →
    (∀ i y, ‖f i y‖ ≤ 1) →
    Tendsto (fun n => ∫ y, slotProduct f y ∂μs n) atTop
      (𝓝 (∫ y, slotProduct f y ∂μ))

/-- The manuscript's final square identity, with both limits taken from the
actual weighted selected measures. The required convergence concerns only
single-slot products, proved in `SelectedLaw`, not arbitrary joint tests. -/
theorem square_identity
    {Time : Type*} [MeasurableSpace Time]
    [StandardBorelSpace Y] [Nonempty Y]
    (τ : Measure Time) [SFinite τ]
    (μ : Measure (ι → Y)) [IsProbabilityMeasure μ]
    (ν : Measure (ι → ι → Y)) (b : ι)
    (S : Time → ι → Y ≃ᵐ Y)
    (R : Time → ι → (ι → Y) ≃ᵐ (ι → Y))
    (hS : ∀ i, Measurable (fun ty : Time × Y => S ty.1 i ty.2))
    (hR : ∀ i, Measurable (fun tz : Time × (ι → Y) => R tz.1 i tz.2))
    (hpres : ∀ t, MeasurePreserving (R t b) μ μ)
    (hfactor : ∀ t i z, R t i z b = S t i (z b))
    (w : ℕ → Time × Y → ℝ≥0) (hw : ∀ n, Measurable (w n))
    (hnorm : ∀ n y, (∫⁻ t, (w n (t, y) : ℝ≥0∞) ∂τ) = 1)
    (hwb : ∀ n t y, (w n (t, y) : ℝ) ≤ 1)
    (hμlimit : IsSlotLimit
      (fun n => selectedMeasure τ (μ.map (fun z => z b)) (w n) (orbitSample S)) μ)
    (hνlimit : IsSlotLimit
      (fun n => selectedMeasure τ μ (factorWeight (w n) b) (orbitSample R)) ν)
    (f : ι → Y → ℝ) (hf : ∀ i, Measurable (f i))
    (hfb : ∀ i y, ‖f i y‖ ≤ 1) :
    (∫ z, slotProduct f (fun i => z i b) * slotProduct f (z b) ∂ν) =
      ∫ y, (factorAverage μ (fun z => z b) (slotProduct f) y) ^ 2
        ∂μ.map (fun z => z b) := by
  let g : Y → ℝ := factorAverage μ (fun z => z b) (slotProduct f)
  have hQ := measurable_slotProduct f hf
  have hQb := norm_slotProduct_le_one f hfb
  have hg : Measurable g :=
    (stronglyMeasurable_factorAverage μ (fun z => z b) hQ.stronglyMeasurable).measurable
  have hgb : ∀ y, ‖g y‖ ≤ 1 := norm_factorAverage_le μ (fun z => z b) hQb
  have hleft := hνlimit (rowColumnSlots f b)
    (measurable_rowColumnSlots f b hf) (norm_rowColumnSlots_le_one f b hfb)
  have hright := hμlimit (mulAt f b g)
    (measurable_mulAt f b g hf hg) (norm_mulAt_le_one f b g hfb hgb)
  have heq :
      (fun n => ∫ z, slotProduct (rowColumnSlots f b) z
        ∂selectedMeasure τ μ (factorWeight (w n) b) (orbitSample R)) =
      (fun n => ∫ y, slotProduct (mulAt f b g) y
        ∂selectedMeasure τ (μ.map (fun z => z b)) (w n) (orbitSample S)) := by
    funext n
    exact finite_square_identity τ μ b S R hS hR hpres hfactor (w n) (hw n)
      (hnorm n) (hwb n) f hf hfb
  rw [heq] at hleft
  have hlim := tendsto_nhds_unique hleft hright
  calc
    _ = ∫ z, slotProduct (rowColumnSlots f b) z ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => (slotProduct_rowColumnSlots f b z).symm
    _ = ∫ y, slotProduct (mulAt f b g) y ∂μ := hlim
    _ = ∫ z, slotProduct f z * g (z b) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => slotProduct_mulAt f b g z
    _ = _ := integral_factorAverage_sq μ (fun z => z b) (measurable_pi_apply b)
      hQ.stronglyMeasurable hQb

end LinearPointwiseFull.SelectedTensor

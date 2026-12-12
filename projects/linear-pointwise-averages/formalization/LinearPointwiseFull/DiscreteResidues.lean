module

public import LinearPointwiseFull.NonconvergenceWitness
public import LinearPointwiseFull.SelectedTensor
public import LinearPointwiseFull.ConditionalBessel
public import LinearPointwiseFull.FlowMean
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-!
# Residues in the discrete second average of Section 7

The lengths may depend measurably on the initial point and need no upper
bound. Disintegrating over the anchor first keeps the two sums finite on
each fibre. Both limits below are tested only against products of single
coordinates.
-/

open MeasureTheory Filter
open scoped Topology

namespace LinearPointwiseFull.DiscreteResidues

open SelectedLaw SelectedExtension SelectedTensor ConditionalJoinings
  ConditionalBessel

/-- Average over the indices from zero through `L - 1`. -/
noncomputable def avg (L : ℕ) (u : ℕ → ℝ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ j ∈ Finset.range L, u j

theorem avg_residues (B M : ℕ) (u : ℕ → ℝ) :
    avg B (fun t => avg M (fun n => u (B * n + t))) = avg (B * M) u := by
  have hs : (∑ n ∈ Finset.range M, ∑ t ∈ Finset.range B, u (B * n + t)) =
      ∑ j ∈ Finset.range (B * M), u j := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
  unfold avg
  rw [← Finset.mul_sum, Finset.sum_comm, hs, Nat.cast_mul, mul_inv, mul_assoc]

/-- The finite error bound after discarding the last incomplete block. -/
theorem abs_sub_avg_residues_le {B L : ℕ} (hB : 0 < B) (hBL : B ≤ L)
    (u : ℕ → ℝ) (hu : ∀ j, ‖u j‖ ≤ 1) :
    |avg L u - avg B (fun t => avg (L / B) (fun n => u (B * n + t)))| ≤
      2 * (B : ℝ) / L := by
  rw [avg_residues]
  have hm : 0 < B * (L / B) := Nat.mul_pos hB (Nat.div_pos hBL hB)
  have hrem : L - B * (L / B) ≤ B := by
    rw [← Nat.mod_eq_sub_mul_div]
    exact (Nat.mod_lt L hB).le
  have hle := Nat.mul_div_le L B
  have hr : (L : ℝ) - ((B * (L / B) : ℕ) : ℝ) ≤ B := by
    rw [← Nat.cast_sub hle]
    exact_mod_cast hrem
  apply (NonconvergenceWitness.abs_scalar_average_sub_le u
    (fun j => by simpa only [Real.norm_eq_abs] using hu j) _ L hm hle).trans
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem norm_avg_le (L : ℕ) (u : ℕ → ℝ) (hu : ∀ j, ‖u j‖ ≤ 1) :
    ‖avg L u‖ ≤ 1 := by
  by_cases hL : L = 0
  · simp [avg, hL]
  rw [avg, norm_mul, norm_inv, Real.norm_natCast]
  calc
    _ ≤ (L : ℝ)⁻¹ * (∑ _j ∈ Finset.range L, (1 : ℝ)) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum (fun j _ => hu j))) (by positivity)
    _ = 1 := by simp [hL]

variable {Y : Type*} [MeasurableSpace Y]

theorem measurable_avg (L : Y → ℕ) (hL : Measurable L)
    (u : ℕ → Y → ℝ) (hu : ∀ j, Measurable (u j)) :
    Measurable (fun y => avg (L y) (fun j => u j y)) := by
  have hm : Measurable (fun p : ℕ × Y => avg p.1 (fun j => u j p.2)) :=
    measurable_from_prod_countable_right fun n =>
      (measurable_const (a := (n : ℝ)⁻¹)).mul (Finset.measurable_sum (Finset.range n) fun j _ => hu j)
  exact hm.comp (hL.prodMk measurable_id)

theorem integrable_avg (μ : Measure Y) [IsFiniteMeasure μ] (L : Y → ℕ)
    (hL : Measurable L) (u : ℕ → Y → ℝ) (hu : ∀ j, Measurable (u j))
    (hb : ∀ j y, ‖u j y‖ ≤ 1) :
    Integrable (fun y => avg (L y) (fun j => u j y)) μ :=
  Integrable.of_bound (measurable_avg L hL u hu).aestronglyMeasurable 1
    (ae_of_all μ fun y => norm_avg_le (L y) _ fun j => hb j y)

theorem integral_avg (μ : Measure Y) (L : ℕ)
    (u : ℕ → Y → ℝ) (hu : ∀ j, Integrable (u j) μ) :
    (∫ y, avg L (fun j => u j y) ∂μ) = avg L (fun j => ∫ y, u j y ∂μ) := by
  unfold avg
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hu j)]

/-- The length is only required to be constant on the fibres of `p`. -/
theorem condition_avg {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [StandardBorelSpace Y] [Nonempty Y]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] (p : Z → Y) (hp : Measurable p)
    (L : Y → ℕ) (hL : Measurable L)
    (A : ℕ → Y → ℝ) (hA : ∀ n, Measurable (A n)) (hAb : ∀ n y, ‖A n y‖ ≤ 1)
    (Q : Z → ℝ) (hQ : Measurable Q) (hQb : ∀ z, ‖Q z‖ ≤ 1)
    (R : ℕ → Z ≃ᵐ Z) (S : ℕ → Y ≃ᵐ Y) (hR : ∀ n, MeasurePreserving (R n) ρ ρ)
    (hsem : ∀ n z, p (R n z) = S n (p z)) :
    (∫ z, avg (L (p z)) (fun n => A n (p z) * Q (R n z)) ∂ρ) =
      ∫ y, avg (L y) (fun n => A n y * factorAverage ρ p Q (S n y)) ∂ρ.map p := by
  let H : Z → ℝ := fun z => avg (L (p z)) (fun n => A n (p z) * Q (R n z))
  have hi : Integrable H ρ := by
    apply integrable_avg ρ (L ∘ p) (hL.comp hp) (fun n z => A n (p z) * Q (R n z))
      (fun n => ((hA n).comp hp).mul (hQ.comp (R n).measurable))
    intro n z
    rw [norm_mul]
    exact (mul_le_mul (hAb _ _) (hQb _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  have hw : (∫ z, H z ∂ρ) = ∫ y, factorAverage ρ p H y ∂ρ.map p := by
    have hm : Measurable H :=
      measurable_avg (L ∘ p) (hL.comp hp) (fun n z => A n (p z) * Q (R n z))
        (fun n => ((hA n).comp hp).mul (hQ.comp (R n).measurable))
    simpa only [one_mul] using weighted_factorAverage ρ p hp hm.stronglyMeasurable hi
      (A := fun _ => (1 : ℝ)) stronglyMeasurable_const (by simpa using hi)
  have hf : ∀ᵐ y ∂ρ.map p, ∀ n,
      factorAverage ρ p (Q ∘ R n) y = factorAverage ρ p Q (S n y) :=
    ae_all_iff.mpr fun n => factorAverage_comp ρ p hp (R n) (S n) (hR n)
      (ae_of_all ρ (hsem n)) hQ.stronglyMeasurable
  refine hw.trans (integral_congr_ae ?_)
  filter_upwards [conditionalLaw_ae_fibre ρ p hp, hf] with y hy hfy
  let κ := conditionalLaw ρ p y
  have hint (n : ℕ) : Integrable (fun z => A n y * Q (R n z)) κ :=
    (Integrable.of_bound (hQ.comp (R n).measurable).aestronglyMeasurable 1
      (ae_of_all κ fun z => hQb (R n z))).const_mul _
  calc
    _ = ∫ z, avg (L y) (fun n => A n y * Q (R n z)) ∂κ := by
      apply integral_congr_ae
      filter_upwards [hy] with z hz
      simp only [H, hz]
    _ = _ := by
      rw [integral_avg κ (L y) (fun n z => A n y * Q (R n z)) hint]
      simp_rw [integral_const_mul, ← hfy]
      rfl

/-- Averaging the residue integrals does not require a uniform upper bound
on the cutoff. The common lower bound `K` controls the discarded tail. -/
theorem residue_integral_error (μ : Measure Y) [IsProbabilityMeasure μ]
    {B K : ℕ} (hB : 0 < B) (hK : B ≤ K) (L : Y → ℕ) (hL : Measurable L)
    (hmin : ∀ y, K ≤ L y) (u : ℕ → Y → ℝ)
    (hu : ∀ j, Measurable (u j)) (hb : ∀ j y, ‖u j y‖ ≤ 1) :
    |(∫ y, avg (L y) (fun j => u j y) ∂μ) -
      avg B (fun t => ∫ y, avg (L y / B) (fun n => u (B * n + t) y) ∂μ)| ≤
        2 * (B : ℝ) / K := by
  let W := fun (t : ℕ) (y : Y) => avg (L y / B) (fun n => u (B * n + t) y)
  have hw (t : ℕ) : Integrable (W t) μ :=
    integrable_avg μ (fun y => L y / B)
      ((measurable_of_countable (fun n : ℕ => n / B)).comp hL)
      (fun n => u (B * n + t)) (fun n => hu _) (fun n => hb _)
  have hw' : Integrable (fun y => avg B (fun t => W t y)) μ :=
    (integrable_finsetSum _ fun t _ => hw t).const_mul _
  rw [← integral_avg μ B W hw, ← integral_sub (integrable_avg μ L hL u hu hb) hw']
  have ht (y : Y) : ‖avg (L y) (fun j => u j y) - avg B (fun t => W t y)‖ ≤
      2 * (B : ℝ) / K := by
    rw [Real.norm_eq_abs]
    apply (abs_sub_avg_residues_le hB (hK.trans (hmin y)) _ (fun j => hb j y)).trans
    exact div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast hB.trans_le hK) (by exact_mod_cast hmin y)
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (ae_of_all μ ht)

variable {J : Type*} [Fintype J]

/-- Section 5 convergence, using the same indices for every slot test. -/
def IsDiscreteLimit (μ : Measure Y) (L : ℕ → Y → ℕ)
    (D : ℕ → Y → J → Y) (ρ : Measure (J → Y)) : Prop :=
  ∀ f : J → Y → ℝ, (∀ i, Measurable (f i)) → (∀ i y, ‖f i y‖ ≤ 1) →
    Tendsto (fun l => ∫ y, avg (L l y) (fun n => slotProduct f (D n y)) ∂μ)
      atTop (𝓝 (∫ z, slotProduct f z ∂ρ))

/-- The original and iterated discrete orbit maps. -/
def sample (S : Y ≃ᵐ Y) (a : J → ℤ) (n : ℕ) (y : Y) (i : J) : Y :=
  integerIterate S (a i * (n : ℤ)) y

def diag (S : Y ≃ᵐ Y) (a : J → ℤ) (k : ℤ) : (J → Y) ≃ᵐ (J → Y) :=
  MeasurableEquiv.piCongrRight (fun i => integerMeasurableEquiv S (a i * k))

omit [Fintype J] in
theorem diag_apply (S : Y ≃ᵐ Y) (a : J → ℤ) (k : ℤ) (z : J → Y) (i : J) :
    diag S a k z i = integerIterate S (a i * k) (z i) := by
  change integerMeasurableEquiv S (a i * k) (z i) = _
  rw [coe_integerMeasurableEquiv]

def secondSample (S : Y ≃ᵐ Y) (a : J → ℤ) (ε : ℤ) (n : ℕ) (z : J → Y)
    (i : J) : J → Y :=
  diag S a (ε * (a i * (n : ℤ))) z

def shifted (S : Y ≃ᵐ Y) (a : J → ℤ) (t : ℕ) (f : J → Y → ℝ)
    (i : J) (y : Y) : ℝ := f i (integerIterate S (a i * (t : ℤ)) y)

variable [DecidableEq J]

/-- Column and row are sampled at compatible signed powers. -/
theorem row_column (S : Y ≃ᵐ Y) (a : J → ℤ) (b : J)
    (B : ℕ) (ε : ℤ) (he : a b * ε = (B : ℤ))
    (f : J → Y → ℝ) (n t : ℕ) (z : J → Y) :
    slotProduct (rowColumnSlots (shifted S a t f) b) (secondSample S a ε n z) =
      slotProduct f (sample S a (B * n + t) (z b)) *
      slotProduct f (diag S a (ε * (a b * (n : ℤ)) + t) z) := by
  rw [slotProduct_rowColumnSlots]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [shifted, secondSample, diag_apply, sample, ← integerIterate_add]
    congr 2
    push_cast
    rw [← he]
    ring
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [shifted, secondSample, diag_apply, ← integerIterate_add]
    congr 2
    ring

variable [StandardBorelSpace Y] [Nonempty Y]

/-- Conditioning on the anchor converts each translated row-column average
into the corresponding residue of the old product with its conditional mean. -/
theorem finite_identity (S : Y ≃ᵐ Y) (a : J → ℤ) (b : J)
    (B : ℕ) (ε : ℤ) (he : a b * ε = (B : ℤ))
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hinv : ∀ k : ℤ, MeasurePreserving (diag S a k) ρ ρ)
    (M : Y → ℕ) (hM : Measurable M)
    (f : J → Y → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i y, ‖f i y‖ ≤ 1)
    (t : ℕ) :
    (∫ z, avg (M (z b)) (fun n =>
      slotProduct (rowColumnSlots (shifted S a t f) b) (secondSample S a ε n z)) ∂ρ) =
    ∫ y, avg (M y) (fun n =>
      slotProduct (mulAt f b (factorAverage ρ (fun z => z b) (slotProduct f)))
        (sample S a (B * n + t) y)) ∂ρ.map (fun z => z b) := by
  let A := fun (n : ℕ) (y : Y) => slotProduct f (sample S a (B * n + t) y)
  let R := fun n : ℕ => diag S a (ε * (a b * (n : ℤ)) + t)
  let V := fun n : ℕ => integerMeasurableEquiv S (a b * ((B * n + t : ℕ) : ℤ))
  have hA (n : ℕ) : Measurable (A n) :=
    (measurable_slotProduct f hf).comp (Measurable.of_eval fun i =>
      ConditionalBessel.measurable_integerIterate S (a i * ((B * n + t : ℕ) : ℤ)))
  have hs (n : ℕ) (z : J → Y) : R n z b = V n (z b) := by
    simp only [R, V, diag_apply, coe_integerMeasurableEquiv]
    congr 1
    push_cast
    rw [← he]
    ring
  simp_rw [row_column S a b B ε he, slotProduct_mulAt]
  have h := condition_avg ρ (fun z => z b) (measurable_pi_apply b) M hM A hA
    (fun n y => norm_slotProduct_le_one f hfb _) (slotProduct f)
    (measurable_slotProduct f hf) (norm_slotProduct_le_one f hfb) R V
    (fun n => hinv _) hs
  simpa only [A, R, V, coe_integerMeasurableEquiv, sample] using h

section Limits

variable (S : Y ≃ᵐ Y) (a : J → ℤ) (b : J)
    (B : ℕ) (hB : 0 < B) (ε : ℤ) (he : a b * ε = (B : ℤ))
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hinv : ∀ k : ℤ, MeasurePreserving (diag S a k) ρ ρ)
    (L : ℕ → Y → ℕ) (hL : ∀ l, Measurable (L l))
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) (hmin : ∀ l y, K l ≤ L l y)
    (σ : Measure (J → J → Y))
    (hfirst : IsDiscreteLimit (ρ.map (fun z => z b)) L (sample S a) ρ)
    (hsecond : IsDiscreteLimit ρ (fun l z => L l (z b) / B) (secondSample S a ε) σ)

include hB he hinv hL hK hmin hfirst hsecond

/-- Discrete square identity. The cutoff for the second average is
`floor (L / B)` at the anchor. The sign convention is `a b * ε = B`. -/
theorem square_identity
    (f : J → Y → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i y, ‖f i y‖ ≤ 1) :
    avg B (fun t => ∫ z, slotProduct (rowColumnSlots (shifted S a t f) b) z ∂σ) =
      ∫ y, (factorAverage ρ (fun z => z b) (slotProduct f) y) ^ 2
        ∂ρ.map (fun z => z b) := by
  let μ := ρ.map (fun z => z b)
  let g := factorAverage ρ (fun z => z b) (slotProduct f)
  let F := mulAt f b g
  have hQ := measurable_slotProduct f hf
  have hQb := norm_slotProduct_le_one f hfb
  have hg : Measurable g :=
    (stronglyMeasurable_factorAverage ρ _ hQ.stronglyMeasurable).measurable
  have hgb : ∀ y, ‖g y‖ ≤ 1 := norm_factorAverage_le ρ _ hQb
  have hF := measurable_mulAt f b g hf hg
  have hFb := norm_mulAt_le_one f b g hfb hgb
  let u := fun (n : ℕ) (y : Y) => slotProduct F (sample S a n y)
  have hu (n : ℕ) : Measurable (u n) :=
    (measurable_slotProduct F hF).comp (Measurable.of_eval fun i =>
      ConditionalBessel.measurable_integerIterate S (a i * (n : ℤ)))
  have hub (n : ℕ) (y : Y) : ‖u n y‖ ≤ 1 := norm_slotProduct_le_one F hFb _
  let U := fun l => ∫ y, avg (L l y) (fun n => u n y) ∂μ
  let V := fun (t l : ℕ) => ∫ y, avg (L l y / B) (fun n => u (B * n + t) y) ∂μ
  let W := fun t => ∫ z, slotProduct (rowColumnSlots (shifted S a t f) b) z ∂σ
  have hU : Tendsto U atTop (𝓝 (∫ z, slotProduct F z ∂ρ)) := hfirst F hF hFb
  have hV (t : ℕ) : Tendsto (V t) atTop (𝓝 (W t)) := by
    have ht (i : J) : Measurable (shifted S a t f i) :=
      (hf i).comp (ConditionalBessel.measurable_integerIterate S (a i * (t : ℤ)))
    apply (hsecond (rowColumnSlots (shifted S a t f) b)
      (measurable_rowColumnSlots _ b ht)
      (norm_rowColumnSlots_le_one _ b (fun i y => hfb i _))).congr'
    exact Eventually.of_forall fun l =>
      finite_identity S a b B ε he ρ hinv (fun y => L l y / B)
        ((measurable_of_countable (fun n : ℕ => n / B)).comp (hL l)) f hf hfb t
  have hv : Tendsto (fun l => avg B (fun t => V t l)) atTop (𝓝 (avg B W)) :=
    (tendsto_finsetSum (Finset.range B) (fun t _ => hV t)).const_mul (B : ℝ)⁻¹
  have herr : Tendsto (fun l => |U l - avg B (fun t => V t l)|) atTop (𝓝 0) := by
    have hki : Tendsto (fun l => (K l : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hK
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hki.const_div_atTop (2 * (B : ℝ)))
    · exact Eventually.of_forall (fun _ => abs_nonneg _)
    · filter_upwards [hK.eventually (eventually_ge_atTop B)] with l hl
      exact residue_integral_error μ hB hl (L l) (hL l) (hmin l) u hu hub
  have heq := sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique (hU.sub hv).abs herr))
  refine heq.symm.trans ?_
  simp_rw [F, slotProduct_mulAt]
  exact integral_factorAverage_sq ρ (fun z => z b) (measurable_pi_apply b)
    hQ.stronglyMeasurable hQb

/-- A single residue with positive new correlation, chosen after passing to
the common limit. Setting `f b = 1` gives the new tests in Section 7. -/
theorem exists_positive_residue
    (f : J → Y → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i y, ‖f i y‖ ≤ 1)
    (A : Y → ℝ) (hA : Measurable A) {D : ℝ} (hAb : ∀ y, ‖A y‖ ≤ D)
    (hcorr : (∫ z, A (z b) * slotProduct f z ∂ρ) ≠ 0) :
    ∃ t < B, 0 < ∫ z, slotProduct (rowColumnSlots (shifted S a t f) b) z ∂σ := by
  have hp := integral_factorAverage_sq_pos ρ (fun z : J → Y => z b) (measurable_pi_apply b)
    (measurable_slotProduct f hf).stronglyMeasurable hA.stronglyMeasurable
    (norm_slotProduct_le_one f hfb) hAb hcorr
  rw [← square_identity S a b B hB ε he ρ hinv L hL K hK hmin σ hfirst hsecond
    f hf hfb] at hp
  by_contra! h
  exact (not_le.mpr hp) (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (Finset.sum_nonpos fun t ht => h t (Finset.mem_range.mp ht)))

end Limits

open SelectedMeasures SelectedMarginals FlowMean
open scoped ENNReal NNReal

/-- Density of the normalized discrete sampling law relative to counting
measure times the initial probability. -/
noncomputable def weight (M : Y → ℕ) (ny : ℕ × Y) : ℝ≥0 :=
  if ny.1 < M ny.2 then (M ny.2 : ℝ≥0)⁻¹ else 0

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem measurable_weight (M : Y → ℕ) (hM : Measurable M) :
    Measurable (weight M) := by
  exact ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0)⁻¹)).comp
    (hM.comp measurable_snd)).ite
    (measurableSet_lt measurable_fst (hM.comp measurable_snd)) measurable_const

omit [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] in
theorem weight_mass (M : Y → ℕ) (hM : ∀ y, 0 < M y) (y : Y) :
    (∫⁻ n, (weight M (n, y) : ℝ≥0∞) ∂Measure.count) = 1 := by
  rw [lintegral_count, tsum_eq_sum (s := Finset.range (M y)) (fun n hn => by
    simp [weight, mt Finset.mem_range.mpr hn])]
  rw [Finset.sum_congr rfl (g := fun _ => (((M y : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) (fun n hn => by
    simp [weight, Finset.mem_range.mp hn])]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
    mul_inv_cancel₀ (by exact_mod_cast (hM y).ne'), ENNReal.coe_one]

omit [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] in
theorem weighted_avg {Z : Type*} (M : Y → ℕ)
    (D : ℕ × Y → Z) (F : Z → ℝ) (y : Y) :
    weightedTimeAverage Measure.count (weight M) D F y =
      avg (M y) (fun n => F (D (n, y))) := by
  let I : Finset ℕ := Finset.range (M y)
  let v : ℕ → ℝ := fun n => (M y : ℝ)⁻¹ * F (D (n, y))
  have hi : IntegrableOn v I Measure.count := by
    rw [← (I : Set ℕ).biUnion_of_singleton]
    simp [integrableOn_finset_iUnion]
  have heq : (fun n => (weight M (n, y) : ℝ) * F (D (n, y))) = (I : Set ℕ).indicator v := by
    funext n
    by_cases h : n < M y <;> simp [weight, I, v, Set.indicator, h]
  rw [weightedTimeAverage, heq, integral_indicator I.measurableSet, setIntegral_finset I hi]
  simp [I, v, avg, Finset.mul_sum, Measure.real]

/-- Extract one subsequence for all bounded measurable slot products. The
time action at each coordinate may be any measure-preserving map. -/
theorem extract_discrete_limit
    (μ : Measure Y) [IsProbabilityMeasure μ] (T : J → Y → Y)
    (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (L : ℕ → Y → ℕ) (hL : ∀ l, Measurable (L l)) (hp : ∀ l y, 0 < L l y)
    (ht : ∀ y, Tendsto (fun l => L l y) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (ρ : ProbabilityMeasure (J → Y)), StrictMono φ ∧
      (∀ i, (ρ : Measure (J → Y)).map (fun z => z i) = μ) ∧
      IsDiscreteLimit μ (L ∘ φ) (fun n y i => (T i)^[n] y) ρ := by
  let D := fun (p : ℕ × Y) (i : J) => (T i)^[p.1] p.2
  have hD : Measurable D := Measurable.of_eval fun i =>
    measurable_from_prod_countable_right (fun n => (hT i).measurable.iterate n)
  let ν : ℕ → ProbabilityMeasure (J → Y) := fun l =>
    ⟨selectedMeasure Measure.count μ (weight (L l)) D,
      selectedMeasure_isProbabilityMeasure Measure.count μ (weight (L l))
        (measurable_weight (L l) (hL l)) (weight_mass (L l) (hp l)) D hD⟩
  have hmarg (i : J) (u : Y → ℝ) (hu : Measurable u)
      (hb : ∃ C : ℝ, ∀ y, |u y| ≤ C) :
      Tendsto (fun l => ∫ z, u (z i) ∂(ν l : Measure (J → Y))) atTop
        (𝓝 (∫ y, u y ∂μ)) := by
    obtain ⟨C, hC⟩ := hb
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary Y))
    have hbir := ae_birkhoffAverage_tendsto_condExp μ (T i) (hT i) u hu hC0 hC
    have hlim : ∀ᵐ y ∂μ, Tendsto
        (fun l => weightedTimeAverage Measure.count (weight (L l)) D (fun z => u (z i)) y)
        atTop (𝓝 (μ[u | invariantSigma (T i) μ] y)) := by
      filter_upwards [hbir] with y hy
      simpa only [weighted_avg, D, avg, Function.comp_def, birkhoffAverage, birkhoffSum,
        smul_eq_mul] using hy.comp (ht y)
    have h := tendsto_integral_selectedMeasure Measure.count μ (fun l => weight (L l))
      (fun l => measurable_weight (L l) (hL l)) (fun l => weight_mass (L l) (hp l))
      D hD (fun z => u (z i)) (hu.comp (measurable_pi_apply i))
      (C := C) (fun z => by simpa only [Real.norm_eq_abs] using hC (z i)) _ hlim
    rw [integral_condExp (invariantSigma_le _ _)] at h
    exact h
  obtain ⟨φ, ρ, hφ, hm, hconv⟩ := exists_selected_law ν (fun _ => ⟨μ, inferInstance⟩) hmarg
  refine ⟨φ, ρ, hφ, hm, ?_⟩
  intro f hf hfb
  apply (hconv f hf (fun i => ⟨1, fun y => by simpa only [Real.norm_eq_abs] using hfb i y⟩)).congr'
  refine Eventually.of_forall ?_
  intro l
  have h := integral_selectedMeasure_symm Measure.count μ (weight (L (φ l)))
    (measurable_weight _ (hL _)) (weight_mass _ (hp _)) D hD (slotProduct f)
    (measurable_slotProduct f hf) (norm_slotProduct_le_one f hfb)
  simp_rw [weighted_avg] at h
  exact h

omit [StandardBorelSpace Y] [Nonempty Y] [DecidableEq J] in
/-- Invariance of the extracted law follows from the two endpoints of
each discrete orbit segment. The length is fixed at its initial point. -/
theorem IsDiscreteLimit.invariant
    {μ : Measure Y} [IsProbabilityMeasure μ] {L : ℕ → Y → ℕ}
    {D : ℕ → Y → J → Y} {ρ : Measure (J → Y)} [IsProbabilityMeasure ρ]
    (hlim : IsDiscreteLimit μ L D ρ)
    (hL : ∀ l, Measurable (L l)) (ht : ∀ y, Tendsto (fun l => L l y) atTop atTop)
    (hD : ∀ n, Measurable (D n))
    (T : J → Y → Y) (hT : ∀ i, Measurable (T i))
    (horbit : ∀ n y, coordinateAction T (D n y) = D (n + 1) y) :
    MeasurePreserving (coordinateAction T) ρ ρ := by
  apply measurePreserving_of_slotProduct_integrals ρ T hT
  intro f hf hfb
  let u := fun n y => slotProduct f (D n y)
  have hu (n : ℕ) : Measurable (u n) := (measurable_slotProduct f hf).comp (hD n)
  have hb (n : ℕ) (y : Y) : ‖u n y‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_slotProduct_le_one f hfb _
  have hm (i : J) (y : Y) : ‖f i y‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hfb i y
  let V := fun l y => avg (L l y) (fun n => u (n+1) y)
  let U := fun l y => avg (L l y) (fun n => u n y)
  have hi (l : ℕ) : Integrable (V l) μ :=
    integrable_avg μ (L l) (hL l) (fun n => u (n+1)) (fun n => hu _) (fun n => hb _)
  have hj (l : ℕ) : Integrable (U l) μ := integrable_avg μ (L l) (hL l) u hu hb
  have hV : Tendsto (fun l => ∫ y, V l y ∂μ) atTop
      (𝓝 (∫ z, slotProduct f (coordinateAction T z) ∂ρ)) := by
    apply (hlim (fun i => f i ∘ T i) (fun i => (hf i).comp (hT i))
      (fun i y => hm i _)).congr'
    exact Eventually.of_forall fun l => integral_congr_ae (ae_of_all μ fun y => by
      change avg (L l y) (fun n => slotProduct f (coordinateAction T (D n y))) = _
      simp_rw [horbit]
      rfl)
  have hU : Tendsto (fun l => ∫ y, U l y ∂μ) atTop
      (𝓝 (∫ z, slotProduct f z ∂ρ)) := hlim f hf hm
  have hbound (l : ℕ) (y : Y) : ‖V l y - U l y‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    exact (add_le_add (norm_avg_le (L l y) (fun n => u (n+1) y) (fun n => hb _ _))
      (norm_avg_le (L l y) (fun n => u n y) (fun n => hb _ _))).trans_eq (by norm_num)
  have hzero (y : Y) : Tendsto (fun l => V l y - U l y) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun l => ?_) ((tendsto_natCast_atTop_atTop.comp (ht y)).const_div_atTop
      (2 : ℝ))
    simp only [V, U, avg, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun n => u n y), norm_mul, norm_inv, Real.norm_natCast]
    rw [Function.comp_apply, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (by linarith [hb (L l y) y, hb 0 y])) (by positivity)
  have hz := tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
    (fun l => ((hi l).sub (hj l)).aestronglyMeasurable)
    (integrable_const 2) (fun l => ae_of_all μ (hbound l)) (ae_of_all μ hzero)
  simp only [Pi.sub_apply, integral_sub (hi _) (hj _), integral_zero] at hz
  exact sub_eq_zero.mp (tendsto_nhds_unique (hV.sub hU) hz)

omit [Fintype J] [DecidableEq J] [StandardBorelSpace Y] [Nonempty Y] in
theorem iterate_diag (S : Y ≃ᵐ Y) (a : J → ℤ) (k : ℤ) (n : ℕ) (z : J → Y) :
    (diag S a k : (J → Y) → J → Y)^[n] z = diag S a (k * (n : ℤ)) z := by
  induction n with
  | zero => ext i; simp [diag_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    simp only [diag_apply, ← integerIterate_add]
    congr 1
    push_cast
    ring

/-- The old selected law determines the cutoff on the copied system.
The second law and a positive translated test are both obtained on a
further subsequence, with all old product-test limits unchanged. -/
theorem extract_positive_residue
    (S : Y ≃ᵐ Y) (a : J → ℤ) (b : J)
    (B : ℕ) (hB : 0 < B) (ε : ℤ) (he : a b * ε = (B : ℤ))
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hinv : ∀ k : ℤ, MeasurePreserving (diag S a k) ρ ρ)
    (L : ℕ → Y → ℕ) (hL : ∀ l, Measurable (L l))
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) (hmin : ∀ l y, K l ≤ L l y)
    (hfirst : IsDiscreteLimit (ρ.map (fun z => z b)) L (sample S a) ρ)
    (f : J → Y → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i y, ‖f i y‖ ≤ 1)
    (A : Y → ℝ) (hA : Measurable A) {D : ℝ} (hAb : ∀ y, ‖A y‖ ≤ D)
    (hcorr : (∫ z, A (z b) * slotProduct f z ∂ρ) ≠ 0) :
    ∃ (φ : ℕ → ℕ) (σ : ProbabilityMeasure (J → J → Y)), StrictMono φ ∧
      (∀ i, (σ : Measure (J → J → Y)).map (fun z => z i) = ρ) ∧
      MeasurePreserving (coordinateAction (fun i => diag S a (ε * a i)))
        (σ : Measure (J → J → Y)) (σ : Measure (J → J → Y)) ∧
      IsDiscreteLimit (ρ.map (fun z => z b)) (L ∘ φ) (sample S a) ρ ∧
      IsDiscreteLimit ρ (fun l z => L (φ l) (z b) / B) (secondSample S a ε) σ ∧
      ∃ t < B, 0 < ∫ z, slotProduct (rowColumnSlots (shifted S a t f) b) z
        ∂(σ : Measure (J → J → Y)) := by
  obtain ⟨l₀, h₀⟩ := eventually_atTop.1 (hK.eventually (eventually_ge_atTop B))
  let ψ := fun l : ℕ => l₀ + l
  have hψ : StrictMono ψ := fun _ _ h => Nat.add_lt_add_left h l₀
  let M := fun l (z : J → Y) => L (ψ l) (z b) / B
  have hM (l : ℕ) : Measurable (M l) := (measurable_of_countable (fun n : ℕ => n / B)).comp
    ((hL (ψ l)).comp (measurable_pi_apply b))
  have hp (l : ℕ) (z : J → Y) : 0 < M l z :=
    Nat.div_pos ((h₀ (ψ l) (Nat.le_add_right _ _)).trans (hmin (ψ l) (z b))) hB
  have ht (z : J → Y) : Tendsto (fun l => M l z) atTop atTop := by
    refine tendsto_atTop.2 (fun n => ?_)
    filter_upwards [(hK.comp hψ.tendsto_atTop).eventually (eventually_ge_atTop (n * B))]
      with l hl
    exact (Nat.le_div_iff_mul_le hB).mpr (hl.trans (hmin (ψ l) (z b)))
  let T := fun i : J => (diag S a (ε * a i) : (J → Y) → (J → Y))
  obtain ⟨θ, σ, hθ, hm, hs⟩ := extract_discrete_limit ρ T (fun i => hinv _) M hM hp ht
  let φ := ψ ∘ θ
  have hφ : StrictMono φ := hψ.comp hθ
  have hn : IsDiscreteLimit (ρ.map (fun z => z b)) (L ∘ φ) (sample S a) ρ :=
    fun u hu hub => (hfirst u hu hub).comp hφ.tendsto_atTop
  have heq : (fun n z i => (T i)^[n] z) = secondSample S a ε := by
    funext n z i
    simp only [T, iterate_diag, mul_assoc, secondSample]
  have hσ : MeasurePreserving (coordinateAction T)
      (σ : Measure (J → J → Y)) (σ : Measure (J → J → Y)) := by
    apply hs.invariant (fun l => hM (θ l)) (fun z => (ht z).comp hθ.tendsto_atTop)
      (fun n => Measurable.of_eval fun i => (hinv (ε * a i)).measurable.iterate n)
      T (fun i => (hinv _).measurable)
    intro n z
    funext i
    exact (Function.iterate_succ_apply' (T i) n z).symm
  rw [heq] at hs
  refine ⟨φ, σ, hφ, hm, hσ, hn, hs, ?_⟩
  exact exists_positive_residue S a b B hB ε he ρ hinv (L ∘ φ) (fun l => hL _)
    (K ∘ φ) (hK.comp hφ.tendsto_atTop) (fun l y => hmin _ _) σ hn hs f hf hfb A hA hAb hcorr

end LinearPointwiseFull.DiscreteResidues

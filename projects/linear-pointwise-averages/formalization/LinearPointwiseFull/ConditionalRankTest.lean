module

public import LinearPointwiseFull.RankBessel
public import LinearPointwiseFull.ConditionalSpectralFamily
public import LinearPointwiseFull.ConditionalBesselTransfer
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# One-input tests of subpolynomial conditional rank

The rank below is the dimension of the actual span in the conditional L²
space. The quantitative estimate is obtained fibrewise from the Bessel
inequality and then integrated using the actual regular conditional law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators InnerProductSpace ENNReal ProbabilityTheory Topology
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.ConditionalSpectralFamily
open LinearPointwiseFull.RankBessel

namespace LinearPointwiseFull.ConditionalRankTest

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X]

/-- The dimension used by the manuscript's conditional-rank condition. -/
noncomputable def conditionalTestRank
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (s : Finset ℤ) (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (hbound : ∀ n x, ‖F n x‖ ≤ 1) (z : Z) : ℕ :=
  Module.finrank ℝ (finiteSpan s
    (kernelVector (ConditionalJoinings.conditionalLaw μ π) F hF hbound z))

/-- A uniform conditional Bessel bound controls the global pairing with an
actual finite-rank family. No measurably selected orthonormal basis is needed
for this estimate: the fibrewise bound is uniform before integration. -/
theorem conditional_bessel_sq_sum_integral_le_rank
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (U : ℤ → X → ℝ) (hUsm : ∀ n, StronglyMeasurable (U n))
    (hUlp : ∀ n, MemLp (U n) 2 μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ᵐ z ∂μ.map π,
      SequenceBesselBound (ConditionalJoinings.conditionalLaw μ π z) U C)
    (s : Finset ℤ) (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (hbound : ∀ n x, ‖F n x‖ ≤ 1) (R : ℕ)
    (hRank : ∀ᵐ z ∂μ.map π, conditionalTestRank μ π s F hF hbound z ≤ R) :
    (∑ n ∈ s, ∫ x, F n x * U n x ∂μ) ^ 2 ≤ (s.card : ℝ) * (C * R) := by
  let κ := ConditionalJoinings.conditionalLaw μ π
  let φ : Z → ℝ := fun z => ∑ n ∈ s, ∫ x, F n x * U n x ∂κ z
  have hprodSm (n : ℤ) : StronglyMeasurable (fun x => F n x * U n x) :=
    (hF n).stronglyMeasurable.mul (hUsm n)
  have hprodLp (n : ℤ) : MemLp (fun x => F n x * U n x) 2 μ := by
    apply (hUlp n).of_le (hprodSm n).aestronglyMeasurable
    apply ae_of_all
    intro x
    calc
      ‖F n x * U n x‖ = ‖F n x‖ * ‖U n x‖ := norm_mul _ _
      _ ≤ 1 * ‖U n x‖ := mul_le_mul_of_nonneg_right (hbound n x) (norm_nonneg _)
      _ = _ := one_mul _
  have hprodCompLp (n : ℤ) : MemLp (fun x => F n x * U n x) 2 (κ ∘ₘ μ.map π) := by
    rw [ConditionalJoinings.conditionalLaw_comp μ π hπ]
    exact hprodLp n
  have htermLp (n : ℤ) : MemLp (fun z => ∫ x, F n x * U n x ∂κ z) 2 (μ.map π) :=
    (kernelAverage_memLp_two (μ.map π) κ (hprodSm n) (hprodCompLp n)).1
  have hφLp : MemLp φ 2 (μ.map π) :=
    memLp_finsetSum s (fun n hn => htermLp n)
  have hφsq : ∀ᵐ z ∂μ.map π, (φ z) ^ 2 ≤ (s.card : ℝ) * (C * R) := by
    filter_upwards [hB, hRank] with z hzB hzR
    have htest := sequenceBesselBound_sq_sum_integral_le_rank hzB hC s F
      (fun n => memLp_kernel_input κ F hF hbound z n)
      (fun n hn => norm_kernelVector_le_one κ F hF hbound z n)
    have hr : (conditionalTestRank μ π s F hF hbound z : ℝ) ≤ R := by
      exact_mod_cast hzR
    exact htest.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hr hC) (Nat.cast_nonneg _))
  have hφintegral : (∫ z, φ z ∂μ.map π) = ∑ n ∈ s, ∫ x, F n x * U n x ∂μ := by
    change (∫ z, ∑ n ∈ s, ∫ x, F n x * U n x ∂κ z ∂μ.map π) = _
    rw [integral_finsetSum s (fun n hn => (htermLp n).integrable one_le_two)]
    apply Finset.sum_congr rfl
    intro n hn
    have hi := integral_comp_kernel (μ.map π) κ ((hprodCompLp n).integrable one_le_two)
    rw [ConditionalJoinings.conditionalLaw_comp μ π hπ] at hi
    exact hi.symm
  calc
    (∑ n ∈ s, ∫ x, F n x * U n x ∂μ) ^ 2 = (∫ z, φ z ∂μ.map π) ^ 2 :=
      congrArg (fun t : ℝ => t ^ 2) hφintegral.symm
    _ ≤ ∫ z, (φ z) ^ 2 ∂μ.map π := sq_integral_le_integral_sq _ hφLp
    _ ≤ ∫ _z, (s.card : ℝ) * (C * R) ∂μ.map π :=
      integral_mono_ae hφLp.integrable_sq (integrable_const _) hφsq
    _ = (s.card : ℝ) * (C * R) := by simp

/-- Quantitative form of the one-input rank estimate for the actual orbit
of a conditional Bessel vector, with one constant for all testing families. -/
theorem conditionalBessel_rank_test_bound
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ) (hT : MeasurePreserving T μ μ)
    {v : X → ℝ} (hv : IsConditionalBessel μ π T a v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset ℤ) (F : ℤ → X → ℝ)
      (hF : ∀ n, Measurable (F n)) (hbound : ∀ n x, ‖F n x‖ ≤ 1) (R : ℕ),
      (∀ᵐ z ∂μ.map π, conditionalTestRank μ π s F hF hbound z ≤ R) →
      (∑ n ∈ s, ∫ x, F n x * orbitSequence T a v n x ∂μ) ^ 2 ≤
        (s.card : ℝ) * (C * R) := by
  obtain ⟨C, hC, hB⟩ := hv.bound
  refine ⟨C, hC, ?_⟩
  intro s F hF hbound R hRank
  exact conditional_bessel_sq_sum_integral_le_rank μ π hπ (orbitSequence T a v)
    (fun n => hv.stronglyMeasurable.comp_measurable (measurable_integerIterate T (a * n)))
    (fun n => hv.memLp.comp_measurePreserving (measurePreserving_integerIterate T hT (a * n)))
    hC hB s F hF hbound R hRank

/-- The integer time interval in the paper's averages. -/
def integerInterval (m : ℕ) : Finset ℤ := Finset.Ico 0 (m : ℤ)

@[simp] theorem card_integerInterval (m : ℕ) : (integerInterval m).card = m := by
  simp [integerInterval]

/-- The actual scalar testing average, including the varying testing family. -/
noncomputable def pairingAverage (μ : Measure X) (T : X ≃ᵐ X) (a : ℤ)
    (F : ℕ → ℤ → X → ℝ) (v : X → ℝ) (m : ℕ) : ℝ :=
  (∑ n ∈ integerInterval m, ∫ x, F m n x * orbitSequence T a v n x ∂μ) / (m : ℝ)

/-- The one-input estimate already holds for every sublinear rank budget. -/
theorem conditionalBessel_pairingAverage_tendsto_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ) (hT : MeasurePreserving T μ μ)
    {v : X → ℝ} (hv : IsConditionalBessel μ π T a v)
    (F : ℕ → ℤ → X → ℝ) (hF : ∀ m n, Measurable (F m n))
    (hbound : ∀ m n x, ‖F m n x‖ ≤ 1) (R : ℕ → ℕ)
    (hRank : ∀ m, ∀ᵐ z ∂μ.map π,
      conditionalTestRank μ π (integerInterval m) (F m) (hF m) (hbound m) z ≤ R m)
    (hR : Tendsto (fun m => (R m : ℝ) / (m : ℝ)) atTop (𝓝 0)) :
    Tendsto (pairingAverage μ T a F v) atTop (𝓝 0) := by
  obtain ⟨C, hC, htest⟩ := conditionalBessel_rank_test_bound μ π hπ T a hT hv
  have hsq : ∀ᶠ m in atTop,
      (pairingAverage μ T a F v m) ^ 2 ≤ C * ((R m : ℝ) / (m : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hb := htest (integerInterval m) (F m) (hF m) (hbound m) (R m) (hRank m)
    rw [card_integerInterval] at hb
    unfold pairingAverage
    rw [div_pow]
    calc
      _ ≤ ((m : ℝ) * (C * R m)) / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hb (sq_nonneg _)
      _ = C * ((R m : ℝ) / (m : ℝ)) := by
        field_simp
  have ht : Tendsto (fun m => (pairingAverage μ T a F v m) ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun m => sq_nonneg _) hsq
    simpa only [mul_zero] using hR.const_mul C
  have habs : Tendsto (fun m => Real.sqrt ((pairingAverage μ T a F v m) ^ 2))
      atTop (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  rw [Real.sqrt_zero] at habs
  have hnorm : Tendsto (fun m => ‖pairingAverage μ T a F v m‖) atTop (𝓝 0) := by
    exact habs.congr fun m => by rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- A bounded testing function as its actual global L² class. -/
noncomputable def boundedTestLp (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → ℝ) (hF : Measurable F) (hbound : ∀ x, ‖F x‖ ≤ 1) : Lp ℝ 2 μ :=
  (MemLp.of_bound hF.aestronglyMeasurable 1 (ae_of_all μ hbound)).toLp F

theorem norm_boundedTestLp_le_one (μ : Measure X) [IsProbabilityMeasure μ]
    (F : X → ℝ) (hF : Measurable F) (hbound : ∀ x, ‖F x‖ ≤ 1) :
    ‖boundedTestLp μ F hF hbound‖ ≤ 1 := by
  have hpoint : ∀ᵐ x ∂μ, ‖boundedTestLp μ F hF hbound x‖ ≤ 1 := by
    filter_upwards [(MemLp.of_bound hF.aestronglyMeasurable 1
      (ae_of_all μ hbound)).coeFn_toLp] with x hx
    change ‖(MemLp.of_bound hF.aestronglyMeasurable 1
      (ae_of_all μ hbound)).toLp F x‖ ≤ 1
    rw [hx]
    exact hbound x
  simpa [measureUnivNNReal] using
    Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 1) hpoint

/-- The same test average acting on an actual L² class. -/
noncomputable def pairingAverageLp (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (a : ℤ) (hT : MeasurePreserving T μ μ)
    (F : ℕ → ℤ → X → ℝ) (hF : ∀ m n, Measurable (F m n))
    (hbound : ∀ m n x, ‖F m n x‖ ≤ 1) (u : Lp ℝ 2 μ) (m : ℕ) : ℝ :=
  (∑ n ∈ integerInterval m, ⟪boundedTestLp μ (F m n) (hF m n) (hbound m n),
    Lp.compMeasurePreserving (integerIterate T (a * n))
      (measurePreserving_integerIterate T hT (a * n)) u⟫_ℝ) / (m : ℝ)

theorem pairingAverageLp_toLp (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (a : ℤ) (hT : MeasurePreserving T μ μ)
    (F : ℕ → ℤ → X → ℝ) (hF : ∀ m n, Measurable (F m n))
    (hbound : ∀ m n x, ‖F m n x‖ ≤ 1)
    {u : X → ℝ} (hu : MemLp u 2 μ) (m : ℕ) :
    pairingAverageLp μ T a hT F hF hbound (hu.toLp u) m = pairingAverage μ T a F u m := by
  unfold pairingAverageLp pairingAverage
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [Lp.toLp_compMeasurePreserving]
  exact inner_toLp_eq_integral
    (MemLp.of_bound (hF m n).aestronglyMeasurable 1 (ae_of_all μ (hbound m n)))
    (hu.comp_measurePreserving (measurePreserving_integerIterate T hT (a * n)))

/-- Every averaging scale is a contraction as a scalar functional on L².
This gives a uniform approximation error when passing to the Bessel closure. -/
theorem pairingAverageLp_dist_le (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (a : ℤ) (hT : MeasurePreserving T μ μ)
    (F : ℕ → ℤ → X → ℝ) (hF : ∀ m n, Measurable (F m n))
    (hbound : ∀ m n x, ‖F m n x‖ ≤ 1) (u v : Lp ℝ 2 μ) (m : ℕ) :
    dist (pairingAverageLp μ T a hT F hF hbound u m)
      (pairingAverageLp μ T a hT F hF hbound v m) ≤ dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hm : m = 0
  · subst m
    simp only [pairingAverageLp, Nat.cast_zero, div_zero, sub_self, norm_zero]
    exact norm_nonneg _
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  let e (n : ℤ) := boundedTestLp μ (F m n) (hF m n) (hbound m n)
  let U (n : ℤ) := Lp.compMeasurePreserving (E := ℝ) (p := 2)
    (integerIterate T (a * n)) (measurePreserving_integerIterate T hT (a * n))
  have hterm (n : ℤ) : |⟪e n, U n u⟫_ℝ - ⟪e n, U n v⟫_ℝ| ≤ ‖u - v‖ := by
    rw [← inner_sub_right, ← map_sub]
    calc
      |⟪e n, U n (u - v)⟫_ℝ| ≤ ‖e n‖ * ‖U n (u - v)‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖U n (u - v)‖ :=
        mul_le_mul_of_nonneg_right (norm_boundedTestLp_le_one μ _ _ _) (norm_nonneg _)
      _ = ‖u - v‖ := by rw [one_mul, Lp.norm_compMeasurePreserving]
  have hsum : |∑ n ∈ integerInterval m,
      (⟪e n, U n u⟫_ℝ - ⟪e n, U n v⟫_ℝ)| ≤ (m : ℝ) * ‖u - v‖ := by
    calc
      _ ≤ ∑ n ∈ integerInterval m,
          |⟪e n, U n u⟫_ℝ - ⟪e n, U n v⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ integerInterval m, ‖u - v‖ := Finset.sum_le_sum fun n hn => hterm n
      _ = (m : ℝ) * ‖u - v‖ := by simp
  change ‖(∑ n ∈ integerInterval m, ⟪e n, U n u⟫_ℝ) / (m : ℝ) -
    (∑ n ∈ integerInterval m, ⟪e n, U n v⟫_ℝ) / (m : ℝ)‖ ≤ _
  rw [← sub_div, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_div,
    abs_of_pos hmpos]
  apply (div_le_iff₀ hmpos).mpr
  exact hsum.trans_eq (mul_comm _ _)

/-- The complete one-input closure step. The limiting statement is proved
for the actual closed Bessel subspace, using the uniform L² contraction. -/
theorem besselClosure_pairingAverageLp_tendsto_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ) (hT : MeasurePreserving T μ μ)
    (F : ℕ → ℤ → X → ℝ) (hF : ∀ m n, Measurable (F m n))
    (hbound : ∀ m n x, ‖F m n x‖ ≤ 1) (R : ℕ → ℕ)
    (hRank : ∀ m, ∀ᵐ z ∂μ.map π,
      conditionalTestRank μ π (integerInterval m) (F m) (hF m) (hbound m) z ≤ R m)
    (hR : Tendsto (fun m => (R m : ℝ) / (m : ℝ)) atTop (𝓝 0))
    {u : Lp ℝ 2 μ} (hu : u ∈ besselClosure μ π T a) :
    Tendsto (pairingAverageLp μ T a hT F hF hbound u) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hclosure : u ∈ closure (besselSubmodule μ π T a : Set (Lp ℝ 2 μ)) := hu
  obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hclosure (ε / 2) hhalf
  obtain ⟨v, hv, rfl⟩ := hw
  have ht : Tendsto (pairingAverageLp μ T a hT F hF hbound (hv.memLp.toLp v)) atTop (𝓝 0) := by
    have h := conditionalBessel_pairingAverage_tendsto_zero μ π hπ T a hT hv
      F hF hbound R hRank hR
    exact h.congr (fun m => (pairingAverageLp_toLp μ T a hT F hF hbound hv.memLp m).symm)
  have hevent := Metric.tendsto_nhds.mp ht (ε / 2) hhalf
  filter_upwards [hevent] with m hm
  calc
    dist (pairingAverageLp μ T a hT F hF hbound u m) 0 ≤
        dist (pairingAverageLp μ T a hT F hF hbound u m)
          (pairingAverageLp μ T a hT F hF hbound (hv.memLp.toLp v) m) +
        dist (pairingAverageLp μ T a hT F hF hbound (hv.memLp.toLp v) m) 0 :=
      dist_triangle _ _ _
    _ ≤ dist u (hv.memLp.toLp v) +
        dist (pairingAverageLp μ T a hT F hF hbound (hv.memLp.toLp v) m) 0 :=
      add_le_add (pairingAverageLp_dist_le μ T a hT F hF hbound _ _ m) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hdist hm
    _ = ε := add_halves ε

theorem besselClosure_pairingAverage_tendsto_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ) (hT : MeasurePreserving T μ μ)
    (F : ℕ → ℤ → X → ℝ) (hF : ∀ m n, Measurable (F m n))
    (hbound : ∀ m n x, ‖F m n x‖ ≤ 1) (R : ℕ → ℕ)
    (hRank : ∀ m, ∀ᵐ z ∂μ.map π,
      conditionalTestRank μ π (integerInterval m) (F m) (hF m) (hbound m) z ≤ R m)
    (hR : Tendsto (fun m => (R m : ℝ) / (m : ℝ)) atTop (𝓝 0))
    {u : X → ℝ} (hu : MemLp u 2 μ) (hclosure : hu.toLp u ∈ besselClosure μ π T a) :
    Tendsto (pairingAverage μ T a F u) atTop (𝓝 0) := by
  have h := besselClosure_pairingAverageLp_tendsto_zero μ π hπ T a hT F hF hbound
    R hRank hR hclosure
  exact h.congr (fun m => pairingAverageLp_toLp μ T a hT F hF hbound hu m)

/-- Eventual power bounds, a convenient equivalent form of subpolynomial
growth for the induction. -/
def SubpolynomialGrowth (R : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, (R m : ℝ) ≤ (m : ℝ) ^ ε

/-- The logarithmic rank condition appearing verbatim in the manuscript. -/
def LogSubpolynomialRank (R : ℕ → ℕ) : Prop :=
  Tendsto (fun m => Real.log (1 + (R m : ℝ)) / Real.log (m : ℝ)) atTop (𝓝 0)

theorem LogSubpolynomialRank.subpolynomialGrowth {R : ℕ → ℕ}
    (hR : LogSubpolynomialRank R) : SubpolynomialGrowth R := by
  intro ε hε
  have hevent : ∀ᶠ m in atTop,
      Real.log (1 + (R m : ℝ)) / Real.log (m : ℝ) < ε :=
    hR.eventually (gt_mem_nhds hε)
  filter_upwards [hevent, eventually_ge_atTop (2 : ℕ)] with m hm hm2
  have hmone : (1 : ℝ) < m := by exact_mod_cast hm2
  have hmpos : (0 : ℝ) < m := lt_trans zero_lt_one hmone
  have hlog : Real.log (1 + (R m : ℝ)) ≤ ε * Real.log (m : ℝ) :=
    le_of_lt ((div_lt_iff₀ (Real.log_pos hmone)).mp hm)
  have hpow : 1 + (R m : ℝ) ≤ (m : ℝ) ^ ε := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hmpos ε)).mp
    rw [Real.log_rpow hmpos]
    exact hlog
  exact (le_add_of_nonneg_left zero_le_one).trans hpow

theorem SubpolynomialGrowth.mul {R S : ℕ → ℕ}
    (hR : SubpolynomialGrowth R) (hS : SubpolynomialGrowth S) :
    SubpolynomialGrowth (fun m => R m * S m) := by
  intro ε hε
  filter_upwards [hR (ε / 2) (half_pos hε), hS (ε / 2) (half_pos hε),
    eventually_ge_atTop (1 : ℕ)] with m hmR hmS hm1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  rw [Nat.cast_mul]
  calc
    (R m : ℝ) * (S m : ℝ) ≤ (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) :=
      mul_le_mul hmR hmS (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (m : ℝ) ^ ε := by rw [← Real.rpow_add hmpos, add_halves]

theorem SubpolynomialGrowth.sublinear {R : ℕ → ℕ} (hR : SubpolynomialGrowth R) :
    Tendsto (fun m => (R m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  have hupper : ∀ᶠ m in atTop,
      (R m : ℝ) / (m : ℝ) ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [hR (1 / 2) (by norm_num), eventually_ge_atTop (1 : ℕ)]
      with m hm hm1
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have heq : (m : ℝ) ^ (-(1 / 2 : ℝ)) = (m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) := by
      rw [show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num,
        Real.rpow_sub hmpos, Real.rpow_one]
    rw [heq]
    exact div_le_div_of_nonneg_right hm (le_of_lt hmpos)
  apply squeeze_zero' (Eventually.of_forall fun m => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hupper
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop

/-- The exact one-input conclusion with an arbitrary fixed integer spatial
shift and the paper's logarithmic conditional-rank hypothesis. -/
theorem one_input_rank_test
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S) (a p : ℤ)
    (F : ℕ → ℤ → X → ℝ) (hF : ∀ m n, Measurable (F m n))
    (hbound : ∀ m n x, ‖F m n x‖ ≤ 1) (R : ℕ → ℕ)
    (hRank : ∀ m, ∀ᵐ z ∂μ.map π,
      conditionalTestRank μ π (integerInterval m) (F m) (hF m) (hbound m) z ≤ R m)
    (hR : LogSubpolynomialRank R)
    {u : X → ℝ} (hu : MemLp u 2 μ) (hclosure : hu.toLp u ∈ besselClosure μ π T a) :
    Tendsto (fun m => (∑ n ∈ integerInterval m,
      ∫ x, F m n x * u (integerIterate T (a * n + p) x) ∂μ) / (m : ℝ))
      atTop (𝓝 0) := by
  have hS := ConditionalJoinings.factor_measurePreserving μ π hπ T S hT (ae_of_all μ hfactor)
  have heq := equivariantConditionalLaw_of_factor μ π T hπ S hT hfactor
  have hpLp := hu.comp_measurePreserving (measurePreserving_integerIterate T hT p)
  have hshift : hpLp.toLp (u ∘ integerIterate T p) ∈ besselClosure μ π T a := by
    have h := besselClosure_comp_integer μ π T a S hT hS heq p hclosure
    rw [Lp.toLp_compMeasurePreserving] at h
    exact h
  have h := besselClosure_pairingAverage_tendsto_zero μ π hπ T a hT F hF hbound R hRank
    hR.subpolynomialGrowth.sublinear hpLp hshift
  apply h.congr
  intro m
  unfold pairingAverage
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change F m n x * u (integerIterate T p (integerIterate T (a * n) x)) = _
  rw [← integerIterate_add, add_comm p (a * n)]

end LinearPointwiseFull.ConditionalRankTest

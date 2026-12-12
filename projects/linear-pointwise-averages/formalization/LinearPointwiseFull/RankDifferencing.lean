module

public import LinearPointwiseFull.KernelObservationDynamics
public import LinearPointwiseFull.TimeShiftAveraging
public import LinearPointwiseFull.ConditionalRankStability

/-!
# Differencing the actual repeated observations

All shifted copies retain their common conditional sample. The boundary
term is explicit and the new coefficient is the zero-extended time shift
followed by one actual power of the original transformation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory Topology
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.ConditionalRankTest
open LinearPointwiseFull.ConditionalRankStability
open LinearPointwiseFull.SharedObservation
open LinearPointwiseFull.KernelObservationDynamics
open LinearPointwiseFull.TimeShiftAveraging

namespace LinearPointwiseFull.RankDifferencing

theorem norm_finite_average_le_one {I : Type*} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖(∑ i ∈ s, f i) / (s.card : ℝ)‖ ≤ 1 := by
  by_cases hs : s.card = 0
  · simp [hs]
  have hsR : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hs
  rw [norm_div, Real.norm_natCast]
  apply (div_le_iff₀ hsR).mpr
  calc
    ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum hf
    _ = 1 * (s.card : ℝ) := by simp

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
variable {J : Type*} [Fintype J]
variable {Y : J → Type*} [∀ j, MeasurableSpace (Y j)]

noncomputable def orbitProduct
    (K : ∀ j, Kernel X (Y j)) (T : X ≃ᵐ X) (b p : J → ℤ)
    (g : ∀ j, Y j → ℝ) (n : ℤ) (x : X) : ℝ :=
  kernelProduct K (fun j => integerIterate T (b j * n + p j)) g x

noncomputable def observedTerm
    (μ : Measure X) (K : ∀ j, Kernel X (Y j)) (T : X ≃ᵐ X)
    (b₀ : ℤ) (b : J → ℤ) (p₀ : ℤ) (p : J → ℤ)
    (f₀ : X → ℝ) (g : ∀ j, Y j → ℝ)
    (F : ℤ → X → ℝ) (n : ℤ) : ℝ :=
  ∫ x, F n x * (f₀ (integerIterate T (b₀ * n + p₀) x) *
    orbitProduct K T b p g n x) ∂μ

/-- Every out-of-window input is the actual zero function. -/
def zeroTest (m : ℕ) (F : ℤ → X → ℝ) : ℤ → X → ℝ :=
  maskedReindex (integerInterval m) F id

/-- The shifted testing coefficient in the manuscript's shared-sample step. -/
def shiftedTest (m : ℕ) (F : ℤ → X → ℝ) (T : X ≃ᵐ X)
    (b₀ q l n : ℤ) (x : X) : ℝ :=
  zeroTest m F (n + q * l) (integerIterate T (-b₀ * q * l) x)

theorem measurable_zeroTest (m : ℕ) (F : ℤ → X → ℝ)
    (hF : ∀ n, Measurable (F n)) (n : ℤ) : Measurable (zeroTest m F n) :=
  measurable_maskedReindex _ _ _ hF n

theorem norm_zeroTest_le_one (m : ℕ) (F : ℤ → X → ℝ)
    (hF : ∀ n x, ‖F n x‖ ≤ 1) (n : ℤ) (x : X) : ‖zeroTest m F n x‖ ≤ 1 :=
  norm_maskedReindex_le_one _ _ _ hF n x

theorem measurable_shiftedTest (m : ℕ) (F : ℤ → X → ℝ)
    (hF : ∀ n, Measurable (F n)) (T : X ≃ᵐ X) (b₀ q l n : ℤ) :
    Measurable (shiftedTest m F T b₀ q l n) :=
  (measurable_zeroTest m F hF _).comp (measurable_integerIterate T _)

theorem norm_shiftedTest_le_one (m : ℕ) (F : ℤ → X → ℝ)
    (hF : ∀ n x, ‖F n x‖ ≤ 1) (T : X ≃ᵐ X) (b₀ q l n : ℤ) (x : X) :
    ‖shiftedTest m F T b₀ q l n x‖ ≤ 1 :=
  norm_zeroTest_le_one m F hF _ _

variable (μ : Measure X) [IsProbabilityMeasure μ]
variable (K : ∀ j, Kernel X (Y j)) [∀ j, IsMarkovKernel (K j)]
variable (T : X ≃ᵐ X) (b₀ : ℤ) (b : J → ℤ) (p₀ : ℤ) (p : J → ℤ)
variable (f₀ : X → ℝ) (g : ∀ j, Y j → ℝ)

theorem norm_observedTerm_le_one
    (hf₀ : ∀ x, ‖f₀ x‖ ≤ 1) (hg : ∀ j y, ‖g j y‖ ≤ 1)
    (F : ℤ → X → ℝ) (hF : ∀ n x, ‖F n x‖ ≤ 1) (n : ℤ) :
    ‖observedTerm μ K T b₀ b p₀ p f₀ g F n‖ ≤ 1 := by
  have hb : ∀ᵐ x ∂μ, ‖F n x * (f₀ (integerIterate T (b₀ * n + p₀) x) *
      orbitProduct K T b p g n x)‖ ≤ 1 := ae_of_all μ fun x =>
    norm_mul_le_one (hF n x) (norm_mul_le_one (hf₀ _)
      (norm_kernelProduct_le_one K _ g hg x))
  simpa only [observedTerm, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) hb

theorem observedTerm_zero_outside (m : ℕ) (F : ℤ → X → ℝ)
    (n : ℤ) (hn : (m : ℤ) ≤ n) :
    observedTerm μ K T b₀ b p₀ p f₀ g (zeroTest m F) n = 0 := by
  have hnot : n ∉ integerInterval m := by
    simp only [integerInterval, Finset.mem_Ico, not_and]
    intro hnonneg
    omega
  simp [observedTerm, zeroTest, maskedReindex, hnot]

noncomputable def observedAverage (F : ℤ → X → ℝ) (m : ℕ) : ℝ :=
  (∑ n ∈ integerInterval m, observedTerm μ K T b₀ b p₀ p f₀ g F n) / (m : ℝ)

theorem observedAverage_zeroTest (F : ℤ → X → ℝ) (m : ℕ) :
    observedAverage μ K T b₀ b p₀ p f₀ g (zeroTest m F) m =
      observedAverage μ K T b₀ b p₀ p f₀ g F m := by
  unfold observedAverage
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  simp only [observedTerm, zeroTest, maskedReindex, id_eq, if_pos hn]

theorem norm_observedAverage_le_one
    (hf₀ : ∀ x, ‖f₀ x‖ ≤ 1) (hg : ∀ j y, ‖g j y‖ ≤ 1)
    (F : ℤ → X → ℝ) (hF : ∀ n x, ‖F n x‖ ≤ 1) (m : ℕ) :
    ‖observedAverage μ K T b₀ b p₀ p f₀ g F m‖ ≤ 1 := by
  have h := norm_finite_average_le_one (integerInterval m)
    (observedTerm μ K T b₀ b p₀ p f₀ g F)
    (fun n hn => norm_observedTerm_le_one μ K T b₀ b p₀ p f₀ g hf₀ hg F hF n)
  simpa only [card_integerInterval, observedAverage] using h

variable [∀ j, StandardBorelSpace (Y j)] [∀ j, Nonempty (Y j)]
variable (R : ∀ j, Y j ≃ᵐ Y j) (q : ℕ) (c : J → ℤ)

noncomputable def sharedAverage (F : ℤ → X → ℝ) (m H : ℕ) : ℝ :=
  (∑ n ∈ integerInterval m, ∫ x, f₀ (integerIterate T (b₀ * n + p₀) x) *
    ∑ l : Fin H, shiftedTest m F T b₀ q (l.val + 1) n x *
      orbitProduct K T b p
        (fun j y => g j (integerIterate (R j) (c j * (l.val + 1)) y)) n x ∂μ) /
    ((m : ℝ) * H)

theorem observedTerm_shift_eq
    (hT : MeasurePreserving T μ μ)
    (hjoint : ∀ j, MeasurePreserving (Prod.map (integerIterate T (b j)) (R j))
      (μ ⊗ₘ K j) (μ ⊗ₘ K j))
    (hg : ∀ j, Measurable (g j))
    (hc : ∀ j, b j * c j = (q : ℤ) * (b j - b₀))
    (F : ℤ → X → ℝ) (m : ℕ) (n l : ℤ) :
    observedTerm μ K T b₀ b p₀ p f₀ g (zeroTest m F) (n + q * l) =
      ∫ x, f₀ (integerIterate T (b₀ * n + p₀) x) *
        (shiftedTest m F T b₀ q l n x *
          orbitProduct K T b p
            (fun j y => g j (integerIterate (R j) (c j * l) y)) n x) ∂μ :=
  integral_observation_shift μ K T b₀ q b c p p₀ R hT hjoint g hg hc
    f₀ (zeroTest m F (n + q * l)) n l


/-- The common-sample expression equals the finite mean of actual shifted
original averages. This identity includes all integrability obligations. -/
theorem sharedAverage_eq_average_shifts
    (hT : MeasurePreserving T μ μ)
    (hjoint : ∀ j, MeasurePreserving (Prod.map (integerIterate T (b j)) (R j))
      (μ ⊗ₘ K j) (μ ⊗ₘ K j))
    (hf₀ : Measurable f₀) (hf₀b : ∀ x, ‖f₀ x‖ ≤ 1)
    (hg : ∀ j, Measurable (g j)) (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hc : ∀ j, b j * c j = (q : ℤ) * (b j - b₀))
    (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (hFb : ∀ n x, ‖F n x‖ ≤ 1) (m H : ℕ) :
    sharedAverage μ K T b₀ b p₀ p f₀ g R q c F m H =
      (∑ l : Fin H, (∑ n ∈ integerInterval m,
        observedTerm μ K T b₀ b p₀ p f₀ g (zeroTest m F)
          (n + (q : ℤ) * (l.val + 1))) / (m : ℝ)) / (H : ℝ) := by
  have hi (n : ℤ) (l : Fin H) : Integrable (fun x =>
      f₀ (integerIterate T (b₀ * n + p₀) x) *
        (shiftedTest m F T b₀ q (l.val + 1) n x *
          orbitProduct K T b p
            (fun j y => g j (integerIterate (R j) (c j * (l.val + 1)) y)) n x)) μ := by
    have h := (memLp_weighted_kernelProduct μ K
      (fun j => integerIterate T (b j * n + p j))
      (fun j => measurable_integerIterate T _)
      (fun x => f₀ (integerIterate T (b₀ * n + p₀) x) *
        shiftedTest m F T b₀ q (l.val + 1) n x)
      ((hf₀.comp (measurable_integerIterate T _)).mul
        (measurable_shiftedTest m F hF T b₀ q (l.val + 1) n))
      (fun x => norm_mul_le_one (hf₀b _) (norm_shiftedTest_le_one m F hFb T b₀ q _ n x))
      (fun j y => g j (integerIterate (R j) (c j * (l.val + 1)) y))
      (fun j => (hg j).comp (measurable_integerIterate (R j) _))
      (fun j y => hgb j _)).integrable one_le_two
    simpa only [mul_assoc, orbitProduct] using h
  have hsum :
      (∑ n ∈ integerInterval m, ∫ x, f₀ (integerIterate T (b₀ * n + p₀) x) *
        ∑ l : Fin H, shiftedTest m F T b₀ q (l.val + 1) n x *
          orbitProduct K T b p
            (fun j y => g j (integerIterate (R j) (c j * (l.val + 1)) y)) n x ∂μ) =
      ∑ l : Fin H, ∑ n ∈ integerInterval m,
        observedTerm μ K T b₀ b p₀ p f₀ g (zeroTest m F)
          (n + (q : ℤ) * (l.val + 1)) := by
    calc
      _ = ∑ n ∈ integerInterval m, ∑ l : Fin H, ∫ x,
          f₀ (integerIterate T (b₀ * n + p₀) x) *
            (shiftedTest m F T b₀ q (l.val + 1) n x *
              orbitProduct K T b p
                (fun j y => g j (integerIterate (R j) (c j * (l.val + 1)) y)) n x) ∂μ := by
        apply Finset.sum_congr rfl
        intro n hn
        simp_rw [Finset.mul_sum]
        exact integral_finsetSum Finset.univ (fun l hl => hi n l)
      _ = ∑ l : Fin H, ∑ n ∈ integerInterval m, ∫ x,
          f₀ (integerIterate T (b₀ * n + p₀) x) *
            (shiftedTest m F T b₀ q (l.val + 1) n x *
              orbitProduct K T b p
                (fun j y => g j (integerIterate (R j) (c j * (l.val + 1)) y)) n x) ∂μ :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l hl
        apply Finset.sum_congr rfl
        intro n hn
        exact (observedTerm_shift_eq μ K T b₀ b p₀ p f₀ g R q c
          hT hjoint hg hc F m n (l.val + 1)).symm
  unfold sharedAverage
  rw [hsum, ← div_div, ← Finset.sum_div]

/-- Explicit comparison between the original and shared-observation means. -/
theorem norm_observedAverage_sub_sharedAverage_le
    (hT : MeasurePreserving T μ μ)
    (hjoint : ∀ j, MeasurePreserving (Prod.map (integerIterate T (b j)) (R j))
      (μ ⊗ₘ K j) (μ ⊗ₘ K j))
    (hf₀ : Measurable f₀) (hf₀b : ∀ x, ‖f₀ x‖ ≤ 1)
    (hg : ∀ j, Measurable (g j)) (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hc : ∀ j, b j * c j = (q : ℤ) * (b j - b₀))
    (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (hFb : ∀ n x, ‖F n x‖ ≤ 1) (m H : ℕ) (hH : 0 < H) :
    ‖observedAverage μ K T b₀ b p₀ p f₀ g F m -
      sharedAverage μ K T b₀ b p₀ p f₀ g R q c F m H‖ ≤ ((q * H : ℕ) : ℝ) / m := by
  have h := norm_average_sub_finite_shifts_le (L := Fin H) m (q * H)
    (by simpa only [Fintype.card_fin] using hH) (fun l => q * (l.val + 1))
    (fun l => Nat.mul_le_mul_left q l.isLt)
    (observedTerm μ K T b₀ b p₀ p f₀ g (zeroTest m F))
    (fun n hn => observedTerm_zero_outside μ K T b₀ b p₀ p f₀ g m F n hn)
    (fun n => norm_observedTerm_le_one μ K T b₀ b p₀ p f₀ g hf₀b hgb
      (zeroTest m F) (norm_zeroTest_le_one m F hFb) n)
  have hzero := observedAverage_zeroTest μ K T b₀ b p₀ p f₀ g F m
  have hshared := sharedAverage_eq_average_shifts μ K T b₀ b p₀ p f₀ g R q c
    hT hjoint hf₀ hf₀b hg hgb hc F hF hFb m H
  rw [hshared]
  change ‖observedAverage μ K T b₀ b p₀ p f₀ g F m - _‖ ≤ _
  rw [← hzero]
  simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    observedAverage] using h

/-- The shared mean remains bounded by one, including the empty windows. -/
theorem norm_sharedAverage_le_one
    (hT : MeasurePreserving T μ μ)
    (hjoint : ∀ j, MeasurePreserving (Prod.map (integerIterate T (b j)) (R j))
      (μ ⊗ₘ K j) (μ ⊗ₘ K j))
    (hf₀ : Measurable f₀) (hf₀b : ∀ x, ‖f₀ x‖ ≤ 1)
    (hg : ∀ j, Measurable (g j)) (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hc : ∀ j, b j * c j = (q : ℤ) * (b j - b₀))
    (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (hFb : ∀ n x, ‖F n x‖ ≤ 1) (m H : ℕ) :
    ‖sharedAverage μ K T b₀ b p₀ p f₀ g R q c F m H‖ ≤ 1 := by
  rw [sharedAverage_eq_average_shifts μ K T b₀ b p₀ p f₀ g R q c
    hT hjoint hf₀ hf₀b hg hgb hc F hF hFb m H]
  have h := norm_finite_average_le_one (Finset.univ : Finset (Fin H))
    (fun l => (∑ n ∈ integerInterval m,
      observedTerm μ K T b₀ b p₀ p f₀ g (zeroTest m F)
        (n + (q : ℤ) * (l.val + 1))) / (m : ℝ)) (by
      intro l hl
      have hn := norm_finite_average_le_one (integerInterval m)
        (fun n => observedTerm μ K T b₀ b p₀ p f₀ g (zeroTest m F)
          (n + (q : ℤ) * (l.val + 1)))
        (fun n hn => norm_observedTerm_le_one μ K T b₀ b p₀ p f₀ g hf₀b hgb
          (zeroTest m F) (norm_zeroTest_le_one m F hFb) _)
      simpa only [card_integerInterval] using hn)
  simpa only [Finset.card_univ, Fintype.card_fin] using h


/-- Every entry uses the same auxiliary point in both shifted factors. -/
noncomputable def correlationAverage (F : ℤ → X → ℝ) (m H : ℕ) : ℝ :=
  (∑ l : Fin H, ∑ l' : Fin H,
    (∑ n ∈ integerInterval m, ∫ x,
      (shiftedTest m F T b₀ q (l.val + 1) n x *
        shiftedTest m F T b₀ q (l'.val + 1) n x) *
      orbitProduct K T b p (fun j y =>
        g j (integerIterate (R j) (c j * (l.val + 1)) y) *
        g j (integerIterate (R j) (c j * (l'.val + 1)) y)) n x ∂μ) /
      (m : ℝ)) / (H : ℝ) ^ 2

/-- The full quadratic shared-observation bound at fixed positive lengths. -/
theorem sharedAverage_sq_le_correlationAverage
    (hf₀ : Measurable f₀) (hf₀b : ∀ x, ‖f₀ x‖ ≤ 1)
    (hg : ∀ j, Measurable (g j)) (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (hFb : ∀ n x, ‖F n x‖ ≤ 1) (m H : ℕ) (hm : 0 < m) (hH : 0 < H) :
    (sharedAverage μ K T b₀ b p₀ p f₀ g R q c F m H) ^ 2 ≤
      correlationAverage μ K T b₀ b p g R q c F m H := by
  have h := shared_finite_time_average_bound (L := Fin H)
    (integerInterval m) (by simpa only [card_integerInterval] using hm)
    (by simpa only [Fintype.card_fin] using hH) μ K
    (fun n j => integerIterate T (b j * n + p j))
    (fun n j => measurable_integerIterate T _)
    (fun n x => f₀ (integerIterate T (b₀ * n + p₀) x))
    (fun n => hf₀.comp (measurable_integerIterate T _)) (fun n x => hf₀b _)
    (fun n l => shiftedTest m F T b₀ q (l.val + 1) n)
    (fun n l => measurable_shiftedTest m F hF T b₀ q _ n)
    (fun n l x => norm_shiftedTest_le_one m F hFb T b₀ q _ n x)
    (fun j l y => g j (integerIterate (R j) (c j * (l.val + 1)) y))
    (fun j l => (hg j).comp (measurable_integerIterate (R j) _))
    (fun j l y => hgb j _)
  simpa only [sharedAverage, correlationAverage, orbitProduct,
    card_integerInterval, Fintype.card_fin] using h

/-- The manuscript's differencing inequality with an explicit boundary
constant. No independence between distinct shifted copies is assumed. -/
theorem observedAverage_sq_le_correlationAverage
    (hT : MeasurePreserving T μ μ)
    (hjoint : ∀ j, MeasurePreserving (Prod.map (integerIterate T (b j)) (R j))
      (μ ⊗ₘ K j) (μ ⊗ₘ K j))
    (hf₀ : Measurable f₀) (hf₀b : ∀ x, ‖f₀ x‖ ≤ 1)
    (hg : ∀ j, Measurable (g j)) (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hc : ∀ j, b j * c j = (q : ℤ) * (b j - b₀))
    (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (hFb : ∀ n x, ‖F n x‖ ≤ 1) (m H : ℕ) (hm : 0 < m) (hH : 0 < H) :
    (observedAverage μ K T b₀ b p₀ p f₀ g F m) ^ 2 ≤
      correlationAverage μ K T b₀ b p g R q c F m H +
        2 * (((q * H : ℕ) : ℝ) / m) := by
  have hA := norm_observedAverage_le_one μ K T b₀ b p₀ p f₀ g hf₀b hgb F hFb m
  have hB := norm_sharedAverage_le_one μ K T b₀ b p₀ p f₀ g R q c
    hT hjoint hf₀ hf₀b hg hgb hc F hF hFb m H
  have he := norm_observedAverage_sub_sharedAverage_le μ K T b₀ b p₀ p f₀ g R q c
    hT hjoint hf₀ hf₀b hg hgb hc F hF hFb m H hH
  exact (sq_le_sq_add_twice_error hA hB he).trans (add_le_add
    (sharedAverage_sq_le_correlationAverage μ K T b₀ b p₀ p f₀ g R q c
      hf₀ hf₀b hg hgb F hF hFb m H hm hH) le_rfl)

end LinearPointwiseFull.RankDifferencing

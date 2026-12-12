module

public import LinearPointwiseFull.NonconvergenceIntegral
public import LinearPointwiseFull.FlowAverages

@[expose] public section

/-!
# The actual phase-weight identity for the initial suspension

The phase weight uses the genuine phase coordinates at slopes 1 and 2.
On a phase support on which the integer floor offsets vanish, its finite
selected integral agrees with a scalar discrete average, up to the explicit
initial-term correction. The support premise is geometric, with no
convergence or selected-law conclusion hidden in it.
-/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace LinearPointwiseFull.SuspensionWitness

open SuspensionFlow FlowAverages NonconvergenceIntegral

variable {X : Type*} [MeasurableSpace X]

def phaseWeight (α β : UnitAddCircle → ℝ) (u₁ u₂ : UnitAddCircle) : ℝ :=
  α (2 • u₁ - u₂) * β (u₂ - u₁)

/-- The two phase coordinates recover the original phase and elapsed time. -/
theorem phaseWeight_orbit (α β : UnitAddCircle → ℝ) (u : UnitAddCircle) (t : ℝ) :
    phaseWeight α β (u + (t : UnitAddCircle)) (u + ((2 * t : ℝ) : UnitAddCircle)) =
      α u * β (t : UnitAddCircle) := by
  have h₁ : 2 • (u + (t : UnitAddCircle)) -
      (u + ((2 * t : ℝ) : UnitAddCircle)) = u := by
    simp only [two_mul, AddCircle.coe_add, two_nsmul]
    abel
  have h₂ : (u + ((2 * t : ℝ) : UnitAddCircle)) -
      (u + (t : UnitAddCircle)) = (t : UnitAddCircle) := by
    simp only [two_mul, AddCircle.coe_add]
    abel
  simp only [phaseWeight, h₁, h₂]

@[simp] theorem circle_nat_add (n : ℕ) (s : ℝ) :
    (((n : ℝ) + s : ℝ) : UnitAddCircle) = (s : UnitAddCircle) := by
  have hn : ((n : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨(n : ℤ), by simp⟩
  rw [AddCircle.coe_add, hn, zero_add]

noncomputable def suspensionProduct (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (ty : ℝ × (UnitAddCircle × X)) : ℝ :=
  ∏ j, r j (action T ((a j : ℝ) * ty.1) ty.2).2

noncomputable def zeroBasedAverage (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (N : ℕ) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∏ j,
    r j (integerIterate T (a j * (n : ℤ)) x)

theorem measurable_suspensionProduct (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j)) :
    Measurable (suspensionProduct T a r) := by
  apply Finset.measurable_fun_prod
  intro j hj
  exact (hr j).comp (measurable_snd.comp ((action_jointly_measurable T).comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd)))

theorem norm_suspensionProduct_le_one (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (hr : ∀ j x, ‖r j x‖ ≤ 1)
    (ty : ℝ × (UnitAddCircle × X)) : ‖suspensionProduct T a r ty‖ ≤ 1 := by
  rw [suspensionProduct, norm_prod]
  exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hr _ _)

/-- The floor cocycle on a unit time block has exactly the integer slope. -/
theorem suspensionProduct_block (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (u : UnitAddCircle) (x : X) (s : ℝ)
    (hoff : ∀ j, ⌊phaseRep u + (a j : ℝ) * s⌋ = (0 : ℤ)) (n : ℕ) :
    suspensionProduct T a r ((n : ℝ) + s, (u, x)) =
      ∏ j, r j (integerIterate T (a j * (n : ℤ)) x) := by
  apply Finset.prod_congr rfl
  intro j hj
  have heq : phaseRep u + (a j : ℝ) * ((n : ℝ) + s) =
      (phaseRep u + (a j : ℝ) * s) + ((a j * (n : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  simp only [action, heq, Int.floor_add_intCast, hoff j, zero_add]

/-- The explicit phase rectangles from the manuscript force every signed
integer slope to have zero floor offset. -/
theorem floor_offsets_of_phase_support {d : ℕ} (a : Fin d → ℤ)
    (M : ℝ) (hM : 0 < M) (ha : ∀ j, |(a j : ℝ)| ≤ M)
    (α β : UnitAddCircle → ℝ)
    (hα : ∀ u, α u ≠ 0 → phaseRep u ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2))
    (hβ : ∀ v, β v ≠ 0 → phaseRep v ∈ Set.Ioo (0 : ℝ) (1 / (4 * M)))
    (u : UnitAddCircle) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hαu : α u ≠ 0) (hβs : β (s : UnitAddCircle) ≠ 0) :
    ∀ j, ⌊phaseRep u + (a j : ℝ) * s⌋ = (0 : ℤ) := by
  have hu := hα u hαu
  have hv := hβ (s : UnitAddCircle) hβs
  have hslt : s < 1 := by
    by_contra hn
    have heq : s = 1 := le_antisymm hs.2 (le_of_not_gt hn)
    subst s
    norm_num [phaseRep_coe] at hv
  have hrep : phaseRep (s : UnitAddCircle) = s := by
    rw [phaseRep_coe, Int.fract_eq_self.mpr ⟨hs.1, hslt⟩]
  rw [hrep] at hv
  have hMs : M * s < 1 / 4 := by
    have ht := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hM)).mp hv.2
    nlinarith
  intro j
  have hprod : |(a j : ℝ) * s| ≤ M * s := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_right (ha j) hs.1
  obtain ⟨hl, hr⟩ := abs_le.mp hprod
  apply Int.floor_eq_zero_iff.mpr
  constructor <;> linarith [hu.1, hu.2]

noncomputable def weightedProduct (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (α β : UnitAddCircle → ℝ)
    (ty : ℝ × (UnitAddCircle × X)) : ℝ :=
  α ty.2.1 * β (ty.1 : UnitAddCircle) * suspensionProduct T a r ty

/-- This is a test of the actual suspended orbit, with no external time
variable in the selected-law test. -/
theorem weightedProduct_eq_phaseWeight (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (α β : UnitAddCircle → ℝ)
    (t : ℝ) (ux : UnitAddCircle × X) :
    weightedProduct T a r α β (t, ux) =
      phaseWeight α β (action T t ux).1 (action T (2 * t) ux).1 *
        ∏ j, r j (action T ((a j : ℝ) * t) ux).2 := by
  rw [show (action T t ux).1 = ux.1 + (t : UnitAddCircle) from rfl,
    show (action T (2 * t) ux).1 = ux.1 + ((2 * t : ℝ) : UnitAddCircle) from rfl,
    phaseWeight_orbit]
  rfl

theorem measurable_weightedProduct (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j))
    (α β : UnitAddCircle → ℝ) (hα : Measurable α) (hβ : Measurable β) :
    Measurable (weightedProduct T a r α β) :=
  ((hα.comp (measurable_fst.comp measurable_snd)).mul
    (hβ.comp ((AddCircle.measurable_mk' (a := (1 : ℝ))).comp measurable_fst))).mul
      (measurable_suspensionProduct T a r hr)

theorem norm_weightedProduct_le_one (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (hr : ∀ j x, ‖r j x‖ ≤ 1)
    (α β : UnitAddCircle → ℝ) (hα : ∀ u, ‖α u‖ ≤ 1) (hβ : ∀ u, ‖β u‖ ≤ 1)
    (ty : ℝ × (UnitAddCircle × X)) : ‖weightedProduct T a r α β ty‖ ≤ 1 := by
  unfold weightedProduct
  rw [norm_mul, norm_mul]
  have hab : ‖α ty.2.1‖ * ‖β (ty.1 : UnitAddCircle)‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hα _) (norm_nonneg _)).trans (by simpa using hβ _)
  exact (mul_le_mul_of_nonneg_right hab (norm_nonneg _)).trans
    (by simpa using norm_suspensionProduct_le_one T a r hr ty)

/-- Unit-block equality on a geometric phase support. -/
theorem weightedProduct_block (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (α β : UnitAddCircle → ℝ)
    (hsupport : ∀ (u : UnitAddCircle) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      α u ≠ 0 → β (s : UnitAddCircle) ≠ 0 →
      ∀ j, ⌊phaseRep u + (a j : ℝ) * s⌋ = (0 : ℤ))
    (n : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ux : UnitAddCircle × X) :
    weightedProduct T a r α β ((n : ℝ) + s, ux) =
      α ux.1 * β (s : UnitAddCircle) *
        ∏ j, r j (integerIterate T (a j * (n : ℤ)) ux.2) := by
  unfold weightedProduct
  rw [circle_nat_add]
  by_cases hα : α ux.1 = 0
  · simp [hα]
  by_cases hβ : β (s : UnitAddCircle) = 0
  · simp [hβ]
  rw [suspensionProduct_block T a r ux.1 ux.2 s (hsupport ux.1 s hs hα hβ) n]

/-- Exact finite identity at every natural length, including the zero
convention. The time integration is over the genuine initial suspension. -/
theorem weighted_intervalAverage_eq (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (α β : UnitAddCircle → ℝ) (hα : Measurable α) (hβ : Measurable β)
    (hαb : ∀ u, ‖α u‖ ≤ 1) (hβb : ∀ u, ‖β u‖ ≤ 1)
    (hsupport : ∀ (u : UnitAddCircle) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      α u ≠ 0 → β (s : UnitAddCircle) ≠ 0 →
      ∀ j, ⌊phaseRep u + (a j : ℝ) * s⌋ = (0 : ℤ))
    (N : ℕ) (ux : UnitAddCircle × X) :
    (N : ℝ)⁻¹ * (∫ t in (0 : ℝ)..(N : ℝ), weightedProduct T a r α β (t, ux)) =
      α ux.1 * (∫ s in Set.Icc (0 : ℝ) 1, β (s : UnitAddCircle)) *
        zeroBasedAverage T a r N ux.2 := by
  let H := weightedProduct T a r α β
  have hHm := measurable_weightedProduct T a r hr α β hα hβ
  have hHb : ∀ ty, |H ty| ≤ 1 := by
    intro ty
    simpa only [Real.norm_eq_abs] using norm_weightedProduct_le_one T a r hrb α β hαb hβb ty
  rw [← integral_phaseAverage_eq H hHm hHb N ux]
  have heq : (∫ s in Set.Icc (0 : ℝ) 1, phaseAverage H N (s, ux)) =
      ∫ s in Set.Icc (0 : ℝ) 1,
        α ux.1 * β (s : UnitAddCircle) * zeroBasedAverage T a r N ux.2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    unfold phaseAverage
    have hsum : (∑ k ∈ Finset.range N, H ((k : ℝ) + s, ux)) =
        α ux.1 * β (s : UnitAddCircle) *
          ∑ k ∈ Finset.range N, ∏ j, r j (integerIterate T (a j * (k : ℤ)) ux.2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      exact weightedProduct_block T a r α β hsupport k s hs ux
    rw [hsum]
    unfold zeroBasedAverage
    ring
  rw [heq, integral_mul_const, integral_const_mul]

theorem measurable_zeroBasedAverage (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j)) (N : ℕ) :
    Measurable (zeroBasedAverage T a r N) := by
  apply measurable_const.mul
  apply Finset.measurable_fun_sum
  intro n hn
  apply Finset.measurable_fun_prod
  intro j hj
  exact (hr j).comp (measurable_integerIterate T _)

theorem norm_zeroBasedAverage_le_one (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (hr : ∀ j x, ‖r j x‖ ≤ 1)
    (N : ℕ) (x : X) : ‖zeroBasedAverage T a r N x‖ ≤ 1 := by
  by_cases hN : N = 0
  · simp [zeroBasedAverage, hN]
  · have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [zeroBasedAverage, norm_mul, norm_inv, Real.norm_of_nonneg hN'.le]
    calc
      _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
          ‖∏ j : Fin d, r j (integerIterate T (a j * (n : ℤ)) x)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro n hn
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hr _ _)
      _ = 1 := by simp [hN]

/-- Dependence of the selected length on the original point alone gives an
exact product-space integral identity. -/
theorem integral_weighted_selected_eq (μ : Measure X) [SFinite μ] (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (α β : UnitAddCircle → ℝ) (hα : Measurable α) (hβ : Measurable β)
    (hαb : ∀ u, ‖α u‖ ≤ 1) (hβb : ∀ u, ‖β u‖ ≤ 1)
    (hsupport : ∀ (u : UnitAddCircle) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      α u ≠ 0 → β (s : UnitAddCircle) ≠ 0 →
      ∀ j, ⌊phaseRep u + (a j : ℝ) * s⌋ = (0 : ℤ)) (N : X → ℕ) :
    (∫ ux, (N ux.2 : ℝ)⁻¹ *
      (∫ t in (0 : ℝ)..(N ux.2 : ℝ), weightedProduct T a r α β (t, ux))
      ∂(volume : Measure UnitAddCircle).prod μ) =
      (∫ u, α u) * (∫ s in Set.Icc (0 : ℝ) 1, β (s : UnitAddCircle)) *
        ∫ x, zeroBasedAverage T a r (N x) x ∂μ := by
  simp_rw [weighted_intervalAverage_eq T a r hr hrb α β hα hβ hαb hβb hsupport]
  rw [integral_prod_mul (fun u => α u * ∫ s in Set.Icc (0 : ℝ) 1, β (s : UnitAddCircle))
    (fun x => zeroBasedAverage T a r (N x) x), integral_mul_const]

/-- Shifting the summation from 0,...,N-1 to 1,...,N costs at most 2/N. -/
theorem abs_zeroBasedAverage_sub_realMultipleAverage_le (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (hr : ∀ j x, ‖r j x‖ ≤ 1)
    (N : ℕ) (x : X) :
    |zeroBasedAverage T a r N x - realMultipleAverage T a r N x| ≤ 2 / (N : ℝ) := by
  let u : ℕ → ℝ := fun n => ∏ j, r j (integerIterate T (a j * (n : ℤ)) x)
  have hu : ∀ n, |u n| ≤ 1 := by
    intro n
    rw [← Real.norm_eq_abs]
    dsimp only [u]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hr _ _)
  have hsum : (∑ n ∈ Finset.range N, u n) -
      (∑ n ∈ Finset.range N, u (n + 1)) = u 0 - u N := by
    have h₁ := Finset.sum_range_succ u N
    have h₂ := Finset.sum_range_succ' u N
    linarith
  change |(N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, u n) -
    (N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, u (n + 1))| ≤ _
  rw [← mul_sub, hsum, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  have hdiff : |u 0 - u N| ≤ 2 := by
    have := abs_sub (u 0) (u N)
    linarith [hu 0, hu N]
  calc
    _ ≤ (N : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = 2 / (N : ℝ) := by ring

/-- The exact initial-term correction for the genuine suspension integral. -/
theorem abs_weighted_intervalAverage_sub_le (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (α β : UnitAddCircle → ℝ) (hα : Measurable α) (hβ : Measurable β)
    (hαb : ∀ u, ‖α u‖ ≤ 1) (hβb : ∀ u, ‖β u‖ ≤ 1)
    (hsupport : ∀ (u : UnitAddCircle) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      α u ≠ 0 → β (s : UnitAddCircle) ≠ 0 →
      ∀ j, ⌊phaseRep u + (a j : ℝ) * s⌋ = (0 : ℤ))
    (N : ℕ) (ux : UnitAddCircle × X) :
    |(N : ℝ)⁻¹ * (∫ t in (0 : ℝ)..(N : ℝ), weightedProduct T a r α β (t, ux)) -
      α ux.1 * (∫ s in Set.Icc (0 : ℝ) 1, β (s : UnitAddCircle)) *
        realMultipleAverage T a r N ux.2| ≤
      |α ux.1 * (∫ s in Set.Icc (0 : ℝ) 1, β (s : UnitAddCircle))| *
        (2 / (N : ℝ)) := by
  rw [weighted_intervalAverage_eq T a r hr hrb α β hα hβ hαb hβb hsupport,
    ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_zeroBasedAverage_sub_realMultipleAverage_le T a r hrb N ux.2)
    (abs_nonneg _)

/-- The initial-term error is uniformly integrable for the actual selected
lengths, because the lower bound holds at every original point. -/
theorem abs_integral_selected_initial_correction_le
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (N : X → ℕ) (hN : Measurable N) (l : ℕ) (hlower : ∀ x, 2 ^ l ≤ N x) :
    |(∫ x, σ * zeroBasedAverage T a r (N x) x ∂μ) -
      (∫ x, σ * realMultipleAverage T a r (N x) x ∂μ)| ≤ 2 / (2 : ℝ) ^ l := by
  have hZi : Integrable (fun x => zeroBasedAverage T a r (N x) x) μ :=
    Integrable.of_bound (measurable_selectedValue _
      (measurable_zeroBasedAverage T a r hr) N hN).aestronglyMeasurable
      1 (ae_of_all μ (fun x => norm_zeroBasedAverage_le_one T a r hrb (N x) x))
  have hRi : Integrable (fun x => realMultipleAverage T a r (N x) x) μ :=
    Integrable.of_bound (measurable_selectedValue _
      (measurable_realMultipleAverage T a r hr) N hN).aestronglyMeasurable
      1 (ae_of_all μ (fun x => norm_realMultipleAverage_le_one T a r hrb (N x) x))
  rw [← integral_sub (hZi.const_mul σ) (hRi.const_mul σ)]
  have hsnorm : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hp (x : X) :
      ‖σ * zeroBasedAverage T a r (N x) x - σ * realMultipleAverage T a r (N x) x‖ ≤
        2 / (2 : ℝ) ^ l := by
    rw [← mul_sub, norm_mul, hsnorm, one_mul, Real.norm_eq_abs]
    apply (abs_zeroBasedAverage_sub_realMultipleAverage_le T a r hrb (N x) x).trans
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast hlower x
  simpa [Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ hp)

/-- Positive ordinary selected averages give a positive finite selected
suspension integral with the actual phase test. The off-event fixed-length
decay and the two positive phase masses are explicit inputs. -/
theorem eventually_weighted_selected_integral_positive
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (W : Set X) (hW : MeasurableSet W) (hWp : 0 < μ W) (ε : ℝ) (hε : 0 < ε)
    (N : ℕ → X → ℕ) (hN : ∀ l, Measurable (N l))
    (hlower : ∀ l x, 2 ^ l ≤ N l x) (q : ℕ → ℕ)
    (hpos : ∀ l x, x ∈ W → ε < σ * realMultipleAverage T a r (N l x) x)
    (hoff : ∀ l x, x ∉ W → N l x = q l)
    (hzero : Tendsto (fun l => ∫ x in Wᶜ, σ * realMultipleAverage T a r (q l) x ∂μ)
      atTop (𝓝 0))
    (α β : UnitAddCircle → ℝ) (hα : Measurable α) (hβ : Measurable β)
    (hαb : ∀ u, ‖α u‖ ≤ 1) (hβb : ∀ u, ‖β u‖ ≤ 1)
    (hαp : 0 < ∫ u, α u) (hβp : 0 < ∫ s in Set.Icc (0 : ℝ) 1, β (s : UnitAddCircle))
    (hsupport : ∀ (u : UnitAddCircle) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      α u ≠ 0 → β (s : UnitAddCircle) ≠ 0 →
      ∀ j, ⌊phaseRep u + (a j : ℝ) * s⌋ = (0 : ℤ)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ l in atTop,
      η ≤ σ * ∫ ux, (N l ux.2 : ℝ)⁻¹ *
        (∫ t in (0 : ℝ)..(N l ux.2 : ℝ), weightedProduct T a r α β (t, ux))
        ∂(volume : Measure UnitAddCircle).prod μ := by
  obtain ⟨δ, hδ, hsel⟩ := eventually_selected_realMultipleAverage_integral_lower
    μ T a r hr hrb σ hσ W hW hWp ε hε N hN q hpos hoff hzero
  let C : ℝ := (∫ u, α u) * (∫ s in Set.Icc (0 : ℝ) 1, β (s : UnitAddCircle))
  have hC : 0 < C := mul_pos hαp hβp
  have herror : Tendsto (fun l : ℕ => 2 / (2 : ℝ) ^ l) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_div_atTop 2
  have hsmall : ∀ᶠ l in atTop, 2 / (2 : ℝ) ^ l < δ / 2 :=
    herror.eventually (gt_mem_nhds (half_pos hδ))
  refine ⟨C * (δ / 2), mul_pos hC (half_pos hδ), ?_⟩
  filter_upwards [hsel, hsmall] with l hl hsmall
  have hdiff := abs_integral_selected_initial_correction_le μ T a r hr hrb σ hσ
    (N l) (hN l) l (hlower l)
  have hlowerZ : δ / 2 ≤ ∫ x, σ * zeroBasedAverage T a r (N l x) x ∂μ := by
    have := (abs_le.mp hdiff).1
    linarith
  rw [integral_weighted_selected_eq μ T a r hr hrb α β hα hβ hαb hβb hsupport (N l)]
  have heq : σ * ((∫ u, α u) * (∫ s in Set.Icc (0 : ℝ) 1, β (s : UnitAddCircle)) *
      ∫ x, zeroBasedAverage T a r (N l x) x ∂μ) =
      C * ∫ x, σ * zeroBasedAverage T a r (N l x) x ∂μ := by
    rw [integral_const_mul]
    dsimp only [C]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hlowerZ hC.le

end LinearPointwiseFull.SuspensionWitness

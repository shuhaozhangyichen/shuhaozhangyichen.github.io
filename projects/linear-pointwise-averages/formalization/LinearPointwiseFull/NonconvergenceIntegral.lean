module

public import LinearPointwiseFull.NonconvergenceGrid
public import LinearPointwiseFull.InitialSuspension

@[expose] public section

/-!
# Positive integrals of the actual selected averages

The positive contribution on the witness event is retained when the fixed
length contribution from its complement tends to zero. The latter is an
explicit premise: this module does not replace the relative multiple L²
argument that supplies it in the main proof.
-/

open MeasureTheory Filter
open scoped BigOperators Topology NNReal

namespace LinearPointwiseFull.NonconvergenceIntegral

variable {X : Type*} [MeasurableSpace X]

/-- Evaluation at an original-point-dependent natural length is measurable. -/
theorem measurable_selectedValue (A : ℕ → X → ℝ) (hA : ∀ n, Measurable (A n))
    (N : X → ℕ) (hN : Measurable N) : Measurable (fun x => A (N x) x) := by
  have hm : Measurable (fun nx : ℕ × X => A nx.1 nx.2) :=
    measurable_from_prod_countable_right (fun n => hA n)
  exact hm.comp (hN.prodMk measurable_id)

/-- The locked real averages are everywhere bounded when all inputs are. -/
theorem norm_realMultipleAverage_le_one (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (hr : ∀ j x, ‖r j x‖ ≤ 1)
    (N : ℕ) (x : X) : ‖realMultipleAverage T a r N x‖ ≤ 1 := by
  by_cases hN : N = 0
  · simp [realMultipleAverage, hN]
  · have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [realMultipleAverage, norm_mul, norm_inv, Real.norm_of_nonneg hN'.le]
    calc
      _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
          ‖∏ j : Fin d, r j (integerIterate T (a j * (n + 1 : ℕ)) x)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro n hn
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hr _ _)
      _ = 1 := by simp [hN]

/-- A pointwise positive witness gives a quantitative integrated lower bound;
the contribution of the complement is preserved exactly. -/
theorem selected_integral_lower
    (μ : Measure X) [IsFiniteMeasure μ]
    (A : ℕ → X → ℝ) (hA : ∀ n, Measurable (A n)) (hb : ∀ n x, ‖A n x‖ ≤ 1)
    (W : Set X) (hW : MeasurableSet W) (ε : ℝ)
    (N : X → ℕ) (hN : Measurable N) (q : ℕ)
    (hpos : ∀ x ∈ W, ε ≤ A (N x) x)
    (hoff : ∀ x, x ∉ W → N x = q) :
    ε * (μ W).toReal + ∫ x in Wᶜ, A q x ∂μ ≤ ∫ x, A (N x) x ∂μ := by
  have hint : Integrable (fun x => A (N x) x) μ :=
    Integrable.of_bound (measurable_selectedValue A hA N hN).aestronglyMeasurable
      1 (ae_of_all μ (fun x => hb (N x) x))
  have hwon : ε * (μ W).toReal ≤ ∫ x in W, A (N x) x ∂μ := by
    have hconst : (∫ _x in W, ε ∂μ) ≤ ∫ x in W, A (N x) x ∂μ := by
      apply integral_mono_ae (integrable_const ε) hint.integrableOn
      filter_upwards [ae_restrict_mem hW] with x hx
      exact hpos x hx
    simpa only [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm] using hconst
  have hoffint : (∫ x in Wᶜ, A (N x) x ∂μ) = ∫ x in Wᶜ, A q x ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hW.compl] with x hx
    rw [hoff x hx]
  have hsplit := integral_add_compl hW hint
  rw [hoffint] at hsplit
  linarith

/-- In particular, the actual selected integral is eventually bounded below
by one fixed positive number. No pointwise rate on the complement is used. -/
theorem eventually_selected_integral_lower
    (μ : Measure X) [IsFiniteMeasure μ]
    (A : ℕ → X → ℝ) (hA : ∀ n, Measurable (A n)) (hb : ∀ n x, ‖A n x‖ ≤ 1)
    (W : Set X) (hW : MeasurableSet W) (hWp : 0 < μ W) (ε : ℝ) (hε : 0 < ε)
    (N : ℕ → X → ℕ) (hN : ∀ l, Measurable (N l)) (q : ℕ → ℕ)
    (hpos : ∀ l x, x ∈ W → ε < A (N l x) x)
    (hoff : ∀ l x, x ∉ W → N l x = q l)
    (hzero : Tendsto (fun l => ∫ x in Wᶜ, A (q l) x ∂μ) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ l in atTop, δ ≤ ∫ x, A (N l x) x ∂μ := by
  have hmass : 0 < (μ W).toReal :=
    ENNReal.toReal_pos (ne_of_gt hWp) (measure_ne_top μ W)
  let δ : ℝ := ε * (μ W).toReal / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  have hevent : ∀ᶠ l in atTop, -δ < ∫ x in Wᶜ, A (q l) x ∂μ :=
    hzero.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hevent] with l hl
  have hbound := selected_integral_lower μ A hA hb W hW ε (N l) (hN l) (q l)
    (fun x hx => (hpos l x hx).le) (hoff l)
  dsimp only [δ] at hl ⊢
  linarith

/-- Every convergent subsequence of the finite selected integrals retains
a strictly positive limit. -/
theorem selected_integral_limit_pos
    (μ : Measure X) [IsFiniteMeasure μ]
    (A : ℕ → X → ℝ) (hA : ∀ n, Measurable (A n)) (hb : ∀ n x, ‖A n x‖ ≤ 1)
    (W : Set X) (hW : MeasurableSet W) (hWp : 0 < μ W) (ε : ℝ) (hε : 0 < ε)
    (N : ℕ → X → ℕ) (hN : ∀ l, Measurable (N l)) (q : ℕ → ℕ)
    (hpos : ∀ l x, x ∈ W → ε < A (N l x) x)
    (hoff : ∀ l x, x ∉ W → N l x = q l)
    (hzero : Tendsto (fun l => ∫ x in Wᶜ, A (q l) x ∂μ) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (c : ℝ)
    (hc : Tendsto (fun l => ∫ x, A (N (φ l) x) x ∂μ) atTop (𝓝 c)) :
    0 < c := by
  obtain ⟨δ, hδ, hlower⟩ := eventually_selected_integral_lower μ A hA hb W hW hWp ε hε
    N hN q hpos hoff hzero
  exact hδ.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hc (hφ.eventually hlower))

/-- The signed genuine averages inherit the unit bound without changing
any of their input functions. -/
theorem norm_signed_realMultipleAverage_le_one (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (hr : ∀ j x, ‖r j x‖ ≤ 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (N : ℕ) (x : X) :
    ‖σ * realMultipleAverage T a r N x‖ ≤ 1 := by
  rcases hσ with rfl | rfl <;>
    simpa using norm_realMultipleAverage_le_one T a r hr N x

/-- Specialization to the actual selected lengths. The only analytic input
left explicit here is decay of the fixed-length integrals off the event. -/
theorem eventually_selected_realMultipleAverage_integral_lower
    (μ : Measure X) [IsFiniteMeasure μ] (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j))
    (hb : ∀ j x, ‖r j x‖ ≤ 1) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (W : Set X) (hW : MeasurableSet W) (hWp : 0 < μ W) (ε : ℝ) (hε : 0 < ε)
    (N : ℕ → X → ℕ) (hN : ∀ l, Measurable (N l)) (q : ℕ → ℕ)
    (hpos : ∀ l x, x ∈ W → ε < σ * realMultipleAverage T a r (N l x) x)
    (hoff : ∀ l x, x ∉ W → N l x = q l)
    (hzero : Tendsto (fun l => ∫ x in Wᶜ, σ * realMultipleAverage T a r (q l) x ∂μ)
      atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ l in atTop, δ ≤ ∫ x, σ * realMultipleAverage T a r (N l x) x ∂μ :=
  eventually_selected_integral_lower μ (fun n x => σ * realMultipleAverage T a r n x)
    (fun n => measurable_const.mul (measurable_realMultipleAverage T a r hr n))
    (norm_signed_realMultipleAverage_le_one T a r hb σ hσ) W hW hWp ε hε
    N hN q hpos hoff hzero

end LinearPointwiseFull.NonconvergenceIntegral

module

public import LinearPointwiseFull.NonconvergenceWitness
public import LinearPointwiseFull.SelectedSampling

@[expose] public section

/-!
# A measurable finite-grid partition for genuine nonconvergence witnesses

The first-hit lengths are reindexed so that the dyadic exponent is at least
its sequence index. Each length is then assigned a finite mantissa and a
nonnegative residual exponent. The resulting level sets are measurable,
disjoint, and cover the entire original space, including outside the
positive-measure witness event. This is the partition used by the selected
flow estimates; it is constructed from the selected lengths themselves.
-/

open MeasureTheory Filter
open scoped NNReal Topology

namespace LinearPointwiseFull.NonconvergenceGrid

open NonconvergenceWitness SelectedSampling

/-- A finite mantissa code for a member of the integer dyadic grid. -/
theorem exists_grid_code {H n : ℕ} (hn : n ∈ dyadicGrid H) :
    ∃ e : Fin H × ℕ, n = (H + e.1.val) * 2 ^ e.2 := by
  obtain ⟨k, q, hqlo, hqhi, hn⟩ := hn
  refine ⟨(⟨q - H, by omega⟩, k), ?_⟩
  simpa only [Nat.add_sub_of_le hqlo] using hn

/-- The code depends only on the selected natural length, not on any
additional information about the point in the original space. -/
noncomputable def gridCode (H : ℕ) (hH : 0 < H) (n : ℕ) : Fin H × ℕ := by
  classical
  exact if h : n ∈ dyadicGrid H then Classical.choose (exists_grid_code h)
    else (⟨0, hH⟩, 0)

theorem gridCode_spec (H : ℕ) (hH : 0 < H) {n : ℕ} (hn : n ∈ dyadicGrid H) :
    n = (H + (gridCode H hH n).1.val) * 2 ^ (gridCode H hH n).2 := by
  simpa only [gridCode, dite_eq_left hn] using Classical.choose_spec (exists_grid_code hn)

/-- A lower bound on the actual length forces the expected lower bound
on its exponent, because the mantissa lies in [H,2H). -/
theorem le_gridCode_exponent (H : ℕ) (hH : 0 < H) {l n : ℕ}
    (hn : n ∈ dyadicGrid H) (hlower : H * 2 ^ l ≤ n) :
    l ≤ (gridCode H hH n).2 := by
  let e := gridCode H hH n
  have heq : n = (H + e.1.val) * 2 ^ e.2 := gridCode_spec H hH hn
  have hmant : H + e.1.val < 2 * H := by have := e.1.isLt; omega
  change l ≤ e.2
  by_contra hbad
  have hkl : e.2 + 1 ≤ l := by omega
  have hp : 2 ^ (e.2 + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hkl
  have hlt : n < H * 2 ^ (e.2 + 1) := by
    calc
      n = (H + e.1.val) * 2 ^ e.2 := heq
      _ < (2 * H) * 2 ^ e.2 := Nat.mul_lt_mul_of_pos_right hmant (by positivity)
      _ = H * 2 ^ (e.2 + 1) := by rw [pow_succ]; ring
  exact (not_lt_of_ge hlower) (hlt.trans_le (Nat.mul_le_mul_left H hp))

noncomputable def shiftedGridCode (H : ℕ) (hH : 0 < H) (l n : ℕ) : Fin H × ℕ :=
  ((gridCode H hH n).1, (gridCode H hH n).2 - l)

theorem shiftedGridCode_spec (H : ℕ) (hH : 0 < H) {l n : ℕ}
    (hn : n ∈ dyadicGrid H) (hlower : H * 2 ^ l ≤ n) :
    n = (H + (shiftedGridCode H hH l n).1.val) *
      2 ^ ((shiftedGridCode H hH l n).2 + l) := by
  dsimp only [shiftedGridCode]
  rw [Nat.sub_add_cancel (le_gridCode_exponent H hH hn hlower)]
  exact gridCode_spec H hH hn

variable {X : Type*} [MeasurableSpace X]

/-- The actual event partition of the original spatial coordinate. -/
def gridEvent (H : ℕ) (hH : 0 < H) (N : ℕ → X → ℕ)
    (l : ℕ) (e : Fin H × ℕ) : Set X :=
  {x | shiftedGridCode H hH l (N l x) = e}

theorem measurableSet_gridEvent (H : ℕ) (hH : 0 < H) (N : ℕ → X → ℕ)
    (hN : ∀ l, Measurable (N l)) (l : ℕ) (e : Fin H × ℕ) :
    MeasurableSet (gridEvent H hH N l e) := by
  exact ((measurable_of_countable (shiftedGridCode H hH l)).comp (hN l))
    (measurableSet_singleton e)

omit [MeasurableSpace X] in
theorem pairwise_disjoint_gridEvent (H : ℕ) (hH : 0 < H) (N : ℕ → X → ℕ) (l : ℕ) :
    Pairwise (fun e e' => Disjoint (gridEvent H hH N l e) (gridEvent H hH N l e')) := by
  intro e e' hne
  apply Set.disjoint_left.mpr
  intro x hx hx'
  exact hne (hx.symm.trans hx')

omit [MeasurableSpace X] in
theorem iUnion_gridEvent (H : ℕ) (hH : 0 < H) (N : ℕ → X → ℕ) (l : ℕ) :
    ⋃ e, gridEvent H hH N l e = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨shiftedGridCode H hH l (N l x), rfl⟩

/-- The coefficients form one fixed finite grid for all selected lengths. -/
def gridCoefficient (H : ℕ) (q : Fin H) : ℝ := (H + q.val : ℕ)

theorem one_le_gridCoefficient (H : ℕ) (hH : 0 < H) (q : Fin H) :
    1 ≤ gridCoefficient H q := by
  dsimp only [gridCoefficient]
  exact_mod_cast (show 1 ≤ H + q.val by omega)

omit [MeasurableSpace X] in
theorem length_eq_on_gridEvent (H : ℕ) (hH : 0 < H) (N : ℕ → X → ℕ)
    (hgrid : ∀ l x, N l x ∈ dyadicGrid H)
    (hlower : ∀ l x, H * 2 ^ l ≤ N l x)
    (l : ℕ) (e : Fin H × ℕ) {x : X} (hx : x ∈ gridEvent H hH N l e) :
    (N l x : ℝ) = gridCoefficient H e.1 * (2 : ℝ) ^ (e.2 + l) := by
  have hn := shiftedGridCode_spec H hH (hgrid l x) (hlower l x)
  change shiftedGridCode H hH l (N l x) = e at hx
  rw [hx] at hn
  dsimp only [gridCoefficient]
  exact_mod_cast hn

omit [MeasurableSpace X] in
/-- The complete-block length used by the selected-flow estimates is exactly
the already checked dyadic block length on each event. -/
theorem blockLength_eq_on_gridEvent (H : ℕ) (hH : 0 < H) (N : ℕ → X → ℕ)
    (hgrid : ∀ l x, N l x ∈ dyadicGrid H)
    (hlower : ∀ l x, H * 2 ^ l ≤ N l x)
    (h : ℝ) (l : ℕ) (e : Fin H × ℕ) {x : X} (hx : x ∈ gridEvent H hH N l e) :
    ⌊(N l x : ℝ) / h⌋₊ = dyadicBlockLength (gridCoefficient H e.1) h (e.2 + l) := by
  rw [length_eq_on_gridEvent H hH N hgrid hlower l e hx]
  rfl

/-- Natural selected lengths viewed in the codomain of the flow construction. -/
def gridLength (N : ℕ → X → ℕ) (l : ℕ) (x : X) : ℝ≥0 := N l x

theorem measurable_gridLength (N : ℕ → X → ℕ)
    (hN : ∀ l, Measurable (N l)) (l : ℕ) : Measurable (gridLength N l) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ≥0))).comp (hN l)

omit [MeasurableSpace X] in
theorem gridLength_lower (H : ℕ) (hH : 0 < H) (N : ℕ → X → ℕ)
    (hlower : ∀ l x, H * 2 ^ l ≤ N l x) (l : ℕ) (x : X) :
    (2 : ℝ) ^ l ≤ (gridLength N l x : ℝ) := by
  have hbase : 2 ^ l ≤ H * 2 ^ l := by
    simpa using
      Nat.mul_le_mul_right (2 ^ l) (Nat.succ_le_iff.mpr hH)
  have hn : 2 ^ l ≤ N l x := hbase.trans (hlower l x)
  change (2 : ℝ) ^ l ≤ ((N l x : ℝ≥0) : ℝ)
  exact_mod_cast hn

omit [MeasurableSpace X] in
theorem gridLength_positive (H : ℕ) (hH : 0 < H) (N : ℕ → X → ℕ)
    (hlower : ∀ l x, H * 2 ^ l ≤ N l x) (l : ℕ) (x : X) :
    0 < (gridLength N l x : ℝ) :=
  (pow_pos (by norm_num) l).trans_le (gridLength_lower H hH N hlower l x)

omit [MeasurableSpace X] in
theorem tendsto_gridLength (H : ℕ) (hH : 0 < H) (N : ℕ → X → ℕ)
    (hlower : ∀ l x, H * 2 ^ l ≤ N l x) (x : X) :
    Tendsto (fun l => (gridLength N l x : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun l => gridLength_lower H hH N hlower l x)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

omit [MeasurableSpace X] in
theorem gridLength_eq_on_gridEvent (H : ℕ) (hH : 0 < H) (N : ℕ → X → ℕ)
    (hgrid : ∀ l x, N l x ∈ dyadicGrid H)
    (hlower : ∀ l x, H * 2 ^ l ≤ N l x)
    (l : ℕ) (e : Fin H × ℕ) {x : X} (hx : x ∈ gridEvent H hH N l e) :
    (gridLength N l x : ℝ) = gridCoefficient H e.1 * (2 : ℝ) ^ (e.2 + l) := by
  exact_mod_cast length_eq_on_gridEvent H hH N hgrid hlower l e hx

/-- Reindexing the actual first-hit selectors places every length, including
the deterministic off-event lengths, in one globally valid dyadic grid. -/
theorem exists_signed_realMultipleAverage_grid
    (μ : Measure X) (T : X ≃ᵐ X) {d : ℕ} (a : Fin d → ℤ)
    (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j))
    (hb : ∀ j x, ‖r j x‖ ≤ 1)
    (h : ¬ (∀ᵐ x ∂μ, Tendsto (fun N => realMultipleAverage T a r N x)
      atTop (𝓝 (0 : ℝ)))) :
    ∃ (σ ε : ℝ) (W : Set X) (m : ℕ) (N : ℕ → X → ℕ),
      (σ = 1 ∨ σ = -1) ∧ 0 < ε ∧ MeasurableSet W ∧ 0 < μ W ∧
      (∀ l, Measurable (N l)) ∧ (∀ l x, 2 ^ m * 2 ^ l ≤ N l x) ∧
      (∀ l x, N l x ∈ dyadicGrid (2 ^ m)) ∧
      (∀ l x, x ∉ W → N l x = 2 ^ (m + l)) ∧
      (∀ l x, x ∈ W → ε < σ * realMultipleAverage T a r (N l x) x) := by
  obtain ⟨σ, ε, W, m, L, hσ, hε, hWm, hWp, hLm, hLlb, hLoff, hLon⟩ :=
    exists_signed_realMultipleAverage_dyadic_selectors μ T a r hr hb h
  refine ⟨σ, ε, W, m, fun l => L (m + l), hσ, hε, hWm, hWp,
    (fun l => hLm (m + l)), ?_, ?_, ?_, ?_⟩
  · intro l x
    simpa only [pow_add] using hLlb (m + l) x
  · intro l x
    by_cases hx : x ∈ W
    · exact (hLon (m + l) x hx).1
    · change L (m + l) x ∈ dyadicGrid (2 ^ m)
      rw [hLoff (m + l) x hx]
      refine ⟨l, 2 ^ m, le_rfl, ?_, ?_⟩
      · have hp : 0 < (2 ^ m : ℕ) := by positivity
        omega
      · exact pow_add 2 m l
  · intro l x hx
    exact hLoff (m + l) x hx
  · intro l x hx
    exact (hLon (m + l) x hx).2

end LinearPointwiseFull.NonconvergenceGrid

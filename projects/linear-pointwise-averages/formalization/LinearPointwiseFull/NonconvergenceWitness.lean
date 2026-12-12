module

public import LinearPointwiseFull.ErgodicReduction
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Measurable witnesses of failure to converge to zero

Measurable nonconvergence witnesses for Sections 5 and 7 of the manuscript.
This module is independent of the relative spectral, product-law and extension
arguments. No mathematical axiom is added.
The first-hit construction is abstract; below it is specialized to a
finite dyadic grid using the length-comparison estimate.
-/

open MeasureTheory Filter
open scoped Topology BigOperators

namespace LinearPointwiseFull.NonconvergenceWitness

variable {X : Type*} [MeasurableSpace X]

/-- Infinitely many strict threshold crossings, written as a tail event. -/
def tailEvent (A : ℕ → X → ℝ) (ε : ℝ) : Set X :=
  {x | ∀ l : ℕ, ∃ n : ℕ, l ≤ n ∧ ε < A n x}

theorem measurableSet_tailEvent (A : ℕ → X → ℝ)
    (hA : ∀ n, Measurable (A n)) (ε : ℝ) :
    MeasurableSet (tailEvent A ε) := by
  let B : ℕ → Set X := fun l =>
    ⋃ n : {n : ℕ // l ≤ n}, {x | ε < A n.val x}
  have hB : ∀ l, MeasurableSet (B l) := by
    intro l
    exact MeasurableSet.iUnion (fun n => measurableSet_lt measurable_const (hA n.val))
  have heq : tailEvent A ε = ⋂ l, B l := by
    ext x
    simp only [tailEvent, Set.mem_ofPred_eq, Set.mem_iInter, B, Set.mem_iUnion]
    constructor
    · intro hx l
      obtain ⟨n, hn, hv⟩ := hx l
      exact ⟨⟨n, hn⟩, hv⟩
    · intro hx l
      obtain ⟨n, hv⟩ := hx l
      exact ⟨n.val, n.property, hv⟩
  rw [heq]
  exact MeasurableSet.iInter hB

/-- A countable family of thresholds suffices to detect failure of a.e.
convergence to zero, with a single fixed sign on a set of positive measure.
No uniform rate in the initial point is assumed. -/
theorem exists_positive_tailEvent_of_not_ae_tendsto_zero
    (μ : Measure X) (A : ℕ → X → ℝ)
    (h : ¬ (∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (𝓝 (0 : ℝ)))) :
    ∃ δ : ℝ, 0 < δ ∧
      (0 < μ (tailEvent A δ) ∨ 0 < μ (tailEvent (fun n x => -A n x) δ)) := by
  classical
  by_contra hfalse
  let c : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hc : ∀ k, 0 < c k := by
    intro k
    dsimp [c]
    positivity
  have hpzero : ∀ k, μ (tailEvent A (c k)) = 0 := by
    intro k
    by_contra hne
    exact hfalse ⟨c k, hc k, Or.inl (pos_iff_ne_zero.mpr hne)⟩
  have hmzero : ∀ k, μ (tailEvent (fun n x => -A n x) (c k)) = 0 := by
    intro k
    by_contra hne
    exact hfalse ⟨c k, hc k, Or.inr (pos_iff_ne_zero.mpr hne)⟩
  have hp : ∀ᵐ x ∂μ, ∀ k : ℕ, x ∉ tailEvent A (c k) := by
    apply ae_all_iff.mpr
    intro k
    apply ae_iff.mpr
    have heq : {x : X | ¬ x ∉ tailEvent A (c k)} = tailEvent A (c k) := by
      ext x
      simp
    rw [heq]
    exact hpzero k
  have hm : ∀ᵐ x ∂μ, ∀ k : ℕ,
      x ∉ tailEvent (fun n x => -A n x) (c k) := by
    apply ae_all_iff.mpr
    intro k
    apply ae_iff.mpr
    have heq : {x : X | ¬ x ∉ tailEvent (fun n x => -A n x) (c k)} =
        tailEvent (fun n x => -A n x) (c k) := by
      ext x
      simp
    rw [heq]
    exact hmzero k
  apply h
  filter_upwards [hp, hm] with x hxpos hxneg
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hcsmall : c k < δ := by simpa only [c] using hk
  have hnp := hxpos k
  have hnm := hxneg k
  change ¬ (∀ l : ℕ, ∃ n : ℕ, l ≤ n ∧ c k < A n x) at hnp
  change ¬ (∀ l : ℕ, ∃ n : ℕ, l ≤ n ∧ c k < -A n x) at hnm
  obtain ⟨lp, hlp⟩ := not_forall.mp hnp
  obtain ⟨lm, hlm⟩ := not_forall.mp hnm
  refine ⟨max lp lm, ?_⟩
  intro n hn
  have hup : A n x ≤ c k := by
    apply le_of_not_gt
    intro hv
    exact hlp ⟨n, (le_max_left lp lm).trans hn, hv⟩
  have hdown : -A n x ≤ c k := by
    apply le_of_not_gt
    intro hv
    exact hlm ⟨n, (le_max_right lp lm).trans hn, hv⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

/-- The sign, positive threshold and positive-measure measurable set used
in the initial selected-law witness. Applied to a centered-input average,
this does not change the centering requirement (the sign can be absorbed into
one input of a nonempty tuple). -/
theorem exists_signed_measurable_witness
    (μ : Measure X) (A : ℕ → X → ℝ) (hA : ∀ n, Measurable (A n))
    (h : ¬ (∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (𝓝 (0 : ℝ)))) :
    ∃ (σ ε : ℝ) (E : Set X), (σ = 1 ∨ σ = -1) ∧ 0 < ε ∧
      MeasurableSet E ∧ 0 < μ E ∧
      ∀ x ∈ E, ∀ l : ℕ, ∃ n : ℕ, l ≤ n ∧ 2 * ε < σ * A n x := by
  obtain ⟨δ, hδ, hp | hm⟩ :=
    exists_positive_tailEvent_of_not_ae_tendsto_zero μ A h
  · refine ⟨1, δ / 2, tailEvent A δ, Or.inl rfl, by positivity,
      measurableSet_tailEvent A hA δ, hp, ?_⟩
    intro x hx l
    obtain ⟨n, hn, hv⟩ := hx l
    refine ⟨n, hn, ?_⟩
    linarith
  · refine ⟨-1, δ / 2, tailEvent (fun n x => -A n x) δ, Or.inr rfl,
      by positivity, measurableSet_tailEvent _ (fun n => (hA n).neg) δ, hm, ?_⟩
    intro x hx l
    obtain ⟨n, hn, hv⟩ := hx l
    refine ⟨n, hn, ?_⟩
    linarith

/-- Specialization to the actual averages from the locked target. -/
theorem exists_signed_realMultipleAverage_witness
    (μ : Measure X) (T : X ≃ᵐ X) {d : ℕ} (a : Fin d → ℤ)
    (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j))
    (h : ¬ (∀ᵐ x ∂μ, Tendsto (fun N => realMultipleAverage T a r N x)
      atTop (𝓝 (0 : ℝ)))) :
    ∃ (σ ε : ℝ) (E : Set X), (σ = 1 ∨ σ = -1) ∧ 0 < ε ∧
      MeasurableSet E ∧ 0 < μ E ∧
      ∀ x ∈ E, ∀ l : ℕ, ∃ n : ℕ, l ≤ n ∧
        2 * ε < σ * realMultipleAverage T a r n x :=
  exists_signed_measurable_witness μ (realMultipleAverage T a r)
    (measurable_realMultipleAverage T a r hr) h

/-- A hit on a prescribed deterministic grid of natural lengths. -/
def hits (A : ℕ → X → ℝ) (grid : Set ℕ) (ε : ℝ)
    (l k : ℕ) (x : X) : Prop :=
  k ∈ grid ∧ l ≤ k ∧ ε < A k x

theorem measurableSet_hits (A : ℕ → X → ℝ)
    (hA : ∀ n, Measurable (A n)) (grid : Set ℕ) (ε : ℝ) (l k : ℕ) :
    MeasurableSet {x | hits A grid ε l k x} := by
  classical
  by_cases hk : k ∈ grid
  · by_cases hl : l ≤ k
    · simpa [hits, hk, hl] using (measurableSet_lt measurable_const (hA k) :
        MeasurableSet {x | ε < A k x})
    · simp [hits, hl]
  · simp [hits, hk]

/-- The first grid hit above the cutoff; outside E use the deterministic
cutoff. Cofinality of grid hits is deliberately an explicit premise. -/
noncomputable def firstHit (A : ℕ → X → ℝ) (grid : Set ℕ) (ε : ℝ)
    (E : Set X) (hE : ∀ x ∈ E, ∀ l : ℕ, ∃ k, hits A grid ε l k x)
    (l : ℕ) (x : X) : ℕ := by
  classical
  exact if hx : x ∈ E then Nat.find (hE x hx l) else l

omit [MeasurableSpace X] in
theorem firstHit_spec (A : ℕ → X → ℝ) (grid : Set ℕ) (ε : ℝ)
    (E : Set X) (hE : ∀ x ∈ E, ∀ l : ℕ, ∃ k, hits A grid ε l k x)
    (l : ℕ) {x : X} (hx : x ∈ E) :
    hits A grid ε l (firstHit A grid ε E hE l x) x := by
  classical
  simpa only [firstHit, dite_eq_left hx] using Nat.find_spec (hE x hx l)

omit [MeasurableSpace X] in
theorem firstHit_min (A : ℕ → X → ℝ) (grid : Set ℕ) (ε : ℝ)
    (E : Set X) (hE : ∀ x ∈ E, ∀ l : ℕ, ∃ k, hits A grid ε l k x)
    (l : ℕ) {x : X} (hx : x ∈ E) {k : ℕ} (hk : hits A grid ε l k x) :
    firstHit A grid ε E hE l x ≤ k := by
  classical
  simpa only [firstHit, dite_eq_left hx] using Nat.find_min' (hE x hx l) hk

omit [MeasurableSpace X] in
theorem firstHit_off (A : ℕ → X → ℝ) (grid : Set ℕ) (ε : ℝ)
    (E : Set X) (hE : ∀ x ∈ E, ∀ l : ℕ, ∃ k, hits A grid ε l k x)
    (l : ℕ) {x : X} (hx : x ∉ E) : firstHit A grid ε E hE l x = l := by
  classical
  simp [firstHit, hx]

/-- Each singleton preimage is an explicit finite Boolean combination of
measurable hit events. The countable codomain then gives measurability. -/
theorem measurable_firstHit (A : ℕ → X → ℝ) (hA : ∀ n, Measurable (A n))
    (grid : Set ℕ) (ε : ℝ) (E : Set X) (hEm : MeasurableSet E)
    (hE : ∀ x ∈ E, ∀ l : ℕ, ∃ k, hits A grid ε l k x) (l : ℕ) :
    Measurable (firstHit A grid ε E hE l) := by
  classical
  let F := firstHit A grid ε E hE l
  let B : ℕ → Set X := fun k => {x | hits A grid ε l k x}
  have hB : ∀ k, MeasurableSet (B k) := measurableSet_hits A hA grid ε l
  have hlevel : ∀ k : ℕ, MeasurableSet {x | F x = k} := by
    intro k
    let C : Set X := ⋂ j : Fin k, (B j.val)ᶜ
    have hC : MeasurableSet C := MeasurableSet.iInter (fun j => (hB j.val).compl)
    have hEq : {x | F x = k} =
        (E ∩ (B k ∩ C)) ∪ (Eᶜ ∩ {x : X | l = k}) := by
      ext x
      by_cases hx : x ∈ E
      · simp only [F, firstHit, Set.mem_ofPred_eq,
          Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hx,
          true_and, not_true_eq_false, false_and, or_false, B, C, Set.mem_iInter, dite_true]
        rw [Nat.find_eq_iff]
        constructor
        · rintro ⟨hk, hearly⟩
          exact ⟨hk, fun j => hearly j.val j.isLt⟩
        · rintro ⟨hk, hearly⟩
          exact ⟨hk, fun n hn => hearly ⟨n, hn⟩⟩
      · simp [F, firstHit, hx]
    rw [hEq]
    have hc : MeasurableSet {x : X | l = k} := by
      by_cases hlk : l = k <;> simp [hlk]
    exact (hEm.inter ((hB k).inter hC)).union (hEm.compl.inter hc)
  intro s _
  change MeasurableSet (F ⁻¹' s)
  have hEq : F ⁻¹' s = ⋃ k : {k : ℕ // k ∈ s}, {x | F x = k.val} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨⟨F x, hx⟩, rfl⟩
    · rintro ⟨k, hk⟩
      rw [hk]
      exact k.property
  rw [hEq]
  exact MeasurableSet.iUnion (fun k => hlevel k.val)

omit [MeasurableSpace X] in
/-- Exact lower bound, including outside the exceptional event. -/
theorem le_firstHit (A : ℕ → X → ℝ) (grid : Set ℕ) (ε : ℝ)
    (E : Set X) (hE : ∀ x ∈ E, ∀ l : ℕ, ∃ k, hits A grid ε l k x)
    (l : ℕ) (x : X) : l ≤ firstHit A grid ε E hE l x := by
  classical
  by_cases hx : x ∈ E
  · exact (firstHit_spec A grid ε E hE l hx).2.1
  · rw [firstHit_off A grid ε E hE l hx]

/-- Grid of integer lengths with finitely many mantissas per dyadic scale.
For H = 2^m this is the manuscript's grid with mantissas q / 2^m in [1,2),
after shifting the scale by m. The omitted endpoint 2 is redundant. -/
def dyadicGrid (H : ℕ) : Set ℕ :=
  {n | ∃ k q : ℕ, H ≤ q ∧ q < 2 * H ∧ n = q * 2 ^ k}

/-- Approximate any sufficiently large integer by a grid point from below.
The relative error is at most 1/H, and the grid point is at least half
of the original length. -/
theorem exists_dyadicGrid_approx (H n : ℕ) (hH : 0 < H) (hn : H ≤ n) :
    ∃ N ∈ dyadicGrid H, N ≤ n ∧ n ≤ 2 * N ∧ H * (n - N) ≤ n := by
  have ht : n / H ≠ 0 := by
    have hh : 1 ≤ n / H := (Nat.le_div_iff_mul_le hH).mpr (by simpa using hn)
    omega
  let k := Nat.log 2 (n / H)
  let p := 2 ^ k
  have hp : 0 < p := by dsimp [p]; positivity
  have hlo : p ≤ n / H := Nat.pow_log_le_self 2 ht
  have hhi : n / H < 2 * p := by
    simpa [p, k, pow_succ, Nat.mul_comm] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (n / H))
  have hlo' : p * H ≤ n := (Nat.le_div_iff_mul_le hH).mp hlo
  have hhi' : n < (2 * p) * H := (Nat.div_lt_iff_lt_mul hH).mp hhi
  let q := n / p
  have hqlo : H ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by
    simpa only [Nat.mul_comm] using hlo')
  have hqhi : q < 2 * H := (Nat.div_lt_iff_lt_mul hp).mpr (by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hhi')
  let N := q * p
  have heq : n = N + n % p := by
    dsimp only [N, q]
    simpa only [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div n p).symm
  have hrem : n % p < p := Nat.mod_lt n hp
  have hNn : N ≤ n := by omega
  have hdiff : n - N < p := by omega
  have hqone : 1 ≤ q := by omega
  have hpN : p ≤ N := by
    dsimp only [N]
    simpa using Nat.mul_le_mul_right p hqone
  have hnN : n ≤ 2 * N := by omega
  have hrel : H * (n - N) ≤ n :=
    (Nat.mul_le_mul_left H (Nat.le_of_lt hdiff)).trans (by
      simpa only [Nat.mul_comm] using hlo')
  exact ⟨N, ⟨k, q, hqlo, hqhi, rfl⟩, hNn, hnN, hrel⟩

/-- A real-valued length comparison with the exact constants in the paper. -/
def HasLengthComparison (A : ℕ → X → ℝ) : Prop :=
  ∀ x m n, 0 < m → m ≤ n →
    |A n x - A m x| ≤ 2 * ((n : ℝ) - (m : ℝ)) / (n : ℝ)

/-- All bounded scalar sequences have the required one-sided length comparison.
This proof uses finite sum splitting, not an ergodic theorem. -/
theorem abs_scalar_average_sub_le (u : ℕ → ℝ) (hu : ∀ j, |u j| ≤ 1)
    (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    |(n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, u j) -
      (m : ℝ)⁻¹ * (∑ j ∈ Finset.range m, u j)| ≤
      2 * ((n : ℝ) - (m : ℝ)) / (n : ℝ) := by
  let S : ℝ := ∑ j ∈ Finset.range m, u j
  let R : ℝ := ∑ j ∈ Finset.range (n - m), u (m + j)
  have hS : |S| ≤ (m : ℝ) := by
    calc
      |S| ≤ ∑ j ∈ Finset.range m, |u j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_le_sum (fun j _ => hu j)
      _ = (m : ℝ) := by simp
  have hR : |R| ≤ (n : ℝ) - (m : ℝ) := by
    calc
      |R| ≤ ∑ j ∈ Finset.range (n - m), |u (m + j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (n - m), (1 : ℝ) :=
        Finset.sum_le_sum (fun j _ => hu (m + j))
      _ = (n : ℝ) - (m : ℝ) := by simp [Nat.cast_sub hmn]
  have hsum : (∑ j ∈ Finset.range n, u j) = S + R := by
    calc
      (∑ j ∈ Finset.range n, u j) =
          ∑ j ∈ Finset.range (m + (n - m)), u j := by
            rw [Nat.add_sub_of_le hmn]
      _ = S + R := Finset.sum_range_add u m (n - m)
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hm.trans_le hmn)
  have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hd : 0 ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.mpr hmn'
  have hcoef : 0 ≤ ((n : ℝ) - (m : ℝ)) / (n : ℝ) := div_nonneg hd hn'.le
  have heq : (n : ℝ)⁻¹ * (S + R) - (m : ℝ)⁻¹ * S =
      R / (n : ℝ) - (((n : ℝ) - (m : ℝ)) / (n : ℝ)) * (S / (m : ℝ)) := by
    field_simp [ne_of_gt hm', ne_of_gt hn']
    ring
  rw [hsum]
  change |(n : ℝ)⁻¹ * (S + R) - (m : ℝ)⁻¹ * S| ≤ _
  rw [heq]
  have hSdiv : |S / (m : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hm']
    exact (div_le_iff₀ hm').mpr (by simpa using hS)
  have hRdiv : |R / (n : ℝ)| ≤ ((n : ℝ) - (m : ℝ)) / (n : ℝ) := by
    rw [abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right hR hn'.le
  calc
    _ ≤ |R / (n : ℝ)| +
        |(((n : ℝ) - (m : ℝ)) / (n : ℝ)) * (S / (m : ℝ))| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le (R / (n : ℝ))
              (-((((n : ℝ) - (m : ℝ)) / (n : ℝ)) * (S / (m : ℝ))))
    _ ≤ ((n : ℝ) - (m : ℝ)) / (n : ℝ) +
        (((n : ℝ) - (m : ℝ)) / (n : ℝ)) * 1 := by
      rw [abs_mul, abs_of_nonneg hcoef]
      exact add_le_add hRdiv (mul_le_mul_of_nonneg_left hSdiv hcoef)
    _ = 2 * ((n : ℝ) - (m : ℝ)) / (n : ℝ) := by ring

/-- In particular, a signed multiple average of everywhere unit-bounded
real inputs satisfies the paper's length comparison. -/
theorem signed_realMultipleAverage_lengthComparison (T : X ≃ᵐ X)
    {d : ℕ} (a : Fin d → ℤ) (r : Fin d → X → ℝ)
    (hr : ∀ j x, ‖r j x‖ ≤ 1) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    HasLengthComparison (fun N x => σ * realMultipleAverage T a r N x) := by
  intro x m n hm hmn
  let u : ℕ → ℝ := fun j => σ * ∏ i : Fin d,
    r i (integerIterate T (a i * (j + 1 : ℕ)) x)
  have hu : ∀ j, |u j| ≤ 1 := by
    intro j
    have hsig : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    dsimp only [u]
    rw [abs_mul, hsig, one_mul]
    simp only [← Real.norm_eq_abs, norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hr _ _)
  have hA (N : ℕ) : σ * realMultipleAverage T a r N x =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, u j := by
    simp only [realMultipleAverage, u, ← Finset.mul_sum]
    ring
  change |σ * realMultipleAverage T a r n x - σ * realMultipleAverage T a r m x| ≤ _
  rw [hA n, hA m]
  exact abs_scalar_average_sub_le u hu m n hm hmn

omit [MeasurableSpace X] in
/-- The finite dyadic grid retains cofinally many positive hits. -/
theorem exists_grid_hits_of_tailEvent (A : ℕ → X → ℝ)
    (hcompare : HasLengthComparison A) (H : ℕ) (hH : 0 < H)
    (ε : ℝ) (hmesh : 2 / (H : ℝ) < ε) (E : Set X)
    (hE : ∀ x ∈ E, ∀ l : ℕ, ∃ n, l ≤ n ∧ 2 * ε < A n x) :
    ∀ x ∈ E, ∀ l : ℕ, ∃ k, hits A (dyadicGrid H) ε l k x := by
  intro x hx l
  obtain ⟨n, hn, hval⟩ := hE x hx (max H (2 * l))
  have hnH : H ≤ n := (le_max_left H (2 * l)).trans hn
  have hnl : 2 * l ≤ n := (le_max_right H (2 * l)).trans hn
  obtain ⟨N, hgrid, hNn, hnN, hrel⟩ := exists_dyadicGrid_approx H n hH hnH
  have hNpos : 0 < N := by omega
  have hlN : l ≤ N := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hNpos.trans_le hNn)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hcast : ((H * (n - N) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrel
  rw [Nat.cast_mul, Nat.cast_sub hNn] at hcast
  have hbnd : 2 * ((n : ℝ) - (N : ℝ)) / (n : ℝ) ≤ 2 / (H : ℝ) := by
    apply (div_le_div_iff₀ hnpos hHpos).mpr
    nlinarith [hcast]
  have hdiff := (abs_le.mp (hcompare x N n hNpos hNn)).2
  exact ⟨N, hgrid, hlN, by linarith⟩

/-- Choose one fixed finite dyadic grid, with H = 2^m, and obtain measurable
selectors for every cutoff. No length is chosen using additional randomness. -/
theorem exists_dyadic_selectors (A : ℕ → X → ℝ) (hA : ∀ n, Measurable (A n))
    (hcompare : HasLengthComparison A) (ε : ℝ) (hε : 0 < ε)
    (E : Set X) (hEm : MeasurableSet E)
    (hE : ∀ x ∈ E, ∀ l : ℕ, ∃ n, l ≤ n ∧ 2 * ε < A n x) :
    ∃ (m : ℕ) (L : ℕ → X → ℕ),
      (∀ l, Measurable (L l)) ∧ (∀ l x, 2 ^ l ≤ L l x) ∧
      (∀ l x, x ∉ E → L l x = 2 ^ l) ∧
      (∀ l x, x ∈ E → L l x ∈ dyadicGrid (2 ^ m) ∧ ε < A (L l x) x) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hpow : m < 2 ^ m := Nat.lt_pow_self (by decide : 1 < (2 : ℕ))
  have hpow' : (m : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hpow
  have hH : 0 < (2 ^ m : ℕ) := by positivity
  have hH' : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hH
  have hmesh : 2 / ((2 ^ m : ℕ) : ℝ) < ε := by
    apply (div_lt_iff₀ hH').mpr
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp (hm.trans hpow')
  have hh := exists_grid_hits_of_tailEvent A hcompare (2 ^ m) hH ε hmesh E hE
  refine ⟨m, fun l => firstHit A (dyadicGrid (2 ^ m)) ε E hh (2 ^ l),
    ?_, ?_, ?_, ?_⟩
  · intro l
    exact measurable_firstHit A hA _ ε E hEm hh _
  · intro l x
    exact le_firstHit A _ ε E hh _ x
  · intro l x hx
    exact firstHit_off A _ ε E hh _ hx
  · intro l x hx
    have h := firstHit_spec A (dyadicGrid (2 ^ m)) ε E hh (2 ^ l) hx
    exact ⟨h.1, h.2.2⟩

/-- The complete initial integer-length witness interface for the genuine
multiple averages, before the suspension phase-weight and selected-law
arguments. This interface alone is not a certificate for the main theorem. -/
theorem exists_signed_realMultipleAverage_dyadic_selectors
    (μ : Measure X) (T : X ≃ᵐ X) {d : ℕ} (a : Fin d → ℤ)
    (r : Fin d → X → ℝ) (hr : ∀ j, Measurable (r j))
    (hb : ∀ j x, ‖r j x‖ ≤ 1)
    (h : ¬ (∀ᵐ x ∂μ, Tendsto (fun N => realMultipleAverage T a r N x)
      atTop (𝓝 (0 : ℝ)))) :
    ∃ (σ ε : ℝ) (E : Set X) (m : ℕ) (L : ℕ → X → ℕ),
      (σ = 1 ∨ σ = -1) ∧ 0 < ε ∧ MeasurableSet E ∧ 0 < μ E ∧
      (∀ l, Measurable (L l)) ∧ (∀ l x, 2 ^ l ≤ L l x) ∧
      (∀ l x, x ∉ E → L l x = 2 ^ l) ∧
      (∀ l x, x ∈ E → L l x ∈ dyadicGrid (2 ^ m) ∧
        ε < σ * realMultipleAverage T a r (L l x) x) := by
  obtain ⟨σ, ε, E, hσ, hε, hEm, hEp, hE⟩ :=
    exists_signed_realMultipleAverage_witness μ T a r hr h
  obtain ⟨m, L, hLm, hLlb, hLoff, hLon⟩ := exists_dyadic_selectors
    (fun N x => σ * realMultipleAverage T a r N x)
    (fun N => measurable_const.mul (measurable_realMultipleAverage T a r hr N))
    (signed_realMultipleAverage_lengthComparison T a r hb σ hσ)
    ε hε E hEm hE
  exact ⟨σ, ε, E, m, L, hσ, hε, hEm, hEp, hLm, hLlb, hLoff, hLon⟩

end LinearPointwiseFull.NonconvergenceWitness

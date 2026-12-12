module

public import LinearPointwiseFull.ConditionalBessel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Bessel estimates against finite-rank families

The first step of the repeated-observation lemma is finite-dimensional
duality. The synthesis inequality gives a bound for every test vector;
summing that bound over an actual orthonormal basis gives the projection
energy bound. This module then connects the Hilbert-space statements to the
actual functions in `ConditionalBessel.SequenceBesselBound`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal

namespace LinearPointwiseFull.RankBessel

section Hilbert

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A synthesis estimate for an actual family of Hilbert-space vectors. -/
def HilbertBesselBound (u : ι → H) (C : ℝ) : Prop :=
  ∀ (s : Finset ι) (c : ι → ℝ),
    ‖∑ n ∈ s, c n • u n‖ ^ 2 ≤ C * ∑ n ∈ s, (c n) ^ 2

/-- The actual subspace spanned by the finitely many test vectors. -/
noncomputable def finiteSpan (s : Finset ι) (F : ι → H) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun n : s => F n)

noncomputable instance finiteSpan_finiteDimensional (s : Finset ι) (F : ι → H) :
    FiniteDimensional ℝ (finiteSpan s F) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem mem_finiteSpan (s : Finset ι) (F : ι → H) {n : ι} (hn : n ∈ s) :
    F n ∈ finiteSpan s F :=
  Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩

/-- Finite Bessel duality for an arbitrary Hilbert-space test vector. -/
theorem HilbertBesselBound.sum_sq_inner_le
    {u : ι → H} {C : ℝ} (hu : HilbertBesselBound u C) (hC : 0 ≤ C)
    (s : Finset ι) (v : H) :
    ∑ n ∈ s, ⟪u n, v⟫_ℝ ^ 2 ≤ C * ‖v‖ ^ 2 := by
  let S : ℝ := ∑ n ∈ s, ⟪u n, v⟫_ℝ ^ 2
  let w : H := ∑ n ∈ s, ⟪u n, v⟫_ℝ • u n
  have hS : 0 ≤ S := Finset.sum_nonneg fun n hn => sq_nonneg _
  have hi : ⟪w, v⟫_ℝ = S := by
    simp only [w, S, sum_inner, real_inner_smul_left, pow_two]
  have hcs : S ^ 2 ≤ ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
    simpa only [hi, real_inner_self_eq_norm_sq, pow_two] using
      real_inner_mul_inner_self_le w v
  have hw : ‖w‖ ^ 2 ≤ C * S := hu s (fun n => ⟪u n, v⟫_ℝ)
  change S ≤ C * ‖v‖ ^ 2
  by_cases hzero : S = 0
  · rw [hzero]
    exact mul_nonneg hC (sq_nonneg ‖v‖)
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    apply le_of_mul_le_mul_right ?_ hpos
    calc
      S * S ≤ ‖w‖ ^ 2 * ‖v‖ ^ 2 := by simpa only [pow_two] using hcs
      _ ≤ (C * S) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hw (sq_nonneg ‖v‖)
      _ = (C * ‖v‖ ^ 2) * S := by ring

/-- Projection energy is at most the Bessel constant times the actual
dimension of the projected subspace. -/
theorem HilbertBesselBound.sum_sq_starProjection_le
    {u : ι → H} {C : ℝ} (hu : HilbertBesselBound u C) (hC : 0 ≤ C)
    (s : Finset ι) (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    ∑ n ∈ s, ‖V.starProjection (u n)‖ ^ 2 ≤ C * Module.finrank ℝ V := by
  classical
  let b := stdOrthonormalBasis ℝ V
  have hnorm (n : ι) : ‖V.starProjection (u n)‖ ^ 2 =
      ∑ j, ⟪u n, (b j : H)⟫_ℝ ^ 2 := by
    change ‖V.orthogonalProjectionOnto (u n)‖ ^ 2 = _
    rw [← b.sum_sq_inner_left]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  simp_rw [hnorm]
  rw [Finset.sum_comm]
  calc
    ∑ j, ∑ n ∈ s, ⟪u n, (b j : H)⟫_ℝ ^ 2 ≤
        ∑ j : Fin (Module.finrank ℝ V), C := by
      apply Finset.sum_le_sum
      intro j hj
      have h := hu.sum_sq_inner_le hC s (b j : H)
      have hb : ‖(b j : H)‖ = 1 := b.norm_eq_one j
      rw [hb, one_pow, mul_one] at h
      exact h
    _ = C * Module.finrank ℝ V := by simp [mul_comm]

/-- The quantitative finite-rank test bound. The testing vectors themselves
belong to the finite-dimensional subspace and have norm at most one. -/
theorem HilbertBesselBound.sq_sum_inner_le_card_mul_finrank
    {u : ι → H} {C : ℝ} (hu : HilbertBesselBound u C) (hC : 0 ≤ C)
    (s : Finset ι) (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (F : ι → H) (hFV : ∀ n ∈ s, F n ∈ V) (hF : ∀ n ∈ s, ‖F n‖ ≤ 1) :
    (∑ n ∈ s, ⟪F n, u n⟫_ℝ) ^ 2 ≤
      (s.card : ℝ) * (C * Module.finrank ℝ V) := by
  have hpoint (n : ι) (hn : n ∈ s) :
      ⟪F n, u n⟫_ℝ ^ 2 ≤ ‖V.starProjection (u n)‖ ^ 2 := by
    have hi : ⟪F n, u n⟫_ℝ = ⟪F n, V.starProjection (u n)⟫_ℝ := by
      rw [← V.inner_starProjection_left_eq_right]
      rw [V.starProjection_eq_self_iff.mpr (hFV n hn)]
    rw [hi]
    have hcs := real_inner_mul_inner_self_le (F n) (V.starProjection (u n))
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
    have hnorm : ‖F n‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (F n), hF n hn]
    calc
      ⟪F n, V.starProjection (u n)⟫_ℝ ^ 2 ≤
          ‖F n‖ ^ 2 * ‖V.starProjection (u n)‖ ^ 2 := by
        simpa only [pow_two] using hcs
      _ ≤ 1 * ‖V.starProjection (u n)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
      _ = _ := one_mul _
  calc
    (∑ n ∈ s, ⟪F n, u n⟫_ℝ) ^ 2 ≤
        (s.card : ℝ) * ∑ n ∈ s, ⟪F n, u n⟫_ℝ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (s.card : ℝ) * ∑ n ∈ s, ‖V.starProjection (u n)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) (Nat.cast_nonneg _)
    _ ≤ (s.card : ℝ) * (C * Module.finrank ℝ V) :=
      mul_le_mul_of_nonneg_left (hu.sum_sq_starProjection_le hC s V) (Nat.cast_nonneg _)

end Hilbert

section FunctionBridge

open ConditionalBessel

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X}

/-- The squared Hilbert norm of the actual L² class is its quadratic
integral; integrability is carried by the supplied `MemLp` proof. -/
theorem norm_toLp_sq {f : X → ℝ} (hf : MemLp f 2 ρ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂ρ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  simpa only [Real.norm_eq_abs, sq_abs] using real_inner_self_eq_norm_sq (f x)

theorem inner_toLp_eq_integral {f g : X → ℝ} (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂ρ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

/-- A function-level Bessel inequality gives the synthesis bound for the
same family represented in the actual Hilbert space `Lp ℝ 2 ρ`. -/
theorem sequenceBesselBound_toLp {F : ℤ → X → ℝ} {C : ℝ}
    (hF : SequenceBesselBound ρ F C) :
    HilbertBesselBound (fun n => (hF.memLp n).toLp (F n)) C := by
  intro s c
  have heq : ((hF s c).1).toLp (finiteCombination F s c) =
      ∑ n ∈ s, c n • (hF.memLp n).toLp (F n) := by
    apply Lp.ext
    have hsum := Lp.coeFn_fun_finsetSum s (fun n => c n • (hF.memLp n).toLp (F n))
    have hterms : ∀ᵐ x ∂ρ, ∀ n : ℤ,
        (c n • (hF.memLp n).toLp (F n) : Lp ℝ 2 ρ) x = c n * F n x := by
      rw [ae_all_iff]
      intro n
      filter_upwards [Lp.coeFn_smul (c n) ((hF.memLp n).toLp (F n)),
        (hF.memLp n).coeFn_toLp] with x hx hy
      simpa only [Pi.smul_apply, smul_eq_mul, hy] using hx
    filter_upwards [((hF s c).1).coeFn_toLp, hsum, hterms] with x hx hsumx htermsx
    rw [hx, hsumx]
    unfold finiteCombination
    apply Finset.sum_congr rfl
    intro n hn
    exact (htermsx n).symm
  rw [← heq, norm_toLp_sq]
  exact (hF s c).2

/-- The dual estimate for every actual square-integrable test function. -/
theorem sequenceBesselBound_sum_sq_integral_mul_le
    {F : ℤ → X → ℝ} {C : ℝ} (hF : SequenceBesselBound ρ F C) (hC : 0 ≤ C)
    {g : X → ℝ} (hg : MemLp g 2 ρ) (s : Finset ℤ) :
    ∑ n ∈ s, (∫ x, F n x * g x ∂ρ) ^ 2 ≤ C * ∫ x, (g x) ^ 2 ∂ρ := by
  have h := (sequenceBesselBound_toLp hF).sum_sq_inner_le hC s (hg.toLp g)
  simp_rw [inner_toLp_eq_integral, norm_toLp_sq] at h
  exact h

/-- This is the finite-rank projection bound used on each conditional fibre
in the one-input case of the repeated-observation lemma. -/
theorem sequenceBesselBound_sum_sq_starProjection_le
    {F : ℤ → X → ℝ} {C : ℝ} (hF : SequenceBesselBound ρ F C) (hC : 0 ≤ C)
    (s : Finset ℤ) (V : Submodule ℝ (Lp ℝ 2 ρ)) [FiniteDimensional ℝ V] :
    ∑ n ∈ s, ‖V.starProjection ((hF.memLp n).toLp (F n))‖ ^ 2 ≤
      C * Module.finrank ℝ V :=
  (sequenceBesselBound_toLp hF).sum_sq_starProjection_le hC s V

/-- The function-level finite-rank testing estimate. The rank is computed
from the actual test functions in the same L² space as the Bessel sequence. -/
theorem sequenceBesselBound_sq_sum_integral_le_rank
    {U : ℤ → X → ℝ} {C : ℝ} (hU : SequenceBesselBound ρ U C) (hC : 0 ≤ C)
    (s : Finset ℤ) (F : ℤ → X → ℝ) (hF : ∀ n, MemLp (F n) 2 ρ)
    (hFbound : ∀ n ∈ s, ‖(hF n).toLp (F n)‖ ≤ 1) :
    (∑ n ∈ s, ∫ x, F n x * U n x ∂ρ) ^ 2 ≤
      (s.card : ℝ) * (C * Module.finrank ℝ
        (finiteSpan s (fun n => (hF n).toLp (F n)))) := by
  have h := (sequenceBesselBound_toLp hU).sq_sum_inner_le_card_mul_finrank hC s
    (finiteSpan s (fun n => (hF n).toLp (F n)))
    (fun n => (hF n).toLp (F n)) (fun n hn => mem_finiteSpan s _ hn) hFbound
  simp_rw [inner_toLp_eq_integral] at h
  exact h

end FunctionBridge

end LinearPointwiseFull.RankBessel

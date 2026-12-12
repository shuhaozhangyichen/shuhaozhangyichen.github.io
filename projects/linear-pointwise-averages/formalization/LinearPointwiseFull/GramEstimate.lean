module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Ring

public section

/-!
# Finite Gram trace estimate

This file proves the finite-dimensional trace comparison used for the Gram
residual. Its assumptions are actual positive-semidefiniteness of complex
matrices, a Loewner upper bound, and a scalar trace bound. It does not assume
the desired trace inequality, any measurable-selection statement, or a
pointwise ergodic theorem.

The underlying matrix index type is any finite type. No claim is made here
about constructing the matrices measurably as parameters vary.
-/

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators

namespace LinearPointwiseFull.GramEstimate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real trace of the product of two positive-semidefinite complex
matrices is nonnegative. The product itself need not be Hermitian. -/
theorem trace_mul_re_nonneg {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (Matrix.trace (A * B)).re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have htrace : 0 ≤ Matrix.trace (A * (star C * C)) := by
    rw [Matrix.trace_mul_cycle']
    simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      (hA.mul_mul_conjTranspose_same C).trace_nonneg
  exact (RCLike.nonneg_iff.mp htrace).1

/-- A positive-semidefinite difference `c I - A` bounds the trace pairing
against every positive-semidefinite `B`. Positivity of `A` is not needed
for this comparison, although the application uses a Gram matrix `A`. -/
theorem trace_mul_re_le_of_posSemidef_sub {A B : Matrix ι ι ℂ} {c : ℝ}
    (hB : B.PosSemidef)
    (hbound : (c • (1 : Matrix ι ι ℂ) - A).PosSemidef) :
    (Matrix.trace (A * B)).re ≤ c * (Matrix.trace B).re := by
  have h := trace_mul_re_nonneg hbound hB
  have hcalc :
      (Matrix.trace ((c • (1 : Matrix ι ι ℂ) - A) * B)).re =
        c * (Matrix.trace B).re - (Matrix.trace (A * B)).re := by
    simp [sub_mul, Matrix.trace_sub, Matrix.trace_smul]
  rw [hcalc] at h
  exact sub_nonneg.mp h

/-- The same comparison expressed using Mathlib's Loewner order. -/
theorem trace_mul_re_le_of_le_smul_one {A B : Matrix ι ι ℂ} {c : ℝ}
    (hB : B.PosSemidef) (hbound : A ≤ c • (1 : Matrix ι ι ℂ)) :
    (Matrix.trace (A * B)).re ≤ c * (Matrix.trace B).re :=
  trace_mul_re_le_of_posSemidef_sub hB (Matrix.le_iff.mp hbound)

omit [DecidableEq ι] in
/-- If each diagonal entry has real part at most one, then the real trace
is at most the number of indices. This supplies the trace bound for a
Gram matrix of vectors of norm at most one. -/
theorem trace_re_le_card_of_diagonal_le_one {B : Matrix ι ι ℂ}
    (hdiag : ∀ i, (B i i).re ≤ 1) :
    (Matrix.trace B).re ≤ (Fintype.card ι : ℝ) := by
  calc
    (Matrix.trace B).re = ∑ i, (B i i).re := by simp [Matrix.trace]
    _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _hi => hdiag i
    _ = (Fintype.card ι : ℝ) := by simp

/-- The normalized Gram residual bound: `A ≤ (m/r) I` and `trace B ≤ m`
imply `trace(A B) / m² ≤ 1/r`. Both normalization parameters are positive. -/
theorem normalized_trace_mul_re_le {A B : Matrix ι ι ℂ} {m r : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hB : B.PosSemidef)
    (hbound : ((m / r) • (1 : Matrix ι ι ℂ) - A).PosSemidef)
    (htrace : (Matrix.trace B).re ≤ m) :
    (Matrix.trace (A * B)).re / m ^ 2 ≤ 1 / r := by
  have hpair := trace_mul_re_le_of_posSemidef_sub hB hbound
  have hscaled : (m / r) * (Matrix.trace B).re ≤ (m / r) * m :=
    mul_le_mul_of_nonneg_left htrace (le_of_lt (div_pos hm hr))
  apply (div_le_iff₀ (sq_pos_of_pos hm)).2
  calc
    (Matrix.trace (A * B)).re ≤ (m / r) * m := hpair.trans hscaled
    _ = (1 / r) * m ^ 2 := by ring

/-- The preceding bound in the inverse-square scalar form used in the
paper. -/
theorem inv_sq_mul_trace_re_le {A B : Matrix ι ι ℂ} {m r : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hB : B.PosSemidef)
    (hbound : ((m / r) • (1 : Matrix ι ι ℂ) - A).PosSemidef)
    (htrace : (Matrix.trace B).re ≤ m) :
    (m ^ 2)⁻¹ * (Matrix.trace (A * B)).re ≤ 1 / r := by
  simpa only [div_eq_mul_inv, mul_comm] using
    normalized_trace_mul_re_le hm hr hB hbound htrace

/-- Natural-number parameters, cast to the real normalization constants. -/
theorem normalized_trace_mul_re_le_nat {A B : Matrix ι ι ℂ} {m r : ℕ}
    (hm : 0 < m) (hr : 0 < r) (hB : B.PosSemidef)
    (hbound : (((m : ℝ) / (r : ℝ)) • (1 : Matrix ι ι ℂ) - A).PosSemidef)
    (htrace : (Matrix.trace B).re ≤ (m : ℝ)) :
    (Matrix.trace (A * B)).re / (m : ℝ) ^ 2 ≤ 1 / (r : ℝ) :=
  normalized_trace_mul_re_le (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hr)
    hB hbound htrace

/-- A directly usable finite Gram-matrix corollary: the diagonal bound
supplies `trace B ≤ m` for `m × m` matrices. -/
theorem finite_gram_residual_bound {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    {A B : Matrix (Fin m) (Fin m) ℂ} (hB : B.PosSemidef)
    (hbound : (((m : ℝ) / (r : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℂ) - A).PosSemidef)
    (hdiag : ∀ i, (B i i).re ≤ 1) :
    (Matrix.trace (A * B)).re / (m : ℝ) ^ 2 ≤ 1 / (r : ℝ) := by
  apply normalized_trace_mul_re_le_nat hm hr hB hbound
  simpa using trace_re_le_card_of_diagonal_le_one hdiag

end LinearPointwiseFull.GramEstimate

#print axioms LinearPointwiseFull.GramEstimate.trace_mul_re_nonneg
#print axioms LinearPointwiseFull.GramEstimate.trace_mul_re_le_of_posSemidef_sub
#print axioms LinearPointwiseFull.GramEstimate.finite_gram_residual_bound

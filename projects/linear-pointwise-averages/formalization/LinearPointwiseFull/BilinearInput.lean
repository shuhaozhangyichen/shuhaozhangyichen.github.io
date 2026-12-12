module

public import LinearPointwiseFull.SignedPowers
public import TwoCommuting.Theorems

public section

/-!
# A proved external input, with signed slopes and the paper's indexing

The external two-commuting theorem is due to Floris van Doorn, Polona Durcik,
Joris Roos, Lenka Slavikova, and Christoph Thiele. Its source is imported at the
fixed commit recorded in `lake-manifest.json`. The wrapper below does not extend
that result beyond two functions and is not the proposed new main theorem.
-/

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

namespace LinearPointwiseFull

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The existing two-commuting theorem supplies the signed two-input theorem
with summation over `1, ..., N`; the slopes may coincide or be zero here. -/
theorem signed_bilinear_convergence (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (a b : ℤ) {f g : X → ℂ}
    (hf : MemLp f ⊤ μ) (hg : MemLp g ⊤ μ) :
    ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto
      (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        f (integerIterate T (a * (n + 1 : ℕ)) x) *
          g (integerIterate T (b * (n + 1 : ℕ)) x)) atTop (𝓝 L) := by
  have hpa := measurePreserving_integerIterate T hT a
  have hpb := measurePreserving_integerIterate T hT b
  have hf' := hf.comp_measurePreserving hpa
  have hg' := hg.comp_measurePreserving hpb
  have h := pointwise_convergence_two_commuting hpa hpb
    (integerIterate_commute T a b) (by simp : (1 : ℝ≥0∞) ≤ ⊤)
    (by simp : (1 : ℝ≥0∞) ≤ ⊤) (by simp) hf' hg'
  have ha (n : ℕ) : a + a * (n : ℤ) = a * (n + 1 : ℕ) := by
    simp [mul_add, add_comm]
  have hb (n : ℕ) : b + b * (n : ℤ) = b * (n + 1 : ℕ) := by
    simp [mul_add, add_comm]
  simpa only [Function.comp_apply, iterate_integerIterate,
    ← integerIterate_add, ha, hb] using h

/-- The single-input convergence needed for bounded orbit averages follows by
using the constant function in the second slot. This statement identifies no
conditional-expectation limit. -/
theorem signed_single_convergence (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (a : ℤ) {f : X → ℂ}
    (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto
      (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        f (integerIterate T (a * (n + 1 : ℕ)) x)) atTop (𝓝 L) := by
  simpa only [mul_one] using
    signed_bilinear_convergence T hT a 0 hf (memLp_top_const (1 : ℂ))

end LinearPointwiseFull

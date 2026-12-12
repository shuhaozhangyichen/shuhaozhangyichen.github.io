module

public import LinearPointwiseFull.TimeShiftAveraging

/-! Removing the fixed shared-observation length only after the main limit. -/

@[expose] public section

open Filter
open scoped Topology

namespace LinearPointwiseFull.RepeatedObservation

/-- An explicit two-stage epsilon argument. The error is allowed to depend
on the auxiliary length, which is fixed before taking the main limit. -/
theorem tendsto_zero_of_quadratic_errors
    (A C : ℕ → ℝ) (E : ℕ → ℕ → ℝ)
    (hC : Tendsto C atTop (𝓝 0))
    (hE : ∀ H, 0 < H → Tendsto (E H) atTop (𝓝 0))
    (hbound : ∀ H, 0 < H → ∀ᶠ m in atTop, (A m) ^ 2 ≤ C H + E H m) :
    Tendsto A atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  have hsmallC : ∀ᶠ H in atTop, C H < ε ^ 2 / 2 :=
    (tendsto_order.mp hC).2 _ hε2
  obtain ⟨H, hH, hCH⟩ := ((eventually_ge_atTop (1 : ℕ)).and hsmallC).exists
  have hHpos : 0 < H := hH
  have hsmallE : ∀ᶠ m in atTop, E H m < ε ^ 2 / 2 :=
    (tendsto_order.mp (hE H hHpos)).2 _ hε2
  filter_upwards [hbound H hHpos, hsmallE] with m hm hmE
  have hsq : (A m) ^ 2 < ε ^ 2 := by linarith
  rw [Real.dist_eq, sub_zero]
  nlinarith [sq_abs (A m), abs_nonneg (A m)]

end LinearPointwiseFull.RepeatedObservation

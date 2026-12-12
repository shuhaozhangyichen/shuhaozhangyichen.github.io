module

public import LinearPointwiseFull.KernelObservationDynamics

/-! Integral, nonzero reparameterized slopes for the rank differencing. -/

@[expose] public section

open scoped BigOperators

namespace LinearPointwiseFull.RepeatedObservation

theorem exists_differencing_parameters {J : Type*} [Fintype J]
    (b₀ : ℤ) (b : J → ℤ) (hb : ∀ j, b j ≠ 0) (hdistinct : ∀ j, b j ≠ b₀) :
    ∃ q : ℕ, 0 < q ∧ ∃ c : J → ℤ,
      (∀ j, b j * c j = (q : ℤ) * (b j - b₀)) ∧ (∀ j, c j ≠ 0) := by
  classical
  let q := (∏ j, b j).natAbs
  have hprod : (∏ j, b j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j hj => hb j)
  have hq : 0 < q := Int.natAbs_pos.mpr hprod
  have hdvd (j : J) : b j ∣ (q : ℤ) := Int.dvd_natAbs.mpr
    (Finset.dvd_prod_of_mem b (Finset.mem_univ j))
  choose d hd using hdvd
  refine ⟨q, hq, fun j => d j * (b j - b₀), ?_, ?_⟩
  · intro j
    rw [← mul_assoc, ← hd j]
  · intro j
    apply mul_ne_zero _ (sub_ne_zero.mpr (hdistinct j))
    intro hj
    have hz : (q : ℤ) = 0 := by rw [hd j, hj, mul_zero]
    have hp : (0 : ℤ) < q := by exact_mod_cast hq
    omega

end LinearPointwiseFull.RepeatedObservation

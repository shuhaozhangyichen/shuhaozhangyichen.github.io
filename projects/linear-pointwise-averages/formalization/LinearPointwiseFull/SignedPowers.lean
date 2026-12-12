module

public import LinearPointwiseFull.MainStatement
public import Mathlib.Algebra.Group.End

public section

/-! The signed iterates in the target are exactly the integer powers in the
permutation group. These equalities connect the explicit definition to existing
pointwise theorems for commuting maps. -/

namespace LinearPointwiseFull

variable {X : Type*} [MeasurableSpace X]

theorem integerIterate_eq_zpow (T : X ≃ᵐ X) (a : ℤ) :
    integerIterate T a = ((T.toEquiv : Equiv.Perm X) ^ a : Equiv.Perm X) := by
  cases a <;> rfl

theorem integerIterate_add (T : X ≃ᵐ X) (a b : ℤ) (x : X) :
    integerIterate T (a + b) x = integerIterate T a (integerIterate T b x) := by
  simp only [integerIterate_eq_zpow, zpow_add, Equiv.Perm.mul_apply]

theorem integerIterate_commute (T : X ≃ᵐ X) (a b : ℤ) :
    integerIterate T a ∘ integerIterate T b =
      integerIterate T b ∘ integerIterate T a := by
  funext x
  simp only [Function.comp_apply, integerIterate_eq_zpow]
  exact Equiv.Perm.zpow_apply_comm T.toEquiv a b

theorem iterate_integerIterate (T : X ≃ᵐ X) (a : ℤ) (n : ℕ) :
    (integerIterate T a)^[n] = integerIterate T (a * (n : ℤ)) := by
  have h : ((T.toEquiv : Equiv.Perm X) ^ a) ^ n =
      (T.toEquiv : Equiv.Perm X) ^ (a * (n : ℤ)) := by
    rw [← zpow_natCast, ← zpow_mul]
  simpa only [integerIterate_eq_zpow, Equiv.Perm.coe_pow] using
    congrArg (fun e : Equiv.Perm X => (e : X → X)) h

end LinearPointwiseFull

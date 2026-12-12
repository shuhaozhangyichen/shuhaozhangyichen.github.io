module

public import LinearPointwiseFull.ConditionalRankAlgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Conditional rank after polynomial clipping and a common mask

Words in a finite basis and the constant one span all powers of degree at
most D. Padding by the constant one gives at most (r+1)^D words. The same
mask multiplies every word through one linear map, so its multiplication
does not increase dimension. The fibre application uses actual a.e. germs.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal BigOperators
open LinearPointwiseFull.ConditionalRankAlgebra

namespace LinearPointwiseFull.PolynomialRank

section Words

variable {A : Type*} [CommRing A] [Module ℝ A]
variable (hsmul : ∀ (c : ℝ) (u v : A), (c • u) * v = c • (u * v))
variable {r : ℕ} (b : Fin r → A)

def letter : Option (Fin r) → A
  | none => 1
  | some i => b i

def wordProduct (d : ℕ) (w : Fin d → Option (Fin r)) : A :=
  ∏ k, letter b (w k)

noncomputable def wordSpan (d : ℕ) : Submodule ℝ A :=
  Submodule.span ℝ (Set.range (wordProduct b d))

instance wordSpan_finiteDimensional (d : ℕ) : FiniteDimensional ℝ (wordSpan b d) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem wordProduct_cons (d : ℕ) (w : Fin d → Option (Fin r)) (i : Option (Fin r)) :
    wordProduct b (d + 1) (Fin.cons i w) = letter b i * wordProduct b d w := by
  simp only [wordProduct, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem one_mem_wordSpan (d : ℕ) : (1 : A) ∈ wordSpan b d := by
  apply Submodule.subset_span
  refine ⟨fun _ => none, ?_⟩
  simp only [wordProduct, letter, Finset.prod_const_one]

theorem wordSpan_le_succ (d : ℕ) : wordSpan b d ≤ wordSpan b (d + 1) := by
  apply Submodule.span_le.mpr
  rintro v ⟨w, rfl⟩
  apply Submodule.subset_span
  refine ⟨Fin.cons none w, ?_⟩
  simp only [wordProduct_cons, letter, one_mul]

theorem wordSpan_mono : Monotone (wordSpan b) :=
  monotone_nat_of_le_succ (wordSpan_le_succ b)

include hsmul

theorem mul_smul_eq (c : ℝ) (u v : A) : u * (c • v) = c • (u * v) := by
  rw [mul_comm u (c • v), hsmul, mul_comm v u]

theorem mul_mem_wordSpan_succ {v w : A} (d : ℕ)
    (hv : v ∈ Submodule.span ℝ (Set.range b)) (hw : w ∈ wordSpan b d) :
    v * w ∈ wordSpan b (d + 1) := by
  refine Submodule.span_induction₂
    (p := fun v w _ _ => v * w ∈ wordSpan b (d + 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hv hw
  · rintro v w ⟨i, rfl⟩ ⟨t, rfl⟩
    apply Submodule.subset_span
    refine ⟨Fin.cons (some i) t, ?_⟩
    simp only [wordProduct_cons, letter]
  · intro w hw
    simpa only [zero_mul] using (wordSpan b (d + 1)).zero_mem
  · intro v hv
    simpa only [mul_zero] using (wordSpan b (d + 1)).zero_mem
  · intro u v w hu hv hw huw hvw
    rw [add_mul]
    exact (wordSpan b (d + 1)).add_mem huw hvw
  · intro u v w hu hv hw huv huw
    rw [mul_add]
    exact (wordSpan b (d + 1)).add_mem huv huw
  · intro c u v hu hv huv
    rw [hsmul]
    exact (wordSpan b (d + 1)).smul_mem c huv
  · intro c u v hu hv huv
    rw [mul_smul_eq hsmul]
    exact (wordSpan b (d + 1)).smul_mem c huv

theorem pow_mem_wordSpan {v : A} (hv : v ∈ Submodule.span ℝ (Set.range b)) (d : ℕ) :
    v ^ d ∈ wordSpan b d := by
  induction d with
  | zero => simpa only [pow_zero] using one_mem_wordSpan b 0
  | succ d hd =>
    rw [pow_succ']
    exact mul_mem_wordSpan_succ hsmul b d hv hd

theorem powerSum_mem_wordSpan {v : A} (hv : v ∈ Submodule.span ℝ (Set.range b))
    (D : ℕ) (a : ℕ → ℝ) :
    (∑ k ∈ Finset.range (D + 1), a k • v ^ k) ∈ wordSpan b D := by
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  exact wordSpan_mono b (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    (pow_mem_wordSpan hsmul b hv k)

omit hsmul in
theorem finrank_wordSpan_le (D : ℕ) :
    Module.finrank ℝ (wordSpan b D) ≤ (r + 1) ^ D := by
  have h := finrank_range_le_card (R := ℝ) (wordProduct b D)
  change Module.finrank ℝ (wordSpan b D) ≤ Fintype.card (Fin D → Option (Fin r)) at h
  simpa only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin] using h

/-- Multiplication by a fixed element is a genuine linear map. -/
def maskLinear (mask : A) : A →ₗ[ℝ] A where
  toFun v := mask * v
  map_add' u v := mul_add _ _ _
  map_smul' c v := mul_smul_eq hsmul c mask v

/-- The polynomial may vary with the finite family index; only the common
degree and the common multiplicative mask matter for this rank bound. -/
theorem finrank_masked_powerSums_le {I : Type*} [Fintype I]
    (V : Submodule ℝ A) [FiniteDimensional ℝ V]
    (v : I → A) (hv : ∀ i, v i ∈ V) (a : I → ℕ → ℝ) (D : ℕ) (mask : A) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
      mask * ∑ k ∈ Finset.range (D + 1), a i k • v i ^ k)) ≤
        (Module.finrank ℝ V + 1) ^ D := by
  let basis := Module.finBasis ℝ V
  let b : Fin (Module.finrank ℝ V) → A := fun i => basis i
  have hspan : Submodule.span ℝ (Set.range b) = V := by
    have h := congrArg (Submodule.map V.subtype) basis.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, V.range_subtype] at h
    exact h
  have hmem (i : I) : (∑ k ∈ Finset.range (D + 1), a i k • v i ^ k) ∈ wordSpan b D :=
    powerSum_mem_wordSpan hsmul b (by rw [hspan]; exact hv i) D (a i)
  let M := maskLinear hsmul mask
  have hle : Submodule.span ℝ (Set.range fun i =>
      mask * ∑ k ∈ Finset.range (D + 1), a i k • v i ^ k) ≤ (wordSpan b D).map M := by
    apply Submodule.span_le.mpr
    rintro w ⟨i, rfl⟩
    exact ⟨_, hmem i, rfl⟩
  calc
    _ ≤ Module.finrank ℝ ((wordSpan b D).map M) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ (wordSpan b D) := Submodule.finrank_map_le M _
    _ ≤ _ := finrank_wordSpan_le b D

end Words


section ActualFunctions

variable {X : Type*} [MeasurableSpace X] (ρ : Measure X)

/-- Polynomial evaluation commutes with the actual passage to a.e. germs,
expressed as the finite scalar power sum used in the dimension proof. -/
theorem germ_polynomial_eq_powerSum (f : X → ℝ) (p : Polynomial ℝ) (D : ℕ)
    (hD : p.natDegree ≤ D) :
    ((fun x => p.eval (f x)) : Germ (ae ρ) ℝ) =
      ∑ k ∈ Finset.range (D + 1), p.coeff k • (f : Germ (ae ρ) ℝ) ^ k := by
  have hfun : (fun x => p.eval (f x)) =
      ∑ k ∈ Finset.range (D + 1), p.coeff k • f ^ k := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD) (f x)
  rw [hfun]
  change (Germ.coeAddHom (ae ρ)) (∑ k ∈ Finset.range (D + 1), p.coeff k • f ^ k) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change ((p.coeff k • f ^ k : X → ℝ) : Germ (ae ρ) ℝ) = _
  rw [Germ.coe_smul, Germ.coe_pow]

/-- The finite dimensional polynomial estimate for actual functions modulo
a.e. equality. No integrability of the auxiliary spanning words is required. -/
theorem finrank_masked_polynomial_germs_le {I : Type*} [Fintype I]
    (F : I → X → ℝ) (p : I → Polynomial ℝ) (D : ℕ)
    (hD : ∀ i, (p i).natDegree ≤ D) (mask : X → ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
      ((fun x => mask x * (p i).eval (F i x)) : Germ (ae ρ) ℝ))) ≤
      (Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun i => (F i : Germ (ae ρ) ℝ))) + 1) ^ D := by
  let V := Submodule.span ℝ (Set.range fun i => (F i : Germ (ae ρ) ℝ))
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have h := finrank_masked_powerSums_le (germ_smul_mul ρ) V
    (fun i => (F i : Germ (ae ρ) ℝ)) (fun i => Submodule.subset_span ⟨i, rfl⟩)
    (fun i k => (p i).coeff k) D (mask : Germ (ae ρ) ℝ)
  have heq (i : I) : (mask : Germ (ae ρ) ℝ) *
      (∑ k ∈ Finset.range (D + 1), (p i).coeff k • (F i : Germ (ae ρ) ℝ) ^ k) =
      ((fun x => mask x * (p i).eval (F i x)) : Germ (ae ρ) ℝ) := by
    rw [← germ_polynomial_eq_powerSum ρ (F i) (p i) D (hD i)]
    rfl
  have heqfun := funext heq
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : I =>
    (mask : Germ (ae ρ) ℝ) * (∑ k ∈ Finset.range (D + 1),
      (p i).coeff k • (F i : Germ (ae ρ) ℝ) ^ k)))) ≤ (Module.finrank ℝ V + 1) ^ D at h
  rw [heqfun] at h
  exact h

/-- The bound is the dimension of the actual output L² span whenever the
masked polynomial outputs belong to L². That hypothesis follows from the
cutoff estimates in the projection application. -/
theorem finrank_masked_polynomial_toLp_le {I : Type*} [Fintype I]
    (F : I → X → ℝ) (hF : ∀ i, MemLp (F i) 2 ρ)
    (p : I → Polynomial ℝ) (D : ℕ) (hD : ∀ i, (p i).natDegree ≤ D)
    (mask : X → ℝ)
    (hout : ∀ i, MemLp (fun x => mask x * (p i).eval (F i x)) 2 ρ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
      (hout i).toLp (fun x => mask x * (p i).eval (F i x)))) ≤
      (Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun i => (hF i).toLp (F i))) + 1) ^ D := by
  rw [finrank_span_toLp_eq_germ ρ _ hout, finrank_span_toLp_eq_germ ρ F hF]
  exact finrank_masked_polynomial_germs_le ρ F p D hD mask

/-- A rank budget `r` gives the manuscript's `(r+1)^(D+1)` bound, uniformly
for all common masks and all polynomials of degree at most D. -/
theorem finrank_masked_polynomial_toLp_le_budget {I : Type*} [Fintype I]
    (F : I → X → ℝ) (hF : ∀ i, MemLp (F i) 2 ρ)
    (p : I → Polynomial ℝ) (D : ℕ) (hD : ∀ i, (p i).natDegree ≤ D)
    (mask : X → ℝ)
    (hout : ∀ i, MemLp (fun x => mask x * (p i).eval (F i x)) 2 ρ)
    (r : ℕ)
    (hr : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (hF i).toLp (F i))) ≤ r) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
      (hout i).toLp (fun x => mask x * (p i).eval (F i x)))) ≤ (r + 1) ^ (D + 1) := by
  calc
    _ ≤ (Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun i => (hF i).toLp (F i))) + 1) ^ D :=
      finrank_masked_polynomial_toLp_le ρ F hF p D hD mask hout
    _ ≤ (r + 1) ^ D := Nat.pow_le_pow_left (Nat.add_le_add_right hr 1) D
    _ ≤ (r + 1) ^ (D + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)

end ActualFunctions

end LinearPointwiseFull.PolynomialRank

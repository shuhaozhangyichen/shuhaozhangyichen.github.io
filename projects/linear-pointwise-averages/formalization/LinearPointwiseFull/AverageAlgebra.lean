module

public import LinearPointwiseFull.MainStatement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Group.Arithmetic

@[expose] public section

/-!
# Merging repeated slopes and extracting zero slopes

All identities concern the manuscript's actual `multipleAverage`, including
its `1,...,N` indexing and its value at length zero. Grouping never changes the
underlying measure space or the transformation. The convergence transfers use
the genuine almost-everywhere quantifier.
-/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace LinearPointwiseFull

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Multiply all inputs assigned to the same slot by a finite grouping map. -/
noncomputable def groupedInputs {d m : ℕ} (ρ : Fin d → Fin m)
    (f : Fin d → X → ℂ) (k : Fin m) (x : X) : ℂ :=
  ∏ j ∈ Finset.univ.filter (fun j => ρ j = k), f j x

theorem measurable_groupedInputs {d m : ℕ} (ρ : Fin d → Fin m)
    (f : Fin d → X → ℂ) (hf : ∀ j, Measurable (f j)) (k : Fin m) :
    Measurable (groupedInputs ρ f k) := by
  exact Finset.measurable_fun_prod _ (fun j _ => hf j)

theorem memLp_groupedInputs {d m : ℕ} (ρ : Fin d → Fin m)
    (f : Fin d → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ) (k : Fin m) :
    MemLp (groupedInputs ρ f k) ⊤ μ := by
  change MemLp (fun x => ∏ j ∈ Finset.univ.filter (fun j => ρ j = k), f j x) ⊤ μ
  simpa using
    (MemLp.fun_prod (p := fun _ : Fin d => (⊤ : ENNReal))
      (s := Finset.univ.filter (fun j => ρ j = k)) (fun j _ => hf j))

/-- Grouping identical slopes preserves every finite average exactly. -/
theorem multipleAverage_groupedInputs (T : X ≃ᵐ X) {d m : ℕ}
    (ρ : Fin d → Fin m) (b : Fin m → ℤ) (f : Fin d → X → ℂ)
    (N : ℕ) (x : X) :
    multipleAverage T (fun j => b (ρ j)) f N x =
      multipleAverage T b (groupedInputs ρ f) N x := by
  unfold multipleAverage
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  calc
    (∏ j : Fin d, f j (integerIterate T (b (ρ j) * (n + 1 : ℕ)) x)) =
        ∏ k : Fin m, ∏ j ∈ Finset.univ.filter (fun j => ρ j = k),
          f j (integerIterate T (b (ρ j) * (n + 1 : ℕ)) x) :=
      (Finset.prod_fiberwise Finset.univ ρ _).symm
    _ = ∏ k : Fin m, groupedInputs ρ f k
        (integerIterate T (b k * (n + 1 : ℕ)) x) := by
      apply Finset.prod_congr rfl
      intro k hk
      unfold groupedInputs
      apply Finset.prod_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]

theorem multipleAverage_groupedInputs_of_factorization (T : X ≃ᵐ X)
    {d m : ℕ} (a : Fin d → ℤ) (ρ : Fin d → Fin m) (b : Fin m → ℤ)
    (ha : ∀ j, a j = b (ρ j)) (f : Fin d → X → ℂ) (N : ℕ) (x : X) :
    multipleAverage T a f N x = multipleAverage T b (groupedInputs ρ f) N x := by
  have heq : a = fun j => b (ρ j) := funext ha
  rw [heq]
  exact multipleAverage_groupedInputs T ρ b f N x

theorem convergesAE_groupedInputs_iff (T : X ≃ᵐ X) {d m : ℕ}
    (a : Fin d → ℤ) (ρ : Fin d → Fin m) (b : Fin m → ℤ)
    (ha : ∀ j, a j = b (ρ j)) (f : Fin d → X → ℂ) :
    ConvergesAE μ T a f ↔ ConvergesAE μ T b (groupedInputs ρ f) := by
  simp only [ConvergesAE, multipleAverage_groupedInputs_of_factorization T a ρ b ha f]

/-- Every finite tuple of slopes factors through an injectively indexed tuple
with exactly the same range. The new size is at most the original size. -/
theorem exists_distinct_slopes_grouping {d : ℕ} (a : Fin d → ℤ) :
    ∃ (m : ℕ) (b : Fin m → ℤ) (ρ : Fin d → Fin m),
      m ≤ d ∧ Function.Injective b ∧ (∀ j, a j = b (ρ j)) ∧
      (∀ k, ∃ j, a j = b k) := by
  classical
  let s : Finset ℤ := Finset.univ.image a
  let e : s ≃ Fin s.card := s.equivFin
  let b : Fin s.card → ℤ := fun k => (e.symm k).val
  let ρ : Fin d → Fin s.card := fun j => e ⟨a j, by simp [s]⟩
  refine ⟨s.card, b, ρ, ?_, ?_, ?_, ?_⟩
  · simpa [s] using (Finset.card_image_le (f := a) (s := Finset.univ))
  · exact Subtype.val_injective.comp e.symm.injective
  · intro j
    simp [b, ρ]
  · intro k
    have hk : b k ∈ s := (e.symm k).property
    obtain ⟨j, hj, haj⟩ := Finset.mem_image.mp hk
    exact ⟨j, haj⟩

/-- The time-independent contribution of the slots whose slope is zero. -/
noncomputable def zeroSlopeFactor {d : ℕ} (a : Fin d → ℤ)
    (f : Fin d → X → ℂ) (x : X) : ℂ :=
  ∏ j : {j : Fin d // a j = 0}, f j.val x

theorem measurable_zeroSlopeFactor {d : ℕ} (a : Fin d → ℤ)
    (f : Fin d → X → ℂ) (hf : ∀ j, Measurable (f j)) :
    Measurable (zeroSlopeFactor a f) := by
  exact Finset.measurable_fun_prod _ (fun j _ => hf j.val)

theorem memLp_zeroSlopeFactor {d : ℕ} (a : Fin d → ℤ)
    (f : Fin d → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ) :
    MemLp (zeroSlopeFactor a f) ⊤ μ := by
  change MemLp (fun x => ∏ j : {j : Fin d // a j = 0}, f j.val x) ⊤ μ
  simpa using
    (MemLp.fun_prod (p := fun _ : {j : Fin d // a j = 0} => (⊤ : ENNReal))
      (s := Finset.univ) (fun j _ => hf j.val))

/-- Reindex the nonzero slots by any finite equivalence and factor the zero
slots out of every average. This also holds at `N = 0`. -/
theorem multipleAverage_remove_zero_slopes (T : X ≃ᵐ X) {d m : ℕ}
    (a : Fin d → ℤ) (f : Fin d → X → ℂ)
    (e : Fin m ≃ {j : Fin d // a j ≠ 0}) (N : ℕ) (x : X) :
    multipleAverage T a f N x = zeroSlopeFactor a f x *
      multipleAverage T (fun k => a (e k).val) (fun k => f (e k).val) N x := by
  classical
  have hprod (n : ℕ) :
      (∏ j : Fin d, f j (integerIterate T (a j * (n + 1 : ℕ)) x)) =
      zeroSlopeFactor a f x *
        ∏ k : Fin m, f (e k).val (integerIterate T (a (e k).val * (n + 1 : ℕ)) x) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : Fin d => a j = 0)]
    have hzero :
        (∏ j : {j : Fin d // a j = 0},
          f j.val (integerIterate T (a j.val * (n + 1 : ℕ)) x)) =
        zeroSlopeFactor a f x := by
      unfold zeroSlopeFactor
      apply Finset.prod_congr rfl
      intro j hj
      simp only [j.property, zero_mul, integerIterate_zero]
    rw [hzero]
    congr 1
    exact (e.prod_comp (fun j => f j.val
      (integerIterate T (a j.val * (n + 1 : ℕ)) x))).symm
  unfold multipleAverage
  simp_rw [hprod]
  rw [← Finset.mul_sum]
  ac_rfl

/-- Multiplication by the finite complex zero-slope factor preserves
pointwise convergence on the same conull set. -/
theorem convergesAE_of_remove_zero_slopes (T : X ≃ᵐ X) {d m : ℕ}
    (a : Fin d → ℤ) (f : Fin d → X → ℂ)
    (e : Fin m ≃ {j : Fin d // a j ≠ 0})
    (h : ConvergesAE μ T (fun k => a (e k).val) (fun k => f (e k).val)) :
    ConvergesAE μ T a f := by
  filter_upwards [h] with x hx
  obtain ⟨L, hL⟩ := hx
  refine ⟨zeroSlopeFactor a f x * L, ?_⟩
  simpa only [multipleAverage_remove_zero_slopes T a f e] using
    (tendsto_const_nhds.mul hL)

/-- The empty product gives limit one; the special length-zero convention
does not affect the limit. -/
theorem tendsto_multipleAverage_empty (T : X ≃ᵐ X)
    (a : Fin 0 → ℤ) (f : Fin 0 → X → ℂ) (x : X) :
    Tendsto (fun N : ℕ => multipleAverage T a f N x) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  simp [multipleAverage, hNc]

theorem convergesAE_empty (T : X ≃ᵐ X)
    (a : Fin 0 → ℤ) (f : Fin 0 → X → ℂ) : ConvergesAE μ T a f :=
  Filter.Eventually.of_forall fun x => ⟨1, tendsto_multipleAverage_empty T a f x⟩

/-- Every tuple of integer slopes reduces to distinct nonzero slopes, with
an explicit zero-slope factor and `L∞` grouped inputs on the same space. -/
theorem exists_reduced_slopes (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (f : Fin d → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ) :
    ∃ (m : ℕ) (b : Fin m → ℤ) (g : Fin m → X → ℂ),
      Function.Injective b ∧ (∀ k, b k ≠ 0) ∧ (∀ k, MemLp (g k) ⊤ μ) ∧
      (∀ N x, multipleAverage T a f N x =
        zeroSlopeFactor a f x * multipleAverage T b g N x) := by
  classical
  let S := {j : Fin d // a j ≠ 0}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let a₀ : Fin (Fintype.card S) → ℤ := fun k => a (e k).val
  let f₀ : Fin (Fintype.card S) → X → ℂ := fun k => f (e k).val
  have hnonzero : ∀ k, a₀ k ≠ 0 := fun k => (e k).property
  obtain ⟨m, b, ρ, hm, hbinj, hfactor, hrange⟩ := exists_distinct_slopes_grouping a₀
  refine ⟨m, b, groupedInputs ρ f₀, hbinj, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨j, hj⟩ := hrange k
    rw [← hj]
    exact hnonzero j
  · intro k
    exact memLp_groupedInputs ρ f₀ (fun j => hf (e j).val) k
  · intro N x
    calc
      multipleAverage T a f N x =
          zeroSlopeFactor a f x * multipleAverage T a₀ f₀ N x :=
        multipleAverage_remove_zero_slopes T a f e N x
      _ = zeroSlopeFactor a f x * multipleAverage T b (groupedInputs ρ f₀) N x := by
        rw [multipleAverage_groupedInputs_of_factorization T a₀ ρ b hfactor f₀ N x]

/-- The arbitrary-slope convergence problem reduces to positive-order tuples
of distinct nonzero signed slopes. The order-zero case is proved here, not
assumed in the convergence premise. -/
theorem convergesAE_of_distinct_nonzero_slopes (T : X ≃ᵐ X)
    (hcore : ∀ (m : ℕ) (b : Fin m → ℤ) (g : Fin m → X → ℂ),
      0 < m → Function.Injective b → (∀ k, b k ≠ 0) →
      (∀ k, MemLp (g k) ⊤ μ) → ConvergesAE μ T b g)
    {d : ℕ} (a : Fin d → ℤ) (f : Fin d → X → ℂ)
    (hf : ∀ j, MemLp (f j) ⊤ μ) : ConvergesAE μ T a f := by
  obtain ⟨m, b, g, hbinj, hnonzero, hg, havg⟩ := exists_reduced_slopes T a f hf
  have hconv : ConvergesAE μ T b g := by
    cases m with
    | zero => exact convergesAE_empty T b g
    | succ m => exact hcore (m + 1) b g (Nat.succ_pos m) hbinj hnonzero hg
  filter_upwards [hconv] with x hx
  obtain ⟨L, hL⟩ := hx
  refine ⟨zeroSlopeFactor a f x * L, ?_⟩
  simpa only [havg] using (tendsto_const_nhds.mul hL)

end LinearPointwiseFull

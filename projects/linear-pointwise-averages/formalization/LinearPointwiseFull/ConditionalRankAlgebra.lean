module

public import LinearPointwiseFull.ConditionalRankTest
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Module.Submodule.Bilinear

/-!
# Rank arithmetic for the repeated-observation induction

Products are handled in the space of actual almost-everywhere germs, where
multiplication is bilinear. The inclusion of L² into that space is injective,
so all dimensions are still the dimensions of the actual conditional L²
spans; no boundedness of a chosen orthonormal basis is assumed.
-/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators ENNReal TensorProduct
open LinearPointwiseFull.RankBessel

namespace LinearPointwiseFull.ConditionalRankAlgebra

section Bilinear

variable {I M N P : Type*} [Fintype I]
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [AddCommGroup P] [Module ℝ P]

/-- The span of paired bilinear images has dimension at most the product
of the dimensions of the two input spans. -/
theorem finrank_span_bilinear_le (B : M →ₗ[ℝ] N →ₗ[ℝ] P) (f : I → M) (g : I → N) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => B (f i) (g i))) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range f)) *
        Module.finrank ℝ (Submodule.span ℝ (Set.range g)) := by
  let V := Submodule.span ℝ (Set.range f)
  let W := Submodule.span ℝ (Set.range g)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let B' : V →ₗ[ℝ] W →ₗ[ℝ] P := (B.compl₂ W.subtype).comp V.subtype
  let A : V ⊗[ℝ] W →ₗ[ℝ] P := TensorProduct.lift B'
  have hspan : Submodule.span ℝ (Set.range fun i => B (f i) (g i)) ≤ A.range := by
    apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    refine ⟨(⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩ : V) ⊗ₜ[ℝ]
      (⟨g i, Submodule.subset_span ⟨i, rfl⟩⟩ : W), ?_⟩
    rfl
  calc
    _ ≤ Module.finrank ℝ A.range := Submodule.finrank_mono hspan
    _ ≤ Module.finrank ℝ (V ⊗[ℝ] W) := A.finrank_range_le
    _ = Module.finrank ℝ V * Module.finrank ℝ W := Module.finrank_tensorProduct

end Bilinear

section Germs

variable {X : Type*} [MeasurableSpace X] (ρ : Measure X)

theorem germ_smul_mul (c : ℝ) (u v : Germ (ae ρ) ℝ) :
    (c • u) * v = c • (u * v) := by
  refine Germ.inductionOn₂ u v ?_
  intro f g
  change ((fun x => (c * f x) * g x) : Germ (ae ρ) ℝ) =
    ((fun x => c * (f x * g x)) : Germ (ae ρ) ℝ)
  congr 1
  funext x
  ring

/-- Actual multiplication on almost-everywhere germs as a real bilinear map. -/
noncomputable def germMul : Germ (ae ρ) ℝ →ₗ[ℝ] Germ (ae ρ) ℝ →ₗ[ℝ] Germ (ae ρ) ℝ where
  toFun u :=
    { toFun := fun v => u * v
      map_add' := fun v w => mul_add u v w
      map_smul' := by
        intro c v
        change u * (c • v) = c • (u * v)
        rw [mul_comm u, germ_smul_mul, mul_comm v u] }
  map_add' := by
    intro u v
    ext w
    exact add_mul u v w
  map_smul' := by
    intro c u
    ext v
    exact germ_smul_mul ρ c u v

/-- Forget only the integrability certificate; retain the actual AE class. -/
noncomputable def lpToGerm : Lp ℝ 2 ρ →ₗ[ℝ] Germ (ae ρ) ℝ where
  toFun u := (u : X →ₘ[ρ] ℝ).toGerm
  map_add' := fun u v => AEEqFun.add_toGerm _ _
  map_smul' := fun c u => AEEqFun.smul_toGerm c _

theorem lpToGerm_injective : Function.Injective (lpToGerm ρ) :=
  AEEqFun.toGerm_injective.comp Subtype.val_injective

@[simp] theorem lpToGerm_toLp {f : X → ℝ} (hf : MemLp f 2 ρ) :
    lpToGerm ρ (hf.toLp f) = (f : Germ (ae ρ) ℝ) := rfl

/-- The germ representation does not change the finite rank of an L² family. -/
theorem finrank_span_toLp_eq_germ {I : Type*} [Fintype I]
    (F : I → X → ℝ) (hF : ∀ i, MemLp (F i) 2 ρ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (hF i).toLp (F i))) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (F i : Germ (ae ρ) ℝ))) := by
  have heq := (Submodule.equivMapOfInjective (lpToGerm ρ) (lpToGerm_injective ρ)
    (Submodule.span ℝ (Set.range fun i => (hF i).toLp (F i)))).finrank_eq
  rw [Submodule.map_span, ← Set.range_comp] at heq
  exact heq

/-- Pointwise products of actual L² test families satisfy the required rank
product bound whenever those products belong to L², in particular for the
uniformly bounded families used in the manuscript. -/
theorem finrank_span_product_toLp_le {I : Type*} [Fintype I]
    (F G : I → X → ℝ) (hF : ∀ i, MemLp (F i) 2 ρ) (hG : ∀ i, MemLp (G i) 2 ρ)
    (hFG : ∀ i, MemLp (fun x => F i x * G i x) 2 ρ) :
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range fun i => (hFG i).toLp (fun x => F i x * G i x))) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (hF i).toLp (F i))) *
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (hG i).toLp (G i))) := by
  rw [finrank_span_toLp_eq_germ ρ _ hFG, finrank_span_toLp_eq_germ ρ F hF,
    finrank_span_toLp_eq_germ ρ G hG]
  exact finrank_span_bilinear_le (germMul ρ)
    (fun i => (F i : Germ (ae ρ) ℝ)) (fun i => (G i : Germ (ae ρ) ℝ))

end Germs

end LinearPointwiseFull.ConditionalRankAlgebra

module

public import LinearPointwiseFull.ConditionalRankAlgebra

@[expose] public section

/-!
# Rank stability under factor scalars and measure-preserving pullbacks

Ranks here remain ranks of actual finite L² spans. Factor scalars become
constant only after using the proved support property of the conditional law.
Composition uses the genuine L² linear isometry induced by the preserving map.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.ConditionalRankStability

open ConditionalRankAlgebra ConditionalSpectralFamily ConditionalRankTest RankBessel

section Algebra

variable {I J M : Type*} [Fintype I] [Fintype J] [AddCommGroup M] [Module ℝ M]

theorem finrank_span_reindex_le (F : J → M) (r : I → J) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (F ∘ r))) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range F)) := by
  let : FiniteDimensional ℝ (Submodule.span ℝ (Set.range F)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro v ⟨i, rfl⟩
  exact ⟨r i, rfl⟩

theorem finrank_span_smul_le (F : I → M) (c : I → ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => c i • F i)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range F)) := by
  let : FiniteDimensional ℝ (Submodule.span ℝ (Set.range F)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro v ⟨i, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Algebra

/-- Time reindexing with the genuine zero extension cannot increase the
dimension. This is the operation F_{m,n+ql} in the differencing argument. -/
theorem finiteSpan_zero_extend_reindex_le
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (s t : Finset ℤ) (F : ℤ → M) (r : ℤ → ℤ) :
    Module.finrank ℝ (finiteSpan t (fun n => if r n ∈ s then F (r n) else 0)) ≤
      Module.finrank ℝ (finiteSpan s F) := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro v ⟨n, rfl⟩
  by_cases hn : r n ∈ s
  · simp only [ite_eq_left hn]
    exact mem_finiteSpan s F hn
  · simp only [ite_eq_right hn]
    exact Submodule.zero_mem _

section Pullback

variable {I X Y : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace Y]

/-- A genuine measure-preserving pullback preserves the dimension of a
finite family of L² vectors, even without surjectivity of the point map. -/
theorem finrank_span_comp_toLp_eq
    (μ : Measure X) (ν : Measure Y) (T : X → Y) (hT : MeasurePreserving T μ ν)
    (F : I → Y → ℝ) (hF : ∀ i, MemLp (F i) 2 ν) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
      ((hF i).comp_measurePreserving hT).toLp (F i ∘ T))) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (hF i).toLp (F i))) := by
  let L : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ T hT
  have heq := (Submodule.equivMapOfInjective L.toLinearMap L.injective
    (Submodule.span ℝ (Set.range fun i => (hF i).toLp (F i)))).finrank_eq
  rw [Submodule.map_span, ← Set.range_comp] at heq
  rw [heq]
  congr 2

end Pullback

section FibreScalars

variable {I X Z : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace Z]

/-- Fibre support, not independence, makes each factor-measurable scalar
constant in the actual fibre L² space. -/
theorem finrank_span_factor_mul_toLp_le
    (ρ : Measure X) (π : X → Z) (z : Z) (hπ : ∀ᵐ x ∂ρ, π x = z)
    (F : I → X → ℝ) (c : I → Z → ℝ)
    (hF : ∀ i, MemLp (F i) 2 ρ)
    (hprod : ∀ i, MemLp (fun x => c i (π x) * F i x) 2 ρ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
      (hprod i).toLp (fun x => c i (π x) * F i x))) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (hF i).toLp (F i))) := by
  rw [finrank_span_toLp_eq_germ ρ _ hprod, finrank_span_toLp_eq_germ ρ F hF]
  have heq : (fun i => ((fun x => c i (π x) * F i x) : Germ (ae ρ) ℝ)) =
      fun i => c i z • (F i : Germ (ae ρ) ℝ) := by
    funext i
    change ((fun x => c i (π x) * F i x) : Germ (ae ρ) ℝ) =
      ((fun x => c i z * F i x) : Germ (ae ρ) ℝ)
    apply Germ.coe_eq.mpr
    filter_upwards [hπ] with x hx
    rw [hx]
  rw [heq]
  exact finrank_span_smul_le _ _

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

theorem conditional_factor_mul_rank_le
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (F : I → X → ℝ) (c : I → Z → ℝ)
    (hF : ∀ z i, MemLp (F i) 2 (ConditionalJoinings.conditionalLaw μ π z))
    (hprod : ∀ z i, MemLp (fun x => c i (π x) * F i x) 2
      (ConditionalJoinings.conditionalLaw μ π z)) :
    ∀ᵐ z ∂μ.map π,
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
        (hprod z i).toLp (fun x => c i (π x) * F i x))) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (hF z i).toLp (F i))) := by
  filter_upwards [ConditionalJoinings.conditionalLaw_ae_fibre μ π hπ] with z hz
  exact finrank_span_factor_mul_toLp_le _ π z hz F c (hF z) (hprod z)

/-- The actual conditional L² rank at z after composition equals the
original rank at the transported base point R z. -/
theorem conditional_comp_rank_eq
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : ∀ᵐ x ∂μ, π (T x) = R (π x))
    (F : I → X → ℝ) (hF : ∀ i, Measurable (F i))
    (hb : ∀ i x, ‖F i x‖ ≤ 1) :
    ∀ᵐ z ∂μ.map π,
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
        kernelVector (ConditionalJoinings.conditionalLaw μ π)
          (fun i => F i ∘ T) (fun i => (hF i).comp T.measurable)
          (fun i x => hb i (T x)) z i)) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
        kernelVector (ConditionalJoinings.conditionalLaw μ π) F hF hb (R z) i)) := by
  filter_upwards [ConditionalJoinings.conditionalLaw_equivariant μ π hπ T R hT hfactor]
    with z hz
  have hp : MeasurePreserving T (ConditionalJoinings.conditionalLaw μ π z)
      (ConditionalJoinings.conditionalLaw μ π (R z)) := ⟨T.measurable, hz.symm⟩
  exact finrank_span_comp_toLp_eq _ _ T hp F
    (fun i => memLp_kernel_input _ F hF hb (R z) i)

/-- A uniform essential rank bound survives the spatial translation used in
the induction. The base-point change is absorbed using its actual invariant
measure, rather than assuming the original exceptional set is invariant. -/
theorem conditionalTestRank_comp_le
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : ∀ᵐ x ∂μ, π (T x) = R (π x))
    (s : Finset ℤ) (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n))
    (hb : ∀ n x, ‖F n x‖ ≤ 1) (B : ℕ)
    (hbound : ∀ᵐ z ∂μ.map π, conditionalTestRank μ π s F hF hb z ≤ B) :
    ∀ᵐ z ∂μ.map π,
      conditionalTestRank μ π s (fun n => F n ∘ T)
        (fun n => (hF n).comp T.measurable) (fun n x => hb n (T x)) z ≤ B := by
  have hR := ConditionalJoinings.factor_measurePreserving μ π hπ T R hT hfactor
  have heq := conditional_comp_rank_eq μ π hπ T R hT hfactor
    (fun n : s => F n) (fun n => hF n) (fun n x => hb n x)
  filter_upwards [heq, hR.quasiMeasurePreserving.ae hbound] with z hz hr
  exact hz.trans_le hr

end FibreScalars

section MaskedTests

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

def maskedReindex (s : Finset ℤ) (F : ℤ → X → ℝ) (r : ℤ → ℤ) (n : ℤ) (x : X) : ℝ :=
  if r n ∈ s then F (r n) x else 0

theorem measurable_maskedReindex (s : Finset ℤ) (F : ℤ → X → ℝ) (r : ℤ → ℤ)
    (hF : ∀ n, Measurable (F n)) (n : ℤ) : Measurable (maskedReindex s F r n) := by
  change Measurable (fun x => if r n ∈ s then F (r n) x else 0)
  by_cases hn : r n ∈ s
  · simpa only [ite_eq_left hn] using hF (r n)
  · simp only [ite_eq_right hn]
    exact measurable_const

theorem norm_maskedReindex_le_one (s : Finset ℤ) (F : ℤ → X → ℝ) (r : ℤ → ℤ)
    (hb : ∀ n x, ‖F n x‖ ≤ 1) (n : ℤ) (x : X) :
    ‖maskedReindex s F r n x‖ ≤ 1 := by
  by_cases hn : r n ∈ s
  · simpa only [maskedReindex, ite_eq_left hn] using hb (r n) x
  · simp only [maskedReindex, ite_eq_right hn, norm_zero, zero_le_one]

theorem kernelVector_maskedReindex
    (κ : Kernel Z X) [IsMarkovKernel κ] (s : Finset ℤ)
    (F : ℤ → X → ℝ) (r : ℤ → ℤ) (hF : ∀ n, Measurable (F n))
    (hb : ∀ n x, ‖F n x‖ ≤ 1) (z : Z) (n : ℤ) :
    kernelVector κ (maskedReindex s F r) (measurable_maskedReindex s F r hF)
      (norm_maskedReindex_le_one s F r hb) z n =
      if r n ∈ s then kernelVector κ F hF hb z (r n) else 0 := by
  by_cases hn : r n ∈ s
  · rw [ite_eq_left hn]
    apply Lp.ext
    filter_upwards [kernelVector_ae κ (maskedReindex s F r)
        (measurable_maskedReindex s F r hF) (norm_maskedReindex_le_one s F r hb) z n,
      kernelVector_ae κ F hF hb z (r n)] with x hx hy
    rw [hx, hy]
    exact ite_eq_left hn
  · rw [ite_eq_right hn]
    apply Lp.ext
    filter_upwards [kernelVector_ae κ (maskedReindex s F r)
        (measurable_maskedReindex s F r hF) (norm_maskedReindex_le_one s F r hb) z n,
      Lp.coeFn_zero (E := ℝ) (p := 2) (μ := κ z)] with x hx hy
    rw [hx, hy]
    exact ite_eq_right hn

theorem conditionalTestRank_maskedReindex_le
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (s t : Finset ℤ) (F : ℤ → X → ℝ) (r : ℤ → ℤ)
    (hF : ∀ n, Measurable (F n)) (hb : ∀ n x, ‖F n x‖ ≤ 1) (z : Z) :
    conditionalTestRank μ π t (maskedReindex s F r)
      (measurable_maskedReindex s F r hF) (norm_maskedReindex_le_one s F r hb) z ≤
      conditionalTestRank μ π s F hF hb z := by
  unfold conditionalTestRank
  have heq := funext (kernelVector_maskedReindex
    (ConditionalJoinings.conditionalLaw μ π) s F r hF hb z)
  rw [heq]
  exact finiteSpan_zero_extend_reindex_le s t _ r

/-- The precise test operation in the finite differencing proof: reindex,
extend by zero outside the original time interval, and translate in space. -/
theorem conditionalTestRank_maskedReindex_comp_le
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : ∀ᵐ x ∂μ, π (T x) = R (π x))
    (s t : Finset ℤ) (F : ℤ → X → ℝ) (r : ℤ → ℤ)
    (hF : ∀ n, Measurable (F n)) (hb : ∀ n x, ‖F n x‖ ≤ 1) (B : ℕ)
    (hbound : ∀ᵐ z ∂μ.map π, conditionalTestRank μ π s F hF hb z ≤ B) :
    ∀ᵐ z ∂μ.map π,
      conditionalTestRank μ π t (fun n => maskedReindex s F r n ∘ T)
        (fun n => (measurable_maskedReindex s F r hF n).comp T.measurable)
        (fun n x => norm_maskedReindex_le_one s F r hb n (T x)) z ≤ B := by
  apply conditionalTestRank_comp_le μ π hπ T R hT hfactor t
    (maskedReindex s F r) (measurable_maskedReindex s F r hF)
    (norm_maskedReindex_le_one s F r hb) B
  filter_upwards [hbound] with z hz
  exact (conditionalTestRank_maskedReindex_le μ π s t F r hF hb z).trans hz

end MaskedTests

end LinearPointwiseFull.ConditionalRankStability

module

public import LinearPointwiseFull.PolynomialRank
public import LinearPointwiseFull.ConditionalClipping
public import LinearPointwiseFull.FiniteTestExtension

/-!
# Bounded low-rank approximations of genuine conditional L² families

The common mask, its polynomial rank, and its global L¹ error are constructed
from the actual measurable Gram–Schmidt frame. No approximation property is
assumed as an input.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.ConditionalJoinings
open LinearPointwiseFull.ConditionalRankTest
open LinearPointwiseFull.ConditionalRankAlgebra
open LinearPointwiseFull.ConditionalGramSchmidt
open LinearPointwiseFull.ConditionalClipping
open LinearPointwiseFull.QuantitativeClipping
open LinearPointwiseFull.RankBessel
open LinearPointwiseFull.RepeatedObservation

namespace LinearPointwiseFull.LowRankProjection

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

/-- A uniform conditional integral bound gives both global integrability and
the same global bound, by actual reconstruction of the disintegration. -/
theorem integrable_of_fibre_norm_bound
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (f : X → ℝ) (hf : Measurable f) (B : ℝ)
    (hfi : ∀ᵐ z ∂μ.map π, Integrable f (conditionalLaw μ π z))
    (hbound : ∀ᵐ z ∂μ.map π, (∫ x, ‖f x‖ ∂conditionalLaw μ π z) ≤ B) :
    Integrable f μ ∧ (∫ x, ‖f x‖ ∂μ) ≤ B := by
  let κ := conditionalLaw μ π
  have hk : κ ∘ₘ μ.map π = μ := conditionalLaw_comp μ π hπ
  have hbi : Integrable (fun z => ∫ x, ‖f x‖ ∂κ z) (μ.map π) := by
    apply Integrable.of_bound (hf.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable) B
    filter_upwards [hbound] with z hz
    simpa only [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg (f x)))] using hz
  have hcomp : Integrable f (κ ∘ₘ μ.map π) :=
    (Measure.integrable_comp_iff hf.aestronglyMeasurable).mpr ⟨hfi, hbi⟩
  refine ⟨by simpa only [hk] using hcomp, ?_⟩
  rw [← hk, integral_comp_kernel (μ.map π) κ hcomp.norm]
  have h := integral_mono_ae hbi (integrable_const B) hbound
  simpa only [kernelAverage, integral_const, probReal_univ, one_smul] using h

/-- Fibre L² unit bounds also give global L² integrability; this is proved
using the squared actual functions, not postulated as extra field data. -/
theorem memLp_of_fibre_unit_bound
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (f : X → ℝ) (hf : Measurable f)
    (hfib : ∀ᵐ z ∂μ.map π, ∃ hmem : MemLp f 2 (conditionalLaw μ π z),
      ‖hmem.toLp f‖ ≤ 1) : MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  apply (integrable_of_fibre_norm_bound μ π hπ (fun x => f x ^ 2) (hf.pow_const 2) 1 ?_ ?_).1
  · filter_upwards [hfib] with z hz
    exact hz.choose.integrable_sq
  · filter_upwards [hfib] with z hz
    obtain ⟨hm, hn⟩ := hz
    simpa only [Real.norm_of_nonneg (sq_nonneg _), ← norm_toLp_sq hm] using
      (show ‖hm.toLp f‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg (hm.toLp f)])

/-- The polynomial test has an actual L² span bounded by the monomial count. -/
theorem finrank_polynomialTest_le {m : ℕ} (ρ : Measure X) [IsProbabilityMeasure ρ]
    (energy : X → ℝ) (he : Measurable energy)
    (v : Fin m → X → ℝ) (hv : ∀ i, Measurable (v i))
    (hmem : ∀ i, MemLp (v i) 2 ρ) (r : ℕ)
    (hr : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (hmem i).toLp (v i))) ≤ r)
    (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) (p : Polynomial ℝ)
    (hp : ∀ t, |t| ≤ A → |clip δ t - p.eval t| ≤ δ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
      (MemLp.of_bound (p := 2) (μ := ρ) (measurable_polynomialTest energy he v hv A p i).aestronglyMeasurable
        (δ⁻¹ + δ) (ae_of_all _ (fun x => by
          simpa only [Real.norm_eq_abs] using abs_polynomialTest_le energy v A δ hA hδ p hp i x))).toLp
        (polynomialTest energy v A p i))) ≤ (r + 1) ^ (p.natDegree + 1) := by
  classical
  rw [finrank_span_toLp_eq_germ]
  let mask : X → ℝ := (goodSet energy v A).indicator (fun _ => 1)
  have heq : (fun i => (polynomialTest energy v A p i : Germ (ae ρ) ℝ)) =
      fun i => ((fun x => mask x * p.eval (v i x)) : Germ (ae ρ) ℝ) := by
    funext i
    congr 1
    funext x
    by_cases hx : x ∈ goodSet energy v A <;> simp [polynomialTest, mask, hx]
  rw [heq]
  have hpoly := PolynomialRank.finrank_masked_polynomial_germs_le ρ v (fun _ => p)
    p.natDegree (fun _ => le_rfl) mask
  have hr' : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (v i : Germ (ae ρ) ℝ))) ≤ r := by
    rwa [finrank_span_toLp_eq_germ ρ v hmem] at hr
  exact hpoly.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hr' 1) p.natDegree).trans
    (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)))


/-- Actual conditional L² norm and span-dimension control. -/
def ConditionalFiniteControl (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    {m : ℕ} (v : Fin m → X → ℝ) (r : ℕ) : Prop :=
  ∀ᵐ z ∂μ.map π, ∃ hmem : ∀ i, MemLp (v i) 2 (conditionalLaw μ π z),
    (∀ i, ‖(hmem i).toLp (v i)‖ ≤ 1) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => (hmem i).toLp (v i))) ≤ r

/-- The output of the constructed clipping procedure, including its genuine
conditional span and its global approximation error. -/
structure BoundedApproximation (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (v : (m : ℕ) → Fin m → X → ℝ) (δ : ℝ) where
  bound : ℝ
  bound_pos : 0 < bound
  test : (m : ℕ) → Fin m → X → ℝ
  measurable : ∀ m i, Measurable (test m i)
  bounded : ∀ m i x, ‖test m i x‖ ≤ bound
  budget : ℕ → ℕ
  growth : SubpolynomialGrowth budget
  rank_le : ∀ m, ∀ᵐ z ∂μ.map π,
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i =>
      (MemLp.of_bound (p := 2) (μ := conditionalLaw μ π z)
        (measurable m i).aestronglyMeasurable bound (ae_of_all _ (bounded m i))).toLp
          (test m i))) ≤ budget m
  error_integrable : ∀ m i, Integrable (fun x => v m i x - test m i x) μ
  error_le : ∀ m i, (∫ x, |v m i x - test m i x| ∂μ) ≤ 3 * δ

/-- Every actual measurable unit conditional L² family of rank at most the
log^(3/2) budget admits the bounded, subpolynomial-rank approximations used by
the rank test. This theorem constructs the common mask and all its bounds. -/
theorem exists_bounded_approximation
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (v : (m : ℕ) → Fin m → X → ℝ) (hv : ∀ m i, Measurable (v m i))
    (hcontrol : ∀ m, ConditionalFiniteControl μ π (v m) (rankBudget m))
    (δ : ℝ) (hδ : 0 < δ) : Nonempty (BoundedApproximation μ π v δ) := by
  classical
  obtain ⟨K, hK, p, hdegree, hp, hlog, hgrowth⟩ := exists_subpolynomial_clipping_family δ hδ
  let κ := conditionalLaw μ π
  let E := fun m => frameEnergy κ π (v m)
  let A := fun m => Real.sqrt (rankBudget m) / δ
  let F := fun m => polynomialTest (E m) (v m) (A m) (p m)
  have he (m) : Measurable (E m) := measurable_frameEnergy κ π hπ (v m) (hv m)
  have hA (m) : 0 ≤ A m := div_nonneg (Real.sqrt_nonneg _) hδ.le
  have hF (m) (i) : Measurable (F m i) :=
    measurable_polynomialTest (E m) (he m) (v m) (hv m) (A m) (p m) i
  have hFb (m) (i) (x) : ‖F m i x‖ ≤ δ⁻¹ + δ := by
    simpa only [Real.norm_eq_abs] using abs_polynomialTest_le (E m) (v m) (A m)
      δ (hA m) hδ (p m) (fun t ht => (hp m t ht).1) i x
  have hB : 0 < δ⁻¹ + δ := add_pos (inv_pos.mpr hδ) hδ
  have herr (m) (i : Fin m) :
      Integrable (fun x => v m i x - F m i x) μ ∧
        (∫ x, |v m i x - F m i x| ∂μ) ≤ 3 * δ := by
    have hlocal : ∀ᵐ z ∂μ.map π,
        Integrable (fun x => v m i x - F m i x) (κ z) ∧
        (∫ x, ‖v m i x - F m i x‖ ∂κ z) ≤ 3 * δ := by
      filter_upwards [hcontrol m, conditionalLaw_ae_fibre μ π hπ] with z hz hsupport
      obtain ⟨hmem, hnorm, hrank⟩ := hz
      have htest : Integrable (F m i) (κ z) :=
        Integrable.of_bound (hF m i).aestronglyMeasurable (δ⁻¹ + δ) (ae_of_all _ (hFb m i))
      refine ⟨((hmem i).integrable (by norm_num)).sub htest, ?_⟩
      have hr : (0 : ℝ) < rankBudget m := by exact_mod_cast one_le_rankBudget m
      have hAr : A m ^ 2 = (rankBudget m : ℝ) / δ ^ 2 := by
        dsimp [A]
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hrE : (∫ x, E m x ∂κ z) ≤ (rankBudget m : ℝ) :=
        (integral_frameEnergy_le_finrank κ π (v m) z hsupport hmem).trans
          (by exact_mod_cast hrank)
      have heint := frameEnergy_integrable κ π (v m) z hsupport hmem
      have hpoint := ae_sq_le_frameEnergy κ π (v m) z hsupport hmem hnorm
      simpa only [Real.norm_eq_abs] using integral_polynomialTest_error_le (κ z) (E m)
        (he m) heint (ae_of_all _ (frameEnergy_nonneg κ π (v m))) (v m) (hv m)
        hmem hnorm hpoint (A m) δ (rankBudget m) (hA m) hδ hr hAr hrE (p m)
        (fun t ht => (hp m t ht).1) i
    simpa only [Real.norm_eq_abs] using integrable_of_fibre_norm_bound μ π hπ
      (fun x => v m i x - F m i x) ((hv m i).sub (hF m i)) (3 * δ)
      (hlocal.mono fun z hz => hz.1) (hlocal.mono fun z hz => hz.2)
  refine ⟨{
    bound := δ⁻¹ + δ
    bound_pos := hB
    test := F
    measurable := hF
    bounded := hFb
    budget := fun m => (rankBudget m + 1) ^ ((p m).natDegree + 1)
    growth := hgrowth
    rank_le := ?_
    error_integrable := fun m i => (herr m i).1
    error_le := fun m i => (herr m i).2 }⟩
  intro m
  filter_upwards [hcontrol m] with z hz
  obtain ⟨hmem, hnorm, hrank⟩ := hz
  exact finrank_polynomialTest_le (κ z) (E m) (he m) (v m) (hv m) hmem
    (rankBudget m) hrank (A m) δ (hA m) hδ (p m) (fun t ht => (hp m t ht).1)

end LinearPointwiseFull.LowRankProjection

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Product-measure Gram identities and the weighted residual bound

All matrices in this file are formed from actual integrals of the given
real-valued L2 functions. The normalized tensor sum lives on the actual
product measure. Integrability of every term is established before moving
finite sums through integrals and applying the product-integral identity.
No joining, conditional independence, or spectral assertion is assumed.
-/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace LinearPointwiseFull.ProductGram

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} {m : ℕ}

/-- The actual real Gram matrix, without normalization. -/
noncomputable def realGram (μ : Measure X) (u : Fin m → X → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := fun i j => ∫ x, u i x * u j x ∂μ

/-- The normalized sum on the independent product space. At `m = 0` it is
zero, in accordance with Lean's total inverse convention. -/
noncomputable def productAverage (u : Fin m → X → ℝ) (v : Fin m → Y → ℝ)
    (z : X × Y) : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, u i z.1 * v i z.2

theorem realGram_symmetric (u : Fin m → X → ℝ) (i j : Fin m) :
    realGram μ u i j = realGram μ u j i := by
  simp only [realGram, mul_comm]

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- The exact finite algebraic expansion, before integration. -/
theorem productAverage_sq (u : Fin m → X → ℝ) (v : Fin m → Y → ℝ) (z : X × Y) :
    productAverage u v z ^ 2 = ((m : ℝ) ^ 2)⁻¹ *
      ∑ i : Fin m, ∑ j : Fin m, (u i z.1 * u j z.1) * (v i z.2 * v j z.2) := by
  rw [productAverage, mul_pow, inv_pow]
  congr 1
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

section Probability

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (u : Fin m → X → ℝ) (v : Fin m → Y → ℝ)
variable (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 ν)

include hu

omit [IsProbabilityMeasure μ] in
theorem integrable_gram_entry (i j : Fin m) :
    Integrable (fun x => u i x * u j x) μ :=
  (hu i).integrable_mul (hu j)

include hv

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem integrable_tensor_gram_entry (i j : Fin m) :
    Integrable (fun z : X × Y =>
      (u i z.1 * u j z.1) * (v i z.2 * v j z.2)) (μ.prod ν) :=
  ((hu i).integrable_mul (hu j)).mul_prod ((hv i).integrable_mul (hv j))

theorem integrable_productAverage : Integrable (productAverage u v) (μ.prod ν) := by
  unfold productAverage
  apply Integrable.const_mul
  apply integrable_finsetSum Finset.univ
  intro i _
  exact ((hu i).integrable (by norm_num)).mul_prod ((hv i).integrable (by norm_num))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem integrable_productAverage_sq :
    Integrable (fun z => productAverage u v z ^ 2) (μ.prod ν) := by
  simp_rw [productAverage_sq]
  apply Integrable.const_mul
  apply integrable_finsetSum Finset.univ
  intro i _
  apply integrable_finsetSum Finset.univ
  intro j _
  exact integrable_tensor_gram_entry u v hu hv i j

theorem memLp_productAverage : MemLp (productAverage u v) 2 (μ.prod ν) :=
  (memLp_two_iff_integrable_sq
    (integrable_productAverage u v hu hv).aestronglyMeasurable).mpr
      (integrable_productAverage_sq u v hu hv)

omit hu hv in
/-- Each tensor Gram entry factors by Fubini. Its integrability is a
separate preceding theorem, not an implicit extra hypothesis. -/
theorem integral_tensor_gram_entry (i j : Fin m) :
    (∫ z : X × Y, (u i z.1 * u j z.1) * (v i z.2 * v j z.2) ∂μ.prod ν) =
      realGram μ u i j * realGram ν v i j := by
  exact integral_prod_mul (fun x => u i x * u j x) (fun y => v i y * v j y)

/-- The exact squared L2 norm as a finite double Gram sum. -/
theorem integral_productAverage_sq_eq_sum :
    (∫ z, productAverage u v z ^ 2 ∂μ.prod ν) =
      ((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
        realGram μ u i j * realGram ν v i j := by
  simp_rw [productAverage_sq]
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ =>
      integrable_tensor_gram_entry u v hu hv i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (fun j _ =>
    integrable_tensor_gram_entry u v hu hv i j)]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_tensor_gram_entry u v i j

/-- The desired exact integral bridge `m⁻² trace(A B)`. Symmetry of the
actual real Gram matrix identifies the double sum with the matrix trace. -/
theorem integral_productAverage_sq_eq_trace :
    (∫ z, productAverage u v z ^ 2 ∂μ.prod ν) =
      ((m : ℝ) ^ 2)⁻¹ * Matrix.trace (realGram μ u * realGram ν v) := by
  rw [integral_productAverage_sq_eq_sum u v hu hv]
  congr 1
  change (∑ i : Fin m, ∑ j : Fin m, realGram μ u i j * realGram ν v i j) =
    ∑ i : Fin m, ∑ j : Fin m, realGram μ u i j * realGram ν v j i
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun q : ℝ => realGram μ u i j * q) (realGram_symmetric v i j)

end Probability

section WeightedBound

variable {Z : Type*} [MeasurableSpace Z] {σ : Measure Z}

/-- Cauchy--Schwarz for actual real L2 functions, in squared-integral form. -/
theorem abs_integral_mul_le_sqrt_sq {f g : Z → ℝ}
    (hf : MemLp f 2 σ) (hg : MemLp g 2 σ) :
    |∫ z, f z * g z ∂σ| ≤
      Real.sqrt (∫ z, f z ^ 2 ∂σ) * Real.sqrt (∫ z, g z ^ 2 ∂σ) := by
  have hholder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp f (ENNReal.ofReal 2) σ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) σ by simpa using hg)
  have hbound : (∫ z, ‖f z‖ * ‖g z‖ ∂σ) ≤
      Real.sqrt (∫ z, f z ^ 2 ∂σ) * Real.sqrt (∫ z, g z ^ 2 ∂σ) := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] using hholder
  calc
    |∫ z, f z * g z ∂σ| = ‖∫ z, f z * g z ∂σ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖f z * g z‖ ∂σ := norm_integral_le_integral_norm _
    _ = ∫ z, ‖f z‖ * ‖g z‖ ∂σ := by simp only [norm_mul]
    _ ≤ _ := hbound

/-- A measurable weight in `[0,1]` is an actual L2 function on a finite
measure space. All range assumptions may hold almost everywhere. -/
theorem memLp_weight_two [IsFiniteMeasure σ] {ρ : Z → ℝ}
    (hρ : AEStronglyMeasurable ρ σ) (hrange : ∀ᵐ z ∂σ, 0 ≤ ρ z ∧ ρ z ≤ 1) :
    MemLp ρ 2 σ := by
  have htop : MemLp ρ ⊤ σ := by
    apply memLp_top_of_bound hρ 1
    filter_upwards [hrange] with z hz
    simpa only [Real.norm_of_nonneg hz.1] using hz.2
  exact htop.mono_exponent le_top

/-- The weighted Cauchy bound uses `ρ² ≤ ρ`, so the first factor is the
mass of the weight rather than its ambient-space total mass. -/
theorem abs_integral_weight_mul_le_sqrt [IsFiniteMeasure σ] {ρ F : Z → ℝ}
    (hρ : AEStronglyMeasurable ρ σ) (hrange : ∀ᵐ z ∂σ, 0 ≤ ρ z ∧ ρ z ≤ 1)
    (hF : MemLp F 2 σ) :
    |∫ z, ρ z * F z ∂σ| ≤
      Real.sqrt ((∫ z, ρ z ∂σ) * ∫ z, F z ^ 2 ∂σ) := by
  have hρ₂ : MemLp ρ 2 σ := memLp_weight_two hρ hrange
  have hmass : 0 ≤ ∫ z, ρ z ∂σ :=
    integral_nonneg_of_ae (hrange.mono fun _ hz => hz.1)
  have hsquare : (∫ z, ρ z ^ 2 ∂σ) ≤ ∫ z, ρ z ∂σ := by
    apply integral_mono_ae hρ₂.integrable_sq (hρ₂.integrable (by norm_num))
    filter_upwards [hrange] with z hz
    nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
  calc
    |∫ z, ρ z * F z ∂σ| ≤
        Real.sqrt (∫ z, ρ z ^ 2 ∂σ) * Real.sqrt (∫ z, F z ^ 2 ∂σ) :=
      abs_integral_mul_le_sqrt_sq hρ₂ hF
    _ ≤ Real.sqrt (∫ z, ρ z ∂σ) * Real.sqrt (∫ z, F z ^ 2 ∂σ) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsquare) (Real.sqrt_nonneg _)
    _ = _ := (Real.sqrt_mul hmass _).symm

/-- The form used for the residual: mass `p` and squared L2 norm at most
`1/r` give the bound `sqrt(p/r)`. No positivity of `p` is assumed separately;
it follows from the nonnegative weight and its actual integral. -/
theorem abs_integral_weight_mul_le_sqrt_div [IsFiniteMeasure σ] {ρ F : Z → ℝ}
    (hρ : AEStronglyMeasurable ρ σ) (hrange : ∀ᵐ z ∂σ, 0 ≤ ρ z ∧ ρ z ≤ 1)
    (hF : MemLp F 2 σ) {p r : ℝ} (hmass : (∫ z, ρ z ∂σ) = p)
    (henergy : (∫ z, F z ^ 2 ∂σ) ≤ 1 / r) :
    |∫ z, ρ z * F z ∂σ| ≤ Real.sqrt (p / r) := by
  have hp : 0 ≤ p := hmass ▸ integral_nonneg_of_ae (hrange.mono fun _ hz => hz.1)
  calc
    |∫ z, ρ z * F z ∂σ| ≤ Real.sqrt ((∫ z, ρ z ∂σ) * ∫ z, F z ^ 2 ∂σ) :=
      abs_integral_weight_mul_le_sqrt hρ hrange hF
    _ = Real.sqrt (p * ∫ z, F z ^ 2 ∂σ) := by rw [hmass]
    _ ≤ Real.sqrt (p * (1 / r)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left henergy hp)
    _ = Real.sqrt (p / r) := by congr 1; ring

end WeightedBound

/-- The actual product-space residual, with the Gram trace substituted for
its squared L2 norm. Every input, weight, and measure is the one occurring
in the conclusion. -/
theorem weighted_productAverage_le_sqrt_div
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (u : Fin m → X → ℝ) (v : Fin m → Y → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 ν)
    {ρ : X × Y → ℝ} (hρ : AEStronglyMeasurable ρ (μ.prod ν))
    (hrange : ∀ᵐ z ∂μ.prod ν, 0 ≤ ρ z ∧ ρ z ≤ 1)
    {p r : ℝ} (hmass : (∫ z, ρ z ∂μ.prod ν) = p)
    (htrace : ((m : ℝ) ^ 2)⁻¹ * Matrix.trace (realGram μ u * realGram ν v) ≤ 1 / r) :
    |∫ z, ρ z * productAverage u v z ∂μ.prod ν| ≤ Real.sqrt (p / r) := by
  apply abs_integral_weight_mul_le_sqrt_div hρ hrange
    (memLp_productAverage u v hu hv) hmass
  rw [integral_productAverage_sq_eq_trace u v hu hv]
  exact htrace

end LinearPointwiseFull.ProductGram

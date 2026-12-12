module

public import LinearPointwiseFull.OrbitFactor
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

/-!
# Reduction from complex inputs to real inputs

Each complex input is decomposed into its actual real and imaginary parts.
The product expansion is indexed by `Fin d → Fin 2`, and the resulting exact
identity holds at every point and every averaging length, including zero.
There are only finitely many resulting real averages, so their convergence
can be combined on one conull set.
-/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace LinearPointwiseFull

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The genuine real-valued version of the paper's `1,...,N` average. -/
noncomputable def realMultipleAverage (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (N : ℕ) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
    ∏ j : Fin d, r j (integerIterate T (a j * (n + 1 : ℕ)) x)

def RealConvergesAE (μ : Measure X) (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∃ L : ℝ,
    Tendsto (fun N : ℕ => realMultipleAverage T a r N x) atTop (𝓝 L)

theorem ofReal_realMultipleAverage (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) (N : ℕ) (x : X) :
    (realMultipleAverage T a r N x : ℂ) =
      multipleAverage T a (fun j x => (r j x : ℂ)) N x := by
  simp [realMultipleAverage, multipleAverage, Complex.ofReal_prod, Complex.ofReal_sum]

theorem realConvergesAE_iff (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (r : Fin d → X → ℝ) :
    RealConvergesAE μ T a r ↔
      ConvergesAE μ T a (fun j x => (r j x : ℂ)) := by
  constructor
  · intro h
    filter_upwards [h] with x hx
    obtain ⟨L, hL⟩ := hx
    refine ⟨(L : ℂ), ?_⟩
    have hc : Tendsto (fun N : ℕ => (realMultipleAverage T a r N x : ℂ))
        atTop (𝓝 (L : ℂ)) := (Complex.continuous_ofReal.tendsto L).comp hL
    simpa only [ofReal_realMultipleAverage] using hc
  · intro h
    filter_upwards [h] with x hx
    obtain ⟨L, hL⟩ := hx
    refine ⟨L.re, ?_⟩
    have hr : Tendsto
        (fun N : ℕ => (multipleAverage T a (fun j x => (r j x : ℂ)) N x).re)
        atTop (𝓝 L.re) := (Complex.continuous_re.tendsto L).comp hL
    simpa only [← ofReal_realMultipleAverage, Complex.ofReal_re] using hr

/-- Choice zero means real part; choice one means imaginary part. -/
def realComponent (z : ℂ) (b : Fin 2) : ℝ :=
  if b = 0 then z.re else z.im

def componentWeight (b : Fin 2) : ℂ := if b = 0 then 1 else Complex.I

noncomputable def expansionWeight {d : ℕ} (ε : Fin d → Fin 2) : ℂ :=
  ∏ j : Fin d, componentWeight (ε j)

def realInputs {d : ℕ} (f : Fin d → X → ℂ) (ε : Fin d → Fin 2)
    (j : Fin d) (x : X) : ℝ := realComponent (f j x) (ε j)

theorem complex_eq_sum_realComponents (z : ℂ) :
    (∑ b : Fin 2, (realComponent z b : ℂ) * componentWeight b) = z := by
  simp [Fin.sum_univ_two, realComponent, componentWeight]

theorem norm_realComponent_le (z : ℂ) (b : Fin 2) :
    ‖realComponent z b‖ ≤ ‖z‖ := by
  by_cases hb : b = 0
  · simpa [realComponent, hb, Real.norm_eq_abs] using Complex.abs_re_le_norm z
  · simpa [realComponent, hb, Real.norm_eq_abs] using Complex.abs_im_le_norm z

theorem measurable_realInputs {d : ℕ} (f : Fin d → X → ℂ)
    (hf : ∀ j, Measurable (f j)) (ε : Fin d → Fin 2) (j : Fin d) :
    Measurable (realInputs f ε j) := by
  change Measurable (fun x => realComponent (f j x) (ε j))
  by_cases h : ε j = 0
  · simpa [realComponent, h, Function.comp_def] using Complex.continuous_re.measurable.comp (hf j)
  · simpa [realComponent, h, Function.comp_def] using Complex.continuous_im.measurable.comp (hf j)

theorem memLp_realInputs {d : ℕ} (f : Fin d → X → ℂ)
    (hf : ∀ j, MemLp (f j) ⊤ μ) (ε : Fin d → Fin 2) (j : Fin d) :
    MemLp (realInputs f ε j) ⊤ μ := by
  change MemLp (fun x => realComponent (f j x) (ε j)) ⊤ μ
  by_cases h : ε j = 0
  · simpa [realComponent, h] using (hf j).re
  · simpa [realComponent, h] using (hf j).im

omit [MeasurableSpace X] in
theorem norm_realInputs_le {d : ℕ} (f : Fin d → X → ℂ)
    (ε : Fin d → Fin 2) (j : Fin d) (x : X) :
    ‖realInputs f ε j x‖ ≤ ‖f j x‖ := norm_realComponent_le (f j x) (ε j)

/-- The finite product expansion, before any averaging or measure argument. -/
theorem complex_product_realExpansion {d : ℕ} (z : Fin d → ℂ) :
    (∏ j : Fin d, z j) =
      ∑ ε : Fin d → Fin 2,
        (∏ j : Fin d, (realComponent (z j) (ε j) : ℂ)) * expansionWeight ε := by
  classical
  calc
    (∏ j : Fin d, z j) =
        ∏ j : Fin d, ∑ b : Fin 2, (realComponent (z j) b : ℂ) * componentWeight b := by
      apply Finset.prod_congr rfl
      intro j hj
      exact (complex_eq_sum_realComponents (z j)).symm
    _ = ∑ ε : Fin d → Fin 2,
        ∏ j : Fin d, (realComponent (z j) (ε j) : ℂ) * componentWeight (ε j) :=
      Fintype.prod_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ε hε
      rw [Finset.prod_mul_distrib]
      rfl

/-- Every complex average is exactly a finite sum of real averages with
constant coefficients given by products of `1` and `I`. -/
theorem multipleAverage_realExpansion (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (f : Fin d → X → ℂ) (N : ℕ) (x : X) :
    multipleAverage T a f N x =
      ∑ ε : Fin d → Fin 2,
        (realMultipleAverage T a (realInputs f ε) N x : ℂ) * expansionWeight ε := by
  classical
  have hprod (n : ℕ) :
      (∏ j : Fin d, f j (integerIterate T (a j * (n + 1 : ℕ)) x)) =
      ∑ ε : Fin d → Fin 2,
        (∏ j : Fin d, (realInputs f ε j
          (integerIterate T (a j * (n + 1 : ℕ)) x) : ℂ)) * expansionWeight ε := by
    simpa only [realInputs] using
      complex_product_realExpansion (fun j => f j (integerIterate T (a j * (n + 1 : ℕ)) x))
  unfold multipleAverage
  simp_rw [hprod]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ε hε
  rw [← Finset.sum_mul, ← mul_assoc]
  congr 1
  exact (ofReal_realMultipleAverage T a (realInputs f ε) N x).symm

/-- The expansion holds on one conull set for all averaging lengths at once;
in fact the preceding theorem gives it at every point. -/
theorem multipleAverage_realExpansion_ae_all_lengths (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (f : Fin d → X → ℂ) :
    ∀ᵐ x ∂μ, ∀ N : ℕ, multipleAverage T a f N x =
      ∑ ε : Fin d → Fin 2,
        (realMultipleAverage T a (realInputs f ε) N x : ℂ) * expansionWeight ε :=
  Filter.Eventually.of_forall fun x N => multipleAverage_realExpansion T a f N x

/-- All finitely many component limits are combined on a common conull set. -/
theorem convergesAE_of_realInputs (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (f : Fin d → X → ℂ)
    (hreal : ∀ ε : Fin d → Fin 2, RealConvergesAE μ T a (realInputs f ε)) :
    ConvergesAE μ T a f := by
  classical
  have hcommon : ∀ᵐ x ∂μ, ∀ ε : Fin d → Fin 2,
      ∃ L : ℝ, Tendsto (fun N : ℕ => realMultipleAverage T a (realInputs f ε) N x)
        atTop (𝓝 L) := by
    simpa only [RealConvergesAE, ae_all_iff] using hreal
  filter_upwards [hcommon] with x hx
  choose L hL using hx
  refine ⟨∑ ε : Fin d → Fin 2, (L ε : ℂ) * expansionWeight ε, ?_⟩
  have hsum : Tendsto (fun N : ℕ => ∑ ε : Fin d → Fin 2,
      (realMultipleAverage T a (realInputs f ε) N x : ℂ) * expansionWeight ε)
      atTop (𝓝 (∑ ε : Fin d → Fin 2, (L ε : ℂ) * expansionWeight ε)) := by
    apply tendsto_finsetSum Finset.univ
    intro ε hε
    exact ((Complex.continuous_ofReal.tendsto (L ε)).comp (hL ε)).mul tendsto_const_nhds
  simpa only [multipleAverage_realExpansion] using hsum

/-- The real-input analogue of the full target, with real-valued limits. -/
def FullRealPointwiseStatement (X : Type*) [MeasurableSpace X] : Prop :=
  ∀ (μ : Measure X), IsProbabilityMeasure μ →
    ∀ (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (d : ℕ) (a : Fin d → ℤ) (r : Fin d → X → ℝ),
        (∀ j, MemLp (r j) ⊤ μ) → RealConvergesAE μ T a r

/-- A bounded measurable real-input target suitable for the analytic core. -/
def BoundedRealPointwiseStatement (X : Type*) [MeasurableSpace X] : Prop :=
  ∀ (μ : Measure X), IsProbabilityMeasure μ →
    ∀ (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (d : ℕ) (a : Fin d → ℤ) (r : Fin d → X → ℝ) (C : NNReal),
        (∀ j, Measurable (r j)) → (∀ j x, ‖r j x‖ ≤ (C : ℝ)) →
          RealConvergesAE μ T a r

theorem fullPointwiseStatement_of_real_inputs (hreal : FullRealPointwiseStatement X) :
    FullPointwiseStatement X := by
  intro μ hprob T hT d a f hf
  apply convergesAE_of_realInputs T a f
  intro ε
  exact hreal μ hprob T hT d a (realInputs f ε) (memLp_realInputs f hf ε)

/-- The analytic core may assume real-valued, measurable, everywhere bounded
inputs while the final theorem keeps arbitrary complex `MemLp∞` inputs. -/
theorem fullPointwiseStatement_of_bounded_real_inputs
    (hreal : BoundedRealPointwiseStatement X) : FullPointwiseStatement X := by
  intro μ hprob T hT d a f hf
  apply convergesAE_of_bounded_measurable_inputs T hT a ?_ f hf
  intro g C hg hbound
  apply convergesAE_of_realInputs T a g
  intro ε
  apply hreal μ hprob T hT d a (realInputs g ε) C (measurable_realInputs g hg ε)
  intro j x
  exact (norm_realInputs_le g ε j x).trans (hbound j x)

/-- Combine the actual orbit-name standardization with the actual finite
real/imaginary expansion. The original system still has no standardness or
real-valuedness assumption. -/
theorem fullPointwiseStatement_of_standard_bounded_real
    (hreal : ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y],
      BoundedRealPointwiseStatement Y) : FullPointwiseStatement X := by
  apply fullPointwiseStatement_of_standardBorel
  intro Y _ _
  exact fullPointwiseStatement_of_bounded_real_inputs (hreal Y)

end LinearPointwiseFull

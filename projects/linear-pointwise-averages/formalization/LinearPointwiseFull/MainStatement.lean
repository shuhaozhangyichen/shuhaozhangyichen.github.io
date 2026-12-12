module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Ring.Basic

@[expose] public section

/-!
# Exact target for the full formalization

This file DEFINES the statement to be proved. It does not prove that statement.
The target uses the actual probability space, integer iterates, finite products,
essentially bounded complex functions, and almost-everywhere convergence along
all natural lengths. No standardness, ergodicity, mixing, or finite-space
assumption is added. Length zero is assigned the value zero and has no effect
on convergence at `atTop`.

The future certificate must provide `LinearPointwiseFull.mainTheorem` with type
`FullPointwiseStatement X` for arbitrary `X` and its measurable space. A build
of this statement file, or of auxiliary reductions, is not such a certificate.
-/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace LinearPointwiseFull

variable {X : Type*} [MeasurableSpace X]

/-- The usual signed iterate of an invertible bimeasurable map. -/
def integerIterate (T : X ≃ᵐ X) : ℤ → X → X
  | .ofNat n => (T : X → X)^[n]
  | .negSucc n => (T.symm : X → X)^[n + 1]

@[simp] theorem integerIterate_zero (T : X ≃ᵐ X) (x : X) :
    integerIterate T 0 x = x := rfl

@[simp] theorem integerIterate_ofNat (T : X ≃ᵐ X) (n : ℕ) :
    integerIterate T (n : ℤ) = (T : X → X)^[n] := rfl

@[simp] theorem integerIterate_negSucc (T : X ≃ᵐ X) (n : ℕ) :
    integerIterate T (Int.negSucc n) = (T.symm : X → X)^[n + 1] := rfl

/-- Negative slopes use the inverse map, which also preserves the measure. -/
theorem measurePreserving_integerIterate {μ : Measure X} (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (k : ℤ) :
    MeasurePreserving (integerIterate T k) μ μ := by
  cases k with
  | ofNat n => exact hT.iterate n
  | negSucc n => exact (MeasurePreserving.symm T hT).iterate (n + 1)

/-- The paper's average, with summation indices exactly `1, ..., N`. -/
noncomputable def multipleAverage (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (f : Fin d → X → ℂ) (N : ℕ) (x : X) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
    ∏ j : Fin d, f j (integerIterate T (a j * (n + 1 : ℕ)) x)

@[simp] theorem multipleAverage_zero (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (f : Fin d → X → ℂ) (x : X) :
    multipleAverage T a f 0 x = 0 := by
  simp [multipleAverage]

/-- The exceptional null set may depend on the fixed slopes and functions. -/
def ConvergesAE (μ : Measure X) (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (f : Fin d → X → ℂ) : Prop :=
  ∀ᵐ x ∂μ, ∃ L : ℂ,
    Tendsto (fun N : ℕ => multipleAverage T a f N x) atTop (𝓝 L)

/-- This is the full main theorem's target, NOT an established theorem. -/
def FullPointwiseStatement (X : Type*) [MeasurableSpace X] : Prop :=
  ∀ (μ : Measure X), IsProbabilityMeasure μ →
    ∀ (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (d : ℕ) (a : Fin d → ℤ) (f : Fin d → X → ℂ),
        (∀ j, MemLp (f j) ⊤ μ) → ConvergesAE μ T a f

/-- On a probability space this is the standard square-ergodicity definition
of weak mixing. No spectral criterion is silently substituted. -/
def WeaklyMixing (μ : Measure X) (T : X ≃ᵐ X) : Prop :=
  Ergodic (fun x : X × X => (T x.1, T x.2)) (μ.prod μ)

/-- The second assertion in the manuscript's main theorem is a separate
unproved target; existence of an a.e. limit alone does not establish it. -/
def WeakMixingLimitStatement (X : Type*) [MeasurableSpace X] : Prop :=
  ∀ (μ : Measure X), IsProbabilityMeasure μ →
    ∀ (T : X ≃ᵐ X), MeasurePreserving T μ μ → WeaklyMixing μ T →
      ∀ (d : ℕ) (a : Fin d → ℤ) (f : Fin d → X → ℂ),
        Function.Injective a → (∀ j, a j ≠ 0) → (∀ j, MemLp (f j) ⊤ μ) →
          ∀ᵐ x ∂μ,
            Tendsto (fun N : ℕ => multipleAverage T a f N x) atTop
              (𝓝 (∏ j : Fin d, ∫ y, f j y ∂μ))

end LinearPointwiseFull

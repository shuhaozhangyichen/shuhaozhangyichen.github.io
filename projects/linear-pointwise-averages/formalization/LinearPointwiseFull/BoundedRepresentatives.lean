module

public import LinearPointwiseFull.Reductions
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Data.Fintype.Order

public section

/-!
# Everywhere bounded measurable representatives

These statements work on the original arbitrary measure space. Essential
boundedness is converted into an everywhere bound by selecting a strongly
measurable representative with values in a closed ball. No standardness or
completeness assumption on the measure space is introduced.
-/

open MeasureTheory Filter
open scoped Topology

namespace LinearPointwiseFull

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A complex `L∞` function has a measurable representative bounded at every
point of the original space. The nonnegative bound is finite by its type. -/
theorem exists_measurable_bounded_representative {f : X → ℂ}
    (hf : MemLp f ⊤ μ) :
    ∃ (g : X → ℂ) (C : NNReal),
      Measurable g ∧ (∀ x, ‖g x‖ ≤ (C : ℝ)) ∧ f =ᵐ[μ] g := by
  have hess : eLpNormEssSup f μ < ⊤ :=
    lt_of_le_of_lt eLpNormEssSup_le_eLpNorm_top hf
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hess
  let s : Set ℂ := {z | ‖z‖ ≤ (C : ℝ)}
  have hs : MeasurableSet s := measurableSet_le measurable_norm measurable_const
  have hzero : (0 : ℂ) ∈ s := by simp [s]
  have hmem : ∀ᵐ x ∂μ, f x ∈ s := by
    filter_upwards [hC] with x hx
    exact_mod_cast hx
  obtain ⟨g, hgm, hgb, hfg⟩ :=
    hf.aestronglyMeasurable.exists_stronglyMeasurable_range_subset hs ⟨0, hzero⟩ hmem
  exact ⟨g, C, hgm.measurable, hgb, hfg⟩

/-- A finite tuple admits representatives with a single everywhere bound.
The statement includes the empty tuple. -/
theorem exists_measurable_bounded_representatives {d : ℕ}
    (f : Fin d → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ) :
    ∃ (g : Fin d → X → ℂ) (C : NNReal),
      (∀ j, Measurable (g j)) ∧
      (∀ j x, ‖g j x‖ ≤ (C : ℝ)) ∧
      (∀ j, f j =ᵐ[μ] g j) := by
  classical
  choose g C hgm hgb hfg using fun j => exists_measurable_bounded_representative (hf j)
  obtain ⟨B, hB⟩ := Finite.exists_le C
  refine ⟨g, B, hgm, ?_, hfg⟩
  intro j x
  exact (hgb j x).trans (by exact_mod_cast hB j)

/-- Representatives can be chosen so that convergence of the actual signed
multiple averages is equivalent to convergence for the original inputs. -/
theorem exists_bounded_representatives_convergesAE_iff (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) {d : ℕ} (a : Fin d → ℤ)
    (f : Fin d → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ) :
    ∃ (g : Fin d → X → ℂ) (C : NNReal),
      (∀ j, Measurable (g j)) ∧
      (∀ j x, ‖g j x‖ ≤ (C : ℝ)) ∧
      (∀ j, f j =ᵐ[μ] g j) ∧
      (ConvergesAE μ T a f ↔ ConvergesAE μ T a g) := by
  obtain ⟨g, C, hgm, hgb, hfg⟩ := exists_measurable_bounded_representatives f hf
  exact ⟨g, C, hgm, hgb, hfg, convergesAE_congr T hT a hfg⟩

/-- To establish convergence for `L∞` inputs it suffices to prove it for
measurable inputs with one everywhere bound. This is a representative-change
reduction, with the convergence premise displayed explicitly. -/
theorem convergesAE_of_bounded_measurable_inputs (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) {d : ℕ} (a : Fin d → ℤ)
    (hbounded : ∀ (g : Fin d → X → ℂ) (C : NNReal),
      (∀ j, Measurable (g j)) → (∀ j x, ‖g j x‖ ≤ (C : ℝ)) →
      ConvergesAE μ T a g)
    (f : Fin d → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ) :
    ConvergesAE μ T a f := by
  obtain ⟨g, C, hgm, hgb, hfg⟩ := exists_measurable_bounded_representatives f hf
  exact (convergesAE_congr T hT a hfg).mpr (hbounded g C hgm hgb)

end LinearPointwiseFull

module

public import LinearPointwiseFull.ExternalPublished
public import LinearPointwiseFull.OrbitFactor

@[expose] public section

/-!
# The fully distal term on the original probability space

The structure theorem is used only to select a genuine factor. Its
ergodicity and the pullback of the distal pointwise statement are proved
from the actual marginal and intertwining identities.
-/

open MeasureTheory Filter
open scoped Topology

namespace LinearPointwiseFull.DistalPointwise

open DistalModel

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)

noncomputable def factor (hT : Ergodic T μ) : DistalFactor μ T :=
  Classical.choice (Published.furstenberg_zimmer_distal_factor μ T hT)

theorem factor_preserving (F : DistalFactor μ T) :
    MeasurePreserving F.factor μ F.mass :=
  ⟨F.measurable_factor, F.marginal⟩

theorem factor_ergodic (hT : Ergodic T μ) (F : DistalFactor μ T) :
    Ergodic F.action F.mass :=
  (factor_preserving μ T F).ergodic_of_ergodic_semiconj hT
    F.action.measurable F.semiconj

/-- The complete conditional-mean term converges after pullback along the
actual distal factor. No centered input is covered by this theorem. -/
theorem convergesAE_factor_inputs (hT : Ergodic T μ) (F : DistalFactor μ T)
    {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ) (g : Fin d → F.Z → ℂ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (hg : ∀ j, MemLp (g j) ⊤ F.mass) :
    ConvergesAE μ T a (fun j => g j ∘ F.factor) := by
  have hF := factor_ergodic μ T hT F
  have h := Published.donoso_sun_distal_pointwise F.mass F.action hF
    F.distal d hd a g ha ha0 hg
  exact convergesAE_pullback T F.action F.factor F.semiconj
    (factor_preserving μ T F) a g h

end LinearPointwiseFull.DistalPointwise

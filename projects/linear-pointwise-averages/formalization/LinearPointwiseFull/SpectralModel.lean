module

public import LinearPointwiseFull.ConditionalBessel
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Actual cyclic Koopman model and ordinary spectral/Bessel predicates.
All objects in this module are definitions or proved lemmas. Published
existence and Bessel results are isolated in ExternalPublished. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace LinearPointwiseFull.SpectralModel

abbrev Circle := AddCircle (1 : ℝ)

variable {X : Type*} [MeasurableSpace X]

noncomputable def koopmanLp (μ : Measure X) (R : X ≃ᵐ X)
    (hR : MeasurePreserving R μ μ) (n : ℤ) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (integerIterate R n)
    (measurePreserving_integerIterate R hR n)

theorem memLp_fourier_mul (σ : Measure Circle) (n : ℤ) (φ : Lp ℂ 2 σ) :
    MemLp (fun t => fourier n t * φ t) 2 σ := by
  have hm : MemLp (fourier (T := (1 : ℝ)) n) ⊤ σ :=
    memLp_top_of_bound (fourier n).continuous.aestronglyMeasurable 1
      (ae_of_all _ (fun t => by simp only [fourier_apply, Circle.norm_coe, le_refl]))
  exact hm.mul (Lp.memLp φ)

noncomputable def fourierMultiplier (σ : Measure Circle) (n : ℤ) (φ : Lp ℂ 2 σ) :
    Lp ℂ 2 σ := (memLp_fourier_mul σ n φ).toLp (fun t => fourier n t * φ t)

noncomputable def cyclicSubspace (μ : Measure X) (R : X ≃ᵐ X)
    (hR : MeasurePreserving R μ μ) (f : Lp ℂ 2 μ) : Submodule ℂ (Lp ℂ 2 μ) :=
  (Submodule.span ℂ (Set.range (fun n : ℤ => koopmanLp μ R hR n f))).topologicalClosure

/-- A spectral model of the actual two-sided Koopman cyclic subspace. -/
structure CyclicKoopmanModel (μ : Measure X) (R : X ≃ᵐ X)
    (hR : MeasurePreserving R μ μ) (f : Lp ℂ 2 μ) where
  spectralMeasure : Measure Circle
  [finite : IsFiniteMeasure spectralMeasure]
  embedding : Lp ℂ 2 spectralMeasure →ₗᵢ[ℂ] Lp ℂ 2 μ
  map_one : embedding ((memLp_const (μ := spectralMeasure) (p := 2) (1 : ℂ)).toLp
    (fun _ => (1 : ℂ))) = f
  range_eq : embedding.toLinearMap.range = cyclicSubspace μ R hR f
  intertwine : ∀ (n : ℤ) (φ : Lp ℂ 2 spectralMeasure),
    embedding (fourierMultiplier spectralMeasure n φ) = koopmanLp μ R hR n (embedding φ)

attribute [instance] CyclicKoopmanModel.finite

/-- Fourier coefficients equal actual Koopman correlations, with the same
sign convention as `SingularSpectralVector`. -/
def HasSpectralMeasure (μ : Measure X) (R : X ≃ᵐ X) (f : X → ℂ)
    (σ : Measure Circle) : Prop :=
  ∀ n : ℤ, (∫ t, fourier (T := (1 : ℝ)) n t ∂σ) =
    ∫ x, f (integerIterate R n x) * star (f x) ∂μ

def ComplexSequenceBesselBound (μ : Measure X) (F : ℤ → X → ℂ) (C : ℝ) : Prop :=
  ∀ (s : Finset ℤ) (c : ℤ → ℂ),
    MemLp (fun x => ∑ n ∈ s, c n * F n x) 2 μ ∧
      (∫ x, ‖∑ n ∈ s, c n * F n x‖ ^ 2 ∂μ) ≤
        C * ∑ n ∈ s, ‖c n‖ ^ 2

end LinearPointwiseFull.SpectralModel

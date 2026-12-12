module

public import LinearPointwiseFull.PublishedSpectral
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Spectral restrictions proved from a cyclic model

This module contains no external axiom.  Indicator functions in the supplied
cyclic model produce actual L2 vectors.  Their Fourier correlations are the
restricted spectral measures; singularity and ordinary Bessel bounds are
then applied to those actual vectors.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology InnerProductSpace
open LinearPointwiseFull.SpectralModel

namespace LinearPointwiseFull.CyclicSpectral

variable {X : Type*} [MeasurableSpace X]

noncomputable def indicatorLp (σ : Measure SpectralModel.Circle) [IsFiniteMeasure σ]
    (s : Set SpectralModel.Circle) (hs : MeasurableSet s) : Lp ℂ 2 σ :=
  ((memLp_const (μ := σ) (p := 2) (1 : ℂ)).indicator hs.nullMeasurableSet).toLp
    (s.indicator (fun _ => (1 : ℂ)))

theorem indicatorLp_ae (σ : Measure SpectralModel.Circle) [IsFiniteMeasure σ]
    (s : Set SpectralModel.Circle) (hs : MeasurableSet s) :
    indicatorLp σ s hs =ᵐ[σ] s.indicator (fun _ => (1 : ℂ)) :=
  MemLp.coeFn_toLp _

theorem indicatorLp_add_compl (σ : Measure SpectralModel.Circle) [IsFiniteMeasure σ]
    (s : Set SpectralModel.Circle) (hs : MeasurableSet s) :
    indicatorLp σ s hs + indicatorLp σ sᶜ hs.compl =
      (memLp_const (μ := σ) (p := 2) (1 : ℂ)).toLp (fun _ => (1 : ℂ)) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (indicatorLp σ s hs) (indicatorLp σ sᶜ hs.compl),
    indicatorLp_ae σ s hs, indicatorLp_ae σ sᶜ hs.compl,
    (memLp_const (μ := σ) (p := 2) (1 : ℂ)).coeFn_toLp] with t ht hs₁ hs₂ h1
  rw [ht, Pi.add_apply, hs₁, hs₂, h1]
  by_cases hmem : t ∈ s <;> simp [hmem]

theorem koopman_inner (μ : Measure X) (R : X ≃ᵐ X)
    (hR : MeasurePreserving R μ μ) (n : ℤ) (u : Lp ℂ 2 μ) :
    ⟪u, koopmanLp μ R hR n u⟫_ℂ =
      ∫ x, u (integerIterate R n x) * star (u x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving u
    (measurePreserving_integerIterate R hR n)] with x hx
  change ⟪u x, Lp.compMeasurePreserving (integerIterate R n)
    (measurePreserving_integerIterate R hR n) u x⟫_ℂ = _
  rw [hx]
  simp only [RCLike.inner_apply, Function.comp_apply, RCLike.star_def]

variable {μ : Measure X} {R : X ≃ᵐ X}
  {hR : MeasurePreserving R μ μ} {f : Lp ℂ 2 μ}

noncomputable def spectralVector (M : CyclicKoopmanModel μ R hR f)
    (s : Set SpectralModel.Circle) (hs : MeasurableSet s) : Lp ℂ 2 μ :=
  M.embedding (indicatorLp M.spectralMeasure s hs)

theorem spectralVector_mem_cyclic (M : CyclicKoopmanModel μ R hR f)
    (s : Set SpectralModel.Circle) (hs : MeasurableSet s) :
    spectralVector M s hs ∈ cyclicSubspace μ R hR f := by
  rw [← M.range_eq]
  exact ⟨indicatorLp M.spectralMeasure s hs, rfl⟩

theorem spectralVector_add_compl (M : CyclicKoopmanModel μ R hR f)
    (s : Set SpectralModel.Circle) (hs : MeasurableSet s) :
    spectralVector M s hs + spectralVector M sᶜ hs.compl = f := by
  rw [spectralVector, spectralVector, ← map_add,
    indicatorLp_add_compl, M.map_one]

theorem spectralVector_hasSpectralMeasure (M : CyclicKoopmanModel μ R hR f)
    (s : Set SpectralModel.Circle) (hs : MeasurableSet s) :
    HasSpectralMeasure μ R (spectralVector M s hs) (M.spectralMeasure.restrict s) := by
  intro n
  let u := indicatorLp M.spectralMeasure s hs
  have hint :
      ⟪u, fourierMultiplier M.spectralMeasure n u⟫_ℂ =
        ∫ t, fourier (T := (1 : ℝ)) n t ∂M.spectralMeasure.restrict s := by
    rw [L2.inner_def, ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [indicatorLp_ae M.spectralMeasure s hs,
      (memLp_fourier_mul M.spectralMeasure n u).coeFn_toLp] with t hu hv
    change ⟪u t, ((memLp_fourier_mul M.spectralMeasure n u).toLp
      (fun t => fourier n t * u t)) t⟫_ℂ = _
    rw [hv]
    change ⟪indicatorLp M.spectralMeasure s hs t,
      fourier n t * indicatorLp M.spectralMeasure s hs t⟫_ℂ = _
    rw [hu]
    by_cases hmem : t ∈ s <;> simp [hmem]
  calc
    (∫ t, fourier (T := (1 : ℝ)) n t ∂M.spectralMeasure.restrict s) =
        ⟪u, fourierMultiplier M.spectralMeasure n u⟫_ℂ := hint.symm
    _ = ⟪M.embedding u, M.embedding (fourierMultiplier M.spectralMeasure n u)⟫_ℂ :=
      (M.embedding.inner_map_map u _).symm
    _ = ⟪M.embedding u, koopmanLp μ R hR n (M.embedding u)⟫_ℂ := by rw [M.intertwine]
    _ = ∫ x, spectralVector M s hs (integerIterate R n x) *
        star (spectralVector M s hs x) ∂μ := koopman_inner μ R hR n _

theorem spectralVector_singular (M : CyclicKoopmanModel μ R hR f)
    (s : Set SpectralModel.Circle) (hs : MeasurableSet s)
    (hσ : (M.spectralMeasure.restrict s).MutuallySingular
      (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    SingularSpectralVector μ R (spectralVector M s hs) :=
  ⟨M.spectralMeasure.restrict s, inferInstance, hσ,
    spectralVector_hasSpectralMeasure M s hs⟩

theorem spectralVector_bessel [IsProbabilityMeasure μ]
    (M : CyclicKoopmanModel μ R hR f) (s : Set SpectralModel.Circle) (hs : MeasurableSet s)
    (C : ℝ) (hC : 0 < C)
    (hdom : M.spectralMeasure.restrict s ≤
      ENNReal.ofReal C • AddCircle.haarAddCircle (T := (1 : ℝ))) :
    ComplexSequenceBesselBound μ
      (fun n x => spectralVector M s hs (integerIterate R n x)) C :=
  Published.philipp_bilateral_bessel_of_spectral_domination μ R hR
    (spectralVector M s hs) (Lp.memLp _) (M.spectralMeasure.restrict s)
    (spectralVector_hasSpectralMeasure M s hs) C hC hdom

end LinearPointwiseFull.CyclicSpectral

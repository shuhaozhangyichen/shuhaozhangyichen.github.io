module

public import LinearPointwiseFull.CyclicSpectral
public import LinearPointwiseFull.RadonNikodymTruncation

/-!
# The singular part and Bessel approximation are constructed

Lebesgue decomposition separates a measurable singular support in the actual
cyclic spectral measure.  Cutting the density of its complementary restriction
at n+1 gives actual spectral vectors, with the required Bessel bounds and
L2 convergence.  These are proved consequences of the two isolated classical
spectral inputs, rather than extra assumptions supplied to the square proof.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
open LinearPointwiseFull.SpectralModel
open LinearPointwiseFull.CyclicSpectral
open LinearPointwiseFull.RadonNikodymTruncation

namespace LinearPointwiseFull.SpectralDecomposition

variable {X : Type*} [MeasurableSpace X]

theorem exists_singular_bessel_approximation
    (μ : Measure X) [IsProbabilityMeasure μ]
    (R : X ≃ᵐ X) (hR : MeasurePreserving R μ μ) (f : Lp ℂ 2 μ) :
    ∃ gs : Lp ℂ 2 μ,
      gs ∈ cyclicSubspace μ R hR f ∧ SingularSpectralVector μ R gs ∧
      ∃ v : ℕ → Lp ℂ 2 μ,
        (∀ n, v n ∈ cyclicSubspace μ R hR f) ∧
        (∀ n, ComplexSequenceBesselBound μ
          (fun k x => v n (integerIterate R k x)) ((n + 1 : ℕ) : ℝ)) ∧
        Tendsto v atTop (𝓝 (f - gs)) := by
  obtain ⟨M⟩ := Published.philipp_cyclic_koopman_representation μ R hR f
  let m := AddCircle.haarAddCircle (T := (1 : ℝ))
  obtain ⟨s, hs, hsing, hac⟩ := exists_singular_ac_restriction M.spectralMeasure m
  let E (n : ℕ) := sᶜ ∩ densityCut (M.spectralMeasure.restrict sᶜ) m n
  have hE (n : ℕ) : MeasurableSet (E n) :=
    hs.compl.inter (measurableSet_densityCut _ _ _)
  let gs := spectralVector M s hs
  let v (n : ℕ) := spectralVector M (E n) (hE n)
  refine ⟨gs, spectralVector_mem_cyclic M s hs,
    spectralVector_singular M s hs hsing, v,
    (fun n => spectralVector_mem_cyclic M (E n) (hE n)), ?_, ?_⟩
  · intro n
    apply spectralVector_bessel M (E n) (hE n) ((n + 1 : ℕ) : ℝ)
      (by exact_mod_cast Nat.succ_pos n)
    simpa only [ENNReal.ofReal_natCast] using
      restrict_densityCut_domination M.spectralMeasure m sᶜ hs.compl hac n
  · have hi := indicator_densityCut_tendsto M.spectralMeasure m sᶜ hs.compl hac
    change Tendsto (fun n => indicatorLp M.spectralMeasure (E n) (hE n)) atTop
      (𝓝 (indicatorLp M.spectralMeasure sᶜ hs.compl)) at hi
    have hv := (M.embedding.continuous.tendsto
      (indicatorLp M.spectralMeasure sᶜ hs.compl)).comp hi
    have hcomp : spectralVector M sᶜ hs.compl = f - gs := by
      apply eq_sub_iff_add_eq.mpr
      simpa only [add_comm] using spectralVector_add_compl M s hs
    change Tendsto v atTop (𝓝 (spectralVector M sᶜ hs.compl)) at hv
    rwa [hcomp] at hv

end LinearPointwiseFull.SpectralDecomposition

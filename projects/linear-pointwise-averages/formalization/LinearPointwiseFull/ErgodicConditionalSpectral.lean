module

public import LinearPointwiseFull.ComplexSpectralSquare
public import LinearPointwiseFull.RealPartBessel
public import LinearPointwiseFull.KernelBesselClosure
public import LinearPointwiseFull.JoiningDisintegration

/-!
# The conditional spectral estimate on an ergodic component

This theorem constructs the singular part and the ordinary Bessel
approximants from the actual Koopman operator.  The input no longer includes
a spectral splitting or an approximation premise.  Host's theorem kills the
real part of the singular vector; the real parts of the Bessel approximants
converge to the complementary real vector.

The component's ergodicity, product marginal laws, and orthogonality to its
eigenfunctions remain explicit.  Passing to these components from the
manuscript's original relatively weakly mixing extension is a separate step.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.KernelBesselClosure
open LinearPointwiseFull.ComplexSpectralSquare
open LinearPointwiseFull.CyclicOrthogonality
open LinearPointwiseFull.RealPartBessel

namespace LinearPointwiseFull.ErgodicConditionalSpectral

variable {X Z W : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace W]
  [StandardBorelSpace X] [StandardBorelSpace Z] [StandardBorelSpace W]
  [Nonempty X] [Nonempty Z]

theorem kernelAverage_mem_besselClosure
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (a : ℤ) (R : W ≃ᵐ W)
    (η : Measure W) [IsProbabilityMeasure η]
    (K : Kernel X (X × W)) [IsMarkovKernel K]
    (hglob : K ∘ₘ μ = μ.prod η)
    (hfst : ∀ᵐ x ∂μ,
      (K x).fst = ConditionalJoinings.conditionalLaw μ π (π x))
    (hsnd : ∀ᵐ x ∂μ, (K x).map Prod.snd = η)
    (hcov : ∀ n : ℤ, ∀ᵐ x ∂μ,
      K (integerIterate T (a * n) x) =
        (K x).map (Prod.map (integerIterate T (a * n)) (integerIterate R n)))
    (hU : MeasurePreserving (integerMeasurableEquiv T a) μ μ)
    (hR : Ergodic R η)
    (hγ : Ergodic ((integerMeasurableEquiv T a).prodCongr (integerMeasurableEquiv T a))
      (ConditionalJoinings.relativeJoining μ μ π π))
    {f : X → ℝ} {g : W → ℝ}
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C)
    (hg : MemLp g 2 η)
    (hk : OrthogonalToEigenfunctions η R (fun w => (g w : ℂ))) :
    (kernelAverage_product_memLp μ η K hglob hf hgsm hbound hg).toLp
        (kernelAverage K (fun yw : X × W => f yw.1 * g yw.2)) ∈
      besselClosure μ π T a := by
  let : Nonempty W := nonempty_of_isProbabilityMeasure η
  have hgc : MemLp (fun w => (g w : ℂ)) 2 η := hg.ofReal
  have hkLp : OrthogonalToEigenfunctions η R (hgc.toLp (fun w => (g w : ℂ))) := by
    intro ζ v hζ hv heig
    calc
      (∫ w, hgc.toLp (fun w => (g w : ℂ)) w * star (v w) ∂η) =
          ∫ w, (g w : ℂ) * star (v w) ∂η := by
        apply integral_congr_ae
        filter_upwards [hgc.coeFn_toLp] with w hw
        rw [hw]
      _ = 0 := hk ζ v hζ hv heig
  obtain ⟨gs, hs, hks, v, hvb, hvlim⟩ :=
    exists_singular_bessel_approximation_orthogonal η R hR.toMeasurePreserving
      (hgc.toLp (fun w => (g w : ℂ))) hkLp
  have hgs : MemLp (fun w => (gs w).re) 2 η := (Lp.memLp gs).re
  have hgssm : StronglyMeasurable (fun w => (gs w).re) :=
    Complex.continuous_re.comp_stronglyMeasurable (Lp.stronglyMeasurable gs)
  have hv (n : ℕ) : MemLp (fun w => (v n w).re) 2 η := (Lp.memLp (v n)).re
  have hvsm (n : ℕ) : StronglyMeasurable (fun w => (v n w).re) :=
    Complex.continuous_re.comp_stronglyMeasurable (Lp.stronglyMeasurable (v n))
  have hreal := real_bessel_approximation_of_complex η R hg gs v hvb hvlim
  have hfibre := JoiningDisintegration.kernel_comp_conditionalLaw_product
    μ η π hπ K hglob hfst
  have hRone : integerIterate R (1 : ℤ) = (R : W → W) := by
    change integerIterate R (1 : ℕ) = (R : W → W)
    rw [integerIterate_ofNat, Function.iterate_one]
  have hcovone : ∀ᵐ x ∂μ,
      K (integerMeasurableEquiv T a x) =
        (K x).map (Prod.map (integerMeasurableEquiv T a) R) := by
    simpa only [coe_integerMeasurableEquiv, mul_one, hRone] using hcov 1
  have hsingular := conditionalKernelAverage_re_singular_ae_zero
    μ π hπ η K hglob hfst hsnd (integerMeasurableEquiv T a) R
    hU hR hγ hcovone f gs hf (Lp.stronglyMeasurable gs) C hC hbound
    (Lp.memLp gs) hs hks
  have hbessel (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
      SequenceBesselBound η (orbitSequence R 1 (fun w => (v n w).re)) D :=
    ⟨((n + 1 : ℕ) : ℝ), Nat.cast_nonneg _, hreal.1 n⟩
  have hac := kernelAverage_mem_besselClosure_of_bessel_approximation
    μ π hπ T a R η K hglob hfibre hcov hf (hgsm.sub hgssm)
    hC hbound (hg.sub hgs) (fun n w => (v n w).re) hvsm hv hbessel hreal.2
  have hsub := kernelAverage_product_sub_ae μ η K hglob hf hgsm hgssm hbound hg hgs
  have heq :
      kernelAverage K (fun yw : X × W => f yw.1 * (g yw.2 - (gs yw.2).re)) =ᵐ[μ]
        kernelAverage K (fun yw : X × W => f yw.1 * g yw.2) := by
    filter_upwards [hsub, hsingular] with x hx hxs
    simpa only [Pi.sub_apply, hxs, Pi.zero_apply, sub_zero] using hx
  rwa [(kernelAverage_product_memLp μ η K hglob hf (hgsm.sub hgssm)
    hbound (hg.sub hgs)).toLp_congr
      (kernelAverage_product_memLp μ η K hglob hf hgsm hbound hg) heq] at hac

end LinearPointwiseFull.ErgodicConditionalSpectral

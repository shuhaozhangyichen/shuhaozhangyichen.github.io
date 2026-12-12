module

public import LinearPointwiseFull.SpectralSquareSingular
public import LinearPointwiseFull.KernelBesselClosure
public import LinearPointwiseFull.JoiningDisintegration

/-!
# The spectral transfer on one ergodic component

The singular and absolutely-continuous steps are now composed.  The remaining
spectral input is explicit: a singular, Kronecker-orthogonal summand and an
actual L2 approximation of the complementary summand by ordinary Bessel
orbit vectors.  Neither this decomposition nor the manuscript's full square
lemma is introduced as an axiom here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.KernelBesselClosure
open LinearPointwiseFull.SpectralSquareSingular

namespace LinearPointwiseFull.ConditionalSquareTransfer

variable {X Z W : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace W]
  [StandardBorelSpace X] [StandardBorelSpace Z] [StandardBorelSpace W]
  [Nonempty X] [Nonempty Z]

theorem kernelAverage_mem_besselClosure_of_spectral_approximation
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
    {f : X → ℝ} {g gs : W → ℝ}
    (hf : StronglyMeasurable f) (hgsm : StronglyMeasurable g)
    (hgssm : StronglyMeasurable gs)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C)
    (hg : MemLp g 2 η) (hgs : MemLp gs 2 η)
    (hs : SingularSpectralVector η R (fun w => (gs w : ℂ)))
    (hk : OrthogonalToEigenfunctions η R (fun w => (gs w : ℂ)))
    (v : ℕ → W → ℝ) (hvsm : ∀ n, StronglyMeasurable (v n))
    (hv : ∀ n, MemLp (v n) 2 η)
    (hbessel : ∀ n, ∃ D : ℝ, 0 ≤ D ∧
      SequenceBesselBound η (orbitSequence R 1 (v n)) D)
    (hlimit : Tendsto (fun n => (hv n).toLp (v n)) atTop
      (𝓝 ((hg.sub hgs).toLp (g - gs)))) :
    (kernelAverage_product_memLp μ η K hglob hf hgsm hbound hg).toLp
        (kernelAverage K (fun yw : X × W => f yw.1 * g yw.2)) ∈
      besselClosure μ π T a := by
  let : Nonempty W := nonempty_of_isProbabilityMeasure η
  have hfibre := JoiningDisintegration.kernel_comp_conditionalLaw_product
    μ η π hπ K hglob hfst
  have hRone : integerIterate R (1 : ℤ) = (R : W → W) := by
    change integerIterate R (1 : ℕ) = (R : W → W)
    rw [integerIterate_ofNat, Function.iterate_one]
  have hcovone : ∀ᵐ x ∂μ,
      K (integerMeasurableEquiv T a x) =
        (K x).map (Prod.map (integerMeasurableEquiv T a) R) := by
    simpa only [coe_integerMeasurableEquiv, mul_one, hRone] using hcov 1
  have hsingular := conditionalKernelAverage_singular_ae_zero
    μ π hπ η K hglob hfst hsnd (integerMeasurableEquiv T a) R
    hU hR hγ hcovone f gs hf hgssm C hC hbound hgs hs hk
  have hac := kernelAverage_mem_besselClosure_of_bessel_approximation
    μ π hπ T a R η K hglob hfibre hcov hf (hgsm.sub hgssm)
    hC hbound (hg.sub hgs) v hvsm hv hbessel hlimit
  have hsub := kernelAverage_product_sub_ae μ η K hglob hf hgsm hgssm hbound hg hgs
  have heq :
      kernelAverage K (fun yw : X × W => f yw.1 * (g yw.2 - gs yw.2)) =ᵐ[μ]
        kernelAverage K (fun yw : X × W => f yw.1 * g yw.2) := by
    filter_upwards [hsub, hsingular] with x hx hxs
    simpa only [Pi.sub_apply, hxs, Pi.zero_apply, sub_zero] using hx
  rwa [(kernelAverage_product_memLp μ η K hglob hf (hgsm.sub hgssm)
    hbound (hg.sub hgs)).toLp_congr
      (kernelAverage_product_memLp μ η K hglob hf hgsm hbound hg) heq] at hac

end LinearPointwiseFull.ConditionalSquareTransfer

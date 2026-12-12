module

public import LinearPointwiseFull.RealSpectralFamily
public import LinearPointwiseFull.ConditionalJoinings
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Conditional integral Gram matrices and actual real L² vectors

This module starts with measurable bounded real functions and an actual Markov
kernel. It identifies the integral Gram matrix with the Gram matrix in L² of
each kernel measure. For the regular conditional distribution over a factor,
the globally measurable finite-sum representative agrees almost everywhere on
almost every fibre with the actual Hilbert-space spectral projection.
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal ProbabilityTheory BigOperators InnerProductSpace

namespace LinearPointwiseFull.ConditionalSpectralFamily

open RealSpectralFamily

variable {X Z ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [Fintype ι] [DecidableEq ι]

/-- The real Gram matrix formed by integrating actual function representatives. -/
@[expose] noncomputable def kernelGram (κ : Kernel Z X) (u : ι → X → ℝ)
    (z : Z) : Matrix ι ι ℝ := fun i j => ∫ x, u i x * u j x ∂κ z

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_kernelGram_entry (κ : Kernel Z X) (u : ι → X → ℝ)
    (hu : ∀ i, Measurable (u i)) (i j : ι) :
    Measurable (fun z => kernelGram κ u z i j) := by
  exact ((hu i).mul (hu j)).stronglyMeasurable.integral_kernel.measurable

omit [Fintype ι] [DecidableEq ι] in
theorem memLp_kernel_input (κ : Kernel Z X) [IsMarkovKernel κ]
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hb : ∀ i x, ‖u i x‖ ≤ 1) (z : Z) (i : ι) : MemLp (u i) 2 (κ z) :=
  MemLp.of_bound (hu i).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hb i))

/-- Each bounded function, as an actual vector in the fibre L² space. -/
@[expose] noncomputable def kernelVector (κ : Kernel Z X) [IsMarkovKernel κ]
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hb : ∀ i x, ‖u i x‖ ≤ 1) (z : Z) (i : ι) : Lp ℝ 2 (κ z) :=
  (memLp_kernel_input κ u hu hb z i).toLp (u i)

omit [Fintype ι] [DecidableEq ι] in
theorem kernelVector_ae (κ : Kernel Z X) [IsMarkovKernel κ]
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hb : ∀ i x, ‖u i x‖ ≤ 1) (z : Z) (i : ι) :
    (kernelVector κ u hu hb z i : X → ℝ) =ᵐ[κ z] u i :=
  (memLp_kernel_input κ u hu hb z i).coeFn_toLp

omit [Fintype ι] [DecidableEq ι] in
theorem norm_kernelVector_le_one (κ : Kernel Z X) [IsMarkovKernel κ]
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hb : ∀ i x, ‖u i x‖ ≤ 1) (z : Z) (i : ι) :
    ‖kernelVector κ u hu hb z i‖ ≤ 1 := by
  have hbound : ∀ᵐ x ∂κ z, ‖kernelVector κ u hu hb z i x‖ ≤ 1 := by
    filter_upwards [kernelVector_ae κ u hu hb z i] with x hx
    simpa only [hx] using hb i x
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 1) hbound

omit [Fintype ι] [DecidableEq ι] in
/-- The conditional integral matrix is exactly the Gram matrix of the L² vectors. -/
theorem kernelGram_eq_gram (κ : Kernel Z X) [IsMarkovKernel κ]
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hb : ∀ i x, ‖u i x‖ ≤ 1) (z : Z) :
    kernelGram κ u z = Matrix.gram ℝ (kernelVector κ u hu hb z) := by
  ext i j
  rw [Matrix.gram_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernelVector_ae κ u hu hb z i, kernelVector_ae κ u hu hb z j] with x hi hj
  simp [hi, hj, mul_comm]

omit [DecidableEq ι] in
theorem kernelGram_posSemidef (κ : Kernel Z X) [IsMarkovKernel κ]
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hb : ∀ i x, ‖u i x‖ ≤ 1) (z : Z) : (kernelGram κ u z).PosSemidef := by
  rw [kernelGram_eq_gram κ u hu hb z]
  exact Matrix.posSemidef_gram ℝ _

theorem measurable_kernelSpectralProjection (κ : Kernel Z X) [IsMarkovKernel κ]
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hb : ∀ i x, ‖u i x‖ ≤ 1) (c : ℝ) :
    Measurable (fun z => spectralProjection c (kernelGram κ u z)) :=
  measurable_spectralProjection_of_entries _ (measurable_kernelGram_entry κ u hu)
    (fun z => (kernelGram_posSemidef κ u hu hb z).isHermitian) c

omit [DecidableEq ι] in
/-- Finite sums in L² have the expected pointwise finite-sum representatives. -/
theorem transform_kernelVector_ae (κ : Kernel Z X) [IsMarkovKernel κ]
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hb : ∀ i x, ‖u i x‖ ≤ 1) (z : Z) (M : Matrix ι ι ℝ) (j : ι) :
    ⇑(transform (H := Lp ℝ 2 (κ z)) (kernelVector κ u hu hb z) M j) =ᵐ[κ z]
      (fun x => ∑ i, M i j * u i x) := by
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ
    (fun i => M i j • kernelVector κ u hu hb z i)
  have hsmul : ∀ᵐ x ∂κ z, ∀ i,
      (M i j • kernelVector κ u hu hb z i : Lp ℝ 2 (κ z)) x =
        M i j * u i x := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [Lp.coeFn_smul (M i j) (kernelVector κ u hu hb z i),
      kernelVector_ae κ u hu hb z i] with x hx huix
    simpa [huix] using hx
  filter_upwards [hsum, hsmul] with x hx hxi
  change (∑ i, M i j • kernelVector κ u hu hb z i) x = _
  simpa only [hxi] using hx

theorem spectralPart_kernelVector_ae (κ : Kernel Z X) [IsMarkovKernel κ]
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hb : ∀ i x, ‖u i x‖ ≤ 1) (c : ℝ) (z : Z) (j : ι) :
    ⇑(spectralPart (H := Lp ℝ 2 (κ z)) c (kernelVector κ u hu hb z) j) =ᵐ[κ z]
      (fun x => ∑ i, spectralProjection c (kernelGram κ u z) i j * u i x) := by
  rw [kernelGram_eq_gram κ u hu hb z]
  exact transform_kernelVector_ae κ u hu hb z _ j

section Conditional

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

/-- The global real representative constructed from the actual conditional law. -/
@[expose] noncomputable def conditionalSpectralRepresentative
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (u : ι → X → ℝ)
    (c : ℝ) (j : ι) : X → ℝ :=
  projectedRepresentative π u
    (fun z => spectralProjection c (kernelGram (ConditionalJoinings.conditionalLaw μ π) u z)) j

omit [StandardBorelSpace Z] [Nonempty Z] in
theorem measurable_conditionalSpectralRepresentative
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hb : ∀ i x, ‖u i x‖ ≤ 1) (c : ℝ) (j : ι) :
    Measurable (conditionalSpectralRepresentative μ π u c j) :=
  measurable_projectedRepresentative π hπ u hu _
    (measurable_kernelSpectralProjection _ u hu hb c) j

/-- The measurable representative agrees with the genuine fibre L² spectral
projection on almost every fibre. This uses the proved support-on-the-fibre
property of the actual regular conditional distribution. -/
theorem conditionalSpectralRepresentative_ae_fibre
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hb : ∀ i x, ‖u i x‖ ≤ 1) (c : ℝ) (j : ι) :
    ∀ᵐ z ∂μ.map π,
      ⇑(spectralPart (H := Lp ℝ 2 (ConditionalJoinings.conditionalLaw μ π z)) c
        (kernelVector (ConditionalJoinings.conditionalLaw μ π) u hu hb z) j)
        =ᵐ[ConditionalJoinings.conditionalLaw μ π z] conditionalSpectralRepresentative μ π u c j := by
  filter_upwards [ConditionalJoinings.conditionalLaw_ae_fibre μ π hπ] with z hz
  filter_upwards [hz, spectralPart_kernelVector_ae (ConditionalJoinings.conditionalLaw μ π)
    u hu hb c z j] with x hx hproj
  simpa only [conditionalSpectralRepresentative, projectedRepresentative, hx] using hproj

/-- The globally defined representative belongs to the actual conditional L²
space on almost every fibre, and `MemLp.toLp` recovers the constructed Hilbert
spectral projection exactly. -/
theorem conditionalSpectralRepresentative_toLp
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hb : ∀ i x, ‖u i x‖ ≤ 1) (c : ℝ) (j : ι) :
    ∀ᵐ z ∂μ.map π,
      ∃ hmem : MemLp (conditionalSpectralRepresentative μ π u c j) 2
          (ConditionalJoinings.conditionalLaw μ π z),
        hmem.toLp (conditionalSpectralRepresentative μ π u c j) =
          spectralPart c (kernelVector (ConditionalJoinings.conditionalLaw μ π) u hu hb z) j := by
  filter_upwards [conditionalSpectralRepresentative_ae_fibre μ π hπ u hu hb c j] with z hz
  have hmem := (Lp.memLp
    (spectralPart c (kernelVector (ConditionalJoinings.conditionalLaw μ π) u hu hb z) j)).ae_eq hz
  refine ⟨hmem, ?_⟩
  apply Lp.ext
  exact hmem.coeFn_toLp.trans hz.symm

/-- The preceding genuine L² representative has norm at most one on almost
every fibre, as required by the subsequent clipping argument. -/
theorem conditionalSpectralRepresentative_toLp_norm_le_one
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hb : ∀ i x, ‖u i x‖ ≤ 1) (c : ℝ) (j : ι) :
    ∀ᵐ z ∂μ.map π,
      ∃ hmem : MemLp (conditionalSpectralRepresentative μ π u c j) 2
          (ConditionalJoinings.conditionalLaw μ π z),
        ‖hmem.toLp (conditionalSpectralRepresentative μ π u c j)‖ ≤ 1 := by
  filter_upwards [conditionalSpectralRepresentative_toLp μ π hπ u hu hb c j] with z hz
  obtain ⟨hmem, heq⟩ := hz
  refine ⟨hmem, ?_⟩
  rw [heq]
  exact (norm_spectralPart_le c _ j).trans (norm_kernelVector_le_one _ u hu hb z j)

end Conditional

end LinearPointwiseFull.ConditionalSpectralFamily

#print axioms LinearPointwiseFull.ConditionalSpectralFamily.kernelGram_eq_gram
#print axioms LinearPointwiseFull.ConditionalSpectralFamily.measurable_kernelSpectralProjection
#print axioms LinearPointwiseFull.ConditionalSpectralFamily.transform_kernelVector_ae
#print axioms LinearPointwiseFull.ConditionalSpectralFamily.conditionalSpectralRepresentative_ae_fibre
#print axioms LinearPointwiseFull.ConditionalSpectralFamily.conditionalSpectralRepresentative_toLp
#print axioms LinearPointwiseFull.ConditionalSpectralFamily.conditionalSpectralRepresentative_toLp_norm_le_one

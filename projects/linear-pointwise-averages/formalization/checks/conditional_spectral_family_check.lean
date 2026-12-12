import LinearPointwiseFull.ConditionalSpectralFamily

open LinearPointwiseFull.ConditionalSpectralFamily
open MeasureTheory ProbabilityTheory

#check kernelGram_eq_gram
#check transform_kernelVector_ae
#check measurable_conditionalSpectralRepresentative
#check conditionalSpectralRepresentative_ae_fibre
#check conditionalSpectralRepresentative_toLp
#check conditionalSpectralRepresentative_toLp_norm_le_one

example {X Z ι : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (κ : Kernel Z X) (u : ι → X → ℝ) (z : Z) (i j : ι) :
    kernelGram κ u z i j = ∫ x, u i x * u j x ∂κ z := by rfl

#print axioms measurable_kernelGram_entry
#print axioms kernelGram_eq_gram
#print axioms norm_kernelVector_le_one
#print axioms kernelGram_posSemidef
#print axioms measurable_kernelSpectralProjection
#print axioms transform_kernelVector_ae
#print axioms measurable_conditionalSpectralRepresentative
#print axioms conditionalSpectralRepresentative_ae_fibre
#print axioms conditionalSpectralRepresentative_toLp
#print axioms conditionalSpectralRepresentative_toLp_norm_le_one

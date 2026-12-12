import LinearPointwiseFull.SpectralFamily

open LinearPointwiseFull.SpectralFamily
open LinearPointwiseFull.MeasurableSpectralProjection
open scoped BigOperators

#check gram_spectralRemainder
#check inner_spectralPart_original
#check norm_spectralPart_le
#check finrank_span_spectralPart_le
#check spectralPart_eq_starProjection
#check spectral_family_residual_trace_bound
#check measurable_spectralRepresentative

example {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℝ) (u : ι → H) (j : ι) :
    spectralPart c u j = ∑ i, spectralProjection c (Matrix.gram ℂ u) i j • u i := by rfl

#print axioms gram_transform
#print axioms gram_spectralRemainder
#print axioms inner_spectralPart_original
#print axioms norm_spectralPart_le
#print axioms finrank_span_spectralPart_le
#print axioms spectralPart_eq_starProjection
#print axioms spectral_family_residual_trace_bound
#print axioms measurable_spectralRepresentative

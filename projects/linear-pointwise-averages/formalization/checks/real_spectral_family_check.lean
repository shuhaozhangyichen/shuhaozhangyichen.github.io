import LinearPointwiseFull.RealSpectralFamily

open LinearPointwiseFull.RealSpectralFamily
open scoped BigOperators

#check measurable_spectralProjection_of_entries
#check spectralPart_eq_starProjection
#check finrank_span_spectralPart_le
#check gram_spectralRemainder_bound
#check spectral_family_residual_trace_bound
#check measurable_spectralRepresentative

example {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : ℝ) (u : ι → H) (j : ι) :
    spectralPart c u j = ∑ i, spectralProjection c (Matrix.gram ℝ u) i j • u i := by rfl

#print axioms measurable_spectralProjection_of_entries
#print axioms spectralProjection_idempotent
#print axioms spectralPart_eq_starProjection
#print axioms inner_spectralPart_original
#print axioms norm_spectralPart_le
#print axioms finrank_span_spectralPart_le
#print axioms gram_spectralRemainder_bound
#print axioms spectral_family_residual_trace_bound
#print axioms measurable_spectralRepresentative

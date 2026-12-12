import LinearPointwiseFull.MeasurableSpectralProjection

open LinearPointwiseFull.MeasurableSpectralProjection

-- This file checks the exported interface in a fresh importing module.
#check measurable_spectralProjection_of_entries
#check exists_measurable_spectral_truncation
#check finite_gram_spectral_residual_bound

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A : Matrix ι ι ℂ) :
    spectralProjection c A = cfc (fun t : ℝ => if c < t then 1 else 0) A := by
  rfl

#print axioms measurable_spectralProjection_of_entries
#print axioms spectralProjection_idempotent
#print axioms rank_spectralProjection
#print axioms spectralResidual_bound_posSemidef
#print axioms exists_measurable_spectral_truncation
#print axioms finite_gram_spectral_residual_bound

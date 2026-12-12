import LinearPointwiseFull.QuantitativeClipping

open LinearPointwiseFull.QuantitativeClipping

#check exists_clipping_polynomial_degree_sqrt
#check tendsto_log_monomial_count_div_log
#check eventually_monomial_count_le_rpow
#check exists_subpolynomial_clipping_family

example (δ t : ℝ) : clip δ t = min δ⁻¹ (max (-δ⁻¹) t) := by rfl
example (m : ℕ) : rankBudget m = ⌈(1 + Real.log m) ^ (3 / 2 : ℝ)⌉₊ := by rfl

#print axioms lipschitzWith_clip
#print axioms abs_sub_clip_le
#print axioms approximationDegree_sqrt_bound
#print axioms tendsto_log_monomial_count_div_log
#print axioms eventually_monomial_count_le_rpow
#print axioms exists_clipping_polynomial_degree_sqrt
#print axioms exists_subpolynomial_clipping_family

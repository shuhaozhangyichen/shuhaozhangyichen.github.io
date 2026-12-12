module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Tactic
public import LinearPointwiseFull.GramEstimate

/-!
# Measurable spectral truncation of finite Hermitian matrix fields

The strict spectral cutoff is defined by the real continuous functional calculus on
the finite spectrum of each matrix. Its measurability is proved by continuous scalar
ramps, not by an assumption about measurable choices of eigenvectors.
-/

public section

open Filter Matrix Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearPointwiseFull.MeasurableSpectralProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indicator of the open half-line above the threshold. -/
@[expose] noncomputable def thresholdStep (c t : ℝ) : ℝ :=
  if c < t then 1 else 0

/-- Continuous ramps converging to the strict threshold, including at the threshold. -/
@[expose] noncomputable def thresholdRamp (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 ((n : ℝ) * (t - c)))

theorem continuous_thresholdRamp (c : ℝ) (n : ℕ) :
    Continuous (thresholdRamp c n) := by
  unfold thresholdRamp
  fun_prop

/-- At any fixed scalar, the ramps stabilize exactly, a useful finite-spectrum fact. -/
theorem eventually_thresholdRamp_eq (c t : ℝ) :
    ∀ᶠ n : ℕ in atTop, thresholdRamp c n t = thresholdStep c t := by
  by_cases hct : c < t
  · obtain ⟨N, hN⟩ := exists_nat_ge (1 / (t - c))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hprod : 1 ≤ (n : ℝ) * (t - c) := by
      apply (div_le_iff₀ (sub_pos.mpr hct)).mp
      exact hN.trans hcast
    simp only [thresholdStep, ite_eq_left hct, thresholdRamp]
    rw [max_eq_right (le_trans zero_le_one hprod), min_eq_left hprod]
  · filter_upwards [] with n
    have hprod : (n : ℝ) * (t - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr (le_of_not_gt hct))
    simp [thresholdStep, hct, thresholdRamp, max_eq_left hprod]

/-- All scalar functions are continuous on the finite real spectrum of a matrix. -/
theorem continuousOn_real_spectrum (A : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) := by
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

/-- The spectral projection onto eigenvalues strictly greater than `c`. -/
@[expose] noncomputable def spectralProjection (c : ℝ) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ := cfc (thresholdStep c) A

theorem eventually_cfc_thresholdRamp_eq (c : ℝ) (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) :
    ∀ᶠ n : ℕ in atTop, cfc (thresholdRamp c n) A = spectralProjection c A := by
  have heigs : ∀ᶠ n : ℕ in atTop,
      ∀ i : ι, thresholdRamp c n (hA.eigenvalues i) = thresholdStep c (hA.eigenvalues i) :=
    Filter.eventually_all.mpr (fun i => eventually_thresholdRamp_eq c (hA.eigenvalues i))
  filter_upwards [heigs] with n hn
  apply cfc_congr
  intro t ht
  rw [hA.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i, rfl⟩ := ht
  exact hn i

theorem tendsto_cfc_thresholdRamp (c : ℝ) (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) :
    Tendsto (fun n : ℕ => cfc (thresholdRamp c n) A) atTop
      (𝓝 (spectralProjection c A)) := by
  apply tendsto_const_nhds.congr'
  exact Filter.EventuallyEq.symm (eventually_cfc_thresholdRamp_eq c A hA)

/-- Continuous functional calculus is continuous on the Hermitian matrix subspace. -/
theorem continuous_cfc_on_hermitian (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun A : {A : Matrix ι ι ℂ // A.IsHermitian} => cfc f A.1) := by
  exact Continuous.cfc_of_mem_nhdsSet f (s := Set.univ) Filter.univ_mem
    continuous_subtype_val (fun A => A.2.isSelfAdjoint) hf.continuousOn

theorem measurable_cfc_of_continuous {X : Type*} [MeasurableSpace X]
    (A : X → Matrix ι ι ℂ) (hA : Measurable A)
    (hHerm : ∀ x, (A x).IsHermitian) (f : ℝ → ℝ) (hf : Continuous f) :
    Measurable (fun x => cfc f (A x)) := by
  exact (continuous_cfc_on_hermitian f hf).measurable.comp
    (hA.subtype_mk (h := hHerm))

/-- A finite Hermitian matrix field has a measurable strict spectral projection. -/
theorem measurable_spectralProjection {X : Type*} [MeasurableSpace X]
    (A : X → Matrix ι ι ℂ) (hA : Measurable A)
    (hHerm : ∀ x, (A x).IsHermitian) (c : ℝ) :
    Measurable (fun x => spectralProjection c (A x)) := by
  apply measurable_of_tendsto_metrizable
    (fun n => measurable_cfc_of_continuous A hA hHerm (thresholdRamp c n)
      (continuous_thresholdRamp c n))
  exact tendsto_pi_nhds.mpr (fun x => tendsto_cfc_thresholdRamp c (A x) (hHerm x))

/-- Entrywise measurability suffices; no measurable spectral basis is an input. -/
theorem measurable_spectralProjection_of_entries {X : Type*} [MeasurableSpace X]
    (A : X → Matrix ι ι ℂ) (hA : ∀ i j, Measurable (fun x => A x i j))
    (hHerm : ∀ x, (A x).IsHermitian) (c : ℝ) :
    Measurable (fun x => spectralProjection c (A x)) := by
  exact measurable_spectralProjection A
    (Measurable.of_eval (fun i => Measurable.of_eval (hA i))) hHerm c

theorem spectralProjection_isHermitian (c : ℝ) (A : Matrix ι ι ℂ) :
    (spectralProjection c A).IsHermitian := by
  exact IsSelfAdjoint.cfc

theorem spectralProjection_idempotent (c : ℝ) (A : Matrix ι ι ℂ) :
    spectralProjection c A * spectralProjection c A = spectralProjection c A := by
  unfold spectralProjection
  rw [← cfc_mul (thresholdStep c) (thresholdStep c) A
    (continuousOn_real_spectrum A _) (continuousOn_real_spectrum A _)]
  apply cfc_congr
  intro t ht
  simp only [thresholdStep]
  split_ifs <;> norm_num

theorem spectralProjection_commute (c : ℝ) (A : Matrix ι ι ℂ) :
    Commute (spectralProjection c A) A := by
  exact (Commute.refl A).cfc_real (thresholdStep c)

theorem spectralProjection_posSemidef (c : ℝ) (A : Matrix ι ι ℂ) :
    (spectralProjection c A).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply cfc_nonneg
  intro t ht
  simp only [thresholdStep]
  split_ifs <;> norm_num

theorem spectralProjection_le_one (c : ℝ) (A : Matrix ι ι ℂ) :
    spectralProjection c A ≤ 1 := by
  apply cfc_le_one
  intro t ht
  simp only [thresholdStep]
  split_ifs <;> norm_num

/-- The matrix remaining after removing the high-eigenvalue spectral subspace. -/
@[expose] noncomputable def spectralResidual (c : ℝ) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (1 - spectralProjection c A) * A * (1 - spectralProjection c A)

theorem spectralResidual_eq_cfc (c : ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    spectralResidual c A =
      cfc (fun t => (1 - thresholdStep c t) * t * (1 - thresholdStep c t)) A := by
  have hQ : cfc (fun t => 1 - thresholdStep c t) A = 1 - spectralProjection c A := by
    rw [cfc_sub _ _ A (continuousOn_real_spectrum A _) (continuousOn_real_spectrum A _)]
    rw [cfc_const_one ℝ A hA.isSelfAdjoint]
    rfl
  rw [cfc_mul _ _ A (continuousOn_real_spectrum A _) (continuousOn_real_spectrum A _)]
  rw [cfc_mul _ _ A (continuousOn_real_spectrum A _) (continuousOn_real_spectrum A _)]
  rw [hQ, cfc_id' ℝ A hA.isSelfAdjoint]
  rfl

theorem spectralResidual_posSemidef (c : ℝ) (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (spectralResidual c A).PosSemidef := by
  rw [spectralResidual_eq_cfc c A hA.isHermitian]
  apply Matrix.nonneg_iff_posSemidef.mp
  apply cfc_nonneg
  intro t ht
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA.nonneg ht
  simp only [thresholdStep]
  split_ifs <;> simp_all

/-- The low spectral residual is bounded by `c I`; this is the Loewner bound used
in the finite Gram trace estimate. -/
theorem spectralResidual_le_smul_one (c : ℝ) (hc : 0 ≤ c)
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    spectralResidual c A ≤ c • (1 : Matrix ι ι ℂ) := by
  rw [spectralResidual_eq_cfc c A hA]
  have hle : cfc (fun t => (1 - thresholdStep c t) * t * (1 - thresholdStep c t)) A ≤
      algebraMap ℝ (Matrix ι ι ℂ) c := by
    apply cfc_le_algebraMap _ _ A _ (continuousOn_real_spectrum A _) hA.isSelfAdjoint
    intro t ht
    simp only [thresholdStep]
    split_ifs with hct
    · simpa using hc
    · simpa using (le_of_not_gt hct)
  simpa only [Algebra.algebraMap_eq_smul_one] using hle

theorem spectralResidual_bound_posSemidef (c : ℝ) (hc : 0 ≤ c)
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (c • (1 : Matrix ι ι ℂ) - spectralResidual c A).PosSemidef :=
  spectralResidual_le_smul_one c hc A hA

/-- The rank is exactly the number of eigenvalues above the threshold, counted
with their multiplicities. This makes no choice of a parameter-dependent basis. -/
theorem rank_spectralProjection (c : ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (spectralProjection c A).rank = Fintype.card {i // c < hA.eigenvalues i} := by
  classical
  rw [spectralProjection, hA.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  simp [-isUnit_iff_ne_zero, -Unitary.coe_star, Matrix.rank_diagonal, thresholdStep]

theorem trace_cfc_re (f : ℝ → ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (Matrix.trace (cfc f A)).re = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle]
  simp [Matrix.trace_diagonal]

theorem trace_spectralProjection_re (c : ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (Matrix.trace (spectralProjection c A)).re = (spectralProjection c A).rank := by
  classical
  rw [spectralProjection, trace_cfc_re _ A hA]
  change (∑ i, thresholdStep c (hA.eigenvalues i)) = ((spectralProjection c A).rank : ℝ)
  rw [rank_spectralProjection c A hA]
  simp [thresholdStep, Fintype.card_subtype]

/-- For a positive matrix, the removed rank is controlled by its trace. -/
theorem threshold_mul_rank_le_trace (c : ℝ) (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    c * ((spectralProjection c A).rank : ℝ) ≤ (Matrix.trace A).re := by
  have hle : c • spectralProjection c A ≤ A := by
    have hspec : ∀ t ∈ spectrum ℝ A, c * thresholdStep c t ≤ t := by
      intro t ht
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA.nonneg ht
      simp only [thresholdStep]
      split_ifs with hct
      · simpa using le_of_lt hct
      · simpa using ht0
    have hfc := cfc_mono hspec (continuousOn_real_spectrum A _) (continuousOn_real_spectrum A _)
    rw [cfc_const_mul c (thresholdStep c) A (continuousOn_real_spectrum A _),
      cfc_id' ℝ A hA.isHermitian.isSelfAdjoint] at hfc
    exact hfc
  have htrace : 0 ≤ (Matrix.trace (A - c • spectralProjection c A)).re :=
    (RCLike.nonneg_iff.mp hle.trace_nonneg).1
  rw [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re,
    trace_spectralProjection_re c A hA.isHermitian] at htrace
  exact sub_nonneg.mp htrace

theorem rank_spectralProjection_le_trace_div (c : ℝ) (hc : 0 < c)
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    ((spectralProjection c A).rank : ℝ) ≤ (Matrix.trace A).re / c := by
  apply (le_div_iff₀ hc).mpr
  simpa only [mul_comm] using threshold_mul_rank_le_trace c A hA

/-- At threshold `m/r`, a trace bound of `m` leaves at most `r` dimensions. -/
theorem rank_spectralProjection_le_nat {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (htrace : (Matrix.trace A).re ≤ (m : ℝ)) :
    (spectralProjection ((m : ℝ) / (r : ℝ)) A).rank ≤ r := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hscaled : ((m : ℝ) / (r : ℝ)) *
      ((spectralProjection ((m : ℝ) / (r : ℝ)) A).rank : ℝ) ≤
      ((m : ℝ) / (r : ℝ)) * (r : ℝ) := by
    calc
      _ ≤ (Matrix.trace A).re := threshold_mul_rank_le_trace _ A hA
      _ ≤ (m : ℝ) := htrace
      _ = _ := (div_mul_cancel₀ (m : ℝ) (ne_of_gt hr')).symm
  exact_mod_cast le_of_mul_le_mul_left hscaled (div_pos hm' hr')

theorem measurable_spectralResidual {X : Type*} [MeasurableSpace X]
    (A : X → Matrix ι ι ℂ) (hA : Measurable A)
    (hHerm : ∀ x, (A x).IsHermitian) (c : ℝ) :
    Measurable (fun x => spectralResidual c (A x)) := by
  have hP := measurable_spectralProjection A hA hHerm c
  exact ((measurable_const.sub hP).mul hA).mul (measurable_const.sub hP)

/-- A complete measurable finite-matrix truncation interface. The hypotheses
are entrywise measurability, positivity, and a trace bound; existence of the
projection and all of its properties are conclusions. -/
theorem exists_measurable_spectral_truncation {X : Type*} [MeasurableSpace X]
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : X → Matrix ι ι ℂ) (hA : ∀ i j, Measurable (fun x => A x i j))
    (hpos : ∀ x, (A x).PosSemidef)
    (htrace : ∀ x, (Matrix.trace (A x)).re ≤ (m : ℝ)) :
    ∃ P : X → Matrix ι ι ℂ, Measurable P ∧ ∀ x,
      (P x).IsHermitian ∧ P x * P x = P x ∧ (P x).rank ≤ r ∧
      Commute (P x) (A x) ∧
      ((1 - P x) * A x * (1 - P x)).PosSemidef ∧
      (((m : ℝ) / (r : ℝ)) • (1 : Matrix ι ι ℂ) -
        (1 - P x) * A x * (1 - P x)).PosSemidef := by
  refine ⟨fun x => spectralProjection ((m : ℝ) / (r : ℝ)) (A x),
    measurable_spectralProjection_of_entries A hA (fun x => (hpos x).isHermitian) _, ?_⟩
  intro x
  exact ⟨spectralProjection_isHermitian _ _, spectralProjection_idempotent _ _,
    rank_spectralProjection_le_nat hm hr (A x) (hpos x) (htrace x),
    spectralProjection_commute _ _, spectralResidual_posSemidef _ _ (hpos x),
    spectralResidual_bound_posSemidef _
      (le_of_lt (div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hr))) _ (hpos x).isHermitian⟩

/-- The spectral construction supplies the Gram bound itself; the residual
Loewner bound is proved here rather than left as an assumption. -/
theorem finite_gram_spectral_residual_bound {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A B : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hdiag : ∀ i, (B i i).re ≤ 1) :
    (Matrix.trace (spectralResidual ((m : ℝ) / (r : ℝ)) A * B)).re / (m : ℝ) ^ 2 ≤
      1 / (r : ℝ) := by
  apply GramEstimate.finite_gram_residual_bound hm hr hB
    (spectralResidual_bound_posSemidef _
      (le_of_lt (div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hr))) A hA) hdiag

end LinearPointwiseFull.MeasurableSpectralProjection

#print axioms LinearPointwiseFull.MeasurableSpectralProjection.measurable_spectralProjection_of_entries
#print axioms LinearPointwiseFull.MeasurableSpectralProjection.spectralProjection_idempotent
#print axioms LinearPointwiseFull.MeasurableSpectralProjection.spectralResidual_bound_posSemidef
#print axioms LinearPointwiseFull.MeasurableSpectralProjection.rank_spectralProjection_le_trace_div
#print axioms LinearPointwiseFull.MeasurableSpectralProjection.exists_measurable_spectral_truncation
#print axioms LinearPointwiseFull.MeasurableSpectralProjection.finite_gram_spectral_residual_bound

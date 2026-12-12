module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Real measurable spectral truncation and actual Hilbert-space families

The strict spectral cutoff is defined by the real continuous functional calculus on
the finite spectrum of each matrix. Its measurability is proved by continuous scalar
ramps, not by an assumption about measurable choices of eigenvectors.

All coefficient matrices and all Hilbert-space scalars in this module are real.
Thus the projected function representatives are genuinely real functions; no
preservation-of-reality assumption or complexification is used. The separate
complex interfaces remain unchanged.
-/

public section

open Filter Matrix Topology
open scoped Matrix.Norms.L2Operator MatrixOrder

namespace LinearPointwiseFull.RealSpectralFamily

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
theorem continuousOn_real_spectrum (A : Matrix ι ι ℝ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) := by
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

/-- The spectral projection onto eigenvalues strictly greater than `c`. -/
@[expose] noncomputable def spectralProjection (c : ℝ) (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ := cfc (thresholdStep c) A

theorem eventually_cfc_thresholdRamp_eq (c : ℝ) (A : Matrix ι ι ℝ)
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

theorem tendsto_cfc_thresholdRamp (c : ℝ) (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) :
    Tendsto (fun n : ℕ => cfc (thresholdRamp c n) A) atTop
      (𝓝 (spectralProjection c A)) := by
  apply tendsto_const_nhds.congr'
  exact Filter.EventuallyEq.symm (eventually_cfc_thresholdRamp_eq c A hA)

/-- Continuous functional calculus is continuous on the Hermitian matrix subspace. -/
theorem continuous_cfc_on_hermitian (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun A : {A : Matrix ι ι ℝ // A.IsHermitian} => cfc f A.1) := by
  exact Continuous.cfc_of_mem_nhdsSet f (s := Set.univ) Filter.univ_mem
    continuous_subtype_val (fun A => A.2.isSelfAdjoint) hf.continuousOn

theorem measurable_cfc_of_continuous {X : Type*} [MeasurableSpace X]
    (A : X → Matrix ι ι ℝ) (hA : Measurable A)
    (hHerm : ∀ x, (A x).IsHermitian) (f : ℝ → ℝ) (hf : Continuous f) :
    Measurable (fun x => cfc f (A x)) := by
  exact (continuous_cfc_on_hermitian f hf).measurable.comp
    (hA.subtype_mk (h := hHerm))

/-- A finite real symmetric matrix field has a measurable strict spectral projection. -/
theorem measurable_spectralProjection {X : Type*} [MeasurableSpace X]
    (A : X → Matrix ι ι ℝ) (hA : Measurable A)
    (hHerm : ∀ x, (A x).IsHermitian) (c : ℝ) :
    Measurable (fun x => spectralProjection c (A x)) := by
  apply measurable_of_tendsto_metrizable
    (fun n => measurable_cfc_of_continuous A hA hHerm (thresholdRamp c n)
      (continuous_thresholdRamp c n))
  exact tendsto_pi_nhds.mpr (fun x => tendsto_cfc_thresholdRamp c (A x) (hHerm x))

/-- Entrywise measurability suffices; no measurable spectral basis is an input. -/
theorem measurable_spectralProjection_of_entries {X : Type*} [MeasurableSpace X]
    (A : X → Matrix ι ι ℝ) (hA : ∀ i j, Measurable (fun x => A x i j))
    (hHerm : ∀ x, (A x).IsHermitian) (c : ℝ) :
    Measurable (fun x => spectralProjection c (A x)) := by
  exact measurable_spectralProjection A
    (Measurable.of_eval (fun i => Measurable.of_eval (hA i))) hHerm c

theorem spectralProjection_isHermitian (c : ℝ) (A : Matrix ι ι ℝ) :
    (spectralProjection c A).IsHermitian := by
  exact IsSelfAdjoint.cfc

theorem spectralProjection_idempotent (c : ℝ) (A : Matrix ι ι ℝ) :
    spectralProjection c A * spectralProjection c A = spectralProjection c A := by
  unfold spectralProjection
  rw [← cfc_mul (thresholdStep c) (thresholdStep c) A
    (continuousOn_real_spectrum A _) (continuousOn_real_spectrum A _)]
  apply cfc_congr
  intro t ht
  simp only [thresholdStep]
  split_ifs <;> norm_num

theorem spectralProjection_commute (c : ℝ) (A : Matrix ι ι ℝ) :
    Commute (spectralProjection c A) A := by
  exact (Commute.refl A).cfc_real (thresholdStep c)

theorem spectralProjection_posSemidef (c : ℝ) (A : Matrix ι ι ℝ) :
    (spectralProjection c A).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply cfc_nonneg
  intro t ht
  simp only [thresholdStep]
  split_ifs <;> norm_num

theorem spectralProjection_le_one (c : ℝ) (A : Matrix ι ι ℝ) :
    spectralProjection c A ≤ 1 := by
  apply cfc_le_one
  intro t ht
  simp only [thresholdStep]
  split_ifs <;> norm_num

/-- The matrix remaining after removing the high-eigenvalue spectral subspace. -/
@[expose] noncomputable def spectralResidual (c : ℝ) (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (1 - spectralProjection c A) * A * (1 - spectralProjection c A)

theorem spectralResidual_eq_cfc (c : ℝ) (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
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

theorem spectralResidual_posSemidef (c : ℝ) (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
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
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    spectralResidual c A ≤ c • (1 : Matrix ι ι ℝ) := by
  rw [spectralResidual_eq_cfc c A hA]
  have hle : cfc (fun t => (1 - thresholdStep c t) * t * (1 - thresholdStep c t)) A ≤
      algebraMap ℝ (Matrix ι ι ℝ) c := by
    apply cfc_le_algebraMap _ _ A _ (continuousOn_real_spectrum A _) hA.isSelfAdjoint
    intro t ht
    simp only [thresholdStep]
    split_ifs with hct
    · simpa using hc
    · simpa using (le_of_not_gt hct)
  simpa only [Algebra.algebraMap_eq_smul_one] using hle

theorem spectralResidual_bound_posSemidef (c : ℝ) (hc : 0 ≤ c)
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (c • (1 : Matrix ι ι ℝ) - spectralResidual c A).PosSemidef :=
  spectralResidual_le_smul_one c hc A hA

/-- The rank is exactly the number of eigenvalues above the threshold, counted
with their multiplicities. This makes no choice of a parameter-dependent basis. -/
theorem rank_spectralProjection (c : ℝ) (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (spectralProjection c A).rank = Fintype.card {i // c < hA.eigenvalues i} := by
  classical
  rw [spectralProjection, hA.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  simp [-isUnit_iff_ne_zero, -Unitary.coe_star, Matrix.rank_diagonal, thresholdStep]

theorem trace_cfc (f : ℝ → ℝ) (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (Matrix.trace (cfc f A)) = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle]
  simp [Matrix.trace_diagonal]

theorem trace_spectralProjection (c : ℝ) (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (Matrix.trace (spectralProjection c A)) = (spectralProjection c A).rank := by
  classical
  rw [spectralProjection, trace_cfc _ A hA]
  change (∑ i, thresholdStep c (hA.eigenvalues i)) = ((spectralProjection c A).rank : ℝ)
  rw [rank_spectralProjection c A hA]
  simp [thresholdStep, Fintype.card_subtype]

/-- For a positive matrix, the removed rank is controlled by its trace. -/
theorem threshold_mul_rank_le_trace (c : ℝ) (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
    c * ((spectralProjection c A).rank : ℝ) ≤ (Matrix.trace A) := by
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
  have htrace : 0 ≤ (Matrix.trace (A - c • spectralProjection c A)) :=
    hle.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    trace_spectralProjection c A hA.isHermitian] at htrace
  exact sub_nonneg.mp htrace

theorem rank_spectralProjection_le_trace_div (c : ℝ) (hc : 0 < c)
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
    ((spectralProjection c A).rank : ℝ) ≤ (Matrix.trace A) / c := by
  apply (le_div_iff₀ hc).mpr
  simpa only [mul_comm] using threshold_mul_rank_le_trace c A hA

/-- At threshold `m/r`, a trace bound of `m` leaves at most `r` dimensions. -/
theorem rank_spectralProjection_le_nat {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    (htrace : (Matrix.trace A) ≤ (m : ℝ)) :
    (spectralProjection ((m : ℝ) / (r : ℝ)) A).rank ≤ r := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hscaled : ((m : ℝ) / (r : ℝ)) *
      ((spectralProjection ((m : ℝ) / (r : ℝ)) A).rank : ℝ) ≤
      ((m : ℝ) / (r : ℝ)) * (r : ℝ) := by
    calc
      _ ≤ (Matrix.trace A) := threshold_mul_rank_le_trace _ A hA
      _ ≤ (m : ℝ) := htrace
      _ = _ := (div_mul_cancel₀ (m : ℝ) (ne_of_gt hr')).symm
  exact_mod_cast le_of_mul_le_mul_left hscaled (div_pos hm' hr')

theorem measurable_spectralResidual {X : Type*} [MeasurableSpace X]
    (A : X → Matrix ι ι ℝ) (hA : Measurable A)
    (hHerm : ∀ x, (A x).IsHermitian) (c : ℝ) :
    Measurable (fun x => spectralResidual c (A x)) := by
  have hP := measurable_spectralProjection A hA hHerm c
  exact ((measurable_const.sub hP).mul hA).mul (measurable_const.sub hP)

/-- A complete measurable finite-matrix truncation interface. The hypotheses
are entrywise measurability, positivity, and a trace bound; existence of the
projection and all of its properties are conclusions. -/
theorem exists_measurable_spectral_truncation {X : Type*} [MeasurableSpace X]
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : X → Matrix ι ι ℝ) (hA : ∀ i j, Measurable (fun x => A x i j))
    (hpos : ∀ x, (A x).PosSemidef)
    (htrace : ∀ x, (Matrix.trace (A x)) ≤ (m : ℝ)) :
    ∃ P : X → Matrix ι ι ℝ, Measurable P ∧ ∀ x,
      (P x).IsHermitian ∧ P x * P x = P x ∧ (P x).rank ≤ r ∧
      Commute (P x) (A x) ∧
      ((1 - P x) * A x * (1 - P x)).PosSemidef ∧
      (((m : ℝ) / (r : ℝ)) • (1 : Matrix ι ι ℝ) -
        (1 - P x) * A x * (1 - P x)).PosSemidef := by
  refine ⟨fun x => spectralProjection ((m : ℝ) / (r : ℝ)) (A x),
    measurable_spectralProjection_of_entries A hA (fun x => (hpos x).isHermitian) _, ?_⟩
  intro x
  exact ⟨spectralProjection_isHermitian _ _, spectralProjection_idempotent _ _,
    rank_spectralProjection_le_nat hm hr (A x) (hpos x) (htrace x),
    spectralProjection_commute _ _, spectralResidual_posSemidef _ _ (hpos x),
    spectralResidual_bound_posSemidef _
      (le_of_lt (div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hr))) _ (hpos x).isHermitian⟩


/-- A real finite Gram pairing of two PSD matrices is nonnegative. -/
theorem trace_mul_nonneg {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ Matrix.trace (A * B) := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.trace_mul_cycle']
  simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
    (hA.mul_mul_conjTranspose_same C).trace_nonneg

/-- The real trace comparison needed for the Hilbert-family residual. -/
theorem trace_mul_le_of_posSemidef_sub {A B : Matrix ι ι ℝ} {c : ℝ}
    (hB : B.PosSemidef) (hbound : (c • (1 : Matrix ι ι ℝ) - A).PosSemidef) :
    Matrix.trace (A * B) ≤ c * Matrix.trace B := by
  have h := trace_mul_nonneg hbound hB
  have hcalc : Matrix.trace ((c • (1 : Matrix ι ι ℝ) - A) * B) =
      c * Matrix.trace B - Matrix.trace (A * B) := by
    simp [sub_mul, Matrix.trace_sub, Matrix.trace_smul]
  rw [hcalc] at h
  exact sub_nonneg.mp h

omit [DecidableEq ι] in
theorem trace_le_card_of_diagonal_le_one {B : Matrix ι ι ℝ}
    (hdiag : ∀ i, B i i ≤ 1) : Matrix.trace B ≤ (Fintype.card ι : ℝ) := by
  calc
    Matrix.trace B = ∑ i, B i i := rfl
    _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _hi => hdiag i
    _ = (Fintype.card ι : ℝ) := by simp

/-- The real spectral construction supplies the full normalized Gram bound. -/
theorem finite_gram_spectral_residual_bound {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A B : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hdiag : ∀ i, B i i ≤ 1) :
    Matrix.trace (spectralResidual ((m : ℝ) / (r : ℝ)) A * B) / (m : ℝ) ^ 2 ≤
      1 / (r : ℝ) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hpair := trace_mul_le_of_posSemidef_sub hB
    (spectralResidual_bound_posSemidef _ (le_of_lt (div_pos hm' hr')) A hA)
  have htrace : Matrix.trace B ≤ (m : ℝ) := by
    simpa using trace_le_card_of_diagonal_le_one hdiag
  apply (div_le_iff₀ (sq_pos_of_pos hm')).mpr
  calc
    Matrix.trace (spectralResidual ((m : ℝ) / (r : ℝ)) A * B) ≤
        ((m : ℝ) / (r : ℝ)) * Matrix.trace B := hpair
    _ ≤ ((m : ℝ) / (r : ℝ)) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left htrace (le_of_lt (div_pos hm' hr'))
    _ = (1 / (r : ℝ)) * (m : ℝ) ^ 2 := by ring

open scoped BigOperators InnerProductSpace

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Apply a coefficient matrix by taking its columns as finite combinations. -/
@[expose] noncomputable def transform (u : ι → H) (M : Matrix ι ι ℝ) (j : ι) : H :=
  ∑ i, M i j • u i

/-- The part removed from each input vector by `transform`. -/
@[expose] noncomputable def residual (u : ι → H) (P : Matrix ι ι ℝ) (j : ι) : H :=
  u j - transform u P j

omit [DecidableEq ι] in
theorem inner_transform (u : ι → H) (M N : Matrix ι ι ℝ) (i j : ι) :
    ⟪transform u M i, transform u N j⟫_ℝ = (Mᴴ * Matrix.gram ℝ u * N) i j := by
  unfold transform
  rw [← Matrix.star_dotProduct_gram_mulVec, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply]

omit [DecidableEq ι] in
theorem gram_transform (u : ι → H) (M : Matrix ι ι ℝ) :
    Matrix.gram ℝ (transform u M) = Mᴴ * Matrix.gram ℝ u * M := by
  ext i j
  exact inner_transform u M M i j

theorem transform_one (u : ι → H) : transform u (1 : Matrix ι ι ℝ) = u := by
  ext j
  simp [transform, Matrix.one_apply]

omit [DecidableEq ι] in
theorem transform_sub (u : ι → H) (M N : Matrix ι ι ℝ) :
    transform u (M - N) = transform u M - transform u N := by
  ext j
  simp [transform, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem residual_eq_transform (u : ι → H) (P : Matrix ι ι ℝ) :
    residual u P = transform u (1 - P) := by
  rw [transform_sub, transform_one]
  rfl

theorem gram_residual (u : ι → H) (P : Matrix ι ι ℝ) (hP : P.IsHermitian) :
    Matrix.gram ℝ (residual u P) = (1 - P) * Matrix.gram ℝ u * (1 - P) := by
  rw [residual_eq_transform, gram_transform, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, hP.eq]

theorem inner_transform_residual (u : ι → H) (P : Matrix ι ι ℝ)
    (hP : P.IsHermitian) (hidem : P * P = P) (hcomm : Commute P (Matrix.gram ℝ u))
    (i j : ι) : ⟪transform u P i, residual u P j⟫_ℝ = 0 := by
  rw [residual_eq_transform, inner_transform]
  have hmul : P * Matrix.gram ℝ u * P = P * Matrix.gram ℝ u := by
    calc
      _ = P * (Matrix.gram ℝ u * P) := Matrix.mul_assoc _ _ _
      _ = P * (P * Matrix.gram ℝ u) := by rw [hcomm.eq]
      _ = (P * P) * Matrix.gram ℝ u := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hidem]
  rw [hP.eq, mul_sub, mul_one, hmul, sub_self]
  rfl

theorem inner_transform_original (u : ι → H) (P : Matrix ι ι ℝ)
    (hP : P.IsHermitian) (hidem : P * P = P) (hcomm : Commute P (Matrix.gram ℝ u))
    (j : ι) : ⟪transform u P j, u j⟫_ℝ = (‖transform u P j‖ : ℝ) ^ 2 := by
  have h := inner_transform_residual u P hP hidem hcomm j j
  change ⟪transform u P j, u j - transform u P j⟫_ℝ = 0 at h
  rw [inner_sub_right, sub_eq_zero] at h
  exact h.trans (inner_self_eq_norm_sq_to_K (transform u P j))

theorem norm_transform_le (u : ι → H) (P : Matrix ι ι ℝ)
    (hP : P.IsHermitian) (hidem : P * P = P) (hcomm : Commute P (Matrix.gram ℝ u))
    (j : ι) : ‖transform u P j‖ ≤ ‖u j‖ := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (transform u P j) (residual u P j) (inner_transform_residual u P hP hidem hcomm j j)
  have hsum : transform u P j + residual u P j = u j := by simp [residual]
  rw [hsum] at h
  nlinarith [sq_nonneg ‖residual u P j‖, norm_nonneg (transform u P j), norm_nonneg (u j)]

omit [DecidableEq ι] in
theorem finrank_span_transform_le_rank (u : ι → H) (P : Matrix ι ι ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (transform u P))) ≤ P.rank := by
  rw [Matrix.rank_eq_finrank_span_cols]
  change Module.finrank ℝ
    (Submodule.span ℝ (Set.range ((Fintype.linearCombination ℝ u) ∘ P.col))) ≤ _
  rw [Set.range_comp, ← Submodule.map_span]
  exact Submodule.finrank_map_le (Fintype.linearCombination ℝ u)
    (Submodule.span ℝ (Set.range P.col))

/-- The finite-dimensional subspace generated by the transformed family. -/
@[expose] noncomputable def transformedSpan (u : ι → H) (P : Matrix ι ι ℝ) :
    Submodule ℝ H := Submodule.span ℝ (Set.range (transform u P))

noncomputable instance transformedSpan_finiteDimensional (u : ι → H) (P : Matrix ι ι ℝ) :
    FiniteDimensional ℝ (transformedSpan u P) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The finite combination is the genuine orthogonal projection of the
original vector onto the span generated by the projected family. -/
theorem starProjection_original (u : ι → H) (P : Matrix ι ι ℝ)
    (hP : P.IsHermitian) (hidem : P * P = P) (hcomm : Commute P (Matrix.gram ℝ u))
    (j : ι) : (transformedSpan u P).starProjection (u j) = transform u P j := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.subset_span ⟨j, rfl⟩
  · intro w hw
    change w ∈ Submodule.span ℝ (Set.range (transform u P)) at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact inner_eq_zero_symm.mp (inner_transform_residual u P hP hidem hcomm i j)
    | zero => simp
    | add x y hx hy ihx ihy => simp only [inner_add_right, ihx, ihy, add_zero]
    | smul a x hx ih => simp only [inner_smul_right, ih, mul_zero]

/-- The high spectral part of the actual vector family. -/
@[expose] noncomputable def spectralPart (c : ℝ) (u : ι → H) : ι → H :=
  transform u (spectralProjection c (Matrix.gram ℝ u))

/-- The low spectral remainder of the actual vector family. -/
@[expose] noncomputable def spectralRemainder (c : ℝ) (u : ι → H) : ι → H :=
  residual u (spectralProjection c (Matrix.gram ℝ u))

theorem gram_spectralPart (c : ℝ) (u : ι → H) :
    Matrix.gram ℝ (spectralPart c u) =
      spectralProjection c (Matrix.gram ℝ u) * Matrix.gram ℝ u *
        spectralProjection c (Matrix.gram ℝ u) := by
  rw [spectralPart, gram_transform, (spectralProjection_isHermitian _ _).eq]

theorem gram_spectralRemainder (c : ℝ) (u : ι → H) :
    Matrix.gram ℝ (spectralRemainder c u) = spectralResidual c (Matrix.gram ℝ u) := by
  exact gram_residual u _ (spectralProjection_isHermitian _ _)

theorem inner_spectralPart_remainder (c : ℝ) (u : ι → H) (i j : ι) :
    ⟪spectralPart c u i, spectralRemainder c u j⟫_ℝ = 0 :=
  inner_transform_residual u _ (spectralProjection_isHermitian _ _)
    (spectralProjection_idempotent _ _) (spectralProjection_commute _ _) i j

theorem inner_spectralPart_original (c : ℝ) (u : ι → H) (j : ι) :
    ⟪spectralPart c u j, u j⟫_ℝ = (‖spectralPart c u j‖ : ℝ) ^ 2 :=
  inner_transform_original u _ (spectralProjection_isHermitian _ _)
    (spectralProjection_idempotent _ _) (spectralProjection_commute _ _) j

theorem norm_spectralPart_le (c : ℝ) (u : ι → H) (j : ι) :
    ‖spectralPart c u j‖ ≤ ‖u j‖ :=
  norm_transform_le u _ (spectralProjection_isHermitian _ _)
    (spectralProjection_idempotent _ _) (spectralProjection_commute _ _) j

theorem spectralPart_eq_starProjection (c : ℝ) (u : ι → H) (j : ι) :
    spectralPart c u j =
      (transformedSpan u (spectralProjection c (Matrix.gram ℝ u))).starProjection (u j) :=
  (starProjection_original u _ (spectralProjection_isHermitian _ _)
    (spectralProjection_idempotent _ _) (spectralProjection_commute _ _) j).symm

theorem finrank_span_spectralPart_le_of_trace {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (u : ι → H) (htrace : (Matrix.trace (Matrix.gram ℝ u)) ≤ (m : ℝ)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (spectralPart ((m : ℝ) / (r : ℝ)) u))) ≤ r := by
  exact (finrank_span_transform_le_rank u _).trans
    (rank_spectralProjection_le_nat hm hr _ (Matrix.posSemidef_gram ℝ u) htrace)

omit [Fintype ι] [DecidableEq ι] in
theorem gram_diag_le_one (u : ι → H) (hu : ∀ i, ‖u i‖ ≤ 1) (i : ι) :
    (Matrix.gram ℝ u i i) ≤ 1 := by
  have hnorm : ‖u i‖ ^ 2 ≤ 1 := by nlinarith [hu i, norm_nonneg (u i)]
  change inner ℝ (u i) (u i) ≤ 1
  rw [real_inner_self_eq_norm_sq]
  exact hnorm

theorem finrank_span_spectralPart_le {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (u : Fin m → H) (hu : ∀ i, ‖u i‖ ≤ 1) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (spectralPart ((m : ℝ) / (r : ℝ)) u))) ≤ r := by
  apply finrank_span_spectralPart_le_of_trace hm hr
  simpa using trace_le_card_of_diagonal_le_one (gram_diag_le_one u hu)

theorem gram_spectralRemainder_bound (c : ℝ) (hc : 0 ≤ c) (u : ι → H) :
    (c • (1 : Matrix ι ι ℝ) - Matrix.gram ℝ (spectralRemainder c u)).PosSemidef := by
  rw [gram_spectralRemainder]
  exact spectralResidual_bound_posSemidef c hc _ (Matrix.isHermitian_gram ℝ u)

/-- The Gram pairing bound for two actual families of Hilbert-space vectors. -/
theorem spectral_family_residual_trace_bound {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (u : Fin m → H) (b : Fin m → H') (hb : ∀ j, ‖b j‖ ≤ 1) :
    (Matrix.trace (Matrix.gram ℝ (spectralRemainder ((m : ℝ) / (r : ℝ)) u) *
      Matrix.gram ℝ b)) / (m : ℝ) ^ 2 ≤ 1 / (r : ℝ) := by
  rw [gram_spectralRemainder]
  exact finite_gram_spectral_residual_bound hm hr _ _ (Matrix.isHermitian_gram ℝ u)
    (Matrix.posSemidef_gram ℝ b) (gram_diag_le_one b hb)

section Representatives

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- An actual function representative, formed from measurable scalar matrix
coefficients pulled back from the base and the input function representatives. -/
@[expose] noncomputable def projectedRepresentative (π : X → Z)
    (u : ι → X → ℝ) (P : Z → Matrix ι ι ℝ) (j : ι) (x : X) : ℝ :=
  ∑ i, P (π x) i j * u i x

omit [DecidableEq ι] [MeasurableSpace X] [MeasurableSpace Z] in
theorem projectedRepresentative_eq_transform (π : X → Z)
    (u : ι → X → ℝ) (P : Z → Matrix ι ι ℝ) (j : ι) (x : X) :
    projectedRepresentative π u P j x = transform (fun i => u i x) (P (π x)) j := by
  simp only [projectedRepresentative, transform, smul_eq_mul]

omit [DecidableEq ι] in
theorem measurable_projectedRepresentative (π : X → Z) (hπ : Measurable π)
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (P : Z → Matrix ι ι ℝ) (hP : Measurable P) (j : ι) :
    Measurable (projectedRepresentative π u P j) := by
  apply Finset.measurable_sum
  intro i hi
  exact ((hP.eval_matrix).comp hπ).mul (hu i)

/-- Measurable representatives for the constructed spectral part, with the
coefficient matrix obtained from the measurable Gram-matrix field. -/
theorem measurable_spectralRepresentative (π : X → Z) (hπ : Measurable π)
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (Γ : Z → Matrix ι ι ℝ) (hΓ : ∀ i j, Measurable (fun z => Γ z i j))
    (hHerm : ∀ z, (Γ z).IsHermitian) (c : ℝ) (j : ι) :
    Measurable (projectedRepresentative π u (fun z => spectralProjection c (Γ z)) j) :=
  measurable_projectedRepresentative π hπ u hu _
    (measurable_spectralProjection_of_entries Γ hΓ hHerm c) j

theorem measurable_spectralRemainderRepresentative (π : X → Z) (hπ : Measurable π)
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (Γ : Z → Matrix ι ι ℝ) (hΓ : ∀ i j, Measurable (fun z => Γ z i j))
    (hHerm : ∀ z, (Γ z).IsHermitian) (c : ℝ) (j : ι) :
    Measurable (fun x => u j x -
      projectedRepresentative π u (fun z => spectralProjection c (Γ z)) j x) :=
  (hu j).sub (measurable_spectralRepresentative π hπ u hu Γ hΓ hHerm c j)

end Representatives

end LinearPointwiseFull.RealSpectralFamily

#print axioms LinearPointwiseFull.RealSpectralFamily.measurable_spectralProjection_of_entries
#print axioms LinearPointwiseFull.RealSpectralFamily.finrank_span_spectralPart_le
#print axioms LinearPointwiseFull.RealSpectralFamily.spectralPart_eq_starProjection
#print axioms LinearPointwiseFull.RealSpectralFamily.spectral_family_residual_trace_bound
#print axioms LinearPointwiseFull.RealSpectralFamily.measurable_spectralRepresentative

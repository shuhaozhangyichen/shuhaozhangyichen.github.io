module

public import LinearPointwiseFull.ConditionalJoinings
public import LinearPointwiseFull.SignedPowers
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Conditional Bessel vectors and their actual L² closure

This module uses real functions, as in the real-function reduction in the
manuscript. A finite coefficient family is represented by a finite subset of
`ℤ` and a real coefficient function. The Bessel estimate holds on one common
conull base set for every such family, with one finite real constant.

The `MemLp` clause in `SequenceBesselBound` records that the nonnegative
quadratic integral is finite; it prevents the totalized Bochner integral of
a nonintegrable function from being mistaken for a valid Bessel bound.
No structural or spectral theorem is assumed in this module.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal ProbabilityTheory InnerProductSpace

namespace LinearPointwiseFull.ConditionalBessel

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

theorem measurable_integerIterate (T : X ≃ᵐ X) (k : ℤ) :
    Measurable (integerIterate T k) := by
  cases k with
  | ofNat n => exact T.measurable.iterate n
  | negSucc n => exact T.symm.measurable.iterate (n + 1)

/-- Signed powers packaged as genuine bimeasurable equivalences, so the
proved disintegration-equivariance theorem applies directly. -/
def integerMeasurableEquiv (T : X ≃ᵐ X) (k : ℤ) : X ≃ᵐ X where
  toEquiv := (T.toEquiv : Equiv.Perm X) ^ k
  measurable_toFun := by
    rw [← integerIterate_eq_zpow]
    exact measurable_integerIterate T k
  measurable_invFun := by
    change Measurable (⇑((((T.toEquiv : Equiv.Perm X) ^ k)⁻¹ : Equiv.Perm X)))
    rw [← zpow_neg, ← integerIterate_eq_zpow]
    exact measurable_integerIterate T (-k)

@[simp] theorem coe_integerMeasurableEquiv (T : X ≃ᵐ X) (k : ℤ) :
    (integerMeasurableEquiv T k : X → X) = integerIterate T k :=
  (integerIterate_eq_zpow T k).symm

theorem factor_semiconj_integer (π : X → Z) (T : X ≃ᵐ X) (S : Z ≃ᵐ Z)
    (hπ : Function.Semiconj π T S) (k : ℤ) :
    Function.Semiconj π (integerIterate T k) (integerIterate S k) := by
  have hneg : Function.Semiconj π T.symm S.symm := by
    intro x
    have h := congrArg S.symm (hπ (T.symm x))
    simpa using h.symm
  cases k with
  | ofNat n => exact hπ.iterate_right n
  | negSucc n => exact hneg.iterate_right (n + 1)

/-- A genuine finite linear combination of a sequence of functions. -/
def finiteCombination (F : ℤ → X → ℝ) (s : Finset ℤ) (c : ℤ → ℝ) : X → ℝ :=
  fun x => ∑ n ∈ s, c n * F n x

/-- The ordinary Bessel inequality, including finiteness of each quadratic
integral, for a sequence of actual functions on a measure space. -/
def SequenceBesselBound (ρ : Measure X) (F : ℤ → X → ℝ) (C : ℝ) : Prop :=
  ∀ (s : Finset ℤ) (c : ℤ → ℝ),
    MemLp (finiteCombination F s c) 2 ρ ∧
      (∫ x, (finiteCombination F s c x) ^ 2 ∂ρ) ≤ C * ∑ n ∈ s, (c n) ^ 2

theorem sequenceBesselBound_zero (ρ : Measure X) :
    SequenceBesselBound ρ (fun _ _ => 0) 0 := by
  intro s c
  have hzero : finiteCombination (fun (_ : ℤ) (_ : X) => 0) s c = 0 := by
    funext x
    simp [finiteCombination]
  rw [hzero]
  exact ⟨MemLp.zero, by simp⟩

theorem SequenceBesselBound.memLp {ρ : Measure X} {F : ℤ → X → ℝ} {C : ℝ}
    (h : SequenceBesselBound ρ F C) (n : ℤ) : MemLp (F n) 2 ρ := by
  have heq : finiteCombination F {n} (fun _ => 1) = F n := by
    funext x
    simp [finiteCombination]
  rw [← heq]
  exact (h {n} (fun _ => 1)).1

theorem SequenceBesselBound.add {ρ : Measure X} {F G : ℤ → X → ℝ} {C D : ℝ}
    (hF : SequenceBesselBound ρ F C) (hG : SequenceBesselBound ρ G D) :
    SequenceBesselBound ρ (fun n x => F n x + G n x) (2 * (C + D)) := by
  intro s c
  have heq : finiteCombination (fun n x => F n x + G n x) s c =
      finiteCombination F s c + finiteCombination G s c := by
    funext x
    simp [finiteCombination, mul_add, Finset.sum_add_distrib]
  rw [heq]
  refine ⟨(hF s c).1.add (hG s c).1, ?_⟩
  have hiF := (hF s c).1.integrable_sq
  have hiG := (hG s c).1.integrable_sq
  have hmono :
      (∫ x, (finiteCombination F s c x + finiteCombination G s c x) ^ 2 ∂ρ) ≤
      ∫ x, 2 * (finiteCombination F s c x) ^ 2 +
        2 * (finiteCombination G s c x) ^ 2 ∂ρ := by
    apply integral_mono ((hF s c).1.add (hG s c).1).integrable_sq
      ((hiF.const_mul 2).add (hiG.const_mul 2))
    intro x
    change (finiteCombination F s c x + finiteCombination G s c x) ^ 2 ≤
      2 * (finiteCombination F s c x) ^ 2 + 2 * (finiteCombination G s c x) ^ 2
    nlinarith [sq_nonneg (finiteCombination F s c x - finiteCombination G s c x)]
  rw [integral_add (hiF.const_mul 2) (hiG.const_mul 2),
    integral_const_mul, integral_const_mul] at hmono
  have h₁ := (hF s c).2
  have h₂ := (hG s c).2
  change (∫ x, (finiteCombination F s c x + finiteCombination G s c x) ^ 2 ∂ρ) ≤ _
  nlinarith

theorem SequenceBesselBound.const_mul {ρ : Measure X} {F : ℤ → X → ℝ} {C : ℝ}
    (hF : SequenceBesselBound ρ F C) (r : ℝ) :
    SequenceBesselBound ρ (fun n x => r * F n x) (r ^ 2 * C) := by
  intro s c
  have heq : finiteCombination (fun n x => r * F n x) s c =
      fun x => r * finiteCombination F s c x := by
    funext x
    simp only [finiteCombination, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [heq]
  refine ⟨(hF s c).1.const_mul r, ?_⟩
  simp_rw [mul_pow]
  rw [integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (hF s c).2 (sq_nonneg r)
  simpa only [mul_assoc] using h

/-- Jensen's quadratic inequality is an existing variance identity here. -/
theorem sq_integral_le_integral_sq (ρ : Measure X) [IsProbabilityMeasure ρ]
    {f : X → ℝ} (hf : MemLp f 2 ρ) :
    (∫ x, f x ∂ρ) ^ 2 ≤ ∫ x, f x ^ 2 ∂ρ := by
  have h := variance_nonneg f ρ
  rw [variance_eq_sub hf] at h
  exact sub_nonneg.mp h

/-- Finite duality: a common Bessel bound forces the squared means of every
finite part of the sequence to have total mass at most the same constant. -/
theorem SequenceBesselBound.sum_sq_integral_le {ρ : Measure X} [IsProbabilityMeasure ρ]
    {F : ℤ → X → ℝ} {C : ℝ} (hF : SequenceBesselBound ρ F C)
    (s : Finset ℤ) : ∑ n ∈ s, (∫ x, F n x ∂ρ) ^ 2 ≤ C := by
  let c : ℤ → ℝ := fun n => ∫ x, F n x ∂ρ
  have hmem := (hF s c).1
  have hint : (∫ x, finiteCombination F s c x ∂ρ) = ∑ n ∈ s, (c n) ^ 2 := by
    change (∫ x, ∑ n ∈ s, c n * F n x ∂ρ) = _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [integral_const_mul]
      simp only [c, pow_two]
    · intro n hn
      exact ((hF.memLp n).integrable one_le_two).const_mul (c n)
  have hj := sq_integral_le_integral_sq ρ hmem
  rw [hint] at hj
  have hb := (hF s c).2
  have hs : 0 ≤ ∑ n ∈ s, (c n) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (∑ n ∈ s, (c n) ^ 2) ≤ C
  by_cases hzero : (∑ n ∈ s, (c n) ^ 2) = 0
  · have hC : 0 ≤ C := by
      have htest := (hF {0} (fun _ => 1)).2
      have hnonneg : 0 ≤ ∫ x, (finiteCombination F {0} (fun _ => 1) x) ^ 2 ∂ρ :=
        integral_nonneg (fun _ => sq_nonneg _)
      simpa using hnonneg.trans htest
    simpa [hzero] using hC
  · have hpos : 0 < ∑ n ∈ s, (c n) ^ 2 := lt_of_le_of_ne hs (Ne.symm hzero)
    nlinarith

section Conditional

variable [StandardBorelSpace X] [Nonempty X]
variable (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X) (a : ℤ)

/-- The actual orbit sequence; there is no abstract sequence parameter at the
conditional-Bessel interface used by the manuscript. -/
def orbitSequence (u : X → ℝ) : ℤ → X → ℝ :=
  fun n x => u (integerIterate T (a * n) x)

/-- A conditional Bessel vector, with the quantifiers `∃ C, ae z, ∀ s c`. -/
structure IsConditionalBessel (u : X → ℝ) : Prop where
  stronglyMeasurable : StronglyMeasurable u
  memLp : MemLp u 2 μ
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂μ.map π,
    SequenceBesselBound (ConditionalJoinings.conditionalLaw μ π z) (orbitSequence T a u) C

theorem isConditionalBessel_zero : IsConditionalBessel μ π T a (0 : X → ℝ) where
  stronglyMeasurable := stronglyMeasurable_const
  memLp := MemLp.zero
  bound := ⟨0, le_rfl, ae_of_all _ (fun _ => sequenceBesselBound_zero _)⟩

/-- Global L² integrability disintegrates to the genuine conditional measures. -/
theorem ae_memLp_conditionalLaw (hp : Measurable π) {u : X → ℝ}
    (husm : StronglyMeasurable u) (hu : MemLp u 2 μ) :
    ∀ᵐ z ∂μ.map π, MemLp u 2 (ConditionalJoinings.conditionalLaw μ π z) := by
  have hi := hu.integrable_sq
  rw [← ConditionalJoinings.conditionalLaw_comp μ π hp] at hi
  have hlocal := Measure.ae_integrable_of_integrable_comp hi
  filter_upwards [hlocal] with z hz
  exact (memLp_two_iff_integrable_sq husm.aestronglyMeasurable).mpr hz

/-- A constructor from exactly the paper's quadratic inequality. The local
integrability clauses are deduced from disintegration and preservation. -/
theorem isConditionalBessel_of_integral_bound (hp : Measurable π)
    (hT : MeasurePreserving T μ μ) {u : X → ℝ}
    (husm : StronglyMeasurable u) (hu : MemLp u 2 μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ z ∂μ.map π, ∀ (s : Finset ℤ) (c : ℤ → ℝ),
      (∫ x, (finiteCombination (orbitSequence T a u) s c x) ^ 2
        ∂ConditionalJoinings.conditionalLaw μ π z) ≤ C * ∑ n ∈ s, (c n) ^ 2) :
    IsConditionalBessel μ π T a u := by
  refine ⟨husm, hu, C, hC, ?_⟩
  have hlocal : ∀ᵐ z ∂μ.map π, ∀ n : ℤ,
      MemLp (orbitSequence T a u n) 2 (ConditionalJoinings.conditionalLaw μ π z) := by
    rw [ae_all_iff]
    intro n
    exact ae_memLp_conditionalLaw μ π hp
      (husm.comp_measurable (measurePreserving_integerIterate T hT (a * n)).measurable)
      (hu.comp_measurePreserving (measurePreserving_integerIterate T hT (a * n)))
  filter_upwards [hlocal, hb] with z hz hzb
  intro s c
  exact ⟨memLp_finsetSum s (fun n _ => (hz n).const_mul (c n)), hzb s c⟩

theorem IsConditionalBessel.add {u v : X → ℝ}
    (hu : IsConditionalBessel μ π T a u) (hv : IsConditionalBessel μ π T a v) :
    IsConditionalBessel μ π T a (u + v) := by
  refine ⟨hu.stronglyMeasurable.add hv.stronglyMeasurable, hu.memLp.add hv.memLp, ?_⟩
  obtain ⟨C, hC, huC⟩ := hu.bound
  obtain ⟨D, hD, hvD⟩ := hv.bound
  refine ⟨2 * (C + D), by positivity, ?_⟩
  filter_upwards [huC, hvD] with z hz₁ hz₂
  exact hz₁.add hz₂

theorem IsConditionalBessel.const_smul {u : X → ℝ}
    (hu : IsConditionalBessel μ π T a u) (r : ℝ) :
    IsConditionalBessel μ π T a (r • u) := by
  refine ⟨hu.stronglyMeasurable.const_smul r, hu.memLp.const_smul r, ?_⟩
  obtain ⟨C, hC, huC⟩ := hu.bound
  refine ⟨r ^ 2 * C, mul_nonneg (sq_nonneg r) hC, ?_⟩
  filter_upwards [huC] with z hz
  exact hz.const_mul r

/-- The actual subspace of L² classes which admit a conditional-Bessel
representative. Its linearity has been proved above, not postulated. -/
noncomputable def besselSubmodule : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {F | ∃ u : X → ℝ, ∃ hu : IsConditionalBessel μ π T a u, hu.memLp.toLp u = F}
  zero_mem' := ⟨0, isConditionalBessel_zero μ π T a, rfl⟩
  add_mem' := by
    rintro F G ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, hu.add μ π T a hv, hu.memLp.toLp_add hv.memLp⟩
  smul_mem' := by
    rintro r F ⟨u, hu, rfl⟩
    exact ⟨r • u, hu.const_smul μ π T a r, hu.memLp.toLp_const_smul r⟩

/-- The manuscript's `H_a`: the L² norm closure of the actual Bessel subspace. -/
noncomputable def besselClosure : Submodule ℝ (Lp ℝ 2 μ) :=
  (besselSubmodule μ π T a).topologicalClosure

theorem isClosed_besselClosure : IsClosed (besselClosure μ π T a : Set (Lp ℝ 2 μ)) :=
  Submodule.isClosed_topologicalClosure _

theorem IsConditionalBessel.mem_closure {u : X → ℝ}
    (hu : IsConditionalBessel μ π T a u) : hu.memLp.toLp u ∈ besselClosure μ π T a :=
  (besselSubmodule μ π T a).le_topologicalClosure ⟨u, hu, rfl⟩

/-- A common almost-everywhere version of the actual conditional laws for all
integer times. This is the conclusion supplied by disintegration equivariance,
not a stand-in for a Bessel or centering conclusion. -/
def EquivariantConditionalLaw (S : Z ≃ᵐ Z) : Prop :=
  ∀ᵐ z ∂μ.map π, ∀ k : ℤ,
    ConditionalJoinings.conditionalLaw μ π (integerIterate S k z) =
      (ConditionalJoinings.conditionalLaw μ π z).map (integerIterate T k)

/-- All signed-time covariance identities follow from the actual preserving
factor maps and the previously verified uniqueness of disintegration. -/
theorem equivariantConditionalLaw_of_factor (hp : Measurable π) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hπ : Function.Semiconj π T S) :
    EquivariantConditionalLaw μ π T S := by
  have hpres (k : ℤ) : MeasurePreserving (integerMeasurableEquiv T k) μ μ := by
    simpa only [coe_integerMeasurableEquiv] using measurePreserving_integerIterate T hT k
  have hfac (k : ℤ) : ∀ᵐ x ∂μ,
      π (integerMeasurableEquiv T k x) = integerMeasurableEquiv S k (π x) := by
    simpa only [coe_integerMeasurableEquiv] using
      (ae_of_all μ (factor_semiconj_integer π T S hπ k))
  have h := ConditionalJoinings.conditionalLaw_equivariant_family μ π hp
    (integerMeasurableEquiv T) (integerMeasurableEquiv S) hpres hfac
  simpa only [EquivariantConditionalLaw, coe_integerMeasurableEquiv] using h

/-- Translation by an actual power of `T` preserves conditional Bessel vectors. -/
theorem IsConditionalBessel.comp_integer {u : X → ℝ}
    (hu : IsConditionalBessel μ π T a u) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S (μ.map π) (μ.map π))
    (heq : EquivariantConditionalLaw μ π T S) (k : ℤ) :
    IsConditionalBessel μ π T a (u ∘ integerIterate T k) := by
  have hTk := measurePreserving_integerIterate T hT k
  refine ⟨hu.stronglyMeasurable.comp_measurable hTk.measurable,
    hu.memLp.comp_measurePreserving hTk, ?_⟩
  obtain ⟨C, hC, hbound⟩ := hu.bound
  refine ⟨C, hC, ?_⟩
  have hshift := (measurePreserving_integerIterate S hS k).quasiMeasurePreserving.ae hbound
  filter_upwards [heq, hshift] with z hzeq hzbound
  intro s c
  have hκ : MeasurePreserving (integerIterate T k)
      (ConditionalJoinings.conditionalLaw μ π z)
      (ConditionalJoinings.conditionalLaw μ π (integerIterate S k z)) :=
    ⟨hTk.measurable, (hzeq k).symm⟩
  have hsum : finiteCombination (orbitSequence T a (u ∘ integerIterate T k)) s c =
      finiteCombination (orbitSequence T a u) s c ∘ integerIterate T k := by
    funext x
    simp only [finiteCombination, orbitSequence, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro n hn
    congr 1
    congr 1
    exact congrFun (integerIterate_commute T k (a * n)) x
  rw [hsum]
  refine ⟨(hzbound s c).1.comp_measurePreserving hκ, ?_⟩
  have hsm : StronglyMeasurable (finiteCombination (orbitSequence T a u) s c) := by
    unfold finiteCombination orbitSequence
    apply Finset.stronglyMeasurable_fun_sum
    intro n hn
    exact stronglyMeasurable_const.mul
      (hu.stronglyMeasurable.comp_measurable
        (measurePreserving_integerIterate T hT (a * n)).measurable)
  have hint := integral_map (μ := ConditionalJoinings.conditionalLaw μ π z)
    (f := fun y => (finiteCombination (orbitSequence T a u) s c y) ^ 2)
    hκ.measurable.aemeasurable (hsm.pow 2).aestronglyMeasurable
  rw [hκ.map_eq] at hint
  change (∫ x, (finiteCombination (orbitSequence T a u) s c (integerIterate T k x)) ^ 2
    ∂ConditionalJoinings.conditionalLaw μ π z) ≤ _
  rw [← hint]
  exact (hzbound s c).2

/-- The actual conditional mean, represented on the base space. -/
noncomputable def conditionalMean (u : X → ℝ) : Z → ℝ :=
  fun z => ∫ x, u x ∂ConditionalJoinings.conditionalLaw μ π z

theorem IsConditionalBessel.mean_orbit {u : X → ℝ}
    (hu : IsConditionalBessel μ π T a u) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (heq : EquivariantConditionalLaw μ π T S) :
    ∀ᵐ z ∂μ.map π, ∀ n : ℤ,
      (∫ x, orbitSequence T a u n x ∂ConditionalJoinings.conditionalLaw μ π z) =
        conditionalMean μ π u (integerIterate S (a * n) z) := by
  filter_upwards [heq] with z hz
  intro n
  unfold conditionalMean
  rw [hz (a * n)]
  exact (integral_map (measurePreserving_integerIterate T hT (a * n)).measurable.aemeasurable
    hu.stronglyMeasurable.aestronglyMeasurable).symm

/-- Conditional centering follows from finite Bessel duality and invariance
of the actual base measure. No ergodicity or nonzero-slope hypothesis is needed. -/
theorem IsConditionalBessel.mean_eq_zero {u : X → ℝ}
    (hu : IsConditionalBessel μ π T a u) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S (μ.map π) (μ.map π))
    (heq : EquivariantConditionalLaw μ π T S) :
    conditionalMean μ π u =ᵐ[μ.map π] 0 := by
  obtain ⟨C, hC, hbound⟩ := hu.bound
  have hmeans : ∀ᵐ z ∂μ.map π, ∀ s : Finset ℤ,
      ∑ n ∈ s, (conditionalMean μ π u (integerIterate S (a * n) z)) ^ 2 ≤ C := by
    filter_upwards [hbound, hu.mean_orbit μ π T a S hT heq] with z hz hzm
    intro s
    calc
      (∑ n ∈ s, (conditionalMean μ π u (integerIterate S (a * n) z)) ^ 2) =
          ∑ n ∈ s, (∫ x, orbitSequence T a u n x
            ∂ConditionalJoinings.conditionalLaw μ π z) ^ 2 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [hzm n]
      _ ≤ C := hz.sum_sq_integral_le s
  have hsm : StronglyMeasurable (conditionalMean μ π u) := hu.stronglyMeasurable.integral_kernel
  have hsingle : ∀ᵐ z ∂μ.map π, (conditionalMean μ π u z) ^ 2 ≤ C := by
    filter_upwards [hmeans] with z hz
    simpa using hz {0}
  have hsqInt : Integrable (fun z => (conditionalMean μ π u z) ^ 2) (μ.map π) := by
    apply Integrable.of_bound (hsm.pow 2).aestronglyMeasurable C
    filter_upwards [hsingle] with z hz
    change ‖(conditionalMean μ π u z) ^ 2‖ ≤ C
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (conditionalMean μ π u z))]
    exact hz
  have htermInt (n : ℤ) : Integrable
      (fun z => (conditionalMean μ π u (integerIterate S (a * n) z)) ^ 2) (μ.map π) :=
    (measurePreserving_integerIterate S hS (a * n)).integrable_comp_of_integrable hsqInt
  have hterm (n : ℤ) :
      (∫ z, (conditionalMean μ π u (integerIterate S (a * n) z)) ^ 2 ∂μ.map π) =
        ∫ z, (conditionalMean μ π u z) ^ 2 ∂μ.map π := by
    have h := integral_map (μ := μ.map π) (f := fun z => (conditionalMean μ π u z) ^ 2)
      (measurePreserving_integerIterate S hS (a * n)).measurable.aemeasurable
      (hsm.pow 2).aestronglyMeasurable
    rw [(measurePreserving_integerIterate S hS (a * n)).map_eq] at h
    exact h.symm
  have hcard (s : Finset ℤ) :
      (s.card : ℝ) * (∫ z, (conditionalMean μ π u z) ^ 2 ∂μ.map π) ≤ C := by
    have hi := integral_mono_ae (integrable_finsetSum s (fun n _ => htermInt n))
      (integrable_const C) (hmeans.mono fun z hz => hz s)
    rw [integral_finsetSum s (fun n _ => htermInt n)] at hi
    simpa only [hterm, Finset.sum_const, nsmul_eq_mul, integral_const, probReal_univ, one_smul]
      using hi
  have hN (N : ℕ) : (N : ℝ) *
      (∫ z, (conditionalMean μ π u z) ^ 2 ∂μ.map π) ≤ C := by
    let s : Finset ℤ := (Finset.range N).map
      ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
    have hs : s.card = N := by simp [s]
    simpa only [hs] using hcard s
  have hnonneg : 0 ≤ ∫ z, (conditionalMean μ π u z) ^ 2 ∂μ.map π :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hzero : (∫ z, (conditionalMean μ π u z) ^ 2 ∂μ.map π) = 0 := by
    apply le_antisymm _ hnonneg
    by_contra hn
    have hpos : 0 < ∫ z, (conditionalMean μ π u z) ^ 2 ∂μ.map π := lt_of_not_ge hn
    obtain ⟨N, hgt⟩ := exists_nat_gt (C / (∫ z, (conditionalMean μ π u z) ^ 2 ∂μ.map π))
    have hgt' := (div_lt_iff₀ hpos).mp hgt
    exact (not_lt_of_ge (hN N)) hgt'
  have hz := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (conditionalMean μ π u z))
    hsqInt).mp hzero
  filter_upwards [hz] with z hzz
  exact sq_eq_zero_iff.mp hzz

theorem IsConditionalBessel.condExp_eq_zero {u : X → ℝ}
    (hu : IsConditionalBessel μ π T a u) (hp : Measurable π) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S (μ.map π) (μ.map π))
    (heq : EquivariantConditionalLaw μ π T S) :
    μ[u | (inferInstance : MeasurableSpace Z).comap π] =ᵐ[μ] 0 := by
  have hce := ConditionalJoinings.conditionalLaw_condExp μ π hp
    (hu.memLp.integrable one_le_two)
  have hm := ae_of_ae_map hp.aemeasurable (hu.mean_eq_zero μ π T a S hT hS heq)
  exact hce.trans hm

/-- The Bessel subspace lies in the kernel of actual L² conditional expectation. -/
theorem besselSubmodule_le_condExpL2_ker (hp : Measurable π) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S (μ.map π) (μ.map π))
    (heq : EquivariantConditionalLaw μ π T S) :
    besselSubmodule μ π T a ≤ (condExpL2 ℝ ℝ hp.comap_le (μ := μ)).ker := by
  rintro F ⟨u, hu, rfl⟩
  change condExpL2 ℝ ℝ hp.comap_le (hu.memLp.toLp u) = 0
  apply Subtype.ext
  apply Lp.ext
  have hce := hu.memLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) hp.comap_le
  have hz := hu.condExp_eq_zero μ π T a hp S hT hS heq
  exact (hce.trans hz).trans (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)).symm

/-- Passing to the L² closure preserves conditional centering. -/
theorem besselClosure_le_condExpL2_ker (hp : Measurable π) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S (μ.map π) (μ.map π))
    (heq : EquivariantConditionalLaw μ π T S) :
    besselClosure μ π T a ≤ (condExpL2 ℝ ℝ hp.comap_le (μ := μ)).ker :=
  (besselSubmodule μ π T a).topologicalClosure_minimal
    (besselSubmodule_le_condExpL2_ker μ π T a hp S hT hS heq)
    (condExpL2 ℝ ℝ hp.comap_le (μ := μ)).isClosed_ker

/-- The manuscript's conclusion `H_a ⟂ L²(D)`, for the actual factor sigma-algebra. -/
theorem besselClosure_orthogonal_base (hp : Measurable π) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S (μ.map π) (μ.map π))
    (heq : EquivariantConditionalLaw μ π T S)
    {F G : Lp ℝ 2 μ} (hF : F ∈ besselClosure μ π T a)
    (hG : AEStronglyMeasurable[(inferInstance : MeasurableSpace Z).comap π] G μ) :
    ⟪F, G⟫_ℝ = 0 := by
  have hzero := besselClosure_le_condExpL2_ker μ π T a hp S hT hS heq hF
  have hi := inner_condExpL2_eq_inner_fun (E := ℝ) (𝕜 := ℝ) hp.comap_le F G hG
  change condExpL2 ℝ ℝ hp.comap_le F = 0 at hzero
  rw [hzero] at hi
  simpa using hi.symm

/-- The actual L² composition operator preserves the closed Bessel subspace. -/
theorem besselClosure_comp_integer (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S (μ.map π) (μ.map π))
    (heq : EquivariantConditionalLaw μ π T S) (k : ℤ)
    {F : Lp ℝ 2 μ} (hF : F ∈ besselClosure μ π T a) :
    Lp.compMeasurePreserving (integerIterate T k) (measurePreserving_integerIterate T hT k) F
      ∈ besselClosure μ π T a := by
  let U := Lp.compMeasurePreserving (E := ℝ) (p := 2)
    (integerIterate T k) (measurePreserving_integerIterate T hT k)
  have hcont : Continuous U :=
    (Lp.isometry_compMeasurePreserving (E := ℝ) (p := 2)
      (measurePreserving_integerIterate T hT k)).continuous
  have hclosed : IsClosed (U ⁻¹' (besselClosure μ π T a : Set (Lp ℝ 2 μ))) :=
    (isClosed_besselClosure μ π T a).preimage hcont
  have hsub : (besselSubmodule μ π T a : Set (Lp ℝ 2 μ)) ⊆
      U ⁻¹' (besselClosure μ π T a : Set (Lp ℝ 2 μ)) := by
    rintro G ⟨u, hu, rfl⟩
    have hv := hu.comp_integer μ π T a S hT hS heq k
    change Lp.compMeasurePreserving (integerIterate T k)
      (measurePreserving_integerIterate T hT k) (hu.memLp.toLp u) ∈ besselClosure μ π T a
    rw [Lp.toLp_compMeasurePreserving]
    exact hv.mem_closure μ π T a
  exact closure_minimal hsub hclosed hF

/-- A usable centering statement requiring only the actual factor hypotheses. -/
theorem IsConditionalBessel.condExp_eq_zero_of_factor {u : X → ℝ}
    (hu : IsConditionalBessel μ π T a u) (hp : Measurable π) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hπ : Function.Semiconj π T S) :
    μ[u | (inferInstance : MeasurableSpace Z).comap π] =ᵐ[μ] 0 := by
  have hS := ConditionalJoinings.factor_measurePreserving μ π hp T S hT (ae_of_all μ hπ)
  exact hu.condExp_eq_zero μ π T a hp S hT hS
    (equivariantConditionalLaw_of_factor μ π T hp S hT hπ)

/-- The final orthogonality statement has no assumed covariance or centering
conclusion: those are derived from the factor map. -/
theorem besselClosure_orthogonal_base_of_factor (hp : Measurable π) (S : Z ≃ᵐ Z)
    (hT : MeasurePreserving T μ μ) (hπ : Function.Semiconj π T S)
    {F G : Lp ℝ 2 μ} (hF : F ∈ besselClosure μ π T a)
    (hG : AEStronglyMeasurable[(inferInstance : MeasurableSpace Z).comap π] G μ) :
    ⟪F, G⟫_ℝ = 0 := by
  have hS := ConditionalJoinings.factor_measurePreserving μ π hp T S hT (ae_of_all μ hπ)
  exact besselClosure_orthogonal_base μ π T a hp S hT hS
    (equivariantConditionalLaw_of_factor μ π T hp S hT hπ) hF hG

end Conditional

end LinearPointwiseFull.ConditionalBessel

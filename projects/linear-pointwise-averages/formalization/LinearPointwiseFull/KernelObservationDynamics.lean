module

public import LinearPointwiseFull.SharedObservation
public import LinearPointwiseFull.ConditionalBessel

/-!
# Covariance of actual joining kernels

Kernel covariance is obtained from the invariant joining measure and
uniqueness of disintegration. Signed powers and the corresponding kernel
averages are derived, rather than supplied as extra induction hypotheses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.ConditionalJoinings

namespace LinearPointwiseFull.KernelObservationDynamics

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Invariance of the joint measure gives a measure-valued covariance
identity on a single conull set in the original coordinate. -/
theorem kernel_covariant_of_invariant_compProd
    [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel X Y) [IsMarkovKernel K]
    (T : X ≃ᵐ X) (R : Y ≃ᵐ Y) (hT : MeasurePreserving T μ μ)
    (hjoint : MeasurePreserving (Prod.map T R) (μ ⊗ₘ K) (μ ⊗ₘ K)) :
    ∀ᵐ x ∂μ, K (T x) = (K x).map R := by
  let K' := (K.map R).comap T.symm T.symm.measurable
  have hprod : μ ⊗ₘ K = μ ⊗ₘ K' := by
    have ht := map_compProd_equiv μ K T R R.measurable
    rw [hjoint.map_eq, hT.map_eq] at ht
    exact ht
  have hK : ∀ᵐ x ∂μ, K x = (μ ⊗ₘ K).condKernel x := by
    have h := eq_condKernel_of_measure_eq_compProd K (ρ := μ ⊗ₘ K) (by simp)
    simpa only [Measure.fst_compProd] using h
  have hK' : ∀ᵐ x ∂μ, K' x = (μ ⊗ₘ K).condKernel x := by
    have h := eq_condKernel_of_measure_eq_compProd K' (ρ := μ ⊗ₘ K)
      (by simpa only [Measure.fst_compProd] using hprod)
    simpa only [Measure.fst_compProd] using h
  have heq : ∀ᵐ x ∂μ, K x = K' x := by
    filter_upwards [hK, hK'] with x hx hx'
    exact hx.trans hx'.symm
  have hshift := hT.quasiMeasurePreserving.ae heq
  filter_upwards [hshift] with x hx
  simpa only [K', Kernel.comap_apply, T.symm_apply_apply,
    Kernel.map_apply _ R.measurable] using hx

/-- Iterating the bimeasurable equivalence for a signed power multiplies
the two integer exponents. -/
theorem integerIterate_integerMeasurableEquiv (T : X ≃ᵐ X) (a n : ℤ) :
    integerIterate (integerMeasurableEquiv T a) n = integerIterate T (a * n) := by
  rw [integerIterate_eq_zpow, integerIterate_eq_zpow]
  have h : ((T.toEquiv : Equiv.Perm X) ^ a) ^ n =
      (T.toEquiv : Equiv.Perm X) ^ (a * n) := (zpow_mul _ a n).symm
  exact congrArg (fun e : Equiv.Perm X => (e : X → X)) h

/-- Signed iterates of the actual product transformation act on both
coordinates with the same integer time. -/
theorem integerIterate_prodCongr (T : X ≃ᵐ X) (R : Y ≃ᵐ Y) (n : ℤ) :
    integerIterate (T.prodCongr R) n =
      Prod.map (integerIterate T n) (integerIterate R n) := by
  funext xy
  apply Prod.ext
  · exact factor_semiconj_integer Prod.fst (T.prodCongr R) T (fun xy => rfl) n xy
  · exact factor_semiconj_integer Prod.snd (T.prodCongr R) R (fun xy => rfl) n xy

/-- All signed covariances follow from the one specified invariant joining.
The exceptional set is independent of the signed time. -/
theorem kernel_covariant_integer_of_invariant_joining
    [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel X Y) [IsMarkovKernel K]
    (T : X ≃ᵐ X) (b : ℤ) (R : Y ≃ᵐ Y) (hT : MeasurePreserving T μ μ)
    (hjoint : MeasurePreserving (Prod.map (integerIterate T b) R)
      (μ ⊗ₘ K) (μ ⊗ₘ K)) :
    ∀ᵐ x ∂μ, ∀ n : ℤ,
      K (integerIterate T (b * n) x) = (K x).map (integerIterate R n) := by
  rw [ae_all_iff]
  intro n
  let Q := (integerMeasurableEquiv T b).prodCongr R
  have hQ : MeasurePreserving Q (μ ⊗ₘ K) (μ ⊗ₘ K) := by
    change MeasurePreserving (Prod.map (integerMeasurableEquiv T b) R) _ _
    simpa only [coe_integerMeasurableEquiv] using hjoint
  have hQn := measurePreserving_integerIterate Q hQ n
  have hiterate : integerIterate Q n =
      Prod.map (integerIterate T (b * n)) (integerIterate R n) := by
    change integerIterate ((integerMeasurableEquiv T b).prodCongr R) n = _
    rw [integerIterate_prodCongr, integerIterate_integerMeasurableEquiv]
  rw [hiterate] at hQn
  have hTn : MeasurePreserving (integerMeasurableEquiv T (b * n)) μ μ := by
    simpa only [coe_integerMeasurableEquiv] using measurePreserving_integerIterate T hT (b * n)
  have h := kernel_covariant_of_invariant_compProd μ K
    (integerMeasurableEquiv T (b * n)) (integerMeasurableEquiv R n) hTn
    (by simpa only [coe_integerMeasurableEquiv] using hQn)
  simpa only [coe_integerMeasurableEquiv] using h

/-- The intertwining identity for the actual integral operator associated
with the invariant joining. -/
theorem kernelAverage_integer_covariance
    [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel X Y) [IsMarkovKernel K]
    (T : X ≃ᵐ X) (b : ℤ) (R : Y ≃ᵐ Y) (hT : MeasurePreserving T μ μ)
    (hjoint : MeasurePreserving (Prod.map (integerIterate T b) R)
      (μ ⊗ₘ K) (μ ⊗ₘ K))
    (g : Y → ℝ) (hg : Measurable g) :
    ∀ᵐ x ∂μ, ∀ n : ℤ,
      kernelAverage K g (integerIterate T (b * n) x) =
        kernelAverage K (fun y => g (integerIterate R n y)) x := by
  filter_upwards [kernel_covariant_integer_of_invariant_joining μ K T b R hT hjoint]
    with x hx
  intro n
  change (∫ y, g y ∂K (integerIterate T (b * n) x)) = _
  rw [hx n]
  exact integral_map (measurable_integerIterate R n).aemeasurable
    hg.aestronglyMeasurable


/-- The exact exponent identity in the rank differencing step. Its
hypothesis is only the integer divisibility equation defining `c`. -/
theorem shifted_exponent_identity (b b₀ q c l n p : ℤ)
    (hc : b * c = q * (b - b₀)) :
    b * (n + q * l) + p + (-b₀ * q * l) = b * (c * l) + (b * n + p) := by
  calc
    _ = (q * (b - b₀)) * l + (b * n + p) := by ring
    _ = (b * c) * l + (b * n + p) := by rw [hc]
    _ = _ := by ring

/-- One shifted observation, after the common spatial translation. -/
theorem kernelAverage_shift_after_translate
    [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel X Y) [IsMarkovKernel K]
    (T : X ≃ᵐ X) (b b₀ q c : ℤ) (R : Y ≃ᵐ Y)
    (hT : MeasurePreserving T μ μ)
    (hjoint : MeasurePreserving (Prod.map (integerIterate T b) R)
      (μ ⊗ₘ K) (μ ⊗ₘ K))
    (g : Y → ℝ) (hg : Measurable g)
    (hc : b * c = q * (b - b₀)) (n p l : ℤ) :
    ∀ᵐ x ∂μ,
      kernelAverage K g (integerIterate T (b * (n + q * l) + p)
          (integerIterate T (-b₀ * q * l) x)) =
        kernelAverage K (fun y => g (integerIterate R (c * l) y))
          (integerIterate T (b * n + p) x) := by
  have hcov := kernelAverage_integer_covariance μ K T b R hT hjoint g hg
  have hshift := (measurePreserving_integerIterate T hT (b * n + p)).quasiMeasurePreserving.ae hcov
  filter_upwards [hshift] with x hx
  rw [← integerIterate_add, shifted_exponent_identity b b₀ q c l n p hc,
    integerIterate_add]
  exact hx (c * l)

section SeveralObservations

variable {J : Type*} [Fintype J]
variable {Yj : J → Type*} [∀ j, MeasurableSpace (Yj j)]
  [∀ j, StandardBorelSpace (Yj j)] [∀ j, Nonempty (Yj j)]

/-- The actual change of variables for a whole shifted copy. The first
observation is held fixed; every other observation uses its own shifted
auxiliary input, and the coefficient uses the same spatial translation. -/
theorem integral_observation_shift
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : ∀ j, Kernel X (Yj j)) [∀ j, IsMarkovKernel (K j)]
    (T : X ≃ᵐ X) (b₀ q : ℤ) (b c p : J → ℤ) (p₀ : ℤ)
    (R : ∀ j, Yj j ≃ᵐ Yj j) (hT : MeasurePreserving T μ μ)
    (hjoint : ∀ j, MeasurePreserving (Prod.map (integerIterate T (b j)) (R j))
      (μ ⊗ₘ K j) (μ ⊗ₘ K j))
    (g : ∀ j, Yj j → ℝ) (hg : ∀ j, Measurable (g j))
    (hc : ∀ j, b j * c j = q * (b j - b₀))
    (f₀ F : X → ℝ) (n l : ℤ) :
    (∫ x, F x * (f₀ (integerIterate T (b₀ * (n + q * l) + p₀) x) *
      ∏ j, kernelAverage (K j) (g j)
        (integerIterate T (b j * (n + q * l) + p j) x)) ∂μ) =
    ∫ x, f₀ (integerIterate T (b₀ * n + p₀) x) *
      (F (integerIterate T (-b₀ * q * l) x) *
        ∏ j, kernelAverage (K j)
          (fun y => g j (integerIterate (R j) (c j * l) y))
          (integerIterate T (b j * n + p j) x)) ∂μ := by
  have hshift : ∀ᵐ x ∂μ, ∀ j,
      kernelAverage (K j) (g j)
          (integerIterate T (b j * (n + q * l) + p j)
            (integerIterate T (-b₀ * q * l) x)) =
        kernelAverage (K j) (fun y => g j (integerIterate (R j) (c j * l) y))
          (integerIterate T (b j * n + p j) x) := by
    rw [ae_all_iff]
    exact fun j => kernelAverage_shift_after_translate μ (K j) T (b j) b₀ q (c j)
      (R j) hT (hjoint j) (g j) (hg j) (hc j) n (p j) l
  have hchange := (measurePreserving_integerIterate T hT (-b₀ * q * l)).integral_comp
    (by simpa only [coe_integerMeasurableEquiv] using
      (integerMeasurableEquiv T (-b₀ * q * l)).measurableEmbedding)
    (fun x => F x * (f₀ (integerIterate T (b₀ * (n + q * l) + p₀) x) *
      ∏ j, kernelAverage (K j) (g j)
        (integerIterate T (b j * (n + q * l) + p j) x)))
  rw [← hchange]
  apply integral_congr_ae
  filter_upwards [hshift] with x hx
  have hfirst : integerIterate T (b₀ * (n + q * l) + p₀)
        (integerIterate T (-b₀ * q * l) x) =
      integerIterate T (b₀ * n + p₀) x := by
    rw [← integerIterate_add]
    congr 1
    ring
  rw [hfirst]
  have hprod := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun j hj => hx j)
  rw [hprod]
  ring

end SeveralObservations

end LinearPointwiseFull.KernelObservationDynamics


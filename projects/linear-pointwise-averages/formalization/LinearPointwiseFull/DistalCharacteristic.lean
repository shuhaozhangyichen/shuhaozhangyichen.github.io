module

public import LinearPointwiseFull.CenteredPointwise
public import LinearPointwiseFull.DistalJoiningObservations

@[expose] public section

/-!
# The pointwise characteristic factor (Theorem 1.2)

We express the projected inputs using conditional expectation on the
pullback sigma-algebra. The reduction to the real unit ball is performed
on both terms of the difference. All changes of representatives hold on
one conull set for every integer translate and every averaging length.
-/

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal NNReal ProbabilityTheory

namespace LinearPointwiseFull

open DistalModel SelectedExtension CenteredKernelInputs CenteredPointwiseReduction

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

private theorem realMultipleAverage_ae_eq_all_lengths (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) {d : ℕ} (a : Fin d → ℤ)
    {r s : Fin d → X → ℝ} (hrs : ∀ j, r j =ᵐ[μ] s j) :
    ∀ᵐ x ∂μ, ∀ N, realMultipleAverage T a r N x = realMultipleAverage T a s N x := by
  have heq := multipleAverage_ae_eq_all_lengths T hT a
    (f := fun j x => (r j x : ℂ)) (g := fun j x => (s j x : ℂ))
    (fun j => (hrs j).fun_comp Complex.ofReal)
  filter_upwards [heq] with x hx N
  exact Complex.ofReal_injective (by simpa only [ofReal_realMultipleAverage] using hx N)

private theorem realComponent_condExp (D : MeasurableSpace X)
    (g : X → ℂ) (hg : Integrable g μ) (b : Fin 2) :
    (fun x => realComponent (μ[g | D] x) b) =ᵐ[μ]
      μ[fun x => realComponent (g x) b | D] := by
  by_cases hb : b = 0
  · simpa only [realComponent, hb, ↓reduceIte, Function.comp_def, Complex.reCLM_apply]
      using Complex.reCLM.comp_condExp_comm (m := D) hg
  · simpa only [realComponent, hb, ↓reduceIte, Function.comp_def, Complex.imCLM_apply]
      using Complex.imCLM.comp_condExp_comm (m := D) hg

variable [StandardBorelSpace X] [Nonempty X]
  (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)

private theorem real_characteristic_error (hT : Ergodic T μ)
    (F : DistalFactor μ T) {d : ℕ} (a : Fin d → ℤ)
    (hcenter : CenteredUnitZero μ F.factor T a)
    (r s : Fin d → X → ℝ) (C : NNReal)
    (hr : ∀ j, Measurable (r j)) (hrb : ∀ j x, ‖r j x‖ ≤ (C : ℝ))
    (hs : ∀ j, s j =ᵐ[μ] μ[r j | F.measurableZ.comap F.factor]) :
    ∀ᵐ x ∂μ, Tendsto (fun N => realMultipleAverage T a r N x -
      realMultipleAverage T a s N x) atTop (𝓝 (0 : ℝ)) := by
  let B : ℝ := (C : ℝ) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let q : Fin d → X → ℝ := fun j x => r j x / B
  have hq (j) : Measurable (q j) := (hr j).div_const B
  have hqb (j) (x) : ‖q j x‖ ≤ 1 := by
    change ‖r j x / B‖ ≤ 1
    rw [norm_div, Real.norm_of_nonneg hB.le, div_le_iff₀ hB, one_mul]
    exact (hrb j x).trans (by dsimp [B]; linarith)
  have heq : (fun j x => B * q j x) = r := by
    funext j x
    dsimp [q]
    field_simp
  have hs' (j) : s j =ᵐ[μ] fun x => B * factorPart μ F.factor (q j) x := by
    have hqi : Integrable (q j) μ :=
      Integrable.of_bound (hq j).aestronglyMeasurable 1 (ae_of_all _ (hqb j))
    have hrj : r j = B • q j := (congrFun heq j).symm
    refine (hs j).trans ?_
    rw [hrj]
    refine (condExp_smul (μ := μ) B (q j) _).trans ?_
    exact (factorAverage_condExp μ F.factor F.measurable_factor hqi).fun_comp (B * ·)
  have herr := tendsto_sub_factorPart_zero μ F.factor T F.measurable_factor a hcenter q hq hqb
  filter_upwards [herr, realMultipleAverage_ae_eq_all_lengths T hT.toMeasurePreserving a hs']
    with x hx hsx
  simp_rw [hsx, ← heq, realMultipleAverage_const_mul, ← mul_sub]
  simpa only [mul_zero] using hx.const_mul (B ^ d)

/-- Formula (1.3) for every distal factor over which the system is relatively
weakly mixing, for complex essentially bounded inputs. -/
theorem distalCharacteristic (hT : Ergodic T μ) (F : DistalFactor μ T)
    {d : ℕ} (hd : 0 < d) (a : Fin d → ℤ)
    (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (f : Fin d → X → ℂ) (hf : ∀ j, MemLp (f j) ⊤ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N => multipleAverage T a f N x -
      multipleAverage T a (fun j => μ[f j | F.measurableZ.comap F.factor]) N x)
      atTop (𝓝 (0 : ℂ)) := by
  classical
  let p : Fin d → X → ℂ := fun j => μ[f j | F.measurableZ.comap F.factor]
  obtain ⟨g, C, hg, hgb, hfg⟩ := exists_measurable_bounded_representatives f hf
  have hcenter := CenteredPointwise.centeredUnitZero μ T hT F hd a ha ha0
  have hdiff (ε : Fin d → Fin 2) : ∀ᵐ x ∂μ,
      Tendsto (fun N => realMultipleAverage T a (realInputs g ε) N x -
        realMultipleAverage T a (realInputs p ε) N x) atTop (𝓝 (0 : ℝ)) := by
    apply real_characteristic_error μ T hT F a hcenter _ _ C
      (measurable_realInputs g hg ε)
      (fun j x => (norm_realInputs_le g ε j x).trans (hgb j x))
    intro j
    refine (realComponent_condExp (F.measurableZ.comap F.factor) (f j) ((hf j).integrable le_top) (ε j)).trans ?_
    exact condExp_congr_ae ((hfg j).fun_comp (fun z => realComponent z (ε j)))
  filter_upwards [ae_all_iff.mpr hdiff,
    multipleAverage_ae_eq_all_lengths T hT.toMeasurePreserving a hfg] with x hx heq
  have hsum := tendsto_finsetSum Finset.univ fun ε _ =>
    ((Complex.continuous_ofReal.tendsto 0).comp (hx ε)).mul_const (expansionWeight ε)
  change Tendsto (fun N => multipleAverage T a f N x - multipleAverage T a p N x)
    atTop (𝓝 (0 : ℂ))
  simp_rw [heq, multipleAverage_realExpansion, ← Finset.sum_sub_distrib, ← sub_mul]
  simpa only [Function.comp_apply, Complex.ofReal_sub, Complex.ofReal_zero, zero_mul,
    Finset.sum_const_zero] using hsum

/-- Theorem 1.2 with one factor chosen by the Furstenberg–Zimmer theorem,
simultaneously for all dimensions, distinct nonzero powers and bounded inputs.
The exceptional null set may depend on these choices. -/
theorem distalCharacteristicFactor (hT : Ergodic T μ) :
    ∃ F : DistalFactor μ T, ∀ (d : ℕ), 0 < d → ∀ (a : Fin d → ℤ),
      Function.Injective a → (∀ j, a j ≠ 0) →
      ∀ (f : Fin d → X → ℂ), (∀ j, MemLp (f j) ⊤ μ) →
        ∀ᵐ x ∂μ, Tendsto (fun N => multipleAverage T a f N x -
          multipleAverage T a (fun j => μ[f j | F.measurableZ.comap F.factor]) N x)
          atTop (𝓝 (0 : ℂ)) := by
  refine ⟨DistalPointwise.factor μ T hT, ?_⟩
  intro d hd a ha ha0 f hf
  exact distalCharacteristic μ T hT (DistalPointwise.factor μ T hT) hd a ha ha0 f hf

/-- Maximality modulo null sets: every real L² function from any distal
factor is measurable modulo null sets on the factor used in (1.3). -/
theorem distalFactor_maximal (hT : Ergodic T μ) (F : DistalFactor μ T)
    (D : DistalFactorMap μ T) (g : X → ℝ) (hg : MemLp g 2 μ)
    (hD : AEStronglyMeasurable[D.measurableZ.comap D.factor] g μ) :
    AEStronglyMeasurable[F.measurableZ.comap F.factor] g μ := by
  have he : (F.factor ∘ T) =ᵐ[μ] (F.action ∘ F.factor) :=
    Eventually.of_forall F.semiconj
  have hs := DistalJoiningObservations.squareInvariantDescent_of_relativeWeaklyMixing_ae_factor
    μ T F.action hT.toMeasurePreserving F.factor F.measurable_factor he F.relative_mixing
  exact Published.frantzikinakis_distal_factor_below_rwm_base μ T F.action
    hT.toMeasurePreserving F.factor F.measurable_factor he hs D g hg hD

end LinearPointwiseFull

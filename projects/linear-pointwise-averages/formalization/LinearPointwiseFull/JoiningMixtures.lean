module

public import LinearPointwiseFull.JoiningDisintegration
public import LinearPointwiseFull.ConditionalBesselTransfer
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Finite weighted recombination of actual conditional joining averages

The first marginal is fixed.  The conditional kernel is Mathlib's actual
regular conditional distribution of the joint measure, so its averages
must be proved to recombine; no linearity of an arbitrary kernel choice is
assumed.  Equality is proved through every measurable set integral.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace LinearPointwiseFull.JoiningMixtures

open JoiningDisintegration ConditionalBesselTransfer

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y] [Fintype ι]

 theorem joiningAverage_memLp
    (τ : Measure (X × Y)) [IsProbabilityMeasure τ]
    (μ : Measure X) [IsProbabilityMeasure μ] (hfst : τ.map Prod.fst = μ)
    (F : Y → ℝ) (hFsm : StronglyMeasurable F) (hF : MemLp F 2 (τ.map Prod.snd)) :
    MemLp (kernelAverage (joiningKernel τ) F) 2 μ := by
  have hFK : MemLp F 2 (joiningKernel τ ∘ₘ μ) := by
    rw [joiningKernel_comp τ μ hfst]
    exact hF
  exact (kernelAverage_memLp_two μ (joiningKernel τ) hFsm hFK).1

 theorem setIntegral_joiningAverage
    (τ : Measure (X × Y)) [IsFiniteMeasure τ]
    (μ : Measure X) [SFinite μ] (hfst : τ.map Prod.fst = μ)
    (F : Y → ℝ) (hF : Integrable (fun xy : X × Y => F xy.2) τ)
    (s : Set X) (hs : MeasurableSet s) :
    (∫ x in s, kernelAverage (joiningKernel τ) F x ∂μ) =
      ∫ xy in s ×ˢ univ, F xy.2 ∂τ := by
  have hFK : Integrable (fun xy : X × Y => F xy.2) (μ ⊗ₘ joiningKernel τ) := by
    rw [joiningKernel_reconstruct τ μ hfst]
    exact hF
  have h := Measure.setIntegral_compProd hs MeasurableSet.univ hFK.integrableOn
  rw [joiningKernel_reconstruct τ μ hfst] at h
  simpa only [Measure.restrict_univ, kernelAverage] using h.symm

 theorem joiningAverage_finite_mixture
    (τ : Measure (X × Y)) [IsProbabilityMeasure τ]
    (τi : ι → Measure (X × Y)) [∀ i, IsProbabilityMeasure (τi i)]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hfst : τ.map Prod.fst = μ) (hfirst : ∀ i, (τi i).map Prod.fst = μ)
    (w : ι → ℝ≥0∞) (hw : ∀ i, w i ≠ ∞)
    (hτ : τ = ∑ i, w i • τi i)
    (F : Y → ℝ) (hFsm : StronglyMeasurable F)
    (hF : MemLp F 2 (τ.map Prod.snd))
    (hFi : ∀ i, MemLp F 2 ((τi i).map Prod.snd)) :
    kernelAverage (joiningKernel τ) F =ᵐ[μ]
      fun x => ∑ i, (w i).toReal * kernelAverage (joiningKernel (τi i)) F x := by
  have hq := joiningAverage_memLp τ μ hfst F hFsm hF
  have hqi (i : ι) := joiningAverage_memLp (τi i) μ (hfirst i) F hFsm (hFi i)
  have hFint : Integrable (fun xy : X × Y => F xy.2) τ :=
    ((hF.comp_measurePreserving (show MeasurePreserving Prod.snd τ (τ.map Prod.snd) from
      ⟨measurable_snd, rfl⟩)).integrable one_le_two)
  have hFinti (i : ι) : Integrable (fun xy : X × Y => F xy.2) (τi i) :=
    (((hFi i).comp_measurePreserving
      (show MeasurePreserving Prod.snd (τi i) ((τi i).map Prod.snd) from
        ⟨measurable_snd, rfl⟩)).integrable one_le_two)
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hq.integrable one_le_two)
    (integrable_finsetSum Finset.univ (fun i _ =>
      ((hqi i).integrable one_le_two).const_mul _))
  intro s hs _
  rw [setIntegral_joiningAverage τ μ hfst F hFint s hs,
    ← integral_indicator (hs.prod MeasurableSet.univ), hτ]
  rw [integral_finsetSum_measure (fun i _ =>
    ((hFinti i).indicator (hs.prod MeasurableSet.univ)).smul_measure (hw i))]
  rw [integral_finsetSum Finset.univ (fun i _ =>
    (((hqi i).integrable one_le_two).const_mul (w i).toReal).integrableOn)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure, integral_indicator (hs.prod MeasurableSet.univ),
    integral_const_mul, setIntegral_joiningAverage (τi i) μ (hfirst i) F (hFinti i) s hs]
  rfl

 theorem joiningAverage_finite_mixture_toLp
    (τ : Measure (X × Y)) [IsProbabilityMeasure τ]
    (τi : ι → Measure (X × Y)) [∀ i, IsProbabilityMeasure (τi i)]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hfst : τ.map Prod.fst = μ) (hfirst : ∀ i, (τi i).map Prod.fst = μ)
    (w : ι → ℝ≥0∞) (hw : ∀ i, w i ≠ ∞) (hτ : τ = ∑ i, w i • τi i)
    (F : Y → ℝ) (hFsm : StronglyMeasurable F)
    (hF : MemLp F 2 (τ.map Prod.snd))
    (hFi : ∀ i, MemLp F 2 ((τi i).map Prod.snd)) :
    (joiningAverage_memLp τ μ hfst F hFsm hF).toLp (kernelAverage (joiningKernel τ) F) =
      ∑ i, (w i).toReal • (joiningAverage_memLp (τi i) μ (hfirst i) F hFsm (hFi i)).toLp
        (kernelAverage (joiningKernel (τi i)) F) := by
  let q := kernelAverage (joiningKernel τ) F
  let qi := fun i => kernelAverage (joiningKernel (τi i)) F
  let hq := joiningAverage_memLp τ μ hfst F hFsm hF
  let hqi := fun i => joiningAverage_memLp (τi i) μ (hfirst i) F hFsm (hFi i)
  apply Lp.ext
  have hsmul : ∀ᵐ x ∂μ, ∀ i,
      ((w i).toReal • (hqi i).toLp (qi i) : Lp ℝ 2 μ) x = (w i).toReal * qi i x := by
    apply eventually_all.mpr
    intro i
    filter_upwards [Lp.coeFn_smul (w i).toReal ((hqi i).toLp (qi i)),
      (hqi i).coeFn_toLp] with x hx hxi
    calc
      _ = (w i).toReal * ((hqi i).toLp (qi i)) x := by
        simpa only [Pi.smul_apply, smul_eq_mul] using hx
      _ = _ := congrArg ((w i).toReal * ·) hxi
  filter_upwards [hq.coeFn_toLp, joiningAverage_finite_mixture τ τi μ hfst hfirst
    w hw hτ F hFsm hF hFi, hsmul,
    Lp.coeFn_fun_finsetSum Finset.univ
      (fun i => (w i).toReal • (hqi i).toLp (qi i))] with x hx hmix hsm hsum
  rw [hx, hsum]
  exact hmix.trans (Finset.sum_congr rfl (fun i _ => (hsm i).symm))

/-- Finite recombination preserves any linear subspace, in particular
 the actual conditional Bessel closure. -/
theorem joiningAverage_finite_mixture_mem
    (τ : Measure (X × Y)) [IsProbabilityMeasure τ]
    (τi : ι → Measure (X × Y)) [∀ i, IsProbabilityMeasure (τi i)]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hfst : τ.map Prod.fst = μ) (hfirst : ∀ i, (τi i).map Prod.fst = μ)
    (w : ι → ℝ≥0∞) (hw : ∀ i, w i ≠ ∞) (hτ : τ = ∑ i, w i • τi i)
    (F : Y → ℝ) (hFsm : StronglyMeasurable F)
    (hF : MemLp F 2 (τ.map Prod.snd))
    (hFi : ∀ i, MemLp F 2 ((τi i).map Prod.snd))
    (K : Submodule ℝ (Lp ℝ 2 μ))
    (hK : ∀ i, (joiningAverage_memLp (τi i) μ (hfirst i) F hFsm (hFi i)).toLp
      (kernelAverage (joiningKernel (τi i)) F) ∈ K) :
    (joiningAverage_memLp τ μ hfst F hFsm hF).toLp
      (kernelAverage (joiningKernel τ) F) ∈ K := by
  rw [joiningAverage_finite_mixture_toLp τ τi μ hfst hfirst w hw hτ F hFsm hF hFi]
  exact K.sum_mem (fun i _ => K.smul_mem _ (hK i))

end LinearPointwiseFull.JoiningMixtures

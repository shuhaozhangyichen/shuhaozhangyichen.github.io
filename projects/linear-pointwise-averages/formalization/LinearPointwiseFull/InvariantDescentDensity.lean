module

public import LinearPointwiseFull.TensorDensity
public import LinearPointwiseFull.FlowMean
public import LinearPointwiseFull.RelativeInvariantDescent
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Arctan

/-!
# From actual L² projection tests to measurable invariant descent

No boundedness restriction is imposed on the final invariant function.
An arctangent transform puts each real component in L²; Doob--Dynkin and
the measurable inverse tangent then recover the original function.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

namespace LinearPointwiseFull.InvariantDescentDensity

open FlowMean TensorDensity ConditionalJoinings RelativeInvariantDescent

theorem real_factor_of_l2_invariants
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (P : Ω → Z) (R : Ω → Ω)
    (hL2 : ∀ f : Ω → ℝ, StronglyMeasurable f → MemLp f 2 ρ →
      f ∘ R =ᵐ[ρ] f → AEStronglyMeasurable[(inferInstance : MeasurableSpace Z).comap P] f ρ)
    (f : Ω → ℝ) (hf : StronglyMeasurable f) (hinv : f ∘ R =ᵐ[ρ] f) :
    ∃ h : Z → ℝ, StronglyMeasurable h ∧ f =ᵐ[ρ] h ∘ P := by
  let g : Ω → ℝ := fun ω => Real.arctan (f ω)
  have hgm : StronglyMeasurable g := (Real.continuous_arctan.comp_stronglyMeasurable hf)
  have hgb : ∀ ω, ‖g ω‖ ≤ Real.pi / 2 := by
    intro ω
    exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,
      (Real.arctan_lt_pi_div_two _).le⟩
  have hg2 : MemLp g 2 ρ :=
    MemLp.of_bound hgm.aestronglyMeasurable (Real.pi / 2) (Eventually.of_forall hgb)
  have hgi : g ∘ R =ᵐ[ρ] g := hinv.fun_comp Real.arctan
  have hbase := hL2 g hgm hg2 hgi
  obtain ⟨h, hm, heq⟩ := hbase.stronglyMeasurable_mk.exists_eq_measurable_comp
  refine ⟨fun z => Real.tan (h z), ?_, ?_⟩
  · have htan : Measurable Real.tan := by
      rw [show Real.tan = (fun x => Real.sin x / Real.cos x) by
        funext x; exact Real.tan_eq_sin_div_cos x]
      exact Real.measurable_sin.div Real.measurable_cos
    exact (htan.comp hm.measurable).stronglyMeasurable
  · filter_upwards [hbase.ae_eq_mk] with ω hω
    have hg : Real.arctan (f ω) = h (P ω) := by
      exact hω.trans (congrFun heq ω)
    simpa only [Function.comp_apply, Real.tan_arctan] using congrArg Real.tan hg

theorem complex_factor_of_l2_invariants
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (P : Ω → Z) (R : Ω → Ω)
    (hL2 : ∀ f : Ω → ℝ, StronglyMeasurable f → MemLp f 2 ρ →
      f ∘ R =ᵐ[ρ] f → AEStronglyMeasurable[(inferInstance : MeasurableSpace Z).comap P] f ρ)
    (F : Ω → ℂ) (hF : StronglyMeasurable F) (hinv : F ∘ R =ᵐ[ρ] F) :
    ∃ h : Z → ℂ, StronglyMeasurable h ∧ F =ᵐ[ρ] h ∘ P := by
  obtain ⟨hr, hmr, her⟩ := real_factor_of_l2_invariants ρ P R hL2
    (fun ω => (F ω).re) (Complex.continuous_re.comp_stronglyMeasurable hF)
    (hinv.fun_comp Complex.re)
  obtain ⟨hi, hmi, hei⟩ := real_factor_of_l2_invariants ρ P R hL2
    (fun ω => (F ω).im) (Complex.continuous_im.comp_stronglyMeasurable hF)
    (hinv.fun_comp Complex.im)
  refine ⟨fun z => (hr z : ℂ) + (hi z : ℂ) * Complex.I, ?_, ?_⟩
  · exact (Complex.continuous_ofReal.comp_stronglyMeasurable hmr).add
      ((Complex.continuous_ofReal.comp_stronglyMeasurable hmi).mul stronglyMeasurable_const)
  · filter_upwards [her, hei] with ω hωr hωi
    apply Complex.ext
    · simpa using hωr
    · simpa using hωi

/-- Actual vanishing of the invariant projection of centered rectangle
indicators implies descent of every measurable invariant complex function. -/
theorem invariant_factor_of_centered_rectangle_condExp_zero
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    (P : X × Y → Z) (hP : Measurable P) (R : X × Y → X × Y)
    (hrect : ∀ (s : Set X) (t : Set Y) (hs : MeasurableSet s) (ht : MeasurableSet t),
      let v : Lp ℝ 2 ρ := indicatorConstLp 2 (hs.prod ht) (measure_ne_top ρ _) 1
      condExpL2 ℝ ℝ (μ := ρ) (invariantSigma_le R ρ)
        (v - (condExpL2 ℝ ℝ (μ := ρ) hP.comap_le v : Lp ℝ 2 ρ)) = 0)
    (F : X × Y → ℂ) (hF : StronglyMeasurable F) (hinv : F ∘ R =ᵐ[ρ] F) :
    ∃ h : Z → ℂ, StronglyMeasurable h ∧ F =ᵐ[ρ] h ∘ P := by
  apply complex_factor_of_l2_invariants ρ P R ?_ F hF hinv
  intro f hfm hf2 hfi
  have hfmI : StronglyMeasurable[invariantSigma R ρ] f :=
    (measurable_invariantSigma R ρ f hfm.measurable hfi).stronglyMeasurable
  have hfix : (condExpL2 ℝ ℝ (invariantSigma_le R ρ) (hf2.toLp f) : Lp ℝ 2 ρ) =
      hf2.toLp f := by
    apply Lp.ext
    exact (hf2.condExpL2_ae_eq_condExp (invariantSigma_le R ρ)).trans
      ((condExp_of_stronglyMeasurable (invariantSigma_le R ρ) hfmI
        (hf2.integrable one_le_two)).eventuallyEq.trans hf2.coeFn_toLp.symm)
  exact (base_measurable_of_centered_rectangle_condExp_zero ρ _ _ hP.comap_le
    (invariantSigma_le R ρ) hrect (hf2.toLp f) hfix).congr hf2.coeFn_toLp

end LinearPointwiseFull.InvariantDescentDensity

module

public import LinearPointwiseFull.ExternalPublished
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

@[expose] public section

/-!
# The distal factor of a weakly mixing system

The relative square over a point is the ordinary Cartesian square. Ergodicity
of the latter therefore gives relative weak mixing over a point in precisely
the invariant-function form of the registered minimal-factor theorem.
Applying this theorem to the real and imaginary parts of a conditional
expectation gives the constant conditional expectations used in Section 7.
-/

open MeasureTheory ProbabilityTheory Filter

namespace LinearPointwiseFull

open ConditionalJoinings DistalModel

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

theorem relativeJoining_over_point (μ : Measure X) [IsProbabilityMeasure μ] :
    relativeJoining μ μ (fun _ => ()) (fun _ => ()) = μ.prod μ := by
  have hp : μ.map (fun _ => ()) = Measure.dirac () := by
    rw [Measure.map_const, measure_univ, one_smul]
  have hκ := conditionalLaw_comp μ (fun _ => ()) measurable_const
  rw [hp, Measure.dirac_bind (Kernel.measurable _)] at hκ
  rw [relativeJoining, hp, Measure.dirac_bind (Kernel.measurable _),
    relativeKernel_apply, hκ]

/-- Every real square-integrable observation of a distal factor is measurable
modulo null sets with respect to the trivial sigma-algebra. -/
theorem weakMixing_distal_observation (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : Ergodic T μ) (hwm : WeaklyMixing μ T)
    (F : DistalFactor μ T) (g : X → ℝ) (hg : MemLp g 2 μ)
    (hm : AEStronglyMeasurable[F.measurableZ.comap F.factor] g μ) :
    AEStronglyMeasurable[⊥] g μ := by
  let D : DistalFactorMap μ T :=
    { Z := F.Z, mass := F.mass, action := F.action, preserving := F.preserving
      factor := F.factor, measurable_factor := F.measurable_factor, marginal := F.marginal
      equivariant := Eventually.of_forall F.semiconj, distal := F.distal }
  have hs : ∀ H : X × X → ℂ, StronglyMeasurable H →
      (∀ᵐ xy ∂relativeJoining μ μ (fun _ => ()) (fun _ => ()),
        H (T xy.1, T xy.2) = H xy) →
      ∃ h : Unit → ℂ, StronglyMeasurable h ∧
        (∀ᵐ xy ∂relativeJoining μ μ (fun _ => ()) (fun _ => ()), H xy = h ()) := by
    rw [relativeJoining_over_point]
    intro H hH hi
    obtain ⟨c, hc⟩ := Ergodic.ae_eq_const_of_ae_eq_comp_ae hwm hH.aestronglyMeasurable hi
    exact ⟨fun _ => c, stronglyMeasurable_const, hc⟩
  have hb : (inferInstance : MeasurableSpace Unit).comap (fun _ : X => ()) = ⊥ :=
    MeasurableSpace.comap_const ()
  rw [← hb]
  exact
    Published.frantzikinakis_distal_factor_below_rwm_base μ T (MeasurableEquiv.refl Unit)
      hT.toMeasurePreserving (fun _ => ()) measurable_const (Eventually.of_forall fun _ => rfl)
      hs D g hg hm

/-- Section 7, the conditional expectations in the weak-mixing case. -/
theorem weakMixing_distal_condExp (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : Ergodic T μ) (hwm : WeaklyMixing μ T)
    (F : DistalFactor μ T) (f : X → ℂ) (hf : MemLp f ⊤ μ) :
    μ[f | F.measurableZ.comap F.factor] =ᵐ[μ] fun _ => ∫ x, f x ∂μ := by
  let g := μ[f | F.measurableZ.comap F.factor]
  have hg : MemLp g 2 μ := (hf.condExp (m := F.measurableZ.comap F.factor) le_top).mono_exponent le_top
  have hm : AEStronglyMeasurable[F.measurableZ.comap F.factor] g μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable
  have hr := weakMixing_distal_observation μ T hT hwm F (fun x => (g x).re)
    hg.re (Complex.continuous_re.comp_aestronglyMeasurable hm)
  have hi := weakMixing_distal_observation μ T hT hwm F (fun x => (g x).im)
    hg.im (Complex.continuous_im.comp_aestronglyMeasurable hm)
  have hbot : AEStronglyMeasurable[⊥] g μ := by
    have h := (Complex.continuous_ofReal.comp_aestronglyMeasurable hr).add
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hi).mul
        (aestronglyMeasurable_const (b := Complex.I)))
    exact h.congr (ae_of_all _ fun x => Complex.re_add_im (g x))
  have he := condExp_of_aestronglyMeasurable' bot_le hbot integrable_condExp
  rw [condExp_bot, show (∫ x, g x ∂μ) = ∫ x, f x ∂μ from
    integral_condExp F.measurable_factor.comap_le] at he
  exact he.symm

end LinearPointwiseFull

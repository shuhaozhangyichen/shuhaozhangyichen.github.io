module

public import LinearPointwiseFull.SharedObservation
public import LinearPointwiseFull.SelectedExtension

/-!
# Actual conditional expectation maps for the copy argument

The kernel is obtained by pushing the regular conditional law of the full
joint point to the complementary-coordinate factor. Centering is proved from
the true marginal and the common parameter, by two weighted integral identities.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
open LinearPointwiseFull.ConditionalJoinings
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.SelectedExtension

namespace LinearPointwiseFull.CopyReplacement

variable {Ω X Y P Z : Type*}
  [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace P] [MeasurableSpace Z]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace Y] [Nonempty Y]

/-- Naturality of the actual factor average under a measurable pushforward. -/
theorem factorAverage_map_comp
    (ν : Measure Ω) [IsFiniteMeasure ν] (f : Ω → Y) (hf : Measurable f)
    (p : Y → P) (hp : Measurable p) (G : Y → ℝ) (hG : Measurable G) :
    factorAverage (ν.map f) p G =ᵐ[ν.map (p ∘ f)]
      factorAverage ν (p ∘ f) (G ∘ f) := by
  have hm := condDistrib_map (ν := ν) (f := f) (X := p) (Y := (id : Y → Y))
    hp.aemeasurable aemeasurable_id hf.aemeasurable
  have hc := condDistrib_comp (μ := ν) (X := p ∘ f) (Y := (id : Ω → Ω))
    (hp.comp hf).aemeasurable aemeasurable_id hf
  filter_upwards [hm, hc] with p hp1 hp2
  dsimp only [factorAverage, conditionalLaw]
  rw [hp1, show (id : Y → Y) ∘ f = f ∘ (id : Ω → Ω) from rfl, hp2,
    Kernel.map_apply _ hf]
  exact integral_map hf.aemeasurable hG.aestronglyMeasurable

/-- Pushing the true conditional law to a complementary factor gives an
actual Markov kernel, and its average is exactly the original conditional average. -/
theorem kernelAverage_map_conditionalLaw
    (ν : Measure Ω) [IsFiniteMeasure ν] (x : Ω → X)
    (f : Ω → Y) (hf : Measurable f) (G : Y → ℝ) (hG : Measurable G) :
    kernelAverage ((conditionalLaw ν x).map f) G = factorAverage ν x (G ∘ f) := by
  funext a
  unfold kernelAverage factorAverage
  rw [Kernel.map_apply _ hf]
  exact integral_map hf.aemeasurable hG.aestronglyMeasurable

theorem map_conditionalLaw_marginal
    (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure X)
    (x : Ω → X) (hx : Measurable x) (hmarg : ν.map x = μ)
    (f : Ω → Y) (hf : Measurable f) :
    ((conditionalLaw ν x).map f) ∘ₘ μ = ν.map f := by
  rw [← hmarg, ← Measure.map_comp _ _ hf, conditionalLaw_comp ν x hx]

/-- A centered input on the common parameter produces a centered output over
D. The actual joint marginal and factor identity supply the tower relation. -/
theorem factorAverage_centered_transfer
    (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ]
    (x : Ω → X) (hx : Measurable x) (hmarg : ν.map x = μ)
    (param : Ω → P) (hp : Measurable param)
    (π : X → Z) (hπ : Measurable π) (label : P → Z) (hl : Measurable label)
    (hfactor : ∀ᵐ ω ∂ν, π (x ω) = label (param ω))
    (Q : Ω → ℝ) (hQ : Measurable Q) (hQb : ∀ ω, ‖Q ω‖ ≤ 1)
    (hcenter : factorAverage ν param Q =ᵐ[ν.map param] 0) :
    factorAverage μ π (factorAverage ν x Q) =ᵐ[μ.map π] 0 := by
  let q := factorAverage ν x Q
  let b := factorAverage μ π q
  have hq : Measurable q := (stronglyMeasurable_factorAverage ν x hQ.stronglyMeasurable).measurable
  have hqb : ∀ a, ‖q a‖ ≤ 1 := norm_factorAverage_le ν x hQb
  have hb : Measurable b := (stronglyMeasurable_factorAverage μ π hq.stronglyMeasurable).measurable
  have hbb : ∀ z, ‖b z‖ ≤ 1 := norm_factorAverage_le μ π hqb
  have hQi : Integrable Q ν := Integrable.of_bound hQ.aestronglyMeasurable 1 (ae_of_all _ hQb)
  have hxQi : Integrable (fun ω => b (π (x ω)) * Q ω) ν :=
    hQi.bdd_mul ((hb.comp hπ).comp hx).aestronglyMeasurable
      (ae_of_all _ (fun ω => hbb _))
  have hpQi : Integrable (fun ω => b (label (param ω)) * Q ω) ν :=
    hQi.bdd_mul ((hb.comp hl).comp hp).aestronglyMeasurable
      (ae_of_all _ (fun ω => hbb _))
  have hzero : (∫ z, b z ^ 2 ∂μ.map π) = 0 := by
    calc
      _ = ∫ a, q a * b (π a) ∂μ := (integral_factorAverage_sq μ π hπ hq.stronglyMeasurable hqb).symm
      _ = ∫ a, b (π a) * q a ∂ν.map x := by
        rw [hmarg]
        congr 1
        ext a
        exact mul_comm _ _
      _ = ∫ ω, b (π (x ω)) * Q ω ∂ν :=
        (weighted_factorAverage ν x hx hQ.stronglyMeasurable hQi
          (hb.comp hπ).stronglyMeasurable hxQi).symm
      _ = ∫ ω, b (label (param ω)) * Q ω ∂ν := by
        apply integral_congr_ae
        filter_upwards [hfactor] with ω hω
        rw [hω]
      _ = ∫ p, b (label p) * factorAverage ν param Q p ∂ν.map param :=
        weighted_factorAverage ν param hp hQ.stronglyMeasurable hQi
          (hb.comp hl).stronglyMeasurable hpQi
      _ = 0 := by
        calc
          _ = ∫ _ : P, (0 : ℝ) ∂ν.map param := by
            apply integral_congr_ae
            filter_upwards [hcenter] with p hp
            simp only [Pi.zero_apply] at hp
            rw [hp, mul_zero]
          _ = 0 := integral_zero _ _
  have hbi : MemLp b 2 (μ.map π) :=
    MemLp.of_bound hb.aestronglyMeasurable 1 (ae_of_all _ hbb)
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (b z)) hbi.integrable_sq).mp hzero
  filter_upwards [hae] with z hz
  exact sq_eq_zero_iff.mp hz

end LinearPointwiseFull.CopyReplacement

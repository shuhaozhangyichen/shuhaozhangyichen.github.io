module

public import LinearPointwiseFull.SelectedExtension

@[expose] public section

/-!
# Independence from descent of the actual joining operator

If every bounded test on the second marginal has a conditional average on
the first marginal measurable over the common base, the joining is the
relative independent joining. The proof uses only genuine conditional
expectations, common-base identities, and measurable rectangles.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace LinearPointwiseFull.DistalJoiningMeasure

open ConditionalJoinings SelectedExtension

variable {X B Z : Type*}
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [MeasurableSpace Z]

theorem integral_mul_eq_relativeJoining_of_descent
    (μ : Measure X) [IsProbabilityMeasure μ] (η : Measure B) [IsProbabilityMeasure η]
    (π : X → Z) (ψ : B → Z) (hπ : Measurable π) (hψ : Measurable ψ)
    (hbase : μ.map π = η.map ψ)
    (ρ : Measure (X × B)) [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = μ) (hsnd : ρ.snd = η)
    (hcommon : ∀ᵐ xb ∂ρ, π xb.1 = ψ xb.2)
    (f : X → ℝ) (g : B → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ x, ‖f x‖ ≤ 1) (hgb : ∀ b, ‖g b‖ ≤ 1)
    (hdescent : AEStronglyMeasurable[(inferInstance : MeasurableSpace Z).comap π]
      (factorAverage ρ Prod.fst (g ∘ Prod.snd)) μ) :
    (∫ xb, f xb.1 * g xb.2 ∂ρ) =
      ∫ xb, f xb.1 * g xb.2 ∂relativeJoining μ η π ψ := by
  let q := factorAverage ρ Prod.fst (g ∘ Prod.snd)
  let H := factorAverage μ π f
  have hq : Measurable q := (stronglyMeasurable_factorAverage ρ Prod.fst
    (hg.comp measurable_snd).stronglyMeasurable).measurable
  have hqb : ∀ x, ‖q x‖ ≤ 1 := norm_factorAverage_le ρ Prod.fst (fun xb => hgb xb.2)
  have hH : Measurable H := (stronglyMeasurable_factorAverage μ π hf.stronglyMeasurable).measurable
  have hHb : ∀ z, ‖H z‖ ≤ 1 := norm_factorAverage_le μ π hfb
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hfb)
  have hgi : Integrable g η := Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hgb)
  have hgr : Integrable (g ∘ Prod.snd) ρ := Integrable.of_bound
    (hg.comp measurable_snd).aestronglyMeasurable 1 (ae_of_all _ (fun xb => hgb xb.2))
  have hfg : Integrable (fun xb : X × B => f xb.1 * g xb.2) ρ :=
    hgr.bdd_mul (hf.comp measurable_fst).aestronglyMeasurable (ae_of_all _ (fun xb => hfb xb.1))
  have hHgr : Integrable (fun xb : X × B => H (π xb.1) * g xb.2) ρ :=
    hgr.bdd_mul (hH.comp (hπ.comp measurable_fst)).aestronglyMeasurable
      (ae_of_all _ (fun xb => hHb (π xb.1)))
  have hw1 := weighted_factorAverage ρ Prod.fst measurable_fst
    (hg.comp measurable_snd).stronglyMeasurable hgr hf.stronglyMeasurable hfg
  have hw2 := weighted_factorAverage ρ Prod.fst measurable_fst
    (hg.comp measurable_snd).stronglyMeasurable hgr
    (hH.comp hπ).stronglyMeasurable hHgr
  change (∫ xb, f xb.1 * g xb.2 ∂ρ) = ∫ x, f x * q x ∂ρ.fst at hw1
  change (∫ xb, H (π xb.1) * g xb.2 ∂ρ) = ∫ x, H (π x) * q x ∂ρ.fst at hw2
  rw [hfst] at hw1 hw2
  have hfq : Integrable (f * q) μ := hfi.mul_bdd hq.aestronglyMeasurable (ae_of_all _ hqb)
  have hpull := condExp_mul_of_aestronglyMeasurable_right hdescent hfq hfi
  have hce := factorAverage_condExp μ π hπ hfi
  have hproject : (∫ x, f x * q x ∂μ) = ∫ x, H (π x) * q x ∂μ := by
    calc
      _ = ∫ x, μ[f * q | (inferInstance : MeasurableSpace Z).comap π] x ∂μ :=
        (integral_condExp hπ.comap_le).symm
      _ = ∫ x, μ[f | (inferInstance : MeasurableSpace Z).comap π] x * q x ∂μ :=
        integral_congr_ae hpull
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hce] with x hx
        rw [hx]
  have hHgeta : Integrable (fun b => H (ψ b) * g b) η :=
    hgi.bdd_mul (hH.comp hψ).aestronglyMeasurable (ae_of_all _ (fun b => hHb (ψ b)))
  have hwbase := weighted_factorAverage η ψ hψ hg.stronglyMeasurable hgi hH.stronglyMeasurable hHgeta
  have hmap : (∫ xb : X × B, H (ψ xb.2) * g xb.2 ∂ρ) =
      ∫ b, H (ψ b) * g b ∂η := by
    rw [← hsnd]
    exact (integral_map measurable_snd.aemeasurable
      ((hH.comp hψ).mul hg).aestronglyMeasurable).symm
  letI : IsProbabilityMeasure (relativeJoining μ η π ψ) :=
    relativeJoining_isProbabilityMeasure μ η π ψ hπ
  have hfgrel : Integrable (fun xb : X × B => f xb.1 * g xb.2)
      (relativeJoining μ η π ψ) := Integrable.of_bound
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).aestronglyMeasurable 1
      (ae_of_all _ (fun xb => by
        rw [norm_mul]
        exact (mul_le_mul (hfb xb.1) (hgb xb.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  calc
    _ = ∫ x, f x * q x ∂μ := hw1
    _ = ∫ x, H (π x) * q x ∂μ := hproject
    _ = ∫ xb, H (π xb.1) * g xb.2 ∂ρ := hw2.symm
    _ = ∫ xb, H (ψ xb.2) * g xb.2 ∂ρ := by
      apply integral_congr_ae
      filter_upwards [hcommon] with xb hb
      rw [hb]
    _ = ∫ b, H (ψ b) * g b ∂η := hmap
    _ = ∫ z, H z * factorAverage η ψ g z ∂η.map ψ := hwbase
    _ = ∫ z, H z * factorAverage η ψ g z ∂μ.map π := by rw [hbase]
    _ = _ := (relativeJoining_integral_mul μ η π ψ f g hfgrel).symm

theorem joining_eq_relativeJoining_of_descent
    (μ : Measure X) [IsProbabilityMeasure μ] (η : Measure B) [IsProbabilityMeasure η]
    (π : X → Z) (ψ : B → Z) (hπ : Measurable π) (hψ : Measurable ψ)
    (hbase : μ.map π = η.map ψ)
    (ρ : Measure (X × B)) [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = μ) (hsnd : ρ.snd = η)
    (hcommon : ∀ᵐ xb ∂ρ, π xb.1 = ψ xb.2)
    (hdescent : ∀ (g : B → ℝ), Measurable g → (∀ b, ‖g b‖ ≤ 1) →
      AEStronglyMeasurable[(inferInstance : MeasurableSpace Z).comap π]
        (factorAverage ρ Prod.fst (g ∘ Prod.snd)) μ) :
    ρ = relativeJoining μ η π ψ := by
  classical
  apply Measure.ext_prod
  intro s t hs ht
  let f := s.indicator (1 : X → ℝ)
  let g := t.indicator (1 : B → ℝ)
  have hf : Measurable f := measurable_const.indicator hs
  have hg : Measurable g := measurable_const.indicator ht
  have hfb : ∀ x, ‖f x‖ ≤ 1 := fun x => by by_cases hx : x ∈ s <;> simp [f, hx]
  have hgb : ∀ b, ‖g b‖ ≤ 1 := fun b => by by_cases hb : b ∈ t <;> simp [g, hb]
  have h := integral_mul_eq_relativeJoining_of_descent μ η π ψ hπ hψ hbase ρ hfst hsnd hcommon
    f g hf hg hfb hgb (hdescent g hg hgb)
  have heq : (fun xb : X × B => f xb.1 * g xb.2) = (s ×ˢ t).indicator 1 := by
    funext xb
    by_cases hs : xb.1 ∈ s <;> by_cases ht : xb.2 ∈ t <;> simp [f, g, hs, ht]
  rw [heq, integral_indicator_one (hs.prod ht), integral_indicator_one (hs.prod ht)] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

end LinearPointwiseFull.DistalJoiningMeasure

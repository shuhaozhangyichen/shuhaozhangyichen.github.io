module

public import LinearPointwiseFull.ExternalPublished
public import LinearPointwiseFull.AverageAlgebra
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-!
# Identification of the weak-mixing limit

The existing published L2 theorem identifies any almost-everywhere limit of
the actual averages. The manuscript's new almost-everywhere convergence must
still be proved: it remains an explicit argument of the final theorem here.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace LinearPointwiseFull.WeakMixingIdentification

variable {X : Type*} [MeasurableSpace X]

/-- An a.e. convergent sequence has the limit supplied by convergence in
measure. The subsequence is extracted by Mathlib's genuine measure theorem. -/
theorem ae_tendsto_of_exists_limit_of_tendstoInMeasure
    {E : Type*} [EMetricSpace E] (μ : Measure X)
    {F : ℕ → X → E} {g : X → E}
    (hae : ∀ᵐ x ∂μ, ∃ L : E, Tendsto (fun N => F N x) atTop (𝓝 L))
    (hmeasure : TendstoInMeasure μ F atTop g) :
    ∀ᵐ x ∂μ, Tendsto (fun N => F N x) atTop (𝓝 (g x)) := by
  obtain ⟨ns, hns, hsub⟩ := hmeasure.exists_seq_tendsto_ae
  filter_upwards [hae, hsub] with x hx hs
  obtain ⟨L, hL⟩ := hx
  have heq : L = g x := tendsto_nhds_unique (hL.comp hns.tendsto_atTop) hs
  rwa [heq] at hL

/-- The second exact target follows from the first exact target and the
registered published L2 theorem. This does not prove either target alone. -/
theorem weakMixingLimit_of_fullPointwise (hmain : FullPointwiseStatement X) :
    WeakMixingLimitStatement X := by
  intro μ hμ T hT hwm d a f ha ha0 hf
  let : IsProbabilityMeasure μ := hμ
  cases d with
  | zero =>
      filter_upwards [] with x
      simpa using tendsto_multipleAverage_empty T a f x
  | succ d =>
      have hL2 := Published.bergelson_weak_mixing_linear_L2 μ T hT hwm
        (d + 1) (Nat.succ_pos d) a f ha ha0 hf
      have hmeasure : TendstoInMeasure μ (fun N => multipleAverage T a f N)
          atTop (fun _ => ∏ j, ∫ y, f j y ∂μ) :=
        tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hL2
      exact ae_tendsto_of_exists_limit_of_tendstoInMeasure μ
        (hmain μ hμ T hT (d + 1) a f hf) hmeasure

end LinearPointwiseFull.WeakMixingIdentification

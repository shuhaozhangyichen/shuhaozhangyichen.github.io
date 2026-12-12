module

public import LinearPointwiseFull.ObservationAverages
public import LinearPointwiseFull.DifferencingSlopes
public import LinearPointwiseFull.QuadraticLimit

/-!
# The shared-observation induction step

The hypothesis `CenteredTesting` below is the smaller-family induction
hypothesis. It is applied to explicit, proved-centered residual inputs.
The final finite-family theorem must discharge this hypothesis by induction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology
open LinearPointwiseFull.ConditionalBessel
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.ConditionalRankTest
open LinearPointwiseFull.SharedObservation
open LinearPointwiseFull.CenteredKernelInputs
open LinearPointwiseFull.SelectedExtension
open LinearPointwiseFull.ConditionalCorrelation
open LinearPointwiseFull.RankDifferencing
open LinearPointwiseFull.TimeShiftAveraging

namespace LinearPointwiseFull.RepeatedObservation

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X]
variable (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
variable {J : Type*} [Fintype J]
variable (sys : J → ObservationSystem μ π T) (p : J → ℤ)

/-- The normalized testing conclusion for a fixed family of actual systems.
This is a proposition to be proved, not an external input. -/
def CenteredTesting : Prop :=
  ∀ (g : ∀ j, (sys j).Y → ℝ), (∀ j, Measurable (g j)) →
    (∀ j y, ‖g j y‖ ≤ 1) →
    (∃ i, factorAverage (sys i).mass (sys i).factor (g i)
      =ᵐ[(sys i).mass.map (sys i).factor] 0) →
    ∀ F : RankTestFamily μ π, RankGrowth (Fintype.card J - 1) F.budget →
      Tendsto (systemAverage μ π T sys p g F) atTop (𝓝 0)

variable [LinearOrder J]

/-- Apply the smaller-family conclusion only to the explicit centered
terms of the telescoping identity. -/
theorem sub_mean_average_tendsto_zero
    (hIH : CenteredTesting μ π T sys p)
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1) (F : RankTestFamily μ π)
    (hF : RankGrowth (Fintype.card J - 1) F.budget) :
    Tendsto (fun m => systemAverage μ π T sys p g F m -
      systemAverage μ π T sys p (meanInputs μ π T sys g) F m) atTop (𝓝 0) := by
  have hterm (i : J) : Tendsto
      (systemAverage μ π T sys p (telescopingInputs μ π T sys g i) F) atTop (𝓝 0) :=
    hIH _ (measurable_telescopingInputs μ π T sys g hg i)
      (norm_telescopingInputs_le_one μ π T sys g hgb i)
      ⟨i, telescopingInputs_centered μ π T sys g hg hgb i⟩ F hF
  have hs := (tendsto_finset_sum Finset.univ (fun i hi => hterm i)).const_mul 2
  have hs0 : Tendsto (fun m => 2 * ∑ i,
      systemAverage μ π T sys p (telescopingInputs μ π T sys g i) F m) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, mul_zero] using hs
  exact hs0.congr (fun m => (systemAverage_centered_telescope μ π T sys p g hg hgb F m).symm)

variable [StandardBorelSpace Z] [Nonempty Z]

/-- Freeze one input different from a retained centered input. This avoids
any preliminary expansion of the original inputs into all possible subsets. -/
theorem frozen_observation_step
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    (hIH : CenteredTesting μ π T sys p)
    (b₀ p₀ : ℤ) (hseparate : ∀ j, (sys j).slope ≠ b₀)
    (f₀ : X → ℝ) (hf₀ : Measurable f₀) (hf₀b : ∀ x, ‖f₀ x‖ ≤ 1)
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (i₀ : J) (hcenter : factorAverage (sys i₀).mass (sys i₀).factor (g i₀)
      =ᵐ[(sys i₀).mass.map (sys i₀).factor] 0)
    (F : RankTestFamily μ π) (hF : RankGrowth (Fintype.card J) F.budget) :
    Tendsto (fun m => observedAverage μ (fun j => (sys j).kernel) T b₀
      (fun j => (sys j).slope) p₀ p f₀ g (F.test m) m) atTop (𝓝 0) := by
  obtain ⟨q, hq, c, hc, hcne⟩ := exists_differencing_parameters b₀
    (fun j => (sys j).slope) (fun j => (sys j).slope_ne_zero) hseparate
  let G : ℤ → ℤ → ∀ j, (sys j).Y → ℝ := fun l l' j y =>
    g j (integerIterate (sys j).action (c j * l) y) *
      g j (integerIterate (sys j).action (c j * l') y)
  have hG (l l' : ℤ) (j : J) : Measurable (G l l' j) :=
    ((hg j).comp (measurable_integerIterate (sys j).action _)).mul
      ((hg j).comp (measurable_integerIterate (sys j).action _))
  have hGb (l l' : ℤ) (j : J) (y : (sys j).Y) : ‖G l l' j y‖ ≤ 1 :=
    norm_mul_le_one (hgb j _) (hgb j _)
  let Fd : ℤ → ℤ → RankTestFamily μ π := fun l l' =>
    F.difference μ π hπ T S hT hfactor b₀ q l l'
  have hFd (l l' : ℤ) : RankGrowth (Fintype.card J - 1) (Fd l l').budget := by
    have hcpos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨i₀⟩
    have hF' : RankGrowth (Fintype.card J - 1 + 1) F.budget := by
      rwa [Nat.sub_add_cancel hcpos]
    exact hF'.square
  let D : ℤ → ℤ → ℕ → ℝ := fun l l' => systemAverage μ π T sys p (G l l') (Fd l l')
  let M : ℤ → ℤ → ℕ → ℝ := fun l l' =>
    systemAverage μ π T sys p (meanInputs μ π T sys (G l l')) (Fd l l')
  let C : ℕ → ℝ := fun H => (∑ l : Fin H, ∑ l' : Fin H,
    ∫ z, ‖factorAverage (sys i₀).mass (sys i₀).factor
      (G (l.val + 1) (l'.val + 1) i₀) z‖ ∂(sys i₀).mass.map (sys i₀).factor) / (H : ℝ)^2
  let E : ℕ → ℕ → ℝ := fun H m =>
    (∑ l : Fin H, ∑ l' : Fin H, (D (l.val + 1) (l'.val + 1) m -
      M (l.val + 1) (l'.val + 1) m)) / (H : ℝ)^2 +
        2 * (((q * H : ℕ) : ℝ) / (m : ℝ))
  have hC : Tendsto C atTop (𝓝 0) :=
    tendsto_double_conditionalMean_succ_zero (sys i₀).mass (sys i₀).factor
      (sys i₀).factor_measurable (sys i₀).action (sys i₀).baseAction
      (sys i₀).action_preserving (sys i₀).factor_semiconj
      (hg i₀).stronglyMeasurable (hgb i₀) (c i₀)
      ((sys i₀).relative_mixing (g i₀) (hg i₀) (hgb i₀) hcenter (c i₀) (hcne i₀))
  have hE : ∀ H, 0 < H → Tendsto (E H) atTop (𝓝 0) := by
    intro H hH
    have hdiff (l l' : Fin H) : Tendsto
        (fun m => D (l.val + 1) (l'.val + 1) m - M (l.val + 1) (l'.val + 1) m)
        atTop (𝓝 0) :=
      sub_mean_average_tendsto_zero μ π T sys p hIH (G _ _) (hG _ _) (hGb _ _) (Fd _ _) (hFd _ _)
    have hsum := tendsto_finset_sum Finset.univ (fun l hl =>
      tendsto_finset_sum Finset.univ (fun l' hl' => hdiff l l'))
    have hmain := hsum.div_const ((H : ℝ)^2)
    have herror := (fixed_shift_error_tendsto_zero ((q * H : ℕ) : ℝ)).const_mul 2
    simpa only [E, Finset.sum_const_zero, zero_div, mul_zero, add_zero] using hmain.add herror
  apply tendsto_zero_of_quadratic_errors _ C E hC hE
  intro H hH
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hdiff := observedAverage_sq_le_correlationAverage μ (fun j => (sys j).kernel) T b₀
    (fun j => (sys j).slope) p₀ p f₀ g (fun j => (sys j).action) q c hT
    (fun j => (sys j).joining_preserving) hf₀ hf₀b hg hgb hc
    (F.test m) (F.measurable m) (F.bounded m) m H hm hH
  have hcavg : correlationAverage μ (fun j => (sys j).kernel) T b₀
      (fun j => (sys j).slope) p g (fun j => (sys j).action) q c (F.test m) m H =
      (∑ l : Fin H, ∑ l' : Fin H, D (l.val + 1) (l'.val + 1) m) / (H : ℝ)^2 := rfl
  rw [hcavg] at hdiff
  have hM : (∑ l : Fin H, ∑ l' : Fin H, M (l.val + 1) (l'.val + 1) m) /
      (H : ℝ)^2 ≤ C H := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply Finset.sum_le_sum
    intro l hl
    apply Finset.sum_le_sum
    intro l' hl'
    exact (le_abs_self _).trans (norm_systemAverage_meanInputs_le μ π T sys p
      (G _ _) hT (hG _ _) (hGb _ _) (Fd _ _) m i₀)
  have hsplit :
      (∑ l : Fin H, ∑ l' : Fin H, D (l.val + 1) (l'.val + 1) m) / (H : ℝ)^2 +
        2 * (((q * H : ℕ) : ℝ) / (m : ℝ)) =
      (∑ l : Fin H, ∑ l' : Fin H, M (l.val + 1) (l'.val + 1) m) / (H : ℝ)^2 + E H m := by
    simp only [E, Finset.sum_sub_distrib, sub_div]
    ring
  exact hdiff.trans (hsplit.le.trans (add_le_add hM le_rfl))

end LinearPointwiseFull.RepeatedObservation

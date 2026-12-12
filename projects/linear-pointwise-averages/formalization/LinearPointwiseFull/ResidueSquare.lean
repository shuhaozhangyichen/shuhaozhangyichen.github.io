module

public import LinearPointwiseFull.SelectedWitnessTests
public import LinearPointwiseFull.ResidueBlocks
public import LinearPointwiseFull.ResiduePhase

@[expose] public section

/-!
# Section 7 at the times of the suspension

Fix a phase s. For the second average, an integer time Bn+t corresponds
to n iterates of the signed diagonal action followed by a residue shift.
Condition on the anchor for this discrete sequence and sum over the B
residues. Integrating over s recovers the selected laws used by the witness
argument, with the last incomplete block controlled by the lower cutoff.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace LinearPointwiseFull.ResidueSquare

open AdmissibleGeometry SelectedExtensionFlow SelectedLaw SelectedMeasures
  SelectedMarginals FlowAverages SelectedTensor SelectedExtension SelectedWitnessTests

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  {J : Type*} [Fintype J] [DecidableEq J]

/-- The limiting square is obtained from the discrete conditional identity
at each residue, with the same sequence of lengths for both limits. -/
theorem square_identity {ν : Measure Y} (S : ProbabilityFlow Y ν)
    (a : J → ℤ) (b : J) (hb : a b ≠ 0)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ j, MeasurePreserving (fun x : J → Y => x j) ρ ν)
    (hinv : ∀ t, MeasurePreserving (diagonalAction S (fun j => (a j : ℝ)) t) ρ ρ)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLone : ∀ n y, 1 ≤ L n y)
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hmin : ∀ n y, K n ≤ (L n y : ℝ))
    (σ : Measure (J → J → Y))
    (hρlimit : IsSlotLimit
      (fun n => selectedMeasure volume ν (lengthWeight (L n))
        (flowSample S.action (fun j => (a j : ℝ)))) ρ)
    (hσlimit : IsSlotLimit
      (fun n => selectedMeasure volume ρ (lengthWeight (fun z : J → Y => L n (z b)))
        (flowSample (rescaledFlow S a b ρ hinv).action (fun j => (a j : ℝ)))) σ)
    (f : J → Y → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i y, ‖f i y‖ ≤ 1) :
    (∫ z, slotProduct f (fun j => z j b) * slotProduct f (z b) ∂σ) =
      ∫ y, (factorAverage ρ (fun z => z b) (slotProduct f) y) ^ 2 ∂ν := by
  let p : (J → Y) → Y := fun z => z b
  let g := factorAverage ρ p (slotProduct f)
  let R := rescaledFlow S a b ρ hinv
  let c := fun j => (a j : ℝ)
  let U := slotProduct (mulAt f b g)
  let W := slotProduct (rowColumnSlots f b)
  let H := U ∘ flowSample S.action c
  let V := W ∘ flowSample R.action c
  have hQ := measurable_slotProduct f hf
  have hQb := norm_slotProduct_le_one f hfb
  have hg : Measurable g :=
    (stronglyMeasurable_factorAverage ρ p hQ.stronglyMeasurable).measurable
  have hgb : ∀ y, ‖g y‖ ≤ 1 := norm_factorAverage_le ρ p hQb
  have hU := measurable_slotProduct _ (measurable_mulAt f b g hf hg)
  have hUb := norm_slotProduct_le_one _ (norm_mulAt_le_one f b g hfb hgb)
  have hW := measurable_slotProduct _ (measurable_rowColumnSlots f b hf)
  have hWb := norm_slotProduct_le_one _ (norm_rowColumnSlots_le_one f b hfb)
  have hS := measurable_flowSample S.action S.jointly_measurable c
  have hR := measurable_flowSample R.action R.jointly_measurable c
  have hne (n y) : L n y ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hLone n y))
  have hp : Measurable p := measurable_pi_apply b
  have hbase : ρ.map p = ν := (hmarg b).map_eq
  have hprob : IsProbabilityMeasure ν := by rw [← hbase]; infer_instance
  have hfirst : Tendsto (fun n => ∫ y,
      weightedTimeAverage volume (lengthWeight (L n)) id H y ∂ν)
      atTop (𝓝 (∫ z, U z ∂ρ)) := by
    apply (hρlimit (mulAt f b g) (measurable_mulAt f b g hf hg)
      (norm_mulAt_le_one f b g hfb hgb)).congr
    intro n
    exact integral_selectedMeasure_symm volume ν _ (measurable_lengthWeight _ (hLm n))
      (lintegral_lengthWeight _ (hne n)) _ hS U hU hUb
  have hsecond : Tendsto (fun n => ∫ z,
      weightedTimeAverage volume (lengthWeight (L n ∘ p)) id V z ∂ρ)
      atTop (𝓝 (∫ z, W z ∂σ)) := by
    apply (hσlimit (rowColumnSlots f b) (measurable_rowColumnSlots f b hf)
      (norm_rowColumnSlots_le_one f b hfb)).congr
    intro n
    exact integral_selectedMeasure_symm volume ρ _ (measurable_lengthWeight _ ((hLm n).comp hp))
      (lintegral_lengthWeight _ (fun z => hne n (p z))) _ hR W hW hWb
  let B := (a b).natAbs
  have hB : 0 < B := Int.natAbs_pos.mpr hb
  have he : a b * (a b).sign = (B : ℤ) := by
    rw [mul_comm, Int.sign_mul_self_eq_natAbs]
  have hcut := ResidueBlocks.tendsto_sub_of_residues ν ρ p hp
    H (hU.comp hS) (fun ty => hUb _) V (hW.comp hR) (fun tz => hWb _)
    L hLm K hK hmin B hB (fun M hM s t => by
      have h := ResiduePhase.finite_identity S a b hb B (a b).sign he ρ hinv M hM f hf hfb s t
      rw [(hmarg b).map_eq] at h
      exact h)
  have hlim := sub_eq_zero.mp (tendsto_nhds_unique (hsecond.sub hfirst) hcut)
  calc
    _ = ∫ z, W z ∂σ :=
      integral_congr_ae (ae_of_all _ fun z => (slotProduct_rowColumnSlots f b z).symm)
    _ = ∫ z, U z ∂ρ := hlim
    _ = ∫ z, slotProduct f z * g (z b) ∂ρ :=
      integral_congr_ae (ae_of_all _ fun z => slotProduct_mulAt f b g z)
    _ = _ := by
      have h := integral_factorAverage_sq ρ p hp hQ.stronglyMeasurable hQb
      rw [hbase] at h
      exact h

/-- The actual copied selected law contains the upgraded positive correlation.
No assertion that its tests are conditionally centred is bundled into this
statement; that follows separately from the newly proved conditional laws. -/
theorem positive_upgraded_correlation {B : Type*} [MeasurableSpace B]
    (ν : Measure Y) (S : ProbabilityFlow Y ν)
    (a : J → ℤ) (b : J) (hb : a b ≠ 0)
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hmarg : ∀ j, MeasurePreserving (fun x : J → Y => x j) ρ ν)
    (hinv : ∀ t, MeasurePreserving (diagonalAction S (fun j => (a j : ℝ)) t) ρ ρ)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLone : ∀ n y, 1 ≤ L n y)
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hmin : ∀ n y, K n ≤ (L n y : ℝ))
    (σ : Measure (J → J → Y))
    (hρlimit : IsSlotLimit
      (fun n => selectedMeasure volume ν (lengthWeight (L n))
        (flowSample S.action (fun j => (a j : ℝ)))) ρ)
    (hσlimit : IsSlotLimit
      (fun n => selectedMeasure volume ρ (lengthWeight (fun z : J → Y => L n (z b)))
        (flowSample (rescaledFlow S a b ρ hinv).action (fun j => (a j : ℝ)))) σ)
    (active : Finset J) (hbactive : b ∈ active)
    (P : Y → B) (hP : Measurable P)
    (φ : J → B → ℝ) (hφ : ∀ j, Measurable (φ j)) (hφb : ∀ j v, ‖φ j v‖ ≤ 1)
    (H : J → Y → ℝ) (hH : ∀ j, Measurable (H j)) (hHb : ∀ j y, ‖H j y‖ ≤ 1)
    (hcorr : (∫ z, (∏ j, φ j (P (z j))) * ∏ j ∈ active, H j (z j) ∂ρ) ≠ 0) :
    0 < ∫ z, upgradedParameter b φ (fun i j => P (z i j)) *
      ∏ j ∈ active, upgradedTest active b H j (z j) ∂σ := by
  let f := qSlots active b P φ H
  have hf := measurable_qSlots active b P hP φ hφ H hH
  have hfb := norm_qSlots_le_one active b P φ hφb H hHb
  have hc : (∫ z, H b (z b) * slotProduct f z ∂ρ) ≠ 0 := by
    simpa only [f, old_correlation_integrand active b hbactive] using hcorr
  have hp := integral_factorAverage_sq_pos ρ (fun z : J → Y => z b) (measurable_pi_apply b)
    (measurable_slotProduct f hf).stronglyMeasurable (hH b).stronglyMeasurable
    (norm_slotProduct_le_one f hfb) (hHb b) hc
  rw [(hmarg b).map_eq, ← square_identity S a b hb ρ hmarg hinv L hLm hLone K hK hmin
    σ hρlimit hσlimit f hf hfb] at hp
  simpa only [f, upgraded_correlation_integrand active b hbactive] using hp

end LinearPointwiseFull.ResidueSquare

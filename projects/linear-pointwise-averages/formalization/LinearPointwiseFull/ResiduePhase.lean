module

public import LinearPointwiseFull.DiscreteResidues
public import LinearPointwiseFull.SelectedExtensionFlow
public import LinearPointwiseFull.DistalFlowPowers

@[expose] public section

/-!
# Applying the discrete residue identity at a fixed real phase

Translate each old slot test by its phase before applying the time-one
identity. The conditional mean of the translated product is equivariant
almost everywhere. All integer translates use a single conull set.
-/

open MeasureTheory Filter

namespace LinearPointwiseFull.ResiduePhase

open AdmissibleGeometry SelectedExtensionFlow DistalFlowPowers FlowAverages
  SelectedLaw SelectedExtension SelectedTensor DiscreteResidues

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (S : ProbabilityFlow Y ν) {J : Type*} (a : J → ℤ)

theorem diag_time_one (k : ℤ) :
    (diag (S.timeEquiv 1) a k : (J → Y) → (J → Y)) =
      diagonalAction S (fun i => (a i : ℝ)) k := by
  funext z i
  rw [diag_apply, integerIterate_timeEquiv, mul_one, Int.cast_mul]
  rfl

theorem phase_sample (s : ℝ) (k : ℕ) (y : Y) :
    diagonalAction S (fun i => (a i : ℝ)) s (sample (S.timeEquiv 1) a k y) =
      flowSample S.action (fun i => (a i : ℝ)) ((k : ℝ) + s, y) := by
  funext i
  simp only [flowSample, diagonalAction, sample, integerIterate_timeEquiv, mul_one,
    ← S.add, Int.cast_mul, Int.cast_natCast]
  congr 1
  ring

variable [Fintype J] [DecidableEq J] (b : J) (hb : a b ≠ 0)
    (B : ℕ) (ε : ℤ) (he : a b * ε = (B : ℤ))
    (ρ : Measure (J → Y)) [IsProbabilityMeasure ρ]
    (hinv : ∀ t, MeasurePreserving (diagonalAction S (fun i => (a i : ℝ)) t) ρ ρ)

include hb he

omit [IsProbabilityMeasure ρ] in
/-- Both tests in a copied orbit at time `B n + t + s` are exactly the
discrete tests for the phase-translated functions at residue `t`. -/
theorem row_column_phase (f : J → Y → ℝ) (s : ℝ) (t n : ℕ) (z : J → Y) :
    slotProduct (rowColumnSlots f b)
      (flowSample (rescaledFlow S a b ρ hinv).action (fun i => (a i : ℝ))
        (((B * n + t : ℕ) : ℝ) + s, z)) =
    slotProduct (rowColumnSlots (shifted (S.timeEquiv 1) a t
      (fun i y => f i (S.action ((a i : ℝ) * s) y))) b)
      (secondSample (S.timeEquiv 1) a ε n z) := by
  let q := ((B * n + t : ℕ) : ℝ) + s
  let R := rescaledFlow S a b ρ hinv
  let c : J → ℝ := fun i => (a i : ℝ)
  have hcol : (fun i => flowSample R.action c (q, z) i b) =
      flowSample S.action c (q, z b) := by
    funext i
    exact anchor_semiconj S a b hb (c i * q) z
  have hrow : flowSample R.action c (q, z) b = diagonalAction S c q z := by
    funext i
    change S.action ((a i : ℝ) / (a b : ℝ) * ((a b : ℝ) * q)) (z i) =
      S.action ((a i : ℝ) * q) (z i)
    rw [← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hb)]
  have hk : ε * (a b * (n : ℤ)) + t = ((B * n + t : ℕ) : ℤ) := by
    push_cast
    rw [← he]
    ring
  rw [slotProduct_rowColumnSlots, hcol, hrow, row_column _ a b B ε he, hk, diag_time_one]
  change _ = slotProduct f (diagonalAction S c s (sample (S.timeEquiv 1) a (B * n + t) (z b))) *
    slotProduct f (diagonalAction S c s (diagonalAction S c (((B * n + t : ℕ) : ℤ) : ℝ) z))
  rw [phase_sample, ← diagonalAction_add, Int.cast_natCast, add_comm s]

variable [StandardBorelSpace Y] [Nonempty Y]

/-- Fixed-phase form of the finite identity for the actual rescaled flow.
The anchor marginal here is the pushforward of the invariant law itself. -/
theorem finite_identity
    (M : Y → ℕ) (hM : Measurable M)
    (f : J → Y → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i y, ‖f i y‖ ≤ 1)
    (s : ℝ) (t : ℕ) :
    (∫ z, avg (M (z b)) (fun n =>
      slotProduct (rowColumnSlots f b)
        (flowSample (rescaledFlow S a b ρ hinv).action (fun i => (a i : ℝ))
          (((B * n + t : ℕ) : ℝ) + s, z))) ∂ρ) =
    ∫ y, avg (M y) (fun n =>
      slotProduct (mulAt f b (factorAverage ρ (fun z => z b) (slotProduct f)))
        (flowSample S.action (fun i => (a i : ℝ)) (((B * n + t : ℕ) : ℝ) + s, y)))
      ∂ρ.map (fun z => z b) := by
  let c := fun i => (a i : ℝ)
  let p := fun z : J → Y => z b
  let U := fun r : ℝ => MeasurableEquiv.piCongrRight (fun i => S.timeEquiv (c i * r))
  let V := fun r : ℝ => S.timeEquiv (c b * r)
  let F := fun i y => f i (S.action (c i * s) y)
  let g := factorAverage ρ p (slotProduct f)
  let G := factorAverage ρ p (slotProduct F)
  have hp : Measurable p := measurable_pi_apply b
  have hU (r : ℝ) : MeasurePreserving (U r) ρ ρ := hinv r
  have hV (r : ℝ) : MeasurePreserving (V r) (ρ.map p) (ρ.map p) := by
    refine ⟨(V r).measurable, ?_⟩
    rw [Measure.map_map (V r).measurable hp]
    change ρ.map (p ∘ U r) = _
    rw [← Measure.map_map hp (U r).measurable, (hU r).map_eq]
  have hc : G =ᵐ[ρ.map p] fun y => g (V s y) :=
    factorAverage_comp ρ p hp (U s) (V s) (hU s) (ae_of_all ρ fun _ => rfl)
      (measurable_slotProduct f hf).stronglyMeasurable
  have hc' : ∀ᵐ y ∂ρ.map p, ∀ k : ℕ,
      G (sample (S.timeEquiv 1) a k y b) = g (V s (sample (S.timeEquiv 1) a k y b)) := by
    apply ae_all_iff.mpr
    intro k
    have hks : (fun y => sample (S.timeEquiv 1) a k y b) = V k := by
      funext y
      simp only [sample, integerIterate_timeEquiv, mul_one, Int.cast_mul, Int.cast_natCast]
      rfl
    simp_rw [show ∀ y, sample (S.timeEquiv 1) a k y b = V k y from congrFun hks]
    exact (hV k).quasiMeasurePreserving.ae hc
  have hd (k : ℤ) : MeasurePreserving (diag (S.timeEquiv 1) a k) ρ ρ := by
    rw [diag_time_one]
    exact hinv _
  have hF (i : J) : Measurable (F i) := (hf i).comp (S.preserving _).measurable
  simp_rw [row_column_phase S a b hb B ε he ρ hinv f s t]
  refine (DiscreteResidues.finite_identity (S.timeEquiv 1) a b B ε he ρ hd M hM F hF
    (fun i y => hfb i _) t).trans ?_
  apply integral_congr_ae
  filter_upwards [hc'] with y hy
  apply congrArg (avg (M y))
  funext n
  let k := B * n + t
  rw [slotProduct_mulAt, slotProduct_mulAt, ← phase_sample]
  change slotProduct F (sample (S.timeEquiv 1) a k y) *
      G (sample (S.timeEquiv 1) a k y b) = _
  rw [hy k]
  rfl

end LinearPointwiseFull.ResiduePhase

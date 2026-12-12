module

public import LinearPointwiseFull.DiscreteCube
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sampling on a single conditional fibre

For a selected length the event may depend on the pair of observations.
Sample independent copies of the second observation, use the finite maximum
for the selected part, and bound the remaining positive excess by symmetry
among all samples. The resulting cost is the one in Section 6, Step 2.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal
namespace LinearPointwiseFull.DiscreteSampling

variable {X W Y : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]

private theorem integrable_unit {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {f : A → ℝ} (hf : Measurable f) (hb : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun a => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb a).1]
    exact (hb a).2)

variable {r : ℕ} [NeZero r]

noncomputable def sampleMax (g : W → ℝ) (s : Fin r → W) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => g (s j))

noncomputable def excess (g : W → ℝ) (w : W) (s : Fin r → W) : ℝ :=
  max (g w - sampleMax g s) 0

private theorem measurable_sampleMax {A : Type*} [MeasurableSpace A] {g : A → Fin r → ℝ}
    (hg : ∀ i, Measurable fun a => g a i) :
    Measurable fun a => Finset.univ.sup' Finset.univ_nonempty (g a) := by
  let f (j : Fin r) (a : A) := g a j
  have h := Finset.measurable_sup' (s := Finset.univ) Finset.univ_nonempty
    (f := f) (fun i _ => hg i)
  have he : (fun a => Finset.univ.sup' Finset.univ_nonempty (g a)) =
      Finset.univ.sup' Finset.univ_nonempty f := by
    funext a
    simp only [Finset.sup'_apply]
    rfl
  rw [he]
  exact h

omit [MeasurableSpace W] in
private theorem sampleMax_unit {g : W → ℝ} (hb : ∀ w, g w ∈ Set.Icc (0 : ℝ) 1)
    (s : Fin r → W) : sampleMax g s ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨(hb (s 0)).1.trans (Finset.le_sup' (fun j => g (s j)) (Finset.mem_univ 0)),
    (Finset.sup'_le_iff _ _).mpr fun j _ => (hb (s j)).2⟩

omit [MeasurableSpace W] in
private theorem excess_unit {g : W → ℝ} (hb : ∀ w, g w ∈ Set.Icc (0 : ℝ) 1)
    (w : W) (s : Fin r → W) : excess g w s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_right _ _, max_le ((sub_le_self _ (sampleMax_unit hb s).1).trans (hb w).2)
    zero_le_one⟩

private theorem measurable_excess {g : W → ℝ} (hg : Measurable g) :
    Measurable fun q : W × (Fin r → W) => excess g q.1 q.2 := by
  have hm : Measurable fun q : W × (Fin r → W) => sampleMax g q.2 :=
    measurable_sampleMax (g := fun (q : W × (Fin r → W)) j => g (q.2 j))
      (fun j => hg.comp ((measurable_pi_apply j).comp measurable_snd))
  exact ((hg.comp measurable_fst).sub hm).max measurable_const

omit [MeasurableSpace W] in
/-- Only a strict winner contributes to this sum. All ties contribute zero. -/
theorem sum_excess_le_one (g : W → ℝ) (hb : ∀ w, g w ∈ Set.Icc (0 : ℝ) 1)
    (v : Fin (r+1) → W) :
    (∑ i : Fin (r+1), excess g (v i) (fun j => v (i.succAbove j))) ≤ 1 := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => g (v i))
  rw [Finset.sum_eq_single a]
  · exact (excess_unit hb _ _).2
  · intro b _ hne
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne.symm
    have h₁ := Finset.le_sup' (fun i => g (v i)) (Finset.mem_univ b)
    have h₂ := Finset.le_sup' (fun i => g (v (b.succAbove i))) (Finset.mem_univ j)
    rw [ha] at h₁
    rw [hj] at h₂
    exact max_eq_right (sub_nonpos.mpr (h₁.trans h₂))
  · simp

/-- Symmetrize the original sample with the r independent copies. -/
theorem integral_excess_le (κ : Measure W) [IsProbabilityMeasure κ]
    (g : W → ℝ) (hg : Measurable g) (hb : ∀ w, g w ∈ Set.Icc (0 : ℝ) 1)
    (r : ℕ) [NeZero r] :
    (∫ w, ∫ s, excess g w s ∂Measure.pi (fun _ : Fin r => κ) ∂κ) ≤ 1 / (r + 1 : ℝ) := by
  let ν := Measure.pi (fun _ : Fin (r+1) => κ)
  let τ := Measure.pi (fun _ : Fin r => κ)
  let G (q : W × (Fin r → W)) := excess g q.1 q.2
  let F (i : Fin (r+1)) (v : Fin (r+1) → W) := G (MeasurableEquiv.piFinSuccAbove (fun _ => W) i v)
  have hG : Measurable G := measurable_excess hg
  have hGi : Integrable G (κ.prod τ) := integrable_unit hG fun q => excess_unit hb _ _
  have hFi (i : Fin (r+1)) : Integrable (F i) ν :=
    integrable_unit (hG.comp (MeasurableEquiv.piFinSuccAbove (fun _ => W) i).measurable)
      (fun v => excess_unit hb _ _)
  have he (i : Fin (r+1)) : (∫ v, F i v ∂ν) = ∫ q, G q ∂κ.prod τ :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (r+1) => κ) i).integral_comp' G
  have hsum : (∫ v, ∑ i, F i v ∂ν) ≤ ∫ _v, (1 : ℝ) ∂ν :=
    integral_mono (integrable_finsetSum _ fun i _ => hFi i) (integrable_const _)
      (fun v => sum_excess_le_one g hb v)
  rw [integral_finsetSum _ (fun i _ => hFi i)] at hsum
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, integral_const, probReal_univ, one_smul] at hsum
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < r+1)).mpr
  rw [mul_comm, ← integral_prod G hGi]
  exact hsum

private theorem integral_le_const_prob {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ} {c : ℝ} (hf : Integrable f μ) (hb : ∀ a, f a ≤ c) :
    (∫ a, f a ∂μ) ≤ c := by
  simpa using integral_mono hf (integrable_const c) hb

private theorem integral_unit {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ} (hf : Measurable f) (hb : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    (∫ a, f a ∂μ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg (fun a => (hb a).1),
    integral_le_const_prob (integrable_unit hf hb) (fun a => (hb a).2)⟩

/-- An event need only be independent of x. Dependence on the pair (x,w)
is allowed. The measure μ represents the conditional law on a fixed fibre. -/
theorem sample_event_cost (μ : Measure Y) [IsProbabilityMeasure μ]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (κ : Measure W) [IsProbabilityMeasure κ]
    (x : Y → X) (w : Y → W) (hx : Measurable x) (hw : Measurable w)
    (E : Set Y) (hprod : μ.map (fun y => (x y, w y)) = ρ.prod κ)
    (hsel : (μ.restrict E).map x = μ E • ρ)
    (h : X → W → ℝ) (hm : Measurable (Function.uncurry h))
    (hb : ∀ a b, h a b ∈ Set.Icc (0 : ℝ) 1)
    (r : ℕ) [NeZero r] (C : ℝ)
    (hC : ∀ s : Fin r → W, (∫ a, sampleMax (h a) s ∂ρ) ≤ C) :
    (∫ y in E, h (x y) (w y) ∂μ) ≤ (μ E).toReal * C + 1 / (r + 1 : ℝ) := by
  let τ := Measure.pi (fun _ : Fin r => κ)
  let M (q : X × (Fin r → W)) := sampleMax (h q.1) q.2
  let A (a : X) := ∫ s, M (a,s) ∂τ
  let R (q : (X × W) × (Fin r → W)) := excess (h q.1.1) q.1.2 q.2
  let B (p : X × W) := ∫ s, R (p,s) ∂τ
  have hMm : Measurable M :=
    measurable_sampleMax (g := fun (q : X × (Fin r → W)) j => h q.1 (q.2 j)) (fun j =>
      hm.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have hMb (q) : M q ∈ Set.Icc (0 : ℝ) 1 := sampleMax_unit (hb _) _
  have hRm : Measurable R :=
    ((hm.comp measurable_fst).sub (hMm.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd))).max measurable_const
  have hRb (q) : R q ∈ Set.Icc (0 : ℝ) 1 := excess_unit (hb _) _ _
  have hAm : Measurable A := hMm.stronglyMeasurable.integral_prod_right'.measurable
  have hBm : Measurable B := hRm.stronglyMeasurable.integral_prod_right'.measurable
  have hAb (a) : A a ∈ Set.Icc (0 : ℝ) 1 :=
    integral_unit (hMm.comp measurable_prodMk_left) (fun s => hMb (a,s))
  have hBb (p) : B p ∈ Set.Icc (0 : ℝ) 1 :=
    integral_unit (hRm.comp measurable_prodMk_left) (fun s => hRb (p,s))
  have hA : (∫ y in E, A (x y) ∂μ) ≤ (μ E).toReal * C := by
    rw [← integral_map hx.aemeasurable hAm.aestronglyMeasurable, hsel,
      integral_smul_measure, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hMi : Integrable M (ρ.prod τ) := integrable_unit hMm hMb
    unfold A
    rw [← integral_prod M hMi, integral_prod_symm M hMi]
    exact integral_le_const_prob hMi.integral_prod_right hC
  have hBi : Integrable (fun y => B (x y,w y)) μ :=
    integrable_unit (hBm.comp (hx.prodMk hw)) (fun y => hBb (x y, w y))
  have hB : (∫ y in E, B (x y,w y) ∂μ) ≤ 1 / (r + 1 : ℝ) := by
    refine (setIntegral_le_integral hBi (ae_of_all _ fun y => (hBb (x y,w y)).1)).trans ?_
    rw [← integral_map (hx.prodMk hw).aemeasurable hBm.aestronglyMeasurable, hprod]
    have hi : Integrable B (ρ.prod κ) := integrable_unit hBm hBb
    rw [integral_prod B hi]
    exact integral_le_const_prob hi.integral_prod_left (fun a =>
      integral_excess_le κ (h a) (hm.comp measurable_prodMk_left) (hb a) r)
  have hAi : Integrable (fun y => A (x y)) (μ.restrict E) :=
    integrable_unit (hAm.comp hx) (fun y => hAb (x y))
  have hi : Integrable (fun y => h (x y) (w y)) (μ.restrict E) :=
    integrable_unit (hm.comp (hx.prodMk hw)) (fun y => hb (x y) (w y))
  refine le_trans ?_ (add_le_add hA hB)
  rw [← integral_add hAi hBi.integrableOn]
  apply integral_mono hi (hAi.add hBi.integrableOn)
  intro y
  have hmi : Integrable (fun s => M (x y,s)) τ :=
    integrable_unit (hMm.comp measurable_prodMk_left) (fun s => hMb _)
  have hri : Integrable (fun s => R ((x y,w y),s)) τ :=
    integrable_unit (hRm.comp measurable_prodMk_left) (fun s => hRb _)
  change h (x y) (w y) ≤ A (x y) + B (x y,w y)
  unfold A B
  rw [← integral_add hmi hri]
  have hle : (fun _ => h (x y) (w y)) ≤
      (fun s => M (x y,s)) + (fun s => R ((x y,w y),s)) := by
    intro s
    change h (x y) (w y) ≤ M (x y,s) + max (h (x y) (w y) - M (x y,s)) 0
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  simpa only [integral_const, probReal_univ, one_smul, Pi.add_apply] using
    integral_mono (integrable_const _) (hmi.add hri) hle

open DiscreteMaximal ConditionalRankTest

/-- Absolute value of the weighted average at one fixed length. -/
noncomputable def absAverage (u : ℤ → X → ℝ) (v : ℤ → W → ℝ) (m : ℕ) (a : X) (b : W) : ℝ :=
  |(∑ n : ↥(integerInterval m), v n b * u n a) / (m : ℝ)|

theorem measurable_absAverage (u : ℤ → X → ℝ) (v : ℤ → W → ℝ)
    (hu : ∀ n, Measurable (u n)) (hv : ∀ n, Measurable (v n)) (m : ℕ) :
    Measurable (Function.uncurry (absAverage u v m)) := by
  have hn (n : ↥(integerInterval m)) :
      Measurable (fun q : X × W => v n q.2 * u n q.1) :=
    ((hv n).comp measurable_snd).mul ((hu n).comp measurable_fst)
  have hsum : Measurable (fun q : X × W =>
      (∑ n : ↥(integerInterval m), v n q.2 * u n q.1) / (m : ℝ)) :=
    (Finset.measurable_sum Finset.univ (fun n _ => hn n)).div_const _
  change Measurable (fun q : X × W => |(∑ n : ↥(integerInterval m), v n q.2 * u n q.1) / (m : ℝ)|)
  simp only [← Real.norm_eq_abs]
  exact hsum.norm

omit [MeasurableSpace X] [MeasurableSpace W] in
theorem absAverage_unit (u : ℤ → X → ℝ) (v : ℤ → W → ℝ)
    (hub : ∀ n a, |u n a| ≤ 1) (hvb : ∀ n b, |v n b| ≤ 1)
    (m : ℕ) (a : X) (b : W) : absAverage u v m a b ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨abs_nonneg _, ?_⟩
  let A : Cell Unit m → ℝ := fun c => v c.2 b
  have hmax : absAverage u v m a b ≤ weightedMax u m A a :=
    Finset.le_sup' (fun i : Unit => |(∑ n : ↥(integerInterval m), A (i,n) * u n a) / (m : ℝ)|)
      (Finset.mem_univ ())
  exact hmax.trans ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    (norm_weightedMax_le_one u (by simpa only [Real.norm_eq_abs] using hub) m A
      (fun c => hvb c.2 b) a)))

/-- Section 6, Step 2. For each fixed parameter the second marginal κ gives
the independent samples. Their time rows form an admissible real matrix. -/
theorem selected_event_cost (μ : Measure Y) [IsProbabilityMeasure μ]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (κ : Measure W) [IsProbabilityMeasure κ]
    (x : Y → X) (w : Y → W) (hx : Measurable x) (hw : Measurable w)
    (E : Set Y) (_hE : MeasurableSet E)
    (hprod : μ.map (fun y => (x y, w y)) = ρ.prod κ)
    (hsel : (μ.restrict E).map x = μ E • ρ)
    (u : ℤ → X → ℝ) (v : ℤ → W → ℝ)
    (hu : ∀ n, Measurable (u n)) (hv : ∀ n, Measurable (v n))
    (hub : ∀ n a, |u n a| ≤ 1) (hvb : ∀ n b, |v n b| ≤ 1)
    (m r : ℕ) [NeZero r] :
    (∫ y in E, absAverage u v m (x y) (w y) ∂μ) ≤
      (μ E).toReal * signMax ρ u m (Fin r) + 1 / (r + 1 : ℝ) := by
  apply sample_event_cost μ ρ κ x w hx hw E hprod hsel (absAverage u v m)
    (measurable_absAverage u v hu hv m) (absAverage_unit u v hub hvb m) r
  intro s
  have hui (n : ℤ) : Integrable (u n) ρ :=
    Integrable.of_bound (hu n).aestronglyMeasurable 1
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hub n a)
  exact integral_weightedMax_le_signMax ρ u hu hui m
    (fun c : Cell (Fin r) m => v c.2 (s c.1)) (fun c => hvb _ _)

end LinearPointwiseFull.DiscreteSampling

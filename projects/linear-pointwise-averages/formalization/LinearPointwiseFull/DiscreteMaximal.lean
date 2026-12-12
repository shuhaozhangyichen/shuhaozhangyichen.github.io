module

public import LinearPointwiseFull.RepeatedObservationRank

/-!
# Finite families of weighted discrete averages

For every length the sign matrix may be optimized separately on each fibre.
We choose a maximizing row and its sign at each point. The selected functions,
as the time index varies, lie on each fibre in the span of the signed row
indicators. Applying the discrete repeated-observation estimate to these
functions proves the maximal estimate of Section 4 with the depth-dependent
row budget.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology
open LinearPointwiseFull.ConditionalJoinings
open LinearPointwiseFull.ConditionalRankAlgebra
open LinearPointwiseFull.ConditionalRankTest
open LinearPointwiseFull.ConditionalSpectralFamily
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.RepeatedObservation
open LinearPointwiseFull.SelectedExtension

namespace LinearPointwiseFull.DiscreteMaximal

universe u v

variable {X : Type u} {Z : Type v} [MeasurableSpace X] [MeasurableSpace Z]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Time indices are the actual integers in the half-open interval [0,m). -/
abbrev Cell (ι : Type*) (m : ℕ) := ι × ↥(integerInterval m)

def signMatrix {m : ℕ} (A : Cell ι m → Bool) (c : Cell ι m) : ℝ :=
  if A c then 1 else -1

noncomputable def weightedMax (u : ℤ → X → ℝ) (m : ℕ) (A : Cell ι m → ℝ) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : ι =>
    |(∑ n : ↥(integerInterval m), A (i, n) * u n x) / (m : ℝ)|

/-- The maximum over sign matrices of the integral of the pointwise maximum. -/
noncomputable def signMax (ρ : Measure X) (u : ℤ → X → ℝ) (m : ℕ)
    (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun A : Cell ι m → Bool =>
    ∫ x, weightedMax u m (signMatrix A) x ∂ρ

theorem measurable_weightedMax (u : ℤ → X → ℝ) (hu : ∀ n, Measurable (u n))
    (m : ℕ) (A : Cell ι m → ℝ) : Measurable (weightedMax u m A) := by
  let f (i : ι) (x : X) := |(∑ n : ↥(integerInterval m), A (i, n) * u n x) / (m : ℝ)|
  have hm (i : ι) : Measurable (f i) :=
    by
      simp only [f, ← Real.norm_eq_abs]
      exact ((Finset.measurable_sum Finset.univ fun (n : ↥(integerInterval m)) _ =>
        (hu n).const_mul (A (i, n))).div_const (m : ℝ)).norm
  have h := Finset.measurable_sup' (s := Finset.univ) Finset.univ_nonempty
    (f := f) (fun i _ => hm i)
  have he : weightedMax u m A = Finset.univ.sup' Finset.univ_nonempty f := by
    funext x
    simp only [Finset.sup'_apply]
    rfl
  rw [he]
  exact h

/-- A finite maximizing index, with measurability expressed by testing any
real-valued measurable family at the chosen index. No measurable structure
on the index set is needed. -/
private theorem choose_max {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (f : I → X → ℝ) (hf : ∀ i, Measurable (f i)) :
    ∃ l : X → I, (∀ g : I → X → ℝ, (∀ i, Measurable (g i)) →
          Measurable (fun x => g (l x) x)) ∧
      ∀ x, s.sup' hs (fun i => f i x) = f (l x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    by_cases h : s.Nonempty
    · obtain ⟨l, hl, he⟩ := ih h
      refine ⟨fun x => if f (l x) x ≤ f i x then i else l x, ?_, ?_⟩
      · intro g hg
        have hm : Measurable (fun x => if f (l x) x ≤ f i x then g i x else g (l x) x) :=
          Measurable.ite (measurableSet_le (hl f hf) (hf i)) (hg i) (hl g hg)
        convert hm using 1
        funext x
        dsimp only
        split <;> rfl
      · intro x
        rw [Finset.sup'_insert h, he]
        dsimp only
        split
        · exact sup_eq_left.mpr ‹_›
        · exact sup_eq_right.mpr (le_of_not_ge ‹_›)
    · have hs0 := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      exact ⟨fun _ => i, fun g hg => hg i, fun x => by simp⟩

variable [DecidableEq ι]

omit [Nonempty ι] in
/-- The signed row indicators span every column on each fibre, so the
conditional rank is at most the number of rows. -/
private theorem row_rank (μ : Measure X) [IsProbabilityMeasure μ]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
    (π : X → Z) (hπ : Measurable π) (m : ℕ)
    (l : X → ι) (ε : X → ℝ) (A : Z → Cell ι m → ℝ)
    (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n)) (hFb : ∀ n x, ‖F n x‖ ≤ 1)
    (he : ∀ (n : ↥(integerInterval m)) x, F n x = ε x * A (π x) (l x, n)) :
    ∀ᵐ z ∂μ.map π, conditionalTestRank μ π (integerInterval m) F hF hFb z ≤ Fintype.card ι := by
  filter_upwards [conditionalLaw_ae_fibre μ π hπ] with z hz
  let ρ := conditionalLaw μ π z
  let e : ι → X → ℝ := fun i x => if l x = i then ε x else 0
  let E : ι → Germ (ae ρ) ℝ := fun i => ↑(e i)
  have hincl : Submodule.span ℝ (Set.range fun n : ↥(integerInterval m) =>
      (F n : Germ (ae ρ) ℝ)) ≤ Submodule.span ℝ (Set.range E) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    have hsum : (F n : Germ (ae ρ) ℝ) = ∑ i, A z (i,n) • E i := by
      have hh : F n =ᵐ[ρ] ∑ i, A z (i,n) • e i := by
        filter_upwards [hz] with x hx
        rw [he n x, hx]
        simp [Finset.sum_apply, Pi.smul_apply, e, mul_comm]
      rw [Germ.coe_eq.mpr hh]
      change (Germ.coeAddHom (ae ρ)) (∑ i, A z (i,n) • e i) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => Germ.coe_smul _ _
    change (F n : Germ (ae ρ) ℝ) ∈ Submodule.span ℝ (Set.range E)
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  let : FiniteDimensional ℝ (Submodule.span ℝ (Set.range E)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  unfold conditionalTestRank RankBessel.finiteSpan kernelVector
  rw [finrank_span_toLp_eq_germ ρ (fun n : ↥(integerInterval m) => F n)
    (fun n => memLp_kernel_input (conditionalLaw μ π) F hF hFb z n)]
  exact (Submodule.finrank_mono hincl).trans (finrank_range_le_card (R := ℝ) E)

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

/-- The two maximizations admit a simultaneous linearization, with the same
row budget on every fibre, even though the maximizing matrix varies over the
base and the maximizing signed row varies over the original space. -/
theorem linearize_signMax (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
    (hπ : Measurable π) (u : ℤ → X → ℝ) (hu : ∀ n, Measurable (u n))
    (hub : ∀ n x, ‖u n x‖ ≤ 1) (m : ℕ) (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    ∃ (F : ℤ → X → ℝ) (hF : ∀ n, Measurable (F n)) (hFb : ∀ n x, ‖F n x‖ ≤ 1),
      (∀ᵐ z ∂μ.map π, conditionalTestRank μ π (integerInterval m) F hF hFb z ≤ Fintype.card ι) ∧
      (∫ z, signMax (conditionalLaw μ π z) u m ι ∂μ.map π) =
        (∑ n ∈ integerInterval m, ∫ x, F n x * u n x ∂μ) / (m : ℝ) := by
  let score (B : Cell ι m → Bool) (z : Z) :=
    ∫ x, weightedMax u m (signMatrix B) x ∂conditionalLaw μ π z
  have hs (B : Cell ι m → Bool) : Measurable (score B) :=
    (measurable_weightedMax u hu m (signMatrix B)).stronglyMeasurable.integral_kernel.measurable
  obtain ⟨b, hb, hbe⟩ := choose_max Finset.univ Finset.univ_nonempty score hs
  let A (z : Z) := signMatrix (b z)
  have hA (i : ι) (n : ↥(integerInterval m)) : Measurable (fun x => A (π x) (i,n)) :=
    (hb (fun B _ => signMatrix B (i,n)) (fun _ => measurable_const)).comp hπ
  let a (i : ι) (x : X) :=
    (∑ n : ↥(integerInterval m), A (π x) (i,n) * u n x) / (m : ℝ)
  have ha (i : ι) : Measurable (a i) :=
    (Finset.measurable_sum Finset.univ fun n _ => (hA i n).mul (hu n)).div_const _
  obtain ⟨l, hl, hle⟩ := choose_max Finset.univ Finset.univ_nonempty
    (fun i x => |a i x|) (fun i => by simpa only [Real.norm_eq_abs] using (ha i).norm)
  let ε (x : X) : ℝ := if 0 ≤ a (l x) x then 1 else -1
  have hε : Measurable ε := Measurable.ite
    (measurableSet_le measurable_const (hl a ha)) measurable_const measurable_const
  let F (n : ℤ) (x : X) : ℝ :=
    if hn : n ∈ integerInterval m then ε x * A (π x) (l x, ⟨n,hn⟩) else 0
  have hF (n : ℤ) : Measurable (F n) := by
    by_cases hn : n ∈ integerInterval m
    · simp only [F, dite_eq_left hn]
      exact hε.mul (hl (fun i x => A (π x) (i,⟨n,hn⟩)) (fun i => hA i _))
    · simp only [F, dite_eq_right hn]
      exact measurable_const
  have hFb (n : ℤ) (x : X) : ‖F n x‖ ≤ 1 := by
    simp only [F, ε, A, signMatrix]
    split_ifs <;> norm_num
  have he (n : ↥(integerInterval m)) (x : X) :
      F n x = ε x * A (π x) (l x,n) := by simp only [F, dite_eq_left n.property]
  refine ⟨F, hF, hFb, row_rank μ π hπ m l ε A F hF hFb he, ?_⟩
  let w (x : X) := (∑ n ∈ integerInterval m, F n x * u n x) / (m : ℝ)
  have hw (x : X) : weightedMax u m (A (π x)) x = w x := by
    change Finset.univ.sup' Finset.univ_nonempty (fun i => |a i x|) = _
    rw [hle x]
    have heps : |a (l x) x| = ε x * a (l x) x := by
      dsimp only [ε]
      split
      · rw [one_mul, abs_of_nonneg ‹_›]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge ‹_›)]
    rw [heps]
    unfold a w
    rw [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_attach (integerInterval m)
      (fun n => F n x * u n x)]
    simp only [Finset.attach_eq_univ, he, mul_assoc]
  have hi (n : ℤ) : Integrable (fun x => F n x * u n x) μ :=
    Integrable.of_bound ((hF n).mul (hu n)).aestronglyMeasurable 1
      (ae_of_all _ fun x => SharedObservation.norm_mul_le_one (hFb n x) (hub n x))
  have hiw : Integrable w (conditionalLaw μ π ∘ₘ μ.map π) := by
    rw [conditionalLaw_comp μ π hπ]
    exact (integrable_finsetSum _ fun n _ => hi n).div_const _
  calc
    _ = ∫ z, kernelAverage (conditionalLaw μ π) w z ∂μ.map π := by
      apply integral_congr_ae
      filter_upwards [conditionalLaw_ae_fibre μ π hπ] with z hz
      change Finset.univ.sup' Finset.univ_nonempty (fun B => score B z) = _
      rw [hbe z]
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      change weightedMax u m (A z) x = w x
      rw [← hx, hw]
    _ = ∫ x, w x ∂μ := by
      rw [← integral_comp_kernel (μ.map π) (conditionalLaw μ π) hiw, conditionalLaw_comp μ π hπ]
    _ = _ := by
      unfold w
      rw [integral_div, integral_finsetSum _ fun n _ => hi n]

/-- Integrated maximal estimate for a finite product of distinct observations.
The power of the row count is exactly 2 raised to the number of other slots. -/
theorem integral_signMax_tendsto_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    {J : Type*} [Fintype J] (sys : J → ObservationSystem μ π T) (p : J → ℤ)
    (hinj : Function.Injective (fun j => (sys j).slope))
    (g : ∀ j, (sys j).Y → ℝ) (hg : ∀ j, Measurable (g j))
    (hgb : ∀ j y, ‖g j y‖ ≤ 1)
    (hcenter : ∃ i, factorAverage (sys i).mass (sys i).factor (g i)
      =ᵐ[(sys i).mass.map (sys i).factor] 0)
    (r : ℕ → ℕ) [∀ m, NeZero (r m)] (hr : RankGrowth (Fintype.card J - 1) r) :
    Tendsto (fun m => ∫ z, signMax (conditionalLaw μ π z)
      (systemProduct μ π T sys p g) m (Fin (r m)) ∂μ.map π) atTop (𝓝 0) := by
  choose F hF hFb hRank hEq using fun m => linearize_signMax μ π hπ
    (systemProduct μ π T sys p g) (measurable_systemProduct μ π T sys p g hg)
    (norm_systemProduct_le_one μ π T sys p g hgb) m (Fin (r m))
  let tests : RankTestFamily μ π := ⟨F, hF, hFb, r, fun m => by
    simpa only [Fintype.card_fin] using hRank m⟩
  exact (centeredTesting_finite μ π T hπ S hT hfactor sys p hinj g hg hgb hcenter
    tests hr).congr (fun m => (hEq m).symm)

open ConditionalBessel ConditionalCorrelation

private theorem law_id (μ : Measure X) [IsProbabilityMeasure μ] :
    ∀ᵐ x ∂μ, conditionalLaw μ id x = Measure.dirac x := by
  simpa only [Measure.map_id] using conditionalLaw_map_factor μ id measurable_id

private theorem centered_id (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (h : factorAverage μ id g =ᵐ[μ.map id] 0) : g =ᵐ[μ] 0 := by
  rw [Measure.map_id] at h
  filter_upwards [h, law_id μ] with x hx hx'
  simpa only [factorAverage, hx', integral_dirac] using hx

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- An ordinary bounded factor needs no spectral assumption. Regard the
identity joining as an observation over the full factor. A centered input
to this observation vanishes almost everywhere. -/
noncomputable def ordinary (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (b : ℤ) (hb : b ≠ 0) : ObservationSystem μ π T where
  Y := X
  P := X
  slope := b
  slope_ne_zero := hb
  mass := μ
  action := integerMeasurableEquiv T b
  baseAction := integerMeasurableEquiv T b
  factor := id
  factor_measurable := measurable_id
  action_preserving := by
    rw [coe_integerMeasurableEquiv]
    exact measurePreserving_integerIterate T hT b
  factor_semiconj := fun _ => rfl
  kernel := Kernel.id
  kernel_marginal := Measure.id_comp
  joining_preserving := by
    rw [coe_integerMeasurableEquiv, Measure.compProd_id]
    have hu := measurePreserving_integerIterate T hT b
    have hm := hu.measurable.prodMap hu.measurable
    refine ⟨hm, ?_⟩
    rw [Measure.map_map hm measurable_diag]
    change μ.map (Function.diag ∘ integerIterate T b) = _
    rw [← Measure.map_map measurable_diag hu.measurable, hu.map_eq]
  centered_bessel := by
    intro g hg hgb hc
    have h : (memLp_boundedKernelAverage μ Kernel.id g hg hgb).toLp
        (kernelAverage Kernel.id g) = 0 := by
      apply Lp.ext
      refine (memLp_boundedKernelAverage μ Kernel.id g hg hgb).coeFn_toLp.trans ?_
      apply EventuallyEq.trans _ (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)).symm
      filter_upwards [centered_id μ g hc] with x hx
      simpa only [kernelAverage, Kernel.id_apply, integral_dirac] using hx
    rw [h]
    exact Submodule.zero_mem _
  relative_mixing := by
    intro g _ _ hc c _
    have hz (k : ℤ) : correlationSquare μ id (integerMeasurableEquiv T b) g k = 0 := by
      unfold correlationSquare
      rw [Measure.map_id]
      apply integral_eq_zero_of_ae
      filter_upwards [law_id μ, centered_id μ g hc] with x hx hg
      simp [correlation, factorAverage, hx, show g x = 0 from hg]
    simp only [hz, Finset.sum_const_zero, zero_div]
    exact tendsto_const_nhds

/-- Proposition 4.1 for one joining kernel and any finite family of ordinary
bounded inputs, with the growth assumption r(m)^(2^s) / m → 0. Here s is the
number of ordinary inputs, which may be zero. The finite maximum is the
sign-matrix representative of the maximum over all real unit weights. -/
theorem weighted_maximal
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (T : X ≃ᵐ X)
    (hπ : Measurable π) (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
    (hfactor : Function.Semiconj π T S)
    (D : ObservationSystem.{u,v,u,u} μ π T) (G : D.Y → ℝ)
    (hG : Measurable G) (hGb : ∀ y, ‖G y‖ ≤ 1)
    (hcenter : factorAverage D.mass D.factor G =ᵐ[D.mass.map D.factor] 0)
    {J : Type*} [Fintype J] (b : J → ℤ) (hb : ∀ j, b j ≠ 0)
    (hinj : Function.Injective b) (hsep : ∀ j, b j ≠ D.slope)
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j)) (hfb : ∀ j x, ‖f j x‖ ≤ 1)
    (r : ℕ → ℕ) [∀ m, NeZero (r m)] (hr : RankGrowth (Fintype.card J) r) :
    Tendsto (fun m => ∫ z, signMax (conditionalLaw μ π z)
      (fun n x => kernelAverage D.kernel G (integerIterate T (D.slope * n) x) *
        ∏ j, f j (integerIterate T (b j * n) x)) m (Fin (r m)) ∂μ.map π) atTop (𝓝 0) := by
  let sys : Option J → ObservationSystem μ π T
    | none => D
    | some j => ordinary μ π T hT (b j) (hb j)
  let g : ∀ j, (sys j).Y → ℝ
    | none => G
    | some j => f j
  have hi : Function.Injective (fun j => (sys j).slope) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (hsep j hij.symm).elim
    | some i =>
      cases j with
      | none => exact (hsep i hij).elim
      | some j => exact congrArg some (hinj hij)
  have hg (j : Option J) : Measurable (g j) := by
    cases j with
    | none => exact hG
    | some i => exact hf i
  have hgb (j : Option J) (y : (sys j).Y) : ‖g j y‖ ≤ 1 := by
    cases j with
    | none => exact hGb y
    | some i => exact hfb i y
  have h := integral_signMax_tendsto_zero μ π T hπ S hT hfactor sys
    (fun _ => 0) hi g hg hgb ⟨none, hcenter⟩ r (by simpa using hr)
  have he : systemProduct μ π T sys (fun _ => 0) g =
      (fun n x => kernelAverage D.kernel G (integerIterate T (D.slope * n) x) *
        ∏ j, f j (integerIterate T (b j * n) x)) := by
    funext n x
    rw [systemProduct, Fintype.prod_option]
    simp only [sys, g, ordinary, add_zero, kernelAverage]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    change (∫ y, f i y ∂(Kernel.id : Kernel X X) (integerIterate T (b i * n) x)) = _
    rw [Kernel.id_apply, integral_dirac]
  rw [he] at h
  exact h

end LinearPointwiseFull.DiscreteMaximal

module

public import LinearPointwiseFull.RelativeJoiningSpectral
public import LinearPointwiseFull.CopyConditionalExpectation
public import LinearPointwiseFull.CenteredKernelInputs
public import LinearPointwiseFull.TensorDensity
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The orthogonal-complement and rectangle-density step of the first square

The test space is the actual L² space.  In particular, the passage from
conditional product tests to all functions of the finer parameter and the
second coordinate is proved using uniqueness on measurable rectangles.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal InnerProductSpace ProbabilityTheory Topology

namespace LinearPointwiseFull.SquareOrthogonalClosure

open ConditionalJoinings ConditionalBesselTransfer SelectedExtension

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Within a linear ambient subspace, it suffices to test against the part
orthogonal to a closed target subspace. -/
theorem mem_closed_of_inner_eq_zero_on_orthogonal
    (K N : Submodule ℝ E) (hK : IsClosed (K : Set E)) (hKN : K ≤ N)
    (q : E) (hq : q ∈ N)
    (hzero : ∀ h ∈ Kᗮ, h ∈ N → ⟪h, q⟫_ℝ = 0) : q ∈ K := by
  letI : CompleteSpace K := hK.completeSpace_coe
  let r := q - K.starProjection q
  have hrK : r ∈ Kᗮ := K.sub_starProjection_mem_orthogonal q
  have hpK : K.starProjection q ∈ K := (K.orthogonalProjectionOnto q).property
  have hrN : r ∈ N := N.sub_mem hq (hKN hpK)
  have hrp : ⟪r, K.starProjection q⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hrK _ hpK
  have hrr : ⟪r, r⟫_ℝ = 0 := by
    change ⟪r, q - K.starProjection q⟫_ℝ = 0
    rw [inner_sub_right, hzero r hrK hrN, hrp, sub_zero]
  have hr : r = 0 := inner_self_eq_zero.mp hrr
  have hqp : q = K.starProjection q := sub_eq_zero.mp hr
  exact hqp.symm ▸ hpK

end Hilbert

section RectangleDensity

variable {Ω C Y : Type*}
  [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace Y]
  [StandardBorelSpace Ω] [Nonempty Ω]

/-- Actual conditional averages over `(P,B)` vanish once all indicator
tests in the second coordinate vanish conditionally over `P`. -/
theorem factorAverage_pair_eq_zero_of_indicator_tests
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (P : Ω → C) (B : Ω → Y) (hP : Measurable P) (hB : Measurable B)
    (F : Ω → ℝ) (hFsm : StronglyMeasurable F) (hF : MemLp F 2 ρ)
    (hzero : ∀ t : Set Y, MeasurableSet t →
      factorAverage ρ P (fun ω => F ω * t.indicator (fun _ => (1 : ℝ)) (B ω))
        =ᵐ[ρ.map P] 0) :
    factorAverage ρ (fun ω => (P ω, B ω)) F =ᵐ[ρ.map (fun ω => (P ω, B ω))] 0 := by
  let R : Ω → C × Y := fun ω => (P ω, B ω)
  have hR : Measurable R := hP.prodMk hB
  have hFK : MemLp F 2 (conditionalLaw ρ R ∘ₘ ρ.map R) := by
    rw [conditionalLaw_comp ρ R hR]
    exact hF
  have hq : MemLp (factorAverage ρ R F) 2 (ρ.map R) :=
    (kernelAverage_memLp_two (ρ.map R) (conditionalLaw ρ R) hFsm hFK).1
  apply TensorDensity.ae_eq_zero_of_rectangle_integrals (ρ.map R)
    (hq.integrable one_le_two)
  intro s t hs ht
  let u : C → ℝ := s.indicator (fun _ => 1)
  let v : Y → ℝ := t.indicator (fun _ => 1)
  have hu : StronglyMeasurable u := stronglyMeasurable_const.indicator hs
  have hv : StronglyMeasurable v := stronglyMeasurable_const.indicator ht
  have hub (c : C) : ‖u c‖ ≤ 1 := by by_cases hc : c ∈ s <;> simp [u, hc]
  have hvb (y : Y) : ‖v y‖ ≤ 1 := by by_cases hy : y ∈ t <;> simp [v, hy]
  have hFv : Integrable (fun ω => F ω * v (B ω)) ρ :=
    (hF.integrable one_le_two).mul_bdd (hv.comp_measurable hB).aestronglyMeasurable
      (ae_of_all _ (fun ω => hvb (B ω)))
  have huFv : Integrable (fun ω => u (P ω) * (F ω * v (B ω))) ρ :=
    hFv.bdd_mul (hu.comp_measurable hP).aestronglyMeasurable
      (ae_of_all _ (fun ω => hub (P ω)))
  have hprodsm : StronglyMeasurable (fun cy : C × Y => u cy.1 * v cy.2) :=
    (hu.comp_measurable measurable_fst).mul (hv.comp_measurable measurable_snd)
  have hprodF : Integrable (fun ω => (u (P ω) * v (B ω)) * F ω) ρ := by
    convert huFv using 1
    funext ω
    ring
  have hind (cy : C × Y) : (s ×ˢ t).indicator (factorAverage ρ R F) cy =
      (u cy.1 * v cy.2) * factorAverage ρ R F cy := by
    by_cases hsx : cy.1 ∈ s <;> by_cases hty : cy.2 ∈ t <;>
      simp [u, v, hsx, hty]
  rw [← integral_indicator (hs.prod ht)]
  simp_rw [hind]
  rw [← weighted_factorAverage ρ R hR hFsm (hF.integrable one_le_two)
    hprodsm hprodF]
  have heq : (fun ω => (u (P ω) * v (B ω)) * F ω) =
      (fun ω => u (P ω) * (F ω * v (B ω))) := by funext ω; ring
  rw [heq, weighted_factorAverage ρ P hP (Q := fun ω => F ω * v (B ω))
    (hFsm.mul (hv.comp_measurable hB)) hFv hu huFv]
  have hz := hzero t ht
  calc
    (∫ c, u c * factorAverage ρ P (fun ω => F ω * v (B ω)) c ∂ρ.map P) =
        ∫ _c, (0 : ℝ) ∂ρ.map P := by
      apply integral_congr_ae
      filter_upwards [hz] with c hc
      change factorAverage ρ P (fun ω => F ω * v (B ω)) c = 0 at hc
      rw [hc, mul_zero]
    _ = 0 := integral_zero _ _

end RectangleDensity

section JoiningOrthogonality

variable {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
  [StandardBorelSpace Y] [Nonempty Y]

/-- The adjoint identity for the actual disintegration, with L² inputs in
both coordinates. -/
theorem integral_mul_joiningAverage
    (τ : Measure (X × Y)) [IsProbabilityMeasure τ]
    (μ : Measure X) [IsProbabilityMeasure μ] (hfst : τ.map Prod.fst = μ)
    (h : X → ℝ) (hh : MemLp h 2 μ)
    (F : Y → ℝ) (hF : MemLp F 2 (τ.map Prod.snd)) :
    (∫ x, h x * kernelAverage (JoiningDisintegration.joiningKernel τ) F x ∂μ) =
      ∫ xy, h xy.1 * F xy.2 ∂τ := by
  have hx : MeasurePreserving Prod.fst τ μ := ⟨measurable_fst, hfst⟩
  have hy : MeasurePreserving Prod.snd τ (τ.map Prod.snd) := ⟨measurable_snd, rfl⟩
  have hi : Integrable (fun xy : X × Y => h xy.1 * F xy.2)
      (μ ⊗ₘ JoiningDisintegration.joiningKernel τ) := by
    rw [JoiningDisintegration.joiningKernel_reconstruct τ μ hfst]
    exact (hh.comp_measurePreserving hx).integrable_mul (hF.comp_measurePreserving hy)
  have hfub := Measure.integral_compProd hi
  rw [JoiningDisintegration.joiningKernel_reconstruct τ μ hfst] at hfub
  simpa only [integral_const_mul, kernelAverage] using hfub.symm

/-- A bounded test in the second original coordinate can be replaced by
the L² function itself. The domination uses only the two true marginals. -/
theorem integral_pair_eq_zero_of_bounded_second
    (τ : Measure (X × (X × W))) [IsProbabilityMeasure τ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hfst : τ.map Prod.fst = μ)
    (hsecond : τ.map (fun xyw => xyw.2.1) = μ)
    (h : X → ℝ) (hhsm : StronglyMeasurable h) (hh : MemLp h 2 μ)
    (g : W → ℝ) (hgsm : StronglyMeasurable g)
    (D : ℝ) (hDbound : ∀ w, ‖g w‖ ≤ D)
    (hzero : ∀ (f : X → ℝ), StronglyMeasurable f →
      ∀ C : ℝ, 0 ≤ C → (∀ x, ‖f x‖ ≤ C) →
      (∫ xyw, h xyw.1 * f xyw.2.1 * g xyw.2.2 ∂τ) = 0) :
    (∫ xyw, h xyw.1 * h xyw.2.1 * g xyw.2.2 ∂τ) = 0 := by
  let cutoff : ℕ → X → ℝ := fun n => {x | ‖h x‖ ≤ (n : ℝ)}.indicator h
  have hcut_sm (n : ℕ) : StronglyMeasurable (cutoff n) :=
    hhsm.indicator (measurableSet_le hhsm.norm.measurable measurable_const)
  have hcut_norm (n : ℕ) (x : X) : ‖cutoff n x‖ ≤ ‖h x‖ :=
    norm_indicator_le_norm_self h x
  have hcut_bound (n : ℕ) (x : X) : ‖cutoff n x‖ ≤ (n : ℝ) := by
    by_cases hx : ‖h x‖ ≤ (n : ℝ)
    · simpa only [cutoff, indicator_of_mem (s := {x | ‖h x‖ ≤ (n : ℝ)}) hx h] using hx
    · simp only [cutoff, indicator_of_notMem (s := {x | ‖h x‖ ≤ (n : ℝ)}) hx h, norm_zero]
      exact Nat.cast_nonneg n
  have hz (n : ℕ) := hzero (cutoff n) (hcut_sm n) n (Nat.cast_nonneg n) (hcut_bound n)
  have hA : MeasurePreserving Prod.fst τ μ := ⟨measurable_fst, hfst⟩
  have hA' : MeasurePreserving (fun xyw : X × (X × W) => xyw.2.1) τ μ :=
    ⟨measurable_snd.fst, hsecond⟩
  have hprod : Integrable (fun xyw : X × (X × W) => ‖h xyw.1‖ * ‖h xyw.2.1‖) τ :=
    (hh.norm.comp_measurePreserving hA).integrable_mul (hh.norm.comp_measurePreserving hA')
  have hlimit : Tendsto
      (fun n : ℕ => ∫ xyw, h xyw.1 * cutoff n xyw.2.1 * g xyw.2.2 ∂τ) atTop
      (𝓝 (∫ xyw, h xyw.1 * h xyw.2.1 * g xyw.2.2 ∂τ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun xyw : X × (X × W) => (‖h xyw.1‖ * ‖h xyw.2.1‖) * D)
    · intro n
      exact (((hhsm.comp_measurable measurable_fst).mul
        ((hcut_sm n).comp_measurable measurable_snd.fst)).mul
        (hgsm.comp_measurable measurable_snd.snd)).aestronglyMeasurable
    · exact hprod.mul_const D
    · intro n
      apply ae_of_all
      intro xyw
      simp only [norm_mul]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hcut_norm n xyw.2.1) (norm_nonneg _))
        (hDbound xyw.2.2) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · apply ae_of_all
      intro xyw
      obtain ⟨N, hN⟩ := exists_nat_ge ‖h xyw.2.1‖
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hb : ‖h xyw.2.1‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      simp only [cutoff, indicator_of_mem (s := {x | ‖h x‖ ≤ (n : ℝ)}) hb h]
  have heq : (fun n : ℕ => ∫ xyw, h xyw.1 * cutoff n xyw.2.1 * g xyw.2.2 ∂τ) =
      (fun _ : ℕ => (0 : ℝ)) := funext hz
  rw [heq] at hlimit
  exact tendsto_nhds_unique hlimit tendsto_const_nhds

end JoiningOrthogonality

section SpectralAnnihilation

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace W] [Nonempty W]

/-- Once the spectral half places the bounded first-slot transfers in a
subspace, every orthogonal L² vector annihilates the actual square product. -/
theorem integral_square_eq_zero_of_transfer_mem
    (τ : Measure (X × (X × W))) [IsProbabilityMeasure τ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hfst : τ.map Prod.fst = μ)
    (hsecond : τ.map (fun xyw => xyw.2.1) = μ)
    (K : Submodule ℝ (Lp ℝ 2 μ))
    (h : X → ℝ) (hhsm : StronglyMeasurable h) (hh : MemLp h 2 μ)
    (horth : hh.toLp h ∈ Kᗮ)
    (g : W → ℝ) (hgsm : StronglyMeasurable g)
    (D : ℝ) (hD : 0 ≤ D) (hDbound : ∀ w, ‖g w‖ ≤ D)
    (htransfer : ∀ (f : X → ℝ), StronglyMeasurable f →
      ∀ C : ℝ, 0 ≤ C → (∀ x, ‖f x‖ ≤ C) →
      ∃ hq : MemLp (kernelAverage (JoiningDisintegration.joiningKernel τ)
          (fun yw => f yw.1 * g yw.2)) 2 μ,
        hq.toLp (kernelAverage (JoiningDisintegration.joiningKernel τ)
          (fun yw => f yw.1 * g yw.2)) ∈ K) :
    (∫ xyw, h xyw.1 * h xyw.2.1 * g xyw.2.2 ∂τ) = 0 := by
  apply integral_pair_eq_zero_of_bounded_second τ μ hfst hsecond h hhsm hh g hgsm D hDbound
  intro f hfsm C hC hbound
  obtain ⟨hq, hqK⟩ := htransfer f hfsm C hC hbound
  have hF : MemLp (fun yw : X × W => f yw.1 * g yw.2) 2 (τ.map Prod.snd) := by
    apply MemLp.of_bound
      (((hfsm.comp_measurable measurable_fst).mul
        (hgsm.comp_measurable measurable_snd)).aestronglyMeasurable) (C * D)
    apply ae_of_all
    intro yw
    change ‖f yw.1 * g yw.2‖ ≤ C * D
    rw [norm_mul]
    exact mul_le_mul (hbound yw.1) (hDbound yw.2) (norm_nonneg _) hC
  have hi : ⟪hh.toLp h, hq.toLp (kernelAverage (JoiningDisintegration.joiningKernel τ)
      (fun yw => f yw.1 * g yw.2))⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp horth _ hqK
  rw [RankBessel.inner_toLp_eq_integral hh hq,
    integral_mul_joiningAverage τ μ hfst h hh _ hF] at hi
  convert hi using 1
  congr 1
  funext xyw
  ring

end SpectralAnnihilation

section CenteredTests

variable {Ω C X Z : Type*}
  [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace C] [Nonempty C]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

/-- Centered tests suffice. The base part is pulled out of the actual
conditional law over the finer parameter; no representative is presumed to
be constant on its conditional fibres. -/
theorem factorAverage_pair_eq_zero_of_centered_tests
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (P : Ω → C) (hP : Measurable P) (B : Ω → X) (hB : Measurable B)
    (ℓ : C → Z) (hℓ : Measurable ℓ)
    (hfactor : ∀ᵐ ω ∂ρ, π (B ω) = ℓ (P ω))
    (F : Ω → ℝ) (hFsm : StronglyMeasurable F) (hF : MemLp F 2 ρ)
    (hbase : factorAverage ρ P F =ᵐ[ρ.map P] 0)
    (hzero : ∀ (v : X → ℝ), Measurable v → (∀ x, ‖v x‖ ≤ 1) →
      factorAverage μ π v =ᵐ[μ.map π] 0 →
      factorAverage ρ P (fun ω => F ω * v (B ω)) =ᵐ[ρ.map P] 0) :
    factorAverage ρ (fun ω => (P ω, B ω)) F
      =ᵐ[ρ.map (fun ω => (P ω, B ω))] 0 := by
  apply factorAverage_pair_eq_zero_of_indicator_tests ρ P B hP hB F hFsm hF
  intro t ht
  let v : X → ℝ := t.indicator (fun _ => 1)
  have hv : Measurable v := measurable_const.indicator ht
  have hvb (x : X) : ‖v x‖ ≤ 1 := by by_cases hx : x ∈ t <;> simp [v, hx]
  let c := CenteredKernelInputs.centeredHalf μ π v
  let m := CenteredKernelInputs.factorPart μ π v
  have hc : Measurable c := CenteredKernelInputs.measurable_centeredHalf μ π hπ v hv
  have hm : Measurable m := CenteredKernelInputs.measurable_factorPart μ π hπ v hv
  have hcb : ∀ x, ‖c x‖ ≤ 1 := CenteredKernelInputs.norm_centeredHalf_le_one μ π v hvb
  have hmb : ∀ x, ‖m x‖ ≤ 1 := CenteredKernelInputs.norm_factorPart_le_one μ π v hvb
  have hcc := CenteredKernelInputs.factorAverage_centeredHalf_eq_zero μ π hπ v hv hvb
  have hzc := hzero c hc hcb hcc
  have hFI : ∀ᵐ p ∂ρ.map P, Integrable F (conditionalLaw ρ P p) := by
    apply Measure.ae_integrable_of_integrable_comp
    rw [conditionalLaw_comp ρ P hP]
    exact hF.integrable one_le_two
  have hlocal : ∀ᵐ p ∂ρ.map P, ∀ᵐ ω ∂conditionalLaw ρ P p,
      π (B ω) = ℓ (P ω) := by
    apply Measure.ae_ae_of_ae_comp
    rwa [conditionalLaw_comp ρ P hP]
  filter_upwards [hFI, hlocal, conditionalLaw_ae_fibre ρ P hP, hbase, hzc]
    with p hFp hfactorp hPp hbasep hcp
  have hmp : (fun ω => m (B ω)) =ᵐ[conditionalLaw ρ P p]
      (fun _ => factorAverage μ π v (ℓ p)) := by
    filter_upwards [hfactorp, hPp] with ω hω hPω
    change factorAverage μ π v (π (B ω)) = _
    rw [hω, hPω]
  have hzm : (∫ ω, F ω * m (B ω) ∂conditionalLaw ρ P p) = 0 := by
    calc
      _ = ∫ ω, F ω * factorAverage μ π v (ℓ p) ∂conditionalLaw ρ P p := by
        apply integral_congr_ae
        filter_upwards [hmp] with ω hω
        rw [hω]
      _ = 0 := by
        rw [integral_mul_const]
        change factorAverage ρ P F p * factorAverage μ π v (ℓ p) = 0
        rw [show factorAverage ρ P F p = 0 from hbasep, zero_mul]
  have hci : Integrable (fun ω => F ω * c (B ω)) (conditionalLaw ρ P p) :=
    hFp.mul_bdd (hc.comp hB).aestronglyMeasurable (ae_of_all _ (fun ω => hcb (B ω)))
  have hmi : Integrable (fun ω => F ω * m (B ω)) (conditionalLaw ρ P p) :=
    hFp.mul_bdd (hm.comp hB).aestronglyMeasurable (ae_of_all _ (fun ω => hmb (B ω)))
  change (∫ ω, F ω * v (B ω) ∂conditionalLaw ρ P p) = 0
  have hdecomp : (fun ω => F ω * v (B ω)) =
      (fun ω => 2 * (F ω * c (B ω)) + F ω * m (B ω)) := by
    funext ω
    dsimp [c, m, CenteredKernelInputs.centeredHalf]
    ring
  rw [hdecomp, integral_add (hci.const_mul 2) hmi, integral_const_mul, hzm]
  change 2 * factorAverage ρ P (fun ω => F ω * c (B ω)) p + 0 = 0
  rw [show factorAverage ρ P (fun ω => F ω * c (B ω)) p = 0 from hcp]
  ring

end CenteredTests

section FinalMembership

variable {Ω C X Y Z : Type*}
  [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]

/-- The proved rectangle-density and Hilbert-space steps applied to a true
conditional average. The only analytic input is the vanishing of the
conditional product tests furnished by the first square. -/
theorem factorAverage_sub_condExp_mem_of_orthogonal_pair_tests
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (A : Ω → X) (hA : Measurable A) (hAmarg : ρ.map A = μ)
    (P : Ω → C) (hP : Measurable P) (B : Ω → Y) (hB : Measurable B)
    (K : Submodule ℝ (Lp ℝ 2 μ)) (hK : IsClosed (K : Set (Lp ℝ 2 μ)))
    (hKN : K ≤ (condExpL2 ℝ ℝ hπ.comap_le (μ := μ)).ker)
    (htests : ∀ h : Lp ℝ 2 μ, h ∈ Kᗮ → condExpL2 ℝ ℝ hπ.comap_le h = 0 →
      factorAverage ρ (fun ω => (P ω, B ω)) (fun ω => h (A ω))
        =ᵐ[ρ.map (fun ω => (P ω, B ω))] 0)
    (H : C × Y → ℝ) (hH : Measurable H) (hHb : ∀ y, ‖H y‖ ≤ 1) :
    ∃ hq : MemLp (factorAverage ρ A (fun ω => H (P ω, B ω))) 2 μ,
      hq.toLp (factorAverage ρ A (fun ω => H (P ω, B ω))) -
        (condExpL2 ℝ ℝ hπ.comap_le
          (hq.toLp (factorAverage ρ A (fun ω => H (P ω, B ω)))) : Lp ℝ 2 μ) ∈ K := by
  let R : Ω → C × Y := fun ω => (P ω, B ω)
  have hR : Measurable R := hP.prodMk hB
  let Q : Ω → ℝ := H ∘ R
  have hQ : Measurable Q := hH.comp hR
  have hQb (ω : Ω) : ‖Q ω‖ ≤ 1 := hHb (R ω)
  let q := factorAverage ρ A Q
  have hqm : Measurable q := (stronglyMeasurable_factorAverage ρ A hQ.stronglyMeasurable).measurable
  have hqb : ∀ x, ‖q x‖ ≤ 1 := norm_factorAverage_le ρ A hQb
  have hq : MemLp q 2 μ := MemLp.of_bound hqm.aestronglyMeasurable 1 (ae_of_all _ hqb)
  refine ⟨hq, ?_⟩
  let qL := hq.toLp q
  let r := qL - (condExpL2 ℝ ℝ hπ.comap_le qL : Lp ℝ 2 μ)
  have hfix : condExpL2 ℝ ℝ hπ.comap_le
      (condExpL2 ℝ ℝ hπ.comap_le qL : Lp ℝ 2 μ) = condExpL2 ℝ ℝ hπ.comap_le qL := by
    letI : Fact ((inferInstance : MeasurableSpace Z).comap π ≤
      (inferInstance : MeasurableSpace X)) := ⟨hπ.comap_le⟩
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (condExpL2 ℝ ℝ hπ.comap_le qL)
  have hrN : r ∈ (condExpL2 ℝ ℝ hπ.comap_le (μ := μ)).ker := by
    change condExpL2 ℝ ℝ hπ.comap_le
      (qL - (condExpL2 ℝ ℝ hπ.comap_le qL : Lp ℝ 2 μ)) = 0
    rw [map_sub, hfix, sub_self]
  apply mem_closed_of_inner_eq_zero_on_orthogonal K
    (condExpL2 ℝ ℝ hπ.comap_le (μ := μ)).ker hK hKN r hrN
  intro h hhK hhN
  have hpzero : ⟪h, (condExpL2 ℝ ℝ hπ.comap_le qL : Lp ℝ 2 μ)⟫_ℝ = 0 := by
    rw [← inner_condExpL2_left_eq_right]
    change condExpL2 ℝ ℝ hπ.comap_le h = 0 at hhN
    rw [hhN]
    simp
  change ⟪h, qL - (condExpL2 ℝ ℝ hπ.comap_le qL : Lp ℝ 2 μ)⟫_ℝ = 0
  rw [inner_sub_right, hpzero, sub_zero]
  have hh : MemLp (h : X → ℝ) 2 μ := Lp.memLp h
  have hsm : StronglyMeasurable (h : X → ℝ) := Lp.stronglyMeasurable h
  have hAmp : MeasurePreserving A ρ μ := ⟨hA, hAmarg⟩
  have hhA : MemLp (fun ω => h (A ω)) 2 ρ := hh.comp_measurePreserving hAmp
  have hpair := htests h hhK hhN
  have hQi : Integrable Q ρ := Integrable.of_bound hQ.aestronglyMeasurable 1 (ae_of_all _ hQb)
  have hprod : Integrable (fun ω => h (A ω) * Q ω) ρ :=
    (hhA.integrable one_le_two).mul_bdd hQ.aestronglyMeasurable (ae_of_all _ hQb)
  have hprod' : Integrable (fun ω => H (R ω) * h (A ω)) ρ := by
    convert hprod using 1
    funext ω
    exact mul_comm _ _
  calc
    ⟪h, hq.toLp q⟫_ℝ = ∫ x, h x * q x ∂μ := by
      simpa only [Lp.toLp_coeFn] using RankBessel.inner_toLp_eq_integral hh hq
    _ = ∫ ω, h (A ω) * Q ω ∂ρ := by
      exact (congrArg (fun ν : Measure X => ∫ x, h x * q x ∂ν) hAmarg).symm.trans
        (weighted_factorAverage ρ A hA hQ.stronglyMeasurable hQi hsm hprod).symm
    _ = ∫ ω, H (R ω) * h (A ω) ∂ρ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun _ => mul_comm _ _)
    _ = ∫ r, H r * factorAverage ρ R (fun ω => h (A ω)) r ∂ρ.map R :=
      weighted_factorAverage ρ R hR (hsm.comp_measurable hA)
        (hhA.integrable one_le_two) hH.stronglyMeasurable hprod'
    _ = 0 := by
      calc
        _ = ∫ _r, (0 : ℝ) ∂ρ.map R := by
          apply integral_congr_ae
          filter_upwards [hpair] with r hr
          rw [show factorAverage ρ R (fun ω => h (A ω)) r = 0 from hr, mul_zero]
        _ = 0 := integral_zero _ _

end FinalMembership

end LinearPointwiseFull.SquareOrthogonalClosure

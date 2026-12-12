module

public import LinearPointwiseFull.SpectralDecomposition
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-! # Kronecker orthogonality is preserved by the actual cyclic closure -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
open LinearPointwiseFull.SpectralModel
open LinearPointwiseFull.ConditionalBessel

namespace LinearPointwiseFull.CyclicOrthogonality

variable {X : Type*} [MeasurableSpace X]

theorem ae_eigen_iterate (μ : Measure X) (R : X ≃ᵐ X)
    (hR : MeasurePreserving R μ μ) {g : X → ℂ} {ζ : ℂ}
    (heig : ∀ᵐ x ∂μ, g (R x) = ζ * g x) (n : ℕ) :
    ∀ᵐ x ∂μ, g ((R : X → X)^[n] x) = ζ ^ n * g x := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hshift := (hR.iterate n).quasiMeasurePreserving.ae heig
      filter_upwards [ih, hshift] with x hx hRx
      rw [Function.iterate_succ_apply', hRx, hx, pow_succ]
      ring

theorem ae_eigen_integerIterate (μ : Measure X) (R : X ≃ᵐ X)
    (hR : MeasurePreserving R μ μ) {g : X → ℂ} {ζ : ℂ} (hζ : ζ ≠ 0)
    (heig : ∀ᵐ x ∂μ, g (R x) = ζ * g x) (n : ℤ) :
    ∀ᵐ x ∂μ, g (integerIterate R n x) = ζ ^ n * g x := by
  have hinv : ∀ᵐ x ∂μ, g (R.symm x) = ζ⁻¹ * g x := by
    filter_upwards [(MeasurePreserving.symm R hR).quasiMeasurePreserving.ae heig] with x hx
    rw [R.apply_symm_apply] at hx
    rw [hx, ← mul_assoc, inv_mul_cancel₀ hζ, one_mul]
  cases n with
  | ofNat n =>
      change ∀ᵐ x ∂μ, g (integerIterate R (n : ℤ) x) = ζ ^ (n : ℤ) * g x
      rw [integerIterate_ofNat]
      simpa only [zpow_natCast] using ae_eigen_iterate μ R hR heig n
  | negSucc n =>
      have h := ae_eigen_iterate μ R.symm (MeasurePreserving.symm R hR) hinv (n + 1)
      simpa only [integerIterate_negSucc, zpow_negSucc, inv_pow] using h

theorem koopmanLp_eigen (μ : Measure X) (R : X ≃ᵐ X)
    (hR : MeasurePreserving R μ μ) {g : X → ℂ} (hg : MemLp g 2 μ)
    {ζ : ℂ} (hζ : ζ ≠ 0)
    (heig : ∀ᵐ x ∂μ, g (R x) = ζ * g x) (n : ℤ) :
    koopmanLp μ R hR n (hg.toLp g) = ζ ^ n • hg.toLp g := by
  apply Lp.ext
  have hRn := measurePreserving_integerIterate R hR n
  filter_upwards [Lp.coeFn_compMeasurePreserving (hg.toLp g) hRn,
    hRn.quasiMeasurePreserving.ae hg.coeFn_toLp, hg.coeFn_toLp,
    Lp.coeFn_smul (ζ ^ n) (hg.toLp g), ae_eigen_integerIterate μ R hR hζ heig n]
    with x hcomp hrep hrep0 hsmul heign
  change Lp.compMeasurePreserving (integerIterate R n) hRn (hg.toLp g) x = _
  rw [hcomp, hsmul]
  change (hg.toLp g) (integerIterate R n x) = ζ ^ n * (hg.toLp g) x
  rw [hrep, hrep0, heign]

theorem orthogonalToEigenfunctions_of_mem_cyclic
    (μ : Measure X) (R : X ≃ᵐ X) (hR : MeasurePreserving R μ μ)
    (f u : Lp ℂ 2 μ) (hf : OrthogonalToEigenfunctions μ R f)
    (hu : u ∈ cyclicSubspace μ R hR f) :
    OrthogonalToEigenfunctions μ R u := by
  intro ζ g hζnorm hg heig
  have hζ : ζ ≠ 0 := by
    intro hz
    norm_num [hz] at hζnorm
  let G := hg.toLp g
  have hinner (v : Lp ℂ 2 μ) :
      ⟪G, v⟫_ℂ = ∫ x, v x * star (g x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    change ⟪(hg.toLp g) x, v x⟫_ℂ = _
    rw [hx]
    simp only [RCLike.inner_apply, RCLike.star_def]
  have hfg : ⟪G, f⟫_ℂ = 0 := (hinner f).trans (hf ζ g hζnorm hg heig)
  have horbit (n : ℤ) : ⟪G, koopmanLp μ R hR n f⟫_ℂ = 0 := by
    have h := (koopmanLp μ R hR n).inner_map_map G f
    rw [koopmanLp_eigen μ R hR hg hζ heig n, inner_smul_left, hfg] at h
    exact (mul_eq_zero.mp h).resolve_left (star_ne_zero.mpr (zpow_ne_zero n hζ))
  have hle : cyclicSubspace μ R hR f ≤ (ℂ ∙ G)ᗮ := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horbit n)
    · exact Submodule.isClosed_orthogonal _
  have huinner := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hu)
  exact (hinner u).symm.trans huinner

theorem exists_singular_bessel_approximation_orthogonal
    (μ : Measure X) [IsProbabilityMeasure μ]
    (R : X ≃ᵐ X) (hR : MeasurePreserving R μ μ)
    (f : Lp ℂ 2 μ) (hf : OrthogonalToEigenfunctions μ R f) :
    ∃ gs : Lp ℂ 2 μ,
      SingularSpectralVector μ R gs ∧ OrthogonalToEigenfunctions μ R gs ∧
      ∃ v : ℕ → Lp ℂ 2 μ,
        (∀ n, ComplexSequenceBesselBound μ
          (fun k x => v n (integerIterate R k x)) ((n + 1 : ℕ) : ℝ)) ∧
        Tendsto v atTop (𝓝 (f - gs)) := by
  obtain ⟨gs, hgs, hs, v, _, hv, hlim⟩ :=
    SpectralDecomposition.exists_singular_bessel_approximation μ R hR f
  exact ⟨gs, hs, orthogonalToEigenfunctions_of_mem_cyclic μ R hR f gs hf hgs,
    v, hv, hlim⟩

end LinearPointwiseFull.CyclicOrthogonality

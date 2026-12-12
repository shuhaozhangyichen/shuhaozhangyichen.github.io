module

public import LinearPointwiseFull.CyclicOrthogonality
public import LinearPointwiseFull.ConditionalBesselDynamics

/-! # Taking real parts of ordinary complex Bessel approximants -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
open LinearPointwiseFull.SpectralModel
open LinearPointwiseFull.ConditionalBessel

namespace LinearPointwiseFull.RealPartBessel

variable {X : Type*} [MeasurableSpace X]

theorem sequenceBesselBound_re {μ : Measure X} {F : ℤ → X → ℂ} {C : ℝ}
    (hF : ComplexSequenceBesselBound μ F C) :
    SequenceBesselBound μ (fun n x => (F n x).re) C := by
  intro s c
  let G : X → ℂ := fun x => ∑ n ∈ s, (c n : ℂ) * F n x
  have hG := hF s (fun n => (c n : ℂ))
  have heq : finiteCombination (fun n x => (F n x).re) s c =
      (fun x => (G x).re) := by
    funext x
    simp only [finiteCombination, G, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hreal : MemLp (finiteCombination (fun n x => (F n x).re) s c) 2 μ := by
    rw [heq]
    exact hG.1.re
  refine ⟨hreal, ?_⟩
  calc
    (∫ x, (finiteCombination (fun n x => (F n x).re) s c x) ^ 2 ∂μ) ≤
        ∫ x, ‖G x‖ ^ 2 ∂μ := by
      apply integral_mono_ae hreal.integrable_sq hG.1.norm.integrable_sq
      filter_upwards [] with x
      rw [heq]
      apply sq_le_sq.mpr
      simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_re_le_norm (G x)
    _ ≤ C * ∑ n ∈ s, (c n) ^ 2 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hG.2

noncomputable def realPartLp (μ : Measure X) : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  Complex.reCLM.compLpL 2 μ

theorem realPartLp_ae (μ : Measure X) (f : Lp ℂ 2 μ) :
    realPartLp μ f =ᵐ[μ] fun x => (f x).re :=
  Complex.reCLM.coeFn_compLpL f

theorem realPartLp_toLp (μ : Measure X) (f : X → ℂ) (hf : MemLp f 2 μ) :
    realPartLp μ (hf.toLp f) = hf.re.toLp (fun x => (f x).re) := by
  apply Lp.ext
  have hfr : MemLp (fun x => (f x).re) 2 μ := hf.re
  filter_upwards [realPartLp_ae μ (hf.toLp f), hf.coeFn_toLp, hfr.coeFn_toLp]
    with x hx hf₀ hr
  rw [hx, hf₀, hr]

theorem realPartLp_toLp_ofReal (μ : Measure X) (f : X → ℝ) (hf : MemLp f 2 μ) :
    realPartLp μ (hf.ofReal.toLp (fun x => (f x : ℂ))) = hf.toLp f := by
  apply Lp.ext
  have hfc : MemLp (fun x => (f x : ℂ)) 2 μ := hf.ofReal
  filter_upwards [realPartLp_ae μ (hf.ofReal.toLp (fun x => (f x : ℂ))),
    hfc.coeFn_toLp, hf.coeFn_toLp] with x hx hfc₀ hf₀
  rw [hx, hfc₀, hf₀, Complex.ofReal_re]

theorem realPartLp_coe (μ : Measure X) (f : Lp ℂ 2 μ) :
    realPartLp μ f = (Lp.memLp f).re.toLp (fun x => (f x).re) := by
  simpa only [Lp.toLp_coeFn] using realPartLp_toLp μ f (Lp.memLp f)

theorem real_bessel_approximation_of_complex
    (μ : Measure X) (R : X ≃ᵐ X) {g : X → ℝ} (hg : MemLp g 2 μ)
    (gs : Lp ℂ 2 μ) (v : ℕ → Lp ℂ 2 μ)
    (hvb : ∀ n, ComplexSequenceBesselBound μ
      (fun k x => v n (integerIterate R k x)) ((n + 1 : ℕ) : ℝ))
    (hlim : Tendsto v atTop
      (𝓝 (hg.ofReal.toLp (fun x => (g x : ℂ)) - gs))) :
    (∀ n, SequenceBesselBound μ (orbitSequence R 1 (fun x => (v n x).re))
      ((n + 1 : ℕ) : ℝ)) ∧
      Tendsto (fun n => (Lp.memLp (v n)).re.toLp (fun x => (v n x).re)) atTop
        (𝓝 ((hg.sub (Lp.memLp gs).re).toLp (g - fun x => (gs x).re))) := by
  refine ⟨?_, ?_⟩
  · intro n
    have heq : orbitSequence R 1 (fun x => (v n x).re) =
        (fun k x => (v n (integerIterate R k x)).re) := by
      funext k x
      change (v n (integerIterate R (1 * k) x)).re = _
      rw [one_mul]
    rw [heq]
    exact sequenceBesselBound_re (hvb n)
  · have h := (realPartLp μ).continuous.tendsto
      (hg.ofReal.toLp (fun x => (g x : ℂ)) - gs) |>.comp hlim
    have ht : realPartLp μ (hg.ofReal.toLp (fun x => (g x : ℂ)) - gs) =
        (hg.sub (Lp.memLp gs).re).toLp (g - fun x => (gs x).re) := by
      rw [map_sub, realPartLp_toLp_ofReal μ g hg, realPartLp_coe μ gs,
        ← MemLp.toLp_sub]
    rw [ht] at h
    change Tendsto (fun n => realPartLp μ (v n)) atTop _ at h
    have hseq : (fun n => realPartLp μ (v n)) =
        (fun n => (Lp.memLp (v n)).re.toLp (fun x => (v n x).re)) := by
      funext n
      exact realPartLp_coe μ (v n)
    rwa [hseq] at h

end LinearPointwiseFull.RealPartBessel

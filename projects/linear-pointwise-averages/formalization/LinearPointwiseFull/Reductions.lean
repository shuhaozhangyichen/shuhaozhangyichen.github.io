module

public import LinearPointwiseFull.MainStatement

public section

/-!
# Basic reductions with the actual almost-everywhere quantifier

These lemmas justify changing L-infinity representatives and transferring a
limit from an approximating sequence when the pointwise error vanishes. They
do not prove the manuscript's distal characteristic-factor reduction.
-/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace LinearPointwiseFull

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A countable intersection of the translated conull sets suffices. -/
theorem ae_all_integer_translates_eq (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) {d : ℕ} {f g : Fin d → X → ℂ}
    (hfg : ∀ j, f j =ᵐ[μ] g j) :
    ∀ᵐ x ∂μ, ∀ j : Fin d, ∀ k : ℤ,
      f j (integerIterate T k x) = g j (integerIterate T k x) := by
  simp only [ae_all_iff]
  intro j k
  exact (measurePreserving_integerIterate T hT k).quasiMeasurePreserving.ae (hfg j)

/-- Changes on null sets do not change any length of the average on one
common conull set, even for signed and repeated slopes. -/
theorem multipleAverage_ae_eq_all_lengths (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) {d : ℕ} (a : Fin d → ℤ)
    {f g : Fin d → X → ℂ} (hfg : ∀ j, f j =ᵐ[μ] g j) :
    ∀ᵐ x ∂μ, ∀ N : ℕ, multipleAverage T a f N x = multipleAverage T a g N x := by
  filter_upwards [ae_all_integer_translates_eq T hT hfg] with x hx
  intro N
  unfold multipleAverage
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.prod_congr rfl
  intro j hj
  exact hx j (a j * (n + 1 : ℕ))

theorem convergesAE_congr (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) {d : ℕ} (a : Fin d → ℤ)
    {f g : Fin d → X → ℂ} (hfg : ∀ j, f j =ᵐ[μ] g j) :
    ConvergesAE μ T a f ↔ ConvergesAE μ T a g := by
  have haves := multipleAverage_ae_eq_all_lengths T hT a hfg
  constructor
  · intro hf
    filter_upwards [haves, hf] with x hx hfx
    obtain ⟨L, hL⟩ := hfx
    exact ⟨L, by simpa only [hx] using hL⟩
  · intro hg
    filter_upwards [haves, hg] with x hx hgx
    obtain ⟨L, hL⟩ := hgx
    exact ⟨L, by simpa only [hx] using hL⟩

/-- A general pointwise error reduction; proving its first hypothesis for
the distal approximation is a substantive uncompleted task. -/
theorem convergesAE_of_pointwise_difference
    (A B : ℕ → X → ℂ)
    (herror : ∀ᵐ x ∂μ,
      Tendsto (fun N : ℕ => A N x - B N x) atTop (𝓝 0))
    (hB : ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun N : ℕ => B N x) atTop (𝓝 L)) :
    ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun N : ℕ => A N x) atTop (𝓝 L) := by
  filter_upwards [herror, hB] with x hx hBx
  obtain ⟨L, hL⟩ := hBx
  refine ⟨L, ?_⟩
  simpa only [sub_add_cancel, zero_add] using hx.add hL

end LinearPointwiseFull

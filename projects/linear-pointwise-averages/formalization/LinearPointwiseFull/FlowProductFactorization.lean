module

public import LinearPointwiseFull.PhaseOffsets
public import LinearPointwiseFull.OutputPatternEstimate

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.FlowProductFactorization

open AdmissibleGeometry PhaseOffsets OutputEventEstimate
open ConditionalBessel SharedObservation

variable {X Z Y B ι J K L : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype K] [Fintype L]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

noncomputable def spatialProduct (T : X ≃ᵐ X) (a p : J → ℤ) (f : J → X → ℝ)
    (n : ℤ) (x : X) : ℝ := ∏ j, f j (integerIterate T (a j * n + p j) x)

noncomputable def flowProduct (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (b : K → ℤ) (δ : K → ι) (ap : L → ℤ)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ) (t : ℝ) (y : Y) : ℝ :=
  (∏ l, ψ l (G.parameter (G.flow.action ((ap l : ℝ) * t) y))) *
    (∏ j, f j (G.spatial (some i) (G.flow.action ((a j : ℝ) * t) y))) *
    (∏ k, g k (G.spatial (some (δ k)) (G.flow.action ((b k : ℝ) * t) y)))

noncomputable def remainingProduct (G : Geometry μ π T Y B ι)
    (i : ι) (b : K → ℤ) (δ : K → ι) (hδ : ∀ k, δ k ≠ i) (ap : L → ℤ)
    (g : K → X → ℝ) (ψ : L → B → ℝ) (s : ℝ) (n : ℕ)
    (z : B) (x : {j : ι // j ≠ i} → X) : ℝ :=
  (∏ l, ψ l (G.parameter_flow.action
    ((ap l : ℝ) * ((G.timeStep : ℝ) * n + s)) z)) *
  ∏ k, g k (integerIterate T (G.integerSpeed (some (δ k)) * b k * (n : ℤ) +
    ⌊G.parameter_phase (some (δ k)) z + (G.speed (some (δ k)) : ℝ) * (b k : ℝ) * s⌋)
      (x ⟨δ k, hδ k⟩))

noncomputable def blockProduct (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (b : K → ℤ) (δ : K → ι) (ap : L → ℤ)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (m : ℕ) (s : ℝ) (y : Y) : ℝ :=
  (m : ℝ)⁻¹ * ∑ n : Fin m,
    flowProduct G i a b δ ap f g ψ ((G.timeStep : ℝ) * (n : ℕ) + s) y

theorem measurable_spatialProduct (a p : J → ℤ) (f : J → X → ℝ)
    (hf : ∀ j, Measurable (f j)) (n : ℤ) : Measurable (spatialProduct T a p f n) := by
  exact Finset.measurable_prod _ (fun j _ => (hf j).comp (measurable_integerIterate T _))

theorem norm_spatialProduct_le_one (a p : J → ℤ) (f : J → X → ℝ)
    (hf : ∀ j x, ‖f j x‖ ≤ 1) (n : ℤ) (x : X) : ‖spatialProduct T a p f n x‖ ≤ 1 := by
  exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun j _ => norm_nonneg _)
    (fun j _ => hf j _))

theorem jointly_measurable_flowProduct (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (b : K → ℤ) (δ : K → ι) (ap : L → ℤ)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (hf : ∀ j, Measurable (f j)) (hg : ∀ k, Measurable (g k))
    (hψ : ∀ l, Measurable (ψ l)) :
    Measurable (fun ty : ℝ × Y => flowProduct G i a b δ ap f g ψ ty.1 ty.2) := by
  have hflow (c : ℤ) : Measurable (fun ty : ℝ × Y =>
      G.flow.action ((c : ℝ) * ty.1) ty.2) :=
    G.flow.jointly_measurable.comp
      ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  exact ((Finset.measurable_prod _ (fun l _ =>
      (hψ l).comp (G.parameter_measurable.comp (hflow (ap l))))).mul
    (Finset.measurable_prod _ (fun j _ =>
      (hf j).comp ((G.spatial_measurable (some i)).comp (hflow (a j)))))).mul
    (Finset.measurable_prod _ (fun k _ =>
      (hg k).comp ((G.spatial_measurable (some (δ k))).comp (hflow (b k)))))

theorem norm_flowProduct_le_one (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (b : K → ℤ) (δ : K → ι) (ap : L → ℤ)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (hf : ∀ j x, ‖f j x‖ ≤ 1) (hg : ∀ k x, ‖g k x‖ ≤ 1)
    (hψ : ∀ l z, ‖ψ l z‖ ≤ 1) (t : ℝ) (y : Y) :
    ‖flowProduct G i a b δ ap f g ψ t y‖ ≤ 1 := by
  apply norm_mul_le_one
  · apply norm_mul_le_one
    · exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun l _ => norm_nonneg _)
        (fun l _ => hψ l _))
    · exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun j _ => norm_nonneg _)
        (fun j _ => hf j _))
  · exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun k _ => norm_nonneg _)
      (fun k _ => hg k _))

theorem measurable_remainingProduct (G : Geometry μ π T Y B ι)
    (i : ι) (b : K → ℤ) (δ : K → ι) (hδ : ∀ k, δ k ≠ i) (ap : L → ℤ)
    (g : K → X → ℝ) (ψ : L → B → ℝ)
    (hg : ∀ k, Measurable (g k)) (s : ℝ) (n : ℕ) (z : B) :
    Measurable (remainingProduct G i b δ hδ ap g ψ s n z) := by
  apply Measurable.const_mul
  exact Finset.measurable_prod _ (fun k _ => (hg k).comp
    ((measurable_integerIterate T _).comp (measurable_pi_apply (⟨δ k, hδ k⟩ : {j : ι // j ≠ i}))))

theorem norm_remainingProduct_le_one (G : Geometry μ π T Y B ι)
    (i : ι) (b : K → ℤ) (δ : K → ι) (hδ : ∀ k, δ k ≠ i) (ap : L → ℤ)
    (g : K → X → ℝ) (ψ : L → B → ℝ)
    (hg : ∀ k x, ‖g k x‖ ≤ 1) (hψ : ∀ l z, ‖ψ l z‖ ≤ 1)
    (s : ℝ) (n : ℕ) (z : B) (x : {j : ι // j ≠ i} → X) :
    ‖remainingProduct G i b δ hδ ap g ψ s n z x‖ ≤ 1 := by
  apply norm_mul_le_one
  · exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun l _ => norm_nonneg _)
      (fun l _ => hψ l _))
  · exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun k _ => norm_nonneg _)
      (fun k _ => hg k _))

/-- The actual phase cocycle splits a flow tensor into the chosen original
output and all other outputs. The parameter test moves by its genuine flow.
No independence is involved in this algebraic identity. -/
theorem flowProduct_eq_spatial_remaining_ae (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (b : K → ℤ) (δ : K → ι) (hδ : ∀ k, δ k ≠ i)
    (ap : L → ℤ) (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (s : ℝ) (n : ℕ) :
    ∀ᵐ y ∂G.mass,
      flowProduct G i a b δ ap f g ψ ((G.timeStep : ℝ) * n + s) y =
        spatialProduct T (fun j => G.integerSpeed (some i) * a j)
          (offset (fun j => (G.speed (some i) : ℝ) * (a j : ℝ))
            (G.parameter_phase (some i) (G.parameter y)) s) f (n : ℤ)
          (G.spatial (some i) y) *
        remainingProduct G i b δ hδ ap g ψ s n (G.parameter y)
          (otherOutputs μ π T G i y) := by
  have hselected := eventually_all.mpr (fun j => spatial_blockTime G (some i) (a j) n s)
  have hremaining := eventually_all.mpr (fun k => spatial_blockTime G (some (δ k)) (b k) n s)
  have hparameter := eventually_all.mpr (fun l => G.parameter_equivariant
    ((ap l : ℝ) * ((G.timeStep : ℝ) * n + s)))
  have hphase := eventually_all.mpr (fun k => G.parameter_phase_eq (some (δ k)))
  filter_upwards [hselected, hremaining, hparameter, hphase,
    G.parameter_phase_eq (some i)] with y hs hr hp hu hui
  simp only [Function.comp_apply] at hp hu hui
  have hsel : (∏ j, f j (G.spatial (some i)
      (G.flow.action ((a j : ℝ) * ((G.timeStep : ℝ) * n + s)) y))) =
      spatialProduct T (fun j => G.integerSpeed (some i) * a j)
        (offset (fun j => (G.speed (some i) : ℝ) * (a j : ℝ))
          (G.parameter_phase (some i) (G.parameter y)) s) f (n : ℤ)
        (G.spatial (some i) y) := by
    apply Finset.prod_congr rfl
    intro j _
    dsimp [offset]
    rw [hs j, hui]
  have hpar : (∏ l, ψ l (G.parameter
      (G.flow.action ((ap l : ℝ) * ((G.timeStep : ℝ) * n + s)) y))) =
      ∏ l, ψ l (G.parameter_flow.action
        ((ap l : ℝ) * ((G.timeStep : ℝ) * n + s)) (G.parameter y)) := by
    apply Finset.prod_congr rfl
    intro l _
    rw [hp l]
  have hrem : (∏ k, g k (G.spatial (some (δ k))
      (G.flow.action ((b k : ℝ) * ((G.timeStep : ℝ) * n + s)) y))) =
      ∏ k, g k (integerIterate T
        (G.integerSpeed (some (δ k)) * b k * (n : ℤ) +
          ⌊G.parameter_phase (some (δ k)) (G.parameter y) +
            (G.speed (some (δ k)) : ℝ) * (b k : ℝ) * s⌋)
        (G.spatial (some (δ k)) y)) := by
    apply Finset.prod_congr rfl
    intro k _
    rw [hr k, hu k]
  change _ * _ * _ = _ * (_ * _)
  rw [hsel, hpar, hrem]
  change _ * _ * _ = _ * (_ * _)
  simp only [otherOutputs, mul_assoc, mul_left_comm]

theorem jointly_measurable_blockProduct (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (b : K → ℤ) (δ : K → ι) (ap : L → ℤ)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (hf : ∀ j, Measurable (f j)) (hg : ∀ k, Measurable (g k))
    (hψ : ∀ l, Measurable (ψ l)) (m : ℕ) :
    Measurable (fun sy : ℝ × Y => blockProduct G i a b δ ap f g ψ m sy.1 sy.2) := by
  have ht := jointly_measurable_flowProduct G i a b δ ap f g ψ hf hg hψ
  exact (Finset.measurable_sum _ (fun n _ => ht.comp
    ((measurable_const.add measurable_fst).prodMk measurable_snd))).const_mul _

theorem norm_blockProduct_le_one (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (b : K → ℤ) (δ : K → ι) (ap : L → ℤ)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (hf : ∀ j x, ‖f j x‖ ≤ 1) (hg : ∀ k x, ‖g k x‖ ≤ 1)
    (hψ : ∀ l z, ‖ψ l z‖ ≤ 1) (m : ℕ) (s : ℝ) (y : Y) :
    ‖blockProduct G i a b δ ap f g ψ m s y‖ ≤ 1 := by
  by_cases hm : m = 0
  · simp [blockProduct, hm]
  have hsum : ‖∑ n : Fin m,
      flowProduct G i a b δ ap f g ψ ((G.timeStep : ℝ) * (n : ℕ) + s) y‖ ≤ (m : ℝ) := by
    calc
      _ ≤ ∑ n : Fin m,
          ‖flowProduct G i a b δ ap f g ψ ((G.timeStep : ℝ) * (n : ℕ) + s) y‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum
        (fun n _ => norm_flowProduct_le_one G i a b δ ap f g ψ hf hg hψ _ y)
      _ = _ := by simp
  rw [blockProduct, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg m))).trans_eq
    (inv_mul_cancel₀ (by exact_mod_cast hm))

theorem blockProduct_eq_spatial_remaining_ae (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (b : K → ℤ) (δ : K → ι) (hδ : ∀ k, δ k ≠ i)
    (ap : L → ℤ) (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (m : ℕ) (s : ℝ) :
    ∀ᵐ y ∂G.mass,
      blockProduct G i a b δ ap f g ψ m s y =
        ProductGram.productAverage
          (fun n : Fin m => spatialProduct T (fun j => G.integerSpeed (some i) * a j)
            (offset (fun j => (G.speed (some i) : ℝ) * (a j : ℝ))
              (G.parameter_phase (some i) (G.parameter y)) s) f (n : ℤ))
          (fun n : Fin m => remainingProduct G i b δ hδ ap g ψ s (n : ℕ) (G.parameter y))
          (G.spatial (some i) y, otherOutputs μ π T G i y) := by
  have hall := eventually_all.mpr (fun n : Fin m =>
    flowProduct_eq_spatial_remaining_ae G i a b δ hδ ap f g ψ s (n : ℕ))
  filter_upwards [hall] with y hy
  unfold blockProduct ProductGram.productAverage
  congr 1
  exact Finset.sum_congr rfl (fun n _ => hy n)

section FinitePatterns

variable [DecidableEq J]

noncomputable def patternChoice (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (G.timeStep : ℝ))
    (z : B) : {p : J → ℤ // p ∈ offsetBox
      (fun j => (G.speed (some i) : ℝ) * (a j : ℝ)) (G.timeStep : ℝ)} := by
  classical
  let q : J → ℝ := fun j => (G.speed (some i) : ℝ) * (a j : ℝ)
  let p := offset q (G.parameter_phase (some i) z) s
  exact if hp : p ∈ offsetBox q (G.timeStep : ℝ) then ⟨p, hp⟩ else
    ⟨offset q 0 s, offset_mem_box q (G.timeStep : ℝ) 0 s ⟨le_rfl, zero_lt_one⟩ hs⟩

theorem patternChoice_eq_ae (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (G.timeStep : ℝ)) :
    ∀ᵐ y ∂G.mass,
      (patternChoice G i a s hs (G.parameter y)).val =
        offset (fun j => (G.speed (some i) : ℝ) * (a j : ℝ))
          (G.parameter_phase (some i) (G.parameter y)) s := by
  classical
  filter_upwards [G.parameter_phase_eq (some i)] with y hy
  simp only [Function.comp_apply] at hy
  have hp : offset (fun j => (G.speed (some i) : ℝ) * (a j : ℝ))
      (G.parameter_phase (some i) (G.parameter y)) s ∈ offsetBox
        (fun j => (G.speed (some i) : ℝ) * (a j : ℝ)) (G.timeStep : ℝ) := by
    rw [hy]
    exact offset_mem_box _ _ _ _ (G.phase_range (some i) y) hs
  simp only [patternChoice, hp, ↓reduceDIte]

theorem blockProduct_eq_finite_pattern_ae (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (b : K → ℤ) (δ : K → ι) (hδ : ∀ k, δ k ≠ i)
    (ap : L → ℤ) (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (m : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (G.timeStep : ℝ)) :
    ∀ᵐ y ∂G.mass,
      blockProduct G i a b δ ap f g ψ m s y =
        ProductGram.productAverage
          (fun n : Fin m => spatialProduct T (fun j => G.integerSpeed (some i) * a j)
            (patternChoice G i a s hs (G.parameter y)).val f (n : ℤ))
          (fun n : Fin m => remainingProduct G i b δ hδ ap g ψ s (n : ℕ) (G.parameter y))
          (G.spatial (some i) y, otherOutputs μ π T G i y) := by
  filter_upwards [blockProduct_eq_spatial_remaining_ae G i a b δ hδ ap f g ψ m s,
    patternChoice_eq_ae G i a s hs] with y hy hp
  rw [hp]
  exact hy

end FinitePatterns

end LinearPointwiseFull.FlowProductFactorization

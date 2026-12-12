module

public import LinearPointwiseFull.ErgodicReduction
public import LinearPointwiseFull.DistalPointwise
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

@[expose] public section

/-!
# The final deductions in Section 7

For both conclusions we use the difference of the two complex averages in
(1.3). The weak-mixing case uses the square of the orbit factor and the
triviality of its distal factor. The ordinary convergence proof groups the
integer coefficients before passing to an orbit factor and decomposing its
measure. Bounded representatives are chosen before disintegration.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace LinearPointwiseFull.PaperConclusion

open DistalModel

section Standard

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  (ν : Measure Y) [IsProbabilityMeasure ν] (R : Y ≃ᵐ Y)
  (hR : Ergodic R ν) (F : DistalFactor ν R)

/-- A conditional expectation has an actual bounded representative on the factor,
up to its own null sets. -/
theorem condExp_factorization (f : Y → ℂ) (hf : MemLp f ⊤ ν) :
    ∃ g : F.Z → ℂ, MemLp g ⊤ F.mass ∧
      ν[f | F.measurableZ.comap F.factor] = g ∘ F.factor := by
  obtain ⟨g, hg, he⟩ := (stronglyMeasurable_condExp
    (μ := ν) (f := f) (m := F.measurableZ.comap F.factor)).exists_eq_measurable_comp
  refine ⟨g, ?_, he⟩
  rw [← F.marginal]
  apply (memLp_map_measure_iff hg.aestronglyMeasurable
    F.measurable_factor.aemeasurable).mpr
  rw [← he]
  exact hf.condExp le_top

include hR in
theorem ergodic_convergence {d : ℕ} (hd : 0 < d)
    (a : Fin d → ℤ) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (f : Fin d → Y → ℂ) (hf : ∀ j, MemLp (f j) ⊤ ν)
    (hchar : ∀ᵐ y ∂ν, Tendsto (fun N => multipleAverage R a f N y -
      multipleAverage R a (fun j => ν[f j | F.measurableZ.comap F.factor]) N y)
      atTop (𝓝 0)) : ConvergesAE ν R a f := by
  choose g hg he using fun j => condExp_factorization ν R F (f j) (hf j)
  apply convergesAE_of_pointwise_difference _ _ hchar
  simp_rw [he]
  exact DistalPointwise.convergesAE_factor_inputs ν R hR F hd a g ha ha0 hg

include hR in
/-- Once the conditional means are constant, (1.3) gives (1.2) without
any norm-convergence theorem for multiple averages. -/
theorem product_limit {d : ℕ} (a : Fin d → ℤ) (f : Fin d → Y → ℂ)
    (hchar : ∀ᵐ y ∂ν, Tendsto (fun N => multipleAverage R a f N y -
      multipleAverage R a (fun j => ν[f j | F.measurableZ.comap F.factor]) N y)
      atTop (𝓝 0))
    (hconst : ∀ j, ν[f j | F.measurableZ.comap F.factor] =ᵐ[ν]
      fun _ => ∫ y, f j y ∂ν) :
    ∀ᵐ y ∂ν, Tendsto (fun N => multipleAverage R a f N y) atTop
      (𝓝 (∏ j, ∫ y, f j y ∂ν)) := by
  filter_upwards [hchar, multipleAverage_ae_eq_all_lengths R hR.toMeasurePreserving a hconst]
    with y hy he
  have hmean : Tendsto (fun N => multipleAverage R a
      (fun j => ν[f j | F.measurableZ.comap F.factor]) N y) atTop
      (𝓝 (∏ j, ∫ y, f j y ∂ν)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
    rw [he N]
    simp [multipleAverage, nsmul_eq_mul, hn]
  simpa only [sub_add_cancel, zero_add] using hy.add hmean

end Standard

variable {X : Type*} [MeasurableSpace X]

/-- In the orbit system the square shift is a factor of the original square. -/
theorem weakMixing_orbit {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (hw : WeaklyMixing μ T)
    {d : ℕ} (g : Fin d → X → ℂ) (hg : ∀ j, Measurable (g j)) :
    WeaklyMixing (orbitMeasure μ T g) (orbitShift d) := by
  have hp := measurePreserving_orbitName T hT g hg
  apply (hp.prod hp).ergodic_of_ergodic_semiconj hw
    ((orbitShift d).measurable.prodMap (orbitShift d).measurable)
  intro x
  exact Prod.ext (orbitName_semiconj T g x.1) (orbitName_semiconj T g x.2)

/-- Group the coefficients, code the resulting tuple and pass to ergodic
components of the shift. All components use the same measurable, everywhere
bounded representatives. -/
theorem convergence_of_ergodic
    (hcore : ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
      (ν : Measure Y) [IsProbabilityMeasure ν] (R : Y ≃ᵐ Y), Ergodic R ν →
      ∀ {d : ℕ}, 0 < d → ∀ a : Fin d → ℤ, Function.Injective a →
        (∀ j, a j ≠ 0) → ∀ f : Fin d → Y → ℂ, (∀ j, MemLp (f j) ⊤ ν) →
          ConvergesAE ν R a f) :
    FullPointwiseStatement X := by
  intro μ hμ T hT d a f hf
  let : IsProbabilityMeasure μ := hμ
  apply convergesAE_of_distinct_nonzero_slopes T _ a f hf
  intro m b g hm hb hb0 hg
  apply convergesAE_of_bounded_measurable_inputs T hT b _ g hg
  intro u C hu hub
  let ν := orbitMeasure μ T u
  let : IsProbabilityMeasure ν := orbitMeasure_isProbability T u
  have hS := measurePreserving_orbitShift T hT u hu
  apply convergesAE_of_orbitFactor T hT b u hu
  have hlp := memLp_orbitCoordinate T hT u hu (fun j =>
    memLp_top_of_bound (hu j).aestronglyMeasurable (C : ℝ) (ae_of_all μ (hub j)))
  apply convergesAE_of_bounded_measurable_inputs (orbitShift m) hS b _ orbitCoordinate hlp
  intro v B hv hvb
  obtain ⟨κ, hκ, hbar, he⟩ :=
    Published.varadarajan_ergodic_decomposition ν (orbitShift m) hS
  let : IsMarkovKernel κ := hκ
  apply convergesAE_of_kernel_barycentre κ ν hbar (orbitShift m) b v hv
  filter_upwards [he] with z hz
  exact hcore (κ z) (orbitShift m) hz hm b hb hb0 v fun j =>
    memLp_top_of_bound (hv j).aestronglyMeasurable (B : ℝ) (ae_of_all _ (hvb j))

/-- Transfer the value of the limit as well as convergence back through the
orbit factor, including the equality of the integrals in the product. -/
theorem weakMixing_of_standard
    (hcore : ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
      (ν : Measure Y) [IsProbabilityMeasure ν] (R : Y ≃ᵐ Y),
      Ergodic R ν → WeaklyMixing ν R →
      ∀ {d : ℕ}, 0 < d → ∀ a : Fin d → ℤ, Function.Injective a →
        (∀ j, a j ≠ 0) → ∀ f : Fin d → Y → ℂ, (∀ j, MemLp (f j) ⊤ ν) →
          ∀ᵐ y ∂ν, Tendsto (fun N => multipleAverage R a f N y) atTop
            (𝓝 (∏ j, ∫ t, f j t ∂ν))) :
    WeakMixingLimitStatement X := by
  intro μ hμ T hT hw d a f ha ha0 hf
  let : IsProbabilityMeasure μ := hμ
  by_cases hd : 0 < d
  · obtain ⟨g, C, hg, hgb, hfg⟩ := exists_measurable_bounded_representatives f hf
    let ν := orbitMeasure μ T g
    let : IsProbabilityMeasure ν := orbitMeasure_isProbability T g
    have hp := measurePreserving_orbitName T hT g hg
    have hsw := weakMixing_orbit T hT hw g hg
    have hs : Ergodic (orbitShift d) ν :=
      (show MeasurePreserving Prod.fst (ν.prod ν) ν from measurePreserving_fst).ergodic_of_ergodic_semiconj
        hsw (orbitShift d).measurable (fun _ => rfl)
    have hlim := hcore ν (orbitShift d) hs hsw hd a ha ha0 orbitCoordinate
      (memLp_orbitCoordinate T hT g hg (fun j => memLp_top_of_bound (hg j).aestronglyMeasurable (C : ℝ) (ae_of_all _ (hgb j))))
    have hint (j : Fin d) : (∫ y, orbitCoordinate j y ∂ν) = ∫ x, f j x ∂μ := by
      change (∫ y, orbitCoordinate j y ∂μ.map (orbitName T g)) = _
      rw [integral_map hp.measurable.aemeasurable
        (measurable_orbitCoordinate j).aestronglyMeasurable]
      exact integral_congr_ae (hfg j).symm
    filter_upwards [hp.quasiMeasurePreserving.ae hlim,
      multipleAverage_ae_eq_all_lengths T hT a hfg] with x hx he
    simpa only [he, multipleAverage_orbitName T a g, hint] using hx
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    exact ae_of_all _ fun x => by simpa using tendsto_multipleAverage_empty T a f x

end LinearPointwiseFull.PaperConclusion

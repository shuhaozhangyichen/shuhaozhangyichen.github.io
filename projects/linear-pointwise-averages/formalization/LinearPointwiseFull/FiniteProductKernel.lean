module

public import LinearPointwiseFull.SelectedLaw
public import LinearPointwiseFull.ConditionalJoinings
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Finite products of actual probability kernels

A finite product measure depending measurably on a parameter is constructed
as a kernel by a measurable-rectangle argument. This supplies the genuine
conditional-product kernel used in the extremal closure step.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.FiniteProductKernel

variable {J B : Type*} [Fintype J] [MeasurableSpace B]
  {X : J → Type*} [∀ j, MeasurableSpace (X j)]
  (κ : ∀ j, Kernel B (X j)) [∀ j, IsMarkovKernel (κ j)]

theorem measurable_pi : Measurable (fun b => Measure.pi (fun j => κ j b)) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let C : Set (Set (∀ j, X j)) :=
    Set.pi Set.univ '' Set.pi Set.univ (fun j => {s : Set (X j) | MeasurableSet s})
  have hgen : (inferInstance : MeasurableSpace (∀ j, X j)) = MeasurableSpace.generateFrom C := by
    simpa only [C] using (generateFrom_pi (α := X)).symm
  induction s, hs using MeasurableSpace.induction_on_inter hgen isPiSystem_pi with
  | empty => simpa only [measure_empty] using (measurable_const : Measurable (fun _ : B => (0 : ℝ≥0∞)))
  | basic s hs =>
      rcases hs with ⟨t, ht, rfl⟩
      have htm : ∀ j, MeasurableSet (t j) := by
        simpa only [Set.mem_univ_pi, Set.mem_ofPred_eq] using ht
      simp only [Measure.pi_pi]
      exact Finset.measurable_prod Finset.univ (fun j _ => (κ j).measurable_coe (htm j))
  | compl s hs ih =>
      simp only [measure_compl hs (measure_ne_top _ _), measure_univ]
      exact measurable_const.sub ih
  | iUnion f hdisj hf ih =>
      simp only [measure_iUnion hdisj hf]
      exact Measurable.tsum ih

noncomputable def pi : Kernel B (∀ j, X j) where
  toFun b := Measure.pi (fun j => κ j b)
  measurable' := measurable_pi κ

@[simp] theorem pi_apply (b : B) : pi κ b = Measure.pi (fun j => κ j b) := rfl

instance pi_markov : IsMarkovKernel (pi κ) := ⟨fun b => by
  change IsProbabilityMeasure (Measure.pi (fun j => κ j b))
  infer_instance⟩

@[simp] theorem pi_apply_rectangle (b : B) (s : ∀ j, Set (X j)) :
    pi κ b (Set.pi Set.univ s) = ∏ j, κ j b (s j) := Measure.pi_pi _ _

theorem integral_pi_tensor (b : B) (f : ∀ j, X j → ℝ) :
    (∫ x, ∏ j, f j (x j) ∂pi κ b) = ∏ j, ∫ x, f j x ∂κ j b := by
  change (∫ x, ∏ j, f j (x j) ∂Measure.pi (fun j => κ j b)) = _
  exact integral_fintype_prod_eq_prod f

end LinearPointwiseFull.FiniteProductKernel

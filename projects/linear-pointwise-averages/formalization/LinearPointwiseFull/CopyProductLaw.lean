module

public import LinearPointwiseFull.SelectedCopyContradiction
public import LinearPointwiseFull.ConditionalCenteredExpansion
public import LinearPointwiseFull.CanonicalSpatialCentering
public import LinearPointwiseFull.ConditionalProductCharacterization

@[expose] public section

/-!
# Closing the conditional product law from proper sublists

The proper conditional laws kill all proper centered subproducts. The
remaining full centered product is tested by parameter rectangles. Its
vanishing gives the full product law by the exact finite centered expansion
and uniqueness of the actual conditional kernel.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace LinearPointwiseFull.CopyProductLaw

open CopyReplacement SelectedExtension ConditionalJoinings SelectedLaw
  CanonicalSpatialCentering ConditionalCenteredExpansion ConditionalProductCharacterization
  ParameterProductTests

variable {Ω X Z P A : Type*} [Fintype A] [DecidableEq A]
  [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace P]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace P] [Nonempty P]

theorem factorAverage_proper_centered_subproduct_eq_zero
    (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (hπ : Measurable π) (d : JointData (ι := A) (P := P) ν μ π)
    (H : A → X → ℝ) (hH : ∀ j, Measurable (H j))
    (hcenter : ∀ j, factorAverage μ π (H j) =ᵐ[μ.map π] 0)
    (K : Finset A) (hK : K.Nonempty) (j : A) (hj : j ∉ K) :
    factorAverage ν d.parameter (fun ω => ∏ k ∈ K, H k (d.coordinate k ω))
      =ᵐ[ν.map d.parameter] 0 := by
  classical
  obtain ⟨k₀, hk₀⟩ := hK
  have hkj : k₀ ≠ j := fun h => hj (h ▸ hk₀)
  let F : A → X → ℝ := fun k x => if k ∈ K then H k x else 1
  have hFm (k : A) : Measurable (F k) := by
    by_cases hk : k ∈ K
    · simpa only [F, ite_eq_left hk] using hH k
    · simp only [F, ite_eq_right hk]
      exact measurable_const
  have heq : complementaryInput (1 : P → ℝ) F j ∘ dropCoordinate ν μ π d j =
      fun ω => ∏ k ∈ K, H k (d.coordinate k ω) := by
    funext ω
    change (1 : ℝ) * (∏ k : Other j, F k.val (d.coordinate k.val ω)) = _
    rw [one_mul]
    calc
      _ = F j (d.coordinate j ω) * ∏ k : Other j, F k.val (d.coordinate k.val ω) := by
        simp only [F, ite_eq_right hj, one_mul]
      _ = ∏ k, F k (d.coordinate k ω) :=
        (Fintype.prod_eq_mul_prod_subtype_ne (fun k => F k (d.coordinate k ω)) j).symm
      _ = _ := Fintype.prod_ite_mem K (fun k => H k (d.coordinate k ω))
  have hcomp := complementaryInput_factorAverage ν μ π d (1 : P → ℝ)
    measurable_const F hFm j
  rw [heq] at hcomp
  have hlabel : MeasurePreserving (d.label k₀) (ν.map d.parameter) (μ.map π) :=
    ⟨d.label_measurable k₀, parameter_label_law ν μ π d hπ k₀⟩
  filter_upwards [hcomp, hlabel.quasiMeasurePreserving.ae (hcenter k₀)] with p hp hz
  rw [hp]
  simp only [Pi.one_apply, one_mul]
  have hval : factorAverage μ π (F k₀) (d.label k₀ p) = 0 := by
    simpa only [F, ite_eq_left hk₀, Pi.zero_apply] using hz
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨k₀, hkj⟩ : Other j)) hval

section ParameterArray

variable {B I : Type*} [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B] [Fintype I]

theorem conditional_product_of_no_goodFamily
    (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ]
    (π : X → Z) (hπ : Measurable π) (d : JointData (ι := A) (P := I → B) ν μ π)
    (hno : ∀ ψ : I → B → ℝ, (∀ i, Measurable (ψ i)) → (∀ i b, ‖ψ i b‖ ≤ 1) →
      ∀ f : A → X → ℝ, ¬ GoodFamily ν μ π d (slotProduct ψ) f) :
    ∀ᵐ p ∂ν.map d.parameter,
      (conditionalLaw ν d.parameter p).map (fun ω j => d.coordinate j ω) =
        Measure.pi (fun j => conditionalLaw μ π (d.label j p)) := by
  classical
  have hfull (H : A → X → ℝ) (hH : ∀ j, Measurable (H j))
      (hHb : ∀ j x, ‖H j x‖ ≤ 1)
      (hcenter : ∀ j, factorAverage μ π (H j) =ᵐ[μ.map π] 0) :
      factorAverage ν d.parameter (fun ω => ∏ j, H j (d.coordinate j ω))
        =ᵐ[ν.map d.parameter] 0 := by
    apply factorAverage_eq_zero_of_parameter_products ν d.parameter d.parameter_measurable
      (fun ω => ∏ j, H j (d.coordinate j ω))
      (Finset.measurable_prod _ (fun j _ => (hH j).comp (d.coordinate_measurable j)))
      (fun ω => by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hHb j _))
    intro ψ hψ hψb
    by_contra hne
    exact hno ψ hψ hψb H ⟨hH, hHb, hcenter, hne⟩
  let κ : A → Kernel (I → B) X := fun j =>
    (conditionalLaw μ π).comap (d.label j) (d.label_measurable j)
  apply conditionalLaw_map_eq_pi_of_tensor_moments ν d.parameter
    (fun ω j => d.coordinate j ω) (Measurable.of_eval d.coordinate_measurable) κ
  intro f hf hfb
  let M : A → Z → ℝ := fun j => factorAverage μ π (f j)
  let H : A → X → ℝ := fun j => halfDifference (f j) (M j ∘ π)
  have hMm (j : A) : Measurable (M j) :=
    (stronglyMeasurable_factorAverage μ π (hf j).stronglyMeasurable).measurable
  have hMb (j : A) (z : Z) : ‖M j z‖ ≤ 1 := norm_factorAverage_le μ π (hfb j) z
  have hHm (j : A) : Measurable (H j) :=
    measurable_halfDifference _ _ (hf j) ((hMm j).comp hπ)
  have hHb (j : A) (x : X) : ‖H j x‖ ≤ 1 :=
    norm_halfDifference_le_one _ _ (hfb j) (fun x => hMb j (π x)) x
  have hHc (j : A) : factorAverage μ π (H j) =ᵐ[μ.map π] 0 :=
    factorAverage_halfDifference_eq_zero μ π hπ (f j) (hf j) (hfb j)
      (M j) (hMm j) (hMb j) (Filter.EventuallyEq.rfl)
  have hexp := factorAverage_prod_eq_of_centered_subproducts ν d.parameter
    d.parameter_measurable (Finset.univ : Finset A)
    (fun j ω => f j (d.coordinate j ω)) (fun j ω => H j (d.coordinate j ω))
    (fun j p => M j (d.label j p))
    (fun j => (hHm j).comp (d.coordinate_measurable j)) (fun j ω => hHb j _)
    (fun j => by
      filter_upwards [d.factor_ae j] with ω hω
      change f j (d.coordinate j ω) = M j (d.label j (d.parameter ω)) +
        2 * ((f j (d.coordinate j ω) - M j (π (d.coordinate j ω))) / 2)
      rw [hω]
      ring)
    (fun K hK hKne => by
      by_cases heq : K = Finset.univ
      · subst K
        exact hfull H hHm hHb hHc
      · have hnot : ∃ j, j ∉ K := by
          by_contra hall
          apply heq
          apply Finset.eq_univ_of_forall
          intro j
          by_contra hj
          exact hall ⟨j, hj⟩
        obtain ⟨j, hj⟩ := hnot
        exact factorAverage_proper_centered_subproduct_eq_zero ν μ π hπ d H hHm hHc K hKne j hj)
  simpa only [κ, Kernel.comap_apply, M, factorAverage] using hexp

end ParameterArray

end LinearPointwiseFull.CopyProductLaw

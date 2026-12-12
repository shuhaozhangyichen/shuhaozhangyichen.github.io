module

public import LinearPointwiseFull.ConditionalJoinings
public import LinearPointwiseFull.RelativeInvariantDescent
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-! # Restriction to a base component preserves the actual conditional laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory
open LinearPointwiseFull.ConditionalJoinings
open LinearPointwiseFull.RelativeInvariantDescent

namespace LinearPointwiseFull.ConditionalComponents

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

theorem restrict_compProd_base
    (ν : Measure Z) [SFinite ν] (K : Kernel Z X) [IsSFiniteKernel K]
    (E : Set Z) (hE : MeasurableSet E) :
    (ν ⊗ₘ K).restrict (E ×ˢ univ) = (ν.restrict E) ⊗ₘ K := by
  have heq : (fun zx : Z × X => (E.indicator (1 : Z → ℝ≥0∞)) zx.1) =
      (E ×ˢ univ).indicator 1 := by
    funext zx
    by_cases hz : zx.1 ∈ E <;> simp [indicator_apply, hz]
  have h := Measure.withDensity_compProd (μ := ν) (κ := K)
    (f := E.indicator 1) (measurable_const.indicator hE)
  rw [withDensity_indicator_one hE, heq,
    withDensity_indicator_one (hE.prod MeasurableSet.univ)] at h
  exact h.symm

theorem scaled_restrict_map_factor
    (μ : Measure X) (π : X → Z) (hπ : Measurable π)
    (E : Set Z) (hE : MeasurableSet E) (c : ℝ≥0∞) :
    (c • μ.restrict (π ⁻¹' E)).map π = c • (μ.map π).restrict E := by
  rw [Measure.map_smul _ hπ.aemeasurable, ← Measure.restrict_map hπ hE]

section ConditionalLaw

variable [StandardBorelSpace X] [Nonempty X]

theorem scaled_restrict_conditional_reconstruct
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (E : Set Z) (hE : MeasurableSet E) (c : ℝ≥0∞) :
    (c • μ.restrict (π ⁻¹' E)).map (fun x => (π x, x)) =
      (c • (μ.map π).restrict E) ⊗ₘ conditionalLaw μ π := by
  have hp : Measurable (fun x => (π x, x)) := hπ.prodMk measurable_id
  have hpre : (fun x => (π x, x)) ⁻¹' (E ×ˢ univ) = π ⁻¹' E := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ, and_true]
  rw [Measure.map_smul _ hp.aemeasurable, ← hpre,
    ← Measure.restrict_map hp (hE.prod MeasurableSet.univ),
    ← conditionalLaw_reconstruct μ π hπ,
    restrict_compProd_base _ _ E hE, Measure.compProd_smul_left]

/-- Normalization and restriction concern only the base.  Consequently the
regular conditional probability measures on all surviving fibres agree. -/
theorem conditionalLaw_scaled_restrict
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (E : Set Z) (hE : MeasurableSet E) (c : ℝ≥0∞)
    [IsFiniteMeasure (c • μ.restrict (π ⁻¹' E))] :
    conditionalLaw (c • μ.restrict (π ⁻¹' E)) π =ᵐ[c • (μ.map π).restrict E]
      conditionalLaw μ π := by
  have h := conditionalLaw_unique (c • μ.restrict (π ⁻¹' E)) π hπ
    (conditionalLaw μ π) (by
      rw [scaled_restrict_map_factor μ π hπ E hE c]
      exact scaled_restrict_conditional_reconstruct μ π hπ E hE c)
  simpa only [scaled_restrict_map_factor μ π hπ E hE c] using h

/-- The original conditional kernel reconstructs the normalized component. -/
theorem conditionalLaw_comp_scaled_restrict
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (E : Set Z) (hE : MeasurableSet E) (c : ℝ≥0∞)
    [IsFiniteMeasure (c • μ.restrict (π ⁻¹' E))] :
    conditionalLaw μ π ∘ₘ (c • (μ.map π).restrict E) =
      c • μ.restrict (π ⁻¹' E) := by
  calc
    _ = conditionalLaw (c • μ.restrict (π ⁻¹' E)) π ∘ₘ
        (c • (μ.map π).restrict E) :=
      Measure.comp_congr (conditionalLaw_scaled_restrict μ π hπ E hE c).symm
    _ = c • μ.restrict (π ⁻¹' E) := by
      rw [← scaled_restrict_map_factor μ π hπ E hE c]
      exact conditionalLaw_comp _ π hπ

end ConditionalLaw

section RelativeSquare

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

/-- Restricting and normalizing a system on a base set commutes with taking
its relatively independent square.  There is only one normalization factor
on the square, since the two copies share their conditioned base. -/
theorem relativeJoining_scaled_restrict
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (E : Set Z) (hE : MeasurableSet E) (c : ℝ≥0∞) (hc : c ≠ ∞)
    [IsFiniteMeasure (c • μ.restrict (π ⁻¹' E))] :
    relativeJoining (c • μ.restrict (π ⁻¹' E))
      (c • μ.restrict (π ⁻¹' E)) π π =
      c • (relativeJoining μ μ π π).restrict ((fun xy : X × X => π xy.1) ⁻¹' E) := by
  let γ := relativeJoining μ μ π π
  let p : X × X → Z := fun xy => π xy.1
  have hp : Measurable p := hπ.comp measurable_fst
  letI : IsFiniteMeasure (c • γ.restrict (p ⁻¹' E)) := Measure.smul_finite _ hc
  have hbase : γ.map p = μ.map π := relativeJoining_map_factor μ μ π π hπ
  have hsmall : c • (μ.map π).restrict E ≪ μ.map π :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left c
  have hκ := conditionalLaw_scaled_restrict μ π hπ E hE c
  have hκprod :
      relativeKernel (c • μ.restrict (π ⁻¹' E)) (c • μ.restrict (π ⁻¹' E)) π π
        =ᵐ[c • (μ.map π).restrict E] relativeKernel μ μ π π := by
    filter_upwards [hκ] with z hz
    simp only [relativeKernel, Kernel.prod_apply, hz]
  have hγκ : conditionalLaw γ p =ᵐ[c • (μ.map π).restrict E]
      relativeKernel μ μ π π :=
    hsmall.ae_eq (relativeJoining_conditionalLaw μ μ π π hπ hπ rfl)
  calc
    _ = relativeKernel μ μ π π ∘ₘ (c • (μ.map π).restrict E) := by
      rw [relativeJoining, scaled_restrict_map_factor μ π hπ E hE c]
      exact Measure.comp_congr hκprod
    _ = conditionalLaw γ p ∘ₘ (c • (μ.map π).restrict E) :=
      Measure.comp_congr hγκ.symm
    _ = c • γ.restrict (p ⁻¹' E) := by
      rw [← hbase]
      exact conditionalLaw_comp_scaled_restrict γ p hp E hE c

/-- Relative invariant descent survives restriction to an invariant base
component.  The proof extends an invariant function by zero and uses the
proved equality of the two actual relative-square measures. -/
theorem squareInvariantDescent_scaled_restrict
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (R : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hfactor : Function.Semiconj π R S)
    (hdesc : SquareInvariantDescent μ π R)
    (E : Set Z) (hE : MeasurableSet E) (hEinv : S ⁻¹' E = E)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hc0 : c ≠ 0)
    [IsFiniteMeasure (c • μ.restrict (π ⁻¹' E))] :
    SquareInvariantDescent (c • μ.restrict (π ⁻¹' E)) π R := by
  intro F hF hinv
  let γ := relativeJoining μ μ π π
  let P : Set (X × X) := (fun xy : X × X => π xy.1) ⁻¹' E
  have hP : MeasurableSet P := (hπ.comp measurable_fst) hE
  have hPinv (xy : X × X) : (R xy.1, R xy.2) ∈ P ↔ xy ∈ P := by
    change π (R xy.1) ∈ E ↔ π xy.1 ∈ E
    rw [hfactor xy.1]
    change π xy.1 ∈ S ⁻¹' E ↔ π xy.1 ∈ E
    rw [hEinv]
  have hmeasure := relativeJoining_scaled_restrict μ π hπ E hE c hc
  have hrestrict : ∀ᵐ xy ∂γ.restrict P, F (R xy.1, R xy.2) = F xy := by
    rw [hmeasure] at hinv
    exact (Measure.absolutelyContinuous_smul hc0).ae_eq hinv
  have hon : ∀ᵐ xy ∂γ, xy ∈ P → F (R xy.1, R xy.2) = F xy :=
    (ae_restrict_iff' hP).mp hrestrict
  let G : X × X → ℂ := P.indicator F
  have hG : StronglyMeasurable G := hF.indicator hP
  have hGinv : ∀ᵐ xy ∂γ, G (R xy.1, R xy.2) = G xy := by
    filter_upwards [hon] with xy hxy
    by_cases hx : xy ∈ P
    · simpa only [G, indicator_of_mem hx, indicator_of_mem ((hPinv xy).mpr hx)]
        using hxy hx
    · simp only [G, indicator_of_notMem hx,
        indicator_of_notMem (mt (hPinv xy).mp hx)]
  obtain ⟨h, hh, hbase⟩ := hdesc G hG hGinv
  refine ⟨h, hh, ?_⟩
  rw [hmeasure]
  apply Measure.ae_smul_measure _ c
  filter_upwards [ae_restrict_of_ae hbase, ae_restrict_mem hP] with xy hxy hx
  change xy ∈ P at hx
  change P.indicator F xy = h (π xy.1) at hxy
  rw [indicator_of_mem hx] at hxy
  exact hxy

theorem measurePreserving_scaled_restrict_base
    (μ : Measure X) (π : X → Z) (hπ : Measurable π)
    (R : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hR : MeasurePreserving R μ μ)
    (hfactor : Function.Semiconj π R S)
    (E : Set Z) (hE : MeasurableSet E) (hEinv : S ⁻¹' E = E) (c : ℝ≥0∞) :
    MeasurePreserving R (c • μ.restrict (π ⁻¹' E))
      (c • μ.restrict (π ⁻¹' E)) := by
  have hpre : R ⁻¹' (π ⁻¹' E) = π ⁻¹' E := by
    ext x
    change π (R x) ∈ E ↔ π x ∈ E
    rw [hfactor x]
    change π x ∈ S ⁻¹' E ↔ π x ∈ E
    rw [hEinv]
  have h := hR.restrict_preimage (hπ hE)
  rw [hpre] at h
  exact h.smul_measure c

/-- An ergodic base component lifts to an ergodic extension component.
The normalized measure and its relative square are the actual restrictions. -/
theorem component_ergodic
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (R : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hR : MeasurePreserving R μ μ)
    (hfactor : Function.Semiconj π R S) (hdesc : SquareInvariantDescent μ π R)
    (E : Set Z) (hE : MeasurableSet E) (hEinv : S ⁻¹' E = E)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hc0 : c ≠ 0)
    [IsProbabilityMeasure (c • μ.restrict (π ⁻¹' E))]
    (hS : Ergodic S (c • (μ.map π).restrict E)) :
    Ergodic R (c • μ.restrict (π ⁻¹' E)) := by
  apply ergodic_of_base_ergodic (c • μ.restrict (π ⁻¹' E)) π hπ R S
    (measurePreserving_scaled_restrict_base μ π hπ R S hR hfactor E hE hEinv c)
    hfactor
    (squareInvariantDescent_scaled_restrict μ π hπ R S hfactor hdesc E hE hEinv c hc hc0)
  simpa only [scaled_restrict_map_factor μ π hπ E hE c] using hS

/-- Centering on the restricted base gives the exact Kronecker
orthogonality needed on that component. -/
theorem component_orthogonalToEigenfunctions
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (R : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hR : MeasurePreserving R μ μ)
    (hfactor : Function.Semiconj π R S) (hdesc : SquareInvariantDescent μ π R)
    (E : Set Z) (hE : MeasurableSet E) (hEinv : S ⁻¹' E = E)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hc0 : c ≠ 0)
    [IsProbabilityMeasure (c • μ.restrict (π ⁻¹' E))]
    {f : X → ℂ} (hf : MemLp f 2 (c • μ.restrict (π ⁻¹' E)))
    (hcenter : (c • μ.restrict (π ⁻¹' E))[
      f | (inferInstance : MeasurableSpace Z).comap π] =ᵐ[c • μ.restrict (π ⁻¹' E)] 0) :
    OrthogonalToEigenfunctions (c • μ.restrict (π ⁻¹' E)) R f :=
  orthogonalToEigenfunctions_of_condExp_zero (c • μ.restrict (π ⁻¹' E)) π hπ R
    (measurePreserving_scaled_restrict_base μ π hπ R S hR hfactor E hE hEinv c)
    (squareInvariantDescent_scaled_restrict μ π hπ R S hfactor hdesc E hE hEinv c hc hc0)
    hf hcenter

end RelativeSquare

end LinearPointwiseFull.ConditionalComponents

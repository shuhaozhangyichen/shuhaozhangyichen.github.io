module

public import LinearPointwiseFull.PowerErgodicComponents
public import LinearPointwiseFull.RelativeMixingComponentConsequences
public import LinearPointwiseFull.BesselComponents
public import LinearPointwiseFull.JoiningDisintegration

/-! # Finite component construction and global conditional Bessel pasting -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace LinearPointwiseFull.RelativeMixingFiniteComponents

open ConditionalJoinings ConditionalBessel ConditionalComponents RelativeWeakMixingDescent
  RelativeInvariantDescent RelativeMixingComponentConsequences PowerErgodicComponents
  FiniteInvariantPartition JoiningDisintegration BesselComponents

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

theorem normalized_factor_restrict_probability
    (μ : Measure X) [IsFiniteMeasure μ] (π : X → Z) (hπ : Measurable π)
    (E : Set Z) (hE : MeasurableSet E) (hEn : (μ.map π) E ≠ 0) :
    IsProbabilityMeasure (((μ.map π) E)⁻¹ • μ.restrict (π ⁻¹' E)) := by
  rw [Measure.map_apply hπ hE] at hEn ⊢
  exact normalized_restrict_probability μ (π ⁻¹' E) hEn

theorem invariant_mem_integerIterate
    (R : X ≃ᵐ X) (E : Set X) (hEinv : R ⁻¹' E = E) (n : ℤ) (x : X) :
    integerIterate R n x ∈ E ↔ x ∈ E := by
  have hsymm : R.symm ⁻¹' E = E := by
    ext y
    have h : R (R.symm y) ∈ E ↔ R.symm y ∈ E := by
      change R.symm y ∈ R ⁻¹' E ↔ R.symm y ∈ E
      rw [hEinv]
    simpa using h.symm
  cases n with
  | ofNat n =>
      change x ∈ (R^[n]) ⁻¹' E ↔ x ∈ E
      rw [Function.IsFixedPt.preimage_iterate hEinv n]
  | negSucc n =>
      change x ∈ (R.symm^[n + 1]) ⁻¹' E ↔ x ∈ E
      rw [Function.IsFixedPt.preimage_iterate hsymm (n + 1)]

theorem factor_component_orbit_invariant
    (π : X → Z) (T : X ≃ᵐ X) (S : Z ≃ᵐ Z)
    (hfactor : Function.Semiconj π T S) (a : ℤ) (E : Set Z)
    (hEinv : integerMeasurableEquiv S a ⁻¹' E = E) (n : ℤ) (x : X) :
    π (integerIterate T (a * n) x) ∈ E ↔ π x ∈ E := by
  rw [factor_semiconj_integer π T S hfactor (a * n) x,
    ← integerIterate_power S a n]
  exact invariant_mem_integerIterate (integerMeasurableEquiv S a) E hEinv n (π x)

section StandardBorel

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

/-- The finite base partition gives genuine ergodic original and relative-square
components. The square's eigenfunction orthogonality follows from the original
conditional correlation decay, rather than an assumed square mixing field. -/
theorem exists_finite_relativeSquare_components
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S) (a : ℤ) (ha : a ≠ 0)
    (hmix : HasRelativeCorrelationDecay μ π T a) :
    ∃ C : Finset (Set Z), InvariantFamily (μ.map π) (integerMeasurableEquiv S a) C ∧
      C.card ≤ a.natAbs ∧
      (∀ᵐ z ∂μ.map π, ∃! i : (C : Set (Set Z)), z ∈ (i : Set Z)) ∧
      ∀ E ∈ C,
        let c := ((μ.map π) E)⁻¹
        let μE := c • μ.restrict (π ⁻¹' E)
        let γE := c • (relativeJoining μ μ π π).restrict
          ((fun xy : X × X => π xy.1) ⁻¹' E)
        IsProbabilityMeasure μE ∧ Ergodic (integerMeasurableEquiv T a) μE ∧
        IsProbabilityMeasure γE ∧
        Ergodic ((integerMeasurableEquiv T a).prodCongr (integerMeasurableEquiv T a)) γE ∧
        ∀ (g : X × X → ℂ) (hg : MemLp g 2 γE),
          γE[g | (inferInstance : MeasurableSpace Z).comap (fun xy : X × X => π xy.1)]
            =ᵐ[γE] 0 →
          OrthogonalToEigenfunctions γE
            ((integerMeasurableEquiv T a).prodCongr (integerMeasurableEquiv T a)) g := by
  have hS : Ergodic S (μ.map π) :=
    (show MeasurePreserving π μ (μ.map π) from ⟨hπ, rfl⟩).ergodic_of_ergodic_semiconj
      hT S.measurable hfactor
  obtain ⟨C, hC, hcard, hpart, hcomp⟩ := exists_finite_ergodic_components (μ.map π) S hS a ha
  refine ⟨C, hC, hcard, hpart, fun E hE => ?_⟩
  dsimp only
  let c := ((μ.map π) E)⁻¹
  have hc : c ≠ ∞ := ENNReal.inv_ne_top.mpr (hC.nonnull E hE)
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top (μ.map π) E)
  have hprob : IsProbabilityMeasure (c • μ.restrict (π ⁻¹' E)) :=
    normalized_factor_restrict_probability μ π hπ E (hC.measurable E hE) (hC.nonnull E hE)
  letI := hprob
  have hprobγ : IsProbabilityMeasure (c • (relativeJoining μ μ π π).restrict
      ((fun xy : X × X => π xy.1) ⁻¹' E)) := by
    have hh := normalized_factor_restrict_probability (relativeJoining μ μ π π)
      (fun xy : X × X => π xy.1) (hπ.comp measurable_fst) E (hC.measurable E hE)
        (by simpa only [relativeJoining_map_factor μ μ π π hπ] using hC.nonnull E hE)
    simpa only [relativeJoining_map_factor μ μ π π hπ] using hh
  letI := hprobγ
  refine ⟨hprob, ?_, hprobγ, ?_, ?_⟩
  · exact component_ergodic_of_relativeCorrelationDecay μ π hπ T S hT.toMeasurePreserving
      hfactor a hmix E (hC.measurable E hE) (hC.invariant E hE) c hc hc0 (hcomp E hE).2
  · exact relativeSquare_component_ergodic μ π hπ T S hT.toMeasurePreserving
      hfactor a hmix E (hC.measurable E hE) (hC.invariant E hE) c hc hc0 (hcomp E hE).2
  · intro g hg hcenter
    exact relativeSquare_component_orthogonalToEigenfunctions μ π hπ T S hT.toMeasurePreserving
      hfactor a hmix E (hC.measurable E hE) (hC.invariant E hE) c hc hc0 hg hcenter

/-- It is enough to prove the local Bessel conclusion on every actual ergodic
base component. The finite partition and the global pasting are constructed. -/
theorem besselClosure_of_ergodic_base_components
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hS : Ergodic S (μ.map π))
    (hfactor : Function.Semiconj π T S) (a : ℤ) (ha : a ≠ 0)
    {f : X → ℝ} (hf : MemLp f 2 μ)
    (hlocal : ∀ (E : Set Z) (hE : MeasurableSet E)
      (hEinv : integerMeasurableEquiv S a ⁻¹' E = E) (hEn : (μ.map π) E ≠ 0),
      letI : IsProbabilityMeasure (((μ.map π) E)⁻¹ • μ.restrict (π ⁻¹' E)) :=
        normalized_factor_restrict_probability μ π hπ E hE hEn
      Ergodic (integerMeasurableEquiv S a) (((μ.map π) E)⁻¹ • (μ.map π).restrict E) →
      ∀ hfe : MemLp f 2 (((μ.map π) E)⁻¹ • μ.restrict (π ⁻¹' E)),
        hfe.toLp f ∈ besselClosure (((μ.map π) E)⁻¹ • μ.restrict (π ⁻¹' E)) π T a) :
    hf.toLp f ∈ besselClosure μ π T a := by
  classical
  obtain ⟨C, hC, _, hpart, hcomp⟩ := exists_finite_ergodic_components (μ.map π) S hS a ha
  let ι := (C : Set (Set Z))
  letI : Fintype ι := Fintype.ofFinite ι
  let E : ι → Set Z := fun i => i.val
  let c : ι → ℝ≥0∞ := fun i => ((μ.map π) (E i))⁻¹
  have hc (i : ι) : c i ≠ ∞ := ENNReal.inv_ne_top.mpr (hC.nonnull i.val i.property)
  have hc0 (i : ι) : c i ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top (μ.map π) _)
  have hprob (i : ι) : IsProbabilityMeasure (c i • μ.restrict (π ⁻¹' E i)) :=
    normalized_factor_restrict_probability μ π hπ (E i)
      (hC.measurable i.val i.property) (hC.nonnull i.val i.property)
  letI : ∀ i : ι, IsProbabilityMeasure (c i • μ.restrict (π ⁻¹' E i)) := hprob
  have hfe (i : ι) : MemLp f 2 (c i • μ.restrict (π ⁻¹' E i)) :=
    (hf.restrict (π ⁻¹' E i)).smul_measure (hc i)
  apply besselClosure_of_finite_components μ π hπ T a E
    (fun i => hC.measurable i.val i.property) hpart
    (fun i n x => factor_component_orbit_invariant π T S hfactor a (E i)
      (hC.invariant i.val i.property) n x) c hc hc0 hf hfe
  intro i
  exact hlocal (E i) (hC.measurable i.val i.property) (hC.invariant i.val i.property)
    (hC.nonnull i.val i.property) (hcomp i.val i.property).2 (hfe i)

end StandardBorel

end LinearPointwiseFull.RelativeMixingFiniteComponents

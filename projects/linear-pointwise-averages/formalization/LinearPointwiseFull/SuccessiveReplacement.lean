module

public import LinearPointwiseFull.CopyJointData
public import LinearPointwiseFull.BoundedRankNormalization

/-!
# Finite successive conditional-expectation replacement

Each replacement is an actual conditional-kernel average on the complementary
coordinate factor. The real correlation becomes a strictly positive L² square.
The finite recursion retains centering, unit bounds, and all completed kernel
representations without an abstract upgrade assumption.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
open LinearPointwiseFull.ConditionalJoinings
open LinearPointwiseFull.ConditionalBesselTransfer
open LinearPointwiseFull.SelectedExtension
open LinearPointwiseFull.SharedObservation

namespace LinearPointwiseFull.CopyReplacement

variable {ι Ω X P Z : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace Z]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace P] [Nonempty P] [StandardBorelSpace Z] [Nonempty Z]
variable (ν : Measure Ω) [IsProbabilityMeasure ν]
  (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z)
  (d : JointData (ι := ι) (P := P) ν μ π)

/-- The genuine weighted product on the given finite joint law. -/
def fullTest (Φ : P → ℝ) (f : ι → X → ℝ) (ω : Ω) : ℝ :=
  Φ (d.parameter ω) * ∏ j, f j (d.coordinate j ω)

noncomputable def replacement (Φ : P → ℝ) (f : ι → X → ℝ) (i : ι) : X → ℝ :=
  kernelAverage (complementaryKernel ν μ π d i) (complementaryInput Φ f i)

noncomputable def replaceAt (Φ : P → ℝ) (f : ι → X → ℝ) (i : ι) : ι → X → ℝ :=
  Function.update f i (replacement ν μ π d Φ f i)

theorem fullTest_split (Φ : P → ℝ) (f : ι → X → ℝ) (i : ι) (ω : Ω) :
    fullTest ν μ π d Φ f ω = f i (d.coordinate i ω) *
      complementaryInput Φ f i (dropCoordinate ν μ π d i ω) := by
  unfold fullTest complementaryInput dropCoordinate
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => f j (d.coordinate j ω)) i]
  ring

theorem replacement_eq_factorAverage (Φ : P → ℝ) (hΦ : Measurable Φ)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) (i : ι) :
    replacement ν μ π d Φ f i = factorAverage ν (d.coordinate i)
      (complementaryInput Φ f i ∘ dropCoordinate ν μ π d i) :=
  kernelAverage_map_conditionalLaw ν _ _ (measurable_dropCoordinate ν μ π d i)
    _ (measurable_complementaryInput Φ hΦ f hf i)

theorem complementaryInput_replaceAt (Φ : P → ℝ) (f : ι → X → ℝ) (i : ι) :
    complementaryInput Φ (replaceAt ν μ π d Φ f i) i = complementaryInput Φ f i := by
  funext y
  unfold complementaryInput
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [replaceAt, Function.update_of_ne j.2]

theorem fullTest_replaceAt (Φ : P → ℝ) (f : ι → X → ℝ) (i : ι) :
    fullTest ν μ π d Φ (replaceAt ν μ π d Φ f i) = fun ω =>
      replacement ν μ π d Φ f i (d.coordinate i ω) *
        complementaryInput Φ f i (dropCoordinate ν μ π d i ω) := by
  funext ω
  rw [fullTest_split, complementaryInput_replaceAt]
  simp only [replaceAt, Function.update_self]

/-- Exact equality with a square, before any positivity conclusion. -/
theorem replacement_integral_eq_square
    (Φ : P → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ p, ‖Φ p‖ ≤ 1)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i x, ‖f i x‖ ≤ 1) (i : ι) :
    (∫ ω, fullTest ν μ π d Φ (replaceAt ν μ π d Φ f i) ω ∂ν) =
      ∫ x, (replacement ν μ π d Φ f i x) ^ 2 ∂μ := by
  let Q := complementaryInput Φ f i ∘ dropCoordinate ν μ π d i
  have hQ : Measurable Q := (measurable_complementaryInput Φ hΦ f hf i).comp
    (measurable_dropCoordinate ν μ π d i)
  have hQb : ∀ ω, ‖Q ω‖ ≤ 1 := fun ω => norm_complementaryInput_le_one Φ hΦb f hfb i _
  rw [fullTest_replaceAt, replacement_eq_factorAverage ν μ π d Φ hΦ f hf i]
  have h := integral_factorAverage_sq ν (d.coordinate i) (d.coordinate_measurable i)
    hQ.stronglyMeasurable hQb
  rw [d.marginal i] at h
  simpa only [Q, Function.comp_apply, mul_comm] using h

theorem replacement_integral_pos
    (Φ : P → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ p, ‖Φ p‖ ≤ 1)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i x, ‖f i x‖ ≤ 1)
    (hnonzero : (∫ ω, fullTest ν μ π d Φ f ω ∂ν) ≠ 0) (i : ι) :
    0 < ∫ ω, fullTest ν μ π d Φ (replaceAt ν μ π d Φ f i) ω ∂ν := by
  let Q := complementaryInput Φ f i ∘ dropCoordinate ν μ π d i
  have hQ : Measurable Q := (measurable_complementaryInput Φ hΦ f hf i).comp
    (measurable_dropCoordinate ν μ π d i)
  have hQb : ∀ ω, ‖Q ω‖ ≤ 1 := fun ω => norm_complementaryInput_le_one Φ hΦb f hfb i _
  have hc : (∫ ω, f i (d.coordinate i ω) * Q ω ∂ν) ≠ 0 := by
    simpa only [Q, Function.comp_apply, fullTest_split ν μ π d Φ f i] using hnonzero
  have h := integral_factorAverage_sq_pos ν (d.coordinate i) (d.coordinate_measurable i)
    hQ.stronglyMeasurable (hf i).stronglyMeasurable hQb (hfb i) hc
  rw [d.marginal i] at h
  rw [replacement_integral_eq_square ν μ π d Φ hΦ hΦb f hf hfb i,
    replacement_eq_factorAverage ν μ π d Φ hΦ f hf i]
  exact h

/-- The concrete invariants retained at every stage of the replacement. -/
structure GoodFamily (Φ : P → ℝ) (f : ι → X → ℝ) : Prop where
  measurable : ∀ i, Measurable (f i)
  bounded : ∀ i x, ‖f i x‖ ≤ 1
  centered : ∀ i, factorAverage μ π (f i) =ᵐ[μ.map π] 0
  nonzero : (∫ ω, fullTest ν μ π d Φ f ω ∂ν) ≠ 0

/-- An explicit kernel representation, with a genuinely centered input. -/
def KernelRepresentation (i : ι) (f : X → ℝ) : Prop :=
  ∃ G : ReducedSpace (P := P) (X := X) i → ℝ, Measurable G ∧
    (∀ y, ‖G y‖ ≤ 1) ∧
    factorAverage (reducedMass ν μ π d i) Prod.fst G
      =ᵐ[(reducedMass ν μ π d i).map Prod.fst] 0 ∧
    f = kernelAverage (complementaryKernel ν μ π d i) G

theorem replaceAt_good [Nontrivial ι] (hπ : Measurable π)
    (Φ : P → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ p, ‖Φ p‖ ≤ 1)
    (f : ι → X → ℝ) (hf : GoodFamily ν μ π d Φ f) (i : ι) :
    GoodFamily ν μ π d Φ (replaceAt ν μ π d Φ f i) := by
  have hG := measurable_complementaryInput Φ hΦ f hf.measurable i
  have hGb := norm_complementaryInput_le_one Φ hΦb f hf.bounded i
  have hq : Measurable (replacement ν μ π d Φ f i) :=
    (stronglyMeasurable_kernelAverage _ hG.stronglyMeasurable).measurable
  have hqb : ∀ x, ‖replacement ν μ π d Φ f i x‖ ≤ 1 :=
    norm_kernelAverage_le_one _ _ hGb
  have hqc : factorAverage μ π (replacement ν μ π d Φ f i) =ᵐ[μ.map π] 0 := by
    rw [replacement_eq_factorAverage ν μ π d Φ hΦ f hf.measurable i]
    exact factorAverage_centered_transfer ν μ (d.coordinate i) (d.coordinate_measurable i)
      (d.marginal i) d.parameter d.parameter_measurable π hπ (d.label i)
      (d.label_measurable i) (d.factor_ae i) _
      (hG.comp (measurable_dropCoordinate ν μ π d i)) (fun ω => hGb _)
      (complementaryInput_centered_full ν μ π d hπ Φ hΦ f hf.measurable hf.centered i)
  refine ⟨?_, ?_, ?_, (replacement_integral_pos ν μ π d Φ hΦ hΦb f
    hf.measurable hf.bounded hf.nonzero i).ne'⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simpa only [replaceAt, Function.update_self] using hq
    · simpa only [replaceAt, Function.update_of_ne hj] using hf.measurable j
  · intro j x
    by_cases hj : j = i
    · subst j
      simpa only [replaceAt, Function.update_self] using hqb x
    · simpa only [replaceAt, Function.update_of_ne hj] using hf.bounded j x
  · intro j
    by_cases hj : j = i
    · subst j
      simpa only [replaceAt, Function.update_self] using hqc
    · simpa only [replaceAt, Function.update_of_ne hj] using hf.centered j

theorem replaceAt_representation [Nontrivial ι] (hπ : Measurable π)
    (Φ : P → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ p, ‖Φ p‖ ≤ 1)
    (f : ι → X → ℝ) (hf : GoodFamily ν μ π d Φ f) (i : ι) :
    KernelRepresentation ν μ π d i (replaceAt ν μ π d Φ f i i) := by
  refine ⟨complementaryInput Φ f i, measurable_complementaryInput Φ hΦ f hf.measurable i,
    norm_complementaryInput_le_one Φ hΦb f hf.bounded i,
    complementaryInput_centered ν μ π d hπ Φ hΦ f hf.measurable hf.centered i, ?_⟩
  simp only [replaceAt, Function.update_self]
  rfl

noncomputable def replaceAlong (Φ : P → ℝ) : List ι → (ι → X → ℝ) → (ι → X → ℝ)
  | [], f => f
  | i :: l, f => replaceAlong Φ l (replaceAt ν μ π d Φ f i)

/-- Finite recursion: every visited coordinate is represented, and every
unvisited coordinate is exactly retained. No existence-only upgrade step occurs. -/
theorem replaceAlong_properties [Nontrivial ι] (hπ : Measurable π)
    (Φ : P → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ p, ‖Φ p‖ ≤ 1)
    (l : List ι) (f : ι → X → ℝ) (hf : GoodFamily ν μ π d Φ f) :
    GoodFamily ν μ π d Φ (replaceAlong ν μ π d Φ l f) ∧
    (∀ i ∈ l, KernelRepresentation ν μ π d i (replaceAlong ν μ π d Φ l f i)) ∧
    (∀ i ∉ l, replaceAlong ν μ π d Φ l f i = f i) := by
  induction l generalizing f with
  | nil =>
    exact ⟨hf, by simp, by simp [replaceAlong]⟩
  | cons i l ih =>
    have hnext := replaceAt_good ν μ π d hπ Φ hΦ hΦb f hf i
    obtain ⟨hgood, hrep, hkeep⟩ := ih (replaceAt ν μ π d Φ f i) hnext
    refine ⟨hgood, ?_, ?_⟩
    · intro j hj
      by_cases hjl : j ∈ l
      · exact hrep j hjl
      · have hji : j = i := (List.mem_cons.mp hj).resolve_right hjl
        subst j
        change KernelRepresentation ν μ π d i
          (replaceAlong ν μ π d Φ l (replaceAt ν μ π d Φ f i) i)
        rw [hkeep i hjl]
        exact replaceAt_representation ν μ π d hπ Φ hΦ hΦb f hf i
    · intro j hj
      have hji : j ≠ i := fun heq => hj (by simp [heq])
      have hjl : j ∉ l := fun hmem => hj (List.mem_cons_of_mem _ hmem)
      change replaceAlong ν μ π d Φ l (replaceAt ν μ π d Φ f i) j = f j
      rw [hkeep j hjl]
      exact Function.update_of_ne hji _ _

/-- The whole finite coordinate list is replaced, with genuine centered
unit-bounded kernel inputs and with a still nonzero real product integral. -/
theorem exists_successive_replacement [Nontrivial ι] (hπ : Measurable π)
    (Φ : P → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ p, ‖Φ p‖ ≤ 1)
    (f : ι → X → ℝ) (hf : GoodFamily ν μ π d Φ f) :
    ∃ f' : ι → X → ℝ, GoodFamily ν μ π d Φ f' ∧
      ∀ i, KernelRepresentation ν μ π d i (f' i) := by
  let l := (Finset.univ : Finset ι).toList
  obtain ⟨hgood, hrep, hkeep⟩ := replaceAlong_properties ν μ π d hπ Φ hΦ hΦb l f hf
  exact ⟨replaceAlong ν μ π d Φ l f, hgood,
    fun i => hrep i (by simp [l])⟩


/-- Actual normalization of the initial product test preserves centering and
nonvanishing. Its scalar factor is explicitly the product of positive inverses. -/
theorem normalize_initial_family
    (Φ : P → ℝ) (hΦ : Measurable Φ) (A : ℝ) (hA : 0 < A) (hΦb : ∀ p, ‖Φ p‖ ≤ A)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i))
    (B : ι → ℝ) (hB : ∀ i, 0 < B i) (hfb : ∀ i x, ‖f i x‖ ≤ B i)
    (hc : ∀ i, factorAverage μ π (f i) =ᵐ[μ.map π] 0)
    (hnonzero : (∫ ω, fullTest ν μ π d Φ f ω ∂ν) ≠ 0) :
    (∀ p, ‖Φ p / A‖ ≤ 1) ∧
      GoodFamily ν μ π d (fun p => Φ p / A) (fun i x => f i x / B i) := by
  refine ⟨fun p => RepeatedObservation.norm_normalized_le_one hA (hΦb p), ?_⟩
  refine ⟨fun i => (hf i).div_const (B i),
    fun i x => RepeatedObservation.norm_normalized_le_one (hB i) (hfb i x), ?_, ?_⟩
  · intro i
    filter_upwards [hc i] with z hz
    change (∫ x, f i x / B i ∂conditionalLaw μ π z) = 0
    rw [integral_div]
    change factorAverage μ π (f i) z / B i = 0
    simp only [Pi.zero_apply] at hz
    rw [hz, zero_div]
  · let c : ℝ := A⁻¹ * ∏ i, (B i)⁻¹
    have hcpos : 0 < c := mul_pos (inv_pos.mpr hA)
      (Finset.prod_pos (fun i _ => inv_pos.mpr (hB i)))
    have htest : fullTest ν μ π d (fun p => Φ p / A) (fun i x => f i x / B i) =
        fun ω => c * fullTest ν μ π d Φ f ω := by
      funext ω
      unfold fullTest
      simp only [div_eq_inv_mul, Finset.prod_mul_distrib]
      dsimp [c]
      ring
    rw [htest, integral_const_mul]
    exact mul_ne_zero hcpos.ne' hnonzero

/-- Arbitrarily bounded input tests are first normalized and then replaced by
explicit centered unit kernel inputs, with a nonzero final product integral. -/
theorem exists_successive_replacement_of_bounds [Nontrivial ι] (hπ : Measurable π)
    (Φ : P → ℝ) (hΦ : Measurable Φ) (A : ℝ) (hA : 0 < A) (hΦb : ∀ p, ‖Φ p‖ ≤ A)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i))
    (B : ι → ℝ) (hB : ∀ i, 0 < B i) (hfb : ∀ i x, ‖f i x‖ ≤ B i)
    (hc : ∀ i, factorAverage μ π (f i) =ᵐ[μ.map π] 0)
    (hnonzero : (∫ ω, fullTest ν μ π d Φ f ω ∂ν) ≠ 0) :
    ∃ f' : ι → X → ℝ,
      GoodFamily ν μ π d (fun p => Φ p / A) f' ∧
      (∀ p, ‖Φ p / A‖ ≤ 1) ∧ ∀ i, KernelRepresentation ν μ π d i (f' i) := by
  obtain ⟨hΦunit, hgood⟩ := normalize_initial_family ν μ π d Φ hΦ A hA hΦb f hf B hB hfb hc hnonzero
  obtain ⟨f', hf', hrep⟩ := exists_successive_replacement ν μ π d hπ (fun p => Φ p / A)
    (hΦ.div_const A) hΦunit (fun i x => f i x / B i) hgood
  exact ⟨f', hf', hΦunit, hrep⟩


/-- The replacement integral is the squared norm of the genuine L² output. -/
theorem replacement_integral_eq_L2_sq
    (Φ : P → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ p, ‖Φ p‖ ≤ 1)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i x, ‖f i x‖ ≤ 1) (i : ι) :
    ∃ hq : MemLp (replacement ν μ π d Φ f i) 2 μ,
      (∫ ω, fullTest ν μ π d Φ (replaceAt ν μ π d Φ f i) ω ∂ν) =
        ‖hq.toLp (replacement ν μ π d Φ f i)‖ ^ 2 := by
  have hq := RepeatedObservation.memLp_boundedKernelAverage μ (complementaryKernel ν μ π d i)
    (complementaryInput Φ f i) (measurable_complementaryInput Φ hΦ f hf i)
    (norm_complementaryInput_le_one Φ hΦb f hfb i)
  refine ⟨hq, ?_⟩
  rw [replacement_integral_eq_square ν μ π d Φ hΦ hΦb f hf hfb i]
  exact (RankBessel.norm_toLp_sq hq).symm

/-- A final family in exactly the input form used by the repeated-observation
rank theorem: explicit centered bounded functions on the complementary factors. -/
theorem exists_centered_kernel_inputs [Nontrivial ι] (hπ : Measurable π)
    (Φ : P → ℝ) (hΦ : Measurable Φ) (hΦb : ∀ p, ‖Φ p‖ ≤ 1)
    (f : ι → X → ℝ) (hf : GoodFamily ν μ π d Φ f) :
    ∃ G : (i : ι) → ReducedSpace (P := P) (X := X) i → ℝ,
      (∀ i, Measurable (G i)) ∧ (∀ i y, ‖G i y‖ ≤ 1) ∧
      (∀ i, factorAverage (reducedMass ν μ π d i) Prod.fst (G i)
        =ᵐ[(reducedMass ν μ π d i).map Prod.fst] 0) ∧
      GoodFamily ν μ π d Φ (fun i => kernelAverage (complementaryKernel ν μ π d i) (G i)) := by
  classical
  obtain ⟨f', hf', hrep⟩ := exists_successive_replacement ν μ π d hπ Φ hΦ hΦb f hf
  let G := fun i => (hrep i).choose
  have hG (i) := (hrep i).choose_spec
  refine ⟨G, fun i => (hG i).1, fun i => (hG i).2.1, fun i => (hG i).2.2.1, ?_⟩
  have hfeq : f' = fun i => kernelAverage (complementaryKernel ν μ π d i) (G i) :=
    funext (fun i => (hG i).2.2.2)
  rw [← hfeq]
  exact hf'

/-- The same explicit final input form, beginning with arbitrary positive
bounds. The parameter factor and coordinate factors are genuinely normalized. -/
theorem exists_centered_kernel_inputs_of_bounds [Nontrivial ι] (hπ : Measurable π)
    (Φ : P → ℝ) (hΦ : Measurable Φ) (A : ℝ) (hA : 0 < A) (hΦb : ∀ p, ‖Φ p‖ ≤ A)
    (f : ι → X → ℝ) (hf : ∀ i, Measurable (f i))
    (B : ι → ℝ) (hB : ∀ i, 0 < B i) (hfb : ∀ i x, ‖f i x‖ ≤ B i)
    (hc : ∀ i, factorAverage μ π (f i) =ᵐ[μ.map π] 0)
    (hnonzero : (∫ ω, fullTest ν μ π d Φ f ω ∂ν) ≠ 0) :
    ∃ G : (i : ι) → ReducedSpace (P := P) (X := X) i → ℝ,
      (∀ i, Measurable (G i)) ∧ (∀ i y, ‖G i y‖ ≤ 1) ∧
      (∀ i, factorAverage (reducedMass ν μ π d i) Prod.fst (G i)
        =ᵐ[(reducedMass ν μ π d i).map Prod.fst] 0) ∧
      GoodFamily ν μ π d (fun p => Φ p / A)
        (fun i => kernelAverage (complementaryKernel ν μ π d i) (G i)) := by
  obtain ⟨hΦunit, hgood⟩ := normalize_initial_family ν μ π d Φ hΦ A hA hΦb f hf B hB hfb hc hnonzero
  exact exists_centered_kernel_inputs ν μ π d hπ (fun p => Φ p / A)
    (hΦ.div_const A) hΦunit (fun i x => f i x / B i) hgood

end LinearPointwiseFull.CopyReplacement

module

public import LinearPointwiseFull.BoundedRepresentatives
public import LinearPointwiseFull.SignedPowers
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

/-!
# A standard Borel orbit-name factor

The countable family of all integer translates of a fixed finite tuple of
measurable complex functions is coded in `(Fin d × ℤ) → ℂ`. Its pushforward
measure and the two-sided shift form a standard Borel probability system.
Every signed multiple average pulls back exactly, at every point and length.

The last two theorems reduce the theorem on arbitrary probability spaces to
the theorem on these standard spaces. They do not assert convergence on the
standard factor without a proof of that convergence.
-/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace LinearPointwiseFull

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The observation space is a countable product of the complex plane. -/
abbrev OrbitSpace (d : ℕ) := (Fin d × ℤ) → ℂ

instance orbitSpace_standardBorel (d : ℕ) : StandardBorelSpace (OrbitSpace d) := by
  infer_instance

/-- Read the complete two-sided orbit of all the chosen functions. -/
noncomputable def orbitName (T : X ≃ᵐ X) {d : ℕ}
    (f : Fin d → X → ℂ) (x : X) : OrbitSpace d :=
  fun i => f i.1 (integerIterate T i.2 x)

/-- The shift and its inverse are measurable coordinate permutations. -/
def orbitShift (d : ℕ) : OrbitSpace d ≃ᵐ OrbitSpace d where
  toFun y i := y (i.1, i.2 + 1)
  invFun y i := y (i.1, i.2 - 1)
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp
  measurable_toFun := Measurable.of_eval fun i => measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun i => measurable_pi_apply _

/-- The pushforward probability measure; measurability of the coding map is
proved separately and used in all factor identities. -/
noncomputable def orbitMeasure (μ : Measure X) (T : X ≃ᵐ X) {d : ℕ}
    (f : Fin d → X → ℂ) : Measure (OrbitSpace d) :=
  μ.map (orbitName T f)

theorem orbitMeasure_isProbability [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    {d : ℕ} (f : Fin d → X → ℂ) : IsProbabilityMeasure (orbitMeasure μ T f) := by
  unfold orbitMeasure
  infer_instance

theorem measurable_orbitName (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {d : ℕ} (f : Fin d → X → ℂ) (hf : ∀ j, Measurable (f j)) :
    Measurable (orbitName T f) := by
  exact Measurable.of_eval fun i =>
    (hf i.1).comp (measurePreserving_integerIterate T hT i.2).measurable

theorem measurePreserving_orbitName (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {d : ℕ} (f : Fin d → X → ℂ) (hf : ∀ j, Measurable (f j)) :
    MeasurePreserving (orbitName T f) μ (orbitMeasure μ T f) :=
  ⟨measurable_orbitName T hT f hf, rfl⟩

theorem orbitName_semiconj (T : X ≃ᵐ X) {d : ℕ} (f : Fin d → X → ℂ) :
    Function.Semiconj (orbitName T f) T (orbitShift d) := by
  intro x
  funext i
  change f i.1 (integerIterate T i.2 (T x)) =
    f i.1 (integerIterate T (i.2 + 1) x)
  rw [integerIterate_add]
  rfl

/-- The two-sided shift preserves the actual pushforward measure. -/
theorem measurePreserving_orbitShift (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {d : ℕ} (f : Fin d → X → ℂ) (hf : ∀ j, Measurable (f j)) :
    MeasurePreserving (orbitShift d) (orbitMeasure μ T f) (orbitMeasure μ T f) := by
  have hπ := measurable_orbitName T hT f hf
  have hcomm : (orbitShift d : OrbitSpace d → OrbitSpace d) ∘ orbitName T f =
      orbitName T f ∘ (T : X → X) := by
    funext x
    exact (orbitName_semiconj T f x).symm
  refine ⟨(orbitShift d).measurable, ?_⟩
  change (μ.map (orbitName T f)).map (orbitShift d) = μ.map (orbitName T f)
  rw [Measure.map_map (orbitShift d).measurable hπ, hcomm,
    ← Measure.map_map hπ T.measurable, hT.map_eq]

section FactorPullback

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- An intertwining of invertible maps intertwines every signed iterate,
without requiring the factor map to be injective or surjective. -/
theorem integerIterate_semiconj (T : X ≃ᵐ X) (S : Y ≃ᵐ Y) (π : X → Y)
    (hπ : Function.Semiconj π T S) (k : ℤ) :
    Function.Semiconj π (integerIterate T k) (integerIterate S k) := by
  have hneg : Function.Semiconj π T.symm S.symm := by
    intro x
    have h := congrArg S.symm (hπ (T.symm x))
    simpa using h.symm
  cases k with
  | ofNat n => exact hπ.iterate_right n
  | negSucc n => exact hneg.iterate_right (n + 1)

theorem multipleAverage_pullback (T : X ≃ᵐ X) (S : Y ≃ᵐ Y) (π : X → Y)
    (hπ : Function.Semiconj π T S) {d : ℕ} (a : Fin d → ℤ)
    (g : Fin d → Y → ℂ) (N : ℕ) (x : X) :
    multipleAverage T a (fun j => g j ∘ π) N x =
      multipleAverage S a g N (π x) := by
  have hiter (k : ℤ) (z : X) :
      π (integerIterate T k z) = integerIterate S k (π z) :=
    integerIterate_semiconj T S π hπ k z
  unfold multipleAverage
  simp only [Function.comp_apply, hiter]

theorem convergesAE_pullback (T : X ≃ᵐ X) (S : Y ≃ᵐ Y) (π : X → Y)
    (hπ : Function.Semiconj π T S) (hmeasure : MeasurePreserving π μ ν)
    {d : ℕ} (a : Fin d → ℤ) (g : Fin d → Y → ℂ)
    (h : ConvergesAE ν S a g) : ConvergesAE μ T a (fun j => g j ∘ π) := by
  filter_upwards [hmeasure.quasiMeasurePreserving.ae h] with x hx
  obtain ⟨L, hL⟩ := hx
  exact ⟨L, by simpa only [multipleAverage_pullback T S π hπ a g] using hL⟩

end FactorPullback

theorem orbitName_integerIterate (T : X ≃ᵐ X) {d : ℕ}
    (f : Fin d → X → ℂ) (k : ℤ) (x : X) :
    orbitName T f (integerIterate T k x) =
      integerIterate (orbitShift d) k (orbitName T f x) :=
  integerIterate_semiconj T (orbitShift d) (orbitName T f) (orbitName_semiconj T f) k x

/-- The original inputs are the time-zero coordinate observations. -/
def orbitCoordinate {d : ℕ} (j : Fin d) (y : OrbitSpace d) : ℂ := y (j, 0)

theorem measurable_orbitCoordinate {d : ℕ} (j : Fin d) :
    Measurable (orbitCoordinate j) := measurable_pi_apply (j, 0)

@[simp] theorem orbitCoordinate_comp_orbitName (T : X ≃ᵐ X) {d : ℕ}
    (f : Fin d → X → ℂ) (j : Fin d) :
    orbitCoordinate j ∘ orbitName T f = f j := by
  funext x
  simp [Function.comp_apply, orbitCoordinate, orbitName]

theorem memLp_orbitCoordinate (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {d : ℕ} (f : Fin d → X → ℂ) (hmeas : ∀ j, Measurable (f j))
    (hf : ∀ j, MemLp (f j) ⊤ μ) (j : Fin d) :
    MemLp (orbitCoordinate j) ⊤ (orbitMeasure μ T f) := by
  apply (memLp_map_measure_iff (measurable_orbitCoordinate j).aestronglyMeasurable
    (measurable_orbitName T hT f hmeas).aemeasurable).mpr
  simpa only [orbitCoordinate_comp_orbitName] using hf j

theorem multipleAverage_orbitName (T : X ≃ᵐ X) {d : ℕ}
    (a : Fin d → ℤ) (f : Fin d → X → ℂ) (N : ℕ) (x : X) :
    multipleAverage T a f N x =
      multipleAverage (orbitShift d) a orbitCoordinate N (orbitName T f x) := by
  simpa only [orbitCoordinate_comp_orbitName] using
    multipleAverage_pullback T (orbitShift d) (orbitName T f)
      (orbitName_semiconj T f) a orbitCoordinate N x

theorem convergesAE_of_orbitFactor (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    {d : ℕ} (a : Fin d → ℤ) (f : Fin d → X → ℂ)
    (hf : ∀ j, Measurable (f j))
    (h : ConvergesAE (orbitMeasure μ T f) (orbitShift d) a orbitCoordinate) :
    ConvergesAE μ T a f := by
  simpa only [orbitCoordinate_comp_orbitName] using
    convergesAE_pullback T (orbitShift d) (orbitName T f) (orbitName_semiconj T f)
      (measurePreserving_orbitName T hT f hf) a orbitCoordinate h

/-- Proving the full theorem on the explicit countable observation spaces
is sufficient for every probability space, including nonstandard spaces. -/
theorem fullPointwiseStatement_of_orbitSpaces
    (horbit : ∀ d : ℕ, FullPointwiseStatement (OrbitSpace d)) :
    FullPointwiseStatement X := by
  intro μ hprob T hT d a f hf
  let : IsProbabilityMeasure μ := hprob
  apply convergesAE_of_bounded_measurable_inputs T hT a ?_ f hf
  intro g C hg hbound
  have hmem : ∀ j, MemLp (g j) ⊤ μ := fun j =>
    memLp_top_of_bound (hg j).aestronglyMeasurable (C : ℝ)
      (Filter.Eventually.of_forall (hbound j))
  let ν := orbitMeasure μ T g
  let : IsProbabilityMeasure ν := orbitMeasure_isProbability T g
  have hconv : ConvergesAE ν (orbitShift d) a orbitCoordinate :=
    horbit d ν inferInstance (orbitShift d) (measurePreserving_orbitShift T hT g hg)
      d a orbitCoordinate (memLp_orbitCoordinate T hT g hg hmem)
  exact convergesAE_of_orbitFactor T hT a g hg hconv

/-- The source system in the main target remains arbitrary. Only the system
to which its finite orbit-name data are pushed forward is standard Borel. -/
theorem fullPointwiseStatement_of_standardBorel
    (hstandard : ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y],
      FullPointwiseStatement Y) : FullPointwiseStatement X := by
  exact fullPointwiseStatement_of_orbitSpaces (fun d => hstandard (OrbitSpace d))

end LinearPointwiseFull

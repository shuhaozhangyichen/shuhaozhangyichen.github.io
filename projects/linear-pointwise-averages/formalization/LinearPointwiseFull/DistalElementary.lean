module

public import LinearPointwiseFull.DistalModel

@[expose] public section

/-!
# Elementary closure properties of the concrete distal model

The identity action is relatively compact over every sub-sigma-algebra.
Every integer power of a relatively distal action is relatively distal,
using the same tower and the actual signed Koopman representation.

These are direct proofs from `DistalModel`, including its algebraic
finite-module invariance condition. No classical structure input is used.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace LinearPointwiseFull.DistalElementary

open DistalModel ConditionalBessel SpectralModel

variable {X : Type*} [MeasurableSpace X]

theorem integerIterate_integerMeasurableEquiv (T : X ≃ᵐ X) (k n : ℤ) :
    integerIterate (integerMeasurableEquiv T k) n = integerIterate T (k * n) := by
  simp only [integerIterate_eq_zpow, integerMeasurableEquiv, ← zpow_mul]

theorem measurePreserving_integerMeasurableEquiv (μ : Measure X) (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (k : ℤ) :
    MeasurePreserving (integerMeasurableEquiv T k) μ μ := by
  simpa only [coe_integerMeasurableEquiv] using measurePreserving_integerIterate T hT k

theorem koopmanLp_integerMeasurableEquiv (μ : Measure X) (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (k n : ℤ) :
    koopmanLp μ (integerMeasurableEquiv T k)
      (measurePreserving_integerMeasurableEquiv μ T hT k) n =
      koopmanLp μ T hT (k * n) := by
  simp only [koopmanLp, integerIterate_integerMeasurableEquiv]

theorem integerIterate_refl (n : ℤ) :
    integerIterate (MeasurableEquiv.refl X) n = id := by
  rw [integerIterate_eq_zpow]
  change (⇑((1 : Equiv.Perm X) ^ n)) = id
  simp

theorem koopmanLp_refl (μ : Measure X) (n : ℤ) (f : Lp ℂ 2 μ) :
    koopmanLp μ (MeasurableEquiv.refl X) (MeasurePreserving.id μ) n f = f := by
  simp only [koopmanLp, integerIterate_refl]
  exact Lp.compMeasurePreserving_id_apply f

theorem moduleInvariant_refl (μ : Measure X) (M : Submodule ℂ (Lp ℂ 2 μ)) :
    ModuleInvariant μ (MeasurableEquiv.refl X) (MeasurePreserving.id μ) M := by
  intro n f hf
  simpa only [koopmanLp_refl] using hf

theorem mem_algebraicConditionalModule_singleton (μ : Measure X) (base : SubSigma X)
    (f : Lp ℂ 2 μ) :
    f ∈ algebraicConditionalModule μ base (fun _ : Fin 1 => f) := by
  apply Submodule.subset_span
  refine ⟨fun _ _ => 1, fun _ => aestronglyMeasurable_const, ?_, ?_⟩
  · intro i
    exact memLp_top_of_bound aestronglyMeasurable_const 1
      (Filter.Eventually.of_forall (fun x => by simp))
  · exact Filter.Eventually.of_forall (fun x => by simp)

theorem relativelyCompact_refl (μ : Measure X) (base upper : SubSigma X) :
    RelativelyCompact μ (MeasurableEquiv.refl X) (MeasurePreserving.id μ) base upper := by
  intro f hf ε hε
  refine ⟨1, fun _ => f, fun _ => hf, moduleInvariant_refl μ _, f, ?_, ?_⟩
  · exact (algebraicConditionalModule μ base (fun _ : Fin 1 => f)).le_topologicalClosure
      (mem_algebraicConditionalModule_singleton μ base f)
  · simpa using hε

/-- The full ambient sigma-algebra, packaged as a sub-sigma-algebra. -/
def ambientSigma : SubSigma X := ⟨inferInstance, le_rfl⟩

theorem lpMeas_ambientSigma (μ : Measure X) :
    lpMeas ℂ ℂ (ambientSigma (X := X)).sigma 2 μ = ⊤ := by
  apply top_unique
  intro f hf
  exact mem_lpMeas_self μ f

/-- A concrete tower with one compact step for the identity action. -/
noncomputable def identityTower (μ : Measure X) (base : SubSigma X) :
    DistalTower μ (MeasurableEquiv.refl X) (MeasurePreserving.id μ) base where
  height := 1
  countable_height := by
    have h : Set.Iic (1 : Ordinal.{0}) = {0, 1} := by
      ext a
      simp only [Set.mem_Iic, Order.le_one_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
    rw [h]
    exact (Set.countable_singleton 1).insert 0
  algebra a := if a = 0 then base else ambientSigma
  initial := by simp
  increasing := by
    intro a b hab hb
    by_cases hb0 : b = 0
    · have ha0 : a = 0 := le_antisymm (hb0 ▸ hab) (zero_le : (0 : Ordinal.{0}) ≤ a)
      simp [ha0, hb0]
    · simp only [hb0, ↓reduceIte]
      split_ifs with ha
      · exact base.le_ambient
      · exact le_rfl
  invariant := by
    intro a ha
    exact moduleInvariant_refl μ _
  successor := by
    intro a ha
    exact relativelyCompact_refl μ _ _
  limit := by
    intro a ha ha0 hlim
    have ha1 : a = 1 := (Order.le_one_iff.mp ha).resolve_left ha0
    have hbad := hlim 0 (ha1 ▸ (zero_lt_one : (0 : Ordinal.{0}) < 1))
    simp [ha1] at hbad
  exhaustion := by
    simpa using lpMeas_ambientSigma μ

theorem relativelyDistal_refl (μ : Measure X) (base : SubSigma X) :
    RelativelyDistal μ (MeasurableEquiv.refl X) (MeasurePreserving.id μ) base :=
  ⟨identityTower μ base⟩

theorem distal_refl (μ : Measure X) :
    Distal μ (MeasurableEquiv.refl X) (MeasurePreserving.id μ) :=
  relativelyDistal_refl μ SubSigma.trivial

theorem moduleInvariant_integerMeasurableEquiv (μ : Measure X) (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) {M : Submodule ℂ (Lp ℂ 2 μ)}
    (hM : ModuleInvariant μ T hT M) (k : ℤ) :
    ModuleInvariant μ (integerMeasurableEquiv T k)
      (measurePreserving_integerMeasurableEquiv μ T hT k) M := by
  intro n f hf
  rw [koopmanLp_integerMeasurableEquiv]
  exact hM (k * n) f hf

theorem relativelyCompact_integerMeasurableEquiv (μ : Measure X) (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) {base upper : SubSigma X}
    (h : RelativelyCompact μ T hT base upper) (k : ℤ) :
    RelativelyCompact μ (integerMeasurableEquiv T k)
      (measurePreserving_integerMeasurableEquiv μ T hT k) base upper := by
  intro f hf ε hε
  obtain ⟨d, g, hg, hInv, v, hv, hclose⟩ := h f hf ε hε
  exact ⟨d, g, hg, moduleInvariant_integerMeasurableEquiv μ T hT hInv k, v, hv, hclose⟩

/-- The same countable tower works for every signed integer power. -/
noncomputable def integerPowerTower (μ : Measure X) (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) {base : SubSigma X}
    (tower : DistalTower μ T hT base) (k : ℤ) :
    DistalTower μ (integerMeasurableEquiv T k)
      (measurePreserving_integerMeasurableEquiv μ T hT k) base where
  height := tower.height
  countable_height := tower.countable_height
  algebra := tower.algebra
  initial := tower.initial
  increasing := tower.increasing
  invariant a ha := moduleInvariant_integerMeasurableEquiv μ T hT (tower.invariant a ha) k
  successor a ha := relativelyCompact_integerMeasurableEquiv μ T hT (tower.successor a ha) k
  limit := tower.limit
  exhaustion := tower.exhaustion

theorem relativelyDistal_integerMeasurableEquiv (μ : Measure X) (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) {base : SubSigma X}
    (h : RelativelyDistal μ T hT base) (k : ℤ) :
    RelativelyDistal μ (integerMeasurableEquiv T k)
      (measurePreserving_integerMeasurableEquiv μ T hT k) base := by
  obtain ⟨tower⟩ := h
  exact ⟨integerPowerTower μ T hT tower k⟩

theorem distal_integerMeasurableEquiv (μ : Measure X) (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (h : Distal μ T hT) (k : ℤ) :
    Distal μ (integerMeasurableEquiv T k)
      (measurePreserving_integerMeasurableEquiv μ T hT k) :=
  relativelyDistal_integerMeasurableEquiv μ T hT h k

end LinearPointwiseFull.DistalElementary

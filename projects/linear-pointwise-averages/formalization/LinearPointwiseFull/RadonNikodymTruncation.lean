module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Tactic

/-! # Bounded-density truncation of an actual absolutely continuous measure

Every cutoff and convergence statement is derived from Mathlib's
Radon--Nikodym theorem and continuity of finite measures.  No spectral or
manuscript-specific external result is assumed here.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology symmDiff

namespace LinearPointwiseFull.RadonNikodymTruncation

variable {A : Type*} [MeasurableSpace A]

theorem exists_singular_ac_restriction (σ m : Measure A)
    [IsFiniteMeasure σ] [SigmaFinite m] :
    ∃ s : Set A, MeasurableSet s ∧
      (σ.restrict s).MutuallySingular m ∧ σ.restrict sᶜ ≪ m := by
  have hsing := Measure.mutuallySingular_singularPart σ m
  refine ⟨hsing.nullSetᶜ, hsing.measurableSet_nullSet.compl, ?_, ?_⟩
  · have hrestrict : σ.singularPart m = σ.restrict hsing.nullSetᶜ := by
      apply Measure.singularPart_eq_restrict
      · simpa only [compl_compl] using hsing.measure_nullSet
      · exact hsing.measure_compl_nullSet
    rw [← hrestrict]
    exact hsing
  · have hrestrict : σ.restrict hsing.nullSet = m.withDensity (σ.rnDeriv m) := by
      calc
        σ.restrict hsing.nullSet =
            (σ.singularPart m + m.withDensity (σ.rnDeriv m)).restrict hsing.nullSet :=
          congrArg (fun ν : Measure A => ν.restrict hsing.nullSet)
            (Measure.haveLebesgueDecomposition_add σ m)
        _ = m.withDensity (σ.rnDeriv m) := by
          rw [Measure.restrict_add, hsing.restrict_nullSet, zero_add,
            restrict_withDensity hsing.measurableSet_nullSet, hsing.restrict_nullSet']
    simpa only [compl_compl, hrestrict] using
      (withDensity_absolutelyContinuous m (σ.rnDeriv m))

noncomputable def densityCut (σ m : Measure A) (n : ℕ) : Set A :=
  {x | σ.rnDeriv m x ≤ (n + 1 : ℕ)}

theorem measurableSet_densityCut (σ m : Measure A) (n : ℕ) :
    MeasurableSet (densityCut σ m n) :=
  measurableSet_le (Measure.measurable_rnDeriv σ m) measurable_const

theorem densityCut_mono (σ m : Measure A) : Monotone (densityCut σ m) := by
  intro n k hnk x hx
  change σ.rnDeriv m x ≤ ((n + 1 : ℕ) : ℝ≥0∞) at hx
  change σ.rnDeriv m x ≤ ((k + 1 : ℕ) : ℝ≥0∞)
  exact hx.trans (by exact_mod_cast Nat.add_le_add_right hnk 1)

theorem densityCut_domination (σ m : Measure A)
    [IsFiniteMeasure σ] [SigmaFinite m] (hac : σ ≪ m) (n : ℕ) :
    σ.restrict (densityCut σ m n) ≤ ((n + 1 : ℕ) : ℝ≥0∞) • m := by
  have hwd := Measure.withDensity_rnDeriv_eq σ m hac
  calc
    σ.restrict (densityCut σ m n) =
        m.withDensity ((densityCut σ m n).indicator (σ.rnDeriv m)) := by
      rw [withDensity_indicator (measurableSet_densityCut σ m n),
        ← restrict_withDensity (measurableSet_densityCut σ m n), hwd]
    _ ≤ m.withDensity (fun _ => (n + 1 : ℕ)) := by
      apply withDensity_mono
      filter_upwards [] with x
      by_cases hx : x ∈ densityCut σ m n
      · rw [indicator_of_mem hx]
        exact hx
      · rw [indicator_of_notMem hx]
        positivity
    _ = ((n + 1 : ℕ) : ℝ≥0∞) • m := withDensity_const _

theorem densityCut_compl_tendsto_zero (σ m : Measure A)
    [IsFiniteMeasure σ] [SigmaFinite m] (hac : σ ≪ m) :
    Tendsto (fun n => σ (densityCut σ m n)ᶜ) atTop (𝓝 0) := by
  have hnull : σ (⋂ n, (densityCut σ m n)ᶜ) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hac.ae_le (Measure.rnDeriv_lt_top σ m)] with x hx
    intro hall
    obtain ⟨n, hn⟩ := exists_nat_gt (σ.rnDeriv m x).toReal
    have hle : σ.rnDeriv m x ≤ (n + 1 : ℕ) := by
      apply (ENNReal.toReal_le_toReal hx.ne (by simp)).mp
      have hn' : (σ.rnDeriv m x).toReal ≤ (n : ℝ) + 1 := by linarith
      rw [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]
      exact hn'
    exact (mem_iInter.mp hall n) hle
  have ht := tendsto_measure_iInter_atTop
    (μ := σ) (s := fun n => (densityCut σ m n)ᶜ)
    (fun n => (measurableSet_densityCut σ m n).compl.nullMeasurableSet)
    (fun n k hnk => compl_subset_compl.mpr (densityCut_mono σ m hnk))
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at ht
  exact ht

theorem restrict_densityCut_domination (σ m : Measure A)
    [IsFiniteMeasure σ] [SigmaFinite m]
    (s : Set A) (_hs : MeasurableSet s) (hac : σ.restrict s ≪ m) (n : ℕ) :
    σ.restrict (s ∩ densityCut (σ.restrict s) m n) ≤ ((n + 1 : ℕ) : ℝ≥0∞) • m := by
  rw [inter_comm, ← Measure.restrict_restrict (measurableSet_densityCut _ _ _)]
  exact densityCut_domination (σ.restrict s) m hac n

theorem indicator_densityCut_tendsto (σ m : Measure A)
    [IsFiniteMeasure σ] [SigmaFinite m]
    (s : Set A) (hs : MeasurableSet s) (hac : σ.restrict s ≪ m) :
    Tendsto (fun n => indicatorConstLp (μ := σ) (E := ℂ) 2
      (hs.inter (measurableSet_densityCut (σ.restrict s) m n)) (measure_ne_top _ _) 1)
      atTop (𝓝 (indicatorConstLp (μ := σ) (E := ℂ) 2 hs (measure_ne_top _ _) 1)) := by
  apply tendsto_indicatorConstLp_set (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have heq (n : ℕ) :
      σ ((s ∩ densityCut (σ.restrict s) m n) ∆ s) =
        (σ.restrict s) (densityCut (σ.restrict s) m n)ᶜ := by
    rw [Measure.restrict_apply (measurableSet_densityCut _ _ _).compl]
    congr 1
    ext x
    simp only [mem_symmDiff, mem_inter_iff, mem_compl_iff]
    tauto
  simp_rw [heq]
  exact densityCut_compl_tendsto_zero (σ.restrict s) m hac

end LinearPointwiseFull.RadonNikodymTruncation

module

public import LinearPointwiseFull.DistalElementary
public import LinearPointwiseFull.AdmissibleGeometry

@[expose] public section

/-! The integer multiples of an actual real flow are the signed powers
of its time map. Relative distality therefore passes to these time maps
by the tower construction in `DistalElementary`. -/

open MeasureTheory

namespace LinearPointwiseFull.DistalFlowPowers

open DistalModel DistalElementary AdmissibleGeometry ConditionalBessel

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem integerIterate_timeEquiv (S : ProbabilityFlow Y ν) (t : ℝ) (k : ℤ) (y : Y) :
    integerIterate (S.timeEquiv t) k y = S.action ((k : ℝ) * t) y := by
  cases k with
  | ofNat n =>
    simp only [integerIterate]
    rw [show (S.timeEquiv t : Y → Y) = S.action t from rfl]
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using S.iterate_action t n y
  | negSucc n =>
    change ((S.action (-t))^[n + 1]) y = S.action ((Int.negSucc n : ℝ) * t) y
    rw [S.iterate_action]
    congr 1
    push_cast
    ring

theorem integerMeasurableEquiv_timeEquiv (S : ProbabilityFlow Y ν) (t : ℝ) (k : ℤ) :
    integerMeasurableEquiv (S.timeEquiv t) k = S.timeEquiv ((k : ℝ) * t) := by
  ext y
  simpa only [coe_integerMeasurableEquiv, ProbabilityFlow.timeEquiv_apply] using
    integerIterate_timeEquiv S t k y

theorem relativelyDistal_integer_time (S : ProbabilityFlow Y ν) (t : ℝ)
    {base : SubSigma Y} (h : RelativelyDistal ν (S.timeEquiv t) (S.preserving t) base)
    (k : ℤ) :
    RelativelyDistal ν (S.timeEquiv ((k : ℝ) * t)) (S.preserving ((k : ℝ) * t)) base := by
  have hp := relativelyDistal_integerMeasurableEquiv ν (S.timeEquiv t) (S.preserving t) h k
  simpa only [integerMeasurableEquiv_timeEquiv] using hp

theorem distal_integer_time (S : ProbabilityFlow Y ν) (t : ℝ)
    (h : Distal ν (S.timeEquiv t) (S.preserving t)) (k : ℤ) :
    Distal ν (S.timeEquiv ((k : ℝ) * t)) (S.preserving ((k : ℝ) * t)) :=
  relativelyDistal_integer_time S t h k

end LinearPointwiseFull.DistalFlowPowers

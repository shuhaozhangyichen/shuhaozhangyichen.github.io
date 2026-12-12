module

public import LinearPointwiseFull.CenteredPointwise
public import LinearPointwiseFull.WeakMixingIdentification

@[expose] public section

/-!
# The two exact manuscript targets

These declarations have the original locked target types on an arbitrary
measurable probability space. The proved reductions handle the empty
family, repeated and zero slopes, complex essentially bounded inputs,
nonergodic measures, and nonstandard measurable spaces. The separate weak
mixing limit identification uses the registered published L2 theorem.

The complete transitive dependencies, including every registered external
published input, are checked by `checks/FullCertificate.lean`.
-/

namespace LinearPointwiseFull

variable {X : Type*} [MeasurableSpace X]

/-- Full all-integer-length pointwise convergence for the exact target. -/
theorem mainTheorem : FullPointwiseStatement X := by
  apply CenteredPointwiseReduction.fullPointwiseStatement_of_standard_centered
  intro Y _ _ _ ν _ R hR F d a hd ha ha0
  exact CenteredPointwise.centeredUnitZero ν R hR F hd a ha ha0

/-- The actual pointwise limit is the product of integrals in a weakly
mixing system with distinct nonzero signed slopes. -/
theorem weakMixingLimit : WeakMixingLimitStatement X :=
  WeakMixingIdentification.weakMixingLimit_of_fullPointwise mainTheorem

end LinearPointwiseFull

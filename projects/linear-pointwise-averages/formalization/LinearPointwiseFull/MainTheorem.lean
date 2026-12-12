module

public import LinearPointwiseFull.DistalCharacteristic
public import LinearPointwiseFull.PaperConclusion
public import LinearPointwiseFull.WeakMixingDistal

@[expose] public section

/-!
# The two bounded-input conclusions of Theorem 1.1

Both proofs pass through Theorem 1.2, with the same distal factor chosen
before the functions. For general convergence apply Donoso–Sun on the
factor. For weak mixing the conditional expectations are constant. The
separate norm-limit proof in WeakMixingIdentification is unnecessary here.
-/

namespace LinearPointwiseFull

open PaperConclusion

variable {X : Type*} [MeasurableSpace X]

/-- Convergence for arbitrary integer coefficients on any probability space. -/
theorem mainTheorem : FullPointwiseStatement X := by
  apply convergence_of_ergodic
  intro Y _ _ _ ν _ R hR d hd a ha ha0 f hf
  obtain ⟨F, hF⟩ := distalCharacteristicFactor ν R hR
  exact ergodic_convergence ν R hR F hd a ha ha0 f hf (hF d hd a ha ha0 f hf)

/-- Formula (1.2) via (1.3) and the triviality of the distal factor. -/
theorem weakMixingLimit : WeakMixingLimitStatement X := by
  apply weakMixing_of_standard
  intro Y _ _ _ ν _ R hR hw d hd a ha ha0 f hf
  obtain ⟨F, hF⟩ := distalCharacteristicFactor ν R hR
  exact product_limit ν R hR F a f (hF d hd a ha ha0 f hf)
    (fun j => weakMixing_distal_condExp ν R hR hw F (f j) (hf j))

end LinearPointwiseFull

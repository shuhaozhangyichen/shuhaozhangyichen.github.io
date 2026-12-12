import LinearPointwiseFull

/-!
This is deliberately outside the library's build roots. It is an acceptance
check, not a source of assumptions. It must fail while either proof is missing.
Do not replace either example with a new axiom or a weaker conditional theorem.
-/

universe u

example (X : Type u) [MeasurableSpace X] :
    LinearPointwiseFull.FullPointwiseStatement X :=
  LinearPointwiseFull.mainTheorem (X := X)

example (X : Type u) [MeasurableSpace X] :
    LinearPointwiseFull.WeakMixingLimitStatement X :=
  LinearPointwiseFull.weakMixingLimit (X := X)

#print axioms LinearPointwiseFull.mainTheorem
#print axioms LinearPointwiseFull.weakMixingLimit

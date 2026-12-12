module

public import LinearPointwiseFull.ParameterProductFactor
public import LinearPointwiseFull.RelativeJoiningFullConditioning
public import LinearPointwiseFull.DistalJoiningSemantics

@[expose] public section

/-!
# Lifting a true conditional product to the full distal parameter

The coordinate factor and the full parameter form their actual joining.
The exact classical absolute-distal disjointness principle identify that joining; uniqueness
of disintegration then lifts the old conditional law. Neither a full-parameter
product conclusion nor a relative-mixing assertion for a new system is assumed.
-/

open MeasureTheory ProbabilityTheory Filter

namespace LinearPointwiseFull.FullParameterConditionalLift

open ConditionalJoinings DistalModel DistalClassicalInterfaces
  RelativeJoiningFullConditioning ParameterProductFactor ConditionalBessel RelativeMixingPowers RelativeWeakMixingDescent

section DynamicJoining

variable {Ω E B C : Type*}
  [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]

/-- Apply relative disjointness to the joining actually supplied by the
source space, and recover the conditional law given its full parameter. -/
theorem conditionalLaw_map_of_distal_extension
    (hdisjoint : AbsoluteDistalDisjointnessPrinciple E B C)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Q : Ω → E) (P : Ω → B) (hQ : Measurable Q) (hP : Measurable P)
    (π : E → C) (ψ : B → C) (hπ : Measurable π) (hψ : Measurable ψ)
    (U : Ω ≃ᵐ Ω) (T : E ≃ᵐ E) (S : B ≃ᵐ B) (R : C ≃ᵐ C)
    (hU : MeasurePreserving U ν ν)
    (hQT : ∀ᵐ ω ∂ν, Q (U ω) = T (Q ω))
    (hPS : ∀ᵐ ω ∂ν, P (U ω) = S (P ω))
    (hπT : (π ∘ T) =ᵐ[ν.map Q] (R ∘ π))
    (hψS : (ψ ∘ S) =ᵐ[ν.map P] (R ∘ ψ))
    (hcommon : ∀ᵐ ω ∂ν, π (Q ω) = ψ (P ω))
    (hmix : RelativeWeaklyMixing (ν.map Q) π T)
    (hdistal : Distal (ν.map P) S (factor_measurePreserving ν P hP U S hU hPS)) :
    ∀ᵐ b ∂ν.map P,
      (conditionalLaw ν P b).map Q = conditionalLaw (ν.map Q) π (ψ b) := by
  letI : IsProbabilityMeasure (ν.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (ν.map P) :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).mpr inferInstance
  let F : Ω → E × B := fun ω => (Q ω, P ω)
  have hF : Measurable F := hQ.prodMk hP
  letI : IsProbabilityMeasure (ν.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hT := factor_measurePreserving ν Q hQ U T hU hQT
  have hS := factor_measurePreserving ν P hP U S hU hPS
  have hbase : (ν.map Q).map π = (ν.map P).map ψ := by
    rw [Measure.map_map hπ hQ, Measure.map_map hψ hP]
    exact Measure.map_congr hcommon
  have hFpres : MeasurePreserving (T.prodCongr S) (ν.map F) (ν.map F) := by
    apply factor_measurePreserving ν F hF U (T.prodCongr S) hU
    filter_upwards [hQT, hPS] with ω hω hpω
    exact Prod.ext hω hpω
  have hFcommon : ∀ᵐ z ∂ν.map F, π z.1 = ψ z.2 := by
    exact (ae_map_iff hF.aemeasurable
      (measurableSet_eq_fun (hπ.comp measurable_fst) (hψ.comp measurable_snd))).mpr hcommon
  have hjoint : ν.map F = relativeJoining (ν.map Q) (ν.map P) π ψ :=
    hdisjoint (ν.map Q) (ν.map P) T S R hT hS π ψ hπ hψ hbase hπT hψS
      hmix hdistal (ν.map F) inferInstance
      (Measure.fst_map_prodMk hQ hP) (Measure.snd_map_prodMk hQ hP) hFpres hFcommon
  exact conditionalLaw_map_of_joint_eq_relativeJoining ν (ν.map Q) (ν.map P)
    π ψ Q P hπ hψ hbase hQ hP hjoint

end DynamicJoining

section ConditionalProduct

variable {Ω J X Z B C : Type*} [Fintype J]
  [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]

/-- A true finite conditional product over a coarse parameter remains that
same product after conditioning on the full distal parameter. The relative
mixing of the actual coordinate system is proved from the original kernels. -/
theorem conditionalLaw_product_of_distal_extension
    (hdisjoint : AbsoluteDistalDisjointnessPrinciple (C × (J → X)) B C)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (Q : Ω → C) (P : Ω → B) (p : J → Ω → X)
    (hQ : Measurable Q) (hP : Measurable P) (hp : ∀ j, Measurable (p j))
    (ψ : B → C) (hψ : Measurable ψ)
    (hQP : ∀ᵐ ω ∂ν, Q ω = ψ (P ω))
    (b : J → C → Z)
    (hb : ∀ j, MeasurePreserving (b j) (ν.map Q) (μ.map π))
    (hbase : ∀ j, ∀ᵐ ω ∂ν, π (p j ω) = b j (Q ω))
    (hproduct : ∀ᵐ c ∂ν.map Q,
      (conditionalLaw ν Q c).map (fun ω j => p j ω) =
        Measure.pi (fun j => conditionalLaw μ π (b j c)))
    (U : Ω ≃ᵐ Ω) (hU : MeasurePreserving U ν ν)
    (R : C ≃ᵐ C) (S : B ≃ᵐ B) (T : X ≃ᵐ X) (k : J → ℤ)
    (hQR : ∀ᵐ ω ∂ν, Q (U ω) = R (Q ω))
    (hPS : ∀ᵐ ω ∂ν, P (U ω) = S (P ω))
    (hpT : ∀ j, ∀ᵐ ω ∂ν, p j (U ω) = integerIterate T (k j) (p j ω))
    (hmix : ∀ j, HasRelativeCorrelationDecay μ π T (k j))
    (hdistal : Distal (ν.map P) S (factor_measurePreserving ν P hP U S hU hPS)) :
    ∀ᵐ z ∂ν.map P,
      (conditionalLaw ν P z).map (fun ω j => p j ω) =
        Measure.pi (fun j => conditionalLaw μ π (b j (ψ z))) := by
  let F := factorMap Q p
  have hF := measurable_factorMap Q p hQ hp
  let A := factorAction R T k
  have hFA : ∀ᵐ ω ∂ν, F (U ω) = A (F ω) := by
    filter_upwards [hQR, ae_all_iff.mpr hpT] with ω hω hpω
    apply Prod.ext hω
    funext j
    exact (hpω j).trans (factorAction_coordinate R T k (F ω) j).symm
  have hψS : (ψ ∘ S) =ᵐ[ν.map P] (R ∘ ψ) := by
    apply (ae_map_iff hP.aemeasurable
      (measurableSet_eq_fun (hψ.comp S.measurable) (R.measurable.comp hψ))).mpr
    filter_upwards [hQP, hU.quasiMeasurePreserving.ae hQP, hQR, hPS]
      with ω hω hUω hRω hSω
    change ψ (S (P ω)) = R (ψ (P ω))
    rw [← hSω, ← hUω, hRω, hω]
  have hfull := conditionalLaw_map_of_distal_extension hdisjoint ν F P hF hP
    Prod.fst ψ measurable_fst hψ U A S R hU hFA hPS
    (ae_of_all _ (fun _ => rfl)) hψS hQP
    (relativeWeaklyMixing_actual_factor ν μ π hπ Q p hQ hp b hb hbase hproduct
      U hU R T k hQR hpT hmix) hdistal
  have hmap : (ν.map P).map ψ = ν.map Q := by
    rw [Measure.map_map hψ hP]
    apply Measure.map_congr
    filter_upwards [hQP] with ω hω
    exact hω.symm
  have hlaw := factor_conditional_product ν μ π Q p hQ hp b hproduct
  rw [factorMap_fst ν Q p hQ hp] at hlaw
  have hlawP : ∀ᵐ z ∂ν.map P,
      (conditionalLaw (ν.map F) Prod.fst (ψ z)).map Prod.snd =
        Measure.pi (fun j => conditionalLaw μ π (b j (ψ z))) :=
    (show MeasurePreserving ψ (ν.map P) (ν.map Q) from ⟨hψ, hmap⟩).quasiMeasurePreserving.ae hlaw
  filter_upwards [hfull, hlawP] with z hfullz hlawz
  calc
    (conditionalLaw ν P z).map (fun ω j => p j ω) =
        ((conditionalLaw ν P z).map F).map Prod.snd :=
      (Measure.map_map measurable_snd hF).symm
    _ = (conditionalLaw (ν.map F) Prod.fst (ψ z)).map Prod.snd := by rw [hfullz]
    _ = Measure.pi (fun j => conditionalLaw μ π (b j (ψ z))) := hlawz

end ConditionalProduct

end LinearPointwiseFull.FullParameterConditionalLift

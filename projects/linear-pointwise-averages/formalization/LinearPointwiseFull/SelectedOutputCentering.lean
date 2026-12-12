module

public import LinearPointwiseFull.SelectedFlowConvergence
public import LinearPointwiseFull.ParameterProductTests
public import LinearPointwiseFull.SelectedExtensionFlow

@[expose] public section

/-!
# Conditional vanishing of selected output observation products

The continuous selected-integral theorem is tested against every product of
parameter-slot functions. The generating-rectangle argument then gives zero
conditional average over the whole parameter array, with no unproved upgrade
from slot-product convergence to arbitrary jointly measurable convergence.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace LinearPointwiseFull.SelectedOutputCentering

open AdmissibleGeometry SelectedFlowConvergence SelectedMeasures SelectedMarginals
  SelectedBoundary FlowAverages RepeatedObservation SelectedExtension
  ConditionalBesselTransfer SharedObservation ParameterProductTests

variable {X Z Y B ι I J K C : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [Fintype C]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

/-- The actual selected law has zero conditional expectation for a product
whose factors on one original output are the constructed kernel observations.
Other original outputs and repeated time slots are retained without change. -/
theorem factorAverage_selectedLaw_outputProduct_eq_zero
    (G : Geometry μ π T Y B ι) (hπ : Measurable π) (laws : OriginalLaws μ π T G)
    (i : ι) (a : I → ℤ) (sa : J → I) (sb : K → I)
    (δ : K → ι) (hδ : ∀ k, δ k ≠ i)
    (g : K → X → ℝ) (hg : ∀ k, Measurable (g k)) (hgb : ∀ k x, ‖g k x‖ ≤ 1)
    (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T S)
    (sys : J → ObservationSystem μ π T)
    (hslope : ∀ j, (sys j).slope = G.integerSpeed (some i) * a (sa j))
    (hinj : Function.Injective (fun j => (sys j).slope))
    (input : ∀ j, (sys j).Y → ℝ) (hinput : ∀ j, Measurable (input j))
    (hinputb : ∀ j y, ‖input j y‖ ≤ 1)
    (hcenter : ∃ j, factorAverage (sys j).mass (sys j).factor (input j)
      =ᵐ[(sys j).mass.map (sys j).factor] 0)
    (c : C → ℝ) (hc : ∀ j, 1 ≤ c j)
    (E : ℕ → C × ℕ → Set X) (hE : ∀ l e, MeasurableSet (E l e))
    (hdisj : ∀ l, Pairwise (fun e e' => Disjoint (E l e) (E l e')))
    (hcover : ∀ l, ⋃ e, E l e = Set.univ)
    (len : ℕ → X → ℝ≥0) (hlenm : ∀ l, Measurable (len l))
    (hlen : ∀ l e x, x ∈ E l e → (len l x : ℝ) = c e.1 * (2 : ℝ) ^ (e.2 + l))
    (seq : ℕ → ℕ) (hseq : Tendsto seq atTop atTop)
    (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume G.mass
        (lengthWeight (fun y => len (seq n) (G.spatial none y)))
        (flowSample G.flow.action (fun j => (a j : ℝ)))) ρ) :
    factorAverage ρ (SelectedExtensionFlow.parameterArray G.parameter)
      (fun y =>
        (∏ j, kernelAverage (sys j).kernel (input j) (G.spatial (some i) (y (sa j)))) *
        (∏ k, g k (G.spatial (some (δ k)) (y (sb k)))))
      =ᵐ[ρ.map (SelectedExtensionFlow.parameterArray G.parameter)] 0 := by
  let f : J → X → ℝ := fun j => kernelAverage (sys j).kernel (input j)
  have hfm (j : J) : Measurable (f j) :=
    (hinput j).stronglyMeasurable.integral_kernel.measurable
  have hfb (j : J) (x : X) : ‖f j x‖ ≤ 1 :=
    norm_kernelAverage_le_one (sys j).kernel (input j) (hinputb j) x
  let H : (I → Y) → ℝ := fun y =>
    (∏ j, f j (G.spatial (some i) (y (sa j)))) *
      (∏ k, g k (G.spatial (some (δ k)) (y (sb k))))
  have hH : Measurable H :=
    (Finset.measurable_prod _ (fun j _ =>
      (hfm j).comp ((G.spatial_measurable (some i)).comp (measurable_pi_apply _)))).mul
    (Finset.measurable_prod _ (fun k _ =>
      (hg k).comp ((G.spatial_measurable (some (δ k))).comp (measurable_pi_apply _))))
  have hHb (y : I → Y) : ‖H y‖ ≤ 1 := by
    apply norm_mul_le_one
    · exact (Finset.norm_prod_le _ _).trans
        (Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hfb j _))
    · exact (Finset.norm_prod_le _ _).trans
        (Finset.prod_le_one₀ (fun k _ => norm_nonneg _) (fun k _ => hgb k _))
  apply factorAverage_eq_zero_of_parameter_products ρ
    (SelectedExtensionFlow.parameterArray G.parameter)
    (SelectedExtensionFlow.measurable_parameterArray G.parameter G.parameter_measurable)
    H hH hHb
  intro ψ hψ hψb
  have hz := integral_selectedLaw_outputProduct_eq_zero G hπ laws i a sa sb id δ hδ
    g ψ hg hgb hψ hψb S hT hfactor sys hslope hinj input hinput hinputb hcenter
    c hc E hE hdisj hcover len hlenm hlen seq hseq ρ hslot
  simpa only [SelectedLaw.slotProduct, SelectedExtensionFlow.parameterArray,
    H, f, id_eq, mul_assoc] using hz

end LinearPointwiseFull.SelectedOutputCentering

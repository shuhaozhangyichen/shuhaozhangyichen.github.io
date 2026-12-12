module

public import LinearPointwiseFull.SelectedFlowBlocks
public import LinearPointwiseFull.SelectedBlockIntegration
public import LinearPointwiseFull.SelectedTensor

@[expose] public section

/-!
# Vanishing of the actual continuous selected output integrals

The finite-offset observation estimate is integrated in the phase variable,
and the complete-block error is controlled by the actual selected length.
The selectors depend only on the initial spatial coordinate. No convergence
or independence assumption is imposed on the selected output distribution.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace LinearPointwiseFull.SelectedFlowConvergence

open AdmissibleGeometry FlowProductFactorization SelectedFlowBlocks
  SelectedBlockIntegration SelectedBlocks SelectedSampling
  SelectedMeasures SelectedMarginals SelectedBoundary FlowAverages
  RepeatedObservation SelectedExtension ConditionalBesselTransfer SharedObservation

variable {X Z Y B ι J K L C : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype K] [Fintype L] [Fintype C]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

omit [DecidableEq ι] [DecidableEq J] [IsProbabilityMeasure μ] in
theorem phaseIntegral_blockProduct (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (b : K → ℤ) (δ : K → ι) (ap : L → ℤ)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (m : ℕ) (y : Y) :
    phaseIntegral (G.timeStep : ℝ)
        (fun sy => blockProduct G i a b δ ap f g ψ m sy.1 sy.2) y =
      blockAverage (fun t => flowProduct G i a b δ ap f g ψ t y)
        (G.timeStep : ℝ) m := by
  unfold phaseIntegral blockProduct blockAverage
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  apply congrArg (fun r : ℝ => (m : ℝ)⁻¹ * r)
  simpa only [mul_comm (G.timeStep : ℝ)] using
    (Fin.sum_univ_eq_sum_range
      (fun n : ℕ => flowProduct G i a b δ ap f g ψ ((n : ℝ) * G.timeStep + s) y) m)

section ObservationProducts

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]

/-- The actual continuous selected tensor integral tends to zero. All
spatial dependence, phase offsets, finite grid events, and the normalization
change at the last incomplete block are included in this conclusion. -/
theorem integral_selectedFlowProduct_tendsto_zero
    (G : Geometry μ π T Y B ι) (hπ : Measurable π) (laws : OriginalLaws μ π T G)
    (i : ι) (a : J → ℤ) (b : K → ℤ) (δ : K → ι) (hδ : ∀ k, δ k ≠ i)
    (ap : L → ℤ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (hg : ∀ k, Measurable (g k)) (hgb : ∀ k x, ‖g k x‖ ≤ 1)
    (hψ : ∀ l, Measurable (ψ l)) (hψb : ∀ l z, ‖ψ l z‖ ≤ 1)
    (S : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ) (hfactor : Function.Semiconj π T S)
    (sys : J → ObservationSystem μ π T)
    (hslope : ∀ j, (sys j).slope = G.integerSpeed (some i) * a j)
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
    (hlen : ∀ l e x, x ∈ E l e → (len l x : ℝ) = c e.1 * (2 : ℝ) ^ (e.2 + l)) :
    Tendsto (fun l => ∫ y,
      weightedTimeAverage volume (lengthWeight (fun y => len l (G.spatial none y))) id
        (fun ty => flowProduct G i a b δ ap
          (fun j => kernelAverage (sys j).kernel (input j)) g ψ ty.1 ty.2) y ∂G.mass)
      atTop (𝓝 0) := by
  let f : J → X → ℝ := fun j => kernelAverage (sys j).kernel (input j)
  have hfm (j : J) : Measurable (f j) :=
    (hinput j).stronglyMeasurable.integral_kernel.measurable
  have hfb (j : J) (x : X) : ‖f j x‖ ≤ 1 :=
    norm_kernelAverage_le_one (sys j).kernel (input j) (hinputb j) x
  let blockLen : ℕ → X → ℕ := fun l x => ⌊(len l x : ℝ) / (G.timeStep : ℝ)⌋₊
  have hbm (l : ℕ) : Measurable (blockLen l) :=
    ((hlenm l).coe_nnreal_real.div_const (G.timeStep : ℝ)).nat_floor
  have hbl (l : ℕ) (e : C × ℕ) (x : X) (hx : x ∈ E l e) :
      blockLen l x = dyadicBlockLength (c e.1) (G.timeStep : ℝ) (e.2 + l) := by
    unfold blockLen dyadicBlockLength
    rw [hlen l e x hx]
  have hlower (l : ℕ) (x : X) : (2 : ℝ) ^ l ≤ len l x := by
    have hx : x ∈ ⋃ e, E l e := by rw [hcover]; exact Set.mem_univ x
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
    rw [hlen l e x he]
    calc
      (2 : ℝ) ^ l ≤ (2 : ℝ) ^ (e.2 + l) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_left l e.2)
      _ ≤ c e.1 * (2 : ℝ) ^ (e.2 + l) :=
        le_mul_of_one_le_left (by positivity) (hc e.1)
  have hh : (0 : ℝ) < G.timeStep := by exact_mod_cast G.timeStep_positive
  apply tendsto_selectedAverage_zero_of_blocks G.mass
    (fun ty => flowProduct G i a b δ ap f g ψ ty.1 ty.2)
    (jointly_measurable_flowProduct G i a b δ ap f g ψ hfm hg hψ)
    (fun ty => norm_flowProduct_le_one G i a b δ ap f g ψ hfb hgb hψb ty.1 ty.2)
    (G.timeStep : ℝ) hh
    (fun l y => len l (G.spatial none y))
    (fun l => (hlenm l).comp (G.spatial_measurable none))
    (fun l => (2 : ℝ) ^ l) (fun l => by positivity)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    (fun l y => hlower l (G.spatial none y))
    (fun l sy => lengthBlockProduct G i a b δ ap f g ψ (blockLen l) sy.1 sy.2)
    (fun l => jointly_measurable_lengthBlockProduct G i a b δ ap f g ψ hfm hg hψ
      (blockLen l) (hbm l))
    (fun l sy => norm_lengthBlockProduct_le_one G i a b δ ap f g ψ hfb hgb hψb
      (blockLen l) sy.1 sy.2)
  · intro l y
    change phaseIntegral (G.timeStep : ℝ)
      (fun sy => blockProduct G i a b δ ap f g ψ (blockLen l (G.spatial none sy.2))
        sy.1 sy.2) y = _
    unfold phaseIntegral
    exact phaseIntegral_blockProduct G i a b δ ap f g ψ
      (blockLen l (G.spatial none y)) y
  · intro s hs
    exact integral_lengthBlockProduct_tendsto_zero G hπ laws i a b δ hδ ap g ψ
      hg hgb hψ hψb S hT hfactor sys hslope hinj input hinput hinputb hcenter
      c hc E hE hdisj hcover blockLen hbm hbl s hs

end ObservationProducts

section SlotGrouping

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Combine all factors that occur at the same time slot. Several different
output coordinates may occupy the same slot. -/
def groupedTest (slot : J → I) (f : J → Y → ℝ) (i : I) (y : Y) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j => slot j = i), f j y

omit [DecidableEq J] [Fintype I] in
theorem measurable_groupedTest (slot : J → I) (f : J → Y → ℝ)
    (hf : ∀ j, Measurable (f j)) (i : I) : Measurable (groupedTest slot f i) :=
  Finset.measurable_prod _ (fun j _ => hf j)

omit [MeasurableSpace Y] [DecidableEq J] [Fintype I] in
theorem norm_groupedTest_le_one (slot : J → I) (f : J → Y → ℝ)
    (hf : ∀ j y, ‖f j y‖ ≤ 1) (i : I) (y : Y) : ‖groupedTest slot f i y‖ ≤ 1 := by
  unfold groupedTest
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hf j y)

omit [MeasurableSpace Y] [DecidableEq J] in
theorem slotProduct_groupedTest (slot : J → I) (f : J → Y → ℝ) (y : I → Y) :
    SelectedLaw.slotProduct (groupedTest slot f) y = ∏ j, f j (y (slot j)) := by
  classical
  change (∏ i, ∏ j ∈ Finset.univ.filter (fun j => slot j = i), f j (y i)) = _
  calc
    _ = ∏ i, ∏ j ∈ Finset.univ.filter (fun j => slot j = i), f j (y (slot j)) := by
      apply Finset.prod_congr rfl
      intro i hi
      apply Finset.prod_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    _ = _ := Finset.prod_fiberwise Finset.univ slot (fun j => f j (y (slot j)))

/-- The complete selected-output tensor, expressed as one bounded function
per original time slot, so the actual selected-law convergence applies. -/
def outputSlotTest (G : Geometry μ π T Y B ι) (i : ι)
    (sa : J → I) (sb : K → I) (sp : L → I) (δ : K → ι)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ) (s : I) (y : Y) : ℝ :=
  groupedTest sp (fun l y => ψ l (G.parameter y)) s y *
    groupedTest sa (fun j y => f j (G.spatial (some i) y)) s y *
    groupedTest sb (fun k y => g k (G.spatial (some (δ k)) y)) s y

omit [DecidableEq ι] [DecidableEq J] [Fintype I] in
theorem measurable_outputSlotTest (G : Geometry μ π T Y B ι) (i : ι)
    (sa : J → I) (sb : K → I) (sp : L → I) (δ : K → ι)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (hf : ∀ j, Measurable (f j)) (hg : ∀ k, Measurable (g k))
    (hψ : ∀ l, Measurable (ψ l)) (s : I) :
    Measurable (outputSlotTest G i sa sb sp δ f g ψ s) := by
  exact ((measurable_groupedTest sp _
    (fun l => (hψ l).comp G.parameter_measurable) s).mul
      (measurable_groupedTest sa _
        (fun j => (hf j).comp (G.spatial_measurable (some i))) s)).mul
    (measurable_groupedTest sb _
      (fun k => (hg k).comp (G.spatial_measurable (some (δ k)))) s)

omit [DecidableEq ι] [DecidableEq J] [IsProbabilityMeasure μ] [Fintype I] in
theorem norm_outputSlotTest_le_one (G : Geometry μ π T Y B ι) (i : ι)
    (sa : J → I) (sb : K → I) (sp : L → I) (δ : K → ι)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (hf : ∀ j x, ‖f j x‖ ≤ 1) (hg : ∀ k x, ‖g k x‖ ≤ 1)
    (hψ : ∀ l z, ‖ψ l z‖ ≤ 1) (s : I) (y : Y) :
    ‖outputSlotTest G i sa sb sp δ f g ψ s y‖ ≤ 1 := by
  exact norm_mul_le_one
    (norm_mul_le_one (norm_groupedTest_le_one sp _ (fun l y => hψ l _) s y)
      (norm_groupedTest_le_one sa _ (fun j y => hf j _) s y))
    (norm_groupedTest_le_one sb _ (fun k y => hg k _) s y)

omit [DecidableEq ι] [DecidableEq J] [IsProbabilityMeasure μ] in
theorem slotProduct_outputSlotTest (G : Geometry μ π T Y B ι) (i : ι)
    (sa : J → I) (sb : K → I) (sp : L → I) (δ : K → ι)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ) (y : I → Y) :
    SelectedLaw.slotProduct (outputSlotTest G i sa sb sp δ f g ψ) y =
      (∏ l, ψ l (G.parameter (y (sp l)))) *
        (∏ j, f j (G.spatial (some i) (y (sa j)))) *
        (∏ k, g k (G.spatial (some (δ k)) (y (sb k)))) := by
  unfold SelectedLaw.slotProduct outputSlotTest
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  change SelectedLaw.slotProduct (groupedTest sp _) y *
    SelectedLaw.slotProduct (groupedTest sa _) y *
    SelectedLaw.slotProduct (groupedTest sb _) y = _
  simp only [slotProduct_groupedTest]

omit [DecidableEq ι] [DecidableEq J] [IsProbabilityMeasure μ] in
theorem outputSlotTest_flowSample (G : Geometry μ π T Y B ι) (i : ι)
    (a : I → ℤ) (sa : J → I) (sb : K → I) (sp : L → I) (δ : K → ι)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ) (t : ℝ) (y : Y) :
    SelectedLaw.slotProduct (outputSlotTest G i sa sb sp δ f g ψ)
        (flowSample G.flow.action (fun s => (a s : ℝ)) (t, y)) =
      flowProduct G i (a ∘ sa) (a ∘ sb) δ (a ∘ sp) f g ψ t y := by
  rw [slotProduct_outputSlotTest]
  rfl

end SlotGrouping

section SelectedLaw

variable {I : Type*} [Fintype I] [DecidableEq I]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]

/-- The zero limit transfers to the genuine selected law using only its
single common subsequence of bounded slot-product tests. In particular no
convergence for arbitrary jointly measurable tests is assumed. -/
theorem integral_selectedLaw_outputProduct_eq_zero
    (G : Geometry μ π T Y B ι) (hπ : Measurable π) (laws : OriginalLaws μ π T G)
    (i : ι) (a : I → ℤ) (sa : J → I) (sb : K → I) (sp : L → I)
    (δ : K → ι) (hδ : ∀ k, δ k ≠ i)
    (g : K → X → ℝ) (ψ : L → B → ℝ)
    (hg : ∀ k, Measurable (g k)) (hgb : ∀ k x, ‖g k x‖ ≤ 1)
    (hψ : ∀ l, Measurable (ψ l)) (hψb : ∀ l z, ‖ψ l z‖ ≤ 1)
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
    (ρ : Measure (I → Y))
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume G.mass
        (lengthWeight (fun y => len (seq n) (G.spatial none y)))
        (flowSample G.flow.action (fun j => (a j : ℝ)))) ρ) :
    (∫ y, (∏ l, ψ l (G.parameter (y (sp l)))) *
      (∏ j, kernelAverage (sys j).kernel (input j) (G.spatial (some i) (y (sa j)))) *
      (∏ k, g k (G.spatial (some (δ k)) (y (sb k)))) ∂ρ) = 0 := by
  let f : J → X → ℝ := fun j => kernelAverage (sys j).kernel (input j)
  have hfm (j : J) : Measurable (f j) :=
    (hinput j).stronglyMeasurable.integral_kernel.measurable
  have hfb (j : J) (x : X) : ‖f j x‖ ≤ 1 :=
    norm_kernelAverage_le_one (sys j).kernel (input j) (hinputb j) x
  let F := outputSlotTest G i sa sb sp δ f g ψ
  have hFm := measurable_outputSlotTest G i sa sb sp δ f g ψ hfm hg hψ
  have hFb := norm_outputSlotTest_le_one G i sa sb sp δ f g ψ hfb hgb hψb
  have hLp (n : ℕ) (y : Y) : len n (G.spatial none y) ≠ 0 := by
    have hym : G.spatial none y ∈ ⋃ e, E n e := by
      rw [hcover]
      exact Set.mem_univ _
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hym
    have hpos : (0 : ℝ) < len n (G.spatial none y) := by
      rw [hlen n e _ he]
      exact mul_pos (zero_lt_one.trans_le (hc e.1)) (by positivity)
    exact_mod_cast ne_of_gt hpos
  have hzero := integral_selectedFlowProduct_tendsto_zero G hπ laws i
    (a ∘ sa) (a ∘ sb) δ hδ (a ∘ sp) g ψ hg hgb hψ hψb
    S hT hfactor sys hslope hinj input hinput hinputb hcenter
    c hc E hE hdisj hcover len hlenm hlen
  have heq (n : ℕ) :
      (∫ y, SelectedLaw.slotProduct F y ∂selectedMeasure volume G.mass
        (lengthWeight (fun y => len n (G.spatial none y)))
        (flowSample G.flow.action (fun j => (a j : ℝ)))) =
      ∫ y, weightedTimeAverage volume (lengthWeight (fun y => len n (G.spatial none y))) id
        (fun ty => flowProduct G i (a ∘ sa) (a ∘ sb) δ (a ∘ sp) f g ψ ty.1 ty.2) y
        ∂G.mass := by
    rw [integral_selectedMeasure_symm volume G.mass
      (lengthWeight (fun y => len n (G.spatial none y)))
      (measurable_lengthWeight _ ((hlenm n).comp (G.spatial_measurable none)))
      (lintegral_lengthWeight _ (hLp n))
      (flowSample G.flow.action (fun j => (a j : ℝ)))
      (measurable_flowSample G.flow.action G.flow.jointly_measurable _)
      (SelectedLaw.slotProduct F) (SelectedLaw.measurable_slotProduct F hFm)
      (SelectedTensor.norm_slotProduct_le_one F hFb)]
    apply integral_congr_ae
    filter_upwards [] with y
    unfold weightedTimeAverage
    apply integral_congr_ae
    filter_upwards [] with t
    rw [show SelectedLaw.slotProduct F
        (flowSample G.flow.action (fun j => (a j : ℝ)) (t, y)) =
      flowProduct G i (a ∘ sa) (a ∘ sb) δ (a ∘ sp) f g ψ t y from
        outputSlotTest_flowSample G i a sa sb sp δ f g ψ t y]
    rfl
  have hz : Tendsto (fun n => ∫ y, SelectedLaw.slotProduct F y
      ∂selectedMeasure volume G.mass (lengthWeight (fun y => len n (G.spatial none y)))
        (flowSample G.flow.action (fun j => (a j : ℝ)))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [heq, f] using hzero
  have h := tendsto_nhds_unique (hslot F hFm hFb) (hz.comp hseq)
  simpa only [F, slotProduct_outputSlotTest, f] using h

end SelectedLaw

end LinearPointwiseFull.SelectedFlowConvergence

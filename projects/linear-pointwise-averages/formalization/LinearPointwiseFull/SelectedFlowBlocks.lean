module

public import LinearPointwiseFull.FlowProductFactorization
public import LinearPointwiseFull.SelectedObservationConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

namespace LinearPointwiseFull.SelectedFlowBlocks

open AdmissibleGeometry FlowProductFactorization PhaseOffsets
open SelectedSampling SelectedBlocks RepeatedObservation SelectedExtension
open ConditionalBesselTransfer SharedObservation

variable {X Z Y B ι J K L C : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace B]
  [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype K] [Fintype L] [Fintype C]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

noncomputable def lengthBlockProduct (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (b : K → ℤ) (δ : K → ι) (ap : L → ℤ)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (len : X → ℕ) (s : ℝ) (y : Y) : ℝ :=
  blockProduct G i a b δ ap f g ψ (len (G.spatial none y)) s y

theorem jointly_measurable_lengthBlockProduct (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (b : K → ℤ) (δ : K → ι) (ap : L → ℤ)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (hf : ∀ j, Measurable (f j)) (hg : ∀ k, Measurable (g k))
    (hψ : ∀ l, Measurable (ψ l)) (len : X → ℕ) (hlen : Measurable len) :
    Measurable (fun sy : ℝ × Y => lengthBlockProduct G i a b δ ap f g ψ len sy.1 sy.2) := by
  have hm : Measurable (fun nsy : ℕ × (ℝ × Y) =>
      blockProduct G i a b δ ap f g ψ nsy.1 nsy.2.1 nsy.2.2) :=
    measurable_from_prod_countable_right (fun m =>
      jointly_measurable_blockProduct G i a b δ ap f g ψ hf hg hψ m)
  exact hm.comp (((hlen.comp (G.spatial_measurable none)).comp measurable_snd).prodMk
    measurable_id)

theorem norm_lengthBlockProduct_le_one (G : Geometry μ π T Y B ι)
    (i : ι) (a : J → ℤ) (b : K → ℤ) (δ : K → ι) (ap : L → ℤ)
    (f : J → X → ℝ) (g : K → X → ℝ) (ψ : L → B → ℝ)
    (hf : ∀ j x, ‖f j x‖ ≤ 1) (hg : ∀ k x, ‖g k x‖ ≤ 1)
    (hψ : ∀ l z, ‖ψ l z‖ ≤ 1) (len : X → ℕ) (s : ℝ) (y : Y) :
    ‖lengthBlockProduct G i a b δ ap f g ψ len s y‖ ≤ 1 :=
  norm_blockProduct_le_one G i a b δ ap f g ψ hf hg hψ _ s y

section ObservationProducts

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
  [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace B] [Nonempty B]

/-- For every fixed phase, the genuine flow tensor averaged over the
selected number of complete blocks has vanishing integral. The factorization
is derived from the flow cocycle, including all parameter tests and offsets. -/
theorem integral_lengthBlockProduct_tendsto_zero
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
    (len : ℕ → X → ℕ) (hlenm : ∀ l, Measurable (len l))
    (hlen : ∀ l e x, x ∈ E l e →
      len l x = dyadicBlockLength (c e.1) (G.timeStep : ℝ) (e.2 + l))
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (G.timeStep : ℝ)) :
    Tendsto (fun l => ∫ y,
      lengthBlockProduct G i a b δ ap
        (fun j => kernelAverage (sys j).kernel (input j)) g ψ (len l) s y ∂G.mass)
      atTop (𝓝 0) := by
  classical
  let f : J → X → ℝ := fun j => kernelAverage (sys j).kernel (input j)
  have hfm (j : J) : Measurable (f j) :=
    (hinput j).stronglyMeasurable.integral_kernel.measurable
  have hfb (j : J) (x : X) : ‖f j x‖ ≤ 1 :=
    norm_kernelAverage_le_one (sys j).kernel (input j) (hinputb j) x
  let Ω := {p : J → ℤ // p ∈ offsetBox
    (fun j => (G.speed (some i) : ℝ) * (a j : ℝ)) (G.timeStep : ℝ)}
  letI : Fintype Ω := Finset.fintypeCoeSort _
  have hh : (0 : ℝ) < G.timeStep := by exact_mod_cast G.timeStep_positive
  apply SelectedObservationConvergence.tendsto_integral_zero_of_factored_observations
    μ π T G hπ laws i S hT hfactor sys (fun ω : Ω => ω.val) hinj
    input hinput hinputb hcenter c (G.timeStep : ℝ) hc hh E hE hdisj hcover
    (fun l y => lengthBlockProduct G i a b δ ap f g ψ (len l) s y)
    (fun l => (jointly_measurable_lengthBlockProduct G i a b δ ap f g ψ hfm hg hψ
      (len l) (hlenm l)).comp (measurable_const.prodMk measurable_id))
    (fun l y => by simpa only [Real.norm_eq_abs] using
      norm_lengthBlockProduct_le_one G i a b δ ap f g ψ hfb hgb hψb (len l) s y)
    (fun _ _ z => patternChoice G i a s hs z)
    (fun _ _ z n => remainingProduct G i b δ hδ ap g ψ s (n : ℕ) z)
    (fun _ _ z n => measurable_remainingProduct G i b δ hδ ap g ψ hg s (n : ℕ) z)
    (fun _ _ z n x => norm_remainingProduct_le_one G i b δ hδ ap g ψ hgb hψb
      s (n : ℕ) z x)
  intro l e
  filter_upwards [blockProduct_eq_finite_pattern_ae G i a b δ hδ ap f g ψ
    (dyadicBlockLength (c e.1) (G.timeStep : ℝ) (e.2 + l)) s hs] with y hy
  intro hey
  change blockProduct G i a b δ ap f g ψ (len l (G.spatial none y)) s y = _
  rw [hlen l e (G.spatial none y) hey]
  have heq : (fun n : Fin (dyadicBlockLength (c e.1) (G.timeStep : ℝ) (e.2 + l)) =>
      spatialProduct T (fun j => G.integerSpeed (some i) * a j)
        (patternChoice G i a s hs (G.parameter y)).val f (n : ℤ)) =
      (fun n : Fin (dyadicBlockLength (c e.1) (G.timeStep : ℝ) (e.2 + l)) =>
        systemProduct μ π T sys (patternChoice G i a s hs (G.parameter y)).val
          input (n : ℤ)) := by
    funext n x
    simp only [spatialProduct, systemProduct, hslope, f]
  rw [heq] at hy
  exact hy

end ObservationProducts

end LinearPointwiseFull.SelectedFlowBlocks

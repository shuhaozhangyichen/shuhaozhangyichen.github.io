module

public import LinearPointwiseFull.ConditionalJoinings

@[expose] public section

/-!
# Conditioning a relative joining on a full coordinate

On the actual relatively independent joining of `X` and `B` over `Z`,
the conditional law of `X` given the entire `B` coordinate is the old
law over its `Z` factor. This is proved by reconstruction and uniqueness
of disintegration, without a dynamical or distal assumption.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace LinearPointwiseFull.RelativeJoiningFullConditioning

open ConditionalJoinings

section SetIntegral

variable {B Z : Type*} [MeasurableSpace B] [MeasurableSpace Z]
  [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace Z] [Nonempty Z]

theorem setLIntegral_factor (η : Measure B) [IsFiniteMeasure η]
    (ψ : B → Z) (hψ : Measurable ψ) (F : Z → ℝ≥0∞) (hF : Measurable F)
    {s : Set B} (hs : MeasurableSet s) :
    (∫⁻ b in s, F (ψ b) ∂η) =
      ∫⁻ z, F z * conditionalLaw η ψ z s ∂η.map ψ := by
  calc
    (∫⁻ b in s, F (ψ b) ∂η) = ∫⁻ b, s.indicator (fun b => F (ψ b)) b ∂η :=
      (lintegral_indicator hs (fun b => F (ψ b))).symm
    _ = ∫⁻ z, ∫⁻ b, s.indicator (fun b => F (ψ b)) b ∂conditionalLaw η ψ z
        ∂η.map ψ := by
      conv_lhs => rw [← conditionalLaw_comp η ψ hψ]
      exact Measure.lintegral_bind (Kernel.aemeasurable _)
        ((hF.comp hψ).indicator hs).aemeasurable
    _ = ∫⁻ z, F z * conditionalLaw η ψ z s ∂η.map ψ := by
      apply lintegral_congr_ae
      filter_upwards [conditionalLaw_ae_fibre η ψ hψ] with z hz
      have hf : s.indicator (fun b => F (ψ b)) =ᵐ[conditionalLaw η ψ z]
          s.indicator (fun _ => F z) := by
        filter_upwards [hz] with b hb
        by_cases hbs : b ∈ s <;> simp [hbs, hb]
      rw [lintegral_congr_ae hf, lintegral_indicator hs]
      simp

end SetIntegral

section Joining

variable {X B Z : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace B] [Nonempty B]
  [StandardBorelSpace Z] [Nonempty Z]

variable (μ : Measure X) (η : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure η]
  (π : X → Z) (ψ : B → Z)

/-- The swapped relative joining is reconstructed by conditioning `X`
on the entire second point, through its original factor value. -/
theorem relativeJoining_swap_eq_compProd (hπ : Measurable π) (hψ : Measurable ψ)
    (hbase : μ.map π = η.map ψ) :
    (relativeJoining μ η π ψ).map Prod.swap =
      η ⊗ₘ (conditionalLaw μ π).comap ψ hψ := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply measurable_swap (hs.prod ht)]
  rw [Set.preimage_swap_prod]
  rw [relativeJoining_rectangle μ η π ψ ht hs, Measure.compProd_apply_prod hs ht]
  simp only [Kernel.comap_apply]
  rw [setLIntegral_factor η ψ hψ (fun z => conditionalLaw μ π z t)
    ((conditionalLaw μ π).measurable_coe ht) hs, hbase]

theorem condDistrib_relativeJoining_snd (hπ : Measurable π) (hψ : Measurable ψ)
    (hbase : μ.map π = η.map ψ) :
    condDistrib (Prod.fst : X × B → X) Prod.snd (relativeJoining μ η π ψ)
      =ᵐ[η] (conditionalLaw μ π).comap ψ hψ := by
  have h := condDistrib_ae_eq_of_measure_eq_compProd
    (μ := relativeJoining μ η π ψ) (X := Prod.snd) (Y := Prod.fst)
    measurable_snd.aemeasurable measurable_fst.aemeasurable
    (κ := (conditionalLaw μ π).comap ψ hψ) (by
      change (relativeJoining μ η π ψ).map Prod.swap =
        (relativeJoining μ η π ψ).snd ⊗ₘ _
      rw [relativeJoining_snd μ η π ψ hψ hbase]
      exact relativeJoining_swap_eq_compProd μ η π ψ hπ hψ hbase)
  rw [← Measure.snd, relativeJoining_snd μ η π ψ hψ hbase] at h
  exact h

theorem conditionalLaw_relativeJoining_snd_fst (hπ : Measurable π) (hψ : Measurable ψ)
    (hbase : μ.map π = η.map ψ) :
    ∀ᵐ b ∂η,
      (conditionalLaw (relativeJoining μ η π ψ) (Prod.snd : X × B → B) b).map Prod.fst =
        conditionalLaw μ π (ψ b) := by
  have hmap := condDistrib_comp (μ := relativeJoining μ η π ψ)
    (X := (Prod.snd : X × B → B)) (Y := (id : X × B → X × B))
    measurable_snd.aemeasurable aemeasurable_id measurable_fst
  have hmap' := hmap
  rw [← Measure.snd, relativeJoining_snd μ η π ψ hψ hbase] at hmap'
  filter_upwards [hmap', condDistrib_relativeJoining_snd μ η π ψ hπ hψ hbase] with b hb hc
  change condDistrib (Prod.fst : X × B → X) Prod.snd (relativeJoining μ η π ψ) b = _ at hb
  rw [hc] at hb
  simpa only [conditionalLaw, Kernel.map_apply, measurable_fst, Kernel.comap_apply] using hb.symm

end Joining

section ActualCoordinates

variable {Ω X B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace B] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace B] [Nonempty B]
  [StandardBorelSpace Z] [Nonempty Z]

variable (ω : Measure Ω) [IsFiniteMeasure ω]
  (μ : Measure X) (η : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure η]
  (π : X → Z) (ψ : B → Z) (Q : Ω → X) (P : Ω → B)

/-- A joint-law equality supplies the same full-parameter conditional
distribution on any actual source probability space. -/
theorem condDistrib_of_joint_eq_relativeJoining
    (hπ : Measurable π) (hψ : Measurable ψ) (hbase : μ.map π = η.map ψ)
    (hQ : Measurable Q) (hP : Measurable P)
    (hjoint : ω.map (fun x => (Q x, P x)) = relativeJoining μ η π ψ) :
    condDistrib Q P ω =ᵐ[ω.map P] (conditionalLaw μ π).comap ψ hψ := by
  have hη : ω.map P = η := by
    calc
      ω.map P = (ω.map (fun x => (Q x, P x))).snd :=
        (Measure.snd_map_prodMk hQ hP).symm
      _ = η := by rw [hjoint, relativeJoining_snd μ η π ψ hψ hbase]
  apply condDistrib_ae_eq_of_measure_eq_compProd hP.aemeasurable hQ.aemeasurable
  rw [hη]
  calc
    ω.map (fun x => (P x, Q x)) =
        (ω.map (fun x => (Q x, P x))).map Prod.swap := by
      rw [Measure.map_map measurable_swap (hQ.prodMk hP)]
      rfl
    _ = (relativeJoining μ η π ψ).map Prod.swap := by rw [hjoint]
    _ = η ⊗ₘ (conditionalLaw μ π).comap ψ hψ :=
      relativeJoining_swap_eq_compProd μ η π ψ hπ hψ hbase

theorem conditionalLaw_map_of_joint_eq_relativeJoining
    [StandardBorelSpace Ω] [Nonempty Ω]
    (hπ : Measurable π) (hψ : Measurable ψ) (hbase : μ.map π = η.map ψ)
    (hQ : Measurable Q) (hP : Measurable P)
    (hjoint : ω.map (fun x => (Q x, P x)) = relativeJoining μ η π ψ) :
    ∀ᵐ b ∂ω.map P,
      (conditionalLaw ω P b).map Q = conditionalLaw μ π (ψ b) := by
  have hmap := condDistrib_comp (μ := ω) (X := P) (Y := (id : Ω → Ω))
    hP.aemeasurable aemeasurable_id hQ
  filter_upwards [hmap,
    condDistrib_of_joint_eq_relativeJoining ω μ η π ψ Q P hπ hψ hbase hQ hP hjoint]
    with b hb hc
  change condDistrib Q P ω b = _ at hb
  rw [hc] at hb
  simpa only [conditionalLaw, Kernel.map_apply, hQ, Kernel.comap_apply] using hb.symm

end ActualCoordinates

end LinearPointwiseFull.RelativeJoiningFullConditioning

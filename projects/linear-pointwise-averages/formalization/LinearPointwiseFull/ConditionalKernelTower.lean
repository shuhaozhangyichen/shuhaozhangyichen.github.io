module

public import LinearPointwiseFull.ConditionalJoinings
public import Mathlib.Probability.Kernel.CompProdEqIff

@[expose] public section

/-!
# Coarsening an actual conditional kernel

Both identities retain the base coordinate. They provide the tower step
from a fine conditioning factor to its measurable coarser base.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace LinearPointwiseFull.ConditionalKernelTower

open ConditionalJoinings

variable {C Z X : Type*}
  [MeasurableSpace C] [MeasurableSpace Z] [MeasurableSpace X]

theorem map_compProd_comap
    (ρ : Measure C) [IsFiniteMeasure ρ] (p : C → Z) (hp : Measurable p)
    (K : Kernel Z X) [IsMarkovKernel K] :
    (ρ ⊗ₘ K.comap p hp).map (Prod.map p id) = ρ.map p ⊗ₘ K := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply (hp.prodMap measurable_id) (hs.prod ht)]
  change (ρ ⊗ₘ K.comap p hp) ((p ⁻¹' s) ×ˢ t) = _
  rw [Measure.compProd_apply_prod (hp hs) ht, Measure.compProd_apply_prod hs ht,
    setLIntegral_map hs (K.measurable_coe ht) hp]
  rfl

variable [StandardBorelSpace C] [Nonempty C] [StandardBorelSpace Z] [Nonempty Z]

theorem kernel_comp_conditionalLaw_reconstruct
    (ρ : Measure C) [IsFiniteMeasure ρ] (p : C → Z) (hp : Measurable p)
    (K : Kernel C X) [IsMarkovKernel K] :
    ρ.map p ⊗ₘ (K ∘ₖ conditionalLaw ρ p) = (ρ ⊗ₘ K).map (Prod.map p id) := by
  calc
    _ = (Kernel.id ∥ₖ K) ∘ₘ (ρ.map p ⊗ₘ conditionalLaw ρ p) :=
      Measure.parallelComp_comp_compProd.symm
    _ = (Kernel.id ∥ₖ K) ∘ₘ ρ.map (fun c => (p c, c)) := by
      rw [conditionalLaw_reconstruct ρ p hp]
    _ = ((Kernel.id ∥ₖ K).comap (fun c => (p c, c)) (hp.prodMk measurable_id)) ∘ₘ ρ := by
      rw [← Measure.deterministic_comp_eq_map (f := fun c : C => (p c, c))
        (hp.prodMk measurable_id), Measure.comp_assoc, Kernel.comp_deterministic_eq_comap]
    _ = ((Kernel.id ×ₖ K).map (Prod.map p id)) ∘ₘ ρ := by
      congr 1
      ext c : 1
      rw [Kernel.comap_apply, Kernel.parallelComp_apply, Kernel.id_apply,
        Kernel.map_apply _ (hp.prodMap measurable_id), Kernel.prod_apply, Kernel.id_apply,
        ← Measure.map_prod_map _ _ hp measurable_id, Measure.map_dirac' hp, Measure.map_id]
    _ = (ρ ⊗ₘ K).map (Prod.map p id) := by
      rw [Measure.compProd_eq_comp_prod, Measure.map_comp _ _ (hp.prodMap measurable_id)]

theorem kernel_comp_conditionalLaw_of_jointLaw
    [StandardBorelSpace X]
    (ρ : Measure C) [IsFiniteMeasure ρ] (p : C → Z) (hp : Measurable p)
    (K : Kernel C X) [IsMarkovKernel K] (H : Kernel Z X) [IsMarkovKernel H]
    (hjoint : (ρ ⊗ₘ K).map (Prod.map p id) = ρ.map p ⊗ₘ H) :
    K ∘ₖ conditionalLaw ρ p =ᵐ[ρ.map p] H := by
  apply Kernel.ae_eq_of_compProd_eq
  exact (kernel_comp_conditionalLaw_reconstruct ρ p hp K).trans hjoint

end LinearPointwiseFull.ConditionalKernelTower

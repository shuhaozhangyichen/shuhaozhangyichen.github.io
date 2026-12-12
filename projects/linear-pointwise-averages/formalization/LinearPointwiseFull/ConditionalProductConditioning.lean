module

public import LinearPointwiseFull.ConditionalProductSquare
public import Mathlib.Probability.Independence.Conditional

@[expose] public section

/-!
# Conditioning one coordinate of an actual conditional product

A conditional product over a parameter remains unchanged when the other
coordinate is added to the conditioning parameter. This uses the actual
regular conditional distributions, including one common exceptional set.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace LinearPointwiseFull.ConditionalProductConditioning

open ConditionalJoinings

variable {Ω P X Y : Type*}
  [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace P] [Nonempty P]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]

theorem condDistrib_refine_of_conditional_product
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : Ω → P) (hp : Measurable p) (x : Ω → X) (hx : Measurable x)
    (y : Ω → Y) (hy : Measurable y)
    (κ : Kernel P X) [IsMarkovKernel κ] (η : Kernel P Y) [IsMarkovKernel η]
    (hprod : ∀ᵐ b ∂ν.map p,
      (conditionalLaw ν p b).map (fun ω => (x ω, y ω)) = (κ b).prod (η b)) :
    condDistrib x (fun ω => (p ω, y ω)) ν =ᵐ[ν.map (fun ω => (p ω, y ω))]
      κ.prodMkRight Y := by
  have hxy : condDistrib (fun ω => (x ω, y ω)) p ν =ᵐ[ν.map p] κ ×ₖ η := by
    have hmap := condDistrib_comp (μ := ν) (X := p) (Y := (id : Ω → Ω))
      hp.aemeasurable aemeasurable_id (hx.prodMk hy)
    filter_upwards [hmap, hprod] with b hb hbp
    have hbp' : ((condDistrib (id : Ω → Ω) p ν).map (fun ω => (x ω, y ω))) b =
        (κ ×ₖ η) b := by
      simpa only [Kernel.map_apply _ (hx.prodMk hy), conditionalLaw, Kernel.prod_apply] using hbp
    exact hb.trans hbp'
  have hcx : condDistrib x p ν =ᵐ[ν.map p] κ := by
    have hmap := condDistrib_comp (μ := ν) (X := p)
      (Y := fun ω => (x ω, y ω)) hp.aemeasurable (hx.prodMk hy).aemeasurable measurable_fst
    filter_upwards [hmap, hxy] with b hb hbxy
    change condDistrib x p ν b = _ at hb ⊢
    rw [Kernel.map_apply _ measurable_fst, hbxy, Kernel.prod_apply,
      Measure.map_fst_prod, measure_univ, one_smul] at hb
    exact hb
  have hcy : condDistrib y p ν =ᵐ[ν.map p] η := by
    have hmap := condDistrib_comp (μ := ν) (X := p)
      (Y := fun ω => (x ω, y ω)) hp.aemeasurable (hx.prodMk hy).aemeasurable measurable_snd
    filter_upwards [hmap, hxy] with b hb hbxy
    change condDistrib y p ν b = _ at hb ⊢
    rw [Kernel.map_apply _ measurable_snd, hbxy, Kernel.prod_apply,
      Measure.map_snd_prod, measure_univ, one_smul] at hb
    exact hb
  have hindep : x ⟂ᵢ[p, hp; ν] y := by
    apply (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hx hy hp).mpr
    rw [← Measure.compProd_eq_comp_prod]
    calc
      ν.map (fun ω => (p ω, x ω, y ω)) =
          ν.map p ⊗ₘ condDistrib (fun ω => (x ω, y ω)) p ν :=
        (compProd_map_condDistrib hp.aemeasurable (hx.prodMk hy).aemeasurable).symm
      _ = ν.map p ⊗ₘ (condDistrib x p ν ×ₖ condDistrib y p ν) := by
        apply Measure.compProd_congr
        filter_upwards [hxy, hcx, hcy] with b hb hbx hby
        simp only [Kernel.prod_apply, hb, hbx, hby]
  have hfine := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hx hy hp).mp hindep.symm
  have hbase : (ν.map (fun ω => (p ω, y ω))).map Prod.fst = ν.map p := by
    rw [Measure.map_map measurable_fst (hp.prodMk hy)]
    rfl
  have hlift : ∀ᵐ b ∂ν.map (fun ω => (p ω, y ω)),
      condDistrib x p ν b.1 = κ b.1 := by
    rw [← hbase] at hcx
    exact ae_of_ae_map measurable_fst.aemeasurable hcx
  filter_upwards [hfine, hlift] with b hb hbx
  exact hb.trans hbx

theorem conditionalLaw_map_refine_of_conditional_product
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : Ω → P) (hp : Measurable p) (x : Ω → X) (hx : Measurable x)
    (y : Ω → Y) (hy : Measurable y)
    (κ : Kernel P X) [IsMarkovKernel κ] (η : Kernel P Y) [IsMarkovKernel η]
    (hprod : ∀ᵐ b ∂ν.map p,
      (conditionalLaw ν p b).map (fun ω => (x ω, y ω)) = (κ b).prod (η b)) :
    ∀ᵐ b ∂ν.map (fun ω => (p ω, y ω)),
      (conditionalLaw ν (fun ω => (p ω, y ω)) b).map x = κ b.1 := by
  have hrefine := condDistrib_refine_of_conditional_product ν p hp x hx y hy κ η hprod
  have hmap := condDistrib_comp (μ := ν) (X := fun ω => (p ω, y ω))
    (Y := (id : Ω → Ω)) (hp.prodMk hy).aemeasurable aemeasurable_id hx
  filter_upwards [hrefine, hmap] with b hb hbm
  simpa only [Kernel.map_apply _ hx, conditionalLaw, Kernel.prodMkRight_apply] using hbm.symm.trans hb

section FiniteProducts

variable {D E : Type*} [Fintype D] [Fintype E] [DecidableEq D]

theorem pi_map_reindex (m : D → Measure X) [∀ j, IsProbabilityMeasure (m j)]
    (r : E → D) (hr : Function.Injective r) :
    (Measure.pi m).map (fun x j => x (r j)) = Measure.pi (fun j => m (r j)) := by
  have hi := iIndepFun_pi (μ := m) (X := fun _ => (id : X → X)) (fun _ => aemeasurable_id)
  have hir := iIndepFun.precomp hr hi
  have h := iIndepFun.map_fun_eq_pi_map
    (fun j : E => (measurable_pi_apply (r j)).aemeasurable) hir
  calc
    _ = Measure.pi (fun j => (Measure.pi m).map (Function.eval (r j))) := h
    _ = _ := by
      congr 1
      funext j
      exact (measurePreserving_eval m (r j)).map_eq

theorem pi_map_eval_reindex (m : D → Measure X) [∀ j, IsProbabilityMeasure (m j)]
    (i : D) (r : E → D) (hr : Function.Injective r) (hne : ∀ j, r j ≠ i) :
    (Measure.pi m).map (fun x => (x i, fun j => x (r j))) =
      (m i).prod (Measure.pi (fun j => m (r j))) := by
  classical
  let s : Option E → D := fun j => j.elim i r
  have hs : Function.Injective s := by
    intro j k h
    cases j with
    | none =>
      cases k with
      | none => rfl
      | some k => exact False.elim (hne k h.symm)
    | some j =>
      cases k with
      | none => exact False.elim (hne j h)
      | some k => exact congrArg some (hr h)
  let F : (Option E → X) → X × (E → X) := fun x => (x none, fun j => x (some j))
  have hF : Measurable F := (measurable_pi_apply none).prodMk
    (Measurable.of_eval (fun j => measurable_pi_apply (some j)))
  calc
    _ = ((Measure.pi m).map (fun x j => x (s j))).map F := by
      rw [Measure.map_map hF (Measurable.of_eval (fun j => measurable_pi_apply (s j)))]
      rfl
    _ = (Measure.pi (fun j => m (s j))).map F := by rw [pi_map_reindex m s hs]
    _ = (m i).prod (Measure.pi (fun j => m (r j))) := by
      rw [← Measure.pi_map_piOptionEquivProd (μ := fun j => m (s j)),
        Measure.map_map hF (MeasurableEquiv.piOptionEquivProd (fun _ : Option E => X)).symm.measurable]
      change ((Measure.pi (fun j => m (r j))).prod (m i)).map Prod.swap = _
      exact Measure.prod_swap

end FiniteProducts

end LinearPointwiseFull.ConditionalProductConditioning

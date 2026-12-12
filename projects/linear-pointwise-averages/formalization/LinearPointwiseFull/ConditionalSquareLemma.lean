module

public import LinearPointwiseFull.ConditionalSquareAnnihilation

/-!
# The first conditional-square lemma on the original probability space

The kernel is the actual conditional law of `(A,B)` over the finer
parameter. Its filled square is constructed, its spectral orthogonality is
proved, and measurable rectangle tests give the full L² conclusion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory InnerProductSpace

namespace LinearPointwiseFull.ConditionalSquareLemma

open ConditionalJoinings ConditionalBessel ConditionalBesselTransfer SelectedExtension
  SquareOrthogonalClosure ConditionalSquareAnnihilation ActualFilledSquare

variable {Ω C X Z : Type*}
  [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace C] [Nonempty C]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

/-- The actual joint kernel, with no choice of a disintegration version
introduced as an independent premise. -/
noncomputable def pairKernel (ν : Measure Ω) [IsFiniteMeasure ν]
    (P : Ω → C) (A B : Ω → X) : Kernel C (X × X) :=
  (conditionalLaw ν P).map (fun ω => (A ω, B ω))

theorem pairKernel_markov (ν : Measure Ω) [IsFiniteMeasure ν]
    (P : Ω → C) (A B : Ω → X) (hA : Measurable A) (hB : Measurable B) :
    IsMarkovKernel (pairKernel ν P A B) :=
  Kernel.IsMarkovKernel.map _ (hA.prodMk hB)

theorem pairKernel_comp (ν : Measure Ω) [IsFiniteMeasure ν]
    (P : Ω → C) (hP : Measurable P) (A B : Ω → X)
    (hA : Measurable A) (hB : Measurable B) :
    pairKernel ν P A B ∘ₘ ν.map P = ν.map (fun ω => (A ω, B ω)) := by
  rw [pairKernel, ← Measure.map_comp _ _ (hA.prodMk hB), conditionalLaw_comp ν P hP]

/-- The true base marginal follows from the original marginal and the
a.e. factor identity. -/
theorem parameter_label_law
    (ν : Measure Ω) (μ : Measure X) (π : X → Z) (hπ : Measurable π)
    (P : Ω → C) (hP : Measurable P) (A : Ω → X) (hA : Measurable A)
    (hAmarg : ν.map A = μ) (ℓ : C → Z) (hℓ : Measurable ℓ)
    (hfactor : ∀ᵐ ω ∂ν, π (A ω) = ℓ (P ω)) :
    (ν.map P).map ℓ = μ.map π := by
  calc
    (ν.map P).map ℓ = ν.map (ℓ ∘ P) := Measure.map_map hℓ hP
    _ = ν.map (π ∘ A) := by
      apply Measure.map_congr
      filter_upwards [hfactor] with ω hω
      exact hω.symm
    _ = (ν.map A).map π := (Measure.map_map hπ hA).symm
    _ = μ.map π := congrArg (fun ξ : Measure X => ξ.map π) hAmarg

/-- Vanishing of the actual L² base projection is equivalent to zero of
the canonical conditional integral on almost every original base point. -/
theorem factorAverage_eq_zero_of_condExpL2_eq_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (h : Lp ℝ 2 μ) (hz : condExpL2 ℝ ℝ hπ.comap_le h = 0) :
    factorAverage μ π h =ᵐ[μ.map π] 0 := by
  have hce := (Lp.memLp h).condExpL2_ae_eq_condExp (𝕜 := ℝ) hπ.comap_le
  rw [Lp.toLp_coeFn, hz] at hce
  have hzero : μ[(h : X → ℝ) | (inferInstance : MeasurableSpace Z).comap π] =ᵐ[μ] 0 :=
    hce.symm.trans (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ))
  have hcomp := (factorAverage_condExp μ π hπ ((Lp.memLp h).integrable one_le_two)).symm.trans hzero
  exact (ae_map_iff hπ.aemeasurable
    (measurableSet_eq_fun (stronglyMeasurable_factorAverage μ π (Lp.stronglyMeasurable h)).measurable
      measurable_const)).mpr hcomp

/-- Canonical centering on the original base kills the actual L²
projection, independently of the finer parameter used in the square. -/
theorem condExpL2_eq_zero_of_factorAverage_eq_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (f : X → ℝ) (hf : MemLp f 2 μ)
    (hzero : factorAverage μ π f =ᵐ[μ.map π] 0) :
    condExpL2 ℝ ℝ hπ.comap_le (hf.toLp f) = 0 := by
  have hce : μ[f | (inferInstance : MeasurableSpace Z).comap π] =ᵐ[μ] 0 :=
    (factorAverage_condExp μ π hπ (hf.integrable one_le_two)).trans
      (ae_of_ae_map hπ.aemeasurable hzero)
  apply Subtype.ext
  apply Lp.ext
  exact ((hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) hπ.comap_le).trans hce).trans
    (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)).symm

/-- In the copy application, centering over the original coarse parameter
implies original-base centering. This final algebraic step removes the
base projection from the square lemma's conclusion. -/
theorem mem_of_sub_condExp_mem_of_factorAverage_eq_zero
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (L : Submodule ℝ (Lp ℝ 2 μ)) (f : X → ℝ) (hf : MemLp f 2 μ)
    (hzero : factorAverage μ π f =ᵐ[μ.map π] 0)
    (hmem : hf.toLp f - (condExpL2 ℝ ℝ hπ.comap_le (hf.toLp f) : Lp ℝ 2 μ) ∈ L) :
    hf.toLp f ∈ L := by
  rw [condExpL2_eq_zero_of_factorAverage_eq_zero μ π hπ f hf hzero] at hmem
  simpa only [Submodule.coe_zero, sub_zero] using hmem

/-- The completed first square lemma. Only the original conditional laws,
finite base domination and actual signed covariance are inputs. The output
is the difference from the actual base projection, for every bounded test
of the finer parameter and the second original coordinate. -/
theorem factorAverage_sub_base_mem_besselClosure
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : X → Z) (hπ : Measurable π)
    (T : X ≃ᵐ X) (S : Z ≃ᵐ Z) (hT : Ergodic T μ)
    (hfactor : Function.Semiconj π T S)
    (hmix : DistalModel.RelativeWeaklyMixing μ π T)
    (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (A B : Ω → X) (hA : Measurable A) (hB : Measurable B)
    (hAmarg : ν.map A = μ) (hBmarg : ν.map B = μ)
    (P : Ω → C) (hP : Measurable P)
    (p : C → Z × Z) (hp : Measurable p)
    (hbaseA : ∀ᵐ ω ∂ν, π (A ω) = (p (P ω)).1)
    (hbaseB : ∀ᵐ ω ∂ν, π (B ω) = (p (P ω)).2)
    (hfst : ∀ᵐ z ∂ν.map P,
      (pairKernel ν P A B z).map Prod.fst = conditionalLaw μ π (p z).1)
    (hsnd : ∀ᵐ z ∂ν.map P,
      (pairKernel ν P A B z).map Prod.snd = conditionalLaw μ π (p z).2)
    (hjoint : ∀ᵐ z ∂(ν.map P).map p,
      pairKernel ν P A B ∘ₘ conditionalLaw (ν.map P) p z =
        (conditionalLaw μ π z.1).prod (conditionalLaw μ π z.2))
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hcfin : c ≠ ∞)
    (hdom : c • (ν.map P).map p ≤ (μ.map π).prod (μ.map π))
    (R : C ≃ᵐ C) (hR : MeasurePreserving R (ν.map P) (ν.map P))
    (hpR : ∀ᵐ z ∂ν.map P, p (R z) =
      ((integerMeasurableEquiv S a).prodCongr (integerMeasurableEquiv S b)) (p z))
    (hKR : ∀ᵐ z ∂ν.map P,
      pairKernel ν P A B (R z) = (pairKernel ν P A B z).map
        ((integerMeasurableEquiv T a).prodCongr (integerMeasurableEquiv T b)))
    (H : C × X → ℝ) (hH : Measurable H) (hHb : ∀ y, ‖H y‖ ≤ 1) :
    ∃ hq : MemLp (factorAverage ν A (fun ω => H (P ω, B ω))) 2 μ,
      hq.toLp (factorAverage ν A (fun ω => H (P ω, B ω))) -
        (condExpL2 ℝ ℝ hπ.comap_le
          (hq.toLp (factorAverage ν A (fun ω => H (P ω, B ω)))) : Lp ℝ 2 μ)
        ∈ besselClosure μ π T a := by
  let ρ := ν.map P
  let K := pairKernel ν P A B
  haveI : IsMarkovKernel K := pairKernel_markov ν P A B hA hB
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).mpr inferInstance
  have hlabelA : ρ.map (fun z => (p z).1) = μ.map π :=
    parameter_label_law ν μ π hπ P hP A hA hAmarg _ hp.fst hbaseA
  have hlabelB : ρ.map (fun z => (p z).2) = μ.map π :=
    parameter_label_law ν μ π hπ P hP B hB hBmarg _ hp.snd hbaseB
  have hbase : (ρ.map p).map Prod.snd = μ.map π := by
    rw [Measure.map_map measurable_snd hp]
    exact hlabelB
  have hsource : (K ∘ₘ ρ).map Prod.fst = μ := by
    rw [pairKernel_comp ν P hP A B hA hB, Measure.map_map measurable_fst (hA.prodMk hB)]
    exact hAmarg
  have hSa : Function.Semiconj π (integerMeasurableEquiv T a) (integerMeasurableEquiv S a) := by
    simpa only [coe_integerMeasurableEquiv] using factor_semiconj_integer π T S hfactor a
  have hSb : Function.Semiconj π (integerMeasurableEquiv T b) (integerMeasurableEquiv S b) := by
    simpa only [coe_integerMeasurableEquiv] using factor_semiconj_integer π T S hfactor b
  have hTa : MeasurePreserving (integerMeasurableEquiv T a) μ μ := by
    simpa only [coe_integerMeasurableEquiv] using
      measurePreserving_integerIterate T hT.toMeasurePreserving a
  have hTb : MeasurePreserving (integerMeasurableEquiv T b) μ μ := by
    simpa only [coe_integerMeasurableEquiv] using
      measurePreserving_integerIterate T hT.toMeasurePreserving b
  have hinv := filledSquare_measurePreserving μ π ρ p hp K hπ
    (integerMeasurableEquiv T a) (integerMeasurableEquiv T b)
    (integerMeasurableEquiv S a) (integerMeasurableEquiv S b)
    hTa hTb (ae_of_all _ hSa) (ae_of_all _ hSb) R hR hpR hKR c hcfin hdom
  have hS := factor_measurePreserving μ π hπ T S hT.toMeasurePreserving (ae_of_all _ hfactor)
  have hKN := besselClosure_le_condExpL2_ker μ π T a hπ S hT.toMeasurePreserving hS
    (equivariantConditionalLaw_of_factor μ π T hπ S hT.toMeasurePreserving hfactor)
  apply factorAverage_sub_condExp_mem_of_orthogonal_pair_tests ν μ π hπ A hA hAmarg
    P hP B hB (besselClosure μ π T a) (isClosed_besselClosure μ π T a) hKN ?_ H hH hHb
  intro h hhorth hhzero
  have hh : MemLp (h : X → ℝ) 2 μ := Lp.memLp h
  have hhsm : StronglyMeasurable (h : X → ℝ) := Lp.stronglyMeasurable h
  have hhorth' : hh.toLp (h : X → ℝ) ∈ (besselClosure μ π T a)ᗮ := by
    simpa only [Lp.toLp_coeFn] using hhorth
  have hhcenter := factorAverage_eq_zero_of_condExpL2_eq_zero μ π hπ h hhzero
  have hhlabel : ∀ᵐ z ∂ρ, factorAverage μ π h (p z).1 = 0 := by
    rw [← hlabelA] at hhcenter
    exact ae_of_ae_map hp.fst.aemeasurable hhcenter
  have hFbase : factorAverage ν P (fun ω => h (A ω)) =ᵐ[ρ] 0 := by
    filter_upwards [hfst, hhlabel] with z hz hhz
    change (∫ ω, h (A ω) ∂conditionalLaw ν P z) = 0
    calc
      _ = ∫ xy : X × X, h xy.1 ∂K z := by
        change _ = ∫ xy : X × X, h xy.1
          ∂((conditionalLaw ν P).map (fun ω => (A ω, B ω))) z
        rw [Kernel.map_apply _ (hA.prodMk hB)]
        exact (integral_map (hA.prodMk hB).aemeasurable
          (hhsm.comp_measurable measurable_fst).aestronglyMeasurable).symm
      _ = ∫ x, h x ∂(K z).map Prod.fst :=
        (integral_map measurable_fst.aemeasurable hhsm.aestronglyMeasurable).symm
      _ = factorAverage μ π h (p z).1 := by rw [hz]; rfl
      _ = 0 := hhz
  have hhA : MemLp (fun ω => h (A ω)) 2 ν :=
    hh.comp_measurePreserving ⟨hA, hAmarg⟩
  apply factorAverage_pair_eq_zero_of_centered_tests ν μ π hπ P hP B hB
    (fun z => (p z).2) hp.snd hbaseB (fun ω => h (A ω))
    (hhsm.comp_measurable hA) hhA hFbase
  intro v hv hvb hvcenter
  have hz := kernelAverage_product_eq_zero_of_relativeWeaklyMixing
    μ π hπ T S hT hfactor hmix a b ha hb ρ p hp K hsource hbase c hc0 hcfin hdom
    hfst hsnd hjoint hinv (h : X → ℝ) hhsm hh hhorth' v hv hvb hvcenter
  have he := CopyReplacement.kernelAverage_map_conditionalLaw ν P
    (fun ω => (A ω, B ω)) (hA.prodMk hB) (fun xy : X × X => h xy.1 * v xy.2)
    ((hhsm.measurable.comp measurable_fst).mul (hv.comp measurable_snd))
  change kernelAverage ((conditionalLaw ν P).map (fun ω => (A ω, B ω)))
    (fun xy : X × X => h xy.1 * v xy.2) =
      factorAverage ν P (fun ω => h (A ω) * v (B ω)) at he
  rw [← he]
  exact hz

end LinearPointwiseFull.ConditionalSquareLemma

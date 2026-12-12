module

public import LinearPointwiseFull.SelectedParameterLift
public import LinearPointwiseFull.SelectedOriginalCoordinateLaws

@[expose] public section

/-!
# One-slot and two-slot laws over the full selected parameter

The original one-slot product and the proved two-slot selected product are
lifted through the actual distal parameter joining. The index may represent
outputs, the initial coordinate, or a genuine initial/output pair.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace LinearPointwiseFull.SelectedFullParameterLaws

open AdmissibleGeometry ConditionalJoinings SelectedExtensionFlow SelectedCopyData
  SelectedParameterLift SelectedOriginalCoordinateLaws SelectedCoordinateMarginals
  DistalModel DistalClassicalInterfaces SelectedMeasures FlowAverages

variable {X Z Y B ι I D : Type*}
  [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [Fintype ι] [Fintype I] [Fintype D]
  {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Z} {T : X ≃ᵐ X}

variable (G : Geometry μ π T Y B ι) (ρ : Measure (I → Y)) [IsProbabilityMeasure ρ]
  (hmarg : ∀ i, MeasurePreserving (fun y : I → Y => y i) ρ G.mass)
  (a : I → ℤ) (ha : ∀ i, a i ≠ 0)
  (hinv : ∀ t, MeasurePreserving (diagonalAction G.flow (fun i => (a i : ℝ)) t) ρ ρ)
  (hD : Distal (G.mass.map G.parameter)
    (G.parameter_flow.timeEquiv (G.timeStep : ℝ))
    (G.parameter_flow.preserving (G.timeStep : ℝ)))
  (hπ : Measurable π) (R : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ)
  (hfactor : Function.Semiconj π T R) (hmix : RelativeWeaklyMixing μ π T)

include hmarg ha hinv hD hπ R hT hfactor hmix

theorem single_group_full_law
    (hdisjoint : AbsoluteDistalDisjointnessPrinciple (B × (D → X)) (I → B) B)
    (r : D → Option ι) (i : I)
    (hr : ∀ᵐ b ∂G.mass.map G.parameter,
      (conditionalLaw G.mass G.parameter b).map (fun y l => G.spatial (r l) y) =
        Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (r l) b))) :
    ∀ᵐ p ∂ρ.map (parameterArray G.parameter),
      (conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y l => G.spatial (r l) (y i)) =
        Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (r l) (p i))) := by
  let κ : Kernel B (D → X) := FiniteProductKernel.pi
    (fun l => (conditionalLaw μ π).comap (G.parameter_spatial (r l))
      (G.parameter_spatial_measurable (r l)))
  have hsingle := conditionalLaw_map_comp_of_measurePreserving ρ G.mass
    (fun y : I → Y => y i) (hmarg i) G.parameter G.parameter_measurable
    (fun y l => G.spatial (r l) y) (Measurable.of_eval (fun l => G.spatial_measurable (r l)))
    κ (by simpa only [κ, FiniteProductKernel.pi_apply, Kernel.comap_apply] using hr)
  exact spatial_product_full_parameter hdisjoint G ρ hmarg a ha hinv hD hπ R hT
    hfactor hmix (fun l => (r l, i)) (fun p => p i) (measurable_pi_apply i)
    (G.parameter_flow.timeEquiv ((a i : ℝ) * G.timeStep)) (fun _ => rfl)
    (fun l => G.parameter_spatial (r l)) (fun l => G.parameter_spatial_measurable (r l))
    (fun _ _ => rfl) hsingle

/-- The two complete groups are lifted by forming their actual sum-indexed
coordinate product and applying disjointness to that system. -/
theorem pair_groups_full_law
    (hdisjoint : AbsoluteDistalDisjointnessPrinciple ((B × B) × ((D ⊕ D) → X)) (I → B) (B × B))
    (r s : D → Option ι) (i j : I)
    (hpair : ∀ᵐ z ∂ρ.map (fun y => (G.parameter (y i), G.parameter (y j))),
      (conditionalLaw ρ (fun y => (G.parameter (y i), G.parameter (y j))) z).map
        (fun y => (fun l => G.spatial (r l) (y i), fun l => G.spatial (s l) (y j))) =
        (Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (r l) z.1))).prod
          (Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (s l) z.2)))) :
    ∀ᵐ p ∂ρ.map (parameterArray G.parameter),
      (conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y => (fun l => G.spatial (r l) (y i), fun l => G.spatial (s l) (y j))) =
        (Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (r l) (p i)))).prod
          (Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (s l) (p j)))) := by
  let q : D ⊕ D → Option ι × I := Sum.elim (fun l => (r l, i)) (fun l => (s l, j))
  let b : D ⊕ D → (B × B) → Z := Sum.elim
    (fun l z => G.parameter_spatial (r l) z.1)
    (fun l z => G.parameter_spatial (s l) z.2)
  let ψ : (I → B) → B × B := fun p => (p i, p j)
  let F : (I → Y) → (D → X) × (D → X) :=
    fun y => (fun l => G.spatial (r l) (y i), fun l => G.spatial (s l) (y j))
  let e : ((D ⊕ D) → X) ≃ᵐ ((D → X) × (D → X)) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : D ⊕ D => X)
  have hF : Measurable F :=
    (Measurable.of_eval (fun l => (G.spatial_measurable (r l)).comp
      (measurable_pi_apply i))).prodMk
        (Measurable.of_eval (fun l => (G.spatial_measurable (s l)).comp
          (measurable_pi_apply j)))
  have hb : ∀ l, Measurable (b l) := by
    intro l
    cases l with
    | inl l => exact (G.parameter_spatial_measurable (r l)).comp measurable_fst
    | inr l => exact (G.parameter_spatial_measurable (s l)).comp measurable_snd
  have hc : e.symm ∘ F = fun y l => spatialCoordinate G q l y := by
    funext y l
    cases l <;> rfl
  have hproduct : ∀ᵐ z ∂ρ.map (ψ ∘ parameterArray G.parameter),
      (conditionalLaw ρ (ψ ∘ parameterArray G.parameter) z).map
        (fun y l => spatialCoordinate G q l y) =
        Measure.pi (fun l => conditionalLaw μ π (b l z)) := by
    filter_upwards [hpair] with z hz
    calc
      _ = ((conditionalLaw ρ (ψ ∘ parameterArray G.parameter) z).map F).map e.symm := by
        rw [Measure.map_map e.symm.measurable hF, hc]
      _ = ((Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (r l) z.1))).prod
          (Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (s l) z.2)))).map
            e.symm := congrArg (fun m : Measure ((D → X) × (D → X)) => m.map e.symm) hz
      _ = _ := (measurePreserving_sumPiEquivProdPi_symm
        (fun l => conditionalLaw μ π (b l z))).map_eq
  have hlaw := spatial_product_full_parameter hdisjoint G ρ hmarg a ha hinv hD
    hπ R hT hfactor hmix q ψ ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    ((G.parameter_flow.timeEquiv ((a i : ℝ) * G.timeStep)).prodCongr
      (G.parameter_flow.timeEquiv ((a j : ℝ) * G.timeStep))) (fun _ => rfl)
    b hb (fun l p => by cases l <;> rfl) hproduct
  filter_upwards [hlaw] with p hp
  calc
    _ = ((conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y l => spatialCoordinate G q l y)).map e := by
      rw [Measure.map_map e.measurable (Measurable.of_eval (spatialCoordinate_measurable G q))]
      rfl
    _ = (Measure.pi (fun l => conditionalLaw μ π (spatialLabel G q l p))).map e := by rw [hp]
    _ = _ := (measurePreserving_sumPiEquivProdPi
      (fun l => conditionalLaw μ π (spatialLabel G q l p))).map_eq

theorem selectedPair_coordinate_groups_full_law
    (hdisjoint : AbsoluteDistalDisjointnessPrinciple ((B × B) × ((D ⊕ D) → X)) (I → B) (B × B))
    (r s : D → Option ι)
    (hr : ∀ᵐ z ∂G.mass.map G.parameter,
      (conditionalLaw G.mass G.parameter z).map (fun y l => G.spatial (r l) y) =
        Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (r l) z)))
    (hs : ∀ᵐ z ∂G.mass.map G.parameter,
      (conditionalLaw G.mass G.parameter z).map (fun y l => G.spatial (s l) y) =
        Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (s l) z)))
    (i j : I) (hij : a i ≠ a j)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂G.mass, Tendsto (fun n => L n y) atTop atTop)
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume G.mass (lengthWeight (L n))
        (flowSample G.flow.action (fun l => (a l : ℝ)))) ρ) :
    ∀ᵐ p ∂ρ.map (parameterArray G.parameter),
      (conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y => (fun l => G.spatial (r l) (y i), fun l => G.spatial (s l) (y j))) =
        (Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (r l) (p i)))).prod
          (Measure.pi (fun l => conditionalLaw μ π (G.parameter_spatial (s l) (p j)))) :=
  pair_groups_full_law G ρ hmarg a ha hinv hD hπ R hT hfactor hmix hdisjoint r s i j
    (selectedPair_coordinate_groups_law G hπ R hT hfactor hmix r s hr hs a i j hij
      L hLm hLp hLinf ρ hslot)


theorem single_spatial_full_law
    (hdisjoint : AbsoluteDistalDisjointnessPrinciple (B × (Unit → X)) (I → B) B)
    (laws : OriginalLaws μ π T G) (k : Option ι) (i : I) :
    ∀ᵐ p ∂ρ.map (parameterArray G.parameter),
      (conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y => G.spatial k (y i)) =
        conditionalLaw μ π (G.parameter_spatial k (p i)) := by
  have h := single_group_full_law G ρ hmarg a ha hinv hD hπ R hT hfactor hmix
    hdisjoint (fun _ : Unit => k) i (original_singleton_product_law G laws k)
  filter_upwards [h] with p hp
  calc
    _ = ((conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y (_ : Unit) => G.spatial k (y i))).map (fun x => x ()) := by
      exact (Measure.map_map (μ := conditionalLaw ρ (parameterArray G.parameter) p)
        (f := fun y : I → Y => fun _ : Unit => G.spatial k (y i))
        (g := fun x : Unit → X => x ()) (measurable_pi_apply ())
        (Measurable.of_eval (fun _ : Unit => (G.spatial_measurable k).comp
          (measurable_pi_apply i)))).symm
    _ = (Measure.pi (fun _ : Unit => conditionalLaw μ π (G.parameter_spatial k (p i)))).map
        (fun x => x ()) := by rw [hp]
    _ = _ := (measurePreserving_eval _ ()).map_eq

theorem selectedPair_spatial_full_law
    (hdisjoint : AbsoluteDistalDisjointnessPrinciple
      ((B × B) × ((Unit ⊕ Unit) → X)) (I → B) (B × B))
    (laws : OriginalLaws μ π T G) (k l : Option ι) (i j : I) (hij : a i ≠ a j)
    (L : ℕ → Y → ℝ≥0) (hLm : ∀ n, Measurable (L n)) (hLp : ∀ n y, L n y ≠ 0)
    (hLinf : ∀ᵐ y ∂G.mass, Tendsto (fun n => L n y) atTop atTop)
    (hslot : SelectedTensor.IsSlotLimit
      (fun n => selectedMeasure volume G.mass (lengthWeight (L n))
        (flowSample G.flow.action (fun l => (a l : ℝ)))) ρ) :
    ∀ᵐ p ∂ρ.map (parameterArray G.parameter),
      (conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y => (G.spatial k (y i), G.spatial l (y j))) =
        (conditionalLaw μ π (G.parameter_spatial k (p i))).prod
          (conditionalLaw μ π (G.parameter_spatial l (p j))) := by
  have h := selectedPair_coordinate_groups_full_law G ρ hmarg a ha hinv hD hπ R hT hfactor
    hmix hdisjoint (fun _ : Unit => k) (fun _ : Unit => l)
    (original_singleton_product_law G laws k) (original_singleton_product_law G laws l)
    i j hij L hLm hLp hLinf hslot
  let F : (Unit → X) × (Unit → X) → X × X := fun x => (x.1 (), x.2 ())
  have hF : Measurable F := (measurable_pi_apply ()).prodMap (measurable_pi_apply ())
  have hO : Measurable (fun y : I → Y =>
      (fun _ : Unit => G.spatial k (y i), fun _ : Unit => G.spatial l (y j))) :=
    (Measurable.of_eval (fun _ : Unit => (G.spatial_measurable k).comp (measurable_pi_apply i))).prodMk
      (Measurable.of_eval (fun _ : Unit => (G.spatial_measurable l).comp (measurable_pi_apply j)))
  filter_upwards [h] with p hp
  calc
    _ = ((conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y => (fun _ : Unit => G.spatial k (y i), fun _ : Unit => G.spatial l (y j)))).map F := by
      rw [Measure.map_map hF hO]
      rfl
    _ = ((Measure.pi (fun _ : Unit => conditionalLaw μ π (G.parameter_spatial k (p i)))).prod
        (Measure.pi (fun _ : Unit => conditionalLaw μ π (G.parameter_spatial l (p j))))).map F := by
      rw [hp]
    _ = _ := ((measurePreserving_eval _ ()).prod (measurePreserving_eval _ ())).map_eq

theorem single_pair_full_law
    (hdisjoint : AbsoluteDistalDisjointnessPrinciple (B × (Fin 2 → X)) (I → B) B)
    (k l : Option ι) (i : I)
    (hpair : ∀ᵐ z ∂G.mass.map G.parameter,
      (conditionalLaw G.mass G.parameter z).map (fun y => (G.spatial k y, G.spatial l y)) =
        (conditionalLaw μ π (G.parameter_spatial k z)).prod
          (conditionalLaw μ π (G.parameter_spatial l z))) :
    ∀ᵐ p ∂ρ.map (parameterArray G.parameter),
      (conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y => (G.spatial k (y i), G.spatial l (y i))) =
        (conditionalLaw μ π (G.parameter_spatial k (p i))).prod
          (conditionalLaw μ π (G.parameter_spatial l (p i))) := by
  let r : Fin 2 → Option ι := ![k, l]
  let e : (Fin 2 → X) ≃ᵐ X × X := MeasurableEquiv.finTwoArrow
  have hr : ∀ᵐ z ∂G.mass.map G.parameter,
      (conditionalLaw G.mass G.parameter z).map (fun y n => G.spatial (r n) y) =
        Measure.pi (fun n => conditionalLaw μ π (G.parameter_spatial (r n) z)) := by
    filter_upwards [hpair] with z hz
    have hfamily : (fun n => conditionalLaw μ π (G.parameter_spatial (r n) z)) =
        ![conditionalLaw μ π (G.parameter_spatial k z),
          conditionalLaw μ π (G.parameter_spatial l z)] := by
      funext n
      fin_cases n <;> rfl
    calc
      _ = ((conditionalLaw G.mass G.parameter z).map
          (fun y => (G.spatial k y, G.spatial l y))).map e.symm := by
        rw [Measure.map_map e.symm.measurable
          ((G.spatial_measurable k).prodMk (G.spatial_measurable l))]
        congr 1
        funext y n
        fin_cases n <;> rfl
      _ = ((conditionalLaw μ π (G.parameter_spatial k z)).prod
          (conditionalLaw μ π (G.parameter_spatial l z))).map e.symm := by rw [hz]
      _ = _ := by
        rw [hfamily]
        exact (measurePreserving_finTwoArrow_vec _ _).symm.map_eq
  have h := single_group_full_law G ρ hmarg a ha hinv hD hπ R hT hfactor hmix
    hdisjoint r i hr
  filter_upwards [h] with p hp
  have hfamily : (fun n => conditionalLaw μ π (G.parameter_spatial (r n) (p i))) =
      ![conditionalLaw μ π (G.parameter_spatial k (p i)),
        conditionalLaw μ π (G.parameter_spatial l (p i))] := by
    funext n
    fin_cases n <;> rfl
  calc
    _ = ((conditionalLaw ρ (parameterArray G.parameter) p).map
        (fun y n => G.spatial (r n) (y i))).map e := by
      exact (Measure.map_map (μ := conditionalLaw ρ (parameterArray G.parameter) p)
        (f := fun y : I → Y => fun n : Fin 2 => G.spatial (r n) (y i))
        (g := e) e.measurable
        (Measurable.of_eval (fun n : Fin 2 => (G.spatial_measurable (r n)).comp
          (measurable_pi_apply i)))).symm
    _ = (Measure.pi (fun n => conditionalLaw μ π (G.parameter_spatial (r n) (p i)))).map e := by
      rw [hp]
    _ = _ := by
      rw [hfamily]
      exact (measurePreserving_finTwoArrow_vec _ _).map_eq

end LinearPointwiseFull.SelectedFullParameterLaws

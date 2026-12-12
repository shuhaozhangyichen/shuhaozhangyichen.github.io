import Lean

/-!
Inspect actual proof bodies of the project after the build. Follow only
references in definition and theorem values. Import lists, comments and
theorem statements alone cannot satisfy these checks. The transitive
axiom audit in FullCertificate.lean is a separate check.
-/
open Lean

private def readBodies : IO (NameMap ConstantInfo) := do
  let mut bodies := {}
  for file in ← System.FilePath.readDir "LinearPointwiseFull" do
    if file.path.extension != some "lean" then continue
    let base := (System.FilePath.mk ".lake/build/lib/lean" / file.path).withExtension "olean"
    let mut parts := #[base]
    for part in [".server", ".private"] do
      let path : System.FilePath := ⟨base.toString ++ part⟩
      if ← path.pathExists then parts := parts.push path
    let data ← readModuleDataParts parts
    for (mod, _) in data do
      for c in mod.constants do
        bodies := NameMap.insert bodies c.name c
  return bodies

private def reachable (bodies : NameMap ConstantInfo) (root : Name) : NameSet := Id.run do
  let mut todo := #[root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := bodies.find? n | continue
    let some v := c.value? (allowOpaque := true) | continue
    for m in v.getUsedConstants do
      if bodies.contains m then todo := todo.push m
  return seen

def main : IO Unit := do
  let bodies ← readBodies
  let common := [
    `LinearPointwiseFull.distalCharacteristicFactor,
    `LinearPointwiseFull.distalCharacteristic,
    `LinearPointwiseFull.CenteredPointwise.centeredUnitZero,
    `LinearPointwiseFull.RankBessel.HilbertBesselBound.sum_sq_starProjection_le,
    `LinearPointwiseFull.DiscreteMaximal.integral_signMax_tendsto_zero,
    `LinearPointwiseFull.DiscreteMaximal.integral_weightedMax_le_signMax,
    `LinearPointwiseFull.DiscreteSampling.selected_event_cost,
    `LinearPointwiseFull.DiscreteEnvelope.integral_system_envelope_tendsto_zero,
    `LinearPointwiseFull.SelectedIntegralConvergence.row_error_tendsto_zero,
    `LinearPointwiseFull.ResidueSquare.square_identity,
    `LinearPointwiseFull.ResidueBlocks.tendsto_sub_of_residues,
    `LinearPointwiseFull.ResiduePhase.finite_identity,
    `LinearPointwiseFull.DiscreteResidues.finite_identity,
    `LinearPointwiseFull.DiscreteResidues.avg_residues]
  let legacy := [
    `LinearPointwiseFull.LowRankProjection.spectral_meanSquare_tendsto_zero,
    `LinearPointwiseFull.SelectedWitnessTests.positive_upgraded_correlation,
    `LinearPointwiseFull.WeakMixingIdentification.weakMixingLimit_of_fullPointwise,
    `LinearPointwiseFull.Published.jackson_lipschitz_polynomial,
    `LinearPointwiseFull.Published.bergelson_weak_mixing_linear_L2]
  for (root, lastSteps) in [
      (`LinearPointwiseFull.mainTheorem,
       [`LinearPointwiseFull.PaperConclusion.ergodic_convergence,
        `LinearPointwiseFull.Published.donoso_sun_distal_pointwise]),
      (`LinearPointwiseFull.weakMixingLimit,
       [`LinearPointwiseFull.PaperConclusion.product_limit,
        `LinearPointwiseFull.weakMixing_distal_condExp])] do
    let used := reachable bodies root
    IO.println s!"{root}"
    for n in common ++ lastSteps do
      unless used.contains n do throw (IO.userError s!"{root} does not use {n}")
      IO.println s!"  uses {n}"
    for n in legacy do
      if used.contains n then throw (IO.userError s!"{root} still uses {n}")
      IO.println s!"  excludes {n}"
    if used.contains `LinearPointwiseFull.InitialSuspension.geometry then
      IO.println "  uses the initial suspension"

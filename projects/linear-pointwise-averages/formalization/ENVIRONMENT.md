# Reproducible development environment

This is an in-progress project for a full formalization. Setting up its
dependencies, compiling a target statement, and checking auxiliary results do
not establish the main pointwise convergence theorem.

## Fixed dependencies

| Component | Fixed version or revision |
|---|---|
| Lean | `leanprover/lean4:v4.35.0` |
| Lean compiler commit | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| lean-twocommuting | `2c01a4079a79bf59dd7c32906d2544c63aef011e` |

The two direct Git dependencies are fixed in `lakefile.toml`. Their transitive
dependencies are fixed in `lake-manifest.json` after dependency resolution.
The standalone four-lemma Lean 4.24.0 project is separate and remains unchanged.

The official Linux Lean archive is available at
<https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst>.
Its release digest is
`7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d` (SHA-256).
An `elan` installation can instead obtain the version specified by `lean-toolchain`.

## Setup and compilation

From this project directory, with the pinned Lean toolchain on `PATH`:

```sh
lake exe cache get Mathlib
lake env lean LinearPointwiseFull/MainStatement.lean
```

Preserve the committed manifest and its immutable dependency revisions. The cache command covers the full import closure used by this project.
The source of `lean-twocommuting` imports the complete `Mathlib` module in its
analytic sections. Replaying that upstream proof without modifying its sources
therefore requires the complete mathlib import closure:

```sh
lake exe cache get Mathlib
lake build TwoCommuting.Theorems
```

A successful upstream build must be followed by inspecting the axiom dependencies
of `pointwise_convergence_two_commuting` before treating it as a replayed input.
It covers two commuting transformations; it is not the arbitrary-order theorem
being developed in this project.

```sh
lake env lean checks/UpstreamAxiomCheck.lean
```

The dependency source trees, Lean installation, downloaded archives, and build
caches are local development resources. Reproducible distributions should retain
the toolchain pin, Lake configuration and lock file, project-owned source, and
actual check logs rather than bundling those large dependencies.

## Recorded environment checks

The setup and upstream replay were actually run with the versions above:

| Check | Observed result | Record |
|---|---|---|
| Official Lean release | Archive digest and compiler commit matched | `checks/toolchain_and_pins.log` |
| Dependency resolution | Exit 0; ten Git dependencies locked | `checks/dependency_setup.log`, `lake-manifest.json` |
| Initial main-statement import closure | 2597 cached files retrieved and decompressed; exit 0 | `checks/mainstatement_cache.log` |
| Initial main-statement compilation | Exit 0 | `checks/mainstatement_initial_compile.log` |
| Complete Mathlib import closure | 9031 cached files available; exit 0 | `checks/full_mathlib_cache.log` |
| TwoCommuting source replay | All nine analytic modules and the theorem entry compiled; exit 0 | `checks/twocommuting_build.log` |
| TwoCommuting axiom audit | Exactly `propext`, `Classical.choice`, `Quot.sound`; exit 0 | `checks/twocommuting_axioms.log` |

Mathlib's compiled dependencies were obtained from its official cache. The
pinned TwoCommuting proof sources were compiled locally without modifications;
both dependency checkouts remained clean. The imported theorem has its actual
probability-space, measure-preservation, commutation, exponent, and `MemLp`
hypotheses. It supplies the two-transformation input only.

None of these environment or upstream checks is a certificate of the new
arbitrary-order theorem. The separate exact-target acceptance check in
`checks/FullCertificate.lean` controls that claim.

## Integrated auxiliary snapshot, 2026-12-12

The actual unified check succeeded for 73 project Lean sources and 875 explicitly audited declarations. See `checks/auxiliary_status.json` and its recorded source hashes. No unexpected axioms were found; six precisely documented published inputs remain external mathematical axioms. This result is auxiliary-only. The exact full-target gate remains separate and must block a completed-verification release until both original target proofs exist.

# Reproducible Lean environment

This environment reproduces the complete main-theorem and weak-mixing certificates, relative to the explicitly registered published inputs. The recorded full acceptance check passed; its exact scope and source hashes are in [`checks/verification_status.json`](checks/verification_status.json).

## Fixed dependencies

| Component | Fixed version or revision |
|---|---|
| Lean | `leanprover/lean4:v4.35.0` |
| Lean compiler commit | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| lean-twocommuting | `2c01a4079a79bf59dd7c32906d2544c63aef011e` |

The direct Git dependencies are fixed in `lakefile.toml`; their transitive dependencies are fixed in `lake-manifest.json`. Retain both files when reproducing the certificate.

An `elan` installation can obtain the version specified by `lean-toolchain`. The [official Linux Lean archive](https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst) has SHA-256 digest `7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d`.

## Reproduce the complete certificate

Put the pinned Lean toolchain on `PATH`. From the repository root, enter the `formalization` directory and run:

```sh
cd projects/linear-pointwise-averages/formalization
lake exe cache get
python3 tools/sync_auxiliary.py --check
python3 tools/verify_auxiliary.py
python3 tools/verify_full.py
```

The cache command retrieves the complete Mathlib import closure used by this project. The synchronization check verifies that the source inventory, aggregate imports and public-declaration audit cover the current files. The auxiliary command builds and audits the project; the final command separately checks the exact original types of `LinearPointwiseFull.mainTheorem` and `LinearPointwiseFull.weakMixingLimit` and their transitive axiom dependencies.

A successful full check returns exit code `0` and status `complete_relative_to_published_inputs`. Its optional `--foundational` mode also rejects the registered external mathematical axioms; that stricter mode is not the certificate claimed here.

## Recorded results and scope

| Check | Recorded result | Evidence |
|---|---|---|
| Source coverage | 228 modules plus one aggregate entry point: 229 Lean source files | [Full acceptance report](checks/verification_status.json) |
| Public-declaration audit | 1992 named public declarations; 1993 axiom checks | [Whole-project report](checks/auxiliary_status.json) |
| Complete target check | Both original targets passed | [Final certificate output](checks/full_certificate.log) |
| Main-theorem external dependencies | 12 registered published inputs | [External input registry](EXTERNAL_INPUTS.json) |
| Weak-mixing formula external dependencies | 13 registered inputs, including Bergelson's L² theorem | [Dependency audit](audit/dependency_audit_20261212.md) |
| Proof escapes and unregistered axioms | None in the checked source | [Full acceptance report](checks/verification_status.json) |

The published inputs are explicit mathematical axioms whose proofs are not reconstructed here. The new argument leading to both targets has Lean proofs. The remaining logical axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The imported two-commuting theorem is replayed from its pinned Lean proof, with its original attribution and license. Its audit reports only the three standard logical axioms. The initial environment and upstream-build records remain available in `checks/toolchain_and_pins.log`, `checks/dependency_setup.log`, `checks/twocommuting_build.log`, and `checks/twocommuting_axioms.log`; these are historical setup records, while the full report above determines current completion.

## GitHub-hosted checks

The [Linear pointwise Lean checks workflow](https://github.com/shuhaozhangyichen/shuhaozhangyichen.github.io/actions/workflows/linear-pointwise-formalization.yml) reports results for individual commits. It runs the auxiliary audit and complete target certificate as separate jobs and uploads their check records. Consult that run's status and logs for its outcome; the committed records describe the source snapshot verified locally.

Lean installations, dependency checkouts and build caches are reproducible local resources. A source distribution needs the toolchain pin, Lake configuration and manifest, project-owned source, registry and check records; it need not bundle the compiled dependencies.

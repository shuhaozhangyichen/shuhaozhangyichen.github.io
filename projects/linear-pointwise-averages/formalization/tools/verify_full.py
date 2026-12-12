#!/usr/bin/env python3
"""Build proved modules and check the exact main targets.

Exit 0 is reserved for a complete certificate. Exit 2 means that the certificate
is not complete. A successful auxiliary build never makes this check pass.
Default mode permits only the explicitly registered, source-audited published
inputs as external mathematical axioms. The --foundational option rejects
those axioms. Only Python's standard library is required. No publication.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CHECKS = ROOT / "checks"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXTERNAL_SOURCE = "LinearPointwiseFull/ExternalPublished.lean"
TARGET_SOURCE = "LinearPointwiseFull/MainStatement.lean"
TARGET_SHA256 = "9e624c4ac0eb937e1a4377a2311aa5a36068d75123b621a89c3c61d9a767d06b"
EXPECTED_REVISIONS = {
    "mathlib": "56a005855ea17e0b0958f73ec801ae140b0a1679",
    "lean-twocommuting": "2c01a4079a79bf59dd7c32906d2544c63aef011e",
}
REQUIRED_CHECKED_INPUTS = {
    "LinearPointwiseFull.measurePreserving_integerIterate",
    "LinearPointwiseFull.ae_all_integer_translates_eq",
    "LinearPointwiseFull.multipleAverage_ae_eq_all_lengths",
    "LinearPointwiseFull.convergesAE_congr",
    "LinearPointwiseFull.convergesAE_of_pointwise_difference",
    "LinearPointwiseFull.integerIterate_eq_zpow",
    "LinearPointwiseFull.integerIterate_add",
    "LinearPointwiseFull.integerIterate_commute",
    "LinearPointwiseFull.iterate_integerIterate",
    "pointwise_convergence_two_commuting",
    "LinearPointwiseFull.signed_bilinear_convergence",
    "LinearPointwiseFull.signed_single_convergence",
    "LinearPointwiseFull.GramEstimate.trace_mul_re_nonneg",
    "LinearPointwiseFull.GramEstimate.trace_mul_re_le_of_posSemidef_sub",
    "LinearPointwiseFull.GramEstimate.finite_gram_residual_bound",
    "LinearPointwise.existsLeastIndex",
    "LinearPointwise.existsGreatestBoundedIndex",
    "LinearPointwise.existsExtremalWitness",
    "LinearPointwise.noWitnessOfExtremalUpgrade",
}


def lean_code_only(text: str) -> str:
    """Erase nested Lean comments and strings before checking forbidden terms."""
    out = []
    i = depth = 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(" ")
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def run_step(lake: str, name: str, args: list[str]) -> dict:
    command = [lake, *args]
    print(f"Running {name}", flush=True)
    with (CHECKS / f"{name}.log").open("w", encoding="utf-8") as log:
        proc = subprocess.run(command, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
    path = CHECKS / f"{name}.log"
    output = path.read_text(encoding="utf-8")
    if name in {"project_build", "auxiliary_project_build"}:
        # Lean's "Try this" diagnostics include trailing spaces on some lines.
        output = re.sub(r"[ \t]+(?=\n)", "", output)
        path.write_text(output, encoding="utf-8")
    return {"name": name, "command": ["lake", *args], "exit_code": proc.returncode,
            "log": f"checks/{name}.log", "output": output}


def external_declarations(source: str) -> dict[str, str]:
    """Fingerprint each fully qualified axiom declaration, excluding comments."""
    code = lean_code_only(source)
    starts = list(re.finditer(r"(?m)^axiom\s+([A-Za-z_][A-Za-z_0-9.]*)", code))
    declarations = {}
    for i, match in enumerate(starts):
        stop = starts[i + 1].start() if i + 1 < len(starts) else len(code)
        declaration = " ".join(code[match.start():stop].split())
        declarations[match.group(1)] = hashlib.sha256(declaration.encode()).hexdigest()
    return declarations


def axiom_report(output: str, approved: set[str]) -> dict:
    parsed = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
        parsed[name] = [x.strip() for x in body.split(",") if x.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        parsed[name] = []
    unexpected = {name: [a for a in axioms if a not in ALLOWED_AXIOMS | approved]
                  for name, axioms in parsed.items()}
    published = {name: [a for a in axioms if a in approved]
                 for name, axioms in parsed.items()}
    return {"theorems": parsed,
            "published_dependencies": {k: v for k, v in published.items() if v},
            "unexpected_axioms": {k: v for k, v in unexpected.items() if v}}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--foundational", action="store_true",
                        help="reject even registered published mathematical axioms")
    args = parser.parse_args()
    CHECKS.mkdir(exist_ok=True)
    report = {
        "checked_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "status": "blocked",
        "verification_mode": "foundational" if args.foundational else "relative_to_published_inputs",
        "main_theorem_formalized": False,
        "weak_mixing_limit_formalized": False,
        "distal_characteristic_formalized": False,
        "proof_route_checked": False,
        "public_release_allowed_by_this_check": False,
        "reasons": [],
        "steps": [],
    }
    report["check_sha256"] = {
        name: hashlib.sha256((CHECKS / name).read_bytes()).hexdigest()
        for name in ("FullCertificate.lean", "VerifiedModules.lean", "ProofRoute.lean")
    }
    approved: set[str] = set()
    registry_path = ROOT / "EXTERNAL_INPUTS.json"
    registry = {}
    if not registry_path.exists():
        report["reasons"].append("Published-input registry is missing.")
    else:
        registry = json.loads(registry_path.read_text(encoding="utf-8"))
        actual = external_declarations((ROOT / EXTERNAL_SOURCE).read_text(encoding="utf-8"))
        entries = registry.get("inputs", [])
        registered = {entry["lean_name"]: entry for entry in entries}
        if len(registered) != len(entries):
            report["reasons"].append("Published-input registry contains duplicate names.")
        if set(actual) != set(registered):
            report["reasons"].append("Declared and registered published inputs differ.")
        for name, fingerprint in actual.items():
            entry = registered.get(name, {})
            if (entry.get("declaration_sha256") != fingerprint
                    or entry.get("source_file") != EXTERNAL_SOURCE
                    or entry.get("publication_status") != "published"
                    or entry.get("source_audit_status") != "checked"
                    or not entry.get("citation") or not entry.get("urls")
                    or not entry.get("theorem_location") or not entry.get("specialization")):
                report["reasons"].append(f"Unapproved or changed published input: {name}.")
        approved = set(registered) if not args.foundational else set()
        report["registered_published_inputs"] = {
            name: {k: entry.get(k) for k in
                   ["id", "citation", "theorem_location", "declaration_sha256"]}
            for name, entry in registered.items()}
    lake = shutil.which("lake")
    if not lake:
        report["reasons"].append("Lake is not on PATH. Install the pinned Lean toolchain first.")
    else:
        version = run_step(lake, "lean_version", ["env", "lean", "--version"])
        report["steps"].append({k: v for k, v in version.items() if k != "output"})
        report["lean_version"] = version["output"].strip()
        if version["exit_code"] or "4.35.0" not in version["output"]:
            report["reasons"].append("The actual Lean compiler is not the pinned version 4.35.0.")

    manifest_path = ROOT / "lake-manifest.json"
    if not manifest_path.exists():
        report["reasons"].append("Dependency lockfile is missing; run lake update.")
    else:
        manifest = json.loads(manifest_path.read_text())
        revisions = {p["name"].strip("«»"): p.get("rev") for p in manifest.get("packages", [])}
        report["dependency_revisions"] = revisions
        for package, expected in EXPECTED_REVISIONS.items():
            if revisions.get(package) != expected:
                report["reasons"].append(f"Dependency pin mismatch: {package}.")

    owned = sorted((ROOT / "LinearPointwiseFull").rglob("*.lean")) + [ROOT / "LinearPointwiseFull.lean"]
    report["source_sha256"] = {}
    for path in owned:
        if not path.exists():
            continue
        source = path.read_text()
        rel = str(path.relative_to(ROOT))
        report["source_sha256"][rel] = hashlib.sha256(source.encode()).hexdigest()
        if rel == TARGET_SOURCE and report["source_sha256"][rel] != TARGET_SHA256:
            report["reasons"].append("The audited exact target definitions have changed.")
        code = lean_code_only(source)
        terms = sorted(set(re.findall(r"\b(?:sorry|admit|sorryAx|native_decide)\b", code)))
        if re.search(r"\baxiom\b", code) and (rel != EXTERNAL_SOURCE or args.foundational):
            terms.append("unapproved axiom")
        if rel == EXTERNAL_SOURCE:
            count = len(re.findall(r"\baxiom\b", code))
            if count != len(external_declarations(source)):
                terms.append("unrecognized axiom declaration")
        if terms:
            report["reasons"].append(f"Unacceptable proof escape in {rel}: {', '.join(terms)}.")

    if not report["reasons"]:
        module_targets = [str(p.relative_to(ROOT).with_suffix("")).replace("/", ".")
                          for p in owned if p.exists()]
        build = run_step(lake, "project_build", ["build", *module_targets])
        report["steps"].append({k: v for k, v in build.items() if k != "output"})
        if build["exit_code"]:
            report["reasons"].append("The project does not build.")
        else:
            partial = run_step(lake, "verified_module_axioms", ["env", "lean", "checks/VerifiedModules.lean"])
            report["steps"].append({k: v for k, v in partial.items() if k != "output"})
            report["verified_modules"] = axiom_report(partial["output"], approved)
            explicit_checks = set(re.findall(r"(?m)^#print axioms\s+([^\s]+)",
                (CHECKS / "VerifiedModules.lean").read_text(encoding="utf-8")))
            if (partial["exit_code"] or report["verified_modules"]["unexpected_axioms"]
                    or not (REQUIRED_CHECKED_INPUTS | explicit_checks).issubset(
                        report["verified_modules"]["theorems"])):
                report["reasons"].append("The auxiliary or imported input axiom audit failed.")
            certificate = run_step(lake, "full_certificate", ["env", "lean", "checks/FullCertificate.lean"])
            report["steps"].append({k: v for k, v in certificate.items() if k != "output"})
            report["certificate_axioms"] = axiom_report(certificate["output"], approved)
            names = report["certificate_axioms"]["theorems"]
            required = {"LinearPointwiseFull." + n for n in (
                "mainTheorem", "weakMixingLimit", "distalCharacteristicFactor",
                "distalCharacteristic", "distalFactor_maximal", "DiscreteMaximal.weighted_maximal",
                "DiscreteMaximal.signMax_isGreatest", "DiscreteSampling.selected_event_cost",
                "DiscreteResidues.extract_positive_residue", "ResidueSquare.square_identity",
            )}
            if certificate["exit_code"] or not required.issubset(names):
                report["reasons"].append("A required exact statement or a supporting axiom check failed.")
            if report["certificate_axioms"]["unexpected_axioms"]:
                report["reasons"].append("The main certificate depends on unapproved axioms.")
            legacy_inputs = {"LinearPointwiseFull.Published." + n for n in (
                "jackson_lipschitz_polynomial", "bergelson_weak_mixing_linear_L2")}
            for name in sorted(required):
                if set(names.get(name, [])) != set(
                        report["verified_modules"]["theorems"].get(name, [])):
                    report["reasons"].append(f"Inconsistent independent axiom lists for {name}.")
                if legacy_inputs.intersection(names.get(name, [])):
                    report["reasons"].append(f"Unexpected legacy dependency in {name}.")
            route = run_step(lake, "proof_route", ["env", "lean", "--run", "checks/ProofRoute.lean"])
            report["steps"].append({k: v for k, v in route.items() if k != "output"})
            report["proof_route_checked"] = route["exit_code"] == 0
            if route["exit_code"]:
                report["reasons"].append("The compiled proofs failed the proof route check.")
            if not report["reasons"]:
                published_used = report["certificate_axioms"]["published_dependencies"]
                status = "complete_relative_to_published_inputs" if published_used else "complete_foundational"
                report.update(status=status, main_theorem_formalized=True,
                              weak_mixing_limit_formalized=True, distal_characteristic_formalized=True,
                              public_release_allowed_by_this_check=True)

    (CHECKS / "verification_status.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({k: report[k] for k in ["status", "main_theorem_formalized",
          "weak_mixing_limit_formalized", "distal_characteristic_formalized",
          "proof_route_checked", "public_release_allowed_by_this_check", "reasons"]},
          indent=2, ensure_ascii=False))
    return 0 if report["status"].startswith("complete_") else 2


if __name__ == "__main__":
    sys.exit(main())

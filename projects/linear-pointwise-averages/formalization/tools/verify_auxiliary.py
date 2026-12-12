#!/usr/bin/env python3
"""Check the current auxiliary Lean modules; never certify the main theorem."""
from __future__ import annotations

import datetime as dt
import hashlib
import json
import re
import shutil

from verify_full import (
    ROOT, CHECKS, EXPECTED_REVISIONS, REQUIRED_CHECKED_INPUTS, TARGET_SOURCE,
    TARGET_SHA256, EXTERNAL_SOURCE, lean_code_only, external_declarations,
    run_step, axiom_report,
)
from sync_auxiliary import coverage, InventoryError


def main() -> int:
    CHECKS.mkdir(exist_ok=True)
    report = {
        "checked_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "status": "auxiliary_check_failed",
        "scope": "auxiliary modules only",
        "full_certificate_checked_by_this_script": False,
        "main_theorem_claimed": False,
        "reasons": [],
        "steps": [],
    }
    approved = set()
    coverage_report = None
    try:
        coverage_report = coverage()
        report["source_coverage"] = coverage_report
        if coverage_report["missing_imports"] or coverage_report["missing_public_declarations"]:
            report["reasons"].append(
                "Owned public source coverage is stale; run python3 tools/sync_auxiliary.py --write."
            )
    except (OSError, InventoryError) as error:
        report["reasons"].append(f"Public-declaration inventory error: {error}")
    try:
        registry = json.loads((ROOT / "EXTERNAL_INPUTS.json").read_text())
        declared = external_declarations((ROOT / EXTERNAL_SOURCE).read_text())
        inputs = registry["inputs"]
        registered = {entry["lean_name"]: entry for entry in inputs}
        if len(inputs) != len(registered) or set(declared) != set(registered):
            report["reasons"].append("External input declarations and registry differ.")
        for name, digest in declared.items():
            entry = registered.get(name, {})
            if (
                entry.get("declaration_sha256") != digest
                or entry.get("source_file") != EXTERNAL_SOURCE
                or entry.get("publication_status") != "published"
                or entry.get("source_audit_status") != "checked"
                or not all(entry.get(k) for k in
                           ("citation", "urls", "theorem_location", "specialization"))
            ):
                report["reasons"].append(f"Unapproved or changed external input: {name}")
        approved = set(registered)
        manifest = json.loads((ROOT / "lake-manifest.json").read_text())
        revisions = {
            entry["name"].strip("«»"): entry.get("rev")
            for entry in manifest.get("packages", [])
        }
        report["dependency_revisions"] = revisions
        for name, expected in EXPECTED_REVISIONS.items():
            if revisions.get(name) != expected:
                report["reasons"].append(f"Wrong dependency pin: {name}")
    except (OSError, KeyError, ValueError) as error:
        report["reasons"].append(f"Registry or lockfile error: {error}")

    owned = sorted((ROOT / "LinearPointwiseFull").rglob("*.lean"))
    owned.append(ROOT / "LinearPointwiseFull.lean")
    report["source_sha256"] = {}
    for path in owned:
        source = path.read_text()
        rel = str(path.relative_to(ROOT))
        digest = hashlib.sha256(source.encode()).hexdigest()
        report["source_sha256"][rel] = digest
        if rel == TARGET_SOURCE and digest != TARGET_SHA256:
            report["reasons"].append("The exact main-target definitions changed.")
        code = lean_code_only(source)
        escapes = sorted(set(re.findall(r"\b(?:sorry|admit|sorryAx|native_decide)\b", code)))
        if re.search(r"\baxiom\b", code) and rel != EXTERNAL_SOURCE:
            escapes.append("unregistered axiom")
        if rel == EXTERNAL_SOURCE and len(re.findall(r"\baxiom\b", code)) != len(external_declarations(source)):
            escapes.append("unrecognized external axiom declaration")
        if escapes:
            report["reasons"].append(f"Proof escape in {rel}: {', '.join(escapes)}")

    lake = shutil.which("lake")
    if lake is None:
        report["reasons"].append("The pinned Lean/Lake toolchain is unavailable.")
    else:
        version = run_step(lake, "auxiliary_lean_version", ["env", "lean", "--version"])
        report["steps"].append({k: v for k, v in version.items() if k != "output"})
        if version["exit_code"] or "4.35.0" not in version["output"]:
            report["reasons"].append("The actual compiler is not Lean 4.35.0.")

    if not report["reasons"]:
        targets = [str(p.relative_to(ROOT).with_suffix("")).replace("/", ".") for p in owned]
        build = run_step(lake, "auxiliary_project_build", ["build", *targets])
        report["steps"].append({k: v for k, v in build.items() if k != "output"})
        if build["exit_code"]:
            report["reasons"].append("An auxiliary module did not compile.")
        else:
            audit = run_step(lake, "auxiliary_axioms",
                             ["env", "lean", "checks/VerifiedModules.lean"])
            report["steps"].append({k: v for k, v in audit.items() if k != "output"})
            axioms = axiom_report(audit["output"], approved)
            report["axiom_audit"] = axioms
            explicit = set(re.findall(
                r"(?m)^#print axioms\s+([^\s]+)",
                (CHECKS / "VerifiedModules.lean").read_text(),
            ))
            expected = REQUIRED_CHECKED_INPUTS | explicit
            if coverage_report is not None:
                expected.update(coverage_report["expected_audits"])
            missing = expected - set(axioms["theorems"])
            if audit["exit_code"] or axioms["unexpected_axioms"] or missing:
                report["reasons"].append("The auxiliary axiom audit is incomplete or failed.")
                report["missing_audits"] = sorted(missing)
            else:
                report["status"] = "verified_auxiliary_only"

    (CHECKS / "auxiliary_status.json").write_text(
        json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    )
    print(json.dumps({
        "status": report["status"],
        "scope": report["scope"],
        "main_theorem_claimed": False,
        "reasons": report["reasons"],
    }, ensure_ascii=False, indent=2))
    return 0 if report["status"] == "verified_auxiliary_only" else 2


if __name__ == "__main__":
    raise SystemExit(main())

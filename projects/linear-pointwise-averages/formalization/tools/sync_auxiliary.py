#!/usr/bin/env python3
"""Synchronize auxiliary imports and named-public-declaration axiom checks.

This is a source inventory, not a Lean certificate. It never runs the main
certificate gate. Existing hand-written imports and #print axioms commands
are preserved; only explicitly marked generated blocks are replaced. Lean
subsequently validates every generated name and checks its actual axioms.

The inventory tracks namespace, section, mutual, public/private section,
attributes, declaration modifiers, and root-qualified declaration names.
Compiler-generated constructors/projections/equation lemmas are not invented
by this source reader; their parent declarations and every explicitly named
source declaration are audited. Unsupported declaration-producing syntax
fails closed instead of silently reducing coverage.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

from verify_full import ROOT, CHECKS, REQUIRED_CHECKED_INPUTS, lean_code_only

IMPORT_BEGIN = "-- BEGIN GENERATED AUXILIARY IMPORTS"
IMPORT_END = "-- END GENERATED AUXILIARY IMPORTS"
AUDIT_BEGIN = "-- BEGIN GENERATED PUBLIC DECLARATION AUDITS"
AUDIT_END = "-- END GENERATED PUBLIC DECLARATION AUDITS"
DECL_WORDS = "def|theorem|lemma|abbrev|opaque|axiom|constant|instance|structure|inductive|class"
MOD_WORDS = "public|private|protected|noncomputable|unsafe|partial"
HEAD = re.compile(rf"^\s*((?:(?:{MOD_WORDS})\s+)*)({DECL_WORDS}|namespace|section|end|mutual)\b(.*)$")
IDENT = re.compile(r"(?:«[^»]+»|[^\s.:()\[\]{}:=,;]+)(?:\.(?:«[^»]+»|[^\s.:()\[\]{}:=,;]+))*")
PRINT_AXIOMS = re.compile(r"(?m)^\s*#print\s+axioms\s+([^\s]+)")
IMPORT = re.compile(r"(?m)^\s*(?:public\s+)?import\s+([^\s]+)\s*$")


class InventoryError(ValueError):
    pass


@dataclass(frozen=True)
class Declaration:
    name: str
    kind: str
    module: str
    source: str
    line: int


@dataclass
class Scope:
    kind: str
    label: str
    qualified: str
    namespace_before: str
    public_before: bool


def erase_attributes(code: str) -> str:
    """Erase balanced @[...] blocks while retaining source line numbers."""
    chars = list(code)
    i = 0
    while i < len(code):
        if not code.startswith("@[", i):
            i += 1
            continue
        start, depth = i, 1
        i += 2
        while i < len(code) and depth:
            depth += (code[i] == "[") - (code[i] == "]")
            i += 1
        if depth:
            raise InventoryError("Unclosed declaration attribute")
        for j in range(start, i):
            if chars[j] != "\n":
                chars[j] = " "
    return "".join(chars)


def qualify(namespace: str, name: str) -> str:
    if name.startswith("_root_."):
        return name[len("_root_."):]
    return f"{namespace}.{name}" if namespace else name


def first_identifier(text: str) -> str | None:
    match = IDENT.match(text.lstrip())
    return match.group(0) if match else None


def parse_source(source: str, module: str, path: str) -> list[Declaration]:
    code = erase_attributes(lean_code_only(source))
    public = not bool(re.search(r"(?m)^\s*module\s*$", code))
    namespace = ""
    stack: list[Scope] = []
    declarations = []
    for line_number, line in enumerate(code.splitlines(), 1):
        text = line.strip()
        if not text:
            continue
        # Command-scoped wrappers may share a line with the declaration.
        if re.match(r"^(?:open|omit|include|set_option|variable)\b", text) and " in " in text:
            text = text.rsplit(" in ", 1)[1].lstrip()
        if re.match(r"^(?:alias|export|macro|syntax|elab|initialize|builtin_initialize|axioms|constants)\b", text):
            raise InventoryError(f"{path}:{line_number}: unsupported declaration-producing command: {text}")
        match = HEAD.match(text)
        if not match:
            continue
        modifiers, kind, tail = match.groups()
        mods = modifiers.split()
        tail = tail.strip()
        if kind in {"namespace", "section", "mutual"}:
            label = first_identifier(tail) or ""
            if kind == "namespace" and not label:
                raise InventoryError(f"{path}:{line_number}: namespace without a name")
            qualified = qualify(namespace, label) if kind == "namespace" else label
            stack.append(Scope(kind, label, qualified, namespace, public))
            if kind == "namespace":
                namespace = qualified
            if "public" in mods:
                public = True
            elif "private" in mods:
                public = False
            continue
        if kind == "end":
            if not stack:
                raise InventoryError(f"{path}:{line_number}: end without a matching scope")
            label = first_identifier(tail) or ""
            frame = stack.pop()
            if label and label not in {frame.label, frame.qualified}:
                raise InventoryError(f"{path}:{line_number}: end {label!r} closes {frame.kind} {frame.label!r}")
            namespace, public = frame.namespace_before, frame.public_before
            continue
        if kind == "class" and re.match(r"^(?:inductive|structure)\b", tail):
            class_kind, tail = tail.split(None, 1)
            kind = f"class {class_kind}"
        if kind == "instance" and tail.startswith("("):
            priority = re.match(r"^\(\s*priority\s*:=.*?\)\s*", tail)
            if priority:
                tail = tail[priority.end():]
        name = first_identifier(tail)
        effective_public = "public" in mods or (public and "private" not in mods)
        if name is None or name == "_":
            if effective_public:
                raise InventoryError(f"{path}:{line_number}: anonymous/multiline public {kind}; name it explicitly for source coverage")
            continue
        if effective_public:
            declarations.append(Declaration(qualify(namespace, name), kind, module, path, line_number))
    unclosed = [s for s in stack if s.kind != "section"]
    if unclosed:
        raise InventoryError(f"{path}: unclosed scopes: {[(s.kind, s.label) for s in unclosed]}")
    return declarations


def without_generated(text: str, begin: str, end: str) -> str:
    if begin not in text and end not in text:
        return text
    if text.count(begin) != 1 or text.count(end) != 1:
        raise InventoryError(f"Malformed generated block markers {begin!r}")
    start, stop = text.index(begin), text.index(end)
    if stop < start:
        raise InventoryError(f"Reversed generated block markers {begin!r}")
    stop += len(end)
    trailing = re.match(r"(?:[ \t]*\r?\n)+", text[stop:])
    if trailing:
        stop += trailing.end()
    return text[:start] + text[stop:]


def inventory(root: Path = ROOT) -> dict:
    modules = []
    declarations = []
    hashes = {}
    for path in sorted((root / "LinearPointwiseFull").rglob("*.lean")):
        rel = path.relative_to(root).as_posix()
        module = rel[:-5].replace("/", ".")
        source = path.read_text(encoding="utf-8")
        modules.append(module)
        hashes[rel] = hashlib.sha256(source.encode()).hexdigest()
        declarations.extend(parse_source(source, module, rel))
    names = [d.name for d in declarations]
    if len(names) != len(set(names)):
        repeated = sorted(n for n in set(names) if names.count(n) > 1)
        raise InventoryError(f"Duplicate public declaration names: {repeated}")
    return {"scope": "named public source declarations; auxiliary only",
            "modules": modules, "source_sha256": hashes,
            "declarations": [asdict(d) for d in declarations]}


def generated_texts(root: Path = ROOT) -> tuple[dict, str, str]:
    data = inventory(root)
    root_path = root / "LinearPointwiseFull.lean"
    old_root = root_path.read_text(encoding="utf-8")
    base_root = without_generated(old_root, IMPORT_BEGIN, IMPORT_END)
    existing_imports = set(IMPORT.findall(lean_code_only(base_root)))
    missing_imports = [m for m in data["modules"] if m not in existing_imports]
    block = IMPORT_BEGIN + "\n" + "".join(f"public import {m}\n" for m in missing_imports) + IMPORT_END + "\n\n"
    # Preserve the original import block, declarations, comments and status text.
    if IMPORT_BEGIN in old_root:
        at = old_root.index(IMPORT_BEGIN)
        # The prefix is unchanged by removal of its one generated block.
        new_root = base_root[:at] + block + base_root[at:]
    else:
        matches = list(IMPORT.finditer(lean_code_only(base_root)))
        if not matches:
            raise InventoryError("Root module has no import insertion point")
        # Comment erasure preserves line structure, but not all byte offsets.
        lines = base_root.splitlines(keepends=True)
        last_import_line = max(i for i, line in enumerate(lines) if re.match(r"^\s*(?:public\s+)?import\s+", line))
        at = sum(map(len, lines[:last_import_line + 1]))
        new_root = base_root[:at].rstrip() + "\n\n" + block + base_root[at:].lstrip("\n")
    audit_path = root / "checks/VerifiedModules.lean"
    old_audit = audit_path.read_text(encoding="utf-8")
    base_audit = without_generated(old_audit, AUDIT_BEGIN, AUDIT_END)
    manual = set(PRINT_AXIOMS.findall(lean_code_only(base_audit)))
    if not REQUIRED_CHECKED_INPUTS.issubset(manual):
        raise InventoryError("Existing required imported-input axiom checks must be retained")
    lines = [AUDIT_BEGIN, "-- Generated by tools/sync_auxiliary.py; Lean validates every name."]
    last_module = None
    for decl in data["declarations"]:
        if decl["name"] in manual:
            continue
        if decl["module"] != last_module:
            lines += ["", "-- " + decl["module"]]
            last_module = decl["module"]
        lines.append("#print axioms " + decl["name"])
    lines += [AUDIT_END, ""]
    new_audit = base_audit.rstrip() + "\n\n" + "\n".join(lines)
    expected = manual | {d["name"] for d in data["declarations"]}
    data.update({"manual_audits_preserved": len(manual), "expected_audit_count": len(expected),
                 "expected_audits": sorted(expected),
                 "module_count": len(data["modules"]), "declaration_count": len(data["declarations"])})
    return data, new_root, new_audit


def coverage(root: Path = ROOT) -> dict:
    """Check actual current source coverage without modifying any files."""
    data = inventory(root)
    root_text = (root / "LinearPointwiseFull.lean").read_text(encoding="utf-8")
    audit_text = (root / "checks/VerifiedModules.lean").read_text(encoding="utf-8")
    imports = set(IMPORT.findall(lean_code_only(root_text)))
    audits = set(PRINT_AXIOMS.findall(lean_code_only(audit_text)))
    required = {d["name"] for d in data["declarations"]} | REQUIRED_CHECKED_INPUTS
    return {"module_count": len(data["modules"]), "declaration_count": len(data["declarations"]),
            "audit_count": len(audits), "expected_audits": sorted(required | audits),
            "missing_imports": sorted(set(data["modules"]) - imports),
            "missing_public_declarations": sorted(required - audits)}


def self_test() -> None:
    # Different namespace/section names are intentional: a flat namespace
    # regex would assign wrong names after each end command in this fixture.
    fixture = '''module
@[expose] public section
namespace Outer
section Variables
@[simp] theorem first : True := by trivial
namespace Inner
noncomputable def helper : Nat := 0
private theorem hidden : True := by trivial
@[simp,
  reducible] abbrev visible : Nat := 1
end Inner
end Variables
protected theorem second : True := by trivial
private section Hidden
public theorem _root_.Elsewhere.kept : True := by trivial
def omitted : Nat := 0
end Hidden
instance (priority := low) named : Inhabited Nat := ⟨0⟩
end Outer
'''
    got = [d.name for d in parse_source(fixture, "Fixture", "fixture.lean")]
    assert got == ["Outer.first", "Outer.Inner.helper", "Outer.Inner.visible", "Outer.second", "Elsewhere.kept", "Outer.named"], got
    assert [d.name for d in parse_source('namespace A\nsection B\nlemma c : True := by trivial\nend B\nend A\n', "F", "F")] == ["A.c"]
    for invalid in ["module\npublic section\ninstance : Inhabited Nat := ⟨0⟩\n", "namespace A\nend B\n"]:
        try:
            parse_source(invalid, "F", "F")
        except InventoryError:
            pass
        else:
            raise AssertionError("Invalid inventory input was silently accepted")
    with tempfile.TemporaryDirectory(prefix="lean-audit-scope-") as tmp:
        root = Path(tmp)
        (root / "LinearPointwiseFull").mkdir()
        (root / "checks").mkdir()
        (root / "LinearPointwiseFull/A.lean").write_text(fixture)
        (root / "LinearPointwiseFull/B.lean").write_text("module\npublic section\ndef b : Nat := 0\n")
        (root / "LinearPointwiseFull.lean").write_text("module\n\npublic import LinearPointwiseFull.A\n\npublic section\n/-! Status retained. -/\n")
        manual = "import LinearPointwiseFull\n\n" + "".join("#print axioms " + n + "\n" for n in sorted(REQUIRED_CHECKED_INPUTS))
        (root / "checks/VerifiedModules.lean").write_text(manual)
        data, imports, audit = generated_texts(root)
        (root / "LinearPointwiseFull.lean").write_text(imports)
        (root / "checks/VerifiedModules.lean").write_text(audit)
        data2, imports2, audit2 = generated_texts(root)
        assert (imports, audit) == (imports2, audit2), "Generated blocks are not idempotent"
        assert all(line in audit for line in manual.splitlines()), "A legacy audit was removed"
        cov = coverage(root)
        assert not cov["missing_imports"] and not cov["missing_public_declarations"], cov


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true", help="write generated import/check blocks and source inventory")
    group.add_argument("--check", action="store_true", help="fail if current imports or audits omit source declarations")
    parser.add_argument("--self-test", action="store_true", help="validate scope/visibility parsing before inventory")
    args = parser.parse_args()
    try:
        if args.self_test:
            self_test()
        if args.check:
            result = coverage()
            print(json.dumps(result, ensure_ascii=False, indent=2))
            return 2 if result["missing_imports"] or result["missing_public_declarations"] else 0
        data, root_text, audit_text = generated_texts()
        changes = []
        for path, text in [(ROOT / "LinearPointwiseFull.lean", root_text), (CHECKS / "VerifiedModules.lean", audit_text)]:
            if path.read_text(encoding="utf-8") != text:
                changes.append(path.relative_to(ROOT).as_posix())
                if args.write:
                    path.write_text(text, encoding="utf-8")
        if args.write:
            (CHECKS / "public_declaration_inventory.json").write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(json.dumps({"mode": "write" if args.write else "dry_run", "changed_files": changes,
                          "module_count": data["module_count"], "declaration_count": data["declaration_count"],
                          "manual_audits_preserved": data["manual_audits_preserved"],
                          "expected_audit_count": data["expected_audit_count"],
                          "main_theorem_claimed": False}, ensure_ascii=False, indent=2))
        return 0
    except (OSError, InventoryError) as error:
        print(json.dumps({"status": "inventory_failed", "reason": str(error), "main_theorem_claimed": False}, ensure_ascii=False, indent=2))
        return 2


if __name__ == "__main__":
    sys.exit(main())

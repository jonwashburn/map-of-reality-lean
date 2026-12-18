#!/usr/bin/env python3
"""Check that this repository contains exactly what its manifest declares.

Inspects the source tree without needing a Lean build:
  * the set of files is strictly the fixed project files plus the exact Lean
    modules listed in `manifest.json`;
  * every module's SHA-256 hash and line count match `manifest.json`, and no
    square ID is claimed by more than one module;
  * `lakefile.lean` declares an explicit `roots := #[ ... ]` list matching
    `manifest.json` with zero wildcard globs, `autoImplicit = false`, and
    `warningAsError = true`;
  * every library Lean file imports only Mathlib, Std, Batteries, or Init
    (`import Lean` is permitted only in `scripts/audit_module.lean`);
  * no library Lean code contains `sorry`, `admit`, `sorryAx`, `native_decide`,
    `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `extern`, or
    `*_hypothesis` stubs;
  * every square ID belongs to the pure-physics/math domain allowlist
    (`F, S, Q, E, P, A, M, T, L, G`);
  * no file contains machine-local paths, home-relative paths, IPv4 addresses,
    email addresses, em dashes, or links outside the approved host/path list.

Maintainers can pass `--deny-file FILE` with extra regexes (one per line).
Run `--selftest` to verify that every check rejects planted violations.
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path
from urllib.parse import urlparse

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "manifest.json"

PROJECT_FILES = {
    ".gitignore",
    ".github/workflows/verify.yml",
    "LICENSE",
    "README.md",
    "lake-manifest.json",
    "lakefile.lean",
    "lean-toolchain",
    "manifest.json",
    "scripts/airlock_lint.py",
    "scripts/audit_axioms.py",
    "scripts/audit_module.lean",
}
SKIP_DIRS = {".git", ".lake", "__pycache__"}
IGNORED_FILES = {"VERIFY_RECEIPT.md"}

ALLOWED_DOMAINS = {"F", "S", "Q", "E", "P", "A", "M", "T", "L", "G"}

ALLOWED_URL_RULES: list[tuple[str, str | None]] = [
    ("github.com", "/leanprover-community"),
    ("github.com", "/leanprover"),
    ("github.com", "/jonwashburn/map-of-reality-lean"),
    ("github.com", "/jonwashburn/recognition-physics"),
    ("github.com", "/jonwashburn/computations"),
    ("raw.githubusercontent.com", "/jonwashburn/map-of-reality-lean"),
    ("raw.githubusercontent.com", "/leanprover/elan"),
    ("lean-lang.org", None),
    ("leanprover-community.github.io", None),
    ("www.apache.org", None),
    ("recognitionphysics.org", None),
]

SLASH = "/"
TEXT_RULES = [
    ("machine-local path", re.compile(SLASH + r"(Users|home|private|tmp|var|mnt|root)" + SLASH)),
    ("home-relative path", re.compile(r"(?<![\w.])~" + SLASH)),
    # Match IPv4 addresses while ignoring Lean tuple projections such as `s0.2.2.1`
    ("network address", re.compile(r"(?<![A-Za-z0-9_.])(?:\d{1,3}\.){3}\d{1,3}(?![\d.])")),
    ("mail address", re.compile(r"[\w.+-]+@[\w-]+\.[\w.-]+")),
    ("em dash", re.compile(chr(0x2014))),
]
URL = re.compile(r"https?:" + SLASH + SLASH + r"[^\s\"'<>)\]`]+", re.I)

CODE_RULES = [
    ("unfinished proof", re.compile(r"(?<![A-Za-z0-9_'.])(sorry|admit)(?![A-Za-z0-9_'])|(?<![A-Za-z0-9_'])sorryAx(?![A-Za-z0-9_'])")),
    ("compiler-trusting proof", re.compile(r"(?<![A-Za-z0-9_'.])native_decide(?![A-Za-z0-9_'])")),
    ("axiom declaration", re.compile(r"(?m)(?:^|\bin\s+)(?:\s*@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|\s)*axiom\b")),
    ("opaque declaration", re.compile(r"(?m)(?:^|\bin\s+)(?:\s*@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|\s)*opaque\b")),
    ("unsafe/partial escape", re.compile(r"(?<![A-Za-z0-9_'.])(unsafe|partial)(?![A-Za-z0-9_'])")),
    ("compiler override attribute", re.compile(r"(?:@\[|attribute\s*\[)[^\]]*(?:implemented_by|extern)[^\]]*\]")),
    ("hypothesis stub", re.compile(
        r"(?m)(?:^|\bin\s+)(?:\s*@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|\s)*"
        r"(?:theorem|lemma|def|abbrev|structure|class|instance|opaque)\s+[\w.']*_hypothesis\b")),
]
IMPORT = re.compile(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+((?:[\w.]+|«[^»]+»)+)")
ROOTS_ASSIGN = re.compile(r"\broots\s*:=\s*(.*?)(?=\n\S|\Z)", re.S)


def url_allowed(raw_url: str) -> bool:
    raw_lower = raw_url.lower()
    if "/.." in raw_lower or "%2e" in raw_lower or "\\" in raw_url:
        return False
    cleaned = raw_url.rstrip(".,;:")
    parsed = urlparse(cleaned)
    if parsed.scheme.lower() not in ("http", "https") or not parsed.netloc:
        return False
    host = parsed.netloc.lower()
    path = parsed.path or "/"
    if ".." in path.split("/"):
        return False
    for allowed_host, prefix in ALLOWED_URL_RULES:
        if host != allowed_host:
            continue
        if prefix is None:
            return True
        if path == prefix or path.startswith(prefix + "/"):
            return True
    return False


def split_lean(src: str) -> str:
    code: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        two = src[i:i + 2]
        if depth == 0:
            if two == "/-":
                depth = 1
                i += 2
                continue
            if two == "--":
                j = src.find("\n", i)
                i = n if j == -1 else j
                continue
            if src[i] == '"':
                j = i + 1
                while j < n and src[j] != '"':
                    if src[j] == "\\":
                        j += 1
                    j += 1
                code.append('""' + "\n" * src[i:j + 1].count("\n"))
                i = j + 1
                continue
            code.append(src[i])
            i += 1
        else:
            if two == "/-":
                depth += 1
                i += 2
                continue
            if two == "-/":
                depth -= 1
                if depth == 0:
                    code.append(" ")
                i += 2
                continue
            if src[i] == "\n":
                code.append("\n")
            i += 1
    return "".join(code)


def line_of(text: str, pos: int) -> int:
    return text.count("\n", 0, pos) + 1


def repo_files() -> list[str]:
    found: list[str] = []
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT)
        if any(part in SKIP_DIRS for part in rel.parts):
            continue
        if rel.as_posix() in IGNORED_FILES or rel.suffix == ".pyc":
            continue
        found.append(rel.as_posix())
    return found


def check_text(rel: str, text: str, deny: list[re.Pattern]) -> list[str]:
    out: list[str] = []
    for label, pattern in TEXT_RULES:
        for m in pattern.finditer(text):
            out.append(f"{rel}:{line_of(text, m.start())}: {label} ({m.group(0)[:40]})")
    for m in URL.finditer(text):
        if not url_allowed(m.group(0)):
            out.append(f"{rel}:{line_of(text, m.start())}: unapproved URL: {m.group(0)}")
    for idx, pattern in enumerate(deny, 1):
        for m in pattern.finditer(text):
            out.append(f"{rel}:{line_of(text, m.start())}: denied pattern #{idx}")
    return out


def check_code(rel: str, text: str) -> list[str]:
    out: list[str] = []
    code = split_lean(text)
    if rel != "scripts/audit_module.lean":
        for label, pattern in CODE_RULES:
            for m in pattern.finditer(code):
                out.append(f"{rel}:{line_of(code, m.start())}: {label}")
    for m in IMPORT.finditer(code):
        name = m.group(1)
        top = name.split(".")[0]
        if top in ("Mathlib", "Std", "Batteries", "Init"):
            continue
        if rel == "scripts/audit_module.lean" and top == "Lean":
            continue
        if rel == "lakefile.lean" and name == "Lake":
            continue
        out.append(f"{rel}:{line_of(code, m.start())}: disallowed import: {name}")
    return out


def lakefile_roots(text: str) -> tuple[set[str], list[str]]:
    code = split_lean(text)
    errs: list[str] = []
    if re.search(r"\bglobs\s*:=", code):
        errs.append("lakefile.lean: uses wildcard globs instead of explicit roots")
    if not re.search(r"⟨\s*`autoImplicit\s*,\s*false\s*⟩", code):
        errs.append("lakefile.lean: missing ⟨`autoImplicit, false⟩")
    if not re.search(r"⟨\s*`warningAsError\s*,\s*true\s*⟩", code):
        errs.append("lakefile.lean: missing ⟨`warningAsError, true⟩")
    assigns = ROOTS_ASSIGN.findall(code)
    if len(assigns) != 1:
        errs.append(f"lakefile.lean: expected exactly 1 roots assignment, found {len(assigns)}")
        return set(), errs
    expr = assigns[0].strip()
    m_arr = re.fullmatch(r"#\[(.*)\]", expr, re.S)
    if not m_arr:
        errs.append("lakefile.lean: roots must be a single literal #[...] array")
        return set(), errs
    raw_items = [item.strip() for item in m_arr.group(1).split(",") if item.strip()]
    roots: set[str] = set()
    for item in raw_items:
        m = re.fullmatch(r"`([A-Za-z_][\w.]*)", item)
        if not m:
            errs.append(f"lakefile.lean: unexpected root entry: {item}")
            continue
        name = m.group(1)
        if name in roots:
            errs.append(f"lakefile.lean: duplicate root: {name}")
        roots.add(name)
    return roots, errs


def run(deny: list[re.Pattern]) -> list[str]:
    failures: list[str] = []
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    modules: list[dict] = manifest["modules"]
    squares: dict[str, dict] = manifest["squares"]

    expected_mod_names = {m["module"] for m in modules}
    expected_mod_files = {m["path"] for m in modules}
    seen_squares: set[str] = set()

    for sq_id, sq_entry in squares.items():
        dom = sq_id.split("-")[0]
        if dom not in ALLOWED_DOMAINS:
            failures.append(f"manifest.json: square {sq_id} has disallowed domain {dom}")
        if sq_entry.get("path") not in expected_mod_files:
            failures.append(f"manifest.json: square {sq_id} points to unlisted path {sq_entry.get('path')}")

    for mod_entry in modules:
        mod_path = mod_entry["path"]
        expected_path = mod_entry["module"].replace(".", "/") + ".lean"
        if mod_path != expected_path:
            failures.append(f"manifest.json: module {mod_entry['module']} path mismatch ({mod_path} != {expected_path})")
        for sq_id in mod_entry.get("squares", []):
            dom = sq_id.split("-")[0]
            if dom not in ALLOWED_DOMAINS:
                failures.append(f"manifest.json: module {mod_entry['module']} includes disallowed domain square {sq_id}")
            if sq_id in seen_squares:
                failures.append(f"manifest.json: duplicate square {sq_id} across multiple modules")
            seen_squares.add(sq_id)
        full_p = ROOT / mod_path
        if full_p.is_file():
            raw = full_p.read_bytes()
            sha = hashlib.sha256(raw).hexdigest()
            if sha != mod_entry.get("sha256"):
                failures.append(f"manifest.json: sha256 mismatch for {mod_path}")
            line_cnt = len(raw.decode("utf-8").splitlines())
            if line_cnt != mod_entry.get("lines"):
                failures.append(f"manifest.json: line count mismatch for {mod_path} ({line_cnt} != {mod_entry.get('lines')})")

    if seen_squares != set(squares.keys()):
        failures.append(f"manifest.json: module square set ({len(seen_squares)}) != squares table ({len(squares)})")

    expected_files = PROJECT_FILES | expected_mod_files
    actual_files = set(repo_files())
    for extra in sorted(actual_files - expected_files):
        failures.append(f"unexpected file in repository: {extra}")
    for missing in sorted(expected_files - actual_files):
        failures.append(f"expected file missing from repository: {missing}")

    lake_text = (ROOT / "lakefile.lean").read_text(encoding="utf-8")
    roots, root_errs = lakefile_roots(lake_text)
    failures.extend(root_errs)
    for extra_r in sorted(roots - expected_mod_names):
        failures.append(f"lakefile.lean: root not in manifest: {extra_r}")
    for miss_r in sorted(expected_mod_names - roots):
        failures.append(f"lakefile.lean: manifest module missing from roots: {miss_r}")

    for rel in sorted(actual_files):
        text = (ROOT / rel).read_text(encoding="utf-8")
        failures.extend(check_text(rel, text, deny))
        if rel.endswith(".lean"):
            failures.extend(check_code(rel, text))

    return failures


def selftest() -> int:
    dummy_ip = ".".join(["198", "51", "100", "7"])
    dummy_url = "https:" + SLASH + SLASH + "example.invalid" + SLASH + "x"
    dummy_path = SLASH + "Users" + SLASH + "alice" + SLASH + "x"
    dummy_deny = [re.compile(r"\bSECRET_TOKEN\b")]
    cases = [
        ("sorry", check_code("MapOfReality/Test.lean", "import Mathlib\ntheorem t : True := by sorry\n")),
        ("native_decide", check_code("MapOfReality/Test.lean", "import Mathlib\ntheorem t : 1 = 1 := by native_decide\n")),
        ("axiom", check_code("MapOfReality/Test.lean", "import Mathlib\naxiom bad : False\n")),
        ("open-in axiom", check_code("MapOfReality/Test.lean", "import Mathlib\nopen Nat in axiom bad : False\n")),
        ("noncomputable unsafe", check_code("MapOfReality/Test.lean", "import Mathlib\nnoncomputable unsafe def u : False := u\n")),
        ("open-in partial", check_code("MapOfReality/Test.lean", "import Mathlib\nopen Nat in partial def p (n : Nat) : Nat := p n\n")),
        ("attribute implemented_by", check_code("MapOfReality/Test.lean", "import Mathlib\nattribute [implemented_by impl] spec\n")),
        ("opaque decl", check_code("MapOfReality/Test.lean", "import Mathlib\nopaque q : Nat\n")),
        ("import Lean in lib", check_code("MapOfReality/Test.lean", "import Lean\n")),
        ("private import", check_code("MapOfReality/Test.lean", "import ExternalPrivate.Core\n")),
        ("deny pattern", check_text("MapOfReality/Test.lean", "-- SECRET_TOKEN\n", dummy_deny)),
        ("local path", check_text("MapOfReality/Test.lean", f"-- {dummy_path}\n", [])),
        ("real IPv4", check_text("MapOfReality/Test.lean", f"-- host {dummy_ip}\n", [])),
        ("em dash", check_text("README.md", f"bad {chr(0x2014)} dash\n", [])),
        ("bad URL", check_text("README.md", f"{dummy_url}\n", [])),
    ]
    failed = [name for name, errs in cases if not errs]
    fp = check_text("MapOfReality/Test.lean", "theorem t := s0.2.2.1\n", [])
    if fp:
        failed.append(f"false positive on tuple projection: {fp}")
    if failed:
        print("SELFTEST FAILED:", failed, file=sys.stderr)
        return 1
    print(f"airlock_lint.py selftest: OK ({len(cases)} planted violations rejected, 0 false positives)")
    return 0


def main(argv: list[str]) -> int:
    if "--selftest" in argv:
        return selftest()
    deny: list[re.Pattern] = []
    if "--deny-file" in argv:
        idx = argv.index("--deny-file")
        df = Path(argv[idx + 1])
        if not df.is_file():
            print(f"FAIL: deny file not found: {df}", file=sys.stderr)
            return 2
        for line in df.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line and not line.startswith("#"):
                deny.append(re.compile(line, re.I))
    failures = run(deny)
    if failures:
        for f in failures[:100]:
            print("FAIL:", f, file=sys.stderr)
        if len(failures) > 100:
            print(f"... and {len(failures) - 100} more failures", file=sys.stderr)
        return 1
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    print(f"airlock_lint.py: OK ({len(manifest['modules'])} modules, {len(manifest['squares'])} squares, 0 violations)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

#!/usr/bin/env python3
"""Verify every constant in every compiled module uses only Lean's three standard axioms.

Runs `lake env lean --run scripts/audit_module.lean <Module>` on each requested
module (a single `--module`, a balanced `--shard i/N`, or all modules in
`manifest.json`), asserting:
  * `outside_allowed == 0` (every axiom is in `{propext, Classical.choice, Quot.sound}`),
  * `bad_decls == 0` (zero `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`,
    `extern`, missing constants, or empty modules),
  * `constants > 0`.

Pair with `python3 scripts/airlock_lint.py` for full source-tree verification.

Usage:
    python3 scripts/audit_axioms.py
    python3 scripts/audit_axioms.py --module MapOfReality.Quantum.Q0005
    python3 scripts/audit_axioms.py --shard 0/4
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "manifest.json"
AUDIT_SCRIPT = ROOT / "scripts" / "audit_module.lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def select_modules(modules: list[dict], shard_arg: str | None, mod_arg: str | None) -> list[dict]:
    if mod_arg:
        found = [m for m in modules if m["module"] == mod_arg]
        if not found:
            raise SystemExit(f"module not listed in manifest.json: {mod_arg}")
        return found
    if not shard_arg:
        return modules
    idx_s, total_s = shard_arg.split("/", 1)
    idx, total = int(idx_s), int(total_s)
    if not (0 <= idx < total):
        raise SystemExit(f"invalid shard {shard_arg}")
    ordered = sorted(modules, key=lambda m: (-int(m.get("lines", 0)), m["module"]))
    return [m for i, m in enumerate(ordered) if i % total == idx]


def main(argv: list[str]) -> int:
    shard_arg = argv[argv.index("--shard") + 1] if "--shard" in argv else None
    mod_arg = argv[argv.index("--module") + 1] if "--module" in argv else None
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    modules = select_modules(manifest["modules"], shard_arg, mod_arg)

    total_consts = 0
    total_thms = 0
    all_axioms: set[str] = set()
    failures: list[str] = []

    def audit_one(m: dict) -> tuple[str, dict | None, str | None]:
        mod = m["module"]
        proc = subprocess.run(
            ["lake", "env", "lean", "--run", str(AUDIT_SCRIPT.relative_to(ROOT)), mod],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            return mod, None, f"{mod}: audit_module exited {proc.returncode}: {(proc.stdout + proc.stderr).strip()[:500]}"
        lines = [l.strip() for l in proc.stdout.splitlines() if l.strip().startswith("{")]
        if not lines:
            return mod, None, f"{mod}: no JSON output from audit_module"
        res = json.loads(lines[-1])
        bad_ax = sorted(set(res.get("axioms", [])) - ALLOWED)
        if (
            res.get("outside_allowed", 1) != 0
            or res.get("bad_decls", 1) != 0
            or int(res.get("constants", 0)) <= 0
            or bad_ax
        ):
            return mod, None, (
                f"{mod}: constants={res.get('constants')} outside_allowed={res.get('outside_allowed')} "
                f"bad_decls={res.get('bad_decls')} bad_axioms={bad_ax}"
            )
        return mod, res, None

    workers = max(1, min(4, os.cpu_count() or 2))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for mod, res, err in pool.map(audit_one, modules):
            if err:
                failures.append(err)
                continue
            assert res is not None
            total_consts += int(res["constants"])
            total_thms += int(res["theorems"])
            all_axioms.update(res.get("axioms", []))
            print(f"OK {mod}: constants={res['constants']} theorems={res['theorems']} axioms={res['axioms']}")

    if failures:
        for f in failures:
            print("FAIL:", f, file=sys.stderr)
        return 1

    print(
        f"audit_axioms.py: OK ({len(modules)} modules, {total_consts} constants, "
        f"{total_thms} theorems, union_axioms={sorted(all_axioms)}, outside_allowed=0, bad_decls=0)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

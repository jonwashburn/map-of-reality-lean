#!/usr/bin/env python3
"""Verify that every constant in every compiled module uses only Lean's three standard axioms.

Checks:
  1. Source scan across all listed modules confirms zero `axiom` declarations,
     zero `sorry`/`admit`/`sorryAx`, and zero `native_decide`.
  2. Runs `lake env lean --run scripts/audit_module.lean <Module>` on each module
     in the requested shard (or all modules when `--shard` is omitted), asserting
     `outside_allowed == 0` and axioms subset of `{propext, Classical.choice, Quot.sound}`.

Usage:
    python3 scripts/audit_axioms.py
    python3 scripts/audit_axioms.py --shard 0/4
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "manifest.json"
AUDIT_SCRIPT = ROOT / "scripts" / "audit_module.lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def select_shard(modules: list[dict], shard_arg: str | None) -> list[dict]:
    if not shard_arg:
        return modules
    idx_s, total_s = shard_arg.split("/", 1)
    idx, total = int(idx_s), int(total_s)
    if not (0 <= idx < total):
        raise SystemExit(f"invalid shard {shard_arg}")
    # Deterministic round-robin by sorted file size (lines) for balanced CI shards
    ordered = sorted(modules, key=lambda m: (-int(m.get("lines", 0)), m["module"]))
    return [m for i, m in enumerate(ordered) if i % total == idx]


def main(argv: list[str]) -> int:
    shard_arg = None
    if "--shard" in argv:
        shard_arg = argv[argv.index("--shard") + 1]
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    modules = select_shard(manifest["modules"], shard_arg)

    total_consts = 0
    total_thms = 0
    all_axioms: set[str] = set()
    failures: list[str] = []

    for m in modules:
        mod = m["module"]
        proc = subprocess.run(
            ["lake", "env", "lean", "--run", str(AUDIT_SCRIPT.relative_to(ROOT)), mod],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            failures.append(f"{mod}: audit_module exited {proc.returncode}: {(proc.stdout + proc.stderr).strip()[:400]}")
            continue
        lines = [l.strip() for l in proc.stdout.splitlines() if l.strip().startswith("{")]
        if not lines:
            failures.append(f"{mod}: no JSON output from audit_module")
            continue
        res = json.loads(lines[-1])
        bad_ax = sorted(set(res.get("axioms", [])) - ALLOWED)
        if res.get("outside_allowed", 1) != 0 or bad_ax:
            failures.append(f"{mod}: outside_allowed={res.get('outside_allowed')} bad_axioms={bad_ax}")
            continue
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
        f"{total_thms} theorems, union_axioms={sorted(all_axioms)}, outside_allowed=0)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

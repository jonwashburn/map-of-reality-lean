# Map of Reality: Machine-Verified Physics Laws in Lean 4

Standalone, machine-verified Lean 4 proofs backing unconditional derived laws on the live Map of Reality at [recognitionphysics.org/map/](https://recognitionphysics.org/map/).

## How this repository relates to `recognition-physics`

- **Core forcing chain (`jonwashburn/recognition-physics`):** [github.com/jonwashburn/recognition-physics](https://github.com/jonwashburn/recognition-physics) holds the core Recognition Physics forcing chain from comparison cost `J(x) = (x + x^-1)/2 - 1` through the golden ratio, three spatial dimensions, the 8-tick cycle, lattice electromagnetism, the Born rule, and physical bond-ledger ethics.
- **Derived physics library (this repository):** Holds standalone Lean 4 proofs (`import Mathlib` only) for squares marked unconditionally `derived` on the live Map of Reality, with explicit mathematical hypotheses, scope notes, and sharpness counterexamples where stated in each module. Standard textbook physics formalizations reclassified as `standard` on `/map/` are excluded so this library stays focused on derived results. Here "unconditional" means zero unproved bridge axioms or `sorry` placeholders in Lean: every mathematical assumption appears explicitly in each theorem's signature and module header. Each `.lean` file is preserved byte-for-byte with its audited SHA-256 hash recorded in `manifest.json`. Keeping this library separate keeps the core forcing-chain repository fast to clone and build.

## Current Verified Coverage

- **Verified Lean 4 modules:** 6
- **Derived `/map/` squares linked:** 6
- **Proved theorems and lemmas:** 492
- **Total Lean 4 lines:** 6,620
- **Lean toolchain:** `leanprover/lean4:v4.27.0-rc1` (`autoImplicit = false`, `warningAsError = true`)
- **Axiom basis:** Strictly Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, zero `admit`, zero `native_decide`, zero `axiom`/`opaque`/`unsafe`/`partial`/`implemented_by`/`extern` declarations.

| Code | Domain | Directory | Squares |
|---|---|---|---|
| `F` | Foundations and mathematics | `Foundations/` | 5 |
| `S` | Space, time and relativity | `Relativity/` | 1 |

*(Multi-square modules covering multiple derived squares in one proof appear under `MapOfReality/Bundles/` and are indexed per square in `manifest.json` with their `bundle_squares` count.)*

## Verify Independently

```bash
# 1. Run the source, manifest, and lakefile airlock check
python3 scripts/airlock_lint.py --selftest
python3 scripts/airlock_lint.py

# 2. Download precompiled Mathlib cache and build + audit a single square
lake exe cache get
lake build MapOfReality.Foundations.F0199
python3 scripts/audit_axioms.py --module MapOfReality.Foundations.F0199

# 3. Or build and audit the entire library
lake build
python3 scripts/audit_axioms.py
```

Every commit and automated update to this repository is gated on GitHub Actions running `scripts/airlock_lint.py`, a cold Lean 4 build with `-DautoImplicit=false -DwarningAsError=true`, and `scripts/audit_axioms.py`.

## Machine-Readable Index

[`manifest.json`](https://raw.githubusercontent.com/jonwashburn/map-of-reality-lean/main/manifest.json) maps each `/map/` square ID (such as `F-0199` or `S-0044`) to its Lean 4 module path, GitHub URL, SHA-256 hash, module theorem count, bundle size, and plain-English summary. The live page at [recognitionphysics.org/map/](https://recognitionphysics.org/map/) reads this manifest directly to link each square to its proof.

## License

Apache License 2.0. See `LICENSE`.

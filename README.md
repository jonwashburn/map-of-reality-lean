# Map of Reality: A Machine-Verified Lean 4 Library for Mathematical Physics

Standalone, machine-verified Lean 4 proofs backing formalized mathematical-physics entries on the live Map of Reality at [recognitionphysics.org/map/](https://recognitionphysics.org/map/).

## Overview Paper and Citation

- **Overview Paper (25 pp., CC BY 4.0):** [Read the overview paper and interactive 94-entry catalog at recognitionphysics.org/papers/map-of-reality-lean/](https://recognitionphysics.org/papers/map-of-reality-lean/) (Zenodo DOI: `10.5281/zenodo.25399544`)
- **Pinned Software Release (`v1.0.0`, Apache 2.0):** [github.com/jonwashburn/map-of-reality-lean/releases/tag/v1.0.0](https://github.com/jonwashburn/map-of-reality-lean/releases/tag/v1.0.0) (Zenodo Version DOI: `10.5281/zenodo.25393835`; Concept DOI for all versions: `10.5281/zenodo.25393834`)

```bibtex
@misc{washburn2026mapofrealitypaper,
  author    = {Washburn, Jonathan},
  title     = {Map of Reality v1.0.0: A Machine-Verified Lean 4 Library for Mathematical Physics},
  year      = {2026},
  month     = dec,
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25399544}
}

@software{washburn2026mapofrealitylean,
  author    = {Washburn, Jonathan},
  title     = {Map of Reality Lean 4 Library (v1.0.0)},
  year      = {2026},
  month     = dec,
  version   = {1.0.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25393835}
}
```

## Architecture and Independence

This library depends directly on Mathlib and can be built and audited independently of the institute's other formalizations (such as [github.com/jonwashburn/recognition-physics](https://github.com/jonwashburn/recognition-physics)). Each module under `MapOfReality/` is self-contained (`import Mathlib` only) so an external reader can download any single file, inspect its exact definitions and theorem hypotheses, and compile it without local cross-module dependencies. Here "unconditional" in Lean means zero unproved bridge axioms or `sorry` placeholders: every mathematical premise enters explicitly through definitions and theorem signatures (with plain-English overview docstrings at the top of 38 of the 74 `v1.0.0` modules). Each `.lean` file is tracked with its exact SHA-256 hash in `manifest.json`.

## Verified Coverage (`v1.0.0`)

- **Verified Lean 4 modules:** 74 (68 single-entry + 6 multi-entry bundles)
- **Catalog entries linked:** 94 (85 canonical mathematical-physics entries + 9 bespoke discrete lattice or comparison-cost entries)
- **Theorem and lemma declarations:** 6,620
- **Total Lean 4 lines:** 98,405
- **Lean toolchain:** `leanprover/lean4:v4.27.0-rc1` (`autoImplicit = false`, `warningAsError = true` in `lakefile.lean`)
- **Axiom basis:** Strictly Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`, and zero `opaque`/`unsafe`/`partial`/`@[implemented_by]`/`@[extern]` declarations.

| Code | Domain | Directory | Entries |
|---|---|---|---|
| `F` | Foundations and mathematics | `Foundations/` | 7 |
| `S` | Space, time and relativity | `Relativity/` | 8 |
| `Q` | Quantum mechanics | `Quantum/` | 29 |
| `E` | Fields and forces | `Fields/` | 11 |
| `P` | Particles and nuclei | `Particles/` | 1 |
| `A` | Atoms | `Atoms/` | 2 |
| `M` | Condensed matter | `CondensedMatter/` | 8 |
| `T` | Heat and statistical physics | `Thermodynamics/` | 28 |

*(Multi-entry modules appear under `MapOfReality/Bundles/` and are indexed per entry in `manifest.json` with their `bundle_squares` count.)*

## Verify Independently

To reproduce the exact `v1.0.0` release:

```bash
git clone --branch v1.0.0 https://github.com/jonwashburn/map-of-reality-lean
cd map-of-reality-lean

# 1. Run the source, manifest, and lakefile airlock check
python3 scripts/airlock_lint.py --selftest
python3 scripts/airlock_lint.py

# 2. Download precompiled Mathlib cache and build + audit a single entry
lake exe cache get
lake build MapOfReality.Quantum.Q0005
python3 scripts/audit_axioms.py --module MapOfReality.Quantum.Q0005

# 3. Or build and audit the entire library
lake build
python3 scripts/audit_axioms.py
```

Pushes to `main` and pull requests are gated on GitHub Actions running `scripts/airlock_lint.py`, a four-shard Lean 4 build (`autoImplicit = false`, `warningAsError = true` via `lakefile.lean`, with incremental build caching after documented cold runs), and the compiled-environment meta auditor (`scripts/audit_axioms.py` / `scripts/audit_module.lean`).

## Machine-Readable Index

[`manifest.json`](https://raw.githubusercontent.com/jonwashburn/map-of-reality-lean/main/manifest.json) maps each entry ID (such as `Q-0005` or `M-0453`) to its Lean 4 module path, GitHub URL, SHA-256 hash, module theorem count, bundle size, and summary. The live page at [recognitionphysics.org/map/](https://recognitionphysics.org/map/) reads `manifest.json` on `main` to display current proof links; cite the pinned `v1.0.0` tag or Zenodo archive for exact reproducibility.

## License

Software: Apache License 2.0 (see `LICENSE`). Overview paper: CC BY 4.0.

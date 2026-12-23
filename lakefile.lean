import Lake
open Lake DSL

package mapOfRealityLean where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git"

/-- Machine-verified Lean 4 proofs for unconditional derived laws on the
    public Map of Reality (recognitionphysics.org/map/).
    Every module in `manifest.json` is listed explicitly as a root. -/
@[default_target]
lean_lib MapOfReality where
  roots := #[
    `MapOfReality.Foundations.F0199,
    `MapOfReality.Foundations.F0200,
    `MapOfReality.Foundations.F0202,
    `MapOfReality.Foundations.F0228,
    `MapOfReality.Foundations.F0239,
    `MapOfReality.Relativity.S0044
  ]

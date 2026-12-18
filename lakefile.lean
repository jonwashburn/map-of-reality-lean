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
    `MapOfReality.Atoms.A0054,
    `MapOfReality.Atoms.A0102,
    `MapOfReality.Bundles.E0018_E0043_E0088_E0111,
    `MapOfReality.Bundles.E0024_E0087_S0062_S0108_S0112,
    `MapOfReality.Bundles.Q0047_Q0053_Q0058_Q0059,
    `MapOfReality.Bundles.Q0070_Q0102_Q0164_Q0231,
    `MapOfReality.Bundles.Q0078_Q0080_Q0095_Q0169,
    `MapOfReality.Bundles.T0005_T0058_T0060_T0061_T0063,
    `MapOfReality.CondensedMatter.M0003,
    `MapOfReality.CondensedMatter.M0011,
    `MapOfReality.CondensedMatter.M0051,
    `MapOfReality.CondensedMatter.M0071,
    `MapOfReality.CondensedMatter.M0075,
    `MapOfReality.CondensedMatter.M0397,
    `MapOfReality.CondensedMatter.M0453,
    `MapOfReality.CondensedMatter.M0567,
    `MapOfReality.Fields.E0053,
    `MapOfReality.Fields.E0106,
    `MapOfReality.Fields.E0112,
    `MapOfReality.Fields.E0162,
    `MapOfReality.Fields.E0259,
    `MapOfReality.Foundations.F0055,
    `MapOfReality.Foundations.F0089,
    `MapOfReality.Foundations.F0199,
    `MapOfReality.Foundations.F0200,
    `MapOfReality.Foundations.F0202,
    `MapOfReality.Foundations.F0228,
    `MapOfReality.Foundations.F0239,
    `MapOfReality.Particles.P0008,
    `MapOfReality.Quantum.Q0005,
    `MapOfReality.Quantum.Q0025,
    `MapOfReality.Quantum.Q0049,
    `MapOfReality.Quantum.Q0085,
    `MapOfReality.Quantum.Q0097,
    `MapOfReality.Quantum.Q0098,
    `MapOfReality.Quantum.Q0104,
    `MapOfReality.Quantum.Q0106,
    `MapOfReality.Quantum.Q0112,
    `MapOfReality.Quantum.Q0124,
    `MapOfReality.Quantum.Q0135,
    `MapOfReality.Quantum.Q0136,
    `MapOfReality.Quantum.Q0141,
    `MapOfReality.Quantum.Q0145,
    `MapOfReality.Quantum.Q0181,
    `MapOfReality.Quantum.Q0184,
    `MapOfReality.Quantum.Q0243,
    `MapOfReality.Relativity.S0043,
    `MapOfReality.Relativity.S0044,
    `MapOfReality.Relativity.S0049,
    `MapOfReality.Relativity.S0053,
    `MapOfReality.Relativity.S0080,
    `MapOfReality.Thermodynamics.T0001,
    `MapOfReality.Thermodynamics.T0004,
    `MapOfReality.Thermodynamics.T0013,
    `MapOfReality.Thermodynamics.T0017,
    `MapOfReality.Thermodynamics.T0044,
    `MapOfReality.Thermodynamics.T0084,
    `MapOfReality.Thermodynamics.T0095,
    `MapOfReality.Thermodynamics.T0101,
    `MapOfReality.Thermodynamics.T0111,
    `MapOfReality.Thermodynamics.T0116,
    `MapOfReality.Thermodynamics.T0117,
    `MapOfReality.Thermodynamics.T0128,
    `MapOfReality.Thermodynamics.T0136,
    `MapOfReality.Thermodynamics.T0157,
    `MapOfReality.Thermodynamics.T0194,
    `MapOfReality.Thermodynamics.T0206,
    `MapOfReality.Thermodynamics.T0225,
    `MapOfReality.Thermodynamics.T0231,
    `MapOfReality.Thermodynamics.T0270,
    `MapOfReality.Thermodynamics.T0272,
    `MapOfReality.Thermodynamics.T0274,
    `MapOfReality.Thermodynamics.T0277,
    `MapOfReality.Thermodynamics.T0278
  ]

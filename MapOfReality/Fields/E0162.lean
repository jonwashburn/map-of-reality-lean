import Mathlib

/-!
# E-0162: the electromagnetic energy-momentum tensor is traceless and the source-free Maxwell
equations are conformally invariant

Part 1 (any dimension `n`, any nondegenerate metric `g`, any field `F`).
`emTensor g F` is `T_{μν} = (1/4) g_{μν} F_{αβ} F^{αβ} - F_{μα} g^{αβ} F_{νβ}`.
* `emTrace_eq`: `g^{μν} T_{μν} = (n/4 - 1) F_{μν} F^{μν}`.
* `emTrace_four`: the trace is zero in dimension four.
* `emTrace_eq_zero_iff`: it is zero exactly when `n = 4` or the invariant vanishes.
* `emTensor_minkowski_fieldMatrix`, `energyDensity_add_stress_trace`: in Minkowski space
  `T_{00} = u`, `T_{0i} = -(E × B)_i`, `T_{ij} = -σ_{ij}` and `u + Σ σ_{ii} = 0`.

Parts 2 to 4 (space-time `Fin 4 → ℝ` with any metric field `g`, fields of 2-forms `F`).
`MaxwellAt g F x`: `F` and `⋆F` are differentiable at `x`, `dF = 0` and `d⋆F = 0` there, with
`d` the exterior derivative `extDeriv` and `⋆` the Hodge dual of the metric `g`.
* `maxwellAt_weyl`, `maxwellAt_weyl_sq`: the equations for `c g` (in particular `Ω² g`) are
  the equations for `g`.
* `maxwellAt_pullback`: general covariance under every twice continuously differentiable map
  with invertible Jacobian, of either orientation.
* `maxwellAt_pullback_of_conformal`, `maxwell_on_pullback_of_conformal`: every conformal map
  carries solutions to solutions, in the same metric.

Part 5 (Minkowski space). `maxwellAt_pullback_affine`, `maxwellAt_pullback_poincare`,
`maxwellAt_pullback_dilation`, `maxwellAt_pullback_inversion`,
`maxwellAt_pullback_specialConformal`: Poincaré maps, dilations, the inversion `x ↦ x/(x·x)`
off the light cone and the special conformal maps carry solutions to solutions.

Part 6. `maxwellAt_minkowski_iff`: in Minkowski space `dF = 0`, `d⋆F = 0` are the equations
`div E = 0`, `div B = 0`, `∂_t B + curl E = 0`, `∂_t E - curl B = 0`.

Part 7. Explicit instances of the hypotheses.
-/

open Matrix Filter Topology

namespace W38E0162

/-! ## Part 1. The energy-momentum tensor and its trace -/

section Trace

variable {n : ℕ}

/-- The invariant `F_{μν} F^{μν} = g^{μα} g^{νβ} F_{μν} F_{αβ}` of a field with covariant
components `F` in a metric `g` (matrix form; `g` symmetric for a metric). -/
noncomputable def fieldInvariant (g F : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  trace (g⁻¹ * F * g⁻¹ * Fᵀ)

/-- Electromagnetic energy-momentum tensor with lower indices in a metric `g` of dimension `n`,
`T_{μν} = (1/4) g_{μν} F_{αβ} F^{αβ} - F_{μα} g^{αβ} F_{νβ}` (the sign that gives `T_{00} = u`
in the signature `(+,-,-,-)`; the other sign convention is its negative). -/
noncomputable def emTensor (g F : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (fieldInvariant g F / 4) • g - F * g⁻¹ * Fᵀ

/-- The trace `g^{μν} T_{μν}` of the energy-momentum tensor. -/
noncomputable def emTrace (g F : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  trace (g⁻¹ * emTensor g F)

/-- In dimension `n` the trace is `(n/4 - 1) F_{μν} F^{μν}`, for every nondegenerate metric and
every field. -/
theorem emTrace_eq (g F : Matrix (Fin n) (Fin n) ℝ) (hg : g.det ≠ 0) :
    emTrace g F = ((n : ℝ) / 4 - 1) * fieldInvariant g F := by
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  have h : trace (g⁻¹ * (F * g⁻¹ * Fᵀ)) = fieldInvariant g F := by
    unfold fieldInvariant
    simp only [Matrix.mul_assoc]
  unfold emTrace emTensor
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul g hu, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, h]
  ring

/-- The trace vanishes exactly when the dimension is four or the invariant vanishes. -/
theorem emTrace_eq_zero_iff (g F : Matrix (Fin n) (Fin n) ℝ) (hg : g.det ≠ 0) :
    emTrace g F = 0 ↔ n = 4 ∨ fieldInvariant g F = 0 := by
  rw [emTrace_eq g F hg, mul_eq_zero]
  refine or_congr ?_ Iff.rfl
  constructor
  · intro h
    have h4 : (n : ℝ) = 4 := by linarith
    exact_mod_cast h4
  · intro h
    rw [h]
    norm_num

end Trace

/-- In four dimensions the electromagnetic energy-momentum tensor is traceless, for every
nondegenerate metric of any signature and every field. -/
theorem emTrace_four (g F : Matrix (Fin 4) (Fin 4) ℝ) (hg : g.det ≠ 0) : emTrace g F = 0 :=
  (emTrace_eq_zero_iff g F hg).2 (Or.inl rfl)

/-! ### Minkowski space and the fields `E`, `B` -/

/-- Minkowski metric, signature `(+,-,-,-)`, light speed one. -/
def minkowski : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]

theorem minkowski_mul_self : minkowski * minkowski = 1 := by
  unfold minkowski
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem minkowski_inv : minkowski⁻¹ = minkowski :=
  Matrix.inv_eq_right_inv minkowski_mul_self

theorem minkowski_det : minkowski.det = -1 := by
  simp [minkowski, Matrix.det_diagonal, Fin.prod_univ_four]

theorem minkowski_transpose : minkowskiᵀ = minkowski :=
  Matrix.diagonal_transpose _

/-- Covariant field components built from `E` and `B`: `F_{0i} = E_i`, `F_{ij} = -ε_{ijk} B_k`. -/
def fieldMatrix (E B : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, E 0, E 1, E 2;
     -E 0, 0, -B 2, B 1;
     -E 1, B 2, 0, -B 0;
     -E 2, -B 1, B 0, 0]

/-- The field matrix is antisymmetric. -/
theorem fieldMatrix_transpose (E B : Fin 3 → ℝ) : (fieldMatrix E B)ᵀ = -fieldMatrix E B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fieldMatrix]

/-- Energy density `u = (|E|² + |B|²)/2`. -/
noncomputable def energyDensity (E B : Fin 3 → ℝ) : ℝ := (∑ i, E i ^ 2 + ∑ i, B i ^ 2) / 2

/-- Stress `σ_{ij} = E_i E_j + B_i B_j - δ_{ij} u`. -/
noncomputable def stress (E B : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  E i * E j + B i * B j - if i = j then energyDensity E B else 0

/-- Energy flux `E × B`. -/
def energyFlux (E B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![E 1 * B 2 - E 2 * B 1, E 2 * B 0 - E 0 * B 2, E 0 * B 1 - E 1 * B 0]

theorem fieldInvariant_minkowski (E B : Fin 3 → ℝ) :
    fieldInvariant minkowski (fieldMatrix E B) = 2 * (∑ i, B i ^ 2 - ∑ i, E i ^ 2) := by
  unfold fieldInvariant
  rw [minkowski_inv]
  simp [minkowski, fieldMatrix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four,
    Fin.sum_univ_three]
  ring

/-- The matrix `F η Fᵀ` of the fields `E`, `B`. -/
theorem fieldMatrix_mul_minkowski (E B : Fin 3 → ℝ) :
    fieldMatrix E B * minkowski * (fieldMatrix E B)ᵀ =
      !![-(E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2), E 1 * B 2 - E 2 * B 1, E 2 * B 0 - E 0 * B 2,
          E 0 * B 1 - E 1 * B 0;
         E 1 * B 2 - E 2 * B 1, E 0 ^ 2 - B 1 ^ 2 - B 2 ^ 2, E 0 * E 1 + B 0 * B 1,
          E 0 * E 2 + B 0 * B 2;
         E 2 * B 0 - E 0 * B 2, E 0 * E 1 + B 0 * B 1, E 1 ^ 2 - B 0 ^ 2 - B 2 ^ 2,
          E 1 * E 2 + B 1 * B 2;
         E 0 * B 1 - E 1 * B 0, E 0 * E 2 + B 0 * B 2, E 1 * E 2 + B 1 * B 2,
          E 2 ^ 2 - B 0 ^ 2 - B 1 ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, minkowski,
      Matrix.diagonal_apply] <;>
    simp [fieldMatrix] <;> ring

/-- In Minkowski space the energy-momentum tensor of the fields `E`, `B` has the components
`T_{00} = u`, `T_{0i} = -(E × B)_i` (so `T^{0i} = (E × B)_i`) and `T_{ij} = -σ_{ij}`. -/
theorem emTensor_minkowski_fieldMatrix (E B : Fin 3 → ℝ) :
    emTensor minkowski (fieldMatrix E B) =
      !![energyDensity E B, -energyFlux E B 0, -energyFlux E B 1, -energyFlux E B 2;
         -energyFlux E B 0, -stress E B 0 0, -stress E B 0 1, -stress E B 0 2;
         -energyFlux E B 1, -stress E B 1 0, -stress E B 1 1, -stress E B 1 2;
         -energyFlux E B 2, -stress E B 2 0, -stress E B 2 1, -stress E B 2 2] := by
  unfold emTensor
  rw [fieldInvariant_minkowski, minkowski_inv, fieldMatrix_mul_minkowski]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowski, energyDensity, stress, energyFlux, Fin.sum_univ_three] <;> ring

/-- The trace in Minkowski space is `T_{00} - T_{11} - T_{22} - T_{33}`. -/
theorem emTrace_minkowski (F : Matrix (Fin 4) (Fin 4) ℝ) :
    emTrace minkowski F = emTensor minkowski F 0 0 - emTensor minkowski F 1 1
      - emTensor minkowski F 2 2 - emTensor minkowski F 3 3 := by
  unfold emTrace
  rw [minkowski_inv]
  simp [minkowski, Matrix.trace, Fin.sum_univ_four]
  ring

/-- The three-vector form of the tracelessness: `u + Σ_i σ_{ii} = 0` for every `E` and `B`. -/
theorem energyDensity_add_stress_trace (E B : Fin 3 → ℝ) :
    energyDensity E B + ∑ i, stress E B i i = 0 := by
  simp [stress, energyDensity, Fin.sum_univ_three]
  ring

/-! ## Part 2. The Levi-Civita dual and the Hodge dual of 2-forms in four dimensions -/

/-- Contraction with the Levi-Civita symbol: `(epsDual B)_{ρσ} = (1/2) ε_{μνρσ} B^{μν}`,
`ε_{0123} = 1`. -/
noncomputable def epsDual (B : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, (B 2 3 - B 3 2) / 2, (B 3 1 - B 1 3) / 2, (B 1 2 - B 2 1) / 2;
     (B 3 2 - B 2 3) / 2, 0, (B 0 3 - B 3 0) / 2, (B 2 0 - B 0 2) / 2;
     (B 1 3 - B 3 1) / 2, (B 3 0 - B 0 3) / 2, 0, (B 0 1 - B 1 0) / 2;
     (B 2 1 - B 1 2) / 2, (B 0 2 - B 2 0) / 2, (B 1 0 - B 0 1) / 2, 0]

theorem det_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
        + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
      - A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
        + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
      + A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
        + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))
      - A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)
        + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

set_option maxHeartbeats 1600000 in
/-- The Levi-Civita dual is a tensor density: under a change of basis `J` it picks up `det J`. -/
theorem epsDual_congr (J B : Matrix (Fin 4) (Fin 4) ℝ) :
    Jᵀ * epsDual (J * B * Jᵀ) * J = J.det • epsDual B := by
  ext i j
  rw [Matrix.smul_apply, det_four]
  fin_cases i <;> fin_cases j <;>
    simp [epsDual, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem epsDual_smul (c : ℝ) (B : Matrix (Fin 4) (Fin 4) ℝ) :
    epsDual (c • B) = c • epsDual B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [epsDual] <;> ring

theorem epsDual_transpose (B : Matrix (Fin 4) (Fin 4) ℝ) : (epsDual B)ᵀ = -epsDual B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [epsDual] <;> ring

/-- Components of the Hodge dual of a 2-form with components `F` in a metric `g` of dimension
four: `(⋆F)_{ρσ} = (1/2) √|det g| ε_{μνρσ} g^{μα} g^{νβ} F_{αβ}`. -/
noncomputable def hodge (g F : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  epsDual (Real.sqrt |g.det| • (g⁻¹ * F * g⁻¹ᵀ))

theorem hodge_transpose (g F : Matrix (Fin 4) (Fin 4) ℝ) : (hodge g F)ᵀ = -hodge g F :=
  epsDual_transpose _

/-- Weyl invariance of the Hodge dual of 2-forms in four dimensions: rescaling the metric by
any nonzero factor leaves it unchanged. -/
theorem hodge_smul (g F : Matrix (Fin 4) (Fin 4) ℝ) {c : ℝ} (hc : c ≠ 0) (hg : g.det ≠ 0) :
    hodge (c • g) F = hodge g F := by
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  have hinv : (c • g)⁻¹ = c⁻¹ • g⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv g hu]
  have hdet : (c • g).det = c ^ 4 * g.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hsqrt : Real.sqrt |(c • g).det| = c ^ 2 * Real.sqrt |g.det| := by
    rw [hdet, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ c ^ 4),
      show c ^ 4 = (c ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg c)]
  unfold hodge
  rw [hinv, hsqrt]
  congr 1
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  field_simp

/-- Naturality of the Hodge dual: under a change of basis `J`, metric and field transforming
as covariant tensors, the dual transforms as a covariant tensor up to the sign of `det J`. -/
theorem hodge_congr (g F J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) :
    hodge (Jᵀ * g * J) (Jᵀ * F * J) = (|J.det| / J.det) • (Jᵀ * hodge g F * J) := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have h1 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hu
  have h2 : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hu
  have h3 : J⁻¹ᵀ * Jᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have h1' : ∀ X : Matrix (Fin 4) (Fin 4) ℝ, J * (J⁻¹ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h3' : ∀ X : Matrix (Fin 4) (Fin 4) ℝ, J⁻¹ᵀ * (Jᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  have hinv : (Jᵀ * g * J)⁻¹ = J⁻¹ * g⁻¹ * J⁻¹ᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  have hraise : (J⁻¹ * g⁻¹ * J⁻¹ᵀ) * (Jᵀ * F * J) * (J⁻¹ * g⁻¹ * J⁻¹ᵀ)ᵀ
      = J⁻¹ * (g⁻¹ * F * g⁻¹ᵀ) * J⁻¹ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, h3', h1']
  have hsqrt : Real.sqrt |(Jᵀ * g * J).det| = |J.det| * Real.sqrt |g.det| := by
    have habs : |(Jᵀ * g * J).det| = |J.det| ^ 2 * |g.det| := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, abs_mul, abs_mul]
      ring
    rw [habs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  have key := epsDual_congr J (J⁻¹ * (Real.sqrt |g.det| • (g⁻¹ * F * g⁻¹ᵀ)) * J⁻¹ᵀ)
  have hX : J * (J⁻¹ * (Real.sqrt |g.det| • (g⁻¹ * F * g⁻¹ᵀ)) * J⁻¹ᵀ) * Jᵀ
      = Real.sqrt |g.det| • (g⁻¹ * F * g⁻¹ᵀ) := by
    simp only [Matrix.mul_assoc, h3, h1', Matrix.mul_one]
  rw [hX] at key
  unfold hodge
  rw [hinv, hraise, hsqrt, key, smul_smul, div_mul_cancel₀ _ hJ, ← epsDual_smul]
  congr 1
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]

set_option maxHeartbeats 800000 in
/-- In Minkowski space the Hodge dual is the duality rotation `(E, B) ↦ (-B, E)`. -/
theorem hodge_minkowski_fieldMatrix (E B : Fin 3 → ℝ) :
    hodge minkowski (fieldMatrix E B) = fieldMatrix (-B) E := by
  unfold hodge
  rw [minkowski_inv, minkowski_transpose, minkowski_det]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [epsDual, minkowski, fieldMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

set_option maxHeartbeats 1600000 in
/-- In Minkowski space the Hodge dual applied twice is minus the antisymmetric part. -/
theorem hodge_hodge_minkowski (F : Matrix (Fin 4) (Fin 4) ℝ) :
    hodge minkowski (hodge minkowski F) = (1 / 2 : ℝ) • (Fᵀ - F) := by
  unfold hodge
  rw [minkowski_inv, minkowski_transpose, minkowski_det]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [epsDual, minkowski, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- On antisymmetric components the Minkowski Hodge dual squares to `-1`. -/
theorem hodge_hodge_minkowski_of_transpose_eq_neg {F : Matrix (Fin 4) (Fin 4) ℝ} (hF : Fᵀ = -F) :
    hodge minkowski (hodge minkowski F) = -F := by
  rw [hodge_hodge_minkowski, hF]
  ext i j
  simp
  ring

/-! ## Part 3. 2-forms on four-dimensional space-time -/

/-- Space-time: events with four real coordinates. -/
abbrev M4 : Type := Fin 4 → ℝ

/-- 2-forms on space-time. -/
abbrev TwoForm : Type := M4 [⋀^Fin 2]→L[ℝ] ℝ

/-- Components `ω_{μν} = ω(e_μ, e_ν)` of a 2-form in the coordinate basis. -/
def comps (ω : TwoForm) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => ω ![Pi.single μ 1, Pi.single ν 1]

/-- The 2-form `(u, w) ↦ (uᵀ A w - wᵀ A u)/2`, whose component matrix is the antisymmetric
part of `A`. -/
noncomputable def ofMatrix (A : Matrix (Fin 4) (Fin 4) ℝ) : TwoForm :=
  { toFun := fun v => (v 0 ⬝ᵥ A *ᵥ v 1 - v 1 ⬝ᵥ A *ᵥ v 0) / 2
    map_update_add' := by
      intro _ m i x y
      fin_cases i <;>
        simp [add_dotProduct, dotProduct_add, mulVec_add] <;> ring
    map_update_smul' := by
      intro _ m i c x
      fin_cases i <;>
        simp [smul_dotProduct, dotProduct_smul, mulVec_smul] <;> ring
    cont := by
      simp only [dotProduct, mulVec]
      fun_prop
    map_eq_zero_of_eq' := by
      intro v i j h hij
      fin_cases i <;> fin_cases j <;> simp_all }

theorem ofMatrix_apply (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 2 → M4) :
    ofMatrix A v = (v 0 ⬝ᵥ A *ᵥ v 1 - v 1 ⬝ᵥ A *ᵥ v 0) / 2 := rfl

theorem comps_ofMatrix (A : Matrix (Fin 4) (Fin 4) ℝ) :
    comps (ofMatrix A) = (1 / 2 : ℝ) • (A - Aᵀ) := by
  ext μ ν
  simp [comps, ofMatrix_apply]
  ring

/-- The component matrix of a 2-form is antisymmetric. -/
theorem comps_transpose (ω : TwoForm) : (comps ω)ᵀ = -comps ω := by
  ext μ ν
  simp only [comps, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
  have h := ω.toAlternatingMap.map_swap ![Pi.single μ 1, Pi.single ν 1]
    (show (0 : Fin 2) ≠ 1 by decide)
  have h2 : (![Pi.single μ 1, Pi.single ν 1] : Fin 2 → M4) ∘ Equiv.swap 0 1
      = ![Pi.single ν 1, Pi.single μ 1] := by
    funext k
    fin_cases k <;> simp
  rw [h2] at h
  exact h

/-- A 2-form is determined by its components. -/
theorem comps_injective {ω₁ ω₂ : TwoForm} (h : comps ω₁ = comps ω₂) : ω₁ = ω₂ := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine Module.Basis.ext_alternating (Pi.basisFun ℝ (Fin 4)) fun v _ => ?_
  have h1 := congrFun (congrFun h (v 0)) (v 1)
  simp only [comps, Matrix.of_apply] at h1
  have h2 : (fun i => (Pi.basisFun ℝ (Fin 4)) (v i))
      = ![Pi.single (v 0) (1 : ℝ), Pi.single (v 1) 1] := by
    funext k
    fin_cases k <;> simp [Pi.basisFun_apply]
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap]
  rw [h2]
  exact h1

theorem ofMatrix_comps (ω : TwoForm) : ofMatrix (comps ω) = ω := by
  apply comps_injective
  rw [comps_ofMatrix, comps_transpose]
  ext μ ν
  simp
  ring

theorem comps_ofMatrix_of_transpose_eq_neg {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : Aᵀ = -A) :
    comps (ofMatrix A) = A := by
  rw [comps_ofMatrix, hA]
  ext μ ν
  simp
  ring

theorem comps_smul (c : ℝ) (ω : TwoForm) : comps (c • ω) = c • comps ω := by
  ext μ ν
  simp [comps]

/-- Matrix of a linear map of space-time in the coordinate basis: entry `(α, μ)` is
`(L e_μ)_α`. -/
noncomputable def matOf (L : M4 →L[ℝ] M4) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' (L : M4 →ₗ[ℝ] M4)

theorem matOf_apply (L : M4 →L[ℝ] M4) (α μ : Fin 4) : matOf L α μ = L (Pi.single μ 1) α := by
  have h : (fun j' => if j' = μ then (1 : ℝ) else 0) = Pi.single μ 1 := by
    funext j'
    simp [Pi.single_apply]
  unfold matOf
  rw [LinearMap.toMatrix'_apply, h]
  rfl

theorem matOf_mulVec (L : M4 →L[ℝ] M4) (u : M4) : matOf L *ᵥ u = L u := by
  unfold matOf
  rw [LinearMap.toMatrix'_mulVec]
  rfl

/-- The pull-back of the 2-form of a matrix `A` by a linear map is the 2-form of the congruent
matrix. -/
theorem ofMatrix_comp (A : Matrix (Fin 4) (Fin 4) ℝ) (L : M4 →L[ℝ] M4) :
    (ofMatrix A).compContinuousLinearMap L = ofMatrix ((matOf L)ᵀ * A * matOf L) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ofMatrix_apply,
    Function.comp_apply, ← matOf_mulVec]
  simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Components of the pull-back of a 2-form by a linear map `L`: `Jᵀ ω J` with `J` the matrix
of `L`. -/
theorem comps_comp (ω : TwoForm) (L : M4 →L[ℝ] M4) :
    comps (ω.compContinuousLinearMap L) = (matOf L)ᵀ * comps ω * matOf L := by
  conv_lhs => rw [← ofMatrix_comps ω]
  rw [ofMatrix_comp]
  apply comps_ofMatrix_of_transpose_eq_neg
  simp [Matrix.transpose_mul, comps_transpose, Matrix.mul_assoc]

/-! ## Part 4. The source-free Maxwell equations and their conformal invariance -/

/-- Hodge dual of a 2-form in the metric with component matrix `g`. -/
noncomputable def hodgeStar (g : Matrix (Fin 4) (Fin 4) ℝ) (ω : TwoForm) : TwoForm :=
  ofMatrix (hodge g (comps ω))

theorem comps_hodgeStar (g : Matrix (Fin 4) (Fin 4) ℝ) (ω : TwoForm) :
    comps (hodgeStar g ω) = hodge g (comps ω) :=
  comps_ofMatrix_of_transpose_eq_neg (hodge_transpose g (comps ω))

/-- Weyl invariance of the Hodge dual of 2-forms: `⋆` for `c g` equals `⋆` for `g`. -/
theorem hodgeStar_smul_metric (g : Matrix (Fin 4) (Fin 4) ℝ) (ω : TwoForm) {c : ℝ} (hc : c ≠ 0)
    (hg : g.det ≠ 0) : hodgeStar (c • g) ω = hodgeStar g ω := by
  unfold hodgeStar
  rw [hodge_smul g (comps ω) hc hg]

/-- The Hodge dual commutes with linear pull-back up to the sign of the determinant. -/
theorem hodgeStar_comp (g : Matrix (Fin 4) (Fin 4) ℝ) (ω : TwoForm) (L : M4 →L[ℝ] M4)
    (hL : (matOf L).det ≠ 0) :
    hodgeStar ((matOf L)ᵀ * g * matOf L) (ω.compContinuousLinearMap L)
      = (|(matOf L).det| / (matOf L).det) • (hodgeStar g ω).compContinuousLinearMap L := by
  apply comps_injective
  rw [comps_hodgeStar, comps_comp, hodge_congr _ _ _ hL, comps_smul, comps_comp, comps_hodgeStar]

/-- Jacobian matrix (the slopes) of a map `φ` of space-time: entry `(α, μ)` is `∂_μ φ^α`. -/
noncomputable def jac (φ : M4 → M4) (x : M4) : Matrix (Fin 4) (Fin 4) ℝ :=
  matOf (fderiv ℝ φ x)

/-- Pull-back of a field of 2-forms along a map `φ` of space-time. -/
noncomputable def pullback (φ : M4 → M4) (F : M4 → TwoForm) (x : M4) : TwoForm :=
  (F (φ x)).compContinuousLinearMap (fderiv ℝ φ x)

/-- The pulled-back field has components `Jᵀ F(φ x) J`. -/
theorem comps_pullback (φ : M4 → M4) (F : M4 → TwoForm) (x : M4) :
    comps (pullback φ F x) = (jac φ x)ᵀ * comps (F (φ x)) * jac φ x :=
  comps_comp _ _

/-- The field `F` satisfies the source-free Maxwell equations at the event `x` in the metric
field `g`: `F` and `⋆F` are differentiable at `x`, and `dF = 0`, `d⋆F = 0` there. -/
def MaxwellAt (g : M4 → Matrix (Fin 4) (Fin 4) ℝ) (F : M4 → TwoForm) (x : M4) : Prop :=
  DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ (fun y => hodgeStar (g y) (F y)) x ∧
    extDeriv F x = 0 ∧ extDeriv (fun y => hodgeStar (g y) (F y)) x = 0

theorem maxwellAt_congr_metric {g₁ g₂ : M4 → Matrix (Fin 4) (Fin 4) ℝ} {F : M4 → TwoForm}
    {x : M4} (h : g₁ =ᶠ[𝓝 x] g₂) : MaxwellAt g₁ F x ↔ MaxwellAt g₂ F x := by
  have h' : (fun y => hodgeStar (g₁ y) (F y)) =ᶠ[𝓝 x] fun y => hodgeStar (g₂ y) (F y) := by
    filter_upwards [h] with y hy
    rw [hy]
  unfold MaxwellAt
  rw [h'.differentiableAt_iff, h'.extDeriv_eq]

/-- Weyl invariance: the source-free Maxwell equations in the metric `c g`, `c` any function
without zeros near `x`, are the source-free Maxwell equations in the metric `g`. -/
theorem maxwellAt_weyl {g : M4 → Matrix (Fin 4) (Fin 4) ℝ} {F : M4 → TwoForm} {c : M4 → ℝ}
    {x : M4} (hc : ∀ᶠ y in 𝓝 x, c y ≠ 0) (hg : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0) :
    MaxwellAt (fun y => c y • g y) F x ↔ MaxwellAt g F x := by
  have h' : (fun y => hodgeStar (c y • g y) (F y)) =ᶠ[𝓝 x] fun y => hodgeStar (g y) (F y) := by
    filter_upwards [hc, hg] with y hcy hgy
    exact hodgeStar_smul_metric (g y) (F y) hcy hgy
  unfold MaxwellAt
  rw [h'.differentiableAt_iff, h'.extDeriv_eq]

theorem differentiableAt_pullback {φ : M4 → M4} {F : M4 → TwoForm} {x : M4}
    (hφ : ContDiffAt ℝ 2 φ x) (hF : DifferentiableAt ℝ F (φ x)) :
    DifferentiableAt ℝ (pullback φ F) x := by
  have hφ1 : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hφ2 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (hF.comp x hφ1).continuousAlternatingMapCompContinuousLinearMap hφ2

/-- The exterior derivative commutes with pull-back, so closed forms pull back to closed
forms. -/
theorem extDeriv_pullback_eq_zero {φ : M4 → M4} {F : M4 → TwoForm} {x : M4}
    (hφ : ContDiffAt ℝ 2 φ x) (hF : DifferentiableAt ℝ F (φ x)) (h0 : extDeriv F (φ x) = 0) :
    extDeriv (pullback φ F) x = 0 := by
  have h := extDeriv_pullback (ω := F) (f := φ) (x := x) hF hφ (by simp)
  change extDeriv (fun y => (F (φ y)).compContinuousLinearMap (fderiv ℝ φ y)) x = 0
  rw [h, h0]
  ext v
  simp

theorem continuousAt_det_jac {φ : M4 → M4} {x : M4} (hφ : ContDiffAt ℝ 2 φ x) :
    ContinuousAt (fun y => (jac φ y).det) x := by
  have hd : ContinuousAt (fderiv ℝ φ) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).continuousAt
  have hent : ∀ α μ : Fin 4, ContinuousAt (fun y => jac φ y α μ) x := by
    intro α μ
    have h1 : ContinuousAt (fun y => fderiv ℝ φ y (Pi.single μ (1 : ℝ))) x :=
      hd.clm_apply continuousAt_const
    simp only [jac, matOf_apply]
    exact continuousAt_pi.1 h1 α
  have hmat : ContinuousAt (fun y => jac φ y) x :=
    continuousAt_pi.2 fun α => continuousAt_pi.2 fun μ => hent α μ
  exact (continuous_id.matrix_det.continuousAt).comp hmat

theorem eventually_sign_det_jac {φ : M4 → M4} {x : M4} (hφ : ContDiffAt ℝ 2 φ x)
    (hJ : (jac φ x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (jac φ y).det ≠ 0 ∧
      |(jac φ y).det| / (jac φ y).det = |(jac φ x).det| / (jac φ x).det := by
  have hcont := continuousAt_det_jac hφ
  rcases lt_or_gt_of_ne hJ with hneg | hpos
  · filter_upwards [hcont.eventually (gt_mem_nhds hneg)] with y hy
    refine ⟨hy.ne, ?_⟩
    rw [abs_of_neg hy, abs_of_neg hneg, neg_div_self hy.ne, neg_div_self hneg.ne]
  · filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with y hy
    refine ⟨hy.ne', ?_⟩
    rw [abs_of_pos hy, abs_of_pos hpos, div_self hy.ne', div_self hpos.ne']

/-- General covariance of the source-free Maxwell equations: if `F` satisfies them at `φ x`
in the metric `g`, the pulled-back field satisfies them at `x` in the pulled-back metric
`Jᵀ g(φ ·) J`, for every twice continuously differentiable `φ` with invertible Jacobian at
`x`, orientation preserving or reversing. -/
theorem maxwellAt_pullback {g : M4 → Matrix (Fin 4) (Fin 4) ℝ} {F : M4 → TwoForm} {φ : M4 → M4}
    {x : M4} (hφ : ContDiffAt ℝ 2 φ x) (hJ : (jac φ x).det ≠ 0) (hF : MaxwellAt g F (φ x)) :
    MaxwellAt (fun y => (jac φ y)ᵀ * g (φ y) * jac φ y) (pullback φ F) x := by
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hF
  have hstar : (fun y => hodgeStar ((jac φ y)ᵀ * g (φ y) * jac φ y) (pullback φ F y))
      =ᶠ[𝓝 x] (|(jac φ x).det| / (jac φ x).det) •
        pullback φ (fun z => hodgeStar (g z) (F z)) := by
    filter_upwards [eventually_sign_det_jac hφ hJ] with y hy
    rw [Pi.smul_apply, ← hy.2]
    exact hodgeStar_comp (g (φ y)) (F (φ y)) (fderiv ℝ φ y) hy.1
  have hd : DifferentiableAt ℝ (pullback φ (fun z => hodgeStar (g z) (F z))) x :=
    differentiableAt_pullback hφ hF2
  refine ⟨differentiableAt_pullback hφ hF1, ?_, extDeriv_pullback_eq_zero hφ hF1 hF3, ?_⟩
  · exact hstar.differentiableAt_iff.2 (hd.const_smul _)
  · rw [hstar.extDeriv_eq, extDeriv_smul, extDeriv_pullback_eq_zero hφ hF2 hF4, smul_zero]

/-- Conformal invariance of the source-free Maxwell equations. Let `φ` be twice continuously
differentiable at `x` and conformal for the metric `g` near `x`: `Jᵀ g(φ y) J = c(y) g(y)`
with `c` without zeros. If `F` satisfies the source-free Maxwell equations at `φ x`, then the
pulled-back field, with components `Jᵀ F(φ x) J`, satisfies them at `x`, in the same metric. -/
theorem maxwellAt_pullback_of_conformal {g : M4 → Matrix (Fin 4) (Fin 4) ℝ} {F : M4 → TwoForm}
    {φ : M4 → M4} {c : M4 → ℝ} {x : M4} (hφ : ContDiffAt ℝ 2 φ x)
    (hconf : ∀ᶠ y in 𝓝 x, (jac φ y)ᵀ * g (φ y) * jac φ y = c y • g y)
    (hc : ∀ᶠ y in 𝓝 x, c y ≠ 0) (hg : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0)
    (hF : MaxwellAt g F (φ x)) : MaxwellAt g (pullback φ F) x := by
  have hJ : (jac φ x).det ≠ 0 := by
    intro h0
    have h2 := congrArg Matrix.det hconf.self_of_nhds
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, Matrix.det_smul,
      Fintype.card_fin] at h2
    have h3 : c x ^ 4 * (g x).det = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hc.self_of_nhds (pow_eq_zero_iff (by norm_num) |>.mp h4)
    · exact hg.self_of_nhds h4
  have h3 := maxwellAt_pullback hφ hJ hF
  rw [maxwellAt_congr_metric hconf] at h3
  exact (maxwellAt_weyl hc hg).1 h3

/-- The conformal rescaling `g ↦ Ω² g` of the metric leaves the source-free Maxwell equations
unchanged. -/
theorem maxwellAt_weyl_sq {g : M4 → Matrix (Fin 4) (Fin 4) ℝ} {F : M4 → TwoForm} {Ω : M4 → ℝ}
    {x : M4} (hΩ : ∀ᶠ y in 𝓝 x, Ω y ≠ 0) (hg : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0) :
    MaxwellAt (fun y => Ω y ^ 2 • g y) F x ↔ MaxwellAt g F x :=
  maxwellAt_weyl (hΩ.mono fun _ h => pow_ne_zero 2 h) hg

/-- Solutions on a region go to solutions: if `φ` is twice continuously differentiable and
conformal on an open set `U`, maps `U` into `V`, and `F` satisfies the source-free Maxwell
equations on `V`, then the pulled-back field satisfies them on `U`. -/
theorem maxwell_on_pullback_of_conformal {g : M4 → Matrix (Fin 4) (Fin 4) ℝ} {F : M4 → TwoForm}
    {φ : M4 → M4} {c : M4 → ℝ} {U V : Set M4} (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U)
    (hmaps : Set.MapsTo φ U V)
    (hconf : ∀ y ∈ U, (jac φ y)ᵀ * g (φ y) * jac φ y = c y • g y)
    (hc : ∀ y ∈ U, c y ≠ 0) (hg : ∀ y ∈ U, (g y).det ≠ 0)
    (hF : ∀ z ∈ V, MaxwellAt g F z) : ∀ y ∈ U, MaxwellAt g (pullback φ F) y := by
  intro y hy
  have hn : U ∈ 𝓝 y := hU.mem_nhds hy
  exact maxwellAt_pullback_of_conformal (hφ.contDiffAt hn) (eventually_of_mem hn hconf)
    (eventually_of_mem hn hc) (eventually_of_mem hn hg) (hF _ (hmaps hy))

/-- A constant field satisfies the source-free Maxwell equations in a constant metric. -/
theorem maxwellAt_const (g₀ : Matrix (Fin 4) (Fin 4) ℝ) (ω : TwoForm) (x : M4) :
    MaxwellAt (fun _ => g₀) (fun _ => ω) x := by
  refine ⟨differentiableAt_const _, differentiableAt_const _, ?_, ?_⟩
  · ext v
    rw [extDeriv_apply (differentiableAt_const _)]
    simp
  · ext v
    rw [extDeriv_apply (differentiableAt_const _)]
    simp

/-! ## Part 5. Conformal maps of flat space-time -/

/-- The affine map `y ↦ Λ y + b` of space-time. -/
def affineMap (Λ : Matrix (Fin 4) (Fin 4) ℝ) (b : M4) (y : M4) : M4 := Λ *ᵥ y + b

theorem affineMap_eq (Λ : Matrix (Fin 4) (Fin 4) ℝ) (b : M4) :
    affineMap Λ b = fun y => (LinearMap.toContinuousLinearMap (Matrix.toLin' Λ)) y + b := by
  funext y
  simp [affineMap]

theorem hasFDerivAt_affineMap (Λ : Matrix (Fin 4) (Fin 4) ℝ) (b x : M4) :
    HasFDerivAt (affineMap Λ b) (LinearMap.toContinuousLinearMap (Matrix.toLin' Λ)) x := by
  rw [affineMap_eq]
  exact (ContinuousLinearMap.hasFDerivAt _).add_const b

theorem jac_affineMap (Λ : Matrix (Fin 4) (Fin 4) ℝ) (b x : M4) : jac (affineMap Λ b) x = Λ := by
  unfold jac
  rw [(hasFDerivAt_affineMap Λ b x).fderiv]
  ext α μ
  rw [matOf_apply]
  simp

theorem contDiff_affineMap (Λ : Matrix (Fin 4) (Fin 4) ℝ) (b : M4) :
    ContDiff ℝ 2 (affineMap Λ b) := by
  rw [affineMap_eq]
  exact (ContinuousLinearMap.contDiff _).add contDiff_const

/-- Affine conformal maps of a constant metric `g₀` (Lorentz transformations, translations,
dilations, reflections and their products, when `g₀` is the Minkowski metric) carry solutions
of the source-free Maxwell equations to solutions. -/
theorem maxwellAt_pullback_affine {g₀ : Matrix (Fin 4) (Fin 4) ℝ} (hg₀ : g₀.det ≠ 0)
    {F : M4 → TwoForm} {Λ : Matrix (Fin 4) (Fin 4) ℝ} (b : M4) {k : ℝ} (hk : k ≠ 0)
    (hΛ : Λᵀ * g₀ * Λ = k • g₀) {x : M4}
    (hF : MaxwellAt (fun _ => g₀) F (affineMap Λ b x)) :
    MaxwellAt (fun _ => g₀) (pullback (affineMap Λ b) F) x :=
  maxwellAt_pullback_of_conformal (c := fun _ => k) (contDiff_affineMap Λ b).contDiffAt
    (Eventually.of_forall fun y => by rw [jac_affineMap]; exact hΛ)
    (Eventually.of_forall fun _ => hk) (Eventually.of_forall fun _ => hg₀) hF

theorem affineMap_smul_one (s : ℝ) :
    affineMap (s • (1 : Matrix (Fin 4) (Fin 4) ℝ)) 0 = fun y => s • y := by
  funext y
  simp [affineMap, Matrix.smul_mulVec]

/-- Dilations `y ↦ s y`, `s ≠ 0`, carry solutions to solutions. -/
theorem maxwellAt_pullback_dilation {g₀ : Matrix (Fin 4) (Fin 4) ℝ} (hg₀ : g₀.det ≠ 0)
    {F : M4 → TwoForm} {s : ℝ} (hs : s ≠ 0) {x : M4}
    (hF : MaxwellAt (fun _ => g₀) F (s • x)) :
    MaxwellAt (fun _ => g₀) (pullback (fun y => s • y) F) x := by
  have hΛ : (s • (1 : Matrix (Fin 4) (Fin 4) ℝ))ᵀ * g₀ * (s • (1 : Matrix (Fin 4) (Fin 4) ℝ))
      = (s * s) • g₀ := by
    simp [smul_smul]
  have h := maxwellAt_pullback_affine hg₀ (F := F) (0 : M4) (mul_ne_zero hs hs) hΛ (x := x)
  rw [affineMap_smul_one] at h
  exact h hF

/-- The dilated field has components `s² F(s x)`. -/
theorem comps_pullback_dilation (F : M4 → TwoForm) (s : ℝ) (x : M4) :
    comps (pullback (fun y => s • y) F x) = s ^ 2 • comps (F (s • x)) := by
  rw [comps_pullback, ← affineMap_smul_one, jac_affineMap]
  simp [smul_smul, pow_two]

/-- Minkowski square `x·x = x₀² - x₁² - x₂² - x₃²`. -/
def minkSq (x : M4) : ℝ := x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2

theorem minkSq_eq_dotProduct (x : M4) : minkSq x = x ⬝ᵥ minkowski *ᵥ x := by
  simp [minkSq, minkowski, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four]
  ring

/-- The differential of the Minkowski square. -/
noncomputable def dMinkSq (x : M4) : M4 →L[ℝ] ℝ :=
  (2 * x 0) • ContinuousLinearMap.proj 0 - (2 * x 1) • ContinuousLinearMap.proj 1
    - (2 * x 2) • ContinuousLinearMap.proj 2 - (2 * x 3) • ContinuousLinearMap.proj 3

theorem hasFDerivAt_minkSq (x : M4) : HasFDerivAt minkSq (dMinkSq x) x := by
  have h : ∀ i : Fin 4, HasFDerivAt (fun y : M4 => y i ^ 2)
      ((2 * x i) • (ContinuousLinearMap.proj i : M4 →L[ℝ] ℝ)) x := by
    intro i
    have hi : HasFDerivAt (fun y : M4 => y i) (ContinuousLinearMap.proj i : M4 →L[ℝ] ℝ) x :=
      hasFDerivAt_apply i x
    have h1 := hi.mul hi
    have h2 : (fun y : M4 => y i ^ 2) = fun y => y i * y i := by
      funext y
      ring
    rw [h2]
    convert h1 using 1
    ext v
    simp
    ring
  exact (((h 0).sub (h 1)).sub (h 2)).sub (h 3)

/-- The inversion `x ↦ x / (x·x)` of Minkowski space, off the light cone `x·x = 0`. -/
noncomputable def inversion (x : M4) : M4 := (minkSq x)⁻¹ • x

/-- The differential of the inversion. -/
noncomputable def dInversion (x : M4) : M4 →L[ℝ] M4 :=
  (minkSq x)⁻¹ • ContinuousLinearMap.id ℝ M4
    + ((ContinuousLinearMap.toSpanSingleton ℝ (-(minkSq x ^ 2)⁻¹)).comp (dMinkSq x)).smulRight x

theorem hasFDerivAt_inversion {x : M4} (hx : minkSq x ≠ 0) :
    HasFDerivAt inversion (dInversion x) x := by
  have h1 : HasFDerivAt (fun y => (minkSq y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(minkSq x ^ 2)⁻¹)).comp (dMinkSq x)) x :=
    (hasFDerivAt_inv hx).comp x (hasFDerivAt_minkSq x)
  exact h1.smul (hasFDerivAt_id x)

/-- The slopes of the inversion: `J = (x·x)⁻¹ 1 - 2 (x·x)⁻² x (η x)ᵀ`. -/
theorem jac_inversion {x : M4} (hx : minkSq x ≠ 0) :
    jac inversion x = (minkSq x)⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℝ)
      - (2 * (minkSq x ^ 2)⁻¹) • Matrix.vecMulVec x (minkowski *ᵥ x) := by
  unfold jac
  rw [(hasFDerivAt_inversion hx).fderiv]
  ext α μ
  rw [matOf_apply]
  fin_cases α <;> fin_cases μ <;>
    simp [dInversion, dMinkSq, minkowski, Matrix.vecMulVec_apply, Matrix.mulVec_diagonal] <;>
    ring

/-- The inversion is conformal: its slopes pull the Minkowski metric back to `(x·x)⁻²` times
itself. -/
theorem inversion_conformal {x : M4} (hx : minkSq x ≠ 0) :
    (jac inversion x)ᵀ * minkowski * jac inversion x = (minkSq x ^ 2)⁻¹ • minkowski := by
  rw [jac_inversion hx]
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, minkowski, Matrix.vecMulVec_apply,
      Matrix.mulVec_diagonal, Matrix.one_apply] <;>
    (simp only [minkSq] at hx ⊢; field_simp; ring)

theorem contDiffAt_inversion {x : M4} (hx : minkSq x ≠ 0) : ContDiffAt ℝ 2 inversion x := by
  have h1 : ContDiff ℝ 2 (fun y : M4 => y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) := by
    fun_prop
  exact (h1.contDiffAt.inv hx).smul contDiffAt_id

/-- The inversion carries solutions of the source-free Maxwell equations off the light cone
to solutions: if `F` satisfies them at `x/(x·x)`, the field `Jᵀ F(x/(x·x)) J` satisfies them
at `x`. -/
theorem maxwellAt_pullback_inversion {F : M4 → TwoForm} {x : M4} (hx : minkSq x ≠ 0)
    (hF : MaxwellAt (fun _ => minkowski) F (inversion x)) :
    MaxwellAt (fun _ => minkowski) (pullback inversion F) x := by
  have hne : ∀ᶠ y in 𝓝 x, minkSq y ≠ 0 :=
    (hasFDerivAt_minkSq x).continuousAt.eventually_ne hx
  refine maxwellAt_pullback_of_conformal (c := fun y => (minkSq y ^ 2)⁻¹)
    (contDiffAt_inversion hx) ?_ ?_ ?_ hF
  · filter_upwards [hne] with y hy using inversion_conformal hy
  · filter_upwards [hne] with y hy using inv_ne_zero (pow_ne_zero 2 hy)
  · exact Eventually.of_forall fun _ => by rw [minkowski_det]; norm_num

theorem minkSq_smul (a : ℝ) (x : M4) : minkSq (a • x) = a ^ 2 * minkSq x := by
  simp [minkSq]
  ring

/-- The inversion maps the complement of the light cone to itself. -/
theorem minkSq_inversion {x : M4} (hx : minkSq x ≠ 0) :
    minkSq (inversion x) = (minkSq x)⁻¹ := by
  unfold inversion
  rw [minkSq_smul]
  field_simp

/-- The inversion is its own inverse off the light cone. -/
theorem inversion_inversion {x : M4} (hx : minkSq x ≠ 0) : inversion (inversion x) = x := by
  have h2 : inversion (inversion x) = (minkSq (inversion x))⁻¹ • inversion x := rfl
  rw [h2, minkSq_inversion hx, inv_inv]
  unfold inversion
  rw [smul_smul, mul_inv_cancel₀ hx, one_smul]

/-- Poincaré maps `y ↦ Λ y + b`, `Λᵀ η Λ = η`, carry solutions to solutions. -/
theorem maxwellAt_pullback_poincare {F : M4 → TwoForm} {Λ : Matrix (Fin 4) (Fin 4) ℝ} (b : M4)
    (hΛ : Λᵀ * minkowski * Λ = minkowski) {x : M4}
    (hF : MaxwellAt (fun _ => minkowski) F (affineMap Λ b x)) :
    MaxwellAt (fun _ => minkowski) (pullback (affineMap Λ b) F) x :=
  maxwellAt_pullback_affine (by rw [minkowski_det]; norm_num) b one_ne_zero
    (by rw [one_smul]; exact hΛ) hF

theorem matOf_comp (A B : M4 →L[ℝ] M4) : matOf (A.comp B) = matOf A * matOf B := by
  unfold matOf
  rw [ContinuousLinearMap.coe_comp]
  exact LinearMap.toMatrix'_comp _ _

/-- The special conformal map `x ↦ I(I(x) + b)`, with `I` the inversion. -/
noncomputable def specialConformal (b : M4) (x : M4) : M4 := inversion (inversion x + b)

/-- Chain rule for the slopes of a special conformal map. -/
theorem jac_specialConformal (b : M4) {x : M4} (hx : minkSq x ≠ 0)
    (hy : minkSq (inversion x + b) ≠ 0) :
    jac (specialConformal b) x = jac inversion (inversion x + b) * jac inversion x := by
  have h1 : HasFDerivAt (fun y => inversion y + b) (dInversion x) x :=
    (hasFDerivAt_inversion hx).add_const b
  have h2 : HasFDerivAt inversion (dInversion (inversion x + b)) (inversion x + b) :=
    hasFDerivAt_inversion hy
  have h3 : HasFDerivAt (specialConformal b)
      ((dInversion (inversion x + b)).comp (dInversion x)) x := h2.comp x h1
  unfold jac
  rw [h3.fderiv, (hasFDerivAt_inversion hx).fderiv, h2.fderiv, matOf_comp]

/-- A special conformal map is conformal, with the product of the two inversion factors. -/
theorem specialConformal_conformal (b : M4) {x : M4} (hx : minkSq x ≠ 0)
    (hy : minkSq (inversion x + b) ≠ 0) :
    (jac (specialConformal b) x)ᵀ * minkowski * jac (specialConformal b) x
      = ((minkSq (inversion x + b) ^ 2)⁻¹ * (minkSq x ^ 2)⁻¹) • minkowski := by
  have e : (jac inversion (inversion x + b) * jac inversion x)ᵀ * minkowski
        * (jac inversion (inversion x + b) * jac inversion x)
      = (jac inversion x)ᵀ * ((jac inversion (inversion x + b))ᵀ * minkowski
        * jac inversion (inversion x + b)) * jac inversion x := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [jac_specialConformal b hx hy, e, inversion_conformal hy, Matrix.mul_smul, Matrix.smul_mul,
    inversion_conformal hx, smul_smul]

theorem contDiffAt_specialConformal (b : M4) {x : M4} (hx : minkSq x ≠ 0)
    (hy : minkSq (inversion x + b) ≠ 0) : ContDiffAt ℝ 2 (specialConformal b) x :=
  (contDiffAt_inversion hy).comp x ((contDiffAt_inversion hx).add contDiffAt_const)

/-- Special conformal maps carry solutions of the source-free Maxwell equations to solutions,
wherever `x` and `I(x) + b` are off the light cone. -/
theorem maxwellAt_pullback_specialConformal {F : M4 → TwoForm} (b : M4) {x : M4}
    (hx : minkSq x ≠ 0) (hy : minkSq (inversion x + b) ≠ 0)
    (hF : MaxwellAt (fun _ => minkowski) F (specialConformal b x)) :
    MaxwellAt (fun _ => minkowski) (pullback (specialConformal b) F) x := by
  have hne1 : ∀ᶠ y in 𝓝 x, minkSq y ≠ 0 :=
    (hasFDerivAt_minkSq x).continuousAt.eventually_ne hx
  have hc2 : ContinuousAt (fun y => minkSq (inversion y + b)) x :=
    ContinuousAt.comp (g := minkSq) (hasFDerivAt_minkSq _).continuousAt
      ((hasFDerivAt_inversion hx).continuousAt.add continuousAt_const)
  have hne2 : ∀ᶠ y in 𝓝 x, minkSq (inversion y + b) ≠ 0 := hc2.eventually_ne hy
  refine maxwellAt_pullback_of_conformal
    (c := fun y => (minkSq (inversion y + b) ^ 2)⁻¹ * (minkSq y ^ 2)⁻¹)
    (contDiffAt_specialConformal b hx hy) ?_ ?_ ?_ hF
  · filter_upwards [hne1, hne2] with y h1 h2 using specialConformal_conformal b h1 h2
  · filter_upwards [hne1, hne2] with y h1 h2 using
      mul_ne_zero (inv_ne_zero (pow_ne_zero 2 h2)) (inv_ne_zero (pow_ne_zero 2 h1))
  · exact Eventually.of_forall fun _ => by rw [minkowski_det]; norm_num

/-! ## Part 6. The three-vector form of the equations in Minkowski space -/

/-- Coordinate derivative `∂_μ f` at `x`. -/
noncomputable def cd (μ : Fin 4) (f : M4 → ℝ) (x : M4) : ℝ := fderiv ℝ f x (Pi.single μ 1)

/-- Spatial divergence `∂_1 V_1 + ∂_2 V_2 + ∂_3 V_3` at `x`. -/
noncomputable def div3 (V : M4 → Fin 3 → ℝ) (x : M4) : ℝ :=
  cd 1 (fun y => V y 0) x + cd 2 (fun y => V y 1) x + cd 3 (fun y => V y 2) x

/-- Spatial curl at `x`. -/
noncomputable def curl3 (V : M4 → Fin 3 → ℝ) (x : M4) : Fin 3 → ℝ :=
  ![cd 2 (fun y => V y 2) x - cd 3 (fun y => V y 1) x,
    cd 3 (fun y => V y 0) x - cd 1 (fun y => V y 2) x,
    cd 1 (fun y => V y 1) x - cd 2 (fun y => V y 0) x]

/-- Time derivative `∂_0 V` at `x`. -/
noncomputable def dt3 (V : M4 → Fin 3 → ℝ) (x : M4) : Fin 3 → ℝ :=
  ![cd 0 (fun y => V y 0) x, cd 0 (fun y => V y 1) x, cd 0 (fun y => V y 2) x]

/-- The source-free Maxwell equations for `E` and `B` at `x`, light speed one:
`div E = 0`, `div B = 0`, `∂_t B + curl E = 0`, `∂_t E - curl B = 0`. -/
def VectorMaxwellAt (E B : M4 → Fin 3 → ℝ) (x : M4) : Prop :=
  div3 E x = 0 ∧ div3 B x = 0 ∧ dt3 B x + curl3 E x = 0 ∧ dt3 E x - curl3 B x = 0

/-- Electric field of a 2-form: `E_i = F_{0i}`. -/
def elecOf (ω : TwoForm) : Fin 3 → ℝ := ![comps ω 0 1, comps ω 0 2, comps ω 0 3]

/-- Magnetic field of a 2-form: `F_{ij} = -ε_{ijk} B_k`. -/
def magnOf (ω : TwoForm) : Fin 3 → ℝ := ![-comps ω 2 3, comps ω 1 3, -comps ω 1 2]

theorem comps_eq_fieldMatrix (ω : TwoForm) : comps ω = fieldMatrix (elecOf ω) (magnOf ω) := by
  have h : ∀ i j, comps ω j i = -comps ω i j := fun i j => by
    have := congrFun (congrFun (comps_transpose ω) i) j
    simpa using this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fieldMatrix, elecOf, magnOf] <;>
    first
    | exact h _ _
    | linarith [h 0 0, h 1 1, h 2 2, h 3 3]

/-- The Minkowski Hodge dual in terms of the fields: `E ↦ -B`. -/
theorem elecOf_hodgeStar (ω : TwoForm) : elecOf (hodgeStar minkowski ω) = -magnOf ω := by
  unfold elecOf
  rw [comps_hodgeStar, comps_eq_fieldMatrix ω, hodge_minkowski_fieldMatrix]
  funext i
  fin_cases i <;> simp [fieldMatrix]

/-- The Minkowski Hodge dual in terms of the fields: `B ↦ E`. -/
theorem magnOf_hodgeStar (ω : TwoForm) : magnOf (hodgeStar minkowski ω) = elecOf ω := by
  unfold magnOf
  rw [comps_hodgeStar, comps_eq_fieldMatrix ω, hodge_minkowski_fieldMatrix]
  funext i
  fin_cases i <;> simp [fieldMatrix]

/-- The derivative `∂_a ω_{bc}` of a component of a field of 2-forms at `x`. -/
noncomputable def dcomp (G : M4 → TwoForm) (x : M4) (a b c : Fin 4) : ℝ :=
  fderiv ℝ (fun y => G y ![Pi.single b 1, Pi.single c 1]) x (Pi.single a 1)

theorem extDeriv_apply_three {G : M4 → TwoForm} {x : M4} (hG : DifferentiableAt ℝ G x)
    (p q r : M4) :
    extDeriv G x ![p, q, r] = fderiv ℝ (fun y => G y ![q, r]) x p
      - fderiv ℝ (fun y => G y ![p, r]) x q + fderiv ℝ (fun y => G y ![p, q]) x r := by
  have h0 : Fin.removeNth (0 : Fin 3) ![p, q, r] = ![q, r] := by
    funext k
    fin_cases k <;> rfl
  have h1 : Fin.removeNth (1 : Fin 3) ![p, q, r] = ![p, r] := by
    funext k
    fin_cases k <;> rfl
  have h2 : Fin.removeNth (2 : Fin 3) ![p, q, r] = ![p, q] := by
    funext k
    fin_cases k <;> rfl
  rw [extDeriv_apply hG, Fin.sum_univ_three, h0, h1, h2]
  simp
  ring

/-- The components `(dω)_{abc} = ∂_a ω_{bc} - ∂_b ω_{ac} + ∂_c ω_{ab}` of the exterior
derivative of a field of 2-forms. -/
theorem extDeriv_basis {G : M4 → TwoForm} {x : M4} (hG : DifferentiableAt ℝ G x)
    (a b c : Fin 4) :
    extDeriv G x ![Pi.single a 1, Pi.single b 1, Pi.single c 1]
      = dcomp G x a b c - dcomp G x b a c + dcomp G x c a b :=
  extDeriv_apply_three hG _ _ _

/-- A 3-form on space-time that vanishes on the four increasing triples of coordinate vectors
is zero. -/
theorem threeForm_eq_zero (ρ : M4 [⋀^Fin 3]→L[ℝ] ℝ)
    (h012 : ρ ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] = 0)
    (h013 : ρ ![Pi.single 0 1, Pi.single 1 1, Pi.single 3 1] = 0)
    (h023 : ρ ![Pi.single 0 1, Pi.single 2 1, Pi.single 3 1] = 0)
    (h123 : ρ ![Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] = 0) : ρ = 0 := by
  have s01 : ∀ p q r : M4, ρ ![q, p, r] = -ρ ![p, q, r] := fun p q r => by
    have h := ρ.toAlternatingMap.map_swap ![p, q, r] (show (0 : Fin 3) ≠ 1 by decide)
    have h2 : (![p, q, r] : Fin 3 → M4) ∘ Equiv.swap 0 1 = ![q, p, r] := by
      funext k
      fin_cases k <;> simp [Equiv.swap_apply_of_ne_of_ne]
    rw [h2] at h
    exact h
  have s12 : ∀ p q r : M4, ρ ![p, r, q] = -ρ ![p, q, r] := fun p q r => by
    have h := ρ.toAlternatingMap.map_swap ![p, q, r] (show (1 : Fin 3) ≠ 2 by decide)
    have h2 : (![p, q, r] : Fin 3 → M4) ∘ Equiv.swap 1 2 = ![p, r, q] := by
      funext k
      fin_cases k <;> simp [Equiv.swap_apply_of_ne_of_ne]
    rw [h2] at h
    exact h
  have t01 : ∀ p q r : M4, ρ ![p, q, r] = 0 → ρ ![q, p, r] = 0 := fun p q r h => by
    rw [s01, h, neg_zero]
  have t12 : ∀ p q r : M4, ρ ![p, q, r] = 0 → ρ ![p, r, q] = 0 := fun p q r h => by
    rw [s12, h, neg_zero]
  have z01 : ∀ p r : M4, ρ ![p, p, r] = 0 := fun p r =>
    ρ.map_eq_zero_of_eq ![p, p, r] (i := 0) (j := 1) rfl (by decide)
  have z12 : ∀ p q : M4, ρ ![p, q, q] = 0 := fun p q =>
    ρ.map_eq_zero_of_eq ![p, q, q] (i := 1) (j := 2) rfl (by decide)
  have z02 : ∀ p q : M4, ρ ![p, q, p] = 0 := fun p q =>
    ρ.map_eq_zero_of_eq ![p, q, p] (i := 0) (j := 2) rfl (by decide)
  have hall : ∀ a b c : Fin 4,
      ρ ![Pi.single a (1 : ℝ), Pi.single b (1 : ℝ), Pi.single c (1 : ℝ)] = 0 := by
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
      | exact z01 _ _
      | exact z12 _ _
      | exact z02 _ _
      | exact h012 | exact h013 | exact h023 | exact h123
      | exact t01 _ _ _ h012 | exact t01 _ _ _ h013 | exact t01 _ _ _ h023
      | exact t01 _ _ _ h123
      | exact t12 _ _ _ h012 | exact t12 _ _ _ h013 | exact t12 _ _ _ h023
      | exact t12 _ _ _ h123
      | exact t01 _ _ _ (t12 _ _ _ h012) | exact t01 _ _ _ (t12 _ _ _ h013)
      | exact t01 _ _ _ (t12 _ _ _ h023) | exact t01 _ _ _ (t12 _ _ _ h123)
      | exact t12 _ _ _ (t01 _ _ _ h012) | exact t12 _ _ _ (t01 _ _ _ h013)
      | exact t12 _ _ _ (t01 _ _ _ h023) | exact t12 _ _ _ (t01 _ _ _ h123)
      | exact t01 _ _ _ (t12 _ _ _ (t01 _ _ _ h012))
      | exact t01 _ _ _ (t12 _ _ _ (t01 _ _ _ h013))
      | exact t01 _ _ _ (t12 _ _ _ (t01 _ _ _ h023))
      | exact t01 _ _ _ (t12 _ _ _ (t01 _ _ _ h123))
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine Module.Basis.ext_alternating (Pi.basisFun ℝ (Fin 4)) fun v _ => ?_
  have h2 : (fun i => (Pi.basisFun ℝ (Fin 4)) (v i))
      = ![Pi.single (v 0) (1 : ℝ), Pi.single (v 1) 1, Pi.single (v 2) 1] := by
    funext k
    fin_cases k <;> simp [Pi.basisFun_apply]
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap]
  rw [h2]
  simpa using hall (v 0) (v 1) (v 2)

theorem cd_elecOf (G : M4 → TwoForm) (x : M4) (μ : Fin 4) :
    cd μ (fun y => elecOf (G y) 0) x = dcomp G x μ 0 1 ∧
    cd μ (fun y => elecOf (G y) 1) x = dcomp G x μ 0 2 ∧
    cd μ (fun y => elecOf (G y) 2) x = dcomp G x μ 0 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cd, dcomp, elecOf, comps]

theorem cd_magnOf (G : M4 → TwoForm) (x : M4) (μ : Fin 4) :
    cd μ (fun y => magnOf (G y) 0) x = -dcomp G x μ 2 3 ∧
    cd μ (fun y => magnOf (G y) 1) x = dcomp G x μ 1 3 ∧
    cd μ (fun y => magnOf (G y) 2) x = -dcomp G x μ 1 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cd, dcomp, magnOf, comps]

/-- A differentiable field of 2-forms is closed at `x` exactly when its magnetic part has zero
divergence and `∂_t B + curl E = 0` there. -/
theorem extDeriv_eq_zero_iff_vector {G : M4 → TwoForm} {x : M4} (hG : DifferentiableAt ℝ G x) :
    extDeriv G x = 0 ↔
      div3 (fun y => magnOf (G y)) x = 0 ∧
        dt3 (fun y => magnOf (G y)) x + curl3 (fun y => elecOf (G y)) x = 0 := by
  have hdiv : div3 (fun y => magnOf (G y)) x
      = -(dcomp G x 1 2 3 - dcomp G x 2 1 3 + dcomp G x 3 1 2) := by
    simp only [div3, (cd_magnOf G x 1).1, (cd_magnOf G x 2).2.1, (cd_magnOf G x 3).2.2]
    ring
  have hv : dt3 (fun y => magnOf (G y)) x + curl3 (fun y => elecOf (G y)) x
      = ![-(dcomp G x 0 2 3 - dcomp G x 2 0 3 + dcomp G x 3 0 2),
          dcomp G x 0 1 3 - dcomp G x 1 0 3 + dcomp G x 3 0 1,
          -(dcomp G x 0 1 2 - dcomp G x 1 0 2 + dcomp G x 2 0 1)] := by
    funext i
    fin_cases i <;>
      simp [dt3, curl3, (cd_magnOf G x 0).1, (cd_magnOf G x 0).2.1, (cd_magnOf G x 0).2.2,
        (cd_elecOf G x 1).2.1, (cd_elecOf G x 1).2.2, (cd_elecOf G x 2).1, (cd_elecOf G x 2).2.2,
        (cd_elecOf G x 3).1, (cd_elecOf G x 3).2.1] <;> ring
  rw [hdiv, hv]
  constructor
  · intro h
    have h012 := extDeriv_basis hG 0 1 2
    have h013 := extDeriv_basis hG 0 1 3
    have h023 := extDeriv_basis hG 0 2 3
    have h123 := extDeriv_basis hG 1 2 3
    rw [h] at h012 h013 h023 h123
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h012 h013 h023 h123
    refine ⟨by linarith, ?_⟩
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro ⟨h1, h2⟩
    have e0 := congrFun h2 0
    have e1 := congrFun h2 1
    have e2 := congrFun h2 2
    simp at e0 e1 e2
    apply threeForm_eq_zero
    · rw [extDeriv_basis hG]
      linarith
    · rw [extDeriv_basis hG]
      linarith
    · rw [extDeriv_basis hG]
      linarith
    · rw [extDeriv_basis hG]
      linarith

/-- In Minkowski space the equations `dF = 0`, `d⋆F = 0` are the source-free Maxwell equations
of the fields `E_i = F_{0i}` and `B` with `F_{ij} = -ε_{ijk} B_k`:
`div E = 0`, `div B = 0`, `∂_t B + curl E = 0`, `∂_t E - curl B = 0`. -/
theorem maxwellAt_minkowski_iff {F : M4 → TwoForm} {x : M4} :
    MaxwellAt (fun _ => minkowski) F x ↔
      DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ (fun y => hodgeStar minkowski (F y)) x ∧
        VectorMaxwellAt (fun y => elecOf (F y)) (fun y => magnOf (F y)) x := by
  have hstarE : (fun y => elecOf (hodgeStar minkowski (F y))) = fun y => -magnOf (F y) :=
    funext fun y => elecOf_hodgeStar (F y)
  have hstarB : (fun y => magnOf (hodgeStar minkowski (F y))) = fun y => elecOf (F y) :=
    funext fun y => magnOf_hodgeStar (F y)
  have hneg : dt3 (fun y => elecOf (F y)) x + curl3 (fun y => -magnOf (F y)) x
      = dt3 (fun y => elecOf (F y)) x - curl3 (fun y => magnOf (F y)) x := by
    funext i
    fin_cases i <;> simp [dt3, curl3, cd, sub_eq_add_neg] <;> ring
  unfold MaxwellAt VectorMaxwellAt
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have a := (extDeriv_eq_zero_iff_vector h1).1 h3
    have b := (extDeriv_eq_zero_iff_vector h2).1 h4
    rw [hstarE, hstarB, hneg] at b
    exact ⟨h1, h2, b.1, a.1, a.2, b.2⟩
  · rintro ⟨h1, h2, hE, hB, hFar, hAmp⟩
    refine ⟨h1, h2, (extDeriv_eq_zero_iff_vector h1).2 ⟨hB, hFar⟩, ?_⟩
    refine (extDeriv_eq_zero_iff_vector h2).2 ?_
    rw [hstarE, hstarB, hneg]
    exact ⟨hE, hAmp⟩

/-! ## Part 7. Explicit instances of the hypotheses -/

/-- In dimension two the trace is not zero: for the Euclidean metric and the field with
`F_{01} = 1` it equals `-1`. -/
theorem witness_trace_dim_two :
    emTrace (1 : Matrix (Fin 2) (Fin 2) ℝ) !![0, 1; -1, 0] = -1 := by
  have hinv : fieldInvariant (1 : Matrix (Fin 2) (Fin 2) ℝ) !![0, 1; -1, 0] = 2 := by
    unfold fieldInvariant
    rw [inv_one, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]
    norm_num
  rw [emTrace_eq _ _ (by simp), hinv]
  norm_num

/-- A field in Minkowski space with nonzero energy-momentum tensor (`T_{00} = 1/2`) and zero
trace. -/
theorem witness_minkowski_trace :
    emTensor minkowski (fieldMatrix ![1, 0, 0] 0) 0 0 = 1 / 2 ∧
      emTrace minkowski (fieldMatrix ![1, 0, 0] 0) = 0 := by
  refine ⟨?_, emTrace_four _ _ (by rw [minkowski_det]; norm_num)⟩
  rw [emTensor_minkowski_fieldMatrix]
  simp [energyDensity, Fin.sum_univ_three]

/-- A constant field of 2-forms with `E = (1, 0, 0)` and `B = 0`. -/
noncomputable def constField : TwoForm := ofMatrix (fieldMatrix ![1, 0, 0] 0)

theorem comps_constField : comps constField = fieldMatrix ![1, 0, 0] 0 :=
  comps_ofMatrix_of_transpose_eq_neg (fieldMatrix_transpose _ _)

theorem constField_ne_zero : constField ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun comps_constField 0) 1
  rw [h] at h1
  simp [comps, fieldMatrix] at h1

/-- The time reflection composed with the dilation by `2`. -/
def reflectDilate : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-2, 2, 2, 2]

theorem reflectDilate_conformal :
    reflectDilateᵀ * minkowski * reflectDilate = (4 : ℝ) • minkowski := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflectDilate, minkowski, Matrix.mul_apply, Matrix.diagonal_apply] <;> norm_num

theorem reflectDilate_det : reflectDilate.det = -16 := by
  simp [reflectDilate, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

/-- An orientation-reversing conformal map (determinant `-16`, factor `4`) applied to a nonzero
solution gives a solution. -/
theorem witness_orientation_reversing (x : M4) :
    MaxwellAt (fun _ => minkowski) (pullback (affineMap reflectDilate 0) fun _ => constField) x :=
  maxwellAt_pullback_affine (by rw [minkowski_det]; norm_num) 0 (by norm_num)
    reflectDilate_conformal (maxwellAt_const _ _ _)

/-- The inversion applied to a nonzero constant solution gives a solution at the event
`(1, 0, 0, 0)`, which is off the light cone. -/
theorem witness_inversion :
    MaxwellAt (fun _ => minkowski) (pullback inversion fun _ => constField) (Pi.single 0 1) :=
  maxwellAt_pullback_inversion (by simp [minkSq]) (maxwellAt_const _ _ _)

/-- A Weyl rescaling by a factor that is not constant: the constant field satisfies the
equations in the metric `exp(2 x⁰) η`. -/
theorem witness_weyl (x : M4) :
    MaxwellAt (fun y => Real.exp (y 0) ^ 2 • minkowski) (fun _ => constField) x :=
  (maxwellAt_weyl_sq (Eventually.of_forall fun y => (Real.exp_pos (y 0)).ne')
    (Eventually.of_forall fun _ => by rw [minkowski_det]; norm_num)).2 (maxwellAt_const _ _ _)

end W38E0162

import Mathlib

/-!
# Q-0112: isotropic oscillator degeneracy and SU(3)

Catalog statement: "Derive the degeneracies (n + 1)(n + 2)/2 of the three-dimensional isotropic
oscillator from its SU(3) symmetry."

This file is self-contained over Mathlib. The oscillator is its energy operator
`oscHam ħ m ω = -(ħ²/2m) Δ + (m ω²/2) r²`, a differential operator on the Schwartz functions of
three real variables, `𝓢(Fin 3 → ℝ, ℂ)`. Every statement below is proved for this operator. No
ladder rule, no level formula and no counting rule is put in by hand.

## The objects

* `mulS i` and `dS i`: multiplication by the coordinate `x i` and the derivative along it, as
  linear operators on Schwartz space; `lapS`, `rsqS` and the Hamiltonian `oscHam ħ m ω`.
* `lowS κ i = κ x i + ∂ i` and `raiseS κ i = κ x i - ∂ i` (not normalized); the scale is
  `κ = m ω / ħ`.
* The nine operators `genS κ i j`, equal to `1/(2κ)` times `raiseS κ i` after `lowS κ j`, and
  the number operator `numS κ`, the sum of the three `genS κ i i`.
* `gaussS κ`: the Gaussian `exp (-(κ/2) r²)` as a Schwartz function (the zero function by
  convention when `κ ≤ 0`).
* `fock κ`: the linear map from polynomials in three variables to Schwartz space that sends a
  monomial to the matching product of raising operators applied to the Gaussian (`fock_X_mul`,
  `fock_C`); `level κ n`: the image of the homogeneous polynomials of degree n.
* `pairL φ ψ`: the pairing `∫ conj φ * ψ` over three-dimensional space; `normSqS φ`: `∫ |φ|²`.
* `sub3 M`: the substitution `X j ↦ ∑ i, M i j X i` on polynomials, for a 3 by 3 complex matrix
  M (`sub3_one`, `sub3_mul`). A matrix acts on the states of the levels by `sub3` on the
  polynomial of a Fock state.

## Headline theorems

* `oscHam_eq` (for `ħ, m, ω ≠ 0`): `oscHam ħ m ω ψ = ħ ω (numS (m ω / ħ) ψ + (3/2) ψ)` for every
  Schwartz function ψ.
* `genS_comm` (for `κ ≠ 0`): `[E i j, E k l] = δ_jk E i l - δ_li E k j` for the nine operators
  `E i j = genS κ i j`, on all of Schwartz space. `genS_oscHam` (for `ħ, m, ω ≠ 0`): each of the
  nine commutes with the Hamiltonian. `genS_sub_genS` (for `κ ≠ 0`):
  `E i j - E j i = x i ∂ j - x j ∂ i`. `pairL_genS`: the adjoint of `E i j` for the pairing is
  `E j i`.
* `oscHam_fock` (for `ħ, m, ω > 0`): the Fock state of a homogeneous polynomial of degree n is
  an eigenvector of the Hamiltonian with eigenvalue `ħ ω (n + 3/2)`. `fock_injective` (for
  `κ > 0`): the Fock map is injective.
* `oscHam_eigen` (for `ħ, m, ω > 0`), completeness inside Schwartz space: every nonzero Schwartz
  function ψ with `oscHam ħ m ω ψ = E ψ` has `E = ħ ω (n + 3/2)` for a whole number n, and
  lies in `level (m ω / ħ) n`. Its steps: `pairL_raiseS` (integration by parts),
  `re_nonneg_of_numS_eigen` (positivity), `eq_smul_gaussS_of_lowS_eq_zero` (a function
  annihilated by the three lowering operators is a multiple of the Gaussian), `numS_eigen`.
* `eigenspace_oscHam` (for `ħ, m, ω > 0`): the eigenspace of the Hamiltonian for the eigenvalue
  `ħ ω (n + 3/2)`, inside Schwartz space, is `level (m ω / ħ) n`. `eigenspace_oscHam_eq_bot`: a
  number not of that form has no nonzero Schwartz eigenfunction.
* `degeneracy` (for `ħ, m, ω > 0`): that eigenspace has dimension `(n + 1) (n + 2) / 2`
  (`finrank_level`, `finrank_homogeneous`).
* `level_irreducible_genS` (for `κ > 0`): a subspace of `level κ n` that is not zero and is
  carried into itself by the six operators `genS κ i j` with `i ≠ j` is the whole level.
* The group: `pairL_fock_sub3` (for `κ > 0` and `star U * U = 1`): the substitution by U
  keeps the pairing of Fock states. `fock_sub3_mem_level` and `oscHam_fock_sub3`: the
  substitution by any matrix carries each level into itself, with the same eigenvalue.
  `fock_sub3_congr` (for `κ > 0`): the action on Fock states is well defined.
* `level_irreducible_SU3` (for `κ > 0`): a subspace of `level κ n` that is not zero and is
  carried into itself by the substitutions of all matrices of
  `Matrix.specialUnitaryGroup (Fin 3) ℂ` is the whole level. On polynomials this is
  `level_irreducible_group`, proved from `level_irreducible` through `lie_mem_of_family`
  (rotations with a rational parameter in two coordinate planes) and two diagonal matrices.

## The legacy premises of this square

* "accepted-law-of-motion": not used. No definition and no hypothesis in this file refers to
  time or to a rule of evolution. The levels are eigenspaces of `oscHam`, and "conserved" is
  here the proved statement `genS_oscHam`.
* "mode-is-counter": not used as an assumption. That each direction holds a whole number of
  units is here a theorem about the differential operator: `numS_eigen` and `eigenspace_numS`
  (the eigenvalues of the number operator on Schwartz space are the whole numbers, with
  eigenspaces the levels), with `fock_X_mul` and `lowS_fock` for the steps up and down.
* "scope-flp25-q-0112" (each of the three directions read as a counter at the common rate): not
  used. It is replaced by `oscHam_eq`, an identity of operators proved from the definition of
  `oscHam`, and by `oscHam_eigen` and `eigenspace_oscHam`.
* The Fock form, granted in the earlier record, is here derived: `fock`, `oscHam_fock`,
  `genS_fock`, `eigenspace_oscHam`.

## Scope / Not claimed

* Eigenfunctions are sought inside Schwartz space. That every square integrable eigenfunction
  is a Schwartz function is not proved. No Hilbert space completion, no self-adjoint extension
  and no spectral theorem appear.
* A matrix acts on the span of the levels through `sub3` on the polynomial of a Fock state. No
  operator on all of Schwartz space or on square integrable functions is constructed for a
  group element, and no continuity in the group element is stated.
* The pairing is kept for every matrix U with `star U * U = 1`; the multiplet statement
  `level_irreducible_SU3` is for the group SU(3).
* The passage from the group to the nine operators is carried out inside the proof of
  `level_irreducible_group`; no exponential formula relating a general group element to the
  nine operators is stated.
* No statement about which physical system realizes this operator.
-/

namespace W51_Q0112

section Gauss

open scoped SchwartzMap ContDiff

/-! ### The Gaussian on three-dimensional space -/

/-- The Gaussian `exp (-(κ/2) (x₀² + x₁² + x₂²))` on three-dimensional space, complex-valued. -/
noncomputable def gaussFun (κ : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  ((Real.exp (-(κ / 2) * ∑ i, x i ^ 2) : ℝ) : ℂ)

/-- The Gaussian vanishes nowhere. -/
theorem gaussFun_ne_zero (κ : ℝ) (x : Fin 3 → ℝ) : gaussFun κ x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

/-- The Gaussians of scales `-κ` and `κ` multiply to one at every point. -/
theorem gaussFun_neg_mul (κ : ℝ) (x : Fin 3 → ℝ) : gaussFun (-κ) x * gaussFun κ x = 1 := by
  have h : -(-κ / 2) * ∑ i, x i ^ 2 + -(κ / 2) * ∑ i, x i ^ 2 = 0 := by ring
  rw [gaussFun, gaussFun, ← Complex.ofReal_mul, ← Real.exp_add, h, Real.exp_zero,
    Complex.ofReal_one]

/-- The Gaussian is smooth. -/
theorem contDiff_gaussFun (κ : ℝ) : ContDiff ℝ ∞ (gaussFun κ) :=
  Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp
      (contDiff_const.mul (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2)))

/-- The real-linear functional `v ↦ (v i : ℂ)` on three-dimensional space. -/
noncomputable def coordL (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

/-- The coordinate functional returns the `i`-th coordinate as a complex number. -/
theorem coordL_apply (i : Fin 3) (v : Fin 3 → ℝ) : coordL i v = (v i : ℂ) := rfl

/-- The derivative of the sum of the squares of the three coordinates. -/
theorem hasFDerivAt_sumSq (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ => ∑ i, y i ^ 2)
      (∑ i, (2 * x i) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) x := by
  refine HasFDerivAt.fun_sum fun i _ => ?_
  refine ((hasFDerivAt_apply i x).pow 2).congr_fderiv ?_
  simp

/-- The derivative of the Gaussian at `x` is `∑ i, (-(κ xᵢ) * gaussian x) • (i-th coordinate)`. -/
theorem hasFDerivAt_gaussFun (κ : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (gaussFun κ) (∑ i, (-((κ * x i : ℝ) : ℂ) * gaussFun κ x) • coordL i) x := by
  have he := ((hasFDerivAt_sumSq x).const_mul (-(κ / 2))).exp
  have hc := (Complex.ofRealCLM.hasFDerivAt
    (x := Real.exp (-(κ / 2) * ∑ i, x i ^ 2))).comp x he
  refine hc.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [gaussFun, coordL_apply, Fin.sum_univ_three]
  ring

/-- The derivative of the Gaussian along the `i`-th coordinate direction is
`-(κ xᵢ)` times the Gaussian. -/
theorem fderiv_gaussFun (κ : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    fderiv ℝ (gaussFun κ) x (Pi.single i 1) = -((κ * x i : ℝ) : ℂ) * gaussFun κ x := by
  rw [(hasFDerivAt_gaussFun κ x).fderiv, ContinuousLinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [ContinuousLinearMap.smul_apply, coordL_apply, Pi.single_eq_same, Complex.ofReal_one,
      smul_eq_mul, mul_one]
  · intro j _ hji
    rw [ContinuousLinearMap.smul_apply, coordL_apply, Pi.single_eq_of_ne hji,
      Complex.ofReal_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-! ### Polynomials times the Gaussian -/

/-- The value of a complex polynomial in three variables at a real point. -/
noncomputable def pvalFun (p : MvPolynomial (Fin 3) ℂ) (x : Fin 3 → ℝ) : ℂ :=
  MvPolynomial.eval (fun i => (x i : ℂ)) p

/-- The value of a constant polynomial. -/
theorem pvalFun_C (a : ℂ) (x : Fin 3 → ℝ) : pvalFun (MvPolynomial.C a) x = a := by
  simp [pvalFun]

/-- The value of a sum of polynomials. -/
theorem pvalFun_add (p q : MvPolynomial (Fin 3) ℂ) (x : Fin 3 → ℝ) :
    pvalFun (p + q) x = pvalFun p x + pvalFun q x := by
  simp [pvalFun]

/-- The value of a polynomial times a variable. -/
theorem pvalFun_mul_X (p : MvPolynomial (Fin 3) ℂ) (j : Fin 3) (x : Fin 3 → ℝ) :
    pvalFun (p * MvPolynomial.X j) x = pvalFun p x * (x j : ℂ) := by
  simp [pvalFun]

/-- A polynomial function is smooth. -/
theorem contDiff_pvalFun (p : MvPolynomial (Fin 3) ℂ) : ContDiff ℝ ∞ (pvalFun p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : pvalFun (MvPolynomial.C a) = fun _ => a := funext fun x => pvalFun_C a x
    rw [h]
    exact contDiff_const
  | add p q hp hq =>
    have h : pvalFun (p + q) = fun y => pvalFun p y + pvalFun q y :=
      funext fun x => pvalFun_add p q x
    rw [h]
    exact hp.add hq
  | mul_X p j hp =>
    have h : pvalFun (p * MvPolynomial.X j) = fun y => pvalFun p y * coordL j y :=
      funext fun x => pvalFun_mul_X p j x
    rw [h]
    exact hp.mul (coordL j).contDiff

/-- The derivative of a polynomial function at `x` is
`∑ i, (value of the i-th formal derivative at x) • (i-th coordinate)`. -/
theorem hasFDerivAt_pvalFun (p : MvPolynomial (Fin 3) ℂ) (x : Fin 3 → ℝ) :
    HasFDerivAt (pvalFun p) (∑ i, pvalFun (MvPolynomial.pderiv i p) x • coordL i) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : pvalFun (MvPolynomial.C a) = fun _ => a := funext fun y => pvalFun_C a y
    have h0 : (∑ i, pvalFun (MvPolynomial.pderiv i (MvPolynomial.C a)) x • coordL i) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [MvPolynomial.pderiv_C, pvalFun, map_zero]
        exact zero_smul ℂ (coordL i)
    rw [h, h0]
    exact hasFDerivAt_const a x
  | add p q hp hq =>
    have h : pvalFun (p + q) = fun y => pvalFun p y + pvalFun q y :=
      funext fun y => pvalFun_add p q y
    rw [h]
    refine (hp.add hq).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, coordL_apply,
      smul_eq_mul, map_add, pvalFun_add, Fin.sum_univ_three]
    ring
  | mul_X p j hp =>
    have h : pvalFun (p * MvPolynomial.X j) = fun y => pvalFun p y * coordL j y :=
      funext fun y => pvalFun_mul_X p j y
    rw [h]
    refine (hp.fun_mul (coordL j).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    fin_cases j <;>
      simp [pvalFun, coordL_apply, Fin.sum_univ_three] <;> ring

/-- A polynomial times the Gaussian. -/
noncomputable def wfFun (κ : ℝ) (p : MvPolynomial (Fin 3) ℂ) (x : Fin 3 → ℝ) : ℂ :=
  pvalFun p x * gaussFun κ x

/-- A polynomial times the Gaussian is smooth. -/
theorem contDiff_wfFun (κ : ℝ) (p : MvPolynomial (Fin 3) ℂ) : ContDiff ℝ ∞ (wfFun κ p) :=
  (contDiff_pvalFun p).mul (contDiff_gaussFun κ)

/-- The derivative of a polynomial times the Gaussian is again of that form in each coordinate:
the polynomial `p` is replaced by `∂ᵢ p - κ Xᵢ p`. -/
theorem hasFDerivAt_wfFun (κ : ℝ) (p : MvPolynomial (Fin 3) ℂ) (x : Fin 3 → ℝ) :
    HasFDerivAt (wfFun κ p)
      (∑ i, wfFun κ (MvPolynomial.pderiv i p - MvPolynomial.C (κ : ℂ) * MvPolynomial.X i * p) x •
        coordL i) x := by
  refine ((hasFDerivAt_pvalFun p x).fun_mul (hasFDerivAt_gaussFun κ x)).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  simp [wfFun, pvalFun, coordL_apply, Fin.sum_univ_three]
  ring

/-- The real-linear map `z ↦ z • (i-th coordinate functional)`. -/
noncomputable def smulCoordL (i : Fin 3) : ℂ →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℂ) (coordL i)

/-- The derivative of a polynomial times the Gaussian, as a function of the point. -/
theorem fderiv_wfFun_eq (κ : ℝ) (p : MvPolynomial (Fin 3) ℂ) :
    fderiv ℝ (wfFun κ p) = fun y => ∑ i, smulCoordL i
      (wfFun κ (MvPolynomial.pderiv i p - MvPolynomial.C (κ : ℂ) * MvPolynomial.X i * p) y) :=
  funext fun y => (hasFDerivAt_wfFun κ p y).fderiv

/-- The derivative of order `n` of a sum of three functions, each a fixed continuous linear map
applied to a scalar function of class `C^n`, is bounded by the derivatives of order `n` of the
three scalar functions. -/
theorem norm_iteratedFDeriv_sum_comp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Fin 3 → ℂ →L[ℝ] F) (f : Fin 3 → (Fin 3 → ℝ) → ℂ) (n : ℕ)
    (hf : ∀ i, ContDiff ℝ (n : WithTop ℕ∞) (f i)) (x : Fin 3 → ℝ) :
    ‖iteratedFDeriv ℝ n (fun y => ∑ i, L i (f i y)) x‖
      ≤ ∑ i, ‖L i‖ * ‖iteratedFDeriv ℝ n (f i) x‖ := by
  have hcd : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      ContDiff ℝ (n : WithTop ℕ∞) (fun y => L i (f i y)) :=
    fun i _ => (L i).contDiff.comp (hf i)
  have hsum : iteratedFDeriv ℝ n (fun y => ∑ i, L i (f i y)) x
      = ∑ i, iteratedFDeriv ℝ n (fun y => L i (f i y)) x := by
    rw [iteratedFDeriv_sum hcd, Finset.sum_apply]
  rw [hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (L i).norm_iteratedFDeriv_comp_left (hf i).contDiffAt le_rfl

/-- The derivative of order `n + 1` of a polynomial times the Gaussian is bounded by the
derivatives of order `n` of three functions of the same form. -/
theorem norm_iteratedFDeriv_succ_wfFun_le (κ : ℝ) (p : MvPolynomial (Fin 3) ℂ) (n : ℕ)
    (x : Fin 3 → ℝ) :
    ‖iteratedFDeriv ℝ (n + 1) (wfFun κ p) x‖ ≤
      ∑ i, ‖smulCoordL i‖ * ‖iteratedFDeriv ℝ n
        (wfFun κ (MvPolynomial.pderiv i p - MvPolynomial.C (κ : ℂ) * MvPolynomial.X i * p)) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, fderiv_wfFun_eq]
  exact norm_iteratedFDeriv_sum_comp_le smulCoordL
    (fun i => wfFun κ (MvPolynomial.pderiv i p - MvPolynomial.C (κ : ℂ) * MvPolynomial.X i * p)) n
    (fun i => contDiff_infty.mp (contDiff_wfFun κ
      (MvPolynomial.pderiv i p - MvPolynomial.C (κ : ℂ) * MvPolynomial.X i * p)) n) x

/-! ### Decay -/

/-- The square of the sup norm of a point is at most the sum of the squares of its coordinates. -/
theorem sq_norm_le_sum_sq (x : Fin 3 → ℝ) : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
  have h : ‖x‖ ≤ Real.sqrt (∑ i, x i ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  calc ‖x‖ ^ 2 ≤ Real.sqrt (∑ i, x i ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) h 2
    _ = ∑ i, x i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))

/-- For `s ≥ 1` and `c > 0`, the product `s ^ M * exp (-(c s²))` is at most `M! / c ^ M`. -/
theorem pow_mul_exp_neg_le {c : ℝ} (hc : 0 < c) (M : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    s ^ M * Real.exp (-(c * s ^ 2)) ≤ (M.factorial : ℝ) / c ^ M := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have h1 : (c * s ^ 2) ^ M / (M.factorial : ℝ) ≤ Real.exp (c * s ^ 2) :=
    Real.pow_div_factorial_le_exp (c * s ^ 2) (mul_nonneg hc.le (sq_nonneg s)) M
  have h2 : (c * s ^ 2) ^ M ≤ Real.exp (c * s ^ 2) * (M.factorial : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr M.factorial_pos)).mp h1
  have h3 : s ^ M * c ^ M ≤ (c * s ^ 2) ^ M :=
    calc s ^ M * c ^ M ≤ (s ^ M * s ^ M) * c ^ M :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (pow_nonneg hs0 M) (one_le_pow₀ hs)) (pow_pos hc M).le
      _ = (c * s ^ 2) ^ M := by ring
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hc M)]
  calc s ^ M * (Real.exp (c * s ^ 2))⁻¹ * c ^ M
      = (s ^ M * c ^ M) * (Real.exp (c * s ^ 2))⁻¹ := by ring
    _ ≤ (Real.exp (c * s ^ 2) * (M.factorial : ℝ)) * (Real.exp (c * s ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_right (h3.trans h2) (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = (M.factorial : ℝ) := by
        rw [mul_comm (Real.exp (c * s ^ 2)), mul_assoc,
          mul_inv_cancel₀ (Real.exp_pos (c * s ^ 2)).ne', mul_one]

/-- For `κ > 0`, every power of `1 + ‖x‖` times the Gaussian weight is bounded. -/
theorem gauss_bound {κ : ℝ} (hκ : 0 < κ) (M : ℕ) :
    ∃ B : ℝ, ∀ x : Fin 3 → ℝ, (1 + ‖x‖) ^ M * Real.exp (-(κ / 2) * ∑ i, x i ^ 2) ≤ B := by
  refine ⟨Real.exp (κ / 2) * ((M.factorial : ℝ) / (κ / 4) ^ M), fun x => ?_⟩
  have hs : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  have hexp : -(κ / 2) * ∑ i, x i ^ 2 ≤ κ / 2 + -(κ / 4 * (1 + ‖x‖) ^ 2) := by
    nlinarith [mul_nonneg hκ.le (sq_nonneg (1 - ‖x‖)),
      mul_le_mul_of_nonneg_left (sq_norm_le_sum_sq x) hκ.le]
  calc (1 + ‖x‖) ^ M * Real.exp (-(κ / 2) * ∑ i, x i ^ 2)
      ≤ (1 + ‖x‖) ^ M * Real.exp (κ / 2 + -(κ / 4 * (1 + ‖x‖) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
          (pow_nonneg (zero_le_one.trans hs) M)
    _ = Real.exp (κ / 2) * ((1 + ‖x‖) ^ M * Real.exp (-(κ / 4 * (1 + ‖x‖) ^ 2))) := by
        rw [Real.exp_add]
        ring
    _ ≤ Real.exp (κ / 2) * ((M.factorial : ℝ) / (κ / 4) ^ M) :=
        mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le (div_pos hκ four_pos) M hs)
          (Real.exp_pos _).le

/-- A polynomial function grows at most like a power of `1 + ‖x‖`. -/
theorem pvalFun_growth (p : MvPolynomial (Fin 3) ℂ) :
    ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧ ∀ x : Fin 3 → ℝ, ‖pvalFun p x‖ ≤ A * (1 + ‖x‖) ^ d := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖, 0, norm_nonneg a, fun x => ?_⟩
    rw [pvalFun_C, pow_zero, mul_one]
  | add p q hp hq =>
    obtain ⟨A₁, d₁, hA₁, h₁⟩ := hp
    obtain ⟨A₂, d₂, hA₂, h₂⟩ := hq
    refine ⟨A₁ + A₂, max d₁ d₂, add_nonneg hA₁ hA₂, fun x => ?_⟩
    have hx : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    rw [pvalFun_add]
    calc ‖pvalFun p x + pvalFun q x‖ ≤ ‖pvalFun p x‖ + ‖pvalFun q x‖ := norm_add_le _ _
      _ ≤ A₁ * (1 + ‖x‖) ^ d₁ + A₂ * (1 + ‖x‖) ^ d₂ := add_le_add (h₁ x) (h₂ x)
      _ ≤ A₁ * (1 + ‖x‖) ^ max d₁ d₂ + A₂ * (1 + ‖x‖) ^ max d₁ d₂ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left d₁ d₂)) hA₁)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right d₁ d₂)) hA₂)
      _ = (A₁ + A₂) * (1 + ‖x‖) ^ max d₁ d₂ := by ring
  | mul_X p j hp =>
    obtain ⟨A, d, hA, h⟩ := hp
    refine ⟨A, d + 1, hA, fun x => ?_⟩
    have hxj : ‖(x j : ℂ)‖ ≤ 1 + ‖x‖ := by
      rw [Complex.norm_real]
      exact (norm_le_pi_norm x j).trans (le_add_of_nonneg_left zero_le_one)
    rw [pvalFun_mul_X, norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (h x) hxj (norm_nonneg _)
      (mul_nonneg hA (pow_nonneg (add_nonneg zero_le_one (norm_nonneg x)) d))

/-- For `κ > 0`, a polynomial times the Gaussian, multiplied by any power of `‖x‖`,
is bounded. -/
theorem wfFun_decay_zero {κ : ℝ} (hκ : 0 < κ) (p : MvPolynomial (Fin 3) ℂ) (k : ℕ) :
    ∃ B : ℝ, ∀ x : Fin 3 → ℝ, ‖x‖ ^ k * ‖wfFun κ p x‖ ≤ B := by
  obtain ⟨A, d, hA, hp⟩ := pvalFun_growth p
  obtain ⟨B, hB⟩ := gauss_bound hκ (k + d)
  refine ⟨A * B, fun x => ?_⟩
  have hx0 : (0 : ℝ) ≤ 1 + ‖x‖ := add_nonneg zero_le_one (norm_nonneg x)
  have hg : ‖gaussFun κ x‖ = Real.exp (-(κ / 2) * ∑ i, x i ^ 2) := by
    rw [gaussFun, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [wfFun, norm_mul, hg]
  calc ‖x‖ ^ k * (‖pvalFun p x‖ * Real.exp (-(κ / 2) * ∑ i, x i ^ 2))
      ≤ (1 + ‖x‖) ^ k * (A * (1 + ‖x‖) ^ d * Real.exp (-(κ / 2) * ∑ i, x i ^ 2)) :=
        mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k)
          (mul_le_mul_of_nonneg_right (hp x) (Real.exp_pos _).le)
          (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (pow_nonneg hx0 k)
    _ = A * ((1 + ‖x‖) ^ (k + d) * Real.exp (-(κ / 2) * ∑ i, x i ^ 2)) := by
        rw [pow_add]
        ring
    _ ≤ A * B := mul_le_mul_of_nonneg_left (hB x) hA

/-- For `κ > 0`, every derivative of a polynomial times the Gaussian, multiplied by any power
of `‖x‖`, is bounded. -/
theorem wfFun_decay {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ∀ (p : MvPolynomial (Fin 3) ℂ) (k : ℕ), ∃ B : ℝ, ∀ x : Fin 3 → ℝ,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (wfFun κ p) x‖ ≤ B := by
  induction n with
  | zero =>
    intro p k
    obtain ⟨B, hB⟩ := wfFun_decay_zero hκ p k
    refine ⟨B, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact hB x
  | succ n ih =>
    intro p k
    refine ⟨∑ i, ‖smulCoordL i‖ * Classical.choose
      (ih (MvPolynomial.pderiv i p - MvPolynomial.C (κ : ℂ) * MvPolynomial.X i * p) k),
      fun x => ?_⟩
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n + 1) (wfFun κ p) x‖
        ≤ ‖x‖ ^ k * ∑ i, ‖smulCoordL i‖ * ‖iteratedFDeriv ℝ n (wfFun κ
            (MvPolynomial.pderiv i p - MvPolynomial.C (κ : ℂ) * MvPolynomial.X i * p)) x‖ :=
          mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_succ_wfFun_le κ p n x)
            (pow_nonneg (norm_nonneg x) k)
      _ = ∑ i, ‖smulCoordL i‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (wfFun κ
            (MvPolynomial.pderiv i p - MvPolynomial.C (κ : ℂ) * MvPolynomial.X i * p)) x‖) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ ≤ ∑ i, ‖smulCoordL i‖ * Classical.choose
            (ih (MvPolynomial.pderiv i p - MvPolynomial.C (κ : ℂ) * MvPolynomial.X i * p) k) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Classical.choose_spec
              (ih (MvPolynomial.pderiv i p - MvPolynomial.C (κ : ℂ) * MvPolynomial.X i * p) k) x)
            (norm_nonneg (smulCoordL i))

/-- For `κ > 0`, every derivative of the Gaussian, multiplied by any power of `‖x‖`,
is bounded. -/
theorem gaussFun_decay {κ : ℝ} (hκ : 0 < κ) (k n : ℕ) :
    ∃ B : ℝ, ∀ x : Fin 3 → ℝ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (gaussFun κ) x‖ ≤ B := by
  have h : wfFun κ 1 = gaussFun κ := funext fun x => by
    rw [wfFun, ← MvPolynomial.C_1, pvalFun_C, one_mul]
  rw [← h]
  exact wfFun_decay hκ n 1 k

/-! ### The Gaussian and the conjugate as Schwartz functions -/

/-- The Gaussian as a Schwartz function; by convention the zero function when `κ ≤ 0`. -/
noncomputable def gaussS (κ : ℝ) : 𝓢(Fin 3 → ℝ, ℂ) :=
  if h : 0 < κ then
    { toFun := gaussFun κ
      smooth' := contDiff_gaussFun κ
      decay' := gaussFun_decay h }
  else 0

/-- For `κ > 0` the Schwartz function `gaussS κ` is the Gaussian. -/
theorem gaussS_apply {κ : ℝ} (hκ : 0 < κ) (x : Fin 3 → ℝ) : gaussS κ x = gaussFun κ x := by
  rw [gaussS, dif_pos hκ]
  rfl

/-- Pointwise complex conjugate of a Schwartz function. -/
noncomputable def conjS (ψ : 𝓢(Fin 3 → ℝ, ℂ)) : 𝓢(Fin 3 → ℝ, ℂ) where
  toFun x := (starRingEnd ℂ) (ψ x)
  smooth' := Complex.conjCLE.contDiff.comp (ψ.smooth ⊤)
  decay' k n := by
    obtain ⟨B, hB⟩ := ψ.decay' k n
    refine ⟨B, fun x => ?_⟩
    have h := Complex.conjLIE.norm_iteratedFDeriv_comp_left (⇑ψ) x n
    exact h ▸ hB x

/-- The conjugate Schwartz function takes the conjugate value at every point. -/
theorem conjS_apply (ψ : 𝓢(Fin 3 → ℝ, ℂ)) (x : Fin 3 → ℝ) :
    conjS ψ x = (starRingEnd ℂ) (ψ x) := rfl

/-- The derivative of the conjugate is the conjugate of the derivative. -/
theorem fderiv_conjS (ψ : 𝓢(Fin 3 → ℝ, ℂ)) (x v : Fin 3 → ℝ) :
    fderiv ℝ (conjS ψ) x v = (starRingEnd ℂ) (fderiv ℝ ψ x v) := by
  have h : (⇑(conjS ψ) : (Fin 3 → ℝ) → ℂ) = ⇑Complex.conjCLE ∘ ⇑ψ := rfl
  rw [h, ContinuousLinearEquiv.comp_fderiv]
  rfl

end Gauss

section Fock

open MvPolynomial

/-! ## The Fock form: polynomials in three raising variables

Pure algebra on `MvPolynomial (Fin 3) ℂ`. The variable `X i` stands for the raising operator of
direction `i`, the derivative `pderiv i` in that variable for the lowering operator, and
`eOp i j = X i * pderiv j` for the nine operators that move one unit from direction `j` to
direction `i`. -/

/-- `E i j = X i * ∂/∂X j` on polynomials in three variables. -/
noncomputable def eOp (i j : Fin 3) : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] MvPolynomial (Fin 3) ℂ :=
  LinearMap.mulLeft ℂ (X i) ∘ₗ
    (pderiv j : Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ)).toLinearMap

/-- The value of `E i j` on a polynomial. -/
theorem eOp_apply (i j : Fin 3) (f : MvPolynomial (Fin 3) ℂ) : eOp i j f = X i * pderiv j f :=
  rfl

/-- The number operator `∑ i, X i * ∂/∂X i`. -/
noncomputable def numOp : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] MvPolynomial (Fin 3) ℂ := ∑ i, eOp i i

/-- The value of the number operator on a polynomial. -/
theorem numOp_apply (f : MvPolynomial (Fin 3) ℂ) : numOp f = ∑ i, X i * pderiv i f := by
  simp only [numOp, LinearMap.sum_apply, eOp_apply]

/-- The degree of an exponent vector in three variables is the sum of its three entries. -/
theorem degree_three (β : Fin 3 →₀ ℕ) : β.degree = β 0 + β 1 + β 2 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]

/-- An exponent vector with entries `n, 0, 0` is the single exponent `n` on variable `0`. -/
theorem eq_single_zero (β : Fin 3 →₀ ℕ) (n : ℕ) (h0 : β 0 = n) (h1 : β 1 = 0) (h2 : β 2 = 0) :
    β = Finsupp.single 0 n := by
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- A polynomial is homogeneous of degree `n` exactly when every monomial that occurs in it has
degree `n`. -/
theorem isHomogeneous_iff_degree (f : MvPolynomial (Fin 3) ℂ) (n : ℕ) :
    f.IsHomogeneous n ↔ ∀ d : Fin 3 →₀ ℕ, coeff d f ≠ 0 → d.degree = n := by
  constructor
  · intro h d hd
    by_contra hne
    exact hd (h.coeff_eq_zero hne)
  · intro h d hd
    have h1 := h d hd
    rw [Finsupp.degree_eq_weight_one] at h1
    exact h1

/-- The coefficients of the derivative of a polynomial in one variable. -/
theorem coeff_pderiv (i : Fin 3) (f : MvPolynomial (Fin 3) ℂ) (β : Fin 3 →₀ ℕ) :
    coeff β (pderiv i f) = ((β i : ℂ) + 1) * coeff (β + Finsupp.single i 1) f := by
  induction f using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h : s = β + Finsupp.single i 1
    · have h1 : s - Finsupp.single i 1 = β := by rw [h, add_tsub_cancel_right]
      have h2 : ((s i : ℕ) : ℂ) = (β i : ℂ) + 1 := by rw [h]; simp
      rw [if_pos h1, if_pos h, h2]
      ring
    · rw [if_neg h]
      by_cases h1 : s - Finsupp.single i 1 = β
      · have h2 : s i = 0 := by
          by_contra hne
          exact h (by rw [← h1, Finsupp.sub_add_single_one_cancel hne])
        rw [if_pos h1, h2]
        simp
      · rw [if_neg h1, mul_zero]
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

/-- The coefficients of `E i j f`. -/
theorem coeff_eOp (i j : Fin 3) (f : MvPolynomial (Fin 3) ℂ) (β : Fin 3 →₀ ℕ) :
    coeff β (eOp i j f) = if β i = 0 then 0 else
      ((((β - Finsupp.single i 1 : Fin 3 →₀ ℕ) j : ℕ) : ℂ) + 1) *
        coeff (β - Finsupp.single i 1 + Finsupp.single j 1) f := by
  rw [eOp_apply, coeff_X_mul']
  by_cases h : β i = 0
  · rw [if_pos h, if_neg (Finsupp.notMem_support_iff.mpr h)]
  · rw [if_neg h, if_pos (Finsupp.mem_support_iff.mpr h), coeff_pderiv]

/-- The number operator multiplies the coefficient of a monomial by the monomial's degree. -/
theorem coeff_numOp (f : MvPolynomial (Fin 3) ℂ) (β : Fin 3 →₀ ℕ) :
    coeff β (numOp f) = (β.degree : ℂ) * coeff β f := by
  have key : ∀ i : Fin 3, coeff β (X i * pderiv i f) = (β i : ℂ) * coeff β f := by
    intro i
    have h0 := coeff_eOp i i f β
    rw [eOp_apply] at h0
    rw [h0]
    by_cases h : β i = 0
    · rw [if_pos h, h, Nat.cast_zero, zero_mul]
    · have h3 : (β - Finsupp.single i 1 : Fin 3 →₀ ℕ) i + 1 = β i := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      have h2 : (((β - Finsupp.single i 1 : Fin 3 →₀ ℕ) i : ℕ) : ℂ) + 1 = (β i : ℂ) := by
        exact_mod_cast h3
      rw [if_neg h, Finsupp.sub_add_single_one_cancel h, h2]
  rw [numOp_apply, coeff_sum, Finset.sum_congr rfl (fun i _ => key i), ← Finset.sum_mul,
    Finsupp.degree_eq_sum, Nat.cast_sum]

/-- On a homogeneous polynomial of degree `n` the number operator is multiplication by `n`
(Euler's identity). -/
theorem numOp_of_isHomogeneous {n : ℕ} {f : MvPolynomial (Fin 3) ℂ} (hf : f.IsHomogeneous n) :
    numOp f = (n : ℂ) • f := by
  rw [numOp_apply, hf.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]

/-- A nonzero polynomial on which the number operator acts as a number `ν` is homogeneous, and `ν`
is its degree, a natural number. -/
theorem isHomogeneous_of_numOp {ν : ℂ} {f : MvPolynomial (Fin 3) ℂ} (h : numOp f = ν • f)
    (hf : f ≠ 0) : ∃ n : ℕ, ν = n ∧ f.IsHomogeneous n := by
  have key : ∀ β : Fin 3 →₀ ℕ, coeff β f ≠ 0 → (β.degree : ℂ) = ν := by
    intro β hβ
    have h1 := congrArg (coeff β) h
    rw [coeff_numOp, coeff_smul, smul_eq_mul] at h1
    exact mul_right_cancel₀ hβ h1
  obtain ⟨β₀, hβ₀⟩ := ne_zero_iff.mp hf
  refine ⟨β₀.degree, (key β₀ hβ₀).symm, (isHomogeneous_iff_degree f _).mpr ?_⟩
  intro d hd
  have h2 : (d.degree : ℂ) = (β₀.degree : ℂ) := (key d hd).trans (key β₀ hβ₀).symm
  exact_mod_cast h2

/-- If the derivative in variable `j` vanishes, no monomial of the polynomial contains
variable `j`. -/
theorem apply_eq_zero_of_pderiv_eq_zero {f : MvPolynomial (Fin 3) ℂ} {j : Fin 3}
    (hp : pderiv j f = 0) {β : Fin 3 →₀ ℕ} (hβ : coeff β f ≠ 0) : β j = 0 := by
  by_contra hne
  have h1 := coeff_pderiv j f (β - Finsupp.single j 1)
  rw [hp, coeff_zero, Finsupp.sub_add_single_one_cancel hne] at h1
  exact hβ ((mul_eq_zero.mp h1.symm).resolve_left (Nat.cast_add_one_ne_zero _))

/-- A polynomial whose derivatives in all three variables vanish is a constant. -/
theorem eq_C_of_pderiv_eq_zero (f : MvPolynomial (Fin 3) ℂ) (h : ∀ i, pderiv i f = 0) :
    f = C (coeff 0 f) := by
  ext β
  rw [coeff_C]
  by_cases hβ : (0 : Fin 3 →₀ ℕ) = β
  · rw [if_pos hβ, hβ]
  · rw [if_neg hβ]
    by_contra hne
    exact hβ (Finsupp.ext fun i => (apply_eq_zero_of_pderiv_eq_zero (h i) hne).symm)

/-- Derivatives in two variables commute. -/
theorem pderiv_comm (i j : Fin 3) (f : MvPolynomial (Fin 3) ℂ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  ext β
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv,
    add_right_comm β (Finsupp.single j 1) (Finsupp.single i 1)]
  by_cases h : i = j
  · rw [h]
  · have e1 : (β + Finsupp.single i 1 : Fin 3 →₀ ℕ) j = β j := by
      simp [h]
    have e2 : (β + Finsupp.single j 1 : Fin 3 →₀ ℕ) i = β i := by
      simp [Ne.symm h]
    rw [e1, e2]
    ring

/-- The derivative of a variable: `1` in the same variable, `0` otherwise. -/
theorem pderiv_X_ite (a b : Fin 3) :
    pderiv a (X b : MvPolynomial (Fin 3) ℂ) = if a = b then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]
  by_cases h : a = b
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- The u(3) rule for the nine operators `E i j` on polynomials:
`[E i j, E k l] = δ_jk E i l - δ_li E k j`. -/
theorem eOp_comm (i j k l : Fin 3) (f : MvPolynomial (Fin 3) ℂ) :
    eOp i j (eOp k l f) - eOp k l (eOp i j f)
      = (if j = k then eOp i l f else 0) - (if l = i then eOp k j f else 0) := by
  simp only [eOp_apply, pderiv_mul, pderiv_X_ite, pderiv_comm l j f]
  by_cases h1 : j = k
  · by_cases h2 : l = i
    · simp only [if_pos h1, if_pos h2]
      ring
    · simp only [if_pos h1, if_neg h2]
      ring
  · by_cases h2 : l = i
    · simp only [if_neg h1, if_pos h2]
      ring
    · simp only [if_neg h1, if_neg h2]
      ring

/-- Number of monomials of degree `n` in three variables. -/
theorem finrank_homogeneous (n : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule (Fin 3) ℂ n) = (n + 1) * (n + 2) / 2 := by
  have h1 : Module.finrank ℂ (homogeneousSubmodule (Fin 3) ℂ n)
      = Module.finrank ℂ (Finsupp.supported ℂ ℂ {d : Fin 3 →₀ ℕ | d.degree = n}) := by
    rw [homogeneousSubmodule_eq_finsupp_supported]
    rfl
  have h2 := (Finsupp.supportedEquivFinsupp (M := ℂ) (R := ℂ)
    {d : Fin 3 →₀ ℕ | d.degree = n}).finrank_eq
  have h3 := Module.finrank_eq_nat_card_basis
    (Finsupp.basisSingleOne (R := ℂ) (ι := {d : Fin 3 →₀ ℕ | d.degree = n}))
  have e : {d : Fin 3 →₀ ℕ | d.degree = n} ≃ Sym (Fin 3) n :=
    (Multiset.toFinsupp (α := Fin 3)).symm.toEquiv.subtypeEquiv (by
      intro d
      rw [Set.mem_setOf_eq, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
        Multiset.toFinsupp_symm_apply, Finsupp.card_toMultiset]
      rfl)
  have h4 : 3 + n - 1 = n + 2 := by omega
  have h5 : n + 2 - 1 = n + 1 := by omega
  rw [h1, h2, h3, Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose,
    Fintype.card_fin, h4, Nat.choose_symm_add, Nat.choose_two_right, h5, Nat.mul_comm]

/-- If the only monomial of a nonzero element `f` of a submodule is the top monomial
`X 0 ^ n`, then that monomial is in the submodule. -/
theorem top_mem_of_support {n : ℕ} {W : Submodule ℂ (MvPolynomial (Fin 3) ℂ)}
    {f : MvPolynomial (Fin 3) ℂ} (hfW : f ∈ W) (hf : f ≠ 0)
    (hsupp : ∀ β : Fin 3 →₀ ℕ, coeff β f ≠ 0 → β = Finsupp.single 0 n) :
    monomial (Finsupp.single 0 n) (1 : ℂ) ∈ W := by
  have hc : coeff (Finsupp.single 0 n) f ≠ 0 := by
    obtain ⟨β, hβ⟩ := ne_zero_iff.mp hf
    rw [hsupp β hβ] at hβ
    exact hβ
  have hfm : f = monomial (Finsupp.single 0 n) (coeff (Finsupp.single 0 n) f) := by
    ext β
    rw [coeff_monomial]
    by_cases h : Finsupp.single 0 n = β
    · rw [if_pos h, h]
    · rw [if_neg h]
      by_contra hne
      exact h (hsupp β hne).symm
  have h4 := congrArg (fun g => (coeff (Finsupp.single 0 n) f)⁻¹ • g) hfm
  simp only [smul_monomial, smul_eq_mul, inv_mul_cancel₀ hc] at h4
  rw [← h4]
  exact W.smul_mem _ hfW

/-- Applying `E 0 j` (`j ≠ 0`) moves one unit into variable `0`: the exponent of variable `0` in
every monomial of the result is larger by one. -/
theorem raise_support {n k : ℕ} {f : MvPolynomial (Fin 3) ℂ} (j : Fin 3) (hj : j ≠ 0)
    (hsupp : ∀ β : Fin 3 →₀ ℕ, coeff β f ≠ 0 → n ≤ β 0 + (k + 1)) :
    ∀ β : Fin 3 →₀ ℕ, coeff β (eOp 0 j f) ≠ 0 → n ≤ β 0 + k := by
  intro β hβ
  rw [coeff_eOp] at hβ
  by_cases h0 : β 0 = 0
  · rw [if_pos h0] at hβ
    exact absurd rfl hβ
  · rw [if_neg h0] at hβ
    have h2 := hsupp _ (right_ne_zero_of_mul hβ)
    have h3 : (β - Finsupp.single 0 1 + Finsupp.single j 1 : Fin 3 →₀ ℕ) 0 = β 0 - 1 := by
      simp [hj]
    rw [h3] at h2
    omega

/-- Raising to the top: a submodule of level `n` that is kept by `E 0 1` and `E 0 2` and holds a
nonzero element holds the top monomial `X 0 ^ n`. -/
theorem top_mem_aux {n : ℕ} {W : Submodule ℂ (MvPolynomial (Fin 3) ℂ)}
    (hW : W ≤ homogeneousSubmodule (Fin 3) ℂ n)
    (h01 : ∀ f ∈ W, eOp 0 1 f ∈ W) (h02 : ∀ f ∈ W, eOp 0 2 f ∈ W) :
    ∀ k : ℕ, ∀ f ∈ W, f ≠ 0 → (∀ β : Fin 3 →₀ ℕ, coeff β f ≠ 0 → n ≤ β 0 + k) →
      monomial (Finsupp.single 0 n) (1 : ℂ) ∈ W := by
  intro k
  induction k with
  | zero =>
    intro f hfW hf hsupp
    refine top_mem_of_support hfW hf ?_
    intro β hβ
    have hdeg : β.degree = n := (isHomogeneous_iff_degree f n).mp (hW hfW) β hβ
    rw [degree_three] at hdeg
    have h0 := hsupp β hβ
    exact eq_single_zero β n (by omega) (by omega) (by omega)
  | succ k ih =>
    intro f hfW hf hsupp
    by_cases hg1 : eOp 0 1 f = 0
    · by_cases hg2 : eOp 0 2 f = 0
      · refine top_mem_of_support hfW hf ?_
        intro β hβ
        have hdeg : β.degree = n := (isHomogeneous_iff_degree f n).mp (hW hfW) β hβ
        rw [degree_three] at hdeg
        rw [eOp_apply] at hg1 hg2
        have hb1 : β 1 = 0 :=
          apply_eq_zero_of_pderiv_eq_zero ((mul_eq_zero.mp hg1).resolve_left (X_ne_zero 0)) hβ
        have hb2 : β 2 = 0 :=
          apply_eq_zero_of_pderiv_eq_zero ((mul_eq_zero.mp hg2).resolve_left (X_ne_zero 0)) hβ
        exact eq_single_zero β n (by omega) hb1 hb2
      · exact ih (eOp 0 2 f) (h02 f hfW) hg2 (raise_support 2 (by decide) hsupp)
    · exact ih (eOp 0 1 f) (h01 f hfW) hg1 (raise_support 1 (by decide) hsupp)

/-- `E j 0` (`j ≠ 0`) moves one unit out of variable `0` into variable `j`, on a monomial. -/
theorem eOp_monomial_lower (j : Fin 3) (hj : j ≠ 0) (γ : Fin 3 →₀ ℕ) (hγ : γ j ≠ 0) :
    eOp j 0 (monomial (γ - Finsupp.single j 1 + Finsupp.single 0 1) (1 : ℂ))
      = ((γ 0 : ℂ) + 1) • monomial γ (1 : ℂ) := by
  have he : Finsupp.single j 1 + (γ - Finsupp.single j 1 + Finsupp.single 0 1 - Finsupp.single 0 1)
      = γ := by
    rw [add_tsub_cancel_right, add_comm, Finsupp.sub_add_single_one_cancel hγ]
  have hc : (1 : ℂ) * (1 * (((γ - Finsupp.single j 1 + Finsupp.single 0 1 : Fin 3 →₀ ℕ) 0 : ℕ) : ℂ))
      = ((γ 0 : ℂ) + 1) • (1 : ℂ) := by
    simp [hj]
  rw [eOp_apply, pderiv_monomial, X, monomial_mul, smul_monomial, he, hc]

/-- One lowering step: if the monomial with one unit moved from variable `j` back to variable `0`
is in a submodule kept by `E j 0`, so is the monomial itself. -/
theorem lower_mem {W : Submodule ℂ (MvPolynomial (Fin 3) ℂ)} (j : Fin 3) (hj : j ≠ 0)
    (hinv : ∀ f ∈ W, eOp j 0 f ∈ W) (γ : Fin 3 →₀ ℕ) (hγ : γ j ≠ 0)
    (hprev : monomial (γ - Finsupp.single j 1 + Finsupp.single 0 1) (1 : ℂ) ∈ W) :
    monomial γ (1 : ℂ) ∈ W := by
  have h1 := hinv _ hprev
  rw [eOp_monomial_lower j hj γ hγ] at h1
  have hne : ((γ 0 : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero (γ 0)
  have h2 := W.smul_mem ((γ 0 : ℂ) + 1)⁻¹ h1
  rw [inv_smul_smul₀ hne] at h2
  exact h2

/-- Lowering from the top: a submodule that holds the top monomial `X 0 ^ n` and is kept by
`E 1 0` and `E 2 0` holds every monomial of degree `n`. -/
theorem monomial_mem_aux {n : ℕ} {W : Submodule ℂ (MvPolynomial (Fin 3) ℂ)}
    (htop : monomial (Finsupp.single 0 n) (1 : ℂ) ∈ W)
    (h10 : ∀ f ∈ W, eOp 1 0 f ∈ W) (h20 : ∀ f ∈ W, eOp 2 0 f ∈ W) :
    ∀ m : ℕ, ∀ γ : Fin 3 →₀ ℕ, γ.degree = n → γ 1 + γ 2 = m → monomial γ (1 : ℂ) ∈ W := by
  intro m
  induction m with
  | zero =>
    intro γ hdeg hm
    rw [degree_three] at hdeg
    rw [eq_single_zero γ n (by omega) (by omega) (by omega)]
    exact htop
  | succ m ih =>
    intro γ hdeg hm
    rw [degree_three] at hdeg
    by_cases h1 : γ 1 = 0
    · have h2 : γ 2 ≠ 0 := by omega
      have a0 : (γ - Finsupp.single 2 1 + Finsupp.single 0 1 : Fin 3 →₀ ℕ) 0 = γ 0 + 1 := by
        simp
      have a1 : (γ - Finsupp.single 2 1 + Finsupp.single 0 1 : Fin 3 →₀ ℕ) 1 = γ 1 := by
        simp
      have a2 : (γ - Finsupp.single 2 1 + Finsupp.single 0 1 : Fin 3 →₀ ℕ) 2 = γ 2 - 1 := by
        simp
      refine lower_mem 2 (by decide) h20 γ h2 (ih _ ?_ ?_)
      · rw [degree_three, a0, a1, a2]
        omega
      · rw [a1, a2]
        omega
    · have a0 : (γ - Finsupp.single 1 1 + Finsupp.single 0 1 : Fin 3 →₀ ℕ) 0 = γ 0 + 1 := by
        simp
      have a1 : (γ - Finsupp.single 1 1 + Finsupp.single 0 1 : Fin 3 →₀ ℕ) 1 = γ 1 - 1 := by
        simp
      have a2 : (γ - Finsupp.single 1 1 + Finsupp.single 0 1 : Fin 3 →₀ ℕ) 2 = γ 2 := by
        simp
      refine lower_mem 1 (by decide) h10 γ h1 (ih _ ?_ ?_)
      · rw [degree_three, a0, a1, a2]
        omega
      · rw [a1, a2]
        omega

/-- A submodule that holds every monomial of degree `n` holds every homogeneous polynomial of
degree `n`. -/
theorem homogeneous_le_of_monomials {n : ℕ} {W : Submodule ℂ (MvPolynomial (Fin 3) ℂ)}
    (hmon : ∀ γ : Fin 3 →₀ ℕ, γ.degree = n → monomial γ (1 : ℂ) ∈ W) :
    homogeneousSubmodule (Fin 3) ℂ n ≤ W := by
  intro f hf
  rw [mem_homogeneousSubmodule] at hf
  rw [f.as_sum]
  refine W.sum_mem ?_
  intro v hv
  have hdeg := (isHomogeneous_iff_degree f n).mp hf v (mem_support_iff.mp hv)
  have hsm : monomial v (coeff v f) = coeff v f • monomial v (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hsm]
  exact W.smul_mem _ (hmon v hdeg)

/-- Each level is one multiplet of the six off-diagonal operators `E i j`. -/
theorem level_irreducible (n : ℕ) (W : Submodule ℂ (MvPolynomial (Fin 3) ℂ))
    (hW : W ≤ homogeneousSubmodule (Fin 3) ℂ n) (hne : W ≠ ⊥)
    (hinv : ∀ i j : Fin 3, i ≠ j → ∀ f ∈ W, eOp i j f ∈ W) :
    W = homogeneousSubmodule (Fin 3) ℂ n := by
  obtain ⟨f, hfW, hf⟩ := (Submodule.ne_bot_iff W).mp hne
  have htop : monomial (Finsupp.single 0 n) (1 : ℂ) ∈ W :=
    top_mem_aux hW (hinv 0 1 (by decide)) (hinv 0 2 (by decide)) n f hfW hf
      (fun β _ => Nat.le_add_left n (β 0))
  refine le_antisymm hW (homogeneous_le_of_monomials ?_)
  intro γ hdeg
  exact monomial_mem_aux htop (hinv 1 0 (by decide)) (hinv 2 0 (by decide)) (γ 1 + γ 2) γ hdeg rfl

end Fock

section Group

open MvPolynomial

/-! ## Linear substitutions on polynomials in three variables

Pure algebra on `MvPolynomial (Fin 3) ℂ`. A 3 by 3 complex matrix `M` acts by the substitution
`X j ↦ ∑ i, C (M i j) * X i`. -/

/-- The algebra map of polynomials in three variables that sends `X j` to
`∑ i, C (M i j) * X i`. -/
noncomputable def sub3 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  aeval (fun j => ∑ i, C (M i j) * X i)

/-- The substitution of `M` sends the variable `X j` to `∑ i, C (M i j) * X i`. -/
theorem sub3_X (M : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) :
    sub3 M (X j) = ∑ i, C (M i j) * X i :=
  aeval_X _ j

/-- The substitution of `M` fixes every constant polynomial. -/
theorem sub3_C (M : Matrix (Fin 3) (Fin 3) ℂ) (a : ℂ) : sub3 M (C a) = C a :=
  (sub3 M).commutes a

/-- The substitution of the identity matrix is the identity map. -/
theorem sub3_one (f : MvPolynomial (Fin 3) ℂ) : sub3 1 f = f := by
  have h : sub3 1 = AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ) := by
    apply algHom_ext
    intro j
    rw [sub3_X, AlgHom.id_apply, Finset.sum_eq_single j]
    · rw [Matrix.one_apply_eq, C_1, one_mul]
    · intro i _ hij
      rw [Matrix.one_apply_ne hij, C_0, zero_mul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [h, AlgHom.id_apply]

/-- The substitution of a product of two matrices is the composition of the two
substitutions. -/
theorem sub3_mul (M N : Matrix (Fin 3) (Fin 3) ℂ) (f : MvPolynomial (Fin 3) ℂ) :
    sub3 (M * N) f = sub3 M (sub3 N f) := by
  have h : sub3 (M * N) = (sub3 M).comp (sub3 N) := by
    apply algHom_ext
    intro j
    rw [AlgHom.comp_apply, sub3_X, sub3_X]
    simp only [Fin.sum_univ_three, Matrix.mul_apply, map_add, map_mul, sub3_C, sub3_X]
    ring
  rw [h, AlgHom.comp_apply]

/-- The substitution of `M` sends a homogeneous polynomial of degree `n` to a homogeneous
polynomial of degree `n`. -/
theorem sub3_isHomogeneous (M : Matrix (Fin 3) (Fin 3) ℂ) {n : ℕ} {f : MvPolynomial (Fin 3) ℂ}
    (hf : f.IsHomogeneous n) : (sub3 M f).IsHomogeneous n := by
  have h := hf.aeval (fun j => ∑ i, C (M i j) * X i)
    (fun j => IsHomogeneous.sum Finset.univ (fun i => C (M i j) * X i) 1
      (fun i _ => isHomogeneous_C_mul_X (M i j) i))
  rw [one_mul] at h
  exact h

/-- The derivative in variable `k` of the image of `X i` under the substitution of `M` is the
constant `C (M k i)`. -/
theorem pderiv_sub3_X (M : Matrix (Fin 3) (Fin 3) ℂ) (k i : Fin 3) :
    pderiv k (sub3 M (X i)) = C (M k i) := by
  rw [sub3_X, map_sum, Finset.sum_eq_single k]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro l _ hl
    rw [pderiv_C_mul, pderiv_X_of_ne hl, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Chain rule: the derivative in variable `k` of the substitution of `M` in `f` is
`∑ j, C (M k j) * sub3 M (pderiv j f)`. -/
theorem pderiv_sub3 (M : Matrix (Fin 3) (Fin 3) ℂ) (k : Fin 3) (f : MvPolynomial (Fin 3) ℂ) :
    pderiv k (sub3 M f) = ∑ j, C (M k j) * sub3 M (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [sub3_C, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i ih =>
    have h1 : ∑ j, C (M k j) * sub3 M (pderiv j (X i)) = C (M k i) := by
      rw [Finset.sum_eq_single i]
      · rw [pderiv_X_self, map_one, mul_one]
      · intro j _ hj
        rw [pderiv_X_of_ne (Ne.symm hj), map_zero, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have h2 : ∀ j : Fin 3, C (M k j) * sub3 M (pderiv j (p * X i))
        = C (M k j) * sub3 M (pderiv j p) * sub3 M (X i)
          + sub3 M p * (C (M k j) * sub3 M (pderiv j (X i))) := by
      intro j
      rw [pderiv_mul, map_add, map_mul, map_mul]
      ring
    rw [map_mul (sub3 M) p (X i), pderiv_mul, ih, pderiv_sub3_X,
      Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, h1]

/-- The substitution of `M` does not change the constant coefficient. -/
theorem coeff_zero_sub3 (M : Matrix (Fin 3) (Fin 3) ℂ) (f : MvPolynomial (Fin 3) ℂ) :
    coeff 0 (sub3 M f) = coeff 0 f := by
  have h : (constantCoeff : MvPolynomial (Fin 3) ℂ →+* ℂ).comp (sub3 M).toRingHom
      = constantCoeff := by
    apply ringHom_ext
    · intro a
      show constantCoeff (sub3 M (C a)) = constantCoeff (C a)
      rw [sub3_C]
    · intro i
      show constantCoeff (sub3 M (X i)) = constantCoeff (X i)
      rw [sub3_X, map_sum, constantCoeff_X]
      refine Finset.sum_eq_zero ?_
      intro l _
      rw [map_mul, constantCoeff_X, mul_zero]
  exact RingHom.congr_fun h f

end Group

section GroupSU

open MvPolynomial

/-! ## Elements of the group SU(3) -/

/-- For real `τ` the complex number `1 + τ²` is not zero. -/
theorem one_add_sq_ne_zero (τ : ℝ) : (1 + (τ : ℂ) ^ 2) ≠ 0 := by
  have h : (0 : ℝ) < 1 + τ ^ 2 := by positivity
  have h2 : ((1 + τ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow] at h2
  exact h2

/-- The matrix `(1 + t²)⁻¹ (1 + t A1 + t² A2)`. -/
noncomputable def rotFam (A1 A2 : Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 + t ^ 2)⁻¹ • (1 + t • A1 + t ^ 2 • A2)

/-- First order part of the rotations in the plane of directions 0 and 1. -/
noncomputable def gen01 : Matrix (Fin 3) (Fin 3) ℂ := !![0, -2, 0; 2, 0, 0; 0, 0, 0]

/-- Second order part of the rotations in the plane of directions 0 and 1. -/
noncomputable def quad01 : Matrix (Fin 3) (Fin 3) ℂ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

/-- First order part of the rotations in the plane of directions 0 and 2. -/
noncomputable def gen02 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, -2; 0, 0, 0; 2, 0, 0]

/-- Second order part of the rotations in the plane of directions 0 and 2. -/
noncomputable def quad02 : Matrix (Fin 3) (Fin 3) ℂ := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]

/-- For real `τ` the matrix `rotFam gen01 quad01 τ`, the rotation in the plane of directions 0
and 1 with cosine `(1 - τ²)/(1 + τ²)` and sine `2τ/(1 + τ²)`, is in the group SU(3). -/
theorem rotFam01_mem (τ : ℝ) :
    rotFam gen01 quad01 (τ : ℂ) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  have hd : (1 + (τ : ℂ) ^ 2) ≠ 0 := one_add_sq_ne_zero τ
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [rotFam, gen01, quad01, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply,
        map_ofNat] <;>
      field_simp <;> ring
  · rw [Matrix.det_fin_three]
    simp [rotFam, gen01, quad01]
    field_simp
    ring

/-- For real `τ` the matrix `rotFam gen02 quad02 τ`, the rotation in the plane of directions 0
and 2 with cosine `(1 - τ²)/(1 + τ²)` and sine `2τ/(1 + τ²)`, is in the group SU(3). -/
theorem rotFam02_mem (τ : ℝ) :
    rotFam gen02 quad02 (τ : ℂ) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  have hd : (1 + (τ : ℂ) ^ 2) ≠ 0 := one_add_sq_ne_zero τ
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [rotFam, gen02, quad02, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply,
        map_ofNat] <;>
      field_simp <;> ring
  · rw [Matrix.det_fin_three]
    simp [rotFam, gen02, quad02]
    field_simp
    ring

/-- The diagonal entries `1, i, -i`. -/
noncomputable def dvec1 : Fin 3 → ℂ := ![1, Complex.I, -Complex.I]

/-- The diagonal entries `1, -i, i`. -/
noncomputable def dvec2 : Fin 3 → ℂ := ![1, -Complex.I, Complex.I]

theorem dvec1_zero : dvec1 0 = 1 := rfl

theorem dvec1_one : dvec1 1 = Complex.I := rfl

theorem dvec1_two : dvec1 2 = -Complex.I := rfl

theorem dvec2_zero : dvec2 0 = 1 := rfl

theorem dvec2_one : dvec2 1 = -Complex.I := rfl

theorem dvec2_two : dvec2 2 = Complex.I := rfl

/-- The two diagonals are inverse to each other, entry by entry. -/
theorem dvec2_mul_dvec1 (i : Fin 3) : dvec2 i * dvec1 i = 1 := by
  fin_cases i
  · show dvec2 0 * dvec1 0 = 1
    rw [dvec2_zero, dvec1_zero, one_mul]
  · show dvec2 1 * dvec1 1 = 1
    rw [dvec2_one, dvec1_one, neg_mul, Complex.I_mul_I, neg_neg]
  · show dvec2 2 * dvec1 2 = 1
    rw [dvec2_two, dvec1_two, mul_neg, Complex.I_mul_I, neg_neg]

/-- The conjugate of an entry of the first diagonal is the entry of the second. -/
theorem star_dvec1 (i : Fin 3) : star (dvec1 i) = dvec2 i := by
  fin_cases i
  · show star (dvec1 0) = dvec2 0
    rw [dvec1_zero, dvec2_zero, star_one]
  · show star (dvec1 1) = dvec2 1
    rw [dvec1_one, dvec2_one]
    simp
  · show star (dvec1 2) = dvec2 2
    rw [dvec1_two, dvec2_two]
    simp

/-- The conjugate of an entry of the second diagonal is the entry of the first. -/
theorem star_dvec2 (i : Fin 3) : star (dvec2 i) = dvec1 i := by
  rw [← star_dvec1, star_star]

/-- The product of the two diagonal matrices is the identity. -/
theorem diagonal_dvec2_mul_dvec1 : Matrix.diagonal dvec2 * Matrix.diagonal dvec1 = 1 := by
  have hv : (fun i => dvec2 i * dvec1 i) = fun _ => (1 : ℂ) := funext dvec2_mul_dvec1
  rw [Matrix.diagonal_mul_diagonal, hv, Matrix.diagonal_one]

/-- The product of the two diagonal matrices in the other order is the identity. -/
theorem diagonal_dvec1_mul_dvec2 : Matrix.diagonal dvec1 * Matrix.diagonal dvec2 = 1 := by
  have hv : (fun i => dvec1 i * dvec2 i) = fun _ => (1 : ℂ) :=
    funext fun i => (mul_comm _ _).trans (dvec2_mul_dvec1 i)
  rw [Matrix.diagonal_mul_diagonal, hv, Matrix.diagonal_one]

/-- The diagonal matrix with entries `1, i, -i` is in the group SU(3). -/
theorem diagonal_dvec1_mem : Matrix.diagonal dvec1 ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · have hs : star dvec1 = dvec2 := funext star_dvec1
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, hs, diagonal_dvec1_mul_dvec2]
  · rw [Matrix.det_diagonal, Fin.prod_univ_three, dvec1_zero, dvec1_one, dvec1_two, one_mul,
      mul_neg, Complex.I_mul_I, neg_neg]

/-- The diagonal matrix with entries `1, -i, i` is in the group SU(3). -/
theorem diagonal_dvec2_mem : Matrix.diagonal dvec2 ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · have hs : star dvec2 = dvec1 := funext star_dvec2
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, hs, diagonal_dvec2_mul_dvec1]
  · rw [Matrix.det_diagonal, Fin.prod_univ_three, dvec2_zero, dvec2_one, dvec2_two, one_mul,
      neg_mul, Complex.I_mul_I, neg_neg]

end GroupSU

section GroupIrr

open MvPolynomial

/-! ## From the group to the operators: each level is one multiplet of SU(3) -/

/-- The substitution by `c` times the identity matrix sends `X j` to `C c * X j`. -/
theorem sub3_smul_one_X (c : ℂ) (j : Fin 3) :
    sub3 (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) (X j) = C c * X j := by
  rw [sub3_X, Finset.sum_eq_single j]
  · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  · intro i _ hij
    rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, C_0, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The substitution by `c` times the identity matrix multiplies the coefficient of a monomial of
degree `k` by `c ^ k`. -/
theorem coeff_sub3_smul_one (c : ℂ) (f : MvPolynomial (Fin 3) ℂ) :
    ∀ d : Fin 3 →₀ ℕ,
      coeff d (sub3 (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) f) = c ^ d.degree * coeff d f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    intro d
    rw [sub3_C, coeff_C]
    by_cases h : 0 = d
    · rw [if_pos h, ← h, map_zero, pow_zero, one_mul]
    · rw [if_neg h, mul_zero]
  | add p q hp hq =>
    intro d
    rw [map_add, coeff_add, coeff_add, hp d, hq d, mul_add]
  | mul_X p i hp =>
    intro d
    rw [map_mul, sub3_smul_one_X, mul_left_comm, coeff_C_mul, coeff_mul_X', coeff_mul_X']
    by_cases h : i ∈ d.support
    · have hdeg : (d - Finsupp.single i 1).degree + 1 = d.degree := by
        have h1 : (d - Finsupp.single i 1 + Finsupp.single i 1).degree = d.degree := by
          rw [Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp h)]
        rw [map_add, Finsupp.degree_single] at h1
        exact h1
      rw [if_pos h, if_pos h, hp, ← mul_assoc, ← pow_succ', hdeg]
    · rw [if_neg h, if_neg h, mul_zero, mul_zero]

/-- On a homogeneous polynomial of degree `n` the substitution by `c` times the identity matrix
is multiplication by `c ^ n`. -/
theorem sub3_smul_one (c : ℂ) {n : ℕ} {f : MvPolynomial (Fin 3) ℂ} (hf : f.IsHomogeneous n) :
    sub3 (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) f = c ^ n • f := by
  ext d
  rw [coeff_sub3_smul_one, coeff_smul, smul_eq_mul]
  by_cases h : coeff d f = 0
  · rw [h, mul_zero, mul_zero]
  · rw [(isHomogeneous_iff_degree f n).mp hf d h]

/-- On a homogeneous polynomial of degree `n` the substitution by `c • M` is `c ^ n` times the
substitution by `M`. -/
theorem sub3_smul (c : ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) {n : ℕ} {f : MvPolynomial (Fin 3) ℂ}
    (hf : f.IsHomogeneous n) : sub3 (c • M) f = c ^ n • sub3 M f := by
  have h : c • M = M * (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [Matrix.mul_smul, Matrix.mul_one]
  rw [h, sub3_mul, sub3_smul_one c hf, map_smul]

/-! ### A matrix whose entries are polynomials in one parameter -/

/-- The substitution by a matrix whose entries are polynomials in one parameter: the result is a
polynomial in the parameter with coefficients in `MvPolynomial (Fin 3) ℂ`. -/
noncomputable def famSub (P : Matrix (Fin 3) (Fin 3) (Polynomial ℂ)) :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin 3) ℂ) :=
  aeval (fun j => ∑ i, Polynomial.C (X i) * (P i j).map C)

/-- The parameter substitution on a variable. -/
theorem famSub_X (P : Matrix (Fin 3) (Fin 3) (Polynomial ℂ)) (j : Fin 3) :
    famSub P (X j) = ∑ i, Polynomial.C (X i) * (P i j).map C :=
  aeval_X _ j

/-- The parameter substitution on a constant. -/
theorem famSub_C (P : Matrix (Fin 3) (Fin 3) (Polynomial ℂ)) (a : ℂ) :
    famSub P (C a) = Polynomial.C (C a) := by
  have h := (famSub P).commutes a
  rw [Polynomial.algebraMap_apply] at h
  exact h

/-- Giving the parameter the value `τ` turns the parameter substitution of a variable into the
substitution by the matrix of values. -/
theorem eval_famSub_X (P : Matrix (Fin 3) (Fin 3) (Polynomial ℂ)) (τ : ℂ) (j : Fin 3) :
    (famSub P (X j)).eval (C τ) = sub3 (P.map (Polynomial.eval τ)) (X j) := by
  rw [famSub_X, sub3_X, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, Polynomial.eval₂_at_apply,
    Matrix.map_apply, mul_comm]

/-- Giving the parameter the value `τ` turns the parameter substitution into the substitution by
the matrix of values. -/
theorem eval_famSub (P : Matrix (Fin 3) (Fin 3) (Polynomial ℂ)) (τ : ℂ)
    (f : MvPolynomial (Fin 3) ℂ) :
    (famSub P f).eval (C τ) = sub3 (P.map (Polynomial.eval τ)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [famSub_C, Polynomial.eval_C, sub3_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, Polynomial.eval_mul, hp, eval_famSub_X]

/-- The coefficient of order zero of the parameter substitution is the substitution by the
matrix of values at parameter zero. -/
theorem coeff_zero_famSub (P : Matrix (Fin 3) (Fin 3) (Polynomial ℂ))
    (f : MvPolynomial (Fin 3) ℂ) :
    (famSub P f).coeff 0 = sub3 (P.map (Polynomial.eval 0)) f := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← eval_famSub P 0 f, C_0]

/-- A sum rule used for the Leibniz rule below. -/
theorem sum_leibniz {R : Type*} [CommRing R] (L dp : Fin 3 → R) (p x : R) (j : Fin 3) :
    ∑ k, L k * (dp k * x + p * (if k = j then 1 else 0)) = (∑ k, L k * dp k) * x + p * L j := by
  have h : ∀ k, L k * (dp k * x + p * (if k = j then 1 else 0))
      = L k * dp k * x + (if k = j then p * L k else 0) := by
    intro k
    by_cases hk : k = j
    · rw [if_pos hk, if_pos hk]
      ring
    · rw [if_neg hk, if_neg hk]
      ring
  rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]

/-- If the matrix of values at parameter zero is the identity, the coefficient of order one of
the parameter substitution is a first order differential operator: the one built from the
coefficients of order one of the entries. -/
theorem coeff_one_famSub (P : Matrix (Fin 3) (Fin 3) (Polynomial ℂ))
    (h0 : P.map (Polynomial.eval 0) = 1) (f : MvPolynomial (Fin 3) ℂ) :
    (famSub P f).coeff 1 = ∑ k, (∑ i, C ((P i k).coeff 1) * X i) * pderiv k f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [famSub_C, Polynomial.coeff_C_ne_zero one_ne_zero]
    simp only [pderiv_C, mul_zero, Finset.sum_const_zero]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq]
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h0p : (famSub P p).coeff 0 = p := by rw [coeff_zero_famSub, h0, sub3_one]
    have h0X : (famSub P (X j)).coeff 0 = X j := by rw [coeff_zero_famSub, h0, sub3_one]
    have h1X : (famSub P (X j)).coeff 1 = ∑ i, C ((P i j).coeff 1) * X i := by
      rw [famSub_X, Polynomial.finset_sum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]
    rw [map_mul, Polynomial.mul_coeff_one, h0p, h0X, h1X, hp]
    simp only [pderiv_mul, pderiv_X_ite]
    rw [sum_leibniz (fun k => ∑ i, C ((P i k).coeff 1) * X i) (fun k => pderiv k p) p (X j) j,
      add_comm]

/-- If a polynomial in the parameter takes values in a subspace at every real value of the
parameter, all its coefficients are in the subspace. -/
theorem coeff_mem_of_eval_mem (W : Submodule ℂ (MvPolynomial (Fin 3) ℂ))
    (F : Polynomial (MvPolynomial (Fin 3) ℂ))
    (h : ∀ τ : ℝ, F.eval (C (τ : ℂ)) ∈ W) (k : ℕ) : F.coeff k ∈ W := by
  by_contra hk
  obtain ⟨φ, hφk, hφW⟩ := Submodule.exists_le_ker_of_notMem hk
  have hq : ∀ τ : ℝ, (∑ i ∈ Finset.range (F.natDegree + 1),
      Polynomial.monomial i (φ (F.coeff i))).eval (τ : ℂ) = 0 := by
    intro τ
    have h1 : φ (F.eval (C (τ : ℂ))) = 0 := LinearMap.mem_ker.mp (hφW (h τ))
    rw [Polynomial.eval_eq_sum_range, map_sum] at h1
    rw [Polynomial.eval_finset_sum, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial, ← C_pow, mul_comm (F.coeff i), C_mul', map_smul, smul_eq_mul,
      mul_comm]
  have hzero : (∑ i ∈ Finset.range (F.natDegree + 1),
      Polynomial.monomial i (φ (F.coeff i))) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective Complex.ofReal_injective)
    intro z hz
    obtain ⟨τ, hτ⟩ := hz
    rw [← hτ]
    exact hq τ
  have hc : φ (F.coeff k) = 0 := by
    by_cases hkr : k ∈ Finset.range (F.natDegree + 1)
    · have h2 := congrArg (fun p : Polynomial ℂ => p.coeff k) hzero
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hkr,
        if_true, Polynomial.coeff_zero] at h2
      exact h2
    · have h3 : F.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [Finset.mem_range, not_lt] at hkr
        omega)
      rw [h3, map_zero]
  exact hφk hc

/-- The matrix with polynomial entries `1 + T A1 + T² A2`. -/
noncomputable def quadMat (A1 A2 : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) (Polynomial ℂ) :=
  fun i k => Polynomial.C ((1 : Matrix (Fin 3) (Fin 3) ℂ) i k)
    + Polynomial.C (A1 i k) * Polynomial.X + Polynomial.C (A2 i k) * Polynomial.X ^ 2

/-- The values of `quadMat A1 A2` at the parameter value `t`. -/
theorem quadMat_eval (A1 A2 : Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) :
    (quadMat A1 A2).map (Polynomial.eval t) = 1 + t • A1 + t ^ 2 • A2 := by
  ext i k
  simp only [quadMat, Matrix.map_apply, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- The values of `quadMat A1 A2` at parameter zero form the identity matrix. -/
theorem quadMat_eval_zero (A1 A2 : Matrix (Fin 3) (Fin 3) ℂ) :
    (quadMat A1 A2).map (Polynomial.eval 0) = 1 := by
  rw [quadMat_eval, zero_smul, add_zero, zero_pow two_ne_zero, zero_smul, add_zero]

/-- The coefficient of order one of an entry of `quadMat A1 A2` is the entry of `A1`. -/
theorem quadMat_coeff_one (A1 A2 : Matrix (Fin 3) (Fin 3) ℂ) (i k : Fin 3) :
    ((quadMat A1 A2) i k).coeff 1 = A1 i k := by
  show (Polynomial.C ((1 : Matrix (Fin 3) (Fin 3) ℂ) i k)
    + Polynomial.C (A1 i k) * Polynomial.X + Polynomial.C (A2 i k) * Polynomial.X ^ 2).coeff 1
    = A1 i k
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_ne_zero one_ne_zero,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
    Polynomial.coeff_X_pow, if_neg (by decide), zero_add, mul_one, mul_zero, add_zero]

/-- From the group to a first order operator: if a subspace of level `n` is kept by the group
SU(3), and the matrices `rotFam A1 A2 τ` are in the group for every real `τ`, then the subspace
is kept by the first order differential operator built from `A1`. -/
theorem lie_mem_of_family {n : ℕ} {W : Submodule ℂ (MvPolynomial (Fin 3) ℂ)}
    (hW : W ≤ homogeneousSubmodule (Fin 3) ℂ n)
    (hinv : ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ f ∈ W, sub3 U f ∈ W)
    (A1 A2 : Matrix (Fin 3) (Fin 3) ℂ)
    (hmem : ∀ τ : ℝ, rotFam A1 A2 (τ : ℂ) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    {f : MvPolynomial (Fin 3) ℂ} (hf : f ∈ W) :
    ∑ k, (∑ i, C (A1 i k) * X i) * pderiv k f ∈ W := by
  have hhom : f.IsHomogeneous n := by
    have h := hW hf
    rw [mem_homogeneousSubmodule] at h
    exact h
  have hev : ∀ τ : ℝ, (famSub (quadMat A1 A2) f).eval (C (τ : ℂ)) ∈ W := by
    intro τ
    have hM : (1 + (τ : ℂ) • A1 + (τ : ℂ) ^ 2 • A2)
        = (1 + (τ : ℂ) ^ 2) • rotFam A1 A2 (τ : ℂ) := by
      rw [rotFam, smul_smul, mul_inv_cancel₀ (one_add_sq_ne_zero τ), one_smul]
    rw [eval_famSub, quadMat_eval, hM, sub3_smul _ _ hhom]
    exact W.smul_mem _ (hinv _ (hmem τ) f hf)
  have h1 := coeff_mem_of_eval_mem W _ hev 1
  rw [coeff_one_famSub _ (quadMat_eval_zero A1 A2)] at h1
  simp only [quadMat_coeff_one] at h1
  exact h1

/-- The substitution by a diagonal matrix multiplies each variable by a number. -/
theorem sub3_diagonal_X (δ : Fin 3 → ℂ) (j : Fin 3) :
    sub3 (Matrix.diagonal δ) (X j) = C (δ j) * X j := by
  rw [sub3_X, Finset.sum_eq_single j]
  · rw [Matrix.diagonal_apply_eq]
  · intro i _ hij
    rw [Matrix.diagonal_apply_ne _ hij, C_0, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The derivative of the substitution by a diagonal matrix. -/
theorem pderiv_sub3_diagonal (δ : Fin 3 → ℂ) (c : Fin 3) (g : MvPolynomial (Fin 3) ℂ) :
    pderiv c (sub3 (Matrix.diagonal δ) g) = C (δ c) * sub3 (Matrix.diagonal δ) (pderiv c g) := by
  rw [pderiv_sub3, Finset.sum_eq_single c]
  · rw [Matrix.diagonal_apply_eq]
  · intro j _ hj
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), C_0, zero_mul]
  · intro hc
    exact absurd (Finset.mem_univ c) hc

/-- The operators `eOp r c` and the substitution by a diagonal matrix commute up to the two
diagonal entries. -/
theorem eOp_sub3_diagonal (δ : Fin 3 → ℂ) (r c : Fin 3) (g : MvPolynomial (Fin 3) ℂ) :
    C (δ r) * eOp r c (sub3 (Matrix.diagonal δ) g)
      = C (δ c) * sub3 (Matrix.diagonal δ) (eOp r c g) := by
  rw [eOp_apply, eOp_apply, pderiv_sub3_diagonal, map_mul, sub3_diagonal_X]
  ring

/-! ### The two rotation planes -/

/-- The first order operator built from `gen01` is `2 (eOp 1 0 - eOp 0 1)`. -/
theorem lie_gen01 (f : MvPolynomial (Fin 3) ℂ) :
    ∑ k, (∑ i, C (gen01 i k) * X i) * pderiv k f = C 2 * (eOp 1 0 f - eOp 0 1 f) := by
  have h00 : gen01 0 0 = 0 := rfl
  have h10 : gen01 1 0 = 2 := rfl
  have h20 : gen01 2 0 = 0 := rfl
  have h01 : gen01 0 1 = -2 := rfl
  have h11 : gen01 1 1 = 0 := rfl
  have h21 : gen01 2 1 = 0 := rfl
  have h02 : gen01 0 2 = 0 := rfl
  have h12 : gen01 1 2 = 0 := rfl
  have h22 : gen01 2 2 = 0 := rfl
  simp only [Fin.sum_univ_three]
  rw [h00, h10, h20, h01, h11, h21, h02, h12, h22, eOp_apply, eOp_apply, C_0, C_neg]
  ring

/-- The first order operator built from `gen02` is `2 (eOp 2 0 - eOp 0 2)`. -/
theorem lie_gen02 (f : MvPolynomial (Fin 3) ℂ) :
    ∑ k, (∑ i, C (gen02 i k) * X i) * pderiv k f = C 2 * (eOp 2 0 f - eOp 0 2 f) := by
  have h00 : gen02 0 0 = 0 := rfl
  have h10 : gen02 1 0 = 0 := rfl
  have h20 : gen02 2 0 = 2 := rfl
  have h01 : gen02 0 1 = 0 := rfl
  have h11 : gen02 1 1 = 0 := rfl
  have h21 : gen02 2 1 = 0 := rfl
  have h02 : gen02 0 2 = -2 := rfl
  have h12 : gen02 1 2 = 0 := rfl
  have h22 : gen02 2 2 = 0 := rfl
  simp only [Fin.sum_univ_three]
  rw [h00, h10, h20, h01, h11, h21, h02, h12, h22, eOp_apply, eOp_apply, C_0, C_neg]
  ring

/-- A subspace of level `n` kept by the group SU(3) is kept by `eOp 1 0 - eOp 0 1`. -/
theorem eOp_sub_mem_01 {n : ℕ} {W : Submodule ℂ (MvPolynomial (Fin 3) ℂ)}
    (hW : W ≤ homogeneousSubmodule (Fin 3) ℂ n)
    (hinv : ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ f ∈ W, sub3 U f ∈ W)
    {f : MvPolynomial (Fin 3) ℂ} (hf : f ∈ W) : eOp 1 0 f - eOp 0 1 f ∈ W := by
  have h := lie_mem_of_family hW hinv gen01 quad01 rotFam01_mem hf
  rw [lie_gen01, C_mul'] at h
  have h2 := W.smul_mem (2 : ℂ)⁻¹ h
  rw [inv_smul_smul₀ two_ne_zero] at h2
  exact h2

/-- A subspace of level `n` kept by the group SU(3) is kept by `eOp 2 0 - eOp 0 2`. -/
theorem eOp_sub_mem_02 {n : ℕ} {W : Submodule ℂ (MvPolynomial (Fin 3) ℂ)}
    (hW : W ≤ homogeneousSubmodule (Fin 3) ℂ n)
    (hinv : ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ f ∈ W, sub3 U f ∈ W)
    {f : MvPolynomial (Fin 3) ℂ} (hf : f ∈ W) : eOp 2 0 f - eOp 0 2 f ∈ W := by
  have h := lie_mem_of_family hW hinv gen02 quad02 rotFam02_mem hf
  rw [lie_gen02, C_mul'] at h
  have h2 := W.smul_mem (2 : ℂ)⁻¹ h
  rw [inv_smul_smul₀ two_ne_zero] at h2
  exact h2

/-- The square of the constant polynomial `i` is `-1`. -/
theorem C_I_mul_C_I : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C Complex.I = -1 := by
  rw [← C_mul, Complex.I_mul_I, C_neg, C_1]

/-- A subspace of level `n` kept by the group SU(3) is kept by `eOp 1 0 + eOp 0 1`. -/
theorem eOp_add_mem_01 {n : ℕ} {W : Submodule ℂ (MvPolynomial (Fin 3) ℂ)}
    (hW : W ≤ homogeneousSubmodule (Fin 3) ℂ n)
    (hinv : ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ f ∈ W, sub3 U f ∈ W)
    {f : MvPolynomial (Fin 3) ℂ} (hf : f ∈ W) : eOp 1 0 f + eOp 0 1 f ∈ W := by
  have h := eOp_sub_mem_01 hW hinv (hinv _ diagonal_dvec1_mem f hf)
  have e1 := eOp_sub3_diagonal dvec1 1 0 f
  have e2 := eOp_sub3_diagonal dvec1 0 1 f
  rw [dvec1_one, dvec1_zero, C_1, one_mul] at e1 e2
  have key : eOp 1 0 (sub3 (Matrix.diagonal dvec1) f) - eOp 0 1 (sub3 (Matrix.diagonal dvec1) f)
      = sub3 (Matrix.diagonal dvec1) (C (-Complex.I) * (eOp 1 0 f + eOp 0 1 f)) := by
    rw [map_mul, sub3_C, map_add, C_neg]
    linear_combination (-(C Complex.I)) * e1 - e2
      + eOp 1 0 (sub3 (Matrix.diagonal dvec1) f) * C_I_mul_C_I
  rw [key] at h
  have h2 := hinv _ diagonal_dvec2_mem _ h
  rw [← sub3_mul, diagonal_dvec2_mul_dvec1, sub3_one, C_mul'] at h2
  have h3 := W.smul_mem Complex.I h2
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at h3
  exact h3

/-- A subspace of level `n` kept by the group SU(3) is kept by `eOp 2 0 + eOp 0 2`. -/
theorem eOp_add_mem_02 {n : ℕ} {W : Submodule ℂ (MvPolynomial (Fin 3) ℂ)}
    (hW : W ≤ homogeneousSubmodule (Fin 3) ℂ n)
    (hinv : ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ f ∈ W, sub3 U f ∈ W)
    {f : MvPolynomial (Fin 3) ℂ} (hf : f ∈ W) : eOp 2 0 f + eOp 0 2 f ∈ W := by
  have h := eOp_sub_mem_02 hW hinv (hinv _ diagonal_dvec2_mem f hf)
  have e1 := eOp_sub3_diagonal dvec2 2 0 f
  have e2 := eOp_sub3_diagonal dvec2 0 2 f
  rw [dvec2_two, dvec2_zero, C_1, one_mul] at e1 e2
  have key : eOp 2 0 (sub3 (Matrix.diagonal dvec2) f) - eOp 0 2 (sub3 (Matrix.diagonal dvec2) f)
      = sub3 (Matrix.diagonal dvec2) (C (-Complex.I) * (eOp 2 0 f + eOp 0 2 f)) := by
    rw [map_mul, sub3_C, map_add, C_neg]
    linear_combination (-(C Complex.I)) * e1 - e2
      + eOp 2 0 (sub3 (Matrix.diagonal dvec2) f) * C_I_mul_C_I
  rw [key] at h
  have h2 := hinv _ diagonal_dvec1_mem _ h
  rw [← sub3_mul, diagonal_dvec1_mul_dvec2, sub3_one, C_mul'] at h2
  have h3 := W.smul_mem Complex.I h2
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at h3
  exact h3

/-- A subspace that holds the sum and the difference of two polynomials holds both. -/
theorem mem_of_add_sub_mem {W : Submodule ℂ (MvPolynomial (Fin 3) ℂ)}
    {a b : MvPolynomial (Fin 3) ℂ} (ha : a + b ∈ W) (hs : a - b ∈ W) : a ∈ W ∧ b ∈ W := by
  have e1 : (2 : ℂ)⁻¹ • ((a + b) + (a - b)) = a := by module
  have e2 : (2 : ℂ)⁻¹ • ((a + b) - (a - b)) = b := by module
  constructor
  · rw [← e1]
    exact W.smul_mem _ (W.add_mem ha hs)
  · rw [← e2]
    exact W.smul_mem _ (W.sub_mem ha hs)

/-- Each level is one multiplet of the group SU(3): a subspace of the homogeneous polynomials of
degree `n` that is not zero and is kept by the substitutions of all matrices of the group SU(3)
is the whole space of homogeneous polynomials of degree `n`. -/
theorem level_irreducible_group (n : ℕ) (W : Submodule ℂ (MvPolynomial (Fin 3) ℂ))
    (hW : W ≤ homogeneousSubmodule (Fin 3) ℂ n) (hne : W ≠ ⊥)
    (hinv : ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ f ∈ W, sub3 U f ∈ W) :
    W = homogeneousSubmodule (Fin 3) ℂ n := by
  have h10 : ∀ f ∈ W, eOp 1 0 f ∈ W := fun f hf =>
    (mem_of_add_sub_mem (eOp_add_mem_01 hW hinv hf) (eOp_sub_mem_01 hW hinv hf)).1
  have h01 : ∀ f ∈ W, eOp 0 1 f ∈ W := fun f hf =>
    (mem_of_add_sub_mem (eOp_add_mem_01 hW hinv hf) (eOp_sub_mem_01 hW hinv hf)).2
  have h20 : ∀ f ∈ W, eOp 2 0 f ∈ W := fun f hf =>
    (mem_of_add_sub_mem (eOp_add_mem_02 hW hinv hf) (eOp_sub_mem_02 hW hinv hf)).1
  have h02 : ∀ f ∈ W, eOp 0 2 f ∈ W := fun f hf =>
    (mem_of_add_sub_mem (eOp_add_mem_02 hW hinv hf) (eOp_sub_mem_02 hW hinv hf)).2
  have h12 : ∀ f ∈ W, eOp 1 2 f ∈ W := by
    intro f hf
    have hc := eOp_comm 1 0 0 2 f
    rw [if_pos rfl, if_neg (by decide), sub_zero] at hc
    rw [← hc]
    exact W.sub_mem (h10 _ (h02 f hf)) (h02 _ (h10 f hf))
  have h21 : ∀ f ∈ W, eOp 2 1 f ∈ W := by
    intro f hf
    have hc := eOp_comm 2 0 0 1 f
    rw [if_pos rfl, if_neg (by decide), sub_zero] at hc
    rw [← hc]
    exact W.sub_mem (h20 _ (h01 f hf)) (h01 _ (h20 f hf))
  refine level_irreducible n W hW hne ?_
  intro i j hij f hf
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01 f hf
  · exact h02 f hf
  · exact h10 f hf
  · exact absurd rfl hij
  · exact h12 f hf
  · exact h20 f hf
  · exact h21 f hf
  · exact absurd rfl hij

end GroupIrr

section Ops

open MvPolynomial
open scoped SchwartzMap LineDeriv

/-- Multiplication by the coordinate `x i`, as a linear operator on Schwartz space. -/
noncomputable def mulS (i : Fin 3) : 𝓢(Fin 3 → ℝ, ℂ) →ₗ[ℂ] 𝓢(Fin 3 → ℝ, ℂ) :=
  (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
    (Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)).hasTemperateGrowth).toLinearMap

theorem mulS_apply (i : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) (x : Fin 3 → ℝ) :
    mulS i ψ x = (x i : ℂ) * ψ x := by
  simp [mulS, mul_comm]

/-- The derivative along the `i`-th coordinate, as a linear operator on Schwartz space. -/
noncomputable def dS (i : Fin 3) : 𝓢(Fin 3 → ℝ, ℂ) →ₗ[ℂ] 𝓢(Fin 3 → ℝ, ℂ) :=
  (LineDeriv.lineDerivOpCLM ℂ 𝓢(Fin 3 → ℝ, ℂ) (Pi.single i 1 : Fin 3 → ℝ)).toLinearMap

theorem dS_apply (i : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) (x : Fin 3 → ℝ) :
    dS i ψ x = fderiv ℝ ψ x (Pi.single i 1) := rfl

theorem mulS_comm (i j : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    mulS i (mulS j ψ) = mulS j (mulS i ψ) := by
  ext x
  simp only [mulS_apply]
  ring

/-- Leibniz rule: `∂ᵢ (xⱼ ψ) = xⱼ ∂ᵢ ψ + δᵢⱼ ψ`. -/
theorem dS_mulS (i j : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    dS i (mulS j ψ) = mulS j (dS i ψ) + (if i = j then ψ else 0) := by
  ext x
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => ((y j : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)) x :=
    (Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)).hasFDerivAt
  have h2 := h1.mul (ψ.hasFDerivAt x)
  have h3 : (⇑(mulS j ψ) : (Fin 3 → ℝ) → ℂ) = (fun y : Fin 3 → ℝ => ((y j : ℝ) : ℂ)) * ⇑ψ := by
    funext y
    exact mulS_apply j ψ y
  rw [dS_apply, h3, h2.fderiv]
  by_cases hij : i = j
  · simp [hij, mulS_apply, dS_apply]
  · simp [hij, mulS_apply, dS_apply, Ne.symm hij]

/-- The derivatives of a Schwartz function along two coordinates commute. -/
theorem dS_comm (i j : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    dS i (dS j ψ) = dS j (dS i ψ) := by
  ext x
  have hsm : ContDiffAt ℝ 2 (⇑ψ) x := (ψ.smooth 2).contDiffAt
  have hsymm : IsSymmSndFDerivAt ℝ (⇑ψ) x := hsm.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (⇑ψ)) x :=
    ((ψ.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have key : ∀ a b : Fin 3,
      dS a (dS b ψ) x = fderiv ℝ (fderiv ℝ (⇑ψ)) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    have hfun : (⇑(dS b ψ) : (Fin 3 → ℝ) → ℂ) = fun y => fderiv ℝ (⇑ψ) y (Pi.single b 1) := by
      funext y
      exact dS_apply b ψ y
    rw [dS_apply, hfun, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key i j, key j i]
  exact hsymm _ _

/-- The Laplacian `∑ ∂ᵢ²` on Schwartz space. -/
noncomputable def lapS : 𝓢(Fin 3 → ℝ, ℂ) →ₗ[ℂ] 𝓢(Fin 3 → ℝ, ℂ) := ∑ i, dS i ∘ₗ dS i

/-- Multiplication by `r² = x₀² + x₁² + x₂²` on Schwartz space. -/
noncomputable def rsqS : 𝓢(Fin 3 → ℝ, ℂ) →ₗ[ℂ] 𝓢(Fin 3 → ℝ, ℂ) := ∑ i, mulS i ∘ₗ mulS i

theorem lapS_apply (ψ : 𝓢(Fin 3 → ℝ, ℂ)) : lapS ψ = ∑ i, dS i (dS i ψ) := by
  simp [lapS]

theorem rsqS_apply (ψ : 𝓢(Fin 3 → ℝ, ℂ)) : rsqS ψ = ∑ i, mulS i (mulS i ψ) := by
  simp [rsqS]

/-- The Hamiltonian of the three-dimensional isotropic oscillator of mass `m` and angular
frequency `ω`, `-(ħ²/2m) Δ + (m ω²/2) r²`, as a linear operator on Schwartz space. -/
noncomputable def oscHam (ħ m ω : ℝ) : 𝓢(Fin 3 → ℝ, ℂ) →ₗ[ℂ] 𝓢(Fin 3 → ℝ, ℂ) :=
  ((-(ħ ^ 2 / (2 * m)) : ℝ) : ℂ) • lapS + ((m * ω ^ 2 / 2 : ℝ) : ℂ) • rsqS

/-- The lowering operator `κ xᵢ + ∂ᵢ` (not normalized). -/
noncomputable def lowS (κ : ℝ) (i : Fin 3) : 𝓢(Fin 3 → ℝ, ℂ) →ₗ[ℂ] 𝓢(Fin 3 → ℝ, ℂ) :=
  (κ : ℂ) • mulS i + dS i

/-- The raising operator `κ xᵢ - ∂ᵢ` (not normalized). -/
noncomputable def raiseS (κ : ℝ) (i : Fin 3) : 𝓢(Fin 3 → ℝ, ℂ) →ₗ[ℂ] 𝓢(Fin 3 → ℝ, ℂ) :=
  (κ : ℂ) • mulS i - dS i

theorem lowS_apply (κ : ℝ) (i : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    lowS κ i ψ = (κ : ℂ) • mulS i ψ + dS i ψ := by
  simp [lowS]

theorem raiseS_apply (κ : ℝ) (i : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    raiseS κ i ψ = (κ : ℂ) • mulS i ψ - dS i ψ := by
  simp [raiseS]

/-- `[lowᵢ, raiseⱼ] = 2κ δᵢⱼ`. -/
theorem lowS_raiseS (κ : ℝ) (i j : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    lowS κ i (raiseS κ j ψ) = raiseS κ j (lowS κ i ψ) + (if i = j then (2 * κ : ℂ) • ψ else 0) := by
  simp only [lowS_apply, raiseS_apply, map_add, map_sub, map_smul, dS_mulS, mulS_comm i j,
    dS_comm i j]
  by_cases hij : i = j
  · simp only [hij, if_true, smul_add, smul_sub]
    module
  · have hji : ¬ j = i := fun h => hij h.symm
    simp only [hij, hji, if_false, smul_add, smul_sub, add_zero]
    module

theorem raiseS_comm (κ : ℝ) (i j : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    raiseS κ i (raiseS κ j ψ) = raiseS κ j (raiseS κ i ψ) := by
  simp only [raiseS_apply, map_sub, map_smul, dS_mulS, mulS_comm i j, dS_comm i j]
  by_cases hij : i = j
  · simp only [hij]
  · have hji : ¬ j = i := fun h => hij h.symm
    simp only [hij, hji, if_false, smul_sub, add_zero]
    module

theorem lowS_comm (κ : ℝ) (i j : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    lowS κ i (lowS κ j ψ) = lowS κ j (lowS κ i ψ) := by
  simp only [lowS_apply, map_add, map_smul, dS_mulS, mulS_comm i j, dS_comm i j]
  by_cases hij : i = j
  · simp only [hij]
  · have hji : ¬ j = i := fun h => hij h.symm
    simp only [hij, hji, if_false, smul_add, add_zero]
    module

end Ops

section Ladder

open MvPolynomial
open scoped SchwartzMap LineDeriv

theorem sum_apply3 (f : Fin 3 → 𝓢(Fin 3 → ℝ, ℂ)) (x : Fin 3 → ℝ) :
    (∑ i, f i) x = ∑ i, f i x := by
  simp [Fin.sum_univ_three]

/-- The Hamiltonian written out at a point: `-(ħ²/2m) ∑ ∂ᵢ∂ᵢψ + (m ω²/2) (x₀² + x₁² + x₂²) ψ`. -/
theorem oscHam_apply (ħ m ω : ℝ) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) (x : Fin 3 → ℝ) :
    oscHam ħ m ω ψ x =
      ((-(ħ ^ 2 / (2 * m)) : ℝ) : ℂ) *
          (∑ i, fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single i 1)) x (Pi.single i 1))
        + ((m * ω ^ 2 / 2 : ℝ) : ℂ) * (((∑ i, x i ^ 2 : ℝ) : ℂ) * ψ x) := by
  have h1 : oscHam ħ m ω ψ x = ((-(ħ ^ 2 / (2 * m)) : ℝ) : ℂ) * (∑ i, dS i (dS i ψ) x)
      + ((m * ω ^ 2 / 2 : ℝ) : ℂ) * (∑ i, mulS i (mulS i ψ) x) := by
    simp [oscHam, lapS_apply, rsqS_apply, sum_apply3]
  have h2 : (∑ i, dS i (dS i ψ) x)
      = ∑ i, fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single i 1)) x (Pi.single i 1) := rfl
  have h3 : (∑ i, mulS i (mulS i ψ) x) = ((∑ i, x i ^ 2 : ℝ) : ℂ) * ψ x := by
    simp only [mulS_apply, Fin.sum_univ_three]
    push_cast
    ring
  rw [h1, h2, h3]

/-- `raiseᵢ lowᵢ = κ² xᵢ² - ∂ᵢ² - κ`. -/
theorem raiseS_lowS_self (κ : ℝ) (i : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    raiseS κ i (lowS κ i ψ)
      = (κ : ℂ) ^ 2 • mulS i (mulS i ψ) - dS i (dS i ψ) - (κ : ℂ) • ψ := by
  simp only [raiseS_apply, lowS_apply, map_add, map_smul, dS_mulS, if_true]
  module

/-- The nine operators `(1/2κ) raiseᵢ lowⱼ`. In the usual normalization they are `aᵢ† aⱼ`. -/
noncomputable def genS (κ : ℝ) (i j : Fin 3) : 𝓢(Fin 3 → ℝ, ℂ) →ₗ[ℂ] 𝓢(Fin 3 → ℝ, ℂ) :=
  ((1 / (2 * κ) : ℝ) : ℂ) • (raiseS κ i ∘ₗ lowS κ j)

/-- The number operator, the sum of the three diagonal operators. -/
noncomputable def numS (κ : ℝ) : 𝓢(Fin 3 → ℝ, ℂ) →ₗ[ℂ] 𝓢(Fin 3 → ℝ, ℂ) := ∑ i, genS κ i i

theorem genS_apply (κ : ℝ) (i j : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    genS κ i j ψ = ((1 / (2 * κ) : ℝ) : ℂ) • raiseS κ i (lowS κ j ψ) := by
  simp [genS]

theorem numS_apply (κ : ℝ) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) : numS κ ψ = ∑ i, genS κ i i ψ := by
  simp [numS]

theorem half_inv_mul (κ : ℝ) (hκ : κ ≠ 0) : ((1 / (2 * κ) : ℝ) : ℂ) * (2 * (κ : ℂ)) = 1 := by
  have hκ' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  push_cast
  field_simp

/-- The number operator in terms of `r²` and the Laplacian. -/
theorem numS_eq (κ : ℝ) (hκ : κ ≠ 0) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    numS κ ψ = ((κ / 2 : ℝ) : ℂ) • rsqS ψ - ((1 / (2 * κ) : ℝ) : ℂ) • lapS ψ - (3 / 2 : ℂ) • ψ := by
  have hκ' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have h1 : ((1 / (2 * κ) : ℝ) : ℂ) * (κ : ℂ) ^ 2 = ((κ / 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
  have h2 : ((1 / (2 * κ) : ℝ) : ℂ) * (κ : ℂ) = 1 / 2 := by
    push_cast
    field_simp
  simp only [numS_apply, genS_apply, raiseS_lowS_self, lapS_apply, rsqS_apply, Fin.sum_univ_three,
    smul_sub, smul_add, smul_smul, h1, h2]
  module

/-- The Hamiltonian is `ħω (N + 3/2)`, as an identity of operators on Schwartz space. -/
theorem oscHam_eq (ħ m ω : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (hω : ω ≠ 0) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    oscHam ħ m ω ψ = ((ħ * ω : ℝ) : ℂ) • (numS (m * ω / ħ) ψ + (3 / 2 : ℂ) • ψ) := by
  have hκ : m * ω / ħ ≠ 0 := div_ne_zero (mul_ne_zero hm hω) hħ
  have e1 : ((ħ * ω : ℝ) : ℂ) * ((m * ω / ħ / 2 : ℝ) : ℂ) = ((m * ω ^ 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  have e2 : ((ħ * ω : ℝ) : ℂ) * ((1 / (2 * (m * ω / ħ)) : ℝ) : ℂ)
      = ((ħ ^ 2 / (2 * m) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  rw [numS_eq _ hκ, sub_add_cancel, smul_sub, smul_smul, smul_smul, e1, e2]
  simp only [oscHam, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    Complex.ofReal_neg, neg_smul]
  abel

/-- The rule `[raiseᵢ lowⱼ, raiseₖ lowₗ] = 2κ (δⱼₖ raiseᵢ lowₗ - δₗᵢ raiseₖ lowⱼ)`. -/
theorem raiseLow_comm (κ : ℝ) (i j k l : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    raiseS κ i (lowS κ j (raiseS κ k (lowS κ l ψ)))
        - raiseS κ k (lowS κ l (raiseS κ i (lowS κ j ψ)))
      = (if j = k then (2 * κ : ℂ) • raiseS κ i (lowS κ l ψ) else 0)
        - (if l = i then (2 * κ : ℂ) • raiseS κ k (lowS κ j ψ) else 0) := by
  rw [lowS_raiseS κ j k (lowS κ l ψ), lowS_raiseS κ l i (lowS κ j ψ), map_add, map_add,
    raiseS_comm κ i k (lowS κ j (lowS κ l ψ)), lowS_comm κ j l ψ]
  by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2]

/-- The nine operators obey the u(3) rule
`[E i j, E k l] = δⱼₖ E i l - δₗᵢ E k j`, on all of Schwartz space. -/
theorem genS_comm (κ : ℝ) (hκ : κ ≠ 0) (i j k l : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    genS κ i j (genS κ k l ψ) - genS κ k l (genS κ i j ψ)
      = (if j = k then genS κ i l ψ else 0) - (if l = i then genS κ k j ψ else 0) := by
  have hcc : ((1 / (2 * κ) : ℝ) : ℂ) * ((1 / (2 * κ) : ℝ) : ℂ) * (2 * (κ : ℂ))
      = ((1 / (2 * κ) : ℝ) : ℂ) := by
    rw [mul_assoc, half_inv_mul κ hκ, mul_one]
  simp only [genS_apply, map_smul, smul_smul]
  rw [← smul_sub, raiseLow_comm, smul_sub]
  by_cases h1 : j = k
  · by_cases h2 : l = i
    · rw [if_pos h1, if_pos h1, if_pos h2, if_pos h2, smul_smul, smul_smul, hcc]
    · rw [if_pos h1, if_pos h1, if_neg h2, if_neg h2, smul_smul, hcc, smul_zero]
  · by_cases h2 : l = i
    · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, smul_smul, hcc, smul_zero]
    · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, smul_zero]

/-- `[E i j, raiseₖ] = δⱼₖ raiseᵢ`. -/
theorem genS_raiseS (κ : ℝ) (hκ : κ ≠ 0) (i j k : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    genS κ i j (raiseS κ k ψ)
      = raiseS κ k (genS κ i j ψ) + (if j = k then raiseS κ i ψ else 0) := by
  simp only [genS_apply, map_smul]
  rw [lowS_raiseS κ j k ψ, map_add, raiseS_comm κ i k (lowS κ j ψ), smul_add]
  by_cases h1 : j = k
  · rw [if_pos h1, if_pos h1, map_smul, smul_smul, half_inv_mul κ hκ, one_smul]
  · rw [if_neg h1, if_neg h1, map_zero, smul_zero]

/-- `[E i j, lowₖ] = -δₖᵢ lowⱼ`. -/
theorem genS_lowS (κ : ℝ) (hκ : κ ≠ 0) (i j k : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    genS κ i j (lowS κ k ψ)
      = lowS κ k (genS κ i j ψ) - (if k = i then lowS κ j ψ else 0) := by
  simp only [genS_apply, map_smul]
  rw [lowS_raiseS κ k i (lowS κ j ψ), lowS_comm κ j k ψ, smul_add, add_sub_assoc]
  by_cases h1 : k = i
  · rw [if_pos h1, if_pos h1, smul_smul, half_inv_mul κ hκ, one_smul, sub_self, add_zero]
  · rw [if_neg h1, if_neg h1, smul_zero, sub_zero, add_zero]

/-- `[N, raiseₖ] = raiseₖ`. -/
theorem numS_raiseS (κ : ℝ) (hκ : κ ≠ 0) (k : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    numS κ (raiseS κ k ψ) = raiseS κ k (numS κ ψ) + raiseS κ k ψ := by
  simp only [numS_apply, genS_raiseS κ hκ, map_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- `[N, lowₖ] = -lowₖ`. -/
theorem numS_lowS (κ : ℝ) (hκ : κ ≠ 0) (k : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    numS κ (lowS κ k ψ) = lowS κ k (numS κ ψ) - lowS κ k ψ := by
  simp only [numS_apply, genS_lowS κ hκ, map_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- Each of the nine operators commutes with the number operator. -/
theorem genS_numS (κ : ℝ) (hκ : κ ≠ 0) (i j : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    genS κ i j (numS κ ψ) = numS κ (genS κ i j ψ) := by
  simp only [genS_apply, map_smul, numS_raiseS κ hκ, numS_lowS κ hκ, map_sub]
  module

/-- Each of the nine operators commutes with the Hamiltonian: they are conserved. -/
theorem genS_oscHam (ħ m ω : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (hω : ω ≠ 0) (i j : Fin 3)
    (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    genS (m * ω / ħ) i j (oscHam ħ m ω ψ) = oscHam ħ m ω (genS (m * ω / ħ) i j ψ) := by
  have hκ : m * ω / ħ ≠ 0 := div_ne_zero (mul_ne_zero hm hω) hħ
  rw [oscHam_eq ħ m ω hħ hm hω, oscHam_eq ħ m ω hħ hm hω, map_smul, map_add, map_smul,
    genS_numS _ hκ]

/-- The difference of two opposite generators is a rotation generator:
`E i j - E j i = xᵢ ∂ⱼ - xⱼ ∂ᵢ`. -/
theorem genS_sub_genS (κ : ℝ) (hκ : κ ≠ 0) (i j : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    genS κ i j ψ - genS κ j i ψ = mulS i (dS j ψ) - mulS j (dS i ψ) := by
  have hκ' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have h2 : ((1 / (2 * κ) : ℝ) : ℂ) * (κ : ℂ) = 1 / 2 := by
    push_cast
    field_simp
  simp only [genS_apply, raiseS_apply, lowS_apply, map_add, map_smul, dS_mulS, mulS_comm i j,
    dS_comm i j]
  by_cases hij : i = j
  · simp only [hij]
    module
  · have hji : ¬ j = i := fun h => hij h.symm
    simp only [hij, hji, if_false, add_zero, smul_sub, smul_add, smul_smul, h2]
    module

end Ladder

section Bridge

open MvPolynomial
open scoped SchwartzMap LineDeriv

/-! ## The Fock map: polynomials in the raising operators applied to the Gaussian -/

/-- The product of powers of the three raising operators with the exponents `β 0`, `β 1`,
`β 2`. -/
noncomputable def raisePow (κ : ℝ) (β : Fin 3 →₀ ℕ) : Module.End ℂ 𝓢(Fin 3 → ℝ, ℂ) :=
  (raiseS κ 0 : Module.End ℂ 𝓢(Fin 3 → ℝ, ℂ)) ^ β 0 * (raiseS κ 1 ^ β 1 * raiseS κ 2 ^ β 2)

/-- With all exponents zero the product of powers is the identity. -/
theorem raisePow_zero (κ : ℝ) : raisePow κ 0 = 1 := by
  simp only [raisePow, Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one]

/-- One more unit in direction `0` puts one more raising operator of direction `0` in front. -/
theorem raisePow_single_zero_add (κ : ℝ) (β : Fin 3 →₀ ℕ) :
    raisePow κ (Finsupp.single 0 1 + β) = raiseS κ 0 * raisePow κ β := by
  have e0 : (Finsupp.single (0 : Fin 3) 1 + β : Fin 3 →₀ ℕ) 0 = 1 + β 0 := by simp
  have e1 : (Finsupp.single (0 : Fin 3) 1 + β : Fin 3 →₀ ℕ) 1 = β 1 := by simp
  have e2 : (Finsupp.single (0 : Fin 3) 1 + β : Fin 3 →₀ ℕ) 2 = β 2 := by simp
  unfold raisePow
  rw [e0, e1, e2, pow_add, pow_one, mul_assoc]

/-- One more unit in direction `1` puts one more raising operator of direction `1` in front. -/
theorem raisePow_single_one_add (κ : ℝ) (β : Fin 3 →₀ ℕ) :
    raisePow κ (Finsupp.single 1 1 + β) = raiseS κ 1 * raisePow κ β := by
  have e0 : (Finsupp.single (1 : Fin 3) 1 + β : Fin 3 →₀ ℕ) 0 = β 0 := by simp
  have e1 : (Finsupp.single (1 : Fin 3) 1 + β : Fin 3 →₀ ℕ) 1 = 1 + β 1 := by simp
  have e2 : (Finsupp.single (1 : Fin 3) 1 + β : Fin 3 →₀ ℕ) 2 = β 2 := by simp
  have c01 : Commute (raiseS κ 0) (raiseS κ 1) := LinearMap.ext fun ψ => raiseS_comm κ 0 1 ψ
  unfold raisePow
  rw [e0, e1, e2, pow_add, pow_one, mul_assoc]
  exact (c01.pow_left (β 0)).left_comm _

/-- One more unit in direction `2` puts one more raising operator of direction `2` in front. -/
theorem raisePow_single_two_add (κ : ℝ) (β : Fin 3 →₀ ℕ) :
    raisePow κ (Finsupp.single 2 1 + β) = raiseS κ 2 * raisePow κ β := by
  have e0 : (Finsupp.single (2 : Fin 3) 1 + β : Fin 3 →₀ ℕ) 0 = β 0 := by simp
  have e1 : (Finsupp.single (2 : Fin 3) 1 + β : Fin 3 →₀ ℕ) 1 = β 1 := by simp
  have e2 : (Finsupp.single (2 : Fin 3) 1 + β : Fin 3 →₀ ℕ) 2 = 1 + β 2 := by simp
  have c02 : Commute (raiseS κ 0) (raiseS κ 2) := LinearMap.ext fun ψ => raiseS_comm κ 0 2 ψ
  have c12 : Commute (raiseS κ 1) (raiseS κ 2) := LinearMap.ext fun ψ => raiseS_comm κ 1 2 ψ
  unfold raisePow
  rw [e0, e1, e2, pow_add, pow_one, (c12.pow_left (β 1)).left_comm, (c02.pow_left (β 0)).left_comm]

/-- One more unit in direction `i` puts one more raising operator of direction `i` in front. -/
theorem raisePow_single_add (κ : ℝ) (i : Fin 3) (β : Fin 3 →₀ ℕ) :
    raisePow κ (Finsupp.single i 1 + β) = raiseS κ i * raisePow κ β := by
  fin_cases i
  · exact raisePow_single_zero_add κ β
  · exact raisePow_single_one_add κ β
  · exact raisePow_single_two_add κ β

/-- The Fock map: the linear map that sends the monomial with exponents `β` to the product of
powers `raisePow κ β` of the raising operators applied to the Gaussian `gaussS κ`. -/
noncomputable def fock (κ : ℝ) : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] 𝓢(Fin 3 → ℝ, ℂ) :=
  (basisMonomials (Fin 3) ℂ).constr ℂ (fun β => raisePow κ β (gaussS κ))

/-- The Fock map on a monomial. -/
theorem fock_monomial (κ : ℝ) (β : Fin 3 →₀ ℕ) :
    fock κ (monomial β 1) = raisePow κ β (gaussS κ) := by
  have h := (basisMonomials (Fin 3) ℂ).constr_basis ℂ (fun β => raisePow κ β (gaussS κ)) β
  rw [coe_basisMonomials] at h
  exact h

/-- The Fock map sends the constant polynomial `a` to `a` times the Gaussian. -/
theorem fock_C (κ : ℝ) (a : ℂ) : fock κ (C a) = a • gaussS κ := by
  have h : (C a : MvPolynomial (Fin 3) ℂ) = a • monomial 0 (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one, C_apply]
  rw [h, map_smul, fock_monomial, raisePow_zero, Module.End.one_apply]

/-- Multiplication by the variable `X i` becomes the raising operator of direction `i`. -/
theorem fock_X_mul (κ : ℝ) (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :
    fock κ (X i * p) = raiseS κ i (fock κ p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial β a =>
    have h1 : X i * monomial β a = a • monomial (Finsupp.single i 1 + β) (1 : ℂ) := by
      rw [X, monomial_mul, smul_monomial, one_mul, smul_eq_mul, mul_one]
    have h2 : monomial β a = a • monomial β (1 : ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h1, h2]
    simp only [map_smul]
    rw [fock_monomial, fock_monomial, raisePow_single_add, Module.End.mul_apply]
  | add p q hp hq => rw [mul_add, map_add, map_add, map_add, hp, hq]

/-- For `κ > 0` every lowering operator annihilates the Gaussian. -/
theorem lowS_gaussS {κ : ℝ} (hκ : 0 < κ) (i : Fin 3) : lowS κ i (gaussS κ) = 0 := by
  ext x
  have hfun : (⇑(gaussS κ) : (Fin 3 → ℝ) → ℂ) = gaussFun κ := funext (gaussS_apply hκ)
  rw [lowS_apply, SchwartzMap.add_apply, SchwartzMap.smul_apply, mulS_apply, dS_apply, hfun,
    fderiv_gaussFun, SchwartzMap.zero_apply, smul_eq_mul]
  push_cast
  ring

/-- For `κ > 0` the lowering operator of direction `j` acts on Fock states as `2 κ` times the
derivative in the variable `X j`. -/
theorem lowS_fock {κ : ℝ} (hκ : 0 < κ) (j : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :
    lowS κ j (fock κ p) = (2 * κ : ℂ) • fock κ (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [fock_C, map_smul, lowS_gaussS hκ, smul_zero, pderiv_C, map_zero, smul_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add, smul_add]
  | mul_X p i hp =>
    rw [mul_comm p (X i), fock_X_mul, lowS_raiseS κ j i, hp, map_smul, ← fock_X_mul, pderiv_mul,
      pderiv_X_ite]
    by_cases h : j = i
    · rw [if_pos h, if_pos h, one_mul, map_add, smul_add, add_comm]
    · rw [if_neg h, if_neg h, add_zero, zero_mul, zero_add]

/-- For `κ > 0` the nine operators act on Fock states as the operators `eOp i j` act on
polynomials. -/
theorem genS_fock {κ : ℝ} (hκ : 0 < κ) (i j : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :
    genS κ i j (fock κ p) = fock κ (eOp i j p) := by
  rw [genS_apply, lowS_fock hκ, map_smul, ← fock_X_mul, smul_smul, half_inv_mul κ hκ.ne',
    one_smul, eOp_apply]

/-- For `κ > 0` the number operator acts on Fock states as `numOp` acts on polynomials. -/
theorem numS_fock {κ : ℝ} (hκ : 0 < κ) (p : MvPolynomial (Fin 3) ℂ) :
    numS κ (fock κ p) = fock κ (numOp p) := by
  rw [numS_apply, numOp, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => genS_fock hκ i i p

/-- For `ħ, m, ω > 0` the Fock state of a homogeneous polynomial of degree `n` is an eigenvector
of the Hamiltonian with eigenvalue `ħ ω (n + 3/2)`. -/
theorem oscHam_fock {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) {n : ℕ}
    {p : MvPolynomial (Fin 3) ℂ} (hp : p.IsHomogeneous n) :
    oscHam ħ m ω (fock (m * ω / ħ) p)
      = (((ħ * ω : ℝ) : ℂ) * ((n : ℂ) + 3 / 2)) • fock (m * ω / ħ) p := by
  rw [oscHam_eq ħ m ω hħ.ne' hm.ne' hω.ne', numS_fock (div_pos (mul_pos hm hω) hħ),
    numOp_of_isHomogeneous hp, map_smul, ← add_smul, smul_smul]

/-! ## The Fock map is injective -/

/-- For `κ > 0` the Gaussian is not the zero function. -/
theorem gaussS_ne_zero {κ : ℝ} (hκ : 0 < κ) : gaussS κ ≠ 0 := by
  intro h
  have h1 := gaussS_apply hκ (0 : Fin 3 → ℝ)
  rw [h, SchwartzMap.zero_apply] at h1
  exact gaussFun_ne_zero κ 0 h1.symm

/-- A Schwartz function that vanishes after multiplication by a nonzero number is zero. -/
theorem eq_zero_of_smul_eq_zero {a : ℂ} (ha : a ≠ 0) {φ : 𝓢(Fin 3 → ℝ, ℂ)} (h : a • φ = 0) :
    φ = 0 := by
  rw [← inv_smul_smul₀ ha φ, h, smul_zero]

/-- A number whose product with a nonzero Schwartz function vanishes is zero. -/
theorem eq_zero_of_smul_eq_zero' {a : ℂ} {φ : 𝓢(Fin 3 → ℝ, ℂ)} (h : a • φ = 0) (hφ : φ ≠ 0) :
    a = 0 := by
  by_contra ha
  exact hφ (eq_zero_of_smul_eq_zero ha h)

/-- For `κ > 0`: if the Fock state of `p` vanishes, so does that of each derivative of `p`. -/
theorem fock_pderiv_eq_zero {κ : ℝ} (hκ : 0 < κ) (j : Fin 3) (p : MvPolynomial (Fin 3) ℂ)
    (h : fock κ p = 0) : fock κ (pderiv j p) = 0 := by
  have h1 := lowS_fock hκ j p
  rw [h, map_zero] at h1
  have h2 : (2 * κ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')
  exact eq_zero_of_smul_eq_zero h2 h1.symm

/-- For `κ > 0`: a polynomial whose three derivatives vanish and whose Fock state vanishes is
zero. -/
theorem fock_eq_zero_of_pderiv {κ : ℝ} (hκ : 0 < κ) (p : MvPolynomial (Fin 3) ℂ)
    (hd : ∀ j, pderiv j p = 0) (h : fock κ p = 0) : p = 0 := by
  have hp := eq_C_of_pderiv_eq_zero p hd
  rw [hp, fock_C] at h
  have h0 : coeff 0 p = 0 := eq_zero_of_smul_eq_zero' h (gaussS_ne_zero hκ)
  rw [hp, h0, C_0]

/-- For `κ > 0`: a polynomial all of whose monomials have degree at most `n` and whose Fock state
vanishes is zero. -/
theorem fock_eq_zero_aux {κ : ℝ} (hκ : 0 < κ) : ∀ n : ℕ, ∀ p : MvPolynomial (Fin 3) ℂ,
    (∀ β : Fin 3 →₀ ℕ, coeff β p ≠ 0 → β.degree ≤ n) → fock κ p = 0 → p = 0 := by
  intro n
  induction n with
  | zero =>
    intro p hdeg h
    refine fock_eq_zero_of_pderiv hκ p (fun j => ?_) h
    ext β
    rw [coeff_pderiv, coeff_zero]
    by_contra hne
    have h1 := hdeg _ (right_ne_zero_of_mul hne)
    rw [map_add, Finsupp.degree_single] at h1
    omega
  | succ n ih =>
    intro p hdeg h
    refine fock_eq_zero_of_pderiv hκ p
      (fun j => ih (pderiv j p) (fun β hβ => ?_) (fock_pderiv_eq_zero hκ j p h)) h
    rw [coeff_pderiv] at hβ
    have h1 := hdeg _ (right_ne_zero_of_mul hβ)
    rw [map_add, Finsupp.degree_single] at h1
    omega

/-- For `κ > 0` the Fock map is injective. -/
theorem fock_injective {κ : ℝ} (hκ : 0 < κ) : Function.Injective (fock κ) := by
  refine (injective_iff_map_eq_zero (fock κ)).mpr fun p hp => ?_
  exact fock_eq_zero_aux hκ (p.support.sup fun β => β.degree) p
    (fun β hβ => Finset.le_sup (f := fun β : Fin 3 →₀ ℕ => β.degree) (mem_support_iff.mpr hβ)) hp

/-! ## The levels -/

/-- Level `n`: the image under the Fock map of the homogeneous polynomials of degree `n`. -/
noncomputable def level (κ : ℝ) (n : ℕ) : Submodule ℂ 𝓢(Fin 3 → ℝ, ℂ) :=
  (homogeneousSubmodule (Fin 3) ℂ n).map (fock κ)

/-- A state is in level `n` exactly when it is the Fock state of a homogeneous polynomial of
degree `n`. -/
theorem mem_level_iff (κ : ℝ) (n : ℕ) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    ψ ∈ level κ n ↔ ∃ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous n ∧ fock κ p = ψ := by
  simp only [level, Submodule.mem_map, mem_homogeneousSubmodule]

/-- For `κ > 0` level `n` has dimension `(n + 1) (n + 2) / 2`. -/
theorem finrank_level {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Module.finrank ℂ (level κ n) = (n + 1) * (n + 2) / 2 := by
  rw [← finrank_homogeneous n]
  exact (Submodule.equivMapOfInjective (fock κ) (fock_injective hκ)
    (homogeneousSubmodule (Fin 3) ℂ n)).finrank_eq.symm

/-- A raising operator carries level `n` into level `n + 1`. -/
theorem raiseS_mem_level (κ : ℝ) (k : Fin 3) {n : ℕ} {φ : 𝓢(Fin 3 → ℝ, ℂ)}
    (hφ : φ ∈ level κ n) : raiseS κ k φ ∈ level κ (n + 1) := by
  obtain ⟨p, hp, hpφ⟩ := (mem_level_iff κ n φ).mp hφ
  refine (mem_level_iff κ (n + 1) _).mpr ⟨X k * p, ?_, ?_⟩
  · have h := (isHomogeneous_X ℂ k).mul hp
    rwa [add_comm] at h
  · rw [fock_X_mul, hpφ]

/-- Every multiple of the Gaussian is in level `0`. -/
theorem smul_gaussS_mem_level_zero (κ : ℝ) (a : ℂ) : a • gaussS κ ∈ level κ 0 :=
  (mem_level_iff κ 0 _).mpr ⟨C a, isHomogeneous_C (Fin 3) a, fock_C κ a⟩

/-- For `κ > 0` the number operator is multiplication by `n` on level `n`. -/
theorem numS_of_mem_level {κ : ℝ} (hκ : 0 < κ) {n : ℕ} {ψ : 𝓢(Fin 3 → ℝ, ℂ)}
    (hψ : ψ ∈ level κ n) : numS κ ψ = (n : ℂ) • ψ := by
  obtain ⟨p, hp, hpψ⟩ := (mem_level_iff κ n ψ).mp hψ
  rw [← hpψ, numS_fock hκ, numOp_of_isHomogeneous hp, map_smul]

end Bridge

section Pair

open MeasureTheory
open scoped SchwartzMap LineDeriv

/-! ## The pairing `∫ conj φ * ψ` on Schwartz space -/

/-- The pointwise product `conj φ * ψ` of two Schwartz functions, as a Schwartz function. -/
noncomputable def prodS (φ ψ : 𝓢(Fin 3 → ℝ, ℂ)) : 𝓢(Fin 3 → ℝ, ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) ψ.hasTemperateGrowth (conjS φ)

/-- The value of the product at a point. -/
theorem prodS_apply (φ ψ : 𝓢(Fin 3 → ℝ, ℂ)) (x : Fin 3 → ℝ) :
    prodS φ ψ x = (starRingEnd ℂ) (φ x) * ψ x := rfl

/-- The product `conj φ * ψ` of two Schwartz functions is integrable. -/
theorem integrable_conj_mul (φ ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    Integrable (fun x => (starRingEnd ℂ) (φ x) * ψ x) :=
  (prodS φ ψ).integrable

/-- The pairing `∫ conj φ * ψ` over three-dimensional space, as a linear map in `ψ`. -/
noncomputable def pairL (φ : 𝓢(Fin 3 → ℝ, ℂ)) : 𝓢(Fin 3 → ℝ, ℂ) →ₗ[ℂ] ℂ where
  toFun ψ := ∫ x, (starRingEnd ℂ) (φ x) * ψ x
  map_add' ψ₁ ψ₂ := by
    have e : (fun x => (starRingEnd ℂ) (φ x) * (ψ₁ + ψ₂) x)
        = fun x => (starRingEnd ℂ) (φ x) * ψ₁ x + (starRingEnd ℂ) (φ x) * ψ₂ x :=
      funext fun x => by rw [SchwartzMap.add_apply, mul_add]
    show (∫ x, (starRingEnd ℂ) (φ x) * (ψ₁ + ψ₂) x)
      = (∫ x, (starRingEnd ℂ) (φ x) * ψ₁ x) + ∫ x, (starRingEnd ℂ) (φ x) * ψ₂ x
    rw [e, integral_add (integrable_conj_mul φ ψ₁) (integrable_conj_mul φ ψ₂)]
  map_smul' a ψ := by
    have e : (fun x => (starRingEnd ℂ) (φ x) * (a • ψ) x)
        = fun x => a * ((starRingEnd ℂ) (φ x) * ψ x) :=
      funext fun x => by rw [SchwartzMap.smul_apply, smul_eq_mul, mul_left_comm]
    show (∫ x, (starRingEnd ℂ) (φ x) * (a • ψ) x)
      = (RingHom.id ℂ) a • ∫ x, (starRingEnd ℂ) (φ x) * ψ x
    rw [e, integral_const_mul, RingHom.id_apply, smul_eq_mul]

/-- The pairing written as an integral. -/
theorem pairL_apply (φ ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    pairL φ ψ = ∫ x, (starRingEnd ℂ) (φ x) * ψ x := rfl

/-- The pairing is additive in its first argument. -/
theorem pairL_add_left (φ₁ φ₂ ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    pairL (φ₁ + φ₂) ψ = pairL φ₁ ψ + pairL φ₂ ψ := by
  have e : (fun x => (starRingEnd ℂ) ((φ₁ + φ₂) x) * ψ x)
      = fun x => (starRingEnd ℂ) (φ₁ x) * ψ x + (starRingEnd ℂ) (φ₂ x) * ψ x :=
    funext fun x => by rw [SchwartzMap.add_apply, map_add, add_mul]
  rw [pairL_apply, pairL_apply, pairL_apply, e,
    integral_add (integrable_conj_mul φ₁ ψ) (integrable_conj_mul φ₂ ψ)]

/-- A scalar in the first argument of the pairing comes out conjugated. -/
theorem pairL_smul_left (a : ℂ) (φ ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    pairL (a • φ) ψ = (starRingEnd ℂ) a * pairL φ ψ := by
  have e : (fun x => (starRingEnd ℂ) ((a • φ) x) * ψ x)
      = fun x => (starRingEnd ℂ) a * ((starRingEnd ℂ) (φ x) * ψ x) :=
    funext fun x => by rw [SchwartzMap.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  rw [pairL_apply, pairL_apply, e, integral_const_mul]

/-- Integration by parts: the derivative along a coordinate moves across the pairing with a
minus sign. -/
theorem pairL_dS (φ ψ : 𝓢(Fin 3 → ℝ, ℂ)) (k : Fin 3) :
    pairL φ (dS k ψ) = -pairL (dS k φ) ψ := by
  have h := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) (conjS φ) ψ
    (Pi.single k 1 : Fin 3 → ℝ)
  have e : (fun x => (∂_{(Pi.single k 1 : Fin 3 → ℝ)} (conjS φ)) x * ψ x)
      = fun x => (starRingEnd ℂ) (dS k φ x) * ψ x :=
    funext fun x => congrArg (fun z : ℂ => z * ψ x) (fderiv_conjS φ x (Pi.single k 1))
  rw [e] at h
  rw [pairL_apply, pairL_apply]
  exact h

/-- Multiplication by a coordinate moves across the pairing. -/
theorem pairL_mulS (φ ψ : 𝓢(Fin 3 → ℝ, ℂ)) (k : Fin 3) :
    pairL φ (mulS k ψ) = pairL (mulS k φ) ψ := by
  have e : (fun x => (starRingEnd ℂ) (φ x) * mulS k ψ x)
      = fun x => (starRingEnd ℂ) (mulS k φ x) * ψ x :=
    funext fun x => by
      rw [mulS_apply, mulS_apply, map_mul, Complex.conj_ofReal, mul_left_comm, mul_assoc]
  rw [pairL_apply, pairL_apply, e]

/-- The lowering operator is the adjoint of the raising operator for the pairing. -/
theorem pairL_raiseS (κ : ℝ) (φ ψ : 𝓢(Fin 3 → ℝ, ℂ)) (k : Fin 3) :
    pairL φ (raiseS κ k ψ) = pairL (lowS κ k φ) ψ := by
  rw [raiseS_apply, lowS_apply, map_sub, map_smul, pairL_add_left, pairL_smul_left, pairL_dS,
    pairL_mulS, Complex.conj_ofReal, smul_eq_mul, sub_neg_eq_add]

/-- The squared L2 norm `∫ |φ|²`. -/
noncomputable def normSqS (φ : 𝓢(Fin 3 → ℝ, ℂ)) : ℝ := ∫ x, Complex.normSq (φ x)

/-- The pairing of a function with itself is its squared L2 norm. -/
theorem pairL_self (φ : 𝓢(Fin 3 → ℝ, ℂ)) : pairL φ φ = (normSqS φ : ℂ) := by
  have e : (fun x => (starRingEnd ℂ) (φ x) * φ x) = fun x => ((Complex.normSq (φ x) : ℝ) : ℂ) :=
    funext fun x => by rw [mul_comm, Complex.mul_conj]
  rw [pairL_apply, e, integral_complex_ofReal, normSqS]

/-- The squared L2 norm is not negative. -/
theorem normSqS_nonneg (φ : 𝓢(Fin 3 → ℝ, ℂ)) : 0 ≤ normSqS φ :=
  integral_nonneg fun x => Complex.normSq_nonneg (φ x)

/-- The function `|φ|²` is integrable. -/
theorem integrable_normSq (φ : 𝓢(Fin 3 → ℝ, ℂ)) : Integrable fun x => Complex.normSq (φ x) := by
  have h : Integrable (fun x => ((starRingEnd ℂ) (φ x) * φ x).re) := (integrable_conj_mul φ φ).re
  have e : (fun x => ((starRingEnd ℂ) (φ x) * φ x).re) = fun x => Complex.normSq (φ x) :=
    funext fun x => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [e] at h
  exact h

/-- A Schwartz function whose squared L2 norm vanishes is zero. -/
theorem eq_zero_of_normSqS_eq_zero (φ : 𝓢(Fin 3 → ℝ, ℂ)) (h : normSqS φ = 0) : φ = 0 := by
  have h0 : (fun x => Complex.normSq (φ x)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => Complex.normSq_nonneg (φ x))
      (integrable_normSq φ)).mp h
  have hc : Continuous fun x => Complex.normSq (φ x) :=
    Complex.continuous_normSq.comp φ.continuous
  have h1 := (hc.ae_eq_iff_eq volume continuous_zero).mp h0
  ext x
  have h2 : Complex.normSq (φ x) = 0 := congrFun h1 x
  rw [SchwartzMap.zero_apply]
  exact Complex.normSq_eq_zero.mp h2

/-- A nonzero Schwartz function has positive squared L2 norm. -/
theorem normSqS_pos {φ : 𝓢(Fin 3 → ℝ, ℂ)} (hφ : φ ≠ 0) : 0 < normSqS φ :=
  lt_of_le_of_ne (normSqS_nonneg φ) fun h => hφ (eq_zero_of_normSqS_eq_zero φ h.symm)

/-! ## The ground state is unique -/

/-- A continuous real-linear functional on three-dimensional space that vanishes on the three
coordinate vectors is zero. -/
theorem clm_eq_zero_of_single (L : (Fin 3 → ℝ) →L[ℝ] ℂ) (h : ∀ i, L (Pi.single i 1) = 0) :
    L = 0 := by
  ext v
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin 3 → ℝ) := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three]
  rw [ContinuousLinearMap.zero_apply, hv, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, h i, smul_zero]

/-- For `κ > 0`: a Schwartz function annihilated by the three lowering operators is its value
at the origin times the Gaussian. -/
theorem eq_smul_gaussS_of_lowS_eq_zero {κ : ℝ} (hκ : 0 < κ) (ψ : 𝓢(Fin 3 → ℝ, ℂ))
    (h : ∀ i, lowS κ i ψ = 0) : ψ = ψ 0 • gaussS κ := by
  have hd : Differentiable ℝ (fun y => ψ y * gaussFun (-κ) y) := fun y =>
    ψ.differentiableAt.mul (hasFDerivAt_gaussFun (-κ) y).differentiableAt
  have h0 : ∀ y, fderiv ℝ (fun y => ψ y * gaussFun (-κ) y) y = 0 := by
    intro y
    refine clm_eq_zero_of_single _ fun i => ?_
    have hi : lowS κ i ψ y = 0 := by rw [h i, SchwartzMap.zero_apply]
    rw [lowS_apply, SchwartzMap.add_apply, SchwartzMap.smul_apply, mulS_apply, dS_apply,
      smul_eq_mul] at hi
    rw [fderiv_fun_mul ψ.differentiableAt (hasFDerivAt_gaussFun (-κ) y).differentiableAt,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, fderiv_gaussFun, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination gaussFun (-κ) y * hi
  ext x
  have h1 : ψ x * gaussFun (-κ) x = ψ 0 * gaussFun (-κ) 0 := is_const_of_fderiv_eq_zero hd h0 x 0
  have h2 : gaussFun (-κ) (0 : Fin 3 → ℝ) = 1 := by simp [gaussFun]
  rw [h2, mul_one] at h1
  rw [SchwartzMap.smul_apply, gaussS_apply hκ, smul_eq_mul, ← h1, mul_assoc, gaussFun_neg_mul,
    mul_one]

end Pair

section Complete

open MvPolynomial
open scoped SchwartzMap

/-! ## Completeness: every Schwartz eigenfunction lies in a level -/

/-- For `κ > 0`: if the number operator acts on `ψ` as the number `ν`, it acts on each lowered
function `lowS κ k ψ` as `ν - 1`. -/
theorem numS_lowS_eigen {κ : ℝ} (hκ : 0 < κ) {ψ : 𝓢(Fin 3 → ℝ, ℂ)} {ν : ℂ}
    (h : numS κ ψ = ν • ψ) (k : Fin 3) :
    numS κ (lowS κ k ψ) = (ν - 1) • lowS κ k ψ := by
  rw [numS_lowS κ hκ.ne' k ψ, h, map_smul, sub_smul, one_smul]

/-- For `κ > 0`: an eigenvalue of the number operator on a nonzero Schwartz function has real
part at least zero. -/
theorem re_nonneg_of_numS_eigen {κ : ℝ} (hκ : 0 < κ) {ψ : 𝓢(Fin 3 → ℝ, ℂ)} {ν : ℂ}
    (h : numS κ ψ = ν • ψ) (hψ : ψ ≠ 0) : 0 ≤ ν.re := by
  have h1 : pairL ψ (numS κ ψ)
      = ((∑ k, 1 / (2 * κ) * normSqS (lowS κ k ψ) : ℝ) : ℂ) := by
    rw [numS_apply, map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [genS_apply, map_smul, pairL_raiseS, pairL_self, smul_eq_mul, Complex.ofReal_mul]
  have h2 : pairL ψ (numS κ ψ) = ν * (normSqS ψ : ℂ) := by
    rw [h, map_smul, pairL_self, smul_eq_mul]
  have h3 := congrArg Complex.re (h2.symm.trans h1)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.ofReal_re] at h3
  have hsum : 0 ≤ ∑ k, 1 / (2 * κ) * normSqS (lowS κ k ψ) :=
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (div_nonneg zero_le_one (mul_pos two_pos hκ).le) (normSqS_nonneg _)
  rw [← h3] at hsum
  exact nonneg_of_mul_nonneg_left hsum (normSqS_pos hψ)

/-- For `κ > 0`: a nonzero eigenfunction of the number operator that is annihilated by the three
lowering operators has eigenvalue `0` and lies in level `0`. -/
theorem ground_of_lowS_eq_zero {κ : ℝ} (hκ : 0 < κ) {ψ : 𝓢(Fin 3 → ℝ, ℂ)} {ν : ℂ}
    (h : numS κ ψ = ν • ψ) (hψ : ψ ≠ 0) (hl : ∀ k, lowS κ k ψ = 0) :
    ν = ((0 : ℕ) : ℂ) ∧ ψ ∈ level κ 0 := by
  have hmem : ψ ∈ level κ 0 := by
    rw [eq_smul_gaussS_of_lowS_eq_zero hκ ψ hl]
    exact smul_gaussS_mem_level_zero κ (ψ 0)
  refine ⟨?_, hmem⟩
  have h1 := numS_of_mem_level hκ hmem
  rw [h] at h1
  have h2 : (ν - ((0 : ℕ) : ℂ)) • ψ = 0 := by rw [sub_smul, h1, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_smul_eq_zero' h2 hψ)

/-- For `κ > 0`: a nonzero eigenfunction of the number operator whose eigenvalue has real part
below `n + 1` has a whole number `m` as eigenvalue and lies in level `m`. -/
theorem numS_eigen_aux {κ : ℝ} (hκ : 0 < κ) : ∀ n : ℕ, ∀ (ψ : 𝓢(Fin 3 → ℝ, ℂ)) (ν : ℂ),
    numS κ ψ = ν • ψ → ψ ≠ 0 → ν.re < n + 1 → ∃ m : ℕ, ν = m ∧ ψ ∈ level κ m := by
  intro n
  induction n with
  | zero =>
    intro ψ ν h hψ hre
    by_cases hl : ∀ k, lowS κ k ψ = 0
    · exact ⟨0, ground_of_lowS_eq_zero hκ h hψ hl⟩
    · exfalso
      obtain ⟨k, hk⟩ := not_forall.mp hl
      have h1 := re_nonneg_of_numS_eigen hκ (numS_lowS_eigen hκ h k) hk
      rw [Complex.sub_re, Complex.one_re] at h1
      push_cast at hre
      linarith
  | succ n ih =>
    intro ψ ν h hψ hre
    by_cases hl : ∀ k, lowS κ k ψ = 0
    · exact ⟨0, ground_of_lowS_eq_zero hκ h hψ hl⟩
    · obtain ⟨k₀, hk₀⟩ := not_forall.mp hl
      have hre' : (ν - 1).re < (n : ℝ) + 1 := by
        rw [Complex.sub_re, Complex.one_re]
        push_cast at hre
        linarith
      obtain ⟨m, hm, _⟩ := ih (lowS κ k₀ ψ) (ν - 1) (numS_lowS_eigen hκ h k₀) hk₀ hre'
      have hall : ∀ k, lowS κ k ψ ∈ level κ m := by
        intro k
        by_cases hk : lowS κ k ψ = 0
        · rw [hk]
          exact Submodule.zero_mem _
        · obtain ⟨m', hm', hmem'⟩ :=
            ih (lowS κ k ψ) (ν - 1) (numS_lowS_eigen hκ h k) hk hre'
          have hmm : m' = m := Nat.cast_injective (R := ℂ) (hm'.symm.trans hm)
          rw [hmm] at hmem'
          exact hmem'
      have hν : ν = ((m + 1 : ℕ) : ℂ) := by
        rw [Nat.cast_add_one, ← hm, sub_add_cancel]
      have hν0 : ν ≠ 0 := by
        rw [hν]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hnum : numS κ ψ ∈ level κ (m + 1) := by
        rw [numS_apply]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [genS_apply]
        exact Submodule.smul_mem _ _ (raiseS_mem_level κ k (hall k))
      refine ⟨m + 1, hν, ?_⟩
      have hψeq : ν⁻¹ • numS κ ψ = ψ := by rw [h, inv_smul_smul₀ hν0]
      rw [← hψeq]
      exact Submodule.smul_mem _ _ hnum

/-- For `κ > 0`: every nonzero Schwartz eigenfunction of the number operator has a whole number
`m` as eigenvalue and lies in level `m`. -/
theorem numS_eigen {κ : ℝ} (hκ : 0 < κ) {ψ : 𝓢(Fin 3 → ℝ, ℂ)} {ν : ℂ}
    (h : numS κ ψ = ν • ψ) (hψ : ψ ≠ 0) : ∃ m : ℕ, ν = m ∧ ψ ∈ level κ m := by
  obtain ⟨n, hn⟩ := exists_nat_gt ν.re
  exact numS_eigen_aux hκ n ψ ν h hψ (hn.trans (lt_add_one _))

/-- For `κ > 0` the eigenspace of the number operator for the whole number `n`, inside Schwartz
space, is level `n`. -/
theorem eigenspace_numS {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Module.End.eigenspace (numS κ) (n : ℂ) = level κ n := by
  refine le_antisymm (fun ψ hψ => ?_) (fun ψ hψ => ?_)
  · rw [Module.End.mem_eigenspace_iff] at hψ
    by_cases h0 : ψ = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · obtain ⟨m, hm, hmem⟩ := numS_eigen hκ hψ h0
      have hmn : n = m := Nat.cast_injective (R := ℂ) hm
      rw [hmn]
      exact hmem
  · rw [Module.End.mem_eigenspace_iff]
    exact numS_of_mem_level hκ hψ

/-- For `κ > 0` each of the nine operators carries every level into itself. -/
theorem genS_mem_level {κ : ℝ} (hκ : 0 < κ) (i j : Fin 3) {n : ℕ} {ψ : 𝓢(Fin 3 → ℝ, ℂ)}
    (hψ : ψ ∈ level κ n) : genS κ i j ψ ∈ level κ n := by
  rw [← eigenspace_numS hκ n, Module.End.mem_eigenspace_iff, ← genS_numS κ hκ.ne' i j ψ,
    numS_of_mem_level hκ hψ, map_smul]

/-! ## The spectrum of the Hamiltonian on Schwartz space -/

/-- For `ħ, m, ω > 0`: every nonzero Schwartz eigenfunction of the Hamiltonian has an eigenvalue
`ħ ω (n + 3/2)` with `n` a whole number, and lies in level `n`. -/
theorem oscHam_eigen {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    {ψ : 𝓢(Fin 3 → ℝ, ℂ)} {E : ℂ} (h : oscHam ħ m ω ψ = E • ψ) (hψ : ψ ≠ 0) :
    ∃ n : ℕ, E = ((ħ * ω : ℝ) : ℂ) * ((n : ℂ) + 3 / 2) ∧ ψ ∈ level (m * ω / ħ) n := by
  have ha : ((ħ * ω : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hħ hω).ne'
  rw [oscHam_eq ħ m ω hħ.ne' hm.ne' hω.ne'] at h
  have h1 : numS (m * ω / ħ) ψ = (((ħ * ω : ℝ) : ℂ)⁻¹ * E - 3 / 2) • ψ := by
    rw [sub_smul, mul_smul]
    exact eq_sub_of_add_eq ((eq_inv_smul_iff₀ ha).mpr h)
  obtain ⟨n, hn, hmem⟩ := numS_eigen (div_pos (mul_pos hm hω) hħ) h1 hψ
  refine ⟨n, ?_, hmem⟩
  rw [← hn, sub_add_cancel, mul_inv_cancel_left₀ ha]

/-- For `ħ, m, ω > 0` the eigenspace of the Hamiltonian for the eigenvalue `ħ ω (n + 3/2)`,
inside Schwartz space, is level `n`. -/
theorem eigenspace_oscHam {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Module.End.eigenspace (oscHam ħ m ω) (((ħ * ω : ℝ) : ℂ) * ((n : ℂ) + 3 / 2))
      = level (m * ω / ħ) n := by
  have ha : ((ħ * ω : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hħ hω).ne'
  refine le_antisymm (fun ψ hψ => ?_) (fun ψ hψ => ?_)
  · rw [Module.End.mem_eigenspace_iff] at hψ
    by_cases h0 : ψ = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · obtain ⟨k, hk, hmem⟩ := oscHam_eigen hħ hm hω hψ h0
      have h1 : (n : ℂ) + 3 / 2 = (k : ℂ) + 3 / 2 := mul_left_cancel₀ ha hk
      have h2 : n = k := Nat.cast_injective (R := ℂ) (add_right_cancel h1)
      rw [h2]
      exact hmem
  · rw [Module.End.mem_eigenspace_iff]
    obtain ⟨p, hp, hpψ⟩ := (mem_level_iff _ n ψ).mp hψ
    rw [← hpψ]
    exact oscHam_fock hħ hm hω hp

/-- For `ħ, m, ω > 0`: a number that is not of the form `ħ ω (n + 3/2)` with `n` a whole number
has no nonzero Schwartz eigenfunction. -/
theorem eigenspace_oscHam_eq_bot {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) {E : ℂ}
    (hE : ∀ n : ℕ, E ≠ ((ħ * ω : ℝ) : ℂ) * ((n : ℂ) + 3 / 2)) :
    Module.End.eigenspace (oscHam ħ m ω) E = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  rw [Module.End.mem_eigenspace_iff] at hψ
  by_contra h0
  obtain ⟨n, hn, _⟩ := oscHam_eigen hħ hm hω hψ h0
  exact hE n hn

/-- The degeneracy: for `ħ, m, ω > 0` the eigenspace of the Hamiltonian for the eigenvalue
`ħ ω (n + 3/2)`, inside Schwartz space, has dimension `(n + 1) (n + 2) / 2`. -/
theorem degeneracy {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (n : ℕ) :
    Module.finrank ℂ
        (Module.End.eigenspace (oscHam ħ m ω) (((ħ * ω : ℝ) : ℂ) * ((n : ℂ) + 3 / 2)))
      = (n + 1) * (n + 2) / 2 := by
  rw [eigenspace_oscHam hħ hm hω n]
  exact finrank_level (div_pos (mul_pos hm hω) hħ) n

/-- The level energy `ħ ω (n + 3/2)` as a real number. -/
noncomputable def levelEnergy (ħ ω : ℝ) (n : ℕ) : ℝ := ħ * ω * (n + 3 / 2)

/-- The eigenvalue used in the statements above is the real number `levelEnergy ħ ω n`. -/
theorem ofReal_levelEnergy (ħ ω : ℝ) (n : ℕ) :
    ((levelEnergy ħ ω n : ℝ) : ℂ) = ((ħ * ω : ℝ) : ℂ) * ((n : ℂ) + 3 / 2) := by
  rw [levelEnergy, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat]

/-! ## Each level is one multiplet of the nine operators -/

/-- For `κ > 0`: the polynomials whose Fock states lie in a subspace of level `n` are
homogeneous of degree `n`. -/
theorem comap_fock_le {κ : ℝ} (hκ : 0 < κ) {n : ℕ} {W : Submodule ℂ 𝓢(Fin 3 → ℝ, ℂ)}
    (hW : W ≤ level κ n) : W.comap (fock κ) ≤ homogeneousSubmodule (Fin 3) ℂ n := by
  intro p hp
  obtain ⟨q, hq, hqp⟩ := (mem_level_iff κ n _).mp (hW (Submodule.mem_comap.mp hp))
  rw [← fock_injective hκ hqp, mem_homogeneousSubmodule]
  exact hq

/-- The polynomials whose Fock states lie in a nonzero subspace of level `n` form a nonzero
subspace. -/
theorem comap_fock_ne_bot {κ : ℝ} {n : ℕ} {W : Submodule ℂ 𝓢(Fin 3 → ℝ, ℂ)}
    (hW : W ≤ level κ n) (hne : W ≠ ⊥) : W.comap (fock κ) ≠ ⊥ := by
  obtain ⟨ψ, hψW, hψ0⟩ := (Submodule.ne_bot_iff W).mp hne
  obtain ⟨q, _, hqψ⟩ := (mem_level_iff κ n ψ).mp (hW hψW)
  refine (Submodule.ne_bot_iff _).mpr ⟨q, ?_, ?_⟩
  · rw [Submodule.mem_comap, hqψ]
    exact hψW
  · intro hq0
    rw [hq0, map_zero] at hqψ
    exact hψ0 hqψ.symm

/-- A subspace of level `n` that holds the Fock states of all homogeneous polynomials of degree
`n` is the whole level. -/
theorem eq_level_of_comap_fock {κ : ℝ} {n : ℕ} {W : Submodule ℂ 𝓢(Fin 3 → ℝ, ℂ)}
    (hW : W ≤ level κ n) (hfull : W.comap (fock κ) = homogeneousSubmodule (Fin 3) ℂ n) :
    W = level κ n := by
  refine le_antisymm hW fun ψ hψ => ?_
  obtain ⟨q, hq, hqψ⟩ := (mem_level_iff κ n ψ).mp hψ
  have hqW : q ∈ W.comap (fock κ) := by
    rw [hfull, mem_homogeneousSubmodule]
    exact hq
  rw [← hqψ]
  exact Submodule.mem_comap.mp hqW

/-- For `κ > 0`: a subspace of level `n` that is not zero and is carried into itself by the six
operators `genS κ i j` with `i ≠ j` is the whole level. -/
theorem level_irreducible_genS {κ : ℝ} (hκ : 0 < κ) (n : ℕ)
    (W : Submodule ℂ 𝓢(Fin 3 → ℝ, ℂ)) (hW : W ≤ level κ n) (hne : W ≠ ⊥)
    (hinv : ∀ i j : Fin 3, i ≠ j → ∀ ψ ∈ W, genS κ i j ψ ∈ W) : W = level κ n := by
  refine eq_level_of_comap_fock hW
    (level_irreducible n (W.comap (fock κ)) (comap_fock_le hκ hW) (comap_fock_ne_bot hW hne) ?_)
  intro i j hij p hp
  rw [Submodule.mem_comap, ← genS_fock hκ]
  exact hinv i j hij _ (Submodule.mem_comap.mp hp)

end Complete

section Sym

open MvPolynomial MeasureTheory
open scoped SchwartzMap

/-! ## The group SU(3) on the levels -/

/-- The pairing is subtractive in its first argument. -/
theorem pairL_sub_left (φ₁ φ₂ ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    pairL (φ₁ - φ₂) ψ = pairL φ₁ ψ - pairL φ₂ ψ := by
  have e : (fun x => (starRingEnd ℂ) ((φ₁ - φ₂) x) * ψ x)
      = fun x => (starRingEnd ℂ) (φ₁ x) * ψ x - (starRingEnd ℂ) (φ₂ x) * ψ x :=
    funext fun x => by rw [SchwartzMap.sub_apply, map_sub, sub_mul]
  rw [pairL_apply, pairL_apply, pairL_apply, e,
    integral_sub (integrable_conj_mul φ₁ ψ) (integrable_conj_mul φ₂ ψ)]

/-- The pairing with the zero function in the first argument vanishes. -/
theorem pairL_zero_left (ψ : 𝓢(Fin 3 → ℝ, ℂ)) : pairL 0 ψ = 0 := by
  have h := pairL_sub_left ψ ψ ψ
  rw [sub_self, sub_self] at h
  exact h

/-- The raising operator is the adjoint of the lowering operator for the pairing. -/
theorem pairL_lowS (κ : ℝ) (φ ψ : 𝓢(Fin 3 → ℝ, ℂ)) (k : Fin 3) :
    pairL φ (lowS κ k ψ) = pairL (raiseS κ k φ) ψ := by
  rw [lowS_apply, raiseS_apply, map_add, map_smul, pairL_sub_left, pairL_smul_left, pairL_dS,
    pairL_mulS, Complex.conj_ofReal, smul_eq_mul, sub_eq_add_neg]

/-- The nine operators are closed under the adjoint for the pairing: the adjoint of
`genS κ i j` is `genS κ j i`. -/
theorem pairL_genS (κ : ℝ) (i j : Fin 3) (φ ψ : 𝓢(Fin 3 → ℝ, ℂ)) :
    pairL (genS κ i j φ) ψ = pairL φ (genS κ j i ψ) := by
  rw [genS_apply, genS_apply, pairL_smul_left, map_smul, Complex.conj_ofReal, ← pairL_lowS,
    ← pairL_raiseS, smul_eq_mul]

/-- The pairing as an additive map in its first argument. -/
noncomputable def pairAdd (ψ : 𝓢(Fin 3 → ℝ, ℂ)) : 𝓢(Fin 3 → ℝ, ℂ) →+ ℂ where
  toFun φ := pairL φ ψ
  map_zero' := pairL_zero_left ψ
  map_add' φ₁ φ₂ := pairL_add_left φ₁ φ₂ ψ

/-- The additive map `pairAdd ψ` is the pairing with `ψ` in the second argument. -/
theorem pairAdd_apply (ψ φ : 𝓢(Fin 3 → ℝ, ℂ)) : pairAdd ψ φ = pairL φ ψ := rfl

/-- For `κ > 0` the pairing of the Gaussian with a Fock state is the constant term of the
polynomial times the pairing of the Gaussian with itself. -/
theorem pairL_gaussS_fock {κ : ℝ} (hκ : 0 < κ) (r : MvPolynomial (Fin 3) ℂ) :
    pairL (gaussS κ) (fock κ r) = coeff 0 r * pairL (gaussS κ) (gaussS κ) := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [fock_C, map_smul, smul_eq_mul, coeff_zero_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, coeff_add, add_mul]
  | mul_X p i _ =>
    rw [mul_comm p (X i), fock_X_mul, pairL_raiseS, lowS_gaussS hκ, pairL_zero_left,
      coeff_X_mul', if_neg (Finsupp.notMem_support_iff.mpr rfl), zero_mul]

/-- The Fock state of a substituted product `X k * p` in terms of the raising operators. -/
theorem fock_sub3_X_mul (κ : ℝ) (U : Matrix (Fin 3) (Fin 3) ℂ) (k : Fin 3)
    (p : MvPolynomial (Fin 3) ℂ) :
    fock κ (sub3 U (X k * p)) = ∑ i, U i k • raiseS κ i (fock κ (sub3 U p)) := by
  rw [map_mul, sub3_X, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, C_mul', map_smul, fock_X_mul]

/-- Unitarity: for `κ > 0` and a matrix `U` with `star U * U = 1`, the substitution by `U`
keeps the pairing of Fock states. -/
theorem pairL_fock_sub3 {κ : ℝ} (hκ : 0 < κ) {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : star U * U = 1) (p : MvPolynomial (Fin 3) ℂ) :
    ∀ q : MvPolynomial (Fin 3) ℂ,
      pairL (fock κ (sub3 U p)) (fock κ (sub3 U q)) = pairL (fock κ p) (fock κ q) := by
  have hU' : ∀ k j : Fin 3, ∑ i, (starRingEnd ℂ) (U i k) * U i j = if k = j then 1 else 0 := by
    intro k j
    have h := congrFun (congrFun hU k) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.star_apply, starRingEnd_apply]
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro q
    rw [sub3_C, fock_C, pairL_smul_left, pairL_smul_left, pairL_gaussS_fock hκ,
      pairL_gaussS_fock hκ, coeff_zero_sub3]
  | add p₁ p₂ hp₁ hp₂ =>
    intro q
    simp only [map_add, pairL_add_left, hp₁ q, hp₂ q]
  | mul_X p k hp =>
    intro q
    have hL : pairL (fock κ (sub3 U (p * X k))) (fock κ (sub3 U q))
        = ∑ i, (starRingEnd ℂ) (U i k) * ((2 * κ : ℂ) *
            ∑ j, U i j * pairL (fock κ p) (fock κ (pderiv j q))) := by
      rw [mul_comm p (X k), fock_sub3_X_mul, ← pairAdd_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pairAdd_apply, pairL_smul_left, ← pairL_lowS, lowS_fock hκ, map_smul, smul_eq_mul,
        pderiv_sub3, map_sum, map_sum]
      refine congrArg (fun z => (starRingEnd ℂ) (U i k) * z)
        (congrArg (fun z => (2 * κ : ℂ) * z) (Finset.sum_congr rfl fun j _ => ?_))
      rw [C_mul', map_smul, map_smul, smul_eq_mul, hp (pderiv j q)]
    have hR : pairL (fock κ (p * X k)) (fock κ q)
        = (2 * κ : ℂ) * pairL (fock κ p) (fock κ (pderiv k q)) := by
      rw [mul_comm p (X k), fock_X_mul, ← pairL_lowS, lowS_fock hκ, map_smul, smul_eq_mul]
    have hre : (∑ i, (starRingEnd ℂ) (U i k) * ((2 * κ : ℂ) *
          ∑ j, U i j * pairL (fock κ p) (fock κ (pderiv j q))))
        = (2 * κ : ℂ) * ∑ j, (∑ i, (starRingEnd ℂ) (U i k) * U i j) *
            pairL (fock κ p) (fock κ (pderiv j q)) := by
      simp only [Fin.sum_univ_three]
      ring
    rw [hL, hR, hre]
    simp only [hU' k, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- For `κ > 0` the substitution by a matrix gives a well defined map on Fock states. -/
theorem fock_sub3_congr {κ : ℝ} (hκ : 0 < κ) (U : Matrix (Fin 3) (Fin 3) ℂ)
    {p q : MvPolynomial (Fin 3) ℂ} (h : fock κ p = fock κ q) :
    fock κ (sub3 U p) = fock κ (sub3 U q) := by
  rw [fock_injective hκ h]

/-- The substitution by a matrix carries every level into itself. -/
theorem fock_sub3_mem_level (κ : ℝ) (U : Matrix (Fin 3) (Fin 3) ℂ) {n : ℕ}
    {p : MvPolynomial (Fin 3) ℂ} (hp : p.IsHomogeneous n) : fock κ (sub3 U p) ∈ level κ n :=
  (mem_level_iff κ n _).mpr ⟨sub3 U p, sub3_isHomogeneous U hp, rfl⟩

/-- For `ħ, m, ω > 0` the substituted Fock state of a homogeneous polynomial of degree `n` is
again an eigenvector of the Hamiltonian with eigenvalue `ħ ω (n + 3/2)`. -/
theorem oscHam_fock_sub3 {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    (U : Matrix (Fin 3) (Fin 3) ℂ) {n : ℕ} {p : MvPolynomial (Fin 3) ℂ}
    (hp : p.IsHomogeneous n) :
    oscHam ħ m ω (fock (m * ω / ħ) (sub3 U p))
      = (((ħ * ω : ℝ) : ℂ) * ((n : ℂ) + 3 / 2)) • fock (m * ω / ħ) (sub3 U p) :=
  oscHam_fock hħ hm hω (sub3_isHomogeneous U hp)

/-- For `κ > 0`: a subspace of level `n` that is not zero and is carried into itself by the
substitutions of all matrices of the group SU(3) is the whole level. -/
theorem level_irreducible_SU3 {κ : ℝ} (hκ : 0 < κ) (n : ℕ)
    (W : Submodule ℂ 𝓢(Fin 3 → ℝ, ℂ)) (hW : W ≤ level κ n) (hne : W ≠ ⊥)
    (hinv : ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ p : MvPolynomial (Fin 3) ℂ,
      fock κ p ∈ W → fock κ (sub3 U p) ∈ W) : W = level κ n :=
  eq_level_of_comap_fock hW
    (level_irreducible_group n (W.comap (fock κ)) (comap_fock_le hκ hW)
      (comap_fock_ne_bot hW hne)
      (fun U hU p hp => Submodule.mem_comap.mpr (hinv U hU p (Submodule.mem_comap.mp hp))))

end Sym

end W51_Q0112

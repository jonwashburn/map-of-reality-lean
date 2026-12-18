import Mathlib

/-!
# Bloch sphere, harmonic oscillator spectrum, ladder operators and coherent states

Four map squares, one standalone file (`import Mathlib` only). Each square has its own namespace
and one flagship theorem, the conjunction of the main results of its chapter:

* `W22Q0053.Q0053_bloch_sphere_qubit_states_complete` (Q-0053, "Derive the one-to-one map between
  pure two-level states and points on a sphere, with mixed states filling its interior."):
  qubit density matrices (positive semidefinite `2 x 2` complex matrices of trace one) correspond
  one to one to the closed unit ball of `ℝ^3` through `ρ = (1 + r·σ)/2`, `r_k = Re tr (ρ σ_k)`;
  pure states (projectors `ψ ψ†` of unit vectors, equivalently unit vectors modulo a phase)
  correspond one to one to the unit sphere, mixed states to the open ball; purity
  `tr ρ^2 = (1 + |r|^2)/2`, eigenvalues `(1 + |r|)/2` and `(1 - |r|)/2`, overlaps
  `|⟨ψ|φ⟩|^2 = (1 + b·c)/2` for unit vectors, orthogonal iff antipodal; conjugation by `U ∈ SU(2)`
  acts on Bloch vectors by a rotation `rot U ∈ SO(3)`, giving a surjective homomorphism
  `SU(2) → SO(3)` with kernel `{1, -1}`.

* `W22Q0058.Q0058_harmonic_oscillator_spectrum_hermite_complete` (Q-0058, "Derive the equally
  spaced energy levels (n + ½)ħω of the harmonic oscillator and their Hermite-function
  eigenstates."): the Rodrigues formula for the physicists' Hermite polynomials; for every scale
  `0 < a` the normalized Hermite functions `ψ_n(x) = (a/(√π 2^n n!))^{1/2} H_n(a x) e^{-a^2 x^2/2}`
  are orthonormal and form a Hilbert basis of `L²(ℝ)` (completeness is proved from the
  uniqueness of a finite measure with a given characteristic function); for `0 < m, om, ħ` and
  `a = √(m om/ħ)`, `ψ_n` solves `-(ħ^2/(2m)) ψ'' + (m om^2/2) x^2 ψ = (n + 1/2) ħ om ψ` at every
  `x`; every nonzero twice continuously differentiable square-integrable solution, and every
  nonzero `F ∈ L²(ℝ)` solving the equation weakly against all polynomial-times-Gaussian test
  functions, has energy `(n + 1/2) ħ om` for some `n ∈ ℕ` and is a multiple of `ψ_n`.

* `W22Q0059.Q0059_oscillator_ladder_operators_number_states_complete` (Q-0059, "Derive the raising
  and lowering operators of the oscillator and the number states they generate."): on an arbitrary
  complex inner product space with an adjoint pair `a, a†` on a common invariant submodule obeying
  `[a, a†] = 1`: positivity of `N = a† a`, `[N, a] = -a`, `[N, a†] = a†`, every eigenvalue of `N`
  is a natural number, the number states `(a†)^n Ω/√(n!)` of a normalized ground state are
  orthonormal eigenvectors with `a|n⟩ = √n |n-1⟩`, `a†|n⟩ = √(n+1) |n+1⟩`; for `0 < m, om, ħ`, the
  Hamiltonian identity `P^2/(2m) + m om^2 X^2/2 = ħ om (N + 1/2)` and `[X, P] = iħ`; no nonzero
  finite-dimensional realization; concrete realizations on `ℓ²(ℕ)` and on the Hermite functions in
  `L²(ℝ)`, where, for `0 < a`, the abstract maps applied to each Hermite function `ψ_n` agree almost
  everywhere with the differential operators `(a x f ± a⁻¹ f')/√2`.

* `W22Q0047.Q0047_oscillator_coherent_states_classical_trajectories_complete` (Q-0047, "Derive
  coherent states as eigenstates of the annihilation operator that follow classical oscillator
  trajectories without spreading."): Fock coherent states (normalization, overlaps, Poisson
  statistics, eigenvectors of `a` and their uniqueness, the resolution of identity
  `(1/π) ∫ ⟨φ|α⟩⟨α|ψ⟩ d²α = ⟨φ|ψ⟩` on all of `ℓ²(ℕ)`, existence and uniqueness of the Fock
  evolution); the displaced Gaussian `Φ_α` in `L²(ℝ)`, an eigenfunction of the annihilation
  operator whose Hermite coefficients are the Fock amplitudes; for `0 < m, om, ħ` and
  `a = √(m om/ħ)`: the exact time-dependent
  Schrodinger equation for `e^{-i om t/2} Φ_{α e^{-i om t}}`, means on the classical trajectory,
  constant variances `ħ/(2 m om)` and `m ħ om/2` with `Δx Δp = ħ/2` at every time, and existence and
  uniqueness of the weak `L²` solution with initial value `Φ_α`.

## Conventions

Mathlib's total functions appear with their conventions: `Real.sqrt x = 0` for `x < 0`; `x / 0 = 0`;
`deriv f x = 0` where `f` is not differentiable; a `tsum` of a non-summable family and an integral
of a non-integrable function are `0`. Statements are read with these conventions. Where a
default value could hide a failure, the statement carries hypotheses that exclude it or an
explicit summability, integrability or differentiability conjunct. The other integrals, sums
and derivatives in the flagships (for example `∫ ψ_m ψ_n`, `∫ x |Φ(t,x)|^2`, the Fock means, the
weak-form integrals) are of integrable, summable or differentiable functions, which the file
proves but the flagships do not restate. The letter `om` is the angular frequency (the symbol `ω` is reserved by
a Mathlib notation in parts of this file); `ħ` is a real parameter, positive where stated.
-/

set_option autoImplicit false

section Part_P1_Bloch

/-!
# Q-0053: the Bloch sphere of qubit states

Statement to derive: "Derive the one-to-one map between pure two-level states and points on a
sphere, with mixed states filling its interior."

Objects:
* a two-level state is a density matrix: a positive semidefinite `2 x 2` complex matrix of
  trace one (`IsDensity`);
* a pure state is the projector `psi psi^dagger` of a unit vector `psi` of `C^2` (`IsPure`); a
  pure two-level state as a ray is a unit vector up to a phase factor (`raySetoid`); a mixed
  state is a density matrix that is not pure;
* the Bloch vector of `rho` is `r_i = Re tr (rho sigma_i)` with the Pauli matrices (`bloch`);
  conversely `densityOf r = (1 + r . sigma) / 2`;
* the unit sphere `S = {r | r_1^2 + r_2^2 + r_3^2 = 1}`, the closed ball (`<= 1`) and its
  interior, the open ball (`< 1`), all in `R^3`; `mem_sphere_iff`, `mem_closedBall_iff` and
  `mem_ball_iff` identify them with Mathlib's sphere and balls of `EuclideanSpace ℝ (Fin 3)`.

Results.
* `densityEquivBall`: `rho |-> bloch rho` is a bijection from density matrices onto the closed
  unit ball, with inverse `densityOf`.
* `isPure_iff_sphere`, `isPure_iff_purity`: a density matrix is pure iff its Bloch vector lies
  on the sphere iff `tr rho^2 = 1`.
* `rayEquivSphere`: the one-to-one map from pure two-level states (unit vectors modulo a phase)
  onto the sphere; `proj_eq_proj_iff`: two unit vectors give the same pure state iff they differ
  by a phase.
* `mixedEquivInterior`: the mixed states correspond one-to-one to the interior of the sphere
  (they fill it).
* `exists_pure_decomposition`: every density matrix is a convex mixture of two pure states,
  with both weights positive and the two pure states distinct when it is mixed;
  `mixture_isDensity`, `bloch_mixture`: every finite mixture of pure states is a density matrix
  whose Bloch vector is the mixture of the Bloch vectors; `mixture_two_interior`: a proper
  mixture of two distinct pure states lies strictly inside the sphere.

-/


open Matrix Complex
open scoped ComplexOrder ComplexConjugate

namespace W22Q0053

/-- Complex `2 x 2` matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The Pauli matrix `sigma_x = !![0, 1; 1, 0]`. -/
def σx : M2 := !![0, 1; 1, 0]
/-- The Pauli matrix `sigma_y = !![0, -I; I, 0]`. -/
def σy : M2 := !![0, -I; I, 0]
/-- The Pauli matrix `sigma_z = !![1, 0; 0, -1]`. -/
def σz : M2 := !![1, 0; 0, -1]

/-- A two-level state: a positive semidefinite matrix of trace one. -/
def IsDensity (ρ : M2) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- A unit vector of `C^2`. -/
def IsUnitVec (ψ : Fin 2 → ℂ) : Prop := normSq (ψ 0) + normSq (ψ 1) = 1

/-- The projector `psi psi^dagger`. -/
def proj (ψ : Fin 2 → ℂ) : M2 := vecMulVec ψ (star ψ)

/-- A pure state: the projector of a unit vector. -/
def IsPure (ρ : M2) : Prop := ∃ ψ, IsUnitVec ψ ∧ ρ = proj ψ

/-- The Bloch vector `r_i = Re tr (rho sigma_i)`. -/
noncomputable def bloch (ρ : M2) : Fin 3 → ℝ :=
  ![(ρ * σx).trace.re, (ρ * σy).trace.re, (ρ * σz).trace.re]

/-- The matrix `(1 + r . sigma) / 2`. -/
noncomputable def densityOf (r : Fin 3 → ℝ) : M2 :=
  (1 / 2 : ℂ) • (1 + (r 0 : ℂ) • σx + (r 1 : ℂ) • σy + (r 2 : ℂ) • σz)

/-- Squared Euclidean length in `R^3`. -/
def sq3 (r : Fin 3 → ℝ) : ℝ := r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2

/-- `sq3` is the squared Euclidean length, so `sq3 r = 1`, `sq3 r <= 1` and `sq3 r < 1` are the
unit sphere, the closed unit ball and the open unit ball (the interior) of `R^3`. -/
theorem sq3_eq_norm_sq (r : EuclideanSpace ℝ (Fin 3)) : sq3 (fun i => r i) = ‖r‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [sq3]

/-- For every `r ∈ EuclideanSpace ℝ (Fin 3)`: `r` lies on the unit sphere of Mathlib iff
`sq3 r = 1`. -/
theorem mem_sphere_iff (r : EuclideanSpace ℝ (Fin 3)) :
    r ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ sq3 (fun i => r i) = 1 := by
  rw [mem_sphere_zero_iff_norm, sq3_eq_norm_sq]
  have := norm_nonneg r
  constructor
  · intro h; rw [h]; norm_num
  · intro h; nlinarith

/-- For every `r ∈ EuclideanSpace ℝ (Fin 3)`: `r` lies in Mathlib's closed unit ball iff
`sq3 r ≤ 1`. -/
theorem mem_closedBall_iff (r : EuclideanSpace ℝ (Fin 3)) :
    r ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ sq3 (fun i => r i) ≤ 1 := by
  rw [mem_closedBall_zero_iff, sq3_eq_norm_sq]
  have := norm_nonneg r
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- For every `r ∈ EuclideanSpace ℝ (Fin 3)`: `r` lies in Mathlib's open unit ball iff `sq3 r < 1`. -/
theorem mem_ball_iff (r : EuclideanSpace ℝ (Fin 3)) :
    r ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ sq3 (fun i => r i) < 1 := by
  rw [mem_ball_zero_iff, sq3_eq_norm_sq]
  have := norm_nonneg r
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-! ## Entries -/

lemma densityOf_entries (r : Fin 3 → ℝ) :
    densityOf r = !![(((1 + r 2 : ℝ)) : ℂ) / 2, ((r 0 : ℂ) - r 1 * I) / 2;
      ((r 0 : ℂ) + r 1 * I) / 2, ((1 - r 2 : ℝ) : ℂ) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [densityOf, σx, σy, σz] <;> ring

lemma bloch_entries (ρ : M2) :
    bloch ρ = ![(ρ 0 1).re + (ρ 1 0).re, (ρ 1 0).im - (ρ 0 1).im, (ρ 0 0).re - (ρ 1 1).re] := by
  funext i
  fin_cases i <;>
    simp [bloch, σx, σy, σz, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma proj_apply (ψ : Fin 2 → ℂ) (i j : Fin 2) : proj ψ i j = ψ i * conj (ψ j) := by
  simp [proj, vecMulVec]

/-! ## The Bloch map and its inverse -/

theorem bloch_densityOf (r : Fin 3 → ℝ) : bloch (densityOf r) = r := by
  rw [bloch_entries, densityOf_entries]
  funext i
  fin_cases i <;> simp <;> ring

lemma trace_densityOf (r : Fin 3 → ℝ) : (densityOf r).trace = 1 := by
  rw [densityOf_entries, Matrix.trace_fin_two]
  simp
  ring

lemma det_densityOf (r : Fin 3 → ℝ) : (densityOf r).det = (((1 - sq3 r) / 4 : ℝ) : ℂ) := by
  rw [densityOf_entries, Matrix.det_fin_two]
  apply Complex.ext <;> simp [sq3, sq] <;> ring

lemma trace_sq_densityOf (r : Fin 3 → ℝ) :
    (densityOf r * densityOf r).trace = (((1 + sq3 r) / 2 : ℝ) : ℂ) := by
  rw [densityOf_entries, Matrix.trace_fin_two]
  apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sq3, sq] <;> ring

/-- A Hermitian matrix of trace one is `densityOf` of its Bloch vector. -/
theorem densityOf_bloch {ρ : M2} (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    densityOf (bloch ρ) = ρ := by
  have h00 : star (ρ 0 0) = ρ 0 0 := hH.apply 0 0
  have h11 : star (ρ 1 1) = ρ 1 1 := hH.apply 1 1
  have h10 : star (ρ 0 1) = ρ 1 0 := hH.apply 1 0
  have i00 : (ρ 0 0).im = 0 := by
    have := congrArg Complex.im h00; simp at this; linarith
  have i11 : (ρ 1 1).im = 0 := by
    have := congrArg Complex.im h11; simp at this; linarith
  have r10 : (ρ 1 0).re = (ρ 0 1).re := by
    have := congrArg Complex.re h10; simp at this; linarith
  have m10 : (ρ 1 0).im = -(ρ 0 1).im := by
    have := congrArg Complex.im h10; simp at this; linarith
  have htr' : (ρ 0 0).re + (ρ 1 1).re = 1 := by
    have := congrArg Complex.re htr
    rw [Matrix.trace_fin_two] at this
    simpa using this
  rw [densityOf_entries, bloch_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> linarith

/-- The Bloch vector of a two-level state lies in the closed unit ball. -/
theorem sq3_bloch_le {ρ : M2} (hρ : IsDensity ρ) : sq3 (bloch ρ) ≤ 1 := by
  have hdet := hρ.1.det_nonneg
  rw [← densityOf_bloch hρ.1.1 hρ.2, det_densityOf] at hdet
  have := (Complex.nonneg_iff.1 hdet).1
  simp at this
  linarith

/-! ## Pure states -/

lemma proj_trace (ψ : Fin 2 → ℂ) :
    (proj ψ).trace = ((normSq (ψ 0) + normSq (ψ 1) : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two, proj_apply, proj_apply, Complex.mul_conj, Complex.mul_conj]
  push_cast; ring

theorem isDensity_proj {ψ : Fin 2 → ℂ} (hψ : IsUnitVec ψ) : IsDensity (proj ψ) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
  rw [proj_trace, hψ]; simp

lemma bloch_proj (ψ : Fin 2 → ℂ) :
    bloch (proj ψ) = ![2 * (ψ 0 * conj (ψ 1)).re, 2 * (ψ 1 * conj (ψ 0)).im,
      normSq (ψ 0) - normSq (ψ 1)] := by
  rw [bloch_entries]
  funext i
  fin_cases i <;> simp [proj_apply, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring

lemma sq3_bloch_proj (ψ : Fin 2 → ℂ) :
    sq3 (bloch (proj ψ)) = (normSq (ψ 0) + normSq (ψ 1)) ^ 2 := by
  rw [bloch_proj]
  simp [sq3, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- The spinor of `n ∈ ℝ^3`: `![0, 1]` if `1 + n 2 = 0`, otherwise
`![Real.sqrt ((1 + n 2) / 2), (n 0 + I n 1) (2 Real.sqrt ((1 + n 2) / 2))⁻¹]`. When `sq3 n = 1` it
is a unit vector with `proj (spinor n) = densityOf n` (`proj_spinor`, `isUnitVec_spinor`); off the
sphere Mathlib's `Real.sqrt` is `0` on negative numbers and `0⁻¹ = 0`. -/
noncomputable def spinor (n : Fin 3 → ℝ) : Fin 2 → ℂ :=
  if 1 + n 2 = 0 then ![0, 1]
  else ![(Real.sqrt ((1 + n 2) / 2) : ℂ),
    ((n 0 : ℂ) + n 1 * I) * ((2 * Real.sqrt ((1 + n 2) / 2))⁻¹ : ℝ)]

theorem proj_spinor {n : Fin 3 → ℝ} (hn : sq3 n = 1) : proj (spinor n) = densityOf n := by
  unfold sq3 at hn
  rw [densityOf_entries]
  by_cases hz : 1 + n 2 = 0
  · have h2 : n 2 = -1 := by linarith
    have h01 : n 0 ^ 2 + n 1 ^ 2 = 0 := by rw [h2] at hn; linarith
    have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have h1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    simp only [spinor, if_pos hz]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [proj_apply, h0, h1, h2]
  · have hpos : 0 < 1 + n 2 := by
      rcases lt_or_gt_of_ne hz with h | h
      · nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
      · exact h
    set s := Real.sqrt ((1 + n 2) / 2) with hs
    have hs2 : s ^ 2 = (1 + n 2) / 2 := Real.sq_sqrt (by linarith)
    have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
    simp only [spinor, if_neg hz]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [proj_apply, Complex.mul_re, Complex.mul_im, ← hs] <;>
      field_simp <;> nlinarith [hs2, hn]

theorem isUnitVec_spinor {n : Fin 3 → ℝ} (hn : sq3 n = 1) : IsUnitVec (spinor n) := by
  have h := congrArg Matrix.trace (proj_spinor hn)
  rw [proj_trace, trace_densityOf] at h
  exact_mod_cast h

/-! ## Mixtures -/

lemma densityOf_affine (a b : ℝ) (hab : a + b = 1) (u v : Fin 3 → ℝ) :
    densityOf (a • u + b • v) = a • densityOf u + b • densityOf v := by
  rw [densityOf_entries, densityOf_entries, densityOf_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> nlinarith [hab]

lemma bloch_affine (a b : ℝ) (ρ σ : M2) :
    bloch (a • ρ + b • σ) = a • bloch ρ + b • bloch σ := by
  rw [bloch_entries, bloch_entries, bloch_entries]
  funext i
  fin_cases i <;> simp <;> ring

/-- For every `r ∈ ℝ^3` there is `n` on the unit sphere (`sq3 n = 1`) with `r = s n`, where
`s = Real.sqrt (sq3 r)` is the length of `r`. -/
lemma exists_axis (r : Fin 3 → ℝ) :
    ∃ n : Fin 3 → ℝ, sq3 n = 1 ∧ r = Real.sqrt (sq3 r) • n := by
  by_cases h0 : sq3 r = 0
  · refine ⟨![0, 0, 1], by simp [sq3], ?_⟩
    have : r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 0 := by
      unfold sq3 at h0
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
    rw [h0]
    funext i
    fin_cases i <;> simp [this.1, this.2.1, this.2.2]
  · have hpos : 0 < sq3 r := lt_of_le_of_ne (by unfold sq3; positivity) (Ne.symm h0)
    set s := Real.sqrt (sq3 r)
    have hs : 0 < s := Real.sqrt_pos.2 hpos
    have hs2 : s ^ 2 = sq3 r := Real.sq_sqrt hpos.le
    refine ⟨s⁻¹ • r, ?_, ?_⟩
    · unfold sq3 at hs2 ⊢
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linarith
    · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

theorem densityOf_mixture {r : Fin 3 → ℝ} :
    ∃ n : Fin 3 → ℝ, sq3 n = 1 ∧
      densityOf r = ((1 + Real.sqrt (sq3 r)) / 2) • densityOf n
        + ((1 - Real.sqrt (sq3 r)) / 2) • densityOf (-n) := by
  obtain ⟨n, hn, hr⟩ := exists_axis r
  refine ⟨n, hn, ?_⟩
  rw [← densityOf_affine _ _ (by ring)]
  congr 1
  conv_lhs => rw [hr]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

lemma sq3_neg (n : Fin 3 → ℝ) : sq3 (-n) = sq3 n := by
  simp [sq3]

/-- For every `r` in the closed unit ball (`sq3 r ≤ 1`), `densityOf r = (1 + r . sigma) / 2`
is a two-level state (positive semidefinite, trace one). -/
theorem isDensity_densityOf {r : Fin 3 → ℝ} (hr : sq3 r ≤ 1) : IsDensity (densityOf r) := by
  obtain ⟨n, hn, hmix⟩ := densityOf_mixture (r := r)
  have hsq : Real.sqrt (sq3 r) ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hr
  have hs0 : 0 ≤ Real.sqrt (sq3 r) := Real.sqrt_nonneg _
  refine ⟨?_, trace_densityOf r⟩
  rw [hmix, ← proj_spinor hn, ← proj_spinor (by rw [sq3_neg]; exact hn)]
  refine (Matrix.PosSemidef.smul (Matrix.posSemidef_vecMulVec_self_star _) ?_).add
    (Matrix.PosSemidef.smul (Matrix.posSemidef_vecMulVec_self_star _) ?_) <;> linarith

/-! ## The closed ball -/

/-- **Density matrices fill the closed unit ball, one to one.** -/
noncomputable def densityEquivBall : {ρ : M2 // IsDensity ρ} ≃ {r : Fin 3 → ℝ // sq3 r ≤ 1} where
  toFun ρ := ⟨bloch ρ.1, sq3_bloch_le ρ.2⟩
  invFun r := ⟨densityOf r.1, isDensity_densityOf r.2⟩
  left_inv ρ := Subtype.ext (densityOf_bloch ρ.2.1.1 ρ.2.2)
  right_inv r := Subtype.ext (bloch_densityOf r.1)

/-! ## Pure states and the sphere -/

/-- A two-level state is pure iff its Bloch vector lies on the unit sphere. -/
theorem isPure_iff_sphere {ρ : M2} (hρ : IsDensity ρ) : IsPure ρ ↔ sq3 (bloch ρ) = 1 := by
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    rw [sq3_bloch_proj, hψ, one_pow]
  · intro h
    refine ⟨spinor (bloch ρ), isUnitVec_spinor h, ?_⟩
    rw [proj_spinor h, densityOf_bloch hρ.1.1 hρ.2]

/-- A two-level state is pure iff its purity `tr rho^2` is one. -/
theorem isPure_iff_purity {ρ : M2} (hρ : IsDensity ρ) : IsPure ρ ↔ (ρ * ρ).trace = 1 := by
  rw [isPure_iff_sphere hρ]
  conv_rhs => rw [← densityOf_bloch hρ.1.1 hρ.2, trace_sq_densityOf]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith

/-- A two-level state is mixed (not pure) iff its Bloch vector lies inside the sphere. -/
theorem mixed_iff_interior {ρ : M2} (hρ : IsDensity ρ) : ¬ IsPure ρ ↔ sq3 (bloch ρ) < 1 := by
  rw [isPure_iff_sphere hρ]
  have := sq3_bloch_le hρ
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h h'; linarith

/-- **Mixed states fill the interior of the sphere, one to one.** -/
noncomputable def mixedEquivInterior :
    {ρ : M2 // IsDensity ρ ∧ ¬ IsPure ρ} ≃ {r : Fin 3 → ℝ // sq3 r < 1} where
  toFun ρ := ⟨bloch ρ.1, (mixed_iff_interior ρ.2.1).1 ρ.2.2⟩
  invFun r := ⟨densityOf r.1, isDensity_densityOf r.2.le, by
    rw [mixed_iff_interior (isDensity_densityOf r.2.le), bloch_densityOf]; exact r.2⟩
  left_inv ρ := Subtype.ext (densityOf_bloch ρ.2.1.1.1 ρ.2.1.2)
  right_inv r := Subtype.ext (bloch_densityOf r.1)

/-- Pure states correspond one to one to the points of the sphere. -/
noncomputable def pureEquivSphere : {ρ : M2 // IsPure ρ} ≃ {r : Fin 3 → ℝ // sq3 r = 1} where
  toFun ρ := ⟨bloch ρ.1, by
    obtain ⟨ψ, hψ, h⟩ := ρ.2
    exact (isPure_iff_sphere (h ▸ isDensity_proj hψ)).1 ρ.2⟩
  invFun r := ⟨densityOf r.1, (isPure_iff_sphere (isDensity_densityOf r.2.le)).2 (by
    rw [bloch_densityOf]; exact r.2)⟩
  left_inv ρ := Subtype.ext (by
    obtain ⟨ψ, hψ, h⟩ := ρ.2
    have hd : IsDensity ρ.1 := h ▸ isDensity_proj hψ
    exact densityOf_bloch hd.1.1 hd.2)
  right_inv r := Subtype.ext (bloch_densityOf r.1)

/-! ## Pure states as rays: unit vectors up to a phase -/

/-- Unit vectors of `C^2`. -/
def UnitVec := {ψ : Fin 2 → ℂ // IsUnitVec ψ}

lemma proj_smul (c : ℂ) (ψ : Fin 2 → ℂ) : proj (c • ψ) = (normSq c : ℂ) • proj ψ := by
  ext i j
  simp only [proj_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, map_mul]
  rw [← Complex.mul_conj]
  ring

lemma normSq_eq_one_of_norm {c : ℂ} (hc : ‖c‖ = 1) : normSq c = 1 := by
  rw [← Complex.sq_norm, hc, one_pow]

/-- Two unit vectors define the same pure state iff they differ by a phase factor. -/
theorem proj_eq_proj_iff {ψ φ : Fin 2 → ℂ} (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ) :
    proj ψ = proj φ ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  constructor
  · intro h
    set c : ℂ := conj (ψ 0) * φ 0 + conj (ψ 1) * φ 1 with hc
    -- `proj psi` applied to `phi` is `c psi`; `proj phi` applied to `phi` is `phi`
    have hφφ : conj (φ 0) * φ 0 + conj (φ 1) * φ 1 = 1 := by
      rw [mul_comm (conj (φ 0)), mul_comm (conj (φ 1)), Complex.mul_conj, Complex.mul_conj]
      exact_mod_cast hφ
    have key : ∀ i, φ i = c * ψ i := by
      intro i
      have e1 := congrFun (congrFun h i) 0
      have e2 := congrFun (congrFun h i) 1
      rw [proj_apply, proj_apply] at e1 e2
      calc φ i = φ i * (conj (φ 0) * φ 0 + conj (φ 1) * φ 1) := by rw [hφφ, mul_one]
        _ = (φ i * conj (φ 0)) * φ 0 + (φ i * conj (φ 1)) * φ 1 := by ring
        _ = (ψ i * conj (ψ 0)) * φ 0 + (ψ i * conj (ψ 1)) * φ 1 := by rw [e1, e2]
        _ = c * ψ i := by rw [hc]; ring
    have hnorm : normSq c = 1 := by
      have : normSq (φ 0) + normSq (φ 1) = normSq c * (normSq (ψ 0) + normSq (ψ 1)) := by
        rw [key 0, key 1, map_mul, map_mul]; ring
      rw [hφ, hψ, mul_one] at this
      exact this.symm
    refine ⟨c, ?_, funext fun i => by rw [key i]; rfl⟩
    have h2 : ‖c‖ ^ 2 = 1 := by rw [Complex.sq_norm, hnorm]
    have h0 : 0 ≤ ‖c‖ := norm_nonneg c
    nlinarith
  · rintro ⟨c, hc, rfl⟩
    rw [proj_smul, normSq_eq_one_of_norm hc]
    simp

/-- Equal up to a phase. -/
def raySetoid : Setoid UnitVec where
  r ψ φ := ∃ c : ℂ, ‖c‖ = 1 ∧ φ.1 = c • ψ.1
  iseqv := by
    refine ⟨fun ψ => ⟨1, by simp, by simp⟩, ?_, ?_⟩
    · rintro ψ φ ⟨c, hc, h⟩
      refine ⟨conj c, by rw [Complex.norm_conj, hc], ?_⟩
      rw [h, smul_smul, ← Complex.normSq_eq_conj_mul_self, normSq_eq_one_of_norm hc]
      simp
    · rintro ψ φ χ ⟨c, hc, h⟩ ⟨d, hd, h'⟩
      refine ⟨d * c, by rw [norm_mul, hc, hd, one_mul], ?_⟩
      rw [h', h, smul_smul]

/-- Pure two-level states: unit vectors up to a phase. -/
def PureRay := Quotient raySetoid

lemma sq3_bloch_unit {ψ : Fin 2 → ℂ} (hψ : IsUnitVec ψ) : sq3 (bloch (proj ψ)) = 1 := by
  rw [sq3_bloch_proj, hψ, one_pow]

/-- The Bloch point of a pure state given as a ray. -/
noncomputable def rayPoint : PureRay → {r : Fin 3 → ℝ // sq3 r = 1} :=
  Quotient.lift (fun ψ : UnitVec => ⟨bloch (proj ψ.1), sq3_bloch_unit ψ.2⟩) (by
    rintro ψ φ hψφ
    have : proj ψ.1 = proj φ.1 := (proj_eq_proj_iff ψ.2 φ.2).2 hψφ
    exact Subtype.ext (by simp [this]))

theorem rayPoint_injective : Function.Injective rayPoint := by
  intro a b hab
  induction a using Quotient.ind
  induction b using Quotient.ind
  rename_i ψ φ
  apply Quotient.sound
  have h : bloch (proj ψ.1) = bloch (proj φ.1) := congrArg Subtype.val hab
  have hp : proj ψ.1 = proj φ.1 := by
    have h1 := densityOf_bloch (isDensity_proj ψ.2).1.1 (isDensity_proj ψ.2).2
    have h2 := densityOf_bloch (isDensity_proj φ.2).1.1 (isDensity_proj φ.2).2
    rw [← h1, ← h2, h]
  exact (proj_eq_proj_iff ψ.2 φ.2).1 hp

theorem rayPoint_surjective : Function.Surjective rayPoint := by
  rintro ⟨n, hn⟩
  refine ⟨Quotient.mk raySetoid ⟨spinor n, isUnitVec_spinor hn⟩, ?_⟩
  apply Subtype.ext
  show bloch (proj (spinor n)) = n
  rw [proj_spinor hn, bloch_densityOf]

/-- **The one-to-one map between pure two-level states and the points of the sphere.** -/
noncomputable def rayEquivSphere : PureRay ≃ {r : Fin 3 → ℝ // sq3 r = 1} :=
  Equiv.ofBijective rayPoint ⟨rayPoint_injective, rayPoint_surjective⟩

/-! ## Mixed states are mixtures of pure states -/

/-- Every two-level state is a convex mixture of two pure states; when it is mixed, both
weights are positive and the two pure states are distinct. -/
theorem exists_pure_decomposition {ρ : M2} (hρ : IsDensity ρ) :
    ∃ (a b : ℝ) (ψ φ : Fin 2 → ℂ), 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ IsUnitVec ψ ∧ IsUnitVec φ ∧
      ρ = a • proj ψ + b • proj φ ∧ (¬ IsPure ρ → 0 < a ∧ 0 < b ∧ proj ψ ≠ proj φ) := by
  set r := bloch ρ
  have hle := sq3_bloch_le hρ
  obtain ⟨n, hn, hmix⟩ := densityOf_mixture (r := r)
  have hn' : sq3 (-n) = 1 := by rw [sq3_neg]; exact hn
  have hsq : Real.sqrt (sq3 r) ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hle
  have hs0 : 0 ≤ Real.sqrt (sq3 r) := Real.sqrt_nonneg _
  refine ⟨(1 + Real.sqrt (sq3 r)) / 2, (1 - Real.sqrt (sq3 r)) / 2, spinor n, spinor (-n),
    by linarith, by linarith, by ring, isUnitVec_spinor hn, isUnitVec_spinor hn', ?_, ?_⟩
  · rw [proj_spinor hn, proj_spinor hn', ← hmix, densityOf_bloch hρ.1.1 hρ.2]
  · intro hmixed
    have hlt := (mixed_iff_interior hρ).1 hmixed
    have hsq' : Real.sqrt (sq3 r) < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by unfold sq3; positivity) hlt
    refine ⟨by linarith, by linarith, ?_⟩
    rw [proj_spinor hn, proj_spinor hn']
    intro heq
    have := congrArg bloch heq
    rw [bloch_densityOf, bloch_densityOf] at this
    have h2 : n = 0 := by
      funext i
      have := congrFun this i
      simp at this
      simp; linarith
    rw [h2] at hn
    simp [sq3] at hn

/-- The Bloch vector of a finite mixture is the mixture of the Bloch vectors. -/
theorem bloch_mixture {ι : Type*} (s : Finset ι) (p : ι → ℝ) (ρ : ι → M2) :
    bloch (∑ i ∈ s, p i • ρ i) = ∑ i ∈ s, p i • bloch (ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [bloch_entries]
    funext i; fin_cases i <;> simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := bloch_affine (p a) 1 (ρ a) (∑ i ∈ s, p i • ρ i)
    rw [one_smul, one_smul] at this
    rw [this, ih]

/-- For a finset `s`, weights `p i ≥ 0` (`i ∈ s`) with `∑_{i ∈ s} p i = 1` and unit vectors
`ψ i` (`i ∈ s`), the mixture `∑_{i ∈ s} p i proj (ψ i)` is a two-level state (positive
semidefinite, trace one). -/
theorem mixture_isDensity {ι : Type*} (s : Finset ι) (p : ι → ℝ) (ψ : ι → Fin 2 → ℂ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) (hψ : ∀ i ∈ s, IsUnitVec (ψ i)) :
    IsDensity (∑ i ∈ s, p i • proj (ψ i)) := by
  classical
  constructor
  · have : ∀ t ⊆ s, (∑ i ∈ t, p i • proj (ψ i)).PosSemidef := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simpa using Matrix.PosSemidef.zero
      | insert a t ha ih =>
        intro hts
        rw [Finset.sum_insert ha]
        have has : a ∈ s := hts (Finset.mem_insert_self a t)
        exact ((isDensity_proj (hψ a has)).1.smul (hp a has)).add
          (ih (fun x hx => hts (Finset.mem_insert_of_mem hx)))
    exact this s (subset_refl s)
  · rw [Matrix.trace_sum]
    have : ∀ i ∈ s, (p i • proj (ψ i)).trace = (p i : ℂ) := by
      intro i hi
      rw [Matrix.trace_smul, (isDensity_proj (hψ i hi)).2]
      simp
    rw [Finset.sum_congr rfl this]
    exact_mod_cast hsum

/-- For unit vectors `ψ`, `φ` with `proj ψ ≠ proj φ` and reals `a`, `b` with `0 < a`,
`0 < b`, `a + b = 1`, the Bloch vector of `a proj ψ + b proj φ` lies strictly inside the unit
sphere: `sq3 (bloch (a proj ψ + b proj φ)) < 1`. -/
theorem mixture_two_interior {ψ φ : Fin 2 → ℂ} (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ)
    (hne : proj ψ ≠ proj φ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    sq3 (bloch (a • proj ψ + b • proj φ)) < 1 := by
  rw [bloch_affine]
  set u := bloch (proj ψ)
  set v := bloch (proj φ)
  have hu : sq3 u = 1 := sq3_bloch_unit hψ
  have hv : sq3 v = 1 := sq3_bloch_unit hφ
  have huv : u ≠ v := by
    intro h
    apply hne
    rw [← densityOf_bloch (isDensity_proj hψ).1.1 (isDensity_proj hψ).2,
      ← densityOf_bloch (isDensity_proj hφ).1.1 (isDensity_proj hφ).2]
    exact congrArg densityOf h
  have hd : 0 < (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
    by_contra hcon
    push_neg at hcon
    apply huv
    funext i
    fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]
  unfold sq3 at hu hv ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_pos ha hb]

/-! ## A check of the conventions on the basis states -/

example : bloch (proj ![1, 0]) = ![0, 0, 1] := by
  rw [bloch_proj]; funext i; fin_cases i <;> simp

example : bloch (proj ![0, 1]) = ![0, 0, -1] := by
  rw [bloch_proj]; funext i; fin_cases i <;> simp

end W22Q0053

end Part_P1_Bloch

section Part_P1b_BlochExt

/-!
# Q-0053, continued: purity, eigenvalues, overlaps and the rotation action of SU(2)

Results.
* `trace_sq_eq_of_isDensity`: the purity `tr rho^2` of every two-level state is `(1 + |r|^2) / 2`
  with `r` its Bloch vector.
* `det_densityOf_sub_smul`, `densityOf_eigen_plus`, `densityOf_eigen_minus`, `densityOf_eigen_iff`:
  the eigenvalues of `densityOf r` are exactly `(1 plus or minus |r|) / 2`;
  `eigenvalues_mem_Icc`, `isPure_iff_eigenvalues`: for a state both lie in `[0, 1]`, and the state
  is pure iff its eigenvalues are `1` and `0`; `densityOf_spectral`: the spectral decomposition of `densityOf r` for `r ≠ 0`.
* `normSq_overlap`, `overlap_eq_zero_iff`: the transition probability `|<psi|phi>|^2` equals
  `(1 + b . c) / 2`, and orthogonal unit vectors are exactly the antipodal Bloch points.
* `mem_SU2_iff`, `rot`, `bloch_conj`, `rot_mem_SO3`, `rot_mul`, `rotHom`, `rot_eq_one_iff`,
  `rot_eq_rot_iff`: conjugation by `SU(2)` acts on Bloch vectors by rotations, giving a group
  homomorphism `SU(2) -> SO(3)` whose kernel is `{1, -1}`; `rot_surjective`,
  `rotHom_surjective`: it is onto.
* `bloch_ext_summary`: the conjunction of the main statements.
-/


open Matrix Complex
open scoped ComplexOrder ComplexConjugate

namespace W22Q0053

/-! ## Purity -/

/-- For every two-level state `rho` (a positive semidefinite `2 x 2` complex matrix of trace one),
the purity `tr (rho rho)` equals `(1 + |r|^2) / 2`, where `r` is the Bloch vector of `rho` and
`|r|^2 = sq3 r`. -/
theorem trace_sq_eq_of_isDensity {ρ : M2} (hρ : IsDensity ρ) :
    (ρ * ρ).trace = (((1 + sq3 (bloch ρ)) / 2 : ℝ) : ℂ) := by
  have h := trace_sq_densityOf (bloch ρ)
  rwa [densityOf_bloch hρ.1.1 hρ.2] at h

/-! ## Eigenvalues -/

/-- `sq3 r` is nonnegative. -/
lemma sq3_nonneg (r : Fin 3 → ℝ) : 0 ≤ sq3 r := by
  unfold sq3; positivity

/-- The square of `Real.sqrt (sq3 r)` is `sq3 r`. -/
lemma sqrt_sq3_sq (r : Fin 3 → ℝ) : Real.sqrt (sq3 r) ^ 2 = sq3 r :=
  Real.sq_sqrt (sq3_nonneg r)

/-- For every `r` in `R^3` and every complex `lam`, the characteristic determinant of
`densityOf r` factors as `det (densityOf r - lam 1) = (lam - (1 + s) / 2) (lam - (1 - s) / 2)`,
where `s = Real.sqrt (sq3 r)` is the length of `r`. -/
theorem det_densityOf_sub_smul (r : Fin 3 → ℝ) (lam : ℂ) :
    (densityOf r - lam • (1 : M2)).det =
      (lam - (((1 + Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ)) *
        (lam - (((1 - Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ)) := by
  have hs : ((Real.sqrt (sq3 r) : ℝ) : ℂ) ^ 2 =
      ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2) := by
    rw [← Complex.ofReal_pow, sqrt_sq3_sq]; unfold sq3; push_cast; ring
  rw [densityOf_entries, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, smul_eq_mul, mul_one]
  rw [Matrix.one_apply_ne (by decide), Matrix.one_apply_ne (by decide)]
  push_cast
  linear_combination (1 / 4 : ℂ) * hs + ((r 1 : ℂ) ^ 2 / 4) * Complex.I_sq

/-- For every real `t` and every `n` in `R^3`,
`densityOf (t n) = ((1 - t) / 2) 1 + t densityOf n`. -/
lemma densityOf_smul (t : ℝ) (n : Fin 3 → ℝ) :
    densityOf (t • n) = (((1 - t) / 2 : ℝ) : ℂ) • (1 : M2) + (t : ℂ) • densityOf n := by
  rw [densityOf_entries, densityOf_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring

/-- A unit vector of `C^2` is not the zero vector. -/
lemma ne_zero_of_isUnitVec {ψ : Fin 2 → ℂ} (hψ : IsUnitVec ψ) : ψ ≠ 0 := by
  rintro rfl
  simp [IsUnitVec] at hψ

/-- For a unit vector `psi` of `C^2`, the projector `psi psi^dagger` maps `psi` to itself. -/
lemma proj_mulVec_self {ψ : Fin 2 → ℂ} (hψ : IsUnitVec ψ) : proj ψ *ᵥ ψ = ψ := by
  have h : ψ 0 * conj (ψ 0) + ψ 1 * conj (ψ 1) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast hψ
  funext i
  simp only [Matrix.mulVec, dotProduct, proj_apply, Fin.sum_univ_two]
  linear_combination (ψ i) * h

/-- For every real `t` and every `n` on the unit sphere (`sq3 n = 1`), the spinor of `n`
satisfies `densityOf (t n) *ᵥ spinor n = ((1 + t) / 2) • spinor n`. -/
lemma densityOf_smul_mulVec_spinor (t : ℝ) {n : Fin 3 → ℝ} (hn : sq3 n = 1) :
    densityOf (t • n) *ᵥ spinor n = (((1 + t) / 2 : ℝ) : ℂ) • spinor n := by
  rw [densityOf_smul, ← proj_spinor hn, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, proj_mulVec_self (isUnitVec_spinor hn),
    ← add_smul]
  congr 1
  push_cast; ring

/-- For every `r` in `R^3`, with `s = Real.sqrt (sq3 r)` the length of `r`, the matrix
`densityOf r` has a nonzero eigenvector with eigenvalue `(1 + s) / 2`. -/
theorem densityOf_eigen_plus (r : Fin 3 → ℝ) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      densityOf r *ᵥ v = (((1 + Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) • v := by
  obtain ⟨n, hn, hr⟩ := exists_axis r
  refine ⟨spinor n, ne_zero_of_isUnitVec (isUnitVec_spinor hn), ?_⟩
  have h := densityOf_smul_mulVec_spinor (Real.sqrt (sq3 r)) hn
  rwa [← hr] at h

/-- For every `r` in `R^3`, with `s = Real.sqrt (sq3 r)` the length of `r`, the matrix
`densityOf r` has a nonzero eigenvector with eigenvalue `(1 - s) / 2`. -/
theorem densityOf_eigen_minus (r : Fin 3 → ℝ) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      densityOf r *ᵥ v = (((1 - Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) • v := by
  obtain ⟨n, hn, hr⟩ := exists_axis r
  have hn' : sq3 (-n) = 1 := by rw [sq3_neg]; exact hn
  refine ⟨spinor (-n), ne_zero_of_isUnitVec (isUnitVec_spinor hn'), ?_⟩
  have h := densityOf_smul_mulVec_spinor (-Real.sqrt (sq3 r)) hn'
  rw [neg_smul_neg, ← hr] at h
  rw [h, ← sub_eq_add_neg]

/-- For every `r` in `R^3` and every complex `lam`, with `s = Real.sqrt (sq3 r)` the length of
`r`: `densityOf r` has a nonzero eigenvector with eigenvalue `lam` iff `lam = (1 + s) / 2` or
`lam = (1 - s) / 2`. -/
theorem densityOf_eigen_iff (r : Fin 3 → ℝ) (lam : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ densityOf r *ᵥ v = lam • v) ↔
      (lam = (((1 + Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) ∨
        lam = (((1 - Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ)) := by
  constructor
  · rintro ⟨v, hv, hAv⟩
    have h0 : (densityOf r - lam • (1 : M2)) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, sub_self]
    have hdet := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, h0⟩
    rw [det_densityOf_sub_smul] at hdet
    rcases mul_eq_zero.1 hdet with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)
  · rintro (rfl | rfl)
    · exact densityOf_eigen_plus r
    · exact densityOf_eigen_minus r

/-! ## Overlaps of pure states -/

/-- For all vectors `psi`, `phi` of `C^2` (not necessarily of unit length), with `b` and `c` the
Bloch vectors of `psi psi^dagger` and `phi phi^dagger`, the squared modulus of the inner product
`<psi|phi> = conj (psi 0) phi 0 + conj (psi 1) phi 1` is
`(|psi|^2 |phi|^2 + b . c) / 2`. -/
lemma normSq_overlap_general (ψ φ : Fin 2 → ℂ) :
    Complex.normSq (star ψ ⬝ᵥ φ) =
      ((normSq (ψ 0) + normSq (ψ 1)) * (normSq (φ 0) + normSq (φ 1)) +
        (bloch (proj ψ) 0 * bloch (proj φ) 0 + bloch (proj ψ) 1 * bloch (proj φ) 1 +
          bloch (proj ψ) 2 * bloch (proj φ) 2)) / 2 := by
  rw [bloch_proj, bloch_proj]
  simp [dotProduct, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- For unit vectors `psi`, `phi` of `C^2`, with `b` and `c` the Bloch vectors of the pure states
`psi psi^dagger` and `phi phi^dagger`, the transition probability `|<psi|phi>|^2`, where
`<psi|phi> = star psi . phi = conj (psi 0) phi 0 + conj (psi 1) phi 1`, equals
`(1 + b . c) / 2`. -/
theorem normSq_overlap {ψ φ : Fin 2 → ℂ} (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ) :
    Complex.normSq (star ψ ⬝ᵥ φ) =
      (1 + (bloch (proj ψ) 0 * bloch (proj φ) 0 + bloch (proj ψ) 1 * bloch (proj φ) 1 +
        bloch (proj ψ) 2 * bloch (proj φ) 2)) / 2 := by
  rw [normSq_overlap_general, hψ, hφ, one_mul]

/-- For unit vectors `psi`, `phi` of `C^2`, the inner product `<psi|phi> = star psi . phi`
vanishes iff the Bloch vector of `phi phi^dagger` is the negative of the Bloch vector of
`psi psi^dagger` (orthogonal states are antipodal points of the sphere). -/
theorem overlap_eq_zero_iff {ψ φ : Fin 2 → ℂ} (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ) :
    star ψ ⬝ᵥ φ = 0 ↔ bloch (proj φ) = - bloch (proj ψ) := by
  have hb := sq3_bloch_unit hψ
  have hc := sq3_bloch_unit hφ
  have hov := normSq_overlap hψ hφ
  unfold sq3 at hb hc
  constructor
  · intro h
    rw [h, map_zero] at hov
    have hsum : (bloch (proj φ) 0 + bloch (proj ψ) 0) ^ 2 +
        (bloch (proj φ) 1 + bloch (proj ψ) 1) ^ 2 +
        (bloch (proj φ) 2 + bloch (proj ψ) 2) ^ 2 = 0 := by linarith
    have h0 := sq_nonneg (bloch (proj φ) 0 + bloch (proj ψ) 0)
    have h1 := sq_nonneg (bloch (proj φ) 1 + bloch (proj ψ) 1)
    have h2 := sq_nonneg (bloch (proj φ) 2 + bloch (proj ψ) 2)
    funext i
    simp only [Pi.neg_apply]
    fin_cases i
    · have : (bloch (proj φ) 0 + bloch (proj ψ) 0) ^ 2 = 0 := by linarith
      simp only [Fin.zero_eta, Fin.isValue]
      linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this]
    · have : (bloch (proj φ) 1 + bloch (proj ψ) 1) ^ 2 = 0 := by linarith
      simp only [Fin.mk_one, Fin.isValue]
      linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this]
    · have : (bloch (proj φ) 2 + bloch (proj ψ) 2) ^ 2 = 0 := by linarith
      simp only [Fin.reduceFinMk, Fin.isValue]
      linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this]
  · intro h
    rw [h] at hov
    simp only [Pi.neg_apply] at hov
    have : Complex.normSq (star ψ ⬝ᵥ φ) = 0 := by rw [hov]; linarith
    exact Complex.normSq_eq_zero.1 this

/-- For every `n` on the unit sphere (`sq3 n = 1`), the spinors of `n` and of `-n` are unit
vectors and are orthogonal: `star (spinor n) . spinor (-n) = 0`. -/
theorem spinor_orthonormal {n : Fin 3 → ℝ} (hn : sq3 n = 1) :
    IsUnitVec (spinor n) ∧ IsUnitVec (spinor (-n)) ∧ star (spinor n) ⬝ᵥ spinor (-n) = 0 := by
  have hn' : sq3 (-n) = 1 := by rw [sq3_neg]; exact hn
  refine ⟨isUnitVec_spinor hn, isUnitVec_spinor hn', ?_⟩
  rw [overlap_eq_zero_iff (isUnitVec_spinor hn) (isUnitVec_spinor hn'), proj_spinor hn,
    proj_spinor hn', bloch_densityOf, bloch_densityOf]

/-! ## Eigenvalues of a state -/

/-- For every two-level state `rho` (positive semidefinite, trace one), with
`s = Real.sqrt (sq3 (bloch rho))` the length of its Bloch vector, both eigenvalues
`(1 + s) / 2` and `(1 - s) / 2` lie in the closed interval `[0, 1]`. -/
theorem eigenvalues_mem_Icc {ρ : M2} (hρ : IsDensity ρ) :
    (1 + Real.sqrt (sq3 (bloch ρ))) / 2 ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - Real.sqrt (sq3 (bloch ρ))) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : Real.sqrt (sq3 (bloch ρ)) ≤ 1 := Real.sqrt_le_one.mpr (sq3_bloch_le hρ)
  have h0 : 0 ≤ Real.sqrt (sq3 (bloch ρ)) := Real.sqrt_nonneg _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- For every two-level state `rho` (positive semidefinite, trace one): `rho` has a nonzero
eigenvector with eigenvalue `lam` iff `lam = (1 + s) / 2` or `lam = (1 - s) / 2`, where
`s = Real.sqrt (sq3 (bloch rho))` is the length of its Bloch vector. -/
theorem eigen_iff_of_isDensity {ρ : M2} (hρ : IsDensity ρ) (lam : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ρ *ᵥ v = lam • v) ↔
      (lam = (((1 + Real.sqrt (sq3 (bloch ρ))) / 2 : ℝ) : ℂ) ∨
        lam = (((1 - Real.sqrt (sq3 (bloch ρ))) / 2 : ℝ) : ℂ)) := by
  have h := densityOf_eigen_iff (bloch ρ) lam
  rwa [densityOf_bloch hρ.1.1 hρ.2] at h

/-- For every two-level state `rho` (positive semidefinite, trace one): `rho` is pure iff its set
of eigenvalues `{lam | exists v nonzero with rho v = lam v}` is exactly `{1, 0}`. -/
theorem isPure_iff_eigenvalues {ρ : M2} (hρ : IsDensity ρ) :
    IsPure ρ ↔ {lam : ℂ | ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ρ *ᵥ v = lam • v} = {1, 0} := by
  rw [isPure_iff_sphere hρ]
  have hs0 : 0 ≤ Real.sqrt (sq3 (bloch ρ)) := Real.sqrt_nonneg _
  have hsq := sqrt_sq3_sq (bloch ρ)
  constructor
  · intro h
    have hs : Real.sqrt (sq3 (bloch ρ)) = 1 := by rw [h, Real.sqrt_one]
    ext lam
    rw [Set.mem_setOf_eq, eigen_iff_of_isDensity hρ, hs]
    norm_num
  · intro h
    have h0 : (0 : ℂ) ∈ {lam : ℂ | ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ρ *ᵥ v = lam • v} := by
      rw [h]; simp
    rw [Set.mem_setOf_eq, eigen_iff_of_isDensity hρ] at h0
    rcases h0 with h0 | h0
    · have := congrArg Complex.re h0
      simp only [Complex.zero_re, Complex.ofReal_re] at this
      linarith
    · have := congrArg Complex.re h0
      simp only [Complex.zero_re, Complex.ofReal_re] at this
      have hs : Real.sqrt (sq3 (bloch ρ)) = 1 := by linarith
      rw [← hsq, hs, one_pow]

/-- Spectral decomposition. For every nonzero `r` in `R^3`, with `s = Real.sqrt (sq3 r)` its
length and `n = s⁻¹ r` its direction,
`densityOf r = ((1 + s) / 2) proj (spinor n) + ((1 - s) / 2) proj (spinor (-n))`. -/
theorem densityOf_spectral {r : Fin 3 → ℝ} (hr : r ≠ 0) :
    densityOf r =
      (((1 + Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) • proj (spinor ((Real.sqrt (sq3 r))⁻¹ • r)) +
        (((1 - Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) •
          proj (spinor (-((Real.sqrt (sq3 r))⁻¹ • r))) := by
  have hpos : 0 < sq3 r := by
    rcases lt_or_eq_of_le (sq3_nonneg r) with h | h
    · exact h
    · exfalso
      apply hr
      unfold sq3 at h
      funext i
      fin_cases i <;> simp <;>
        nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
  have hs : 0 < Real.sqrt (sq3 r) := Real.sqrt_pos.2 hpos
  have hs2 := sqrt_sq3_sq r
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℝ, n = (Real.sqrt (sq3 r))⁻¹ • r := ⟨_, rfl⟩
  rw [← hn]
  have hn1 : sq3 n = 1 := by
    have h : sq3 n = (Real.sqrt (sq3 r))⁻¹ ^ 2 * sq3 r := by
      rw [hn]; unfold sq3; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h, inv_pow, hs2, inv_mul_cancel₀ hpos.ne']
  have hn2 : sq3 (-n) = 1 := by rw [sq3_neg]; exact hn1
  have hrn : ((1 + Real.sqrt (sq3 r)) / 2) • n + ((1 - Real.sqrt (sq3 r)) / 2) • (-n) = r := by
    rw [hn]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    field_simp
    ring
  rw [proj_spinor hn1, proj_spinor hn2, Complex.coe_smul, Complex.coe_smul,
    ← densityOf_affine _ _ (by ring), hrn]

/-! ## Unitary conjugation acts on Bloch vectors by `rot` -/

/-- The Pauli matrices indexed by `Fin 3`: `pauli 0 = σx`, `pauli 1 = σy`, `pauli 2 = σz`. -/
def pauli : Fin 3 → M2 := ![σx, σy, σz]

/-- The real `3 x 3` matrix of conjugation by `U`:
`rot U i j = (1 / 2) Re tr (pauli i * U * pauli j * U^dagger)`. -/
noncomputable def rot (U : M2) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (1 / 2 : ℝ) * ((pauli i * U * pauli j * Uᴴ).trace).re

/-- The entries of `rot U`, by definition. -/
lemma rot_apply (U : M2) (i j : Fin 3) :
    rot U i j = (1 / 2 : ℝ) * ((pauli i * U * pauli j * Uᴴ).trace).re := rfl

/-- The `i`-th component of the Bloch vector is `Re tr (rho * pauli i)`. -/
lemma bloch_apply (ρ : M2) (i : Fin 3) : bloch ρ i = (ρ * pauli i).trace.re := by
  fin_cases i <;> rfl

/-- Each Pauli matrix has trace zero. -/
lemma trace_pauli (i : Fin 3) : (pauli i).trace = 0 := by
  fin_cases i <;> simp [pauli, σx, σy, σz, Matrix.trace_fin_two]

/-- For every `r` in `R^3` and every `2 x 2` complex matrix `M`,
`tr (densityOf r * M) = (tr M + sum_j r_j tr (pauli j * M)) / 2`. -/
lemma trace_densityOf_mul (r : Fin 3 → ℝ) (M : M2) :
    (densityOf r * M).trace = (M.trace + ∑ j, (r j : ℂ) * (pauli j * M).trace) / 2 := by
  simp only [densityOf, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_add, Fin.sum_univ_three, smul_eq_mul]
  simp [pauli]
  ring

/-- For every `r` in `R^3`, the matrix `densityOf r` is Hermitian. -/
lemma isHermitian_densityOf (r : Fin 3 → ℝ) : (densityOf r).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [densityOf_entries]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

/-- For a unitary `U` (`U` in `Matrix.unitaryGroup`) and every `2 x 2` complex matrix `rho`,
`tr (U rho U^dagger) = tr rho`. -/
lemma trace_conj {U : M2} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ρ : M2) :
    (U * ρ * Uᴴ).trace = ρ.trace := by
  have h : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hU
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]

/-- For a unitary `U` (`U` in `Matrix.unitaryGroup`) and every `r` in `R^3`, the Bloch vector of
the conjugated matrix `U densityOf(r) U^dagger` is `rot U` applied to `r`. -/
theorem bloch_conj {U : M2} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (r : Fin 3 → ℝ) :
    bloch (U * densityOf r * Uᴴ) = rot U *ᵥ r := by
  have hUU : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 hU
  funext i
  rw [bloch_apply]
  have h1 : (U * densityOf r * Uᴴ * pauli i).trace =
      (densityOf r * (Uᴴ * pauli i * U)).trace := by
    rw [show U * densityOf r * Uᴴ * pauli i = U * (densityOf r * Uᴴ * pauli i) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : (Uᴴ * pauli i * U).trace = 0 := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one,
      trace_pauli]
  have h3 : ∀ j, (pauli j * (Uᴴ * pauli i * U)).trace = (pauli i * U * pauli j * Uᴴ).trace := by
    intro j
    rw [show pauli j * (Uᴴ * pauli i * U) = (pauli j * Uᴴ) * (pauli i * U) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, trace_densityOf_mul, h2]
  simp only [h3, Matrix.mulVec, dotProduct, rot_apply, Fin.sum_univ_three, zero_add]
  simp [Complex.mul_re]
  ring

/-- For a unitary `U` (`U` in `Matrix.unitaryGroup`) and a two-level state `rho` (positive
semidefinite, trace one), the conjugate `U rho U^dagger` is again a two-level state. -/
theorem isDensity_conj {U : M2} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) {ρ : M2}
    (hρ : IsDensity ρ) : IsDensity (U * ρ * Uᴴ) :=
  ⟨hρ.1.mul_mul_conjTranspose_same U, by rw [trace_conj hU, hρ.2]⟩

/-- For a unitary `U` (`U` in `Matrix.unitaryGroup`) and every `2 x 2` complex matrix `rho`,
`tr ((U rho U^dagger) (U rho U^dagger)) = tr (rho rho)`. -/
lemma trace_sq_conj {U : M2} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ρ : M2) :
    (U * ρ * Uᴴ * (U * ρ * Uᴴ)).trace = (ρ * ρ).trace := by
  have h : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hU
  rw [show U * ρ * Uᴴ * (U * ρ * Uᴴ) = U * (ρ * (Uᴴ * U) * ρ) * Uᴴ by
    simp only [Matrix.mul_assoc], h, Matrix.mul_one, trace_conj hU]

/-- For a unitary `U` (`U` in `Matrix.unitaryGroup`) and a two-level state `rho` (positive
semidefinite, trace one), the conjugate `U rho U^dagger` is pure iff `rho` is pure. -/
theorem isPure_conj_iff {U : M2} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) {ρ : M2}
    (hρ : IsDensity ρ) : IsPure (U * ρ * Uᴴ) ↔ IsPure ρ := by
  rw [isPure_iff_purity (isDensity_conj hU hρ), isPure_iff_purity hρ, trace_sq_conj hU]

/-- For every `2 x 2` complex matrix `U` and every vector `psi` of `C^2`,
`U (psi psi^dagger) U^dagger = (U psi) (U psi)^dagger`. -/
lemma conj_proj (U : M2) (ψ : Fin 2 → ℂ) : U * proj ψ * Uᴴ = proj (U *ᵥ ψ) := by
  ext i j
  simp only [Matrix.mul_apply, proj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, map_add, map_mul, RCLike.star_def]
  ring

/-- For a unitary `U` (`U` in `Matrix.unitaryGroup`) and every `r` in `R^3`, the conjugate
`U densityOf(r) U^dagger` equals `densityOf (rot U r)`. -/
lemma conj_densityOf {U : M2} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (r : Fin 3 → ℝ) :
    U * densityOf r * Uᴴ = densityOf (rot U *ᵥ r) := by
  rw [← bloch_conj hU, densityOf_bloch
    (Matrix.isHermitian_mul_mul_conjTranspose U (isHermitian_densityOf r))
    (by rw [trace_conj hU, trace_densityOf])]

/-- For unitary `U` and `V` (both in `Matrix.unitaryGroup`), `rot (U V) = rot U * rot V`. -/
theorem rot_mul {U V : M2} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) : rot (U * V) = rot U * rot V := by
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [← Matrix.mulVec_mulVec, ← bloch_conj (mul_mem hU hV), ← bloch_conj hU, ← conj_densityOf hV,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- `rot 1` is the identity matrix. -/
theorem rot_one : rot 1 = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [← bloch_conj (one_mem _), Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
    bloch_densityOf, Matrix.one_mulVec]

/-- For every `2 x 2` complex matrix `U`, `rot (-U) = rot U`. -/
theorem rot_neg (U : M2) : rot (-U) = rot U := by
  ext i j
  simp only [rot_apply, Matrix.conjTranspose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]

/-! ## SU(2) and the rotation group -/

/-- A `2 x 2` complex matrix `U` lies in `SU(2)` (`Matrix.specialUnitaryGroup`: unitary with
determinant one) iff `U = !![a, -conj b; b, conj a]` for some complex `a`, `b` with
`|a|^2 + |b|^2 = 1`. -/
theorem mem_SU2_iff (U : M2) :
    U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔
      ∃ a b : ℂ, normSq a + normSq b = 1 ∧ U = !![a, -conj b; b, conj a] := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rintro ⟨hu, hdet⟩
    have hsu : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hu
    have hadj : U * adjugate U = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
    have hstar : star U = adjugate U := by
      calc star U = star U * (U * adjugate U) := by rw [hadj, Matrix.mul_one]
        _ = (star U * U) * adjugate U := by rw [Matrix.mul_assoc]
        _ = adjugate U := by rw [hsu, Matrix.one_mul]
    have e00 := congrFun (congrFun hstar 0) 0
    have e01 := congrFun (congrFun hstar 0) 1
    rw [Matrix.adjugate_fin_two] at e00 e01
    simp at e00 e01
    refine ⟨U 0 0, U 1 0, ?_, ?_⟩
    · rw [Matrix.det_fin_two] at hdet
      have h : ((normSq (U 0 0) + normSq (U 1 0) : ℝ) : ℂ) = 1 := by
        push_cast
        rw [← Complex.mul_conj, ← Complex.mul_conj]
        linear_combination hdet + U 0 0 * e00 + U 1 0 * e01
      exact_mod_cast h
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [e00, e01]
  · rintro ⟨a, b, hab, rfl⟩
    have hc : a * conj a + b * conj b = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast hab
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hc
      · ring
      · ring
      · linear_combination hc
    · rw [Matrix.det_fin_two_of]
      linear_combination hc

/-- For all complex `a`, `b`, the conjugate transpose of `!![a, -conj b; b, conj a]` is
`!![conj a, conj b; -b, a]`. -/
lemma conjTranspose_su2 (a b : ℂ) :
    (!![a, -conj b; b, conj a] : M2)ᴴ = !![conj a, conj b; -b, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The entries of `rot U`, regrouped:
`rot U i j = (1 / 2) Re tr (pauli i * (U * pauli j * U^dagger))`. -/
lemma rot_apply' (U : M2) (i j : Fin 3) :
    rot U i j = (1 / 2 : ℝ) * ((pauli i * (U * pauli j * Uᴴ)).trace).re := by
  simp only [rot_apply, Matrix.mul_assoc]

/-- `pauli 0 = σx`. -/
lemma pauli_zero : pauli 0 = σx := rfl
/-- `pauli 1 = σy`. -/
lemma pauli_one : pauli 1 = σy := rfl
/-- `pauli 2 = σz`. -/
lemma pauli_two : pauli 2 = σz := rfl

/-- For all complex `a`, `b`, with `U = !![a, -conj b; b, conj a]`, the explicit entries of
`U σx U^dagger`. -/
lemma su2_conj_σx (a b : ℂ) :
    (!![a, -conj b; b, conj a] : M2) * σx * (!![a, -conj b; b, conj a] : M2)ᴴ =
      !![-(conj a * conj b) - a * b, a ^ 2 - conj b ^ 2;
        conj a ^ 2 - b ^ 2, conj a * conj b + a * b] := by
  rw [conjTranspose_su2, σx]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- For all complex `a`, `b`, with `U = !![a, -conj b; b, conj a]`, the explicit entries of
`U σy U^dagger`. -/
lemma su2_conj_σy (a b : ℂ) :
    (!![a, -conj b; b, conj a] : M2) * σy * (!![a, -conj b; b, conj a] : M2)ᴴ =
      !![-I * conj a * conj b + I * a * b, -I * (conj b ^ 2 + a ^ 2);
        I * (conj a ^ 2 + b ^ 2), I * conj a * conj b - I * a * b] := by
  rw [conjTranspose_su2, σy]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- For all complex `a`, `b`, with `U = !![a, -conj b; b, conj a]`, the explicit entries of
`U σz U^dagger`. -/
lemma su2_conj_σz (a b : ℂ) :
    (!![a, -conj b; b, conj a] : M2) * σz * (!![a, -conj b; b, conj a] : M2)ᴴ =
      !![a * conj a - b * conj b, 2 * a * conj b;
        2 * conj a * b, b * conj b - a * conj a] := by
  rw [conjTranspose_su2, σz]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- For every `2 x 2` complex matrix `W`, `tr (σx W) = W 1 0 + W 0 1`. -/
lemma trace_σx_mul (W : M2) : (σx * W).trace = W 1 0 + W 0 1 := by
  rw [Matrix.trace_fin_two]
  simp [σx, Matrix.mul_apply, Fin.sum_univ_two]

/-- For every `2 x 2` complex matrix `W`, `tr (σy W) = I W 0 1 - I W 1 0`. -/
lemma trace_σy_mul (W : M2) : (σy * W).trace = I * W 0 1 - I * W 1 0 := by
  rw [Matrix.trace_fin_two]
  simp [σy, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- For every `2 x 2` complex matrix `W`, `tr (σz W) = W 0 0 - W 1 1`. -/
lemma trace_σz_mul (W : M2) : (σz * W).trace = W 0 0 - W 1 1 := by
  rw [Matrix.trace_fin_two]
  simp [σz, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- For all complex `a`, `b`, the entry `(0, 0)` of `rot !![a, -conj b; b, conj a]`. -/
lemma rot_su2_00 (a b : ℂ) : rot !![a, -conj b; b, conj a] 0 0 =
    a.re ^ 2 - a.im ^ 2 - b.re ^ 2 + b.im ^ 2 := by
  rw [rot_apply', pauli_zero, su2_conj_σx, trace_σx_mul]
  simp [Complex.mul_re, sq]
  ring

/-- For all complex `a`, `b`, the entry `(0, 1)` of `rot !![a, -conj b; b, conj a]`. -/
lemma rot_su2_01 (a b : ℂ) : rot !![a, -conj b; b, conj a] 0 1 =
    2 * (a.re * a.im - b.re * b.im) := by
  rw [rot_apply', pauli_zero, pauli_one, su2_conj_σy, trace_σx_mul]
  simp [Complex.mul_re, Complex.mul_im, sq]
  ring

/-- For all complex `a`, `b`, the entry `(0, 2)` of `rot !![a, -conj b; b, conj a]`. -/
lemma rot_su2_02 (a b : ℂ) : rot !![a, -conj b; b, conj a] 0 2 =
    2 * (a.re * b.re + a.im * b.im) := by
  rw [rot_apply', pauli_zero, pauli_two, su2_conj_σz, trace_σx_mul]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- For all complex `a`, `b`, the entry `(1, 0)` of `rot !![a, -conj b; b, conj a]`. -/
lemma rot_su2_10 (a b : ℂ) : rot !![a, -conj b; b, conj a] 1 0 =
    -2 * (a.re * a.im + b.re * b.im) := by
  rw [rot_apply', pauli_one, pauli_zero, su2_conj_σx, trace_σy_mul]
  simp [Complex.mul_re, Complex.mul_im, sq]
  ring

/-- For all complex `a`, `b`, the entry `(1, 1)` of `rot !![a, -conj b; b, conj a]`. -/
lemma rot_su2_11 (a b : ℂ) : rot !![a, -conj b; b, conj a] 1 1 =
    a.re ^ 2 - a.im ^ 2 + b.re ^ 2 - b.im ^ 2 := by
  rw [rot_apply', pauli_one, su2_conj_σy, trace_σy_mul]
  simp [Complex.mul_re, Complex.mul_im, sq]
  ring

/-- For all complex `a`, `b`, the entry `(1, 2)` of `rot !![a, -conj b; b, conj a]`. -/
lemma rot_su2_12 (a b : ℂ) : rot !![a, -conj b; b, conj a] 1 2 =
    2 * (a.re * b.im - a.im * b.re) := by
  rw [rot_apply', pauli_one, pauli_two, su2_conj_σz, trace_σy_mul]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- For all complex `a`, `b`, the entry `(2, 0)` of `rot !![a, -conj b; b, conj a]`. -/
lemma rot_su2_20 (a b : ℂ) : rot !![a, -conj b; b, conj a] 2 0 =
    2 * (a.im * b.im - a.re * b.re) := by
  rw [rot_apply', pauli_two, pauli_zero, su2_conj_σx, trace_σz_mul]
  simp [Complex.mul_re]
  ring

/-- For all complex `a`, `b`, the entry `(2, 1)` of `rot !![a, -conj b; b, conj a]`. -/
lemma rot_su2_21 (a b : ℂ) : rot !![a, -conj b; b, conj a] 2 1 =
    -2 * (a.re * b.im + a.im * b.re) := by
  rw [rot_apply', pauli_two, pauli_one, su2_conj_σy, trace_σz_mul]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- For all complex `a`, `b`, the entry `(2, 2)` of `rot !![a, -conj b; b, conj a]`. -/
lemma rot_su2_22 (a b : ℂ) : rot !![a, -conj b; b, conj a] 2 2 =
    a.re ^ 2 + a.im ^ 2 - b.re ^ 2 - b.im ^ 2 := by
  rw [rot_apply', pauli_two, su2_conj_σz, trace_σz_mul]
  simp [Complex.mul_re]
  ring

/-- For all complex `a`, `b`, the matrix `rot !![a, -conj b; b, conj a]` written out as real
polynomials in the real and imaginary parts of `a` and `b`. -/
lemma rot_su2 (a b : ℂ) :
    rot !![a, -conj b; b, conj a] =
      !![a.re ^ 2 - a.im ^ 2 - b.re ^ 2 + b.im ^ 2, 2 * (a.re * a.im - b.re * b.im),
          2 * (a.re * b.re + a.im * b.im);
        -2 * (a.re * a.im + b.re * b.im), a.re ^ 2 - a.im ^ 2 + b.re ^ 2 - b.im ^ 2,
          2 * (a.re * b.im - a.im * b.re);
        2 * (a.im * b.im - a.re * b.re), -2 * (a.re * b.im + a.im * b.re),
          a.re ^ 2 + a.im ^ 2 - b.re ^ 2 - b.im ^ 2] := by
  rw [Matrix.eta_fin_three (rot _), rot_su2_00, rot_su2_01, rot_su2_02, rot_su2_10, rot_su2_11,
    rot_su2_12, rot_su2_20, rot_su2_21, rot_su2_22]

/-- For complex `a`, `b` with `|a|^2 + |b|^2 = 1`, the real form
`(Re a)^2 + (Im a)^2 + (Re b)^2 + (Im b)^2 = 1`. -/
lemma normSq_sum_eq {a b : ℂ} (hab : normSq a + normSq b = 1) :
    a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 := by
  rw [Complex.normSq_apply, Complex.normSq_apply] at hab
  linear_combination hab

/-- For `U` in `SU(2)` (`Matrix.specialUnitaryGroup (Fin 2) ℂ`: unitary with determinant one),
the real matrix `rot U` is orthogonal: `(rot U)^T * rot U = 1`. -/
theorem rot_transpose_mul_self {U : M2} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (rot U)ᵀ * rot U = 1 := by
  obtain ⟨a, b, hab, rfl⟩ := (mem_SU2_iff U).1 hU
  have hN := normSq_sum_eq hab
  rw [rot_su2]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;>
    first
    | ring1
    | linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 + 1) * hN

/-- For `U` in `SU(2)` (`Matrix.specialUnitaryGroup (Fin 2) ℂ`: unitary with determinant one),
`det (rot U) = 1`. -/
theorem det_rot {U : M2} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (rot U).det = 1 := by
  obtain ⟨a, b, hab, rfl⟩ := (mem_SU2_iff U).1 hU
  have hN := normSq_sum_eq hab
  rw [rot_su2, Matrix.det_fin_three]
  simp
  linear_combination ((a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) ^ 2 +
    (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) + 1) * hN

/-- For `U` in `SU(2)` (`Matrix.specialUnitaryGroup (Fin 2) ℂ`: unitary with determinant one),
`rot U` lies in `SO(3)` (`Matrix.specialOrthogonalGroup (Fin 3) ℝ`). -/
theorem rot_mem_SO3 {U : M2} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rot U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  exact ⟨rot_transpose_mul_self hU, det_rot hU⟩

/-- Kernel. For `U` in `SU(2)` (`Matrix.specialUnitaryGroup (Fin 2) ℂ`: unitary with determinant
one), `rot U` is the identity iff `U = 1` or `U = -1`. -/
theorem rot_eq_one_iff {U : M2} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rot U = 1 ↔ U = 1 ∨ U = -1 := by
  constructor
  · intro h
    obtain ⟨a, b, hab, rfl⟩ := (mem_SU2_iff U).1 hU
    have hN := normSq_sum_eq hab
    rw [rot_su2] at h
    have h00 := congrFun (congrFun h 0) 0
    have h22 := congrFun (congrFun h 2) 2
    simp at h00 h22
    have hb1 : b.re = 0 := by nlinarith [sq_nonneg b.re, sq_nonneg b.im]
    have hb2 : b.im = 0 := by nlinarith [sq_nonneg b.re, sq_nonneg b.im]
    have ha2 : a.im = 0 := by nlinarith [sq_nonneg a.im, sq_nonneg b.im]
    have ha1 : (a.re - 1) * (a.re + 1) = 0 := by nlinarith
    have hb : b = 0 := Complex.ext hb1 hb2
    subst hb
    rcases mul_eq_zero.1 ha1 with h1 | h1
    · left
      have ha : a = 1 := Complex.ext (by simp; linarith) (by simp [ha2])
      subst ha
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · right
      have ha : a = -1 := Complex.ext (by simp; linarith) (by simp [ha2])
      subst ha
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · rintro (rfl | rfl)
    · exact rot_one
    · rw [rot_neg, rot_one]

/-- For `U` and `V` in `SU(2)` (`Matrix.specialUnitaryGroup (Fin 2) ℂ`: unitary with determinant
one), `rot U = rot V` iff `U = V` or `U = -V`. -/
theorem rot_eq_rot_iff {U V : M2} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hV : V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : rot U = rot V ↔ U = V ∨ U = -V := by
  constructor
  · intro h
    have hVs : star V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      (star (⟨V, hV⟩ : Matrix.specialUnitaryGroup (Fin 2) ℂ)).2
    have hU1 := (Matrix.mem_specialUnitaryGroup_iff.1 hU).1
    have hV1 := (Matrix.mem_specialUnitaryGroup_iff.1 hV).1
    have hVs1 := (Matrix.mem_specialUnitaryGroup_iff.1 hVs).1
    have hW : U * star V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := mul_mem hU hVs
    have hrot : rot (U * star V) = 1 := by
      rw [rot_mul hU1 hVs1, h, ← rot_mul hV1 hVs1, Matrix.mem_unitaryGroup_iff.1 hV1, rot_one]
    have key : U = (U * star V) * V := by
      rw [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.1 hV1, Matrix.mul_one]
    rcases (rot_eq_one_iff hW).1 hrot with h1 | h1
    · left; rw [key, h1, Matrix.one_mul]
    · right; rw [key, h1, neg_one_mul]
  · rintro (rfl | rfl)
    · rfl
    · exact rot_neg V

/-- The group homomorphism `SU(2) -> SO(3)`, `U |-> rot U`. -/
noncomputable def rotHom :
    Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun U := ⟨rot U.1, rot_mem_SO3 U.2⟩
  map_one' := Subtype.ext rot_one
  map_mul' U V := Subtype.ext (rot_mul (Matrix.mem_specialUnitaryGroup_iff.1 U.2).1
    (Matrix.mem_specialUnitaryGroup_iff.1 V.2).1)

/-- For every `U` in `SU(2)`, the matrix of `rotHom U` is `rot U`. -/
theorem rotHom_apply (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ((rotHom U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = rot U.1 :=
  rfl

/-- For every `U` in `SU(2)`, `rotHom U` is the identity of `SO(3)` iff the matrix `U` is `1` or
`-1`. -/
theorem rotHom_eq_one_iff (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rotHom U = 1 ↔ (U : M2) = 1 ∨ (U : M2) = -1 := by
  rw [← rot_eq_one_iff U.2, ← rotHom_apply]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact Subtype.ext h

/-! ## Surjectivity onto SO(3) -/

/-- For all complex `a`, `b`, the third column of `rot !![a, -conj b; b, conj a]` (its image of
the unit vector `(0, 0, 1)`) is the Bloch vector of `proj ![a, b]`. -/
lemma rot_su2_mulVec_ez (a b : ℂ) :
    rot !![a, -conj b; b, conj a] *ᵥ ![0, 0, 1] = bloch (proj ![a, b]) := by
  rw [rot_su2, bloch_proj]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.mul_re,
    Complex.mul_im, Complex.normSq_apply] <;> ring

/-- For every `n` on the unit sphere (`sq3 n = 1`) there is `U` in `SU(2)` whose rotation `rot U`
maps `(0, 0, 1)` to `n`. -/
lemma exists_SU2_mulVec_ez {n : Fin 3 → ℝ} (hn : sq3 n = 1) :
    ∃ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, rot U *ᵥ ![0, 0, 1] = n := by
  have hψ := isUnitVec_spinor hn
  refine ⟨!![spinor n 0, -conj (spinor n 1); spinor n 1, conj (spinor n 0)],
    (mem_SU2_iff _).2 ⟨spinor n 0, spinor n 1, hψ, rfl⟩, ?_⟩
  have h : (![spinor n 0, spinor n 1] : Fin 2 → ℂ) = spinor n := by
    funext i; fin_cases i <;> rfl
  rw [rot_su2_mulVec_ez, h, proj_spinor hn, bloch_densityOf]

/-- A matrix `R` in `SO(3)` (`Matrix.specialOrthogonalGroup (Fin 3) ℝ`) that fixes `(0, 0, 1)` is a
rotation about the third axis: `R = !![c, -s, 0; s, c, 0; 0, 0, 1]` for some real `c`, `s` with
`c^2 + s^2 = 1`. -/
lemma SO3_fix_ez {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hfix : R *ᵥ ![0, 0, 1] = ![0, 0, 1]) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ R = !![c, -s, 0; s, c, 0; 0, 0, 1] := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hR
  obtain ⟨hO, hdet⟩ := hR
  have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hO
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hO
  have f0 := congrFun hfix 0
  have f1 := congrFun hfix 1
  have f2 := congrFun hfix 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at f0 f1 f2
  have r22 := congrFun (congrFun hRRt 2) 2
  have c00 := congrFun (congrFun hRtR 0) 0
  have c11 := congrFun (congrFun hRtR 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, f2] at r22 c00 c11
  have h20 : R 2 0 = 0 := by nlinarith [sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
  have h21 : R 2 1 = 0 := by nlinarith [sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
  rw [Matrix.det_fin_three, f0, f1, f2, h20, h21] at hdet
  rw [h20] at c00
  rw [h21] at c11
  have hsq : (R 0 0 - R 1 1) ^ 2 + (R 0 1 + R 1 0) ^ 2 = 0 := by nlinarith
  have e1 : R 1 1 = R 0 0 := by nlinarith [sq_nonneg (R 0 0 - R 1 1), sq_nonneg (R 0 1 + R 1 0)]
  have e2 : R 0 1 = -R 1 0 := by nlinarith [sq_nonneg (R 0 0 - R 1 1), sq_nonneg (R 0 1 + R 1 0)]
  refine ⟨R 0 0, R 1 0, by nlinarith, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e1, e2, f0, f1, f2, h20, h21]

/-- For real `c`, `s` with `c^2 + s^2 = 1` there is `U` in `SU(2)` with
`rot U = !![c, -s, 0; s, c, 0; 0, 0, 1]`. -/
lemma exists_SU2_rot_ez (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, rot U = !![c, -s, 0; s, c, 0; 0, 0, 1] := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((c : ℂ) - s * I) two_pos
  have hre := congrArg Complex.re hα
  have him := congrArg Complex.im hα
  simp [sq, Complex.mul_re, Complex.mul_im] at hre him
  have hN : α.re ^ 2 + α.im ^ 2 = 1 := by
    have h4 : (α.re ^ 2 + α.im ^ 2) ^ 2 = 1 := by
      linear_combination (α.re * α.re - α.im * α.im + c) * hre +
        (α.re * α.im + α.im * α.re - s) * him + hcs
    have hx : 0 ≤ α.re ^ 2 + α.im ^ 2 := by positivity
    nlinarith
  refine ⟨!![α, -conj 0; 0, conj α], (mem_SU2_iff _).2 ⟨α, 0, ?_, rfl⟩, ?_⟩
  · rw [Complex.normSq_apply]; simp; nlinarith
  · rw [rot_su2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> nlinarith

/-- Surjectivity. Every matrix `R` in `SO(3)` (`Matrix.specialOrthogonalGroup (Fin 3) ℝ`) is
`rot U` for some `U` in `SU(2)` (`Matrix.specialUnitaryGroup (Fin 2) ℂ`). -/
theorem rot_surjective {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, rot U = R := by
  have hRtR : Rᵀ * R = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
  have hn : sq3 (R *ᵥ ![0, 0, 1]) = 1 := by
    have c22 := congrFun (congrFun hRtR 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at c22
    simp [sq3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination c22
  obtain ⟨U1, hU1, hU1n⟩ := exists_SU2_mulVec_ez hn
  have hU1s : star U1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    (star (⟨U1, hU1⟩ : Matrix.specialUnitaryGroup (Fin 2) ℂ)).2
  have u1 := (Matrix.mem_specialUnitaryGroup_iff.1 hU1).1
  have u1s := (Matrix.mem_specialUnitaryGroup_iff.1 hU1s).1
  have hinv1 : rot (star U1) * rot U1 = 1 := by
    rw [← rot_mul u1s u1, Matrix.mem_unitaryGroup_iff'.1 u1, rot_one]
  have hinv2 : rot U1 * rot (star U1) = 1 := by
    rw [← rot_mul u1 u1s, Matrix.mem_unitaryGroup_iff.1 u1, rot_one]
  have hR' : rot (star U1) * R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    mul_mem (rot_mem_SO3 hU1s) hR
  have hfix : (rot (star U1) * R) *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
    rw [← Matrix.mulVec_mulVec, ← hU1n, Matrix.mulVec_mulVec, hinv1, Matrix.one_mulVec]
  obtain ⟨c, s, hcs, hcsR⟩ := SO3_fix_ez hR' hfix
  obtain ⟨U2, hU2, hrot2⟩ := exists_SU2_rot_ez c s hcs
  refine ⟨U1 * U2, mul_mem hU1 hU2, ?_⟩
  rw [rot_mul u1 (Matrix.mem_specialUnitaryGroup_iff.1 hU2).1, hrot2, ← hcsR, ← Matrix.mul_assoc,
    hinv2, Matrix.one_mul]

/-- The homomorphism `rotHom : SU(2) -> SO(3)` is surjective. -/
theorem rotHom_surjective : Function.Surjective rotHom := by
  rintro ⟨R, hR⟩
  obtain ⟨U, hU, hUR⟩ := rot_surjective hR
  exact ⟨⟨U, hU⟩, Subtype.ext hUR⟩

/-! ## Summary -/

/-- Summary of this chapter, for every argument as quantified:
(1) every two-level state `rho` (positive semidefinite, trace one) has purity
`tr (rho rho) = (1 + |r|^2) / 2`, `r` its Bloch vector;
(2) for every `r` in `R^3` and complex `lam`, with `s = Real.sqrt (sq3 r)`,
`det (densityOf r - lam 1) = (lam - (1 + s) / 2) (lam - (1 - s) / 2)`; both `(1 + s) / 2` and
`(1 - s) / 2` have nonzero eigenvectors; and `lam` has a nonzero eigenvector iff it is one of
them;
(3) for every two-level state both eigenvalues lie in `[0, 1]`, and the state is pure iff its set
of eigenvalues is `{1, 0}`;
(4) for every nonzero `r`, the spectral decomposition
`densityOf r = ((1 + s) / 2) proj (spinor n) + ((1 - s) / 2) proj (spinor (-n))` with
`n = s⁻¹ r`;
(5) for unit vectors `psi`, `phi`, `|<psi|phi>|^2 = (1 + b . c) / 2` with `b`, `c` their Bloch
vectors, and `<psi|phi> = 0` iff `c = -b`;
(6) `U` is in `SU(2)` iff `U = !![a, -conj b; b, conj a]` with `|a|^2 + |b|^2 = 1`;
(7) for unitary `U` and every `r`, `bloch (U densityOf(r) U^dagger) = rot U r`, and conjugation by
a unitary `U` maps states to states and preserves purity in both directions;
(8) for `U` in `SU(2)`, `rot U` is in `SO(3)`; `rot (U V) = rot U * rot V` for unitary `U`, `V`;
`rot 1 = 1`; and there is a group homomorphism `SU(2) -> SO(3)` sending `U` to `rot U`;
(9) for `U`, `V` in `SU(2)`: `rot U = 1` iff `U = 1` or `U = -1`, and `rot U = rot V` iff
`U = V` or `U = -V`;
(10) every matrix in `SO(3)` is `rot U` for some `U` in `SU(2)`. -/
theorem bloch_ext_summary :
    (∀ ρ : M2, IsDensity ρ → (ρ * ρ).trace = (((1 + sq3 (bloch ρ)) / 2 : ℝ) : ℂ)) ∧
    (∀ (r : Fin 3 → ℝ) (lam : ℂ), (densityOf r - lam • (1 : M2)).det =
      (lam - (((1 + Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ)) *
        (lam - (((1 - Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ))) ∧
    (∀ r : Fin 3 → ℝ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      densityOf r *ᵥ v = (((1 + Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) • v) ∧
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        densityOf r *ᵥ v = (((1 - Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) • v)) ∧
    (∀ (r : Fin 3 → ℝ) (lam : ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ densityOf r *ᵥ v = lam • v) ↔
      (lam = (((1 + Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) ∨
        lam = (((1 - Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ))) ∧
    (∀ ρ : M2, IsDensity ρ →
      (1 + Real.sqrt (sq3 (bloch ρ))) / 2 ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - Real.sqrt (sq3 (bloch ρ))) / 2 ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ ρ : M2, IsDensity ρ →
      (IsPure ρ ↔ {lam : ℂ | ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ρ *ᵥ v = lam • v} = {1, 0})) ∧
    (∀ r : Fin 3 → ℝ, r ≠ 0 → densityOf r =
      (((1 + Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) • proj (spinor ((Real.sqrt (sq3 r))⁻¹ • r)) +
        (((1 - Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) •
          proj (spinor (-((Real.sqrt (sq3 r))⁻¹ • r)))) ∧
    (∀ ψ φ : Fin 2 → ℂ, IsUnitVec ψ → IsUnitVec φ →
      Complex.normSq (star ψ ⬝ᵥ φ) =
        (1 + (bloch (proj ψ) 0 * bloch (proj φ) 0 + bloch (proj ψ) 1 * bloch (proj φ) 1 +
          bloch (proj ψ) 2 * bloch (proj φ) 2)) / 2) ∧
    (∀ ψ φ : Fin 2 → ℂ, IsUnitVec ψ → IsUnitVec φ →
      (star ψ ⬝ᵥ φ = 0 ↔ bloch (proj φ) = - bloch (proj ψ))) ∧
    (∀ U : M2, U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔
      ∃ a b : ℂ, normSq a + normSq b = 1 ∧ U = !![a, -conj b; b, conj a]) ∧
    (∀ U : M2, U ∈ Matrix.unitaryGroup (Fin 2) ℂ → ∀ r : Fin 3 → ℝ,
      bloch (U * densityOf r * Uᴴ) = rot U *ᵥ r) ∧
    (∀ U : M2, U ∈ Matrix.unitaryGroup (Fin 2) ℂ → ∀ ρ : M2, IsDensity ρ →
      IsDensity (U * ρ * Uᴴ) ∧ (IsPure (U * ρ * Uᴴ) ↔ IsPure ρ)) ∧
    (∀ U : M2, U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
      rot U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
    (∀ U V : M2, U ∈ Matrix.unitaryGroup (Fin 2) ℂ → V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      rot (U * V) = rot U * rot V) ∧
    rot 1 = 1 ∧
    (∃ f : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ((f U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = rot U.1) ∧
    (∀ U : M2, U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ → (rot U = 1 ↔ U = 1 ∨ U = -1)) ∧
    (∀ U V : M2, U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
      V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ → (rot U = rot V ↔ U = V ∨ U = -V)) ∧
    (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      ∃ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, rot U = R) :=
  ⟨fun _ hρ => trace_sq_eq_of_isDensity hρ,
   det_densityOf_sub_smul,
   fun r => ⟨densityOf_eigen_plus r, densityOf_eigen_minus r⟩,
   densityOf_eigen_iff,
   fun _ hρ => eigenvalues_mem_Icc hρ,
   fun _ hρ => isPure_iff_eigenvalues hρ,
   fun _ hr => densityOf_spectral hr,
   fun _ _ hψ hφ => normSq_overlap hψ hφ,
   fun _ _ hψ hφ => overlap_eq_zero_iff hψ hφ,
   mem_SU2_iff,
   fun _ hU r => bloch_conj hU r,
   fun _ hU _ hρ => ⟨isDensity_conj hU hρ, isPure_conj_iff hU hρ⟩,
   fun _ hU => rot_mem_SO3 hU,
   fun _ _ hU hV => rot_mul hU hV,
   rot_one,
   ⟨rotHom, rotHom_apply⟩,
   fun _ hU => rot_eq_one_iff hU,
   fun _ _ hU hV => rot_eq_rot_iff hU hV,
   fun _ hR => rot_surjective hR⟩

end W22Q0053

end Part_P1b_BlochExt

section Part_P2_HermiteBase

/-!
# Q-0058: the spectrum of the quantum harmonic oscillator

Catalog statement: "Derive the equally spaced energy levels (n + ½)ħω of the harmonic oscillator and
their Hermite-function eigenstates."

This chapter is in the namespace `W22Q0058`. The oscillator of mass
`m > 0`, frequency `om > 0` (written `om` because `ω` is reserved notation) and Planck constant `ħ > 0`
has the eigenvalue equation `-(ħ²/2m) ψ'' + (m om²/2) x² ψ = E ψ` on `ℝ`. `IsPhysSol m om ħ E ψ`
(real-valued `ψ`) says that `ψ` is twice continuously differentiable, square integrable and solves
this equation; `IsSolC E ψ` says the same for a complex-valued `ψ` in reduced units, with a real
energy parameter `E`. Neither predicate contains `ψ ≠ 0`: an eigenstate is such a solution together
with the separate hypothesis `ψ ≠ 0`, which every result below that needs it states explicitly. In the reduced variable `y = x / λ`,
`λ = √(ħ/(2 m om))`, the equation becomes `-f'' + (y²/4) f = (E/(ħ om)) f` (`IsSol`). Mathlib's
`Polynomial.hermite n` is the probabilists' Hermite polynomial `Heₙ`; the Hermite functions are
`φₙ(y) = Heₙ(y) e^{-y²/4}` (`phi`); in `x`, `φₙ(x/λ)` is proportional to `Hₙ(x/ℓ) e^{-x²/(2ℓ²)}` with the
physicists' `Hₙ` and `ℓ = √(ħ/(m om))`.

## What is proved

**A. The Hermite functions are eigenstates.**

1. `derivative_hermite_succ`: `He'ₙ₊₁ = (n+1) Heₙ`. `cre_phi`, `ann_phi_succ`, `ann_phi_zero`: with
   `a f = f' + (y/2) f`, `a† f = -f' + (y/2) f`: `a† φₙ = φₙ₊₁`, `a φₙ₊₁ = (n+1) φₙ`, `a φ₀ = 0`.
2. `phi_ode`: `-φₙ'' + (y²/4) φₙ = (n + 1/2) φₙ`; `phi_isSol`, `phi_ne_zero`: each `φₙ` is a nonzero
   `C²` square-integrable solution with energy `n + 1/2`.
3. `ip_phi`: `∫ φₘ φₙ = δₘₙ n! √(2π)` (orthogonality and norms).

**B. There are no other eigenvalues and no other eigenstates.**

4. `decay_atTop`, `decay_atBot`: for EVERY `C²` square-integrable solution `f`, `f f' → 0` and
   `y f² → 0` at `±∞` (beyond `|y| = 2√|E|`, `f f'` is monotone and `f²` is convex).
5. `norm_identity`: `a f` is square integrable and `∫ (a f)² = (E - 1/2) ∫ f²`.
6. `contDiff_top_of_isSol`, `ann_isSol`: every `C²` square-integrable solution (`IsSol E f`) is
   `C^∞`, and `a f` is again such a solution, with energy `E - 1`. `cre_ann_sol`: `a† a f = (E - 1/2) f`.
   `ground_of_ann_eq_zero`: for `f` with `ContDiff ℝ 2 f`, `a f = 0` forces `f = f(0) φ₀`.
7. `spectrum`: every nonzero `C²` square-integrable solution has `E = k + 1/2` for some `k ∈ ℕ` and
   equals `c φ_k` with `c ≠ 0` (lowering by `a` must terminate, by item 5). `spectrum_complex`: the same
   for nonzero complex-valued solutions (`IsSolC E ψ`, `E : ℝ`, `ψ ≠ 0`), with `c ∈ ℂ`, `c ≠ 0`.

**C. Physical units.**

8. `phys_spectrum`: for all `m, om, ħ > 0`, every eigenstate of `-(ħ²/2m) d²/dx² + (m om²/2) x²` has
   energy `E = (n + 1/2) ħ om` for some `n ∈ ℕ` and is a nonzero multiple of `x ↦ φₙ(x/λ)`.
9. `phys_eigen`: conversely, for all `m, om, ħ > 0` and every `n`, `x ↦ φₙ(x/λ)` satisfies `IsPhysSol` with energy
   `(n + 1/2) ħ om` and is not the zero function, so it is an eigenstate.
10. `levels_equally_spaced`: consecutive levels differ by `ħ om`.
11. `phys_energy_ge_ground`: for all `m, om, ħ > 0`, every eigenstate (`IsPhysSol`, `ψ ≠ 0`) has `E ≥ (1/2) ħ om`, and
   `(1/2) ħ om > 0`.

## Scope

In this part, eigenstates are nonzero, twice continuously differentiable, square-integrable
solutions of the eigenvalue equation (item 6 shows they are then smooth). The later parts of this
chapter add the `L²(ℝ)` statements: the Hermite functions form a Hilbert basis of `L²(ℝ)`, and every
nonzero `F ∈ L²(ℝ)` that solves the eigenvalue equation weakly against all polynomial-times-Gaussian
test functions is a multiple of one Hermite function, with energy `(n + 1/2) ħ om`: precisely, for
`m, om, ħ > 0`, every nonzero `F ∈ L²(ℝ)` that solves the equation weakly, for some `E ∈ ℂ`, against
all test functions `p(x) e^{-α^2 x^2/2}` (`p` a real polynomial, `α = √(m om/ħ)`) equals `c ψ_n` in
`L²` for some `n` and some complex `c ≠ 0`, and `E = (n + 1/2) ħ om`. The
self-adjoint operator itself (its domain and closure) is not constructed.
-/


namespace W22Q0058

open Polynomial Real Filter Topology MeasureTheory
open scoped ContDiff

/-! ## Part 1. Polynomials times a Gaussian -/

theorem integrable_pow_mul_gauss (k : ℕ) :
    Integrable fun x : ℝ => x ^ k * Real.exp (-(x ^ 2 / 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := k)
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_natCast]
  congr 2
  ring

theorem integrable_poly_mul_gauss (p : ℝ[X]) :
    Integrable fun x : ℝ => p.eval x * Real.exp (-(x ^ 2 / 2)) := by
  have e : (fun x : ℝ => p.eval x * Real.exp (-(x ^ 2 / 2))) =
      fun x => ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (x ^ k * Real.exp (-(x ^ 2 / 2))) := by
    funext x
    rw [eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e]
  exact integrable_finset_sum _ fun k _ => (integrable_pow_mul_gauss k).const_mul _

theorem tendsto_pow_mul_gauss_atTop (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (x / 2) ^ k * Real.exp (-(x / 2))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.atTop_div_const (by norm_num))
  have h2 : Tendsto (fun x : ℝ => 2 ^ k * ((x / 2) ^ k * Real.exp (-(x / 2)))) atTop (𝓝 0) := by
    simpa using h1.const_mul ((2 : ℝ) ^ k)
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 0] with x hx
    positivity
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 ≤ x := by linarith
    have e : 2 ^ k * ((x / 2) ^ k * Real.exp (-(x / 2))) = x ^ k * Real.exp (-(x / 2)) := by
      rw [div_pow]; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg hx0 k)
    nlinarith

theorem tendsto_pow_mul_gauss_atBot (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-(x ^ 2 / 2))) atBot (𝓝 0) := by
  have h := (tendsto_pow_mul_gauss_atTop k).comp tendsto_neg_atBot_atTop
  have h2 := h.const_mul ((-1 : ℝ) ^ k)
  rw [mul_zero] at h2
  refine h2.congr fun x => ?_
  simp only [Function.comp, neg_sq]
  rw [← mul_assoc, ← mul_pow]
  norm_num

theorem tendsto_poly_mul_gauss (p : ℝ[X]) :
    Tendsto (fun x : ℝ => p.eval x * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => p.eval x * Real.exp (-(x ^ 2 / 2))) atBot (𝓝 0) := by
  have e : (fun x : ℝ => p.eval x * Real.exp (-(x ^ 2 / 2))) =
      fun x => ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (x ^ k * Real.exp (-(x ^ 2 / 2))) := by
    funext x
    rw [eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e]
  constructor
  · have := tendsto_finset_sum (Finset.range (p.natDegree + 1)) fun k _ =>
      (tendsto_pow_mul_gauss_atTop k).const_mul (p.coeff k)
    simpa using this
  · have := tendsto_finset_sum (Finset.range (p.natDegree + 1)) fun k _ =>
      (tendsto_pow_mul_gauss_atBot k).const_mul (p.coeff k)
    simpa using this

/-! ## Part 2. Hermite polynomials and Hermite functions -/

/-- `He_{n+1}' = (n+1) He_n`. -/
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = ((n : ℤ[X]) + 1) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_mul]
    simp only [derivative_add, derivative_natCast, derivative_one, zero_mul, zero_add, add_zero]
    rw [hermite_succ n]
    push_cast
    ring

/-- `He_n` as a real polynomial. -/
noncomputable def P (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

theorem P_succ (n : ℕ) : P (n + 1) = X * P n - derivative (P n) := by
  simp [P, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

theorem derivative_P_succ (n : ℕ) : derivative (P (n + 1)) = ((n : ℝ[X]) + 1) * P n := by
  simp only [P]
  rw [Polynomial.derivative_map, derivative_hermite_succ]
  simp [Polynomial.map_mul]

theorem derivative_P_zero : derivative (P 0) = 0 := by simp [P]

/-- The Gaussian factor `e^{-x²/4}`. -/
noncomputable def gs (x : ℝ) : ℝ := Real.exp (-(x ^ 2 / 4))

theorem hasDerivAt_gs (x : ℝ) : HasDerivAt gs (-(x / 2) * gs x) x := by
  have h1 : HasDerivAt (fun y : ℝ => (-1 / 4) * y ^ 2) ((-1 / 4) * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (-1 / 4)
  have h2 := h1.exp
  have e : gs = fun y : ℝ => Real.exp ((-1 / 4) * y ^ 2) := by
    funext y; simp only [gs]; ring_nf
  rw [e]
  convert h2 using 1
  push_cast
  ring

theorem gs_sq (x : ℝ) : gs x * gs x = Real.exp (-(x ^ 2 / 2)) := by
  rw [gs, ← Real.exp_add]; ring_nf

/-- **The Hermite functions** `φₙ(x) = Heₙ(x) e^{-x²/4}`. -/
noncomputable def phi (n : ℕ) (x : ℝ) : ℝ := (P n).eval x * gs x

theorem hasDerivAt_phi (n : ℕ) (x : ℝ) :
    HasDerivAt (phi n) (((derivative (P n)).eval x - x / 2 * (P n).eval x) * gs x) x := by
  have h := ((P n).hasDerivAt x).mul (hasDerivAt_gs x)
  convert h using 1
  ring

/-- The annihilation operator `a f = f' + (x/2) f` on functions (Mathlib's `deriv`, which is `0`
where `f` is not differentiable). -/
noncomputable def ann (f : ℝ → ℝ) : ℝ → ℝ := fun x => deriv f x + x / 2 * f x

/-- The creation operator `a† f = -f' + (x/2) f` on functions (Mathlib's `deriv`, which is `0`
where `f` is not differentiable). -/
noncomputable def cre (f : ℝ → ℝ) : ℝ → ℝ := fun x => -deriv f x + x / 2 * f x

/-- `a† φₙ = φₙ₊₁`. -/
theorem cre_phi (n : ℕ) : cre (phi n) = phi (n + 1) := by
  funext x
  rw [cre, (hasDerivAt_phi n x).deriv, phi, phi, P_succ]
  simp only [eval_sub, eval_mul, eval_X]
  ring

/-- `a φₙ₊₁ = (n+1) φₙ`. -/
theorem ann_phi_succ (n : ℕ) : ann (phi (n + 1)) = fun x => ((n : ℝ) + 1) * phi n x := by
  funext x
  rw [ann, (hasDerivAt_phi (n + 1) x).deriv, phi, phi, derivative_P_succ]
  simp only [eval_mul, eval_add, eval_natCast, eval_one]
  ring

/-- `a φ₀ = 0`. -/
theorem ann_phi_zero : ann (phi 0) = 0 := by
  funext x
  rw [ann, (hasDerivAt_phi 0 x).deriv, phi, derivative_P_zero]
  simp only [eval_zero, Pi.zero_apply]
  ring

theorem contDiff_phi (n : ℕ) : ContDiff ℝ ⊤ (phi n) := by
  have h1 : ContDiff ℝ ⊤ (fun x : ℝ => (P n).eval x) := by
    simpa using (P n).contDiff_aeval (𝕜 := ℝ) ⊤
  have h2 : ContDiff ℝ ⊤ gs := by
    unfold gs
    exact ((contDiff_id.pow 2).div_const 4).neg.exp
  exact h1.mul h2

/-- For a twice continuously differentiable `f` (`ContDiff ℝ 2 f`) and every `x`:
`-f''(x) + (x²/4) f(x) = (a† a f)(x) + f(x)/2`. -/
theorem cre_ann_apply {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    cre (ann f) x = -deriv (deriv f) x + x ^ 2 / 4 * f x - f x / 2 := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv f) :=
    (hf.iterate_deriv' 1 1).differentiable (by norm_num)
  have h : HasDerivAt (ann f) (deriv (deriv f) x + (1 / 2 * f x + x / 2 * deriv f x)) x := by
    have := (hd2 x).hasDerivAt.add (((hasDerivAt_id x).div_const 2).mul (hd x).hasDerivAt)
    convert this using 1
  rw [cre, h.deriv, ann]
  ring

/-- **The Hermite functions solve the oscillator equation:** `-φₙ'' + (x²/4) φₙ = (n + 1/2) φₙ`. -/
theorem phi_ode (n : ℕ) (x : ℝ) :
    deriv (deriv (phi n)) x = (x ^ 2 / 4 - ((n : ℝ) + 1 / 2)) * phi n x := by
  have h := cre_ann_apply ((contDiff_phi n).of_le le_top) x
  have hca : cre (ann (phi n)) x = (n : ℝ) * phi n x := by
    cases n with
    | zero => simp [ann_phi_zero, cre]
    | succ m =>
      rw [ann_phi_succ]
      simp only [cre]
      rw [deriv_const_mul_field']
      have := congrFun (cre_phi m) x
      simp only [cre] at this
      push_cast
      linear_combination ((m : ℝ) + 1) * this
  linarith

theorem phi_sq_integrable (n : ℕ) : Integrable fun x => phi n x ^ 2 := by
  have h := integrable_poly_mul_gauss (P n * P n)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [phi, eval_mul]
  rw [← gs_sq]
  ring

/-! ## Part 3. Orthogonality and normalization -/

theorem phi_mul_phi (m n : ℕ) (x : ℝ) :
    phi m x * phi n x = (P m * P n).eval x * Real.exp (-(x ^ 2 / 2)) := by
  simp only [phi, eval_mul]
  rw [← gs_sq]
  ring

theorem ann_phi_apply (n : ℕ) (x : ℝ) : ann (phi n) x = (derivative (P n)).eval x * gs x := by
  rw [ann, (hasDerivAt_phi n x).deriv, phi]
  ring

/-- `a†` is the adjoint of `a` on Hermite functions: `∫ φₘ₊₁ φₙ = ∫ φₘ (a φₙ)`. -/
theorem adjoint_phi (m n : ℕ) :
    ∫ x, phi (m + 1) x * phi n x = ∫ x, phi m x * ann (phi n) x := by
  set Q : ℝ[X] := (derivative (P m) - C (1 / 2) * X * P m) * P n +
    P m * (derivative (P n) - C (1 / 2) * X * P n)
  have hF : ∀ x, HasDerivAt (fun x => phi m x * phi n x) (Q.eval x * Real.exp (-(x ^ 2 / 2))) x :=
    fun x => by
      have := (hasDerivAt_phi m x).mul (hasDerivAt_phi n x)
      convert this using 1
      rw [← gs_sq]
      simp only [Q, phi, eval_add, eval_mul, eval_sub, eval_C, eval_X]
      ring
  have hFint : Integrable fun x => Q.eval x * Real.exp (-(x ^ 2 / 2)) := integrable_poly_mul_gauss Q
  have hlim := tendsto_poly_mul_gauss (P m * P n)
  have hbot : Tendsto (fun x => phi m x * phi n x) atBot (𝓝 0) := by
    refine hlim.2.congr fun x => ?_
    rw [phi_mul_phi]
  have htop : Tendsto (fun x => phi m x * phi n x) atTop (𝓝 0) := by
    refine hlim.1.congr fun x => ?_
    rw [phi_mul_phi]
  have h0 := integral_of_hasDerivAt_of_tendsto hF hFint hbot htop
  rw [sub_zero] at h0
  have hA : Integrable fun x => phi m x * ann (phi n) x := by
    refine (integrable_poly_mul_gauss (P m * derivative (P n))).congr
      (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ann_phi_apply, eval_mul, ← gs_sq, phi]
    ring
  have e : (fun x => phi (m + 1) x * phi n x) =
      fun x => phi m x * ann (phi n) x - Q.eval x * Real.exp (-(x ^ 2 / 2)) := by
    funext x
    rw [← cre_phi, cre, ann, (hasDerivAt_phi m x).deriv, (hasDerivAt_phi n x).deriv, ← gs_sq]
    simp only [Q, phi, eval_add, eval_mul, eval_sub, eval_C, eval_X]
    ring
  rw [e, integral_sub hA hFint, h0, sub_zero]

theorem ip_zero_zero : ∫ x, phi 0 x * phi 0 x = Real.sqrt (2 * Real.pi) := by
  have e : (fun x => phi 0 x * phi 0 x) = fun x => Real.exp (-(1 / 2) * x ^ 2) := by
    funext x
    rw [phi_mul_phi]
    simp [P]
    ring_nf
  rw [e, integral_gaussian]
  congr 1
  field_simp

/-- **Orthogonality and norms of the Hermite functions:**
`∫ φₘ φₙ = δₘₙ n! √(2π)`. -/
theorem ip_phi (m n : ℕ) :
    ∫ x, phi m x * phi n x = if m = n then (n.factorial : ℝ) * Real.sqrt (2 * Real.pi) else 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [ip_zero_zero]
    | succ k =>
      have h := adjoint_phi k 0
      rw [ann_phi_zero] at h
      simp only [Pi.zero_apply, mul_zero, integral_zero] at h
      have hs : ∫ x, phi 0 x * phi (k + 1) x = ∫ x, phi (k + 1) x * phi 0 x := by
        congr 1; funext x; ring
      rw [hs, h]
      simp
  | succ m ih =>
    cases n with
    | zero =>
      have h := adjoint_phi m 0
      rw [ann_phi_zero] at h
      simp only [Pi.zero_apply, mul_zero, integral_zero] at h
      rw [h]
      simp
    | succ k =>
      rw [adjoint_phi, ann_phi_succ]
      have e : (fun x => phi m x * (((k : ℝ) + 1) * phi k x)) =
          fun x => ((k : ℝ) + 1) * (phi m x * phi k x) := by funext x; ring
      rw [e, integral_const_mul, ih k]
      by_cases hmk : m = k
      · subst hmk
        simp [Nat.factorial_succ]
        ring
      · have : m + 1 ≠ k + 1 := by omega
        simp [hmk]

/-! ## Part 4. Every square-integrable solution decays -/

/-- A twice continuously differentiable, square-integrable solution of `-f'' + (x²/4) f = E f`. -/
def IsSol (E : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ (∀ x, deriv (deriv f) x = (x ^ 2 / 4 - E) * f x) ∧ Integrable fun x => f x ^ 2

theorem not_integrableOn_Ioi_of_ge {g : ℝ → ℝ} {a c : ℝ} (hc : 0 < c)
    (hg : ∀ x, a < x → c ≤ g x) : ¬ IntegrableOn g (Set.Ioi a) := by
  intro h
  have h2 : IntegrableOn (fun _ => c) (Set.Ioi a) := by
    refine h.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg hc.le]
    exact hg x hx
  rw [integrableOn_const_iff] at h2
  rcases h2 with h2 | h2
  · simp at h2
    linarith
  · rw [Real.volume_Ioi] at h2
    exact lt_irrefl _ h2

theorem decay_atTop {E : ℝ} {f : ℝ → ℝ} (h : IsSol E f) :
    Tendsto (fun x => f x * deriv f x) atTop (𝓝 0) ∧
    Tendsto (fun x => x * f x ^ 2) atTop (𝓝 0) := by
  obtain ⟨hC, hode, hint⟩ := h
  have hd : Differentiable ℝ f := hC.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv f) := (hC.iterate_deriv' 1 1).differentiable (by norm_num)
  set R : ℝ := 2 * Real.sqrt |E| with hR
  have hR0 : 0 ≤ R := by positivity
  have hRE : ∀ x, R ≤ x → 0 ≤ x ^ 2 / 4 - E := fun x hx => by
    have h1 : R ^ 2 = 4 * |E| := by rw [hR, mul_pow, Real.sq_sqrt (abs_nonneg E)]; ring
    have h2 : R ^ 2 ≤ x ^ 2 := by nlinarith
    have h3 : E ≤ |E| := le_abs_self E
    nlinarith
  set u : ℝ → ℝ := fun x => f x * deriv f x with hu_def
  set g : ℝ → ℝ := fun x => f x ^ 2 with hg_def
  have hu : ∀ x, HasDerivAt u (deriv f x ^ 2 + (x ^ 2 / 4 - E) * f x ^ 2) x := fun x => by
    have := (hd x).hasDerivAt.mul (hd2 x).hasDerivAt
    convert this using 1
    rw [hode x]
    ring
  have hg : ∀ x, HasDerivAt g (2 * u x) x := fun x => by
    have := (hd x).hasDerivAt.pow 2
    convert this using 1
    simp only [hu_def]
    push_cast
    ring
  have hgnn : ∀ x, 0 ≤ g x := fun x => sq_nonneg _
  have hgint : ∀ a, IntegrableOn g (Set.Ioi a) := fun a => hint.integrableOn
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hu_mono : MonotoneOn u (Set.Ici R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici R)
      (fun x _ => (hu x).continuousAt.continuousWithinAt)
      (fun x _ => (hu x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hu x).deriv]
    have := hRE x (le_of_lt hx)
    positivity
  -- u ≤ 0 beyond R
  have hu_nonpos : ∀ x, R ≤ x → u x ≤ 0 := by
    intro x0 hx0
    by_contra hpos
    push_neg at hpos
    set c := u x0
    have hk : MonotoneOn (fun x => g x - 2 * c * x) (Set.Ici x0) := by
      have hkd : ∀ x, HasDerivAt (fun x => g x - 2 * c * x) (2 * u x - 2 * c * 1) x :=
        fun x => (hg x).sub ((hasDerivAt_id x).const_mul (2 * c))
      refine monotoneOn_of_deriv_nonneg (convex_Ici x0)
        (fun x _ => (hkd x).continuousAt.continuousWithinAt)
        (fun x _ => (hkd x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      rw [(hkd x).deriv]
      have : c ≤ u x := hu_mono (Set.mem_Ici.2 hx0)
        (Set.mem_Ici.2 (le_trans hx0 (le_of_lt hx))) (le_of_lt hx)
      linarith
    refine not_integrableOn_Ioi_of_ge (a := x0 + 1) (c := 2 * c) (by linarith)
      (fun x hx => ?_) (hgint _)
    have := hk (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith : x0 ≤ x)) (by linarith)
    simp only at this
    nlinarith [hgnn x0]
  have hg_anti : AntitoneOn g (Set.Ici R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici R)
      (fun x _ => (hg x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hg x).deriv]
    have := hu_nonpos x (le_of_lt hx)
    linarith
  -- u → 0
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hcon
    push_neg at hcon
    have hall : ∀ y, R ≤ y → u y ≤ -ε := by
      intro y hy
      obtain ⟨n, hn, hdist⟩ := hcon y
      have hnR : R ≤ n := le_trans hy hn
      rw [Real.dist_eq, sub_zero, abs_of_nonpos (hu_nonpos n hnR)] at hdist
      have := hu_mono (Set.mem_Ici.2 hy) (Set.mem_Ici.2 hnR) hn
      linarith
    have hkd : ∀ x, HasDerivAt (fun x => g x + 2 * ε * x) (2 * u x + 2 * ε * 1) x :=
      fun x => (hg x).add ((hasDerivAt_id x).const_mul (2 * ε))
    have hk : AntitoneOn (fun x => g x + 2 * ε * x) (Set.Ici R) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici R)
        (fun x _ => (hkd x).continuousAt.continuousWithinAt)
        (fun x _ => (hkd x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      rw [(hkd x).deriv]
      have := hall x (le_of_lt hx)
      linarith
    set x1 := R + g R / (2 * ε) + 1
    have hgR := hgnn R
    have hx1 : R ≤ x1 := by
      have : 0 ≤ g R / (2 * ε) := by positivity
      simp only [x1]
      linarith
    have h1 := hk (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx1) hx1
    simp only at h1
    have e : 2 * ε * x1 = 2 * ε * R + g R + 2 * ε := by
      simp only [x1]
      field_simp
    have := hgnn x1
    linarith
  -- g → 0 and x g → 0
  have hG := intervalIntegral_tendsto_integral_Ioi 0 (hgint 0) tendsto_id
  have hG2 := intervalIntegral_tendsto_integral_Ioi 0 (hgint 0)
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hdiff : Tendsto (fun x => (∫ t in (0 : ℝ)..x, g t) - ∫ t in (0 : ℝ)..(x / 2), g t)
      atTop (𝓝 0) := by
    simpa using hG.sub hG2
  have hxg : Tendsto (fun x => x * g x) atTop (𝓝 0) := by
    have hbound : ∀ᶠ x in atTop,
        x * g x ≤ 2 * ((∫ t in (0 : ℝ)..x, g t) - ∫ t in (0 : ℝ)..(x / 2), g t) := by
      filter_upwards [eventually_ge_atTop (2 * R), eventually_ge_atTop 0] with x hx hx0
      rw [intervalIntegral.integral_interval_sub_left (hgc.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _)]
      have hmono : ∫ _ in (x / 2)..x, g x ≤ ∫ t in (x / 2)..x, g t := by
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hgc.intervalIntegrable _ _) ?_
        intro t ht
        exact hg_anti (Set.mem_Ici.2 (by linarith [ht.1])) (Set.mem_Ici.2 (by linarith [ht.1]))
          ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    refine squeeze_zero' ?_ hbound (by simpa using hdiff.const_mul 2)
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact mul_nonneg hx (hgnn x)
  exact ⟨hu_lim, hxg⟩

/-- The reflection `x ↦ f (-x)` of a solution is a solution. -/
theorem isSol_neg {E : ℝ} {f : ℝ → ℝ} (h : IsSol E f) : IsSol E (fun x => f (-x)) := by
  obtain ⟨hC, hode, hint⟩ := h
  refine ⟨hC.comp contDiff_neg, ?_, ?_⟩
  · intro x
    have hd2 : Differentiable ℝ (deriv f) := (hC.iterate_deriv' 1 1).differentiable (by norm_num)
    have h1 : deriv (fun x => f (-x)) = fun x => -deriv f (-x) :=
      funext fun x => deriv_comp_neg f x
    rw [h1]
    have h3 : HasDerivAt (fun y => -deriv f (-y)) (-(deriv (deriv f) (-x) * -1)) x :=
      ((hd2 (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
    rw [h3.deriv, hode]
    ring
  · have := hint.comp_mul_left' (R := -1) (by norm_num)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp

theorem decay_atBot {E : ℝ} {f : ℝ → ℝ} (h : IsSol E f) :
    Tendsto (fun x => f x * deriv f x) atBot (𝓝 0) ∧
    Tendsto (fun x => x * f x ^ 2) atBot (𝓝 0) := by
  obtain ⟨h1, h2⟩ := decay_atTop (isSol_neg h)
  have hd : ∀ x, deriv (fun x => f (-x)) x = -deriv f (-x) := fun x => deriv_comp_neg f x
  constructor
  · have := (h1.comp tendsto_neg_atBot_atTop).neg
    rw [neg_zero] at this
    refine this.congr fun x => ?_
    simp [Function.comp, hd]
  · have := (h2.comp tendsto_neg_atBot_atTop).neg
    rw [neg_zero] at this
    refine this.congr fun x => ?_
    simp [Function.comp]

/-! ## Part 5. `‖a f‖² = (E - 1/2) ‖f‖²` -/

theorem continuous_ann {f : ℝ → ℝ} (hC : ContDiff ℝ 2 f) : Continuous (ann f) := by
  have hd : Differentiable ℝ f := hC.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv f) := (hC.iterate_deriv' 1 1).differentiable (by norm_num)
  exact hd2.continuous.add ((continuous_id.div_const 2).mul hd.continuous)

/-- **The norm identity.** For every square-integrable solution `f` with energy `E`, `a f` is square
integrable and `∫ (a f)² = (E - 1/2) ∫ f²`. -/
theorem norm_identity {E : ℝ} {f : ℝ → ℝ} (h : IsSol E f) :
    Integrable (fun x => ann f x ^ 2) ∧ ∫ x, ann f x ^ 2 = (E - 1 / 2) * ∫ x, f x ^ 2 := by
  obtain ⟨hC, hode, hint⟩ := h
  have hd : Differentiable ℝ f := hC.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv f) := (hC.iterate_deriv' 1 1).differentiable (by norm_num)
  set w : ℝ → ℝ := fun x => f x * deriv f x + x * f x ^ 2 / 2 with hw_def
  have hw : ∀ x, HasDerivAt w (ann f x ^ 2 - (E - 1 / 2) * f x ^ 2) x := fun x => by
    have := ((hd x).hasDerivAt.mul (hd2 x).hasDerivAt).add
      (((hasDerivAt_id x).mul ((hd x).hasDerivAt.pow 2)).div_const 2)
    convert this using 1
    simp only [ann, id, Pi.pow_apply]
    rw [hode x]
    push_cast
    ring
  have hcA : Continuous fun x => ann f x ^ 2 := (continuous_ann hC).pow 2
  have hcF : Continuous fun x => f x ^ 2 := hd.continuous.pow 2
  have hFTC : ∀ T : ℝ, ∫ x in (-T)..T, ann f x ^ 2 =
      (E - 1 / 2) * (∫ x in (-T)..T, f x ^ 2) + (w T - w (-T)) := fun T => by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -T) (b := T) (fun x _ => hw x)
      ((hcA.sub (continuous_const.mul hcF)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub (hcA.intervalIntegrable _ _)
      ((continuous_const.mul hcF).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at h1
    linarith
  have hsol : IsSol E f := ⟨hC, hode, hint⟩
  have hwtop : Tendsto w atTop (𝓝 0) := by
    have := (decay_atTop hsol).1.add ((decay_atTop hsol).2.div_const 2)
    simpa [hw_def] using this
  have hwb : Tendsto w atBot (𝓝 0) := by
    have := (decay_atBot hsol).1.add ((decay_atBot hsol).2.div_const 2)
    simpa [hw_def] using this
  have hwbot : Tendsto (fun T => w (-T)) atTop (𝓝 0) := hwb.comp tendsto_neg_atTop_atBot
  have hf2 : Tendsto (fun T => ∫ x in (-T)..T, f x ^ 2) atTop (𝓝 (∫ x, f x ^ 2)) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hA : Tendsto (fun T => ∫ x in (-T)..T, ann f x ^ 2) atTop
      (𝓝 ((E - 1 / 2) * ∫ x, f x ^ 2)) := by
    have := (hf2.const_mul (E - 1 / 2)).add (hwtop.sub hwbot)
    rw [sub_zero, add_zero] at this
    exact this.congr fun T => (hFTC T).symm
  have hint2 : Integrable fun x => ann f x ^ 2 := by
    refine integrable_of_intervalIntegral_norm_tendsto ((E - 1 / 2) * ∫ x, f x ^ 2)
      (fun T => hcA.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) tendsto_neg_atTop_atBot
      tendsto_id ?_
    refine hA.congr fun T => ?_
    congr 1
    funext x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact ⟨hint2, tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id) hA⟩

/-! ## Part 6. No other eigenvalues: the ladder terminates -/

/-- A `C²` square-integrable solution (`IsSol E f`) of `-f'' + (x²/4) f = E f` is `C^∞`. -/
theorem contDiff_top_of_isSol {E : ℝ} {f : ℝ → ℝ} (h : IsSol E f) : ContDiff ℝ ∞ f := by
  obtain ⟨hC, hode, -⟩ := h
  have hdd : deriv (deriv f) = fun x => (x ^ 2 / 4 - E) * f x := funext hode
  have key : ∀ n : ℕ, ContDiff ℝ (n + 2 : ℕ) f := by
    intro n
    induction n with
    | zero => simpa using hC
    | succ n ih =>
      have hq : ContDiff ℝ (n + 1 : ℕ) (fun x => (x ^ 2 / 4 - E) * f x) :=
        (((contDiff_id.pow 2).div_const 4).sub contDiff_const).mul (ih.of_le (by norm_cast; omega))
      have h1 : ContDiff ℝ ((n + 1 : ℕ) + 1 : ℕ) (deriv f) := by
        rw [show ((n + 1 : ℕ) + 1 : ℕ) = ((n + 1 : ℕ) : WithTop ℕ∞) + 1 by push_cast; rfl,
          contDiff_succ_iff_deriv]
        refine ⟨(hC.iterate_deriv' 1 1).differentiable (by norm_num), by simp, ?_⟩
        rw [hdd]
        exact hq
      rw [show (n + 1 + 2 : ℕ) = ((n + 2 : ℕ) : WithTop ℕ∞) + 1 by push_cast; ring_nf,
        contDiff_succ_iff_deriv]
      refine ⟨hC.differentiable (by norm_num), by simp, ?_⟩
      convert h1 using 2
  rw [contDiff_infty]
  intro n
  exact (key n).of_le (by norm_cast; omega)

/-- **The annihilation operator lowers the energy by one:** if `f` is a solution with energy `E`, then
`a f` is a solution with energy `E - 1`. -/
theorem ann_isSol {E : ℝ} {f : ℝ → ℝ} (h : IsSol E f) : IsSol (E - 1) (ann f) := by
  have hinf := contDiff_top_of_isSol h
  obtain ⟨hC, hode, hint⟩ := h
  have hd : Differentiable ℝ f := hC.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv f) := (hC.iterate_deriv' 1 1).differentiable (by norm_num)
  have hdd : deriv (deriv f) = fun x => (x ^ 2 / 4 - E) * f x := funext hode
  refine ⟨?_, ?_, (norm_identity ⟨hC, hode, hint⟩).1⟩
  · have h3 : ContDiff ℝ ∞ (deriv f) := by simpa using hinf.iterate_deriv 1
    simpa using contDiff_infty.1 (h3.add ((contDiff_id.div_const 2).mul hinf)) 2
  · intro x
    -- deriv (ann f) = fun x => (x²/4 - E) f x + f x / 2 + x/2 f' x
    have hA : deriv (ann f) = fun y => (y ^ 2 / 4 - E) * f y + f y / 2 + y / 2 * deriv f y := by
      funext y
      have := (hd2 y).hasDerivAt.add (((hasDerivAt_id y).div_const 2).mul (hd y).hasDerivAt)
      show deriv (deriv f + (fun x => id x / 2) * f) y = _
      rw [this.deriv, hode y]
      simp only [id]
      ring
    have hB : HasDerivAt (fun y => (y ^ 2 / 4 - E) * f y + f y / 2 + y / 2 * deriv f y)
        ((x / 2) * f x + (x ^ 2 / 4 - E) * deriv f x + deriv f x / 2 +
          (1 / 2 * deriv f x + x / 2 * deriv (deriv f) x)) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 4 - E) (x / 2) x := by
        have := ((hasDerivAt_pow 2 x).div_const 4).sub_const E
        convert this using 1
        push_cast
        ring
      have := ((h1.mul (hd x).hasDerivAt).add ((hd x).hasDerivAt.div_const 2)).add
        (((hasDerivAt_id x).div_const 2).mul (hd2 x).hasDerivAt)
      convert this using 1
    rw [hA, hB.deriv, hode x]
    simp only [ann]
    ring

/-- `a† a f = (E - 1/2) f` for a solution. -/
theorem cre_ann_sol {E : ℝ} {f : ℝ → ℝ} (h : IsSol E f) : cre (ann f) = fun x => (E - 1 / 2) * f x := by
  funext x
  rw [cre_ann_apply h.1, h.2.1 x]
  ring

/-- For a twice continuously differentiable `f` (`ContDiff ℝ 2 f`): if `a f = 0` then
`f = f 0 · φ₀`. -/
theorem ground_of_ann_eq_zero {f : ℝ → ℝ} (hC : ContDiff ℝ 2 f) (h0 : ann f = 0) :
    f = fun x => f 0 * phi 0 x := by
  have hd : Differentiable ℝ f := hC.differentiable (by norm_num)
  set k : ℝ → ℝ := fun x => f x * Real.exp (x ^ 2 / 4)
  have hk : ∀ x, HasDerivAt k 0 x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (x / 2) x := by
      have := (hasDerivAt_pow 2 x).div_const 4
      convert this using 1
      push_cast
      ring
    have := (hd x).hasDerivAt.mul h1.exp
    convert this using 1
    have := congrFun h0 x
    simp only [ann, Pi.zero_apply] at this
    linear_combination (-(Real.exp (x ^ 2 / 4))) * this
  have hconst : ∀ x, k x = k 0 := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hk y).differentiableAt) (fun y => (hk y).deriv) x 0
  funext x
  have := hconst x
  simp only [k, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one] at this
  simp only [phi, P, hermite_zero, Polynomial.map_C, eval_C, gs]
  simp only [eq_intCast, Int.cast_one, one_mul]
  have he : Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 4)) = 1 := by
    rw [← Real.exp_add]; simp
  calc f x = f x * Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 4)) := by
        rw [mul_assoc, he, mul_one]
    _ = f 0 * Real.exp (-(x ^ 2 / 4)) := by rw [this]

/-- A nonzero solution has positive norm. -/
theorem integral_sq_pos {E : ℝ} {f : ℝ → ℝ} (h : IsSol E f) (hf : f ≠ 0) : 0 < ∫ x, f x ^ 2 := by
  have hc : Continuous fun x => f x ^ 2 := (h.1.continuous).pow 2
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (f x)) h.2.2]
  obtain ⟨x0, hx0⟩ : ∃ x0, f x0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hf (funext hcon)
  exact hc.isOpen_support.measure_pos volume ⟨x0, pow_ne_zero 2 hx0⟩

theorem cre_smul (c : ℝ) (g : ℝ → ℝ) : cre (fun x => c * g x) = fun x => c * cre g x := by
  funext x
  simp only [cre, deriv_const_mul_field']
  ring

theorem spectrum_aux (n : ℕ) : ∀ (E : ℝ) (f : ℝ → ℝ), IsSol E f → f ≠ 0 → E < n + 1 / 2 →
    ∃ k : ℕ, E = k + 1 / 2 ∧ ∃ c : ℝ, f = fun x => c * phi k x := by
  induction n with
  | zero =>
    intro E f h hf hE
    have hN := integral_sq_pos h hf
    have hI := norm_identity h
    have : 0 ≤ ∫ x, ann f x ^ 2 := integral_nonneg fun x => sq_nonneg _
    push_cast at hE
    nlinarith [hI.2]
  | succ n ih =>
    intro E f h hf hE
    by_cases ha : ann f = 0
    · have hI := norm_identity h
      have hN := integral_sq_pos h hf
      rw [ha] at hI
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero] at hI
      have hE' : E = 1 / 2 := by
        rcases mul_eq_zero.1 hI.2.symm with h1 | h1
        · linarith
        · linarith
      exact ⟨0, by simp [hE'], f 0, ground_of_ann_eq_zero h.1 ha⟩
    · obtain ⟨k, hk, c, hc⟩ := ih (E - 1) (ann f) (ann_isSol h) ha (by push_cast at hE ⊢; linarith)
      refine ⟨k + 1, by push_cast; linarith, c / ((k : ℝ) + 1), ?_⟩
      have h1 := cre_ann_sol h
      rw [hc, cre_smul, cre_phi] at h1
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hE1 : E - 1 / 2 = (k : ℝ) + 1 := by linarith
      funext x
      have := congrFun h1 x
      rw [hE1] at this
      field_simp
      linarith

/-- **The spectrum of the oscillator.** Every nonzero `C²` square-integrable solution of
`-f'' + (x²/4) f = E f` has `E = k + 1/2` for some `k ∈ ℕ` and is a nonzero multiple of the Hermite
function `φ_k`. -/
theorem spectrum {E : ℝ} {f : ℝ → ℝ} (h : IsSol E f) (hf : f ≠ 0) :
    ∃ k : ℕ, E = k + 1 / 2 ∧ ∃ c : ℝ, c ≠ 0 ∧ f = fun x => c * phi k x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (E - 1 / 2)
  obtain ⟨k, hk, c, hc⟩ := spectrum_aux n E f h hf (by linarith)
  refine ⟨k, hk, c, ?_, hc⟩
  rintro rfl
  apply hf
  rw [hc]
  funext x
  simp

/-- The Hermite functions are not zero. -/
theorem phi_ne_zero (n : ℕ) : phi n ≠ 0 := by
  intro h
  have h1 := ip_phi n n
  rw [if_pos rfl, h] at h1
  simp only [Pi.zero_apply, mul_zero, integral_zero] at h1
  have : 0 < (n.factorial : ℝ) * Real.sqrt (2 * Real.pi) := by
    have := Nat.factorial_pos n
    positivity
  linarith

/-- Conversely each Hermite function is a solution with energy `k + 1/2`. -/
theorem phi_isSol (k : ℕ) : IsSol ((k : ℝ) + 1 / 2) (phi k) :=
  ⟨(contDiff_phi k).of_le le_top, phi_ode k, phi_sq_integrable k⟩

/-! ## Part 7. Complex eigenfunctions -/

/-- A complex-valued `ψ : ℝ → ℂ` that is twice continuously differentiable, has `‖ψ‖²`
integrable, and solves `-ψ'' + (x²/4) ψ = E ψ` for the real number `E`. -/
def IsSolC (E : ℝ) (ψ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 ψ ∧ (∀ x, deriv (deriv ψ) x = ((x ^ 2 / 4 - E : ℝ) : ℂ) * ψ x) ∧
    Integrable fun x => ‖ψ x‖ ^ 2

theorem hasDerivAt_re {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun y => (g y).re) g'.re x := by
  simpa using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h)

theorem hasDerivAt_im {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun y => (g y).im) g'.im x := by
  simpa using (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h)

theorem isSol_re {E : ℝ} {ψ : ℝ → ℂ} (h : IsSolC E ψ) : IsSol E (fun x => (ψ x).re) := by
  obtain ⟨hC, hode, hint⟩ := h
  have hd : Differentiable ℝ ψ := hC.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv ψ) := (hC.iterate_deriv' 1 1).differentiable (by norm_num)
  have h1 : deriv (fun y => (ψ y).re) = fun y => (deriv ψ y).re :=
    funext fun y => (hasDerivAt_re (hd y).hasDerivAt).deriv
  refine ⟨Complex.reCLM.contDiff.comp hC, fun x => ?_, ?_⟩
  · rw [h1, (hasDerivAt_re (hd2 x).hasDerivAt).deriv, hode x, Complex.re_ofReal_mul]
  · refine hint.mono' ((Complex.continuous_re.comp hC.continuous).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := Complex.abs_re_le_norm (ψ x)
    nlinarith [abs_nonneg (ψ x).re, sq_abs (ψ x).re]

theorem isSol_im {E : ℝ} {ψ : ℝ → ℂ} (h : IsSolC E ψ) : IsSol E (fun x => (ψ x).im) := by
  obtain ⟨hC, hode, hint⟩ := h
  have hd : Differentiable ℝ ψ := hC.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv ψ) := (hC.iterate_deriv' 1 1).differentiable (by norm_num)
  have h1 : deriv (fun y => (ψ y).im) = fun y => (deriv ψ y).im :=
    funext fun y => (hasDerivAt_im (hd y).hasDerivAt).deriv
  refine ⟨Complex.imCLM.contDiff.comp hC, fun x => ?_, ?_⟩
  · rw [h1, (hasDerivAt_im (hd2 x).hasDerivAt).deriv, hode x, Complex.im_ofReal_mul]
  · refine hint.mono' ((Complex.continuous_im.comp hC.continuous).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := Complex.abs_im_le_norm (ψ x)
    nlinarith [abs_nonneg (ψ x).im, sq_abs (ψ x).im]

/-- **Complex eigenfunctions.** Every nonzero complex-valued `C²` square-integrable solution
(`IsSolC E ψ` with real `E`, and `ψ ≠ 0`) has `E = k + 1/2` and is a nonzero complex multiple of
`φ_k`. -/
theorem spectrum_complex {E : ℝ} {ψ : ℝ → ℂ} (h : IsSolC E ψ) (hψ : ψ ≠ 0) :
    ∃ k : ℕ, E = k + 1 / 2 ∧ ∃ c : ℂ, c ≠ 0 ∧ ψ = fun x => c * phi k x := by
  have hre := isSol_re h
  have him := isSol_im h
  have key : ∀ (g : ℝ → ℝ), IsSol E g → ∀ k : ℕ, E = k + 1 / 2 → ∃ c : ℝ, g = fun x => c * phi k x :=
    fun g hg k hk => by
      by_cases hg0 : g = 0
      · exact ⟨0, by rw [hg0]; funext x; simp⟩
      · obtain ⟨k', hk', c, -, hc⟩ := spectrum hg hg0
        have : k' = k := by
          have : (k' : ℝ) = k := by linarith
          exact_mod_cast this
        subst this
        exact ⟨c, hc⟩
  have hex : ∃ k : ℕ, E = k + 1 / 2 := by
    by_cases h0 : (fun x => (ψ x).re) = 0
    · have h1 : (fun x => (ψ x).im) ≠ 0 := by
        intro h1
        apply hψ
        funext x
        apply Complex.ext
        · exact congrFun h0 x
        · exact congrFun h1 x
      obtain ⟨k, hk, -⟩ := spectrum him h1
      exact ⟨k, hk⟩
    · obtain ⟨k, hk, -⟩ := spectrum hre h0
      exact ⟨k, hk⟩
  obtain ⟨k, hk⟩ := hex
  obtain ⟨a, ha⟩ := key _ hre k hk
  obtain ⟨b, hb⟩ := key _ him k hk
  have hform : ψ = fun x => (⟨a, b⟩ : ℂ) * phi k x := by
    funext x
    apply Complex.ext
    · have := congrFun ha x
      simp only at this
      simp [this]
    · have := congrFun hb x
      simp only at this
      simp [this]
  refine ⟨k, hk, ⟨a, b⟩, ?_, hform⟩
  intro hc
  apply hψ
  rw [hform, hc]
  funext x
  simp

/-! ## Part 8. The oscillator of mass `m`, frequency `om`, with `ħ` -/

/-- `ψ` is a `C²` square-integrable solution of `-(ħ²/2m) ψ'' + (m om² / 2) x² ψ = E ψ` (for
`m = 0`, Mathlib's division makes `ħ²/(2m) = 0`; the results below assume `0 < m`). -/
def IsPhysSol (m om ħ E : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 ψ ∧
    (∀ x, -(ħ ^ 2 / (2 * m)) * deriv (deriv ψ) x + m * om ^ 2 / 2 * x ^ 2 * ψ x = E * ψ x) ∧
    Integrable fun x => ψ x ^ 2

/-- The length scale `λ = √(ħ / (2 m om))`, meaningful for `m, om, ħ > 0` (otherwise Mathlib's
`Real.sqrt` gives `0` for a negative argument and `/ 0` is `0`). -/
noncomputable def lam (m om ħ : ℝ) : ℝ := Real.sqrt (ħ / (2 * m * om))

theorem lam_pos {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) : 0 < lam m om ħ :=
  Real.sqrt_pos.2 (by positivity)

theorem lam_sq {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) :
    lam m om ħ ^ 2 = ħ / (2 * m * om) := Real.sq_sqrt (by positivity)

theorem deriv2_comp_mul {g : ℝ → ℝ} (hC : ContDiff ℝ 2 g) (c x : ℝ) :
    deriv (deriv (fun y => g (c * y))) x = c ^ 2 * deriv (deriv g) (c * x) := by
  have hd : Differentiable ℝ g := hC.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv g) := (hC.iterate_deriv' 1 1).differentiable (by norm_num)
  have h1 : deriv (fun y => g (c * y)) = fun y => c * deriv g (c * y) := by
    funext y
    have := (hd (c * y)).hasDerivAt.comp y ((hasDerivAt_id y).const_mul c)
    rw [show (fun y => g (c * y)) = g ∘ (HMul.hMul c) from rfl, this.deriv]
    simp only [mul_one]
    ring
  rw [h1]
  have := ((hd2 (c * x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul c)).const_mul c
  rw [show (fun y => c * deriv g (c * y)) = (fun y => c * (deriv g ∘ HMul.hMul c) y) from rfl,
    this.deriv]
  simp only [mul_one]
  ring

theorem isSol_of_phys {m om ħ E : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) {ψ : ℝ → ℝ}
    (h : IsPhysSol m om ħ E ψ) : IsSol (E / (ħ * om)) (fun y => ψ (lam m om ħ * y)) := by
  obtain ⟨hC, hode, hint⟩ := h
  have hl := lam_pos hm hom hħ
  have hl2 := lam_sq hm hom hħ
  refine ⟨hC.comp (contDiff_const.mul contDiff_id), fun y => ?_, ?_⟩
  · rw [deriv2_comp_mul hC]
    have h1 := hode (lam m om ħ * y)
    have hψ2 : deriv (deriv ψ) (lam m om ħ * y) =
        (2 * m / ħ ^ 2) * (m * om ^ 2 / 2 * (lam m om ħ * y) ^ 2 * ψ (lam m om ħ * y) -
          E * ψ (lam m om ħ * y)) := by
      have hmne : m ≠ 0 := hm.ne'
      have hħne : ħ ≠ 0 := hħ.ne'
      field_simp
      field_simp at h1
      linarith
    rw [hψ2, mul_pow, hl2]
    field_simp
    ring
  · have := hint.comp_mul_left' (R := lam m om ħ) hl.ne'
    exact this

/-- **The spectrum in physical units.** For every `m, om, ħ > 0`: every nonzero `C²` square-integrable
solution of `-(ħ²/2m) ψ'' + (m om²/2) x² ψ = E ψ` has `E = (n + 1/2) ħ om` for some `n ∈ ℕ` and is a
nonzero multiple of the Hermite function `x ↦ φₙ(x / λ)`, `λ = √(ħ/(2mom))`. -/
theorem phys_spectrum {m om ħ E : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) {ψ : ℝ → ℝ}
    (h : IsPhysSol m om ħ E ψ) (hψ : ψ ≠ 0) :
    ∃ n : ℕ, E = ((n : ℝ) + 1 / 2) * ħ * om ∧
      ∃ c : ℝ, c ≠ 0 ∧ ψ = fun x => c * phi n (x / lam m om ħ) := by
  have hl := lam_pos hm hom hħ
  have hs := isSol_of_phys hm hom hħ h
  have hne : (fun y => ψ (lam m om ħ * y)) ≠ 0 := by
    intro h0
    apply hψ
    funext x
    have := congrFun h0 (x / lam m om ħ)
    simp only [Pi.zero_apply] at this
    rw [mul_div_cancel₀ x hl.ne'] at this
    simpa using this
  obtain ⟨n, hn, c, hc, hf⟩ := spectrum hs hne
  refine ⟨n, ?_, c, hc, ?_⟩
  · have : ħ * om ≠ 0 := by positivity
    field_simp at hn
    linarith
  · funext x
    have := congrFun hf (x / lam m om ħ)
    simp only at this
    rw [mul_div_cancel₀ x hl.ne'] at this
    exact this

/-- **The Hermite functions are the eigenstates in physical units.** For every `m, om, ħ > 0`
and `n ∈ ℕ`, `x ↦ φₙ(x/λ)` with `λ = √(ħ/(2 m om))` satisfies `IsPhysSol` with energy
`(n + 1/2) ħ om`, and it is not the zero function. -/
theorem phys_eigen {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (n : ℕ) :
    IsPhysSol m om ħ (((n : ℝ) + 1 / 2) * ħ * om) (fun x => phi n (x / lam m om ħ)) ∧
      (fun x => phi n (x / lam m om ħ)) ≠ 0 := by
  have hl := lam_pos hm hom hħ
  refine ⟨?_, ?_⟩
  swap
  · intro h0
    apply phi_ne_zero n
    funext y
    have := congrFun h0 (lam m om ħ * y)
    simp only [Pi.zero_apply] at this
    rw [mul_div_cancel_left₀ y hl.ne'] at this
    simpa using this
  have hl2 := lam_sq hm hom hħ
  have hC : ContDiff ℝ 2 (phi n) := (contDiff_phi n).of_le le_top
  have e : (fun x => phi n (x / lam m om ħ)) = fun x => phi n ((lam m om ħ)⁻¹ * x) := by
    funext x; rw [div_eq_inv_mul]
  rw [e]
  refine ⟨hC.comp (contDiff_const.mul contDiff_id), fun x => ?_, ?_⟩
  · rw [deriv2_comp_mul hC, phi_ode]
    have hlne : lam m om ħ ≠ 0 := hl.ne'
    rw [inv_pow, mul_pow, inv_pow, hl2]
    field_simp
    ring
  · exact (phi_sq_integrable n).comp_mul_left' (inv_ne_zero hl.ne')

/-- **The ground energy.** For every `m, om, ħ > 0`, every eigenstate (`IsPhysSol`, `ψ ≠ 0`) has
`E ≥ (1/2) ħ om`, and `(1/2) ħ om > 0`. -/
theorem phys_energy_ge_ground {m om ħ E : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ)
    {ψ : ℝ → ℝ} (h : IsPhysSol m om ħ E ψ) (hψ : ψ ≠ 0) :
    1 / 2 * ħ * om ≤ E ∧ 0 < 1 / 2 * ħ * om := by
  obtain ⟨n, hn, -⟩ := phys_spectrum hm hom hħ h hψ
  refine ⟨?_, by positivity⟩
  rw [hn]
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp : 0 < ħ * om := mul_pos hħ hom
  nlinarith [mul_nonneg h0 hp.le]

/-- For all real `ħ`, `om` and `n ∈ ℕ`: `((n+1) + 1/2) ħ om - (n + 1/2) ħ om = ħ om`, so
consecutive values of `(n + 1/2) ħ om` differ by `ħ om`. -/
theorem levels_equally_spaced (ħ om : ℝ) (n : ℕ) :
    (((n + 1 : ℕ) : ℝ) + 1 / 2) * ħ * om - (((n : ℕ) : ℝ) + 1 / 2) * ħ * om = ħ * om := by
  push_cast
  ring

end W22Q0058

end Part_P2_HermiteBase

section Part_P2b_Moments

namespace W22Q0058

open MeasureTheory Filter Topology Complex

/-- Partial sums of the exponential series converge to `exp z`. -/
theorem tendsto_exp_partial (z : ℂ) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, z ^ k / (k.factorial : ℂ)) atTop (𝓝 (Complex.exp z)) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp ℂ z).tendsto_sum_nat

/-- The norm of a partial sum of the exponential series is at most `Real.exp ‖z‖`. -/
theorem norm_exp_partial_le (z : ℂ) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, z ^ k / (k.factorial : ℂ)‖ ≤ Real.exp ‖z‖ := by
  calc ‖∑ k ∈ Finset.range N, z ^ k / (k.factorial : ℂ)‖
      ≤ ∑ k ∈ Finset.range N, ‖z ^ k / (k.factorial : ℂ)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range N, ‖z‖ ^ k / (k.factorial : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_div, norm_pow, Complex.norm_natCast]
    _ ≤ Real.exp ‖z‖ := Real.sum_le_exp_of_nonneg (norm_nonneg z) N

/-- **Vanishing moments force vanishing Fourier transform.** Let `g : ℝ → ℝ` be such that
`x ↦ exp (c |x|) g x` is Lebesgue integrable for every real `c`, and all moments
`∫ x^k g x` (`k ∈ ℕ`) vanish. Then `∫ exp (i t x) g x dx = 0` for every real `t`. -/
theorem fourier_eq_zero_of_moments {g : ℝ → ℝ}
    (hg : ∀ c : ℝ, Integrable (fun x => Real.exp (c * |x|) * g x))
    (hmom : ∀ k : ℕ, ∫ x, x ^ k * g x = 0) (t : ℝ) :
    ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * I) * (g x : ℂ) = 0 := by
  have hg0 : Integrable g := by simpa using hg 0
  -- integrability of each moment
  have hk : ∀ k : ℕ, Integrable (fun x => x ^ k * g x) := by
    intro k
    refine (((hg 1).norm).const_mul (k.factorial : ℝ)).mono'
      ((continuous_pow k).aestronglyMeasurable.mul hg0.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    have h1 : |x| ^ k / (k.factorial : ℝ) ≤ Real.exp |x| :=
      Real.pow_div_factorial_le_exp (|x|) (abs_nonneg x) k
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have h2 : |x| ^ k ≤ (k.factorial : ℝ) * Real.exp |x| := by
      rw [div_le_iff₀ hf] at h1; linarith
    simp only [norm_mul, norm_pow, Real.norm_eq_abs, one_mul, abs_of_pos (Real.exp_pos _)]
    calc |x| ^ k * |g x| ≤ ((k.factorial : ℝ) * Real.exp |x|) * |g x| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = (k.factorial : ℝ) * (Real.exp |x| * |g x|) := by ring
  let F : ℕ → ℝ → ℂ := fun N x =>
    (∑ k ∈ Finset.range N, (((t : ℂ) * x * I) ^ k / (k.factorial : ℂ))) * (g x : ℂ)
  have hFint : ∀ N, ∫ x, F N x = 0 := by
    intro N
    have hF : (fun x => F N x) = fun x => ∑ k ∈ Finset.range N,
        (((t : ℂ) * I) ^ k / (k.factorial : ℂ)) * ((x ^ k * g x : ℝ) : ℂ) := by
      funext x
      simp only [F, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [hF, integral_finset_sum]
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [integral_const_mul, integral_complex_ofReal, hmom k]
      simp
    · intro k _
      exact ((hk k).ofReal).const_mul _
  have hlim : Tendsto (fun N => ∫ x, F N x) atTop
      (𝓝 (∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * I) * (g x : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => Real.exp (|t| * |x|) * |g x|)
      (fun N => ?_) ?_ (fun N => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · refine Continuous.aestronglyMeasurable ?_ |>.mul (hg0.ofReal (𝕜 := ℂ)).aestronglyMeasurable
      fun_prop
    · have := (hg |t|).norm
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    · simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hz : ‖(t : ℂ) * x * I‖ = |t| * |x| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      rw [← hz]
      exact norm_exp_partial_le _ N
    · exact (tendsto_exp_partial _).mul_const _
  have h0 : (fun N => ∫ x, F N x) = fun _ => (0 : ℂ) := funext hFint
  rw [h0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **A real integrable function with vanishing Fourier transform vanishes almost everywhere.**
Let `g : ℝ → ℝ` be Lebesgue integrable with `∫ exp (i t x) g x dx = 0` for every real `t`. Then
`g = 0` almost everywhere. (The positive and negative parts of `g` are densities of two finite
measures with the same characteristic function, hence equal.) -/
theorem ae_eq_zero_of_fourier_eq_zero {g : ℝ → ℝ} (hg : Integrable g)
    (hF : ∀ t : ℝ, ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * I) * (g x : ℂ) = 0) :
    g =ᵐ[volume] 0 := by
  have hgp : AEMeasurable (fun x => (g x).toNNReal) := hg.aemeasurable.real_toNNReal
  have hgm : AEMeasurable (fun x => (-g x).toNNReal) := hg.aemeasurable.neg.real_toNNReal
  haveI : IsFiniteMeasure (volume.withDensity fun x => ((g x).toNNReal : ENNReal)) :=
    isFiniteMeasure_withDensity_ofReal hg.2
  haveI : IsFiniteMeasure (volume.withDensity fun x => ((-g x).toNNReal : ENNReal)) :=
    isFiniteMeasure_withDensity_ofReal hg.neg.2
  have hint : ∀ h : ℝ → ℝ, Integrable h → AEMeasurable (fun x => (h x).toNNReal) → ∀ t : ℝ,
      Integrable (fun x : ℝ => (h x).toNNReal • Complex.exp ((t : ℂ) * (x : ℂ) * I)) := by
    intro h hh hhm t
    refine hh.norm.mono' (hhm.aestronglyMeasurable.smul (Continuous.aestronglyMeasurable
      (by fun_prop))) (Eventually.of_forall fun x => ?_)
    rw [NNReal.smul_def, norm_smul, Real.norm_eq_abs, NNReal.abs_eq, Complex.norm_exp]
    have h1 : ((t : ℂ) * (x : ℂ) * I).re = 0 := by simp
    rw [h1, Real.exp_zero, mul_one, Real.coe_toNNReal', Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hchar : charFun (volume.withDensity fun x => ((g x).toNNReal : ENNReal)) =
      charFun (volume.withDensity fun x => ((-g x).toNNReal : ENNReal)) := by
    funext t
    rw [charFun_apply_real, charFun_apply_real, integral_withDensity_eq_integral_smul₀ hgp,
      integral_withDensity_eq_integral_smul₀ hgm, ← sub_eq_zero,
      ← integral_sub (hint g hg hgp t) (hint (fun x => -g x) hg.neg hgm t), ← hF t]
    congr 1
    funext x
    rw [NNReal.smul_def, NNReal.smul_def, ← sub_smul, Real.coe_toNNReal', Real.coe_toNNReal',
      max_zero_sub_max_neg_zero_eq_self, Complex.real_smul]
    ring
  have hμ := Measure.ext_of_charFun hchar
  rw [withDensity_eq_iff hgp.coe_nnreal_ennreal hgm.coe_nnreal_ennreal
    (hg.lintegral_lt_top).ne] at hμ
  filter_upwards [hμ] with x hx
  have h2 : ((g x).toNNReal : ℝ) = ((-g x).toNNReal : ℝ) := by
    rw [ENNReal.coe_inj.mp hx]
  rw [Real.coe_toNNReal', Real.coe_toNNReal'] at h2
  have h3 := max_zero_sub_max_neg_zero_eq_self (g x)
  rw [h2, sub_self] at h3
  simp [← h3]

/-- For `0 < b` and every real `c`, `x ↦ exp (c |x| - b x^2)` is square integrable on `ℝ`. -/
theorem memLp_two_exp_abs_gauss {b : ℝ} (hb : 0 < b) (c : ℝ) :
    MemLp (fun x : ℝ => Real.exp (c * |x| - b * x ^ 2)) 2 := by
  rw [memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))]
  refine ((integrable_exp_neg_mul_sq hb).const_mul (Real.exp (c ^ 2 / b))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have key : 0 ≤ (b * |x| - c) ^ 2 / b := by positivity
  have e : (b * |x| - c) ^ 2 / b = b * |x| ^ 2 - 2 * c * |x| + c ^ 2 / b := by
    field_simp
    ring
  rw [hx]
  push_cast
  nlinarith [e, key]

/-- For `0 < b` and every natural `k`, `x ↦ x^k exp (-b x^2)` is square integrable on `ℝ`. -/
theorem memLp_two_pow_gauss {b : ℝ} (hb : 0 < b) (k : ℕ) :
    MemLp (fun x : ℝ => x ^ k * Real.exp (-b * x ^ 2)) 2 := by
  rw [memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))]
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 2 * b) (by positivity) (s := ((2 * k : ℕ) : ℝ))
    (by have : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_natCast]
  rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
  congr 2
  · ring
  · push_cast; ring

/-- For `0 < b` and every real polynomial `p`, `x ↦ p(x) exp (-b x^2)` is square integrable. -/
theorem memLp_two_poly_gauss {b : ℝ} (hb : 0 < b) (p : Polynomial ℝ) :
    MemLp (fun x : ℝ => p.eval x * Real.exp (-b * x ^ 2)) 2 := by
  have e : (fun x : ℝ => p.eval x * Real.exp (-b * x ^ 2)) =
      fun x => ∑ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i * (x ^ i * Real.exp (-b * x ^ 2)) := by
    funext x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e]
  exact memLp_finset_sum _ fun i _ => (memLp_two_pow_gauss hb i).const_mul (p.coeff i)

/-- **Gaussian-weighted moments determine a square-integrable function.** Let `0 < b` and let
`f : ℝ → ℝ` be square integrable. If `∫ x^k exp (-b x^2) f(x) dx = 0` for every natural `k`, then
`f = 0` almost everywhere. -/
theorem ae_eq_zero_of_gauss_moments {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hf : MemLp f 2)
    (h : ∀ k : ℕ, ∫ x, x ^ k * (Real.exp (-b * x ^ 2) * f x) = 0) : f =ᵐ[volume] 0 := by
  have hg : ∀ c : ℝ, Integrable (fun x => Real.exp (c * |x|) * (Real.exp (-b * x ^ 2) * f x)) := by
    intro c
    have := (memLp_two_exp_abs_gauss hb c).integrable_mul hf
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have h0 := ae_eq_zero_of_fourier_eq_zero (by simpa using hg 0)
    (fourier_eq_zero_of_moments hg h)
  filter_upwards [h0] with x hx
  simp only [Pi.zero_apply] at hx ⊢
  exact (mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne'

/-- **A family of exact degrees spans the polynomials.** Let `q : ℕ → ℝ[X]` with `q n ≠ 0` and
`natDegree (q n) = n` for every `n`, and let `L` be a real-linear map from `ℝ[X]` to a real
vector space `M`. If `L (q n) = 0` for every `n`, then `L p = 0` for every polynomial `p`. -/
theorem linearMap_eq_zero_of_degrees {M : Type*} [AddCommGroup M] [Module ℝ M]
    (L : Polynomial ℝ →ₗ[ℝ] M) (q : ℕ → Polynomial ℝ) (hq0 : ∀ n, q n ≠ 0)
    (hq : ∀ n, (q n).natDegree = n) (hL : ∀ n, L (q n) = 0) (p : Polynomial ℝ) : L p = 0 := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_cases hp : p = 0
    · rw [hp, map_zero]
    set c : ℝ := p.leadingCoeff / (q d).leadingCoeff with hc
    have hlq : (q d).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hq0 d)
    have hlp : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hc0 : c ≠ 0 := div_ne_zero hlp hlq
    have hdeg : p.degree = (Polynomial.C c * q d).degree := by
      rw [Polynomial.degree_C_mul hc0, Polynomial.degree_eq_natDegree hp,
        Polynomial.degree_eq_natDegree (hq0 d), hd, hq d]
    have hlead : p.leadingCoeff = (Polynomial.C c * q d).leadingCoeff := by
      rw [Polynomial.leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc0), hc,
        div_mul_cancel₀ _ hlq]
    have hlt := Polynomial.degree_sub_lt hdeg hp hlead
    have hsplit : L p = L (p - Polynomial.C c * q d) + c • L (q d) := by
      rw [map_sub, ← Polynomial.smul_eq_C_mul, map_smul]
      abel
    rw [hsplit, hL d, smul_zero, add_zero]
    by_cases hr : p - Polynomial.C c * q d = 0
    · rw [hr, map_zero]
    · have hlt' := Polynomial.natDegree_lt_natDegree hr hlt
      rw [hd] at hlt'
      exact ih _ hlt' _ rfl

/-- **Orthogonality to a family of exact degrees forces zero.** Let `0 < b`, let `f : ℝ → ℝ` be
square integrable, and let `q : ℕ → ℝ[X]` satisfy `q n ≠ 0` and `natDegree (q n) = n` for every
`n`. If `∫ q_n(x) exp (-b x^2) f(x) dx = 0` for every `n`, then `f = 0` almost everywhere. -/
theorem ae_eq_zero_of_orthogonal_degrees {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hf : MemLp f 2)
    (q : ℕ → Polynomial ℝ) (hq0 : ∀ n, q n ≠ 0) (hq : ∀ n, (q n).natDegree = n)
    (h : ∀ n, ∫ x, (q n).eval x * Real.exp (-b * x ^ 2) * f x = 0) : f =ᵐ[volume] 0 := by
  have hint : ∀ p : Polynomial ℝ,
      Integrable (fun x => p.eval x * Real.exp (-b * x ^ 2) * f x) := fun p =>
    (memLp_two_poly_gauss hb p).integrable_mul hf
  let L : Polynomial ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p => ∫ x, p.eval x * Real.exp (-b * x ^ 2) * f x
      map_add' := fun p r => by
        rw [← integral_add (hint p) (hint r)]
        congr 1
        funext x
        rw [Polynomial.eval_add]
        ring
      map_smul' := fun c p => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1
        funext x
        rw [Polynomial.eval_smul, smul_eq_mul]
        ring }
  have hL := linearMap_eq_zero_of_degrees L q hq0 hq h
  refine ae_eq_zero_of_gauss_moments hb hf fun k => ?_
  have hk := hL (Polynomial.X ^ k)
  have e : (fun x => x ^ k * (Real.exp (-b * x ^ 2) * f x)) =
      fun x => (Polynomial.X ^ k : Polynomial ℝ).eval x * Real.exp (-b * x ^ 2) * f x := by
    funext x
    rw [Polynomial.eval_pow, Polynomial.eval_X]
    ring
  rw [e]
  exact hk

end W22Q0058

end Part_P2b_Moments

section Part_P2c_HermitePhys

namespace W22Q0058

open Polynomial Real Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

/-! ## Physicists' Hermite polynomials and the Rodrigues formula -/

/-- The physicists' Hermite polynomials: `H₀ = 1`, `H_{n+1} = 2 X H_n - H_n'`. -/
noncomputable def hermPhys : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => 2 * X * hermPhys n - derivative (hermPhys n)

/-- `H_0 = 1`. -/
theorem hermPhys_zero : hermPhys 0 = 1 := rfl

/-- The recursion `H_{n+1} = 2 X H_n - H_n'` (for every `n ∈ ℕ`). -/
theorem hermPhys_succ (n : ℕ) :
    hermPhys (n + 1) = 2 * X * hermPhys n - derivative (hermPhys n) := rfl

/-- `H_n(y) = (√2)^n He_n(√2 y)` as polynomials, with `He_n = P n` the probabilists' Hermite
polynomial. -/
theorem hermPhys_eq (n : ℕ) :
    hermPhys n = C (Real.sqrt 2) ^ n * (P n).comp (C (Real.sqrt 2) * X) := by
  have hs : C (Real.sqrt 2) * C (Real.sqrt 2) = (2 : ℝ[X]) := by
    rw [← C_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rfl
  induction n with
  | zero => simp [hermPhys_zero, P]
  | succ n ih =>
    rw [hermPhys_succ, ih, P_succ, ← C_pow, derivative_C_mul, derivative_comp,
      derivative_C_mul_X, sub_comp, mul_comp, X_comp, ← C_pow, C_pow, C_pow]
    linear_combination (-(C (Real.sqrt 2) ^ n * X * (P n).comp (C (Real.sqrt 2) * X))) * hs

/-- Evaluation form of `hermPhys_eq`: `H_n(y) = (√2)^n He_n(√2 y)` for every real `y`. -/
theorem hermPhys_eval (n : ℕ) (y : ℝ) :
    (hermPhys n).eval y = Real.sqrt 2 ^ n * (P n).eval (Real.sqrt 2 * y) := by
  rw [hermPhys_eq]
  simp [eval_comp]

/-- The probabilists' Hermite polynomial `P n` has degree exactly `n`. -/
theorem natDegree_P (n : ℕ) : (P n).natDegree = n := by
  rw [P, (hermite_monic n).natDegree_map, natDegree_hermite]

/-- The physicists' Hermite polynomial `H_n` has degree exactly `n`. -/
theorem natDegree_hermPhys (n : ℕ) : (hermPhys n).natDegree = n := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [hermPhys_eq, ← C_pow, natDegree_C_mul (pow_ne_zero n hs), natDegree_comp, natDegree_P,
    natDegree_C_mul_X _ hs, mul_one]

/-- `H_n` is not the zero polynomial. -/
theorem hermPhys_ne_zero (n : ℕ) : hermPhys n ≠ 0 := by
  intro h
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [hermPhys_eq, mul_eq_zero, ← C_pow, C_eq_zero] at h
  rcases h with h | h
  · exact pow_ne_zero n hs h
  · have h2 := congrArg natDegree h
    rw [natDegree_comp, natDegree_P, natDegree_C_mul_X _ hs, mul_one, natDegree_zero] at h2
    subst h2
    have h3 : (P 0).comp (C (Real.sqrt 2) * X) = 1 := by simp [P]
    rw [h3] at h
    exact one_ne_zero h

/-- The `n`-th derivative of `y ↦ exp (-y^2)` is `(-1)^n H_n(y) exp (-y^2)`. -/
theorem iteratedDeriv_exp_neg_sq (n : ℕ) :
    iteratedDeriv n (fun y : ℝ => Real.exp (-y ^ 2)) =
      fun y => (-1) ^ n * (hermPhys n).eval y * Real.exp (-y ^ 2) := by
  induction n with
  | zero =>
    funext y
    simp [hermPhys_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have hE : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2)) (Real.exp (-y ^ 2) * (-(2 * y))) y := by
      have := ((hasDerivAt_pow 2 y).neg).exp
      convert this using 1
      simp
    have h : HasDerivAt (fun y => (-1) ^ n * (hermPhys n).eval y * Real.exp (-y ^ 2))
        ((-1) ^ n * (derivative (hermPhys n)).eval y * Real.exp (-y ^ 2) +
          (-1) ^ n * (hermPhys n).eval y * (Real.exp (-y ^ 2) * (-(2 * y)))) y :=
      (((hermPhys n).hasDerivAt y).const_mul ((-1 : ℝ) ^ n)).mul hE
    rw [h.deriv, hermPhys_succ]
    simp only [eval_sub, eval_mul, eval_X, eval_ofNat]
    ring

/-- **Rodrigues formula.** For every `n ∈ ℕ` and every real `y`,
`H_n(y) = (-1)^n e^{y^2} (d^n/dy^n) e^{-y^2}`. -/
theorem hermPhys_rodrigues (n : ℕ) (y : ℝ) :
    (hermPhys n).eval y =
      (-1) ^ n * Real.exp (y ^ 2) * iteratedDeriv n (fun y : ℝ => Real.exp (-y ^ 2)) y := by
  rw [iteratedDeriv_exp_neg_sq]
  have h1 : Real.exp (y ^ 2) * Real.exp (-y ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  calc (hermPhys n).eval y = ((-1 : ℝ) ^ n * (-1) ^ n) * (Real.exp (y ^ 2) * Real.exp (-y ^ 2)) *
        (hermPhys n).eval y := by rw [h1, h2]; ring
    _ = _ := by ring

/-! ## Normalized Hermite functions -/

/-- The normalization constant `N_n(a) = (a / (√π 2^n n!))^{1/2}` (Mathlib's `Real.sqrt`, which is
`0` for a negative argument). -/
noncomputable def normC (a : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (a / (Real.sqrt Real.pi * 2 ^ n * n.factorial))

/-- The Hermite function of scale `a`: `ψ_n(x) = N_n(a) H_n(a x) exp (-(a^2/2) x^2)`. For the
oscillator of mass `m`, frequency `om` and Planck constant `ħ`, the scale is `a = √(m om / ħ)`. -/
noncomputable def hermFun (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  normC a n * (hermPhys n).eval (a * x) * Real.exp (-(a ^ 2 / 2) * x ^ 2)

/-- `ψ_n(x) = N_n(a) (√2)^n φ_n(√2 a x)`, with `φ_n(y) = He_n(y) e^{-y^2/4}`. -/
theorem hermFun_eq_phi (a : ℝ) (n : ℕ) (x : ℝ) :
    hermFun a n x = normC a n * Real.sqrt 2 ^ n * phi n (Real.sqrt 2 * a * x) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hermFun, hermPhys_eval, phi, gs]
  have e : -(a ^ 2 / 2) * x ^ 2 = -((Real.sqrt 2 * a * x) ^ 2 / 4) := by
    rw [mul_pow, mul_pow, h2]; ring
  rw [e, ← mul_assoc (Real.sqrt 2) a x]
  ring

/-- For `0 ≤ a`: `N_n(a)^2 = a / (√π 2^n n!)`. -/
theorem normC_sq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    normC a n * normC a n = a / (Real.sqrt Real.pi * 2 ^ n * n.factorial) :=
  Real.mul_self_sqrt (by positivity)

/-- **Orthonormality.** For every `a > 0` and all `m, n ∈ ℕ`,
`∫ ψ_m(x) ψ_n(x) dx = 1` if `m = n` and `0` otherwise. -/
theorem integral_hermFun_mul (a : ℝ) (ha : 0 < a) (m n : ℕ) :
    ∫ x, hermFun a m x * hermFun a n x = if m = n then 1 else 0 := by
  have hk : 0 < Real.sqrt 2 * a := by positivity
  have e : (fun x => hermFun a m x * hermFun a n x) = fun x =>
      (normC a m * Real.sqrt 2 ^ m * (normC a n * Real.sqrt 2 ^ n)) *
        ((fun y => phi m y * phi n y) (Real.sqrt 2 * a * x)) := by
    funext x
    rw [hermFun_eq_phi, hermFun_eq_phi]
    ring
  rw [e, integral_const_mul, Measure.integral_comp_mul_left (fun y => phi m y * phi n y),
    ip_phi]
  split_ifs with hmn
  · subst hmn
    rw [abs_of_pos (inv_pos.mpr hk), smul_eq_mul]
    have h1 : normC a m * Real.sqrt 2 ^ m * (normC a m * Real.sqrt 2 ^ m) =
        (normC a m * normC a m) * (Real.sqrt 2 ^ 2) ^ m := by ring
    rw [h1, normC_sq ha.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hs2 : 0 < Real.sqrt 2 := by positivity
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    field_simp
  · simp

/-- For `0 < a` the normalization constant is positive. -/
theorem normC_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < normC a n :=
  Real.sqrt_pos.mpr (by positivity)

/-- The polynomial factor of `ψ_n`: `N_n(a) H_n(a X)`. -/
noncomputable def hermPoly (a : ℝ) (n : ℕ) : ℝ[X] := C (normC a n) * (hermPhys n).comp (C a * X)

/-- `ψ_n(x) = (N_n H_n(a X))(x) exp (-(a^2/2) x^2)`. -/
theorem hermFun_eq_poly (a : ℝ) (n : ℕ) (x : ℝ) :
    hermFun a n x = (hermPoly a n).eval x * Real.exp (-(a ^ 2 / 2) * x ^ 2) := by
  simp [hermFun, hermPoly, eval_comp]

/-- For `0 < a`, `N_n(a) H_n(a X)` has degree exactly `n`. -/
theorem natDegree_hermPoly {a : ℝ} (ha : 0 < a) (n : ℕ) : (hermPoly a n).natDegree = n := by
  rw [hermPoly, natDegree_C_mul (normC_pos ha n).ne', natDegree_comp, natDegree_hermPhys,
    natDegree_C_mul_X _ ha.ne', mul_one]

/-- For `0 < a`, `N_n(a) H_n(a X)` is not the zero polynomial. -/
theorem hermPoly_ne_zero {a : ℝ} (ha : 0 < a) (n : ℕ) : hermPoly a n ≠ 0 := by
  rw [hermPoly]
  refine mul_ne_zero (C_ne_zero.mpr (normC_pos ha n).ne') ?_
  intro h
  rcases comp_eq_zero_iff.mp h with h1 | ⟨_, h2⟩
  · exact hermPhys_ne_zero n h1
  · have h3 := congrArg natDegree h2
    rw [natDegree_C_mul_X _ ha.ne', natDegree_C] at h3
    exact one_ne_zero h3

/-- For every real `a`, `x ↦ ψ_n(x)` (as a complex-valued function) is square integrable. -/
theorem memLp_hermFun (a : ℝ) (n : ℕ) : MemLp (fun x => (hermFun a n x : ℂ)) 2 := by
  by_cases ha : a = 0
  · have h0 : (fun x => (hermFun a n x : ℂ)) = 0 := by
      funext x
      simp [hermFun, normC, ha]
    rw [h0]
    exact MemLp.zero
  · have hb : 0 < a ^ 2 / 2 := by positivity
    have h := memLp_two_poly_gauss hb (hermPoly a n)
    have e : (fun x => (hermPoly a n).eval x * Real.exp (-(a ^ 2 / 2) * x ^ 2)) = hermFun a n := by
      funext x; rw [hermFun_eq_poly]
    rw [e] at h
    exact h.ofReal

/-- The Hermite function `ψ_n` as an element of `L²(ℝ)` (complex valued). -/
noncomputable def hermL2 (a : ℝ) (n : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_hermFun a n).toLp _

/-- `hermL2 a n` is almost everywhere equal to `x ↦ ψ_n(x)`. -/
theorem hermL2_ae (a : ℝ) (n : ℕ) :
    (hermL2 a n : ℝ → ℂ) =ᵐ[volume] fun x => (hermFun a n x : ℂ) :=
  MemLp.coeFn_toLp _

/-- The `L²` inner product with a Hermite function: `⟪ψ_n, F⟫ = ∫ ψ_n(x) F(x) dx` for every
`F ∈ L²(ℝ)` (the Hermite functions are real, so no conjugate appears). -/
theorem inner_hermL2_left (a : ℝ) (n : ℕ) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪hermL2 a n, F⟫_ℂ = ∫ x, (hermFun a n x : ℂ) * F x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hermL2_ae a n] with x hx
  rw [hx, RCLike.inner_apply', Complex.conj_ofReal]

/-- **Orthonormality in `L²(ℝ)`.** For `0 < a`: `⟪ψ_m, ψ_n⟫ = 1` if `m = n`, else `0`. -/
theorem inner_hermL2 {a : ℝ} (ha : 0 < a) (m n : ℕ) :
    ⟪hermL2 a m, hermL2 a n⟫_ℂ = if m = n then 1 else 0 := by
  rw [inner_hermL2_left]
  have e : ∫ x, (hermFun a m x : ℂ) * (hermL2 a n) x =
      ∫ x, ((hermFun a m x * hermFun a n x : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hermL2_ae a n] with x hx
    rw [hx]
    push_cast
    ring
  rw [e, integral_complex_ofReal, integral_hermFun_mul a ha]
  split_ifs <;> simp

/-- For `0 < a` the Hermite functions form an orthonormal family in `L²(ℝ)`. -/
theorem orthonormal_hermL2 {a : ℝ} (ha : 0 < a) : Orthonormal ℂ (hermL2 a) :=
  orthonormal_iff_ite.mpr (inner_hermL2 ha)

/-- **Completeness.** For `0 < a`: an element `F ∈ L²(ℝ)` orthogonal to every Hermite function
`ψ_n` is zero. -/
theorem hermL2_eq_zero_of_inner {a : ℝ} (ha : 0 < a) (F : Lp ℂ 2 (volume : Measure ℝ))
    (h : ∀ n, ⟪hermL2 a n, F⟫_ℂ = 0) : F = 0 := by
  have hF : MemLp (F : ℝ → ℂ) 2 := Lp.memLp F
  have hint : ∀ n, Integrable (fun x => (hermFun a n x : ℂ) * F x) := fun n =>
    (memLp_hermFun a n).integrable_mul hF
  have h' : ∀ n, ∫ x, (hermFun a n x : ℂ) * F x = 0 := fun n => by
    rw [← inner_hermL2_left]; exact h n
  have hb : 0 < a ^ 2 / 2 := by positivity
  have hre : (fun x => (F x).re) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_orthogonal_degrees hb hF.re (hermPoly a) (hermPoly_ne_zero ha)
      (natDegree_hermPoly ha) fun n => ?_
    have h1 := congrArg Complex.re (h' n)
    rw [← RCLike.re_to_complex, ← integral_re (hint n)] at h1
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.zero_re] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← hermFun_eq_poly]
  have him : (fun x => (F x).im) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_orthogonal_degrees hb hF.im (hermPoly a) (hermPoly_ne_zero ha)
      (natDegree_hermPoly ha) fun n => ?_
    have h1 := congrArg Complex.im (h' n)
    rw [← RCLike.im_to_complex, ← integral_im (hint n)] at h1
    simp only [RCLike.im_to_complex, Complex.im_ofReal_mul, Complex.zero_im] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← hermFun_eq_poly]
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hre, him] with x h1 h2
  exact Complex.ext h1 h2

/-- For `0 < a` the linear span of the Hermite functions has trivial orthogonal complement in
`L²(ℝ)`. -/
theorem span_hermL2_orthogonal {a : ℝ} (ha : 0 < a) :
    (Submodule.span ℂ (Set.range (hermL2 a)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro F hF
  exact hermL2_eq_zero_of_inner ha F fun n =>
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self n)) hF

/-- **The Hermite functions are a Hilbert basis of `L²(ℝ)`** (for every scale `0 < a`). -/
noncomputable def hermBasis {a : ℝ} (ha : 0 < a) : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hermL2 ha) (span_hermL2_orthogonal ha)

/-- The vectors of `hermBasis` are the Hermite functions. -/
theorem coe_hermBasis {a : ℝ} (ha : 0 < a) : ⇑(hermBasis ha) = hermL2 a :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- For `0 < a` the linear span of the Hermite functions is dense in `L²(ℝ)`. -/
theorem dense_span_hermL2 {a : ℝ} (ha : 0 < a) :
    (Submodule.span ℂ (Set.range (hermL2 a))).topologicalClosure = ⊤ := by
  have h := (hermBasis ha).dense_span
  rwa [coe_hermBasis] at h

/-- **Expansion and Parseval.** For `0 < a` and every `F, G ∈ L²(ℝ)`:
`F = ∑ ⟪ψ_n, F⟫ ψ_n` (convergent in `L²`) and `⟪F, G⟫ = ∑ ⟪F, ψ_n⟫ ⟪ψ_n, G⟫`. -/
theorem hermL2_expansion {a : ℝ} (ha : 0 < a) (F G : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n => ⟪hermL2 a n, F⟫_ℂ • hermL2 a n) F ∧
      HasSum (fun n => ⟪F, hermL2 a n⟫_ℂ * ⟪hermL2 a n, G⟫_ℂ) ⟪F, G⟫_ℂ := by
  constructor
  · have h := (hermBasis ha).hasSum_repr F
    simp only [HilbertBasis.repr_apply_apply, coe_hermBasis] at h
    exact h
  · have h := (hermBasis ha).hasSum_inner_mul_inner F G
    simp only [coe_hermBasis] at h
    exact h

end W22Q0058

end Part_P2c_HermitePhys

section Part_P2d_OscPhys

namespace W22Q0058

open Polynomial Real Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

/-! ## The oscillator in physical units -/

/-- The inverse length `α = √(m om / ħ)` of the oscillator, meaningful for `m, om, ħ > 0`
(Mathlib's `Real.sqrt` is `0` for a negative argument and `/ 0` is `0`). -/
noncomputable def alphaOsc (m om ħ : ℝ) : ℝ := Real.sqrt (m * om / ħ)

/-- For `0 < m`, `0 < om`, `0 < ħ`: `0 < √(m om/ħ)`. -/
theorem alphaOsc_pos {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) :
    0 < alphaOsc m om ħ := Real.sqrt_pos.mpr (by positivity)

/-- For `0 < m`, `0 < om`, `0 < ħ`: `(√(m om/ħ))^2 = m om/ħ`. -/
theorem alphaOsc_sq {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) :
    alphaOsc m om ħ ^ 2 = m * om / ħ := Real.sq_sqrt (by positivity)

/-- The normalized Hermite eigenfunction of the oscillator of mass `m`, frequency `om` and Planck
constant `ħ`: `ψ_n(x) = (α/(√π 2^n n!))^{1/2} H_n(α x) exp (-α^2 x^2 / 2)` with `α = √(m om/ħ)`. -/
noncomputable def psiOsc (m om ħ : ℝ) (n : ℕ) : ℝ → ℝ := hermFun (alphaOsc m om ħ) n

/-- `√2 α = 1/λ` with `λ = √(ħ/(2 m om))`, for `0 < m, om, ħ`. -/
theorem sqrt_two_mul_alphaOsc {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) :
    Real.sqrt 2 * alphaOsc m om ħ = (lam m om ħ)⁻¹ := by
  rw [alphaOsc, lam, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_inv]
  congr 1
  field_simp

/-- For every real `c`: if `ψ` is a `C²` square-integrable solution of
`-(ħ²/2m) ψ'' + (m om²/2) x² ψ = E ψ` (`IsPhysSol m om ħ E ψ`), then so is `x ↦ c ψ(x)`, with the
same `E`. -/
theorem isPhysSol_const_mul {m om ħ E : ℝ} {ψ : ℝ → ℝ} (h : IsPhysSol m om ħ E ψ) (c : ℝ) :
    IsPhysSol m om ħ E (fun x => c * ψ x) := by
  obtain ⟨hC, hode, hint⟩ := h
  have hd : Differentiable ℝ ψ := hC.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv ψ) := (hC.iterate_deriv' 1 1).differentiable (by norm_num)
  have e1 : deriv (fun x => c * ψ x) = fun x => c * deriv ψ x := by
    funext x; exact deriv_const_mul c (hd x)
  have e2 : deriv (fun x => c * deriv ψ x) = fun x => c * deriv (deriv ψ) x := by
    funext x; exact deriv_const_mul c (hd2 x)
  refine ⟨contDiff_const.mul hC, fun x => ?_, ?_⟩
  · rw [e1, e2]
    have := hode x
    linear_combination c * this
  · refine (hint.const_mul (c ^ 2)).congr (Eventually.of_forall fun x => ?_)
    simp only
    ring

/-- `ψ_n(x) = N_n (√2)^n φ_n(x / λ)` for `0 < m, om, ħ`. -/
theorem psiOsc_eq_phi {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (n : ℕ) :
    psiOsc m om ħ n = fun x =>
      normC (alphaOsc m om ħ) n * Real.sqrt 2 ^ n * phi n (x / lam m om ħ) := by
  funext x
  rw [psiOsc, hermFun_eq_phi, sqrt_two_mul_alphaOsc hm hom hħ, div_eq_inv_mul]

/-- **The Hermite functions solve the stationary oscillator equation.** For every `0 < m`,
`0 < om`, `0 < ħ` and `n ∈ ℕ`, `ψ_n` is a nonzero, twice continuously differentiable,
square-integrable function with
`-(ħ^2/(2m)) ψ_n''(x) + (m om^2/2) x^2 ψ_n(x) = (n + 1/2) ħ om ψ_n(x)` for every real `x`. -/
theorem psiOsc_isPhysSol {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (n : ℕ) :
    IsPhysSol m om ħ (((n : ℝ) + 1 / 2) * ħ * om) (psiOsc m om ħ n) ∧ psiOsc m om ħ n ≠ 0 := by
  obtain ⟨h1, h2⟩ := phys_eigen hm hom hħ n
  have hc : normC (alphaOsc m om ħ) n * Real.sqrt 2 ^ n ≠ 0 :=
    mul_ne_zero (normC_pos (alphaOsc_pos hm hom hħ) n).ne' (by positivity)
  rw [psiOsc_eq_phi hm hom hħ]
  refine ⟨isPhysSol_const_mul h1 _, fun h0 => h2 ?_⟩
  funext x
  have := congrFun h0 x
  simp only [Pi.zero_apply] at this
  exact (mul_eq_zero.mp this).resolve_left hc

/-- **The eigenvalue equation pointwise.** For every `0 < m, om, ħ`, `n ∈ ℕ` and real `x`:
`-(ħ^2/(2m)) ψ_n''(x) + (m om^2/2) x^2 ψ_n(x) = (n + 1/2) ħ om ψ_n(x)`. -/
theorem psiOsc_ode {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (n : ℕ) (x : ℝ) :
    -(ħ ^ 2 / (2 * m)) * deriv (deriv (psiOsc m om ħ n)) x +
        m * om ^ 2 / 2 * x ^ 2 * psiOsc m om ħ n x =
      ((n : ℝ) + 1 / 2) * ħ * om * psiOsc m om ħ n x :=
  (psiOsc_isPhysSol hm hom hħ n).1.2.1 x

/-- **Classical spectral exhaustion in physical units.** For every `0 < m, om, ħ`: every nonzero,
twice continuously differentiable, square-integrable real solution `ψ` of
`-(ħ^2/(2m)) ψ'' + (m om^2/2) x^2 ψ = E ψ` has `E = (n + 1/2) ħ om` for some `n ∈ ℕ` and is a
nonzero real multiple of the normalized Hermite function `ψ_n`. -/
theorem psiOsc_spectrum {m om ħ E : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) {ψ : ℝ → ℝ}
    (h : IsPhysSol m om ħ E ψ) (hψ : ψ ≠ 0) :
    ∃ n : ℕ, E = ((n : ℝ) + 1 / 2) * ħ * om ∧
      ∃ c : ℝ, c ≠ 0 ∧ ψ = fun x => c * psiOsc m om ħ n x := by
  obtain ⟨n, hn, c, hc, hf⟩ := phys_spectrum hm hom hħ h hψ
  have hk : normC (alphaOsc m om ħ) n * Real.sqrt 2 ^ n ≠ 0 :=
    mul_ne_zero (normC_pos (alphaOsc_pos hm hom hħ) n).ne' (by positivity)
  refine ⟨n, hn, c / (normC (alphaOsc m om ħ) n * Real.sqrt 2 ^ n), div_ne_zero hc hk, ?_⟩
  have hn0 : normC (alphaOsc m om ħ) n ≠ 0 := (normC_pos (alphaOsc_pos hm hom hħ) n).ne'
  rw [hf, psiOsc_eq_phi hm hom hħ]
  funext x
  field_simp

/-! ## The weak (`L²`) eigenvalue problem -/

/-- The oscillator differential expression `(H f)(x) = -(ħ^2/(2m)) f''(x) + (m om^2/2) x^2 f(x)`
(Mathlib's `deriv`, which is `0` where `f` is not differentiable; for `m = 0` Mathlib's division makes
`ħ^2/(2m) = 0`, and the results assume `0 < m`). -/
noncomputable def hamOp (m om ħ : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => -(ħ ^ 2 / (2 * m)) * deriv (deriv f) x + m * om ^ 2 / 2 * x ^ 2 * f x

/-- The test functions `x ↦ p(x) exp (-b x^2)` (polynomial times Gaussian). -/
noncomputable def gaussTest (b : ℝ) (p : ℝ[X]) : ℝ → ℝ := fun x => p.eval x * Real.exp (-b * x ^ 2)

/-- For every real `a` and `n ∈ ℕ`: `hermFun a n` is the test function `gaussTest (a^2/2)` of the
polynomial `hermPoly a n = N_n(a) H_n(a X)`. -/
theorem gaussTest_hermPoly (a : ℝ) (n : ℕ) : gaussTest (a ^ 2 / 2) (hermPoly a n) = hermFun a n := by
  funext x
  rw [gaussTest, hermFun_eq_poly]

/-- The eigenvalues `(k + 1/2) ħ om` are pairwise distinct when `ħ om ≠ 0`. -/
theorem osc_level_injective {ħ om : ℝ} (h : ħ * om ≠ 0) {j k : ℕ}
    (hjk : ((j : ℝ) + 1 / 2) * ħ * om = ((k : ℝ) + 1 / 2) * ħ * om) : j = k := by
  have h2 : ((j : ℝ) - k) * (ħ * om) = 0 := by linear_combination hjk
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact_mod_cast sub_eq_zero.mp h3
  · exact absurd h3 h

/-- **Spectral exhaustion in `L²(ℝ)`, weak form.** Let `0 < m`, `0 < om`, `0 < ħ`,
`α = √(m om/ħ)`, `E ∈ ℂ` and `F ∈ L²(ℝ)` with `F ≠ 0`. Suppose `F` solves `H F = E F` weakly
against every test function `φ_p(x) = p(x) exp (-α^2 x^2/2)` (`p` any real polynomial):
`∫ (H φ_p)(x) F(x) dx = E ∫ φ_p(x) F(x) dx`. Then `E = (n + 1/2) ħ om` for some `n ∈ ℕ` and
`F = c ψ_n` in `L²` for some complex `c ≠ 0`. No regularity of `F` is assumed. -/
theorem weak_eigen_exhaustion {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (E : ℂ)
    (F : Lp ℂ 2 (volume : Measure ℝ)) (hF0 : F ≠ 0)
    (hF : ∀ p : ℝ[X], ∫ x, (hamOp m om ħ (gaussTest (alphaOsc m om ħ ^ 2 / 2) p) x : ℂ) * F x =
      E * ∫ x, (gaussTest (alphaOsc m om ħ ^ 2 / 2) p x : ℂ) * F x) :
    ∃ n : ℕ, E = ((((n : ℝ) + 1 / 2) * ħ * om : ℝ) : ℂ) ∧
      ∃ c : ℂ, c ≠ 0 ∧ F = c • hermL2 (alphaOsc m om ħ) n := by
  set α := alphaOsc m om ħ with hα
  have ha : 0 < α := alphaOsc_pos hm hom hħ
  -- tested against `ψ_k`
  have hk : ∀ k : ℕ, ((((k : ℝ) + 1 / 2) * ħ * om : ℝ) : ℂ) * ⟪hermL2 α k, F⟫_ℂ =
      E * ⟪hermL2 α k, F⟫_ℂ := by
    intro k
    have h := hF (hermPoly α k)
    rw [gaussTest_hermPoly] at h
    have hH : hamOp m om ħ (hermFun α k) = fun x => ((k : ℝ) + 1 / 2) * ħ * om * hermFun α k x := by
      funext x
      exact psiOsc_ode hm hom hħ k x
    rw [hH] at h
    rw [inner_hermL2_left, ← h, ← integral_const_mul]
    congr 1
    funext x
    push_cast
    ring
  -- some coefficient is nonzero
  obtain ⟨n, hn⟩ : ∃ n, ⟪hermL2 α n, F⟫_ℂ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hF0 (hermL2_eq_zero_of_inner ha F hcon)
  have hE : E = ((((n : ℝ) + 1 / 2) * ħ * om : ℝ) : ℂ) :=
    (mul_right_cancel₀ hn (hk n)).symm
  refine ⟨n, hE, ⟪hermL2 α n, F⟫_ℂ, hn, ?_⟩
  have hzero : ∀ k, k ≠ n → ⟪hermL2 α k, F⟫_ℂ = 0 := by
    intro k hkn
    have h1 := hk k
    rw [hE] at h1
    have h2 : (((((k : ℝ) + 1 / 2) * ħ * om : ℝ) : ℂ) - ((((n : ℝ) + 1 / 2) * ħ * om : ℝ) : ℂ)) *
        ⟪hermL2 α k, F⟫_ℂ = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exfalso
      apply hkn
      refine osc_level_injective (mul_pos hħ hom).ne' ?_
      exact_mod_cast sub_eq_zero.mp h3
    · exact h3
  rw [← sub_eq_zero]
  apply hermL2_eq_zero_of_inner ha
  intro k
  rw [inner_sub_right, inner_smul_right, inner_hermL2 ha]
  by_cases hkn : k = n
  · subst hkn; simp
  · rw [hzero k hkn, if_neg hkn]; simp

/-! ## Ladder operators as differential operators -/

/-- The annihilation operator of scale `a`: `(a f)(x) = (a x f(x) + a⁻¹ f'(x)) / √2` (Mathlib's
`a⁻¹`, which is `0` for `a = 0`, and `deriv`, which is `0` where `f` is not differentiable). -/
noncomputable def aOp (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => (a * x * f x + a⁻¹ * deriv f x) / Real.sqrt 2

/-- The creation operator of scale `a`: `(a† f)(x) = (a x f(x) - a⁻¹ f'(x)) / √2` (Mathlib's
`a⁻¹`, which is `0` for `a = 0`, and `deriv`, which is `0` where `f` is not differentiable). -/
noncomputable def adOp (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => (a * x * f x - a⁻¹ * deriv f x) / Real.sqrt 2

/-- `ψ_n = x ↦ K φ_n(κ x)` with `K = N_n (√2)^n`, `κ = √2 a`. -/
theorem hermFun_eq_phi' (a : ℝ) (n : ℕ) :
    hermFun a n = fun x => normC a n * Real.sqrt 2 ^ n * phi n (Real.sqrt 2 * a * x) := by
  funext x; exact hermFun_eq_phi a n x

/-- Derivative of `ψ_n`: `ψ_n'(x) = K κ φ_n'(κ x)` (`K = N_n (√2)^n`, `κ = √2 a`). -/
theorem hasDerivAt_hermFun (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (hermFun a n)
      (normC a n * Real.sqrt 2 ^ n * (deriv (phi n) (Real.sqrt 2 * a * x) * (Real.sqrt 2 * a))) x := by
  rw [hermFun_eq_phi']
  have h1 : HasDerivAt (fun x => Real.sqrt 2 * a * x) (Real.sqrt 2 * a) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.sqrt 2 * a)
  have h2 := (hasDerivAt_phi n (Real.sqrt 2 * a * x)).differentiableAt.hasDerivAt.comp x h1
  exact h2.const_mul _

/-- For `a ≠ 0`: `(a ψ_n)(x) = K (ann φ_n)(κ x)`, where `ann f = f' + (y/2) f` is the reduced
annihilation operator, `K = N_n (√2)^n`, `κ = √2 a`. -/
theorem aOp_hermFun_apply {a : ℝ} (ha : a ≠ 0) (n : ℕ) (x : ℝ) :
    aOp a (hermFun a n) x = normC a n * Real.sqrt 2 ^ n * ann (phi n) (Real.sqrt 2 * a * x) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  rw [aOp, (hasDerivAt_hermFun a n x).deriv, hermFun_eq_phi, ann]
  field_simp
  ring_nf
  rw [hs]
  ring

/-- For `a ≠ 0`: `(a† ψ_n)(x) = K (cre φ_n)(κ x)`, where `cre f = -f' + (y/2) f`. -/
theorem adOp_hermFun_apply {a : ℝ} (ha : a ≠ 0) (n : ℕ) (x : ℝ) :
    adOp a (hermFun a n) x = normC a n * Real.sqrt 2 ^ n * cre (phi n) (Real.sqrt 2 * a * x) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  rw [adOp, (hasDerivAt_hermFun a n x).deriv, hermFun_eq_phi, cre]
  field_simp
  ring_nf
  rw [hs]
  ring

/-- The normalization constants satisfy `N_n (√2)^n = √(n+1) N_{n+1} (√2)^{n+1}` for `0 ≤ a`. -/
theorem normC_succ_rel {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    normC a n * Real.sqrt 2 ^ n = Real.sqrt ((n : ℝ) + 1) * (normC a (n + 1) * Real.sqrt 2 ^ (n + 1)) := by
  have hL : 0 ≤ normC a n * Real.sqrt 2 ^ n := by unfold normC; positivity
  have hR : 0 ≤ Real.sqrt ((n : ℝ) + 1) * (normC a (n + 1) * Real.sqrt 2 ^ (n + 1)) := by
    unfold normC; positivity
  rw [← Real.sqrt_sq hL, ← Real.sqrt_sq hR]
  congr 1
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [mul_pow, mul_pow, mul_pow, normC, normC, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul,
    mul_comm n 2, mul_comm (n + 1) 2, pow_mul, pow_mul, hs, Nat.factorial_succ]
  push_cast
  field_simp

/-- **Ladder action, ground state.** For `0 < a`: `a ψ_0 = 0`. -/
theorem aOp_hermFun_zero {a : ℝ} (ha : 0 < a) : aOp a (hermFun a 0) = 0 := by
  funext x
  rw [aOp_hermFun_apply ha.ne', ann_phi_zero]
  simp

/-- **Ladder action, lowering.** For `0 < a` and `n ∈ ℕ`: `a ψ_{n+1} = √(n+1) ψ_n` (as functions). -/
theorem aOp_hermFun_succ {a : ℝ} (ha : 0 < a) (n : ℕ) :
    aOp a (hermFun a (n + 1)) = fun x => Real.sqrt ((n : ℝ) + 1) * hermFun a n x := by
  funext x
  rw [aOp_hermFun_apply ha.ne', ann_phi_succ, hermFun_eq_phi, normC_succ_rel ha.le n]
  have h := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
  linear_combination (-(normC a (n + 1) * Real.sqrt 2 ^ (n + 1) * phi n (Real.sqrt 2 * a * x))) * h

/-- **Ladder action, raising.** For `0 < a` and `n ∈ ℕ`: `a† ψ_n = √(n+1) ψ_{n+1}` (as functions). -/
theorem adOp_hermFun {a : ℝ} (ha : 0 < a) (n : ℕ) :
    adOp a (hermFun a n) = fun x => Real.sqrt ((n : ℝ) + 1) * hermFun a (n + 1) x := by
  funext x
  rw [adOp_hermFun_apply ha.ne', cre_phi, hermFun_eq_phi, normC_succ_rel ha.le n]
  ring

/-- For every real `a` and every `f` with `ContDiff ℝ 2 f`, at every `x`:
`(a f)'(x) = (a f(x) + a x f'(x) + a⁻¹ f''(x)) / √2`. -/
theorem hasDerivAt_aOp (a : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt (aOp a f) ((a * f x + a * x * deriv f x + a⁻¹ * deriv (deriv f) x) / Real.sqrt 2) x := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv f) := (hf.iterate_deriv' 1 1).differentiable (by norm_num)
  have h1 : HasDerivAt (fun x => a * x * f x) (a * f x + a * x * deriv f x) x := by
    have := ((hasDerivAt_id x).const_mul a).mul (hd x).hasDerivAt
    convert this using 1
    simp
  have h2 := ((h1.add ((hd2 x).hasDerivAt.const_mul a⁻¹)).div_const (Real.sqrt 2))
  convert h2 using 1

/-- For every real `a` and every `f` with `ContDiff ℝ 2 f`, at every `x`:
`(a† f)'(x) = (a f(x) + a x f'(x) - a⁻¹ f''(x)) / √2`. -/
theorem hasDerivAt_adOp (a : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt (adOp a f) ((a * f x + a * x * deriv f x - a⁻¹ * deriv (deriv f) x) / Real.sqrt 2) x := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv f) := (hf.iterate_deriv' 1 1).differentiable (by norm_num)
  have h1 : HasDerivAt (fun x => a * x * f x) (a * f x + a * x * deriv f x) x := by
    have := ((hasDerivAt_id x).const_mul a).mul (hd x).hasDerivAt
    convert this using 1
    simp
  have h2 := ((h1.sub ((hd2 x).hasDerivAt.const_mul a⁻¹)).div_const (Real.sqrt 2))
  convert h2 using 1

/-- **Canonical commutation relation for the differential operators.** For `a ≠ 0` and every
twice continuously differentiable `f : ℝ → ℝ`: `(a a† f)(x) - (a† a f)(x) = f(x)` for every `x`. -/
theorem ccr_diffOp {a : ℝ} (ha : a ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    aOp a (adOp a f) x - adOp a (aOp a f) x = f x := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have e1 : aOp a (adOp a f) x = (a * x * adOp a f x + a⁻¹ * deriv (adOp a f) x) / Real.sqrt 2 :=
    rfl
  have e2 : adOp a (aOp a f) x = (a * x * aOp a f x - a⁻¹ * deriv (aOp a f) x) / Real.sqrt 2 :=
    rfl
  rw [e1, e2, (hasDerivAt_adOp a hf x).deriv, (hasDerivAt_aOp a hf x).deriv]
  simp only [aOp, adOp]
  field_simp
  ring_nf
  simp only [hs]

/-- **The oscillator Hamiltonian as `ħ om (a† a + 1/2)`.** For `0 < m, om, ħ`, `α = √(m om/ħ)` and
every twice continuously differentiable `f : ℝ → ℝ`:
`ħ om ((a† a f)(x) + f(x)/2) = -(ħ^2/(2m)) f''(x) + (m om^2/2) x^2 f(x)` for every `x`. -/
theorem ham_eq_ladder {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    ħ * om * (adOp (alphaOsc m om ħ) (aOp (alphaOsc m om ħ) f) x + f x / 2) = hamOp m om ħ f x := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have ha := alphaOsc_pos hm hom hħ
  have ha2 := alphaOsc_sq hm hom hħ
  have e2 : adOp (alphaOsc m om ħ) (aOp (alphaOsc m om ħ) f) x =
      (alphaOsc m om ħ * x * aOp (alphaOsc m om ħ) f x -
        (alphaOsc m om ħ)⁻¹ * deriv (aOp (alphaOsc m om ħ) f) x) / Real.sqrt 2 := rfl
  rw [e2, (hasDerivAt_aOp _ hf x).deriv, hamOp]
  simp only [aOp]
  generalize alphaOsc m om ħ = A at ha ha2
  have hm' : m = ħ * A ^ 2 / om := by rw [ha2]; field_simp
  rw [hm']
  field_simp
  ring_nf
  simp only [hs]
  ring

/-- **Position and momentum from the ladder operators.** For `0 < m, om, ħ`,
`α = √(m om/ħ)`, every `f : ℝ → ℝ` (no differentiability needed; `f'` is Mathlib's `deriv f`) and
every `x`: `√(ħ/(2 m om)) ((a f)(x) + (a† f)(x)) = x f(x)` and
`√(m ħ om/2) ((a f)(x) - (a† f)(x)) = ħ f'(x)`. In operator form: `x = √(ħ/(2 m om)) (a + a†)` and
`ħ d/dx = √(m ħ om/2) (a - a†)`. -/
theorem position_momentum_ladder {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ)
    (f : ℝ → ℝ) (x : ℝ) :
    Real.sqrt (ħ / (2 * m * om)) * (aOp (alphaOsc m om ħ) f x + adOp (alphaOsc m om ħ) f x) =
        x * f x ∧
      Real.sqrt (m * ħ * om / 2) * (aOp (alphaOsc m om ħ) f x - adOp (alphaOsc m om ħ) f x) =
        ħ * deriv f x := by
  have ha := alphaOsc_pos hm hom hħ
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have h1 : Real.sqrt (ħ / (2 * m * om)) * alphaOsc m om ħ * Real.sqrt 2 = 1 := by
    rw [alphaOsc, mul_assoc, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    rw [show ħ / (2 * m * om) * (m * om / ħ * 2) = 1 by field_simp]
    exact Real.sqrt_one
  have h2 : Real.sqrt (m * ħ * om / 2) * (alphaOsc m om ħ)⁻¹ * Real.sqrt 2 = ħ := by
    rw [alphaOsc, ← Real.sqrt_inv, mul_assoc, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    rw [show m * ħ * om / 2 * ((m * om / ħ)⁻¹ * 2) = ħ ^ 2 by field_simp]
    exact Real.sqrt_sq hħ.le
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor
  · have e : Real.sqrt (ħ / (2 * m * om)) * (aOp (alphaOsc m om ħ) f x + adOp (alphaOsc m om ħ) f x) =
        (Real.sqrt (ħ / (2 * m * om)) * alphaOsc m om ħ * Real.sqrt 2) * (x * f x) := by
      rw [aOp, adOp, ← add_div, ← mul_div_assoc, div_eq_iff hs0]
      linear_combination (-(Real.sqrt (ħ / (2 * m * om)) * alphaOsc m om ħ * x * f x)) * hs
    rw [e, h1, one_mul]
  · have e : Real.sqrt (m * ħ * om / 2) * (aOp (alphaOsc m om ħ) f x - adOp (alphaOsc m om ħ) f x) =
        (Real.sqrt (m * ħ * om / 2) * (alphaOsc m om ħ)⁻¹ * Real.sqrt 2) * deriv f x := by
      rw [aOp, adOp, ← sub_div, ← mul_div_assoc, div_eq_iff hs0]
      linear_combination (-(Real.sqrt (m * ħ * om / 2) * (alphaOsc m om ħ)⁻¹ * deriv f x)) * hs
    rw [e, h2]

/-! ## The Hermite functions solve the weak eigenvalue problem -/

/-- The polynomial `p' - 2 b X p`; by `deriv_gaussTest`, the derivative of `p(x) exp (-b x^2)` is
`(p' - 2 b X p)(x) exp (-b x^2)`. -/
noncomputable def dGauss (b : ℝ) (p : ℝ[X]) : ℝ[X] := derivative p - C (2 * b) * X * p

/-- For all real `b`, `x` and every real polynomial `p`, the test function `x ↦ p(x) exp (-b x^2)`
has derivative `(p' - 2 b X p)(x) exp (-b x^2)` at `x`. -/
theorem hasDerivAt_gaussTest (b : ℝ) (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (gaussTest b p) (gaussTest b (dGauss b p) x) x := by
  have hE : HasDerivAt (fun x : ℝ => Real.exp (-b * x ^ 2)) (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
    have := ((hasDerivAt_pow 2 x).const_mul (-b)).exp
    convert this using 1
    simp
  have h : HasDerivAt (fun x => p.eval x * Real.exp (-b * x ^ 2))
      ((derivative p).eval x * Real.exp (-b * x ^ 2) + p.eval x * (Real.exp (-b * x ^ 2) * (-b * (2 * x)))) x :=
    (p.hasDerivAt x).mul hE
  convert h using 1
  simp only [gaussTest, dGauss, eval_sub, eval_mul, eval_C, eval_X]
  ring

/-- The derivative of a test function is the test function of `p' - 2 b X p` (all real `b`, every
real polynomial `p`). -/
theorem deriv_gaussTest (b : ℝ) (p : ℝ[X]) : deriv (gaussTest b p) = gaussTest b (dGauss b p) := by
  funext x; exact (hasDerivAt_gaussTest b p x).deriv

/-- The polynomial `-(ħ²/(2m)) dGauss b (dGauss b p) + (m om²/2) X² p`; by `hamOp_gaussTest`,
`hamOp m om ħ (gaussTest b p) = gaussTest b (hamPoly m om ħ b p)`. -/
noncomputable def hamPoly (m om ħ b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C (-(ħ ^ 2 / (2 * m))) * dGauss b (dGauss b p) + C (m * om ^ 2 / 2) * X ^ 2 * p

/-- For all real `m, om, ħ, b` and every real polynomial `p`: the oscillator expression applied to
`x ↦ p(x) exp (-b x^2)` is the test function of `hamPoly m om ħ b p` (Mathlib's `/`, so for
`m = 0` the kinetic coefficient is `0` on both sides). -/
theorem hamOp_gaussTest (m om ħ b : ℝ) (p : ℝ[X]) :
    hamOp m om ħ (gaussTest b p) = gaussTest b (hamPoly m om ħ b p) := by
  funext x
  rw [hamOp, deriv_gaussTest, deriv_gaussTest]
  simp only [gaussTest, hamPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- `p ↦ p' - 2 b X p` is additive. -/
theorem dGauss_add (b : ℝ) (p q : ℝ[X]) : dGauss b (p + q) = dGauss b p + dGauss b q := by
  simp only [dGauss, derivative_add]; ring

/-- `p ↦ p' - 2 b X p` commutes with real scalars. -/
theorem dGauss_smul (b c : ℝ) (p : ℝ[X]) : dGauss b (c • p) = c • dGauss b p := by
  rw [dGauss, dGauss, derivative_smul]
  simp only [smul_eq_C_mul]
  ring

/-- `hamPoly m om ħ b` is additive. -/
theorem hamPoly_add (m om ħ b : ℝ) (p q : ℝ[X]) :
    hamPoly m om ħ b (p + q) = hamPoly m om ħ b p + hamPoly m om ħ b q := by
  simp only [hamPoly, dGauss_add]; ring

/-- `hamPoly m om ħ b` commutes with real scalars. -/
theorem hamPoly_smul (m om ħ b c : ℝ) (p : ℝ[X]) :
    hamPoly m om ħ b (c • p) = c • hamPoly m om ħ b p := by
  rw [hamPoly, hamPoly, dGauss_smul, dGauss_smul]
  simp only [smul_eq_C_mul]
  ring

/-- Real-valued square integrability of `ψ_n`, for every real `a`. -/
theorem memLp_hermFun_real (a : ℝ) (n : ℕ) : MemLp (hermFun a n) 2 := by
  have h := (memLp_hermFun a n).re
  simpa using h

/-- **The Hermite functions solve the weak eigenvalue equation.** For `0 < m, om, ħ`, every
`n ∈ ℕ` and every real polynomial `p`, with `φ_p(x) = p(x) exp (-α^2 x^2/2)` and
`α = √(m om/ħ)`: `∫ (H φ_p)(x) ψ_n(x) dx = (n + 1/2) ħ om ∫ φ_p(x) ψ_n(x) dx`. -/
theorem hermFun_weak_eigen {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (n : ℕ)
    (p : ℝ[X]) :
    ∫ x, hamOp m om ħ (gaussTest (alphaOsc m om ħ ^ 2 / 2) p) x * psiOsc m om ħ n x =
      ((n : ℝ) + 1 / 2) * ħ * om * ∫ x, gaussTest (alphaOsc m om ħ ^ 2 / 2) p x * psiOsc m om ħ n x := by
  set α := alphaOsc m om ħ with hα
  have ha : 0 < α := alphaOsc_pos hm hom hħ
  have hb : 0 < α ^ 2 / 2 := by positivity
  set b := α ^ 2 / 2 with hbdef
  have hint : ∀ q : ℝ[X], Integrable (fun x => gaussTest b q x * psiOsc m om ħ n x) := fun q =>
    (memLp_two_poly_gauss hb q).integrable_mul (memLp_hermFun_real α n)
  let L : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun q => (∫ x, gaussTest b (hamPoly m om ħ b q) x * psiOsc m om ħ n x) -
        ((n : ℝ) + 1 / 2) * ħ * om * ∫ x, gaussTest b q x * psiOsc m om ħ n x
      map_add' := fun q r => by
        simp only [hamPoly_add]
        have e1 : ∀ u v : ℝ[X], (fun x => gaussTest b (u + v) x * psiOsc m om ħ n x) =
            fun x => gaussTest b u x * psiOsc m om ħ n x + gaussTest b v x * psiOsc m om ħ n x := by
          intro u v; funext x; simp only [gaussTest, eval_add]; ring
        rw [e1, e1, integral_add (hint _) (hint _), integral_add (hint _) (hint _)]
        ring
      map_smul' := fun c q => by
        simp only [hamPoly_smul, RingHom.id_apply, smul_eq_mul]
        have e1 : ∀ u : ℝ[X], (fun x => gaussTest b (c • u) x * psiOsc m om ħ n x) =
            fun x => c * (gaussTest b u x * psiOsc m om ħ n x) := by
          intro u; funext x; simp only [gaussTest, eval_smul, smul_eq_mul]; ring
        rw [e1, e1, integral_const_mul, integral_const_mul]
        ring }
  have hL : ∀ k, L (hermPoly α k) = 0 := by
    intro k
    show (∫ x, gaussTest b (hamPoly m om ħ b (hermPoly α k)) x * psiOsc m om ħ n x) -
        ((n : ℝ) + 1 / 2) * ħ * om * ∫ x, gaussTest b (hermPoly α k) x * psiOsc m om ħ n x = 0
    rw [← hamOp_gaussTest, hbdef, gaussTest_hermPoly]
    have hH : hamOp m om ħ (hermFun α k) = fun x => ((k : ℝ) + 1 / 2) * ħ * om * hermFun α k x := by
      funext x; exact psiOsc_ode hm hom hħ k x
    rw [hH]
    have e : (fun x => ((k : ℝ) + 1 / 2) * ħ * om * hermFun α k x * psiOsc m om ħ n x) =
        fun x => ((k : ℝ) + 1 / 2) * ħ * om * (hermFun α k x * hermFun α n x) := by
      funext x; rw [psiOsc]; ring
    rw [e, integral_const_mul]
    simp only [psiOsc]
    rw [integral_hermFun_mul α ha]
    split_ifs with hkn
    · subst hkn; ring
    · ring
  have h0 := linearMap_eq_zero_of_degrees L (hermPoly α) (hermPoly_ne_zero ha)
    (natDegree_hermPoly ha) hL p
  have h1 : (∫ x, gaussTest b (hamPoly m om ħ b p) x * psiOsc m om ħ n x) -
      ((n : ℝ) + 1 / 2) * ħ * om * ∫ x, gaussTest b p x * psiOsc m om ħ n x = 0 := h0
  rw [hamOp_gaussTest]
  linarith

/-- **The Hermite functions satisfy the weak eigenvalue equation in `L²(ℝ)`.** For
`0 < m, om, ħ`, every `n ∈ ℕ` and every real polynomial `p`, with `α = √(m om/ħ)`,
`φ_p(x) = p(x) exp (-α^2 x^2/2)` and `H = W22Q0058.hamOp m om ħ`: `ψ_n = hermL2 α n` satisfies
`∫ (H φ_p) ψ_n = ((n + 1/2) ħ om) ∫ φ_p ψ_n`. -/
theorem hermL2_weak_eigen {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (n : ℕ)
    (p : ℝ[X]) :
    ∫ x, (hamOp m om ħ (gaussTest (alphaOsc m om ħ ^ 2 / 2) p) x : ℂ) * hermL2 (alphaOsc m om ħ) n x =
      ((((n : ℝ) + 1 / 2) * ħ * om : ℝ) : ℂ) *
        ∫ x, (gaussTest (alphaOsc m om ħ ^ 2 / 2) p x : ℂ) * hermL2 (alphaOsc m om ħ) n x := by
  have h := hermFun_weak_eigen hm hom hħ n p
  have e1 : ∫ x, (hamOp m om ħ (gaussTest (alphaOsc m om ħ ^ 2 / 2) p) x : ℂ) *
      hermL2 (alphaOsc m om ħ) n x =
      ((∫ x, hamOp m om ħ (gaussTest (alphaOsc m om ħ ^ 2 / 2) p) x * psiOsc m om ħ n x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hermL2_ae (alphaOsc m om ħ) n] with x hx
    rw [hx, psiOsc]
    push_cast
    ring
  have e2 : ∫ x, (gaussTest (alphaOsc m om ħ ^ 2 / 2) p x : ℂ) * hermL2 (alphaOsc m om ħ) n x =
      ((∫ x, gaussTest (alphaOsc m om ħ ^ 2 / 2) p x * psiOsc m om ħ n x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hermL2_ae (alphaOsc m om ħ) n] with x hx
    rw [hx, psiOsc]
    push_cast
    ring
  rw [e1, e2, h]
  push_cast
  ring

end W22Q0058

end Part_P2d_OscPhys

section Part_P3_Ladder

/-!
# Q-0059: ladder operators and number states of the quantum harmonic oscillator

Abstract setting, in full generality: a complex inner product space `H`, a submodule `D` of `H`
(a common invariant domain; `D` carries the induced inner product) and two complex-linear maps
`a ad : D →ₗ[ℂ] D` (annihilation and its formal adjoint, the creation map). The hypothesis
`IsLadder a ad` says that `ad` is the formal adjoint of `a` on `D` and that the canonical
commutation relation `a ad - ad a = 1` holds on `D`. The number map is `numOp a ad = ad ∘ₗ a`.

Results.
* Positivity of the number map, the commutators `[N, a] = - a`, `[N, ad] = ad`, and the
  ladder shifts of eigenvectors.
* The forced spectrum: every eigenvalue of `N` is a natural number `n`, and for that `n` the
  iterate `a ^ n` does not kill the eigenvector while `a ^ (n + 1)` does.
* Number states built from a normalized ground state: they are orthonormal, eigenvectors of `N`,
  and `a`, `ad` act on them by the square root factors; with a ground state the eigenvalues of
  `N` are exactly the natural numbers.
* For `0 < m`, `0 < om`, `0 < hbar`: the oscillator Hamiltonian
  `P^2 / (2 m) + m om^2 X^2 / 2 = hbar om (N + 1/2)`, the canonical commutator `X P - P X = I hbar`,
  the lower bound `hbar om / 2` of its quadratic form, and, when a normalized ground state exists,
  its equally spaced levels and the ground energy as the minimum.
* No nonzero finite-dimensional space carries a ladder pair (trace argument).
* A generic model on the span of any orthonormal sequence, and the Fock model on `lp` sequences.
* The concrete realization on the span of the Hermite functions in `L²(ℝ)`: for `0 < a`, the model
  maps applied to each Hermite function `ψ_n` agree almost everywhere with the differential operators `(a x f ± a⁻¹ f') / √2`, and the Hermite-basis
  unitary `(hermBasis ha).repr` sends them to the corresponding values on unit sequences.

-/

namespace W22Q0059

open Complex
open scoped InnerProductSpace ComplexConjugate

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

/-- In any complex inner product space `E`, for every `x` in `E`, `⟪x, x⟫ = ‖x‖ ^ 2`
(a real number viewed in `ℂ`). -/
theorem inner_self_ofReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- A ladder pair on the submodule `D`: `ad` is the formal adjoint of `a` on `D`
(`⟪ad u, v⟫ = ⟪u, a v⟫` for all `u v` in `D`) and the canonical commutation relation
`a (ad u) - ad (a u) = u` holds for all `u` in `D`. -/
structure IsLadder (a ad : D →ₗ[ℂ] D) : Prop where
  adj : ∀ u v : D, ⟪ad u, v⟫_ℂ = ⟪u, a v⟫_ℂ
  ccr : ∀ u : D, a (ad u) - ad (a u) = u

/-- The number map `numOp a ad = ad ∘ a` on `D` (written `N` in the docstrings). -/
def numOp (a ad : D →ₗ[ℂ] D) : D →ₗ[ℂ] D := ad ∘ₗ a

/-- For linear maps `a ad` on `D` and every `u` in `D`, `numOp a ad u = ad (a u)`. -/
theorem numOp_apply (a ad : D →ₗ[ℂ] D) (u : D) : numOp a ad u = ad (a u) := rfl

/-- If `⟪ad u, v⟫ = ⟪u, a v⟫` for all `u v` in `D`, then also `⟪u, ad v⟫ = ⟪a u, v⟫` for all
`u v` in `D`. -/
theorem inner_ad_right {a ad : D →ₗ[ℂ] D} (hadj : ∀ u v : D, ⟪ad u, v⟫_ℂ = ⟪u, a v⟫_ℂ)
    (u v : D) : ⟪u, ad v⟫_ℂ = ⟪a u, v⟫_ℂ := by
  rw [← inner_conj_symm, hadj, inner_conj_symm]

/-- Commutation relation rewritten: for a ladder pair `a ad` on `D` and every `u` in `D`,
`a (ad u) = ad (a u) + u`. -/
theorem a_ad_apply {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) (u : D) : a (ad u) = ad (a u) + u := by
  have h1 := h.ccr u
  rw [sub_eq_iff_eq_add] at h1
  rw [h1, add_comm]

/-- Positivity of the number map. If `⟪ad u, v⟫ = ⟪u, a v⟫` for all `u v` in `D`, then for every
`ψ` in `D`, `⟪ψ, N ψ⟫ = ‖a ψ‖ ^ 2` (a real number viewed in `ℂ`). Here `N = numOp a ad`. -/
theorem inner_numOp_self {a ad : D →ₗ[ℂ] D} (hadj : ∀ u v : D, ⟪ad u, v⟫_ℂ = ⟪u, a v⟫_ℂ)
    (ψ : D) : ⟪ψ, numOp a ad ψ⟫_ℂ = ((‖a ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [numOp_apply, inner_ad_right hadj, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-- If `⟪ad u, v⟫ = ⟪u, a v⟫` for all `u v` in `D`, then for every `ψ` in `D` the real part of
`⟪ψ, N ψ⟫` is nonnegative. Here `N = numOp a ad`. -/
theorem re_inner_numOp_self_nonneg {a ad : D →ₗ[ℂ] D}
    (hadj : ∀ u v : D, ⟪ad u, v⟫_ℂ = ⟪u, a v⟫_ℂ) (ψ : D) : 0 ≤ (⟪ψ, numOp a ad ψ⟫_ℂ).re := by
  rw [inner_numOp_self hadj, ofReal_re]; positivity

/-- If `⟪ad u, v⟫ = ⟪u, a v⟫` for all `u v` in `D`, then for every `ψ` in `D`,
`N ψ = 0` if and only if `a ψ = 0`. Here `N = numOp a ad`. -/
theorem numOp_eq_zero_iff {a ad : D →ₗ[ℂ] D} (hadj : ∀ u v : D, ⟪ad u, v⟫_ℂ = ⟪u, a v⟫_ℂ)
    (ψ : D) : numOp a ad ψ = 0 ↔ a ψ = 0 := by
  constructor
  · intro h0
    have h1 := inner_numOp_self hadj ψ
    rw [h0, inner_zero_right] at h1
    have h2 : ‖a ψ‖ ^ 2 = 0 := by exact_mod_cast h1.symm
    simpa using h2
  · intro h0
    rw [numOp_apply, h0, map_zero]

/-- Commutator with `a`: for a ladder pair `a ad` on `D` and every `ψ` in `D`,
`N (a ψ) - a (N ψ) = - a ψ`. Here `N = numOp a ad`. -/
theorem numOp_a_comm {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) (ψ : D) :
    numOp a ad (a ψ) - a (numOp a ad ψ) = - a ψ := by
  rw [numOp_apply, numOp_apply, ← neg_sub, h.ccr (a ψ)]

/-- Commutator with `ad`: for a ladder pair `a ad` on `D` and every `ψ` in `D`,
`N (ad ψ) - ad (N ψ) = ad ψ`. Here `N = numOp a ad`. -/
theorem numOp_ad_comm {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) (ψ : D) :
    numOp a ad (ad ψ) - ad (numOp a ad ψ) = ad ψ := by
  rw [numOp_apply, numOp_apply, ← map_sub, h.ccr ψ]

/-- Norm of a raised vector: for a ladder pair `a ad` on `D` and every `ψ` in `D`,
`‖ad ψ‖ ^ 2 = ‖a ψ‖ ^ 2 + ‖ψ‖ ^ 2`. -/
theorem norm_ad_sq {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) (ψ : D) :
    ‖ad ψ‖ ^ 2 = ‖a ψ‖ ^ 2 + ‖ψ‖ ^ 2 := by
  have h1 : ⟪ad ψ, ad ψ⟫_ℂ = ⟪ψ, numOp a ad ψ⟫_ℂ + ⟪ψ, ψ⟫_ℂ := by
    rw [h.adj, a_ad_apply h, inner_add_right, numOp_apply]
  rw [inner_numOp_self h.adj, inner_self_ofReal, inner_self_ofReal] at h1
  exact_mod_cast h1

/-- Lowering shifts the eigenvalue down by one: for a ladder pair `a ad` on `D`, a complex number
`lam` and `ψ` in `D` with `N ψ = lam • ψ`, we have `N (a ψ) = (lam - 1) • a ψ`.
Here `N = numOp a ad`. -/
theorem numOp_a_of_eigen {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {lam : ℂ} {ψ : D}
    (hψ : numOp a ad ψ = lam • ψ) : numOp a ad (a ψ) = (lam - 1) • a ψ := by
  have h1 := numOp_a_comm h ψ
  rw [hψ, map_smul, sub_eq_iff_eq_add] at h1
  rw [h1, sub_smul, one_smul]; abel

/-- Raising shifts the eigenvalue up by one: for a ladder pair `a ad` on `D`, a complex number
`lam` and `ψ` in `D` with `N ψ = lam • ψ`, we have `N (ad ψ) = (lam + 1) • ad ψ`.
Here `N = numOp a ad`. -/
theorem numOp_ad_of_eigen {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {lam : ℂ} {ψ : D}
    (hψ : numOp a ad ψ = lam • ψ) : numOp a ad (ad ψ) = (lam + 1) • ad ψ := by
  have h1 := numOp_ad_comm h ψ
  rw [hψ, map_smul, sub_eq_iff_eq_add] at h1
  rw [h1, add_smul, one_smul]; abel

/-- If `⟪ad u, v⟫ = ⟪u, a v⟫` for all `u v` in `D`, `lam` is a complex number and `ψ` in `D`
satisfies `N ψ = lam • ψ`, then `‖a ψ‖ ^ 2 = lam.re * ‖ψ‖ ^ 2` and `0 = lam.im * ‖ψ‖ ^ 2`.
Here `N = numOp a ad`. -/
theorem norm_a_sq_of_eigen {a ad : D →ₗ[ℂ] D} (hadj : ∀ u v : D, ⟪ad u, v⟫_ℂ = ⟪u, a v⟫_ℂ)
    {lam : ℂ} {ψ : D} (hψ : numOp a ad ψ = lam • ψ) :
    ‖a ψ‖ ^ 2 = lam.re * ‖ψ‖ ^ 2 ∧ 0 = lam.im * ‖ψ‖ ^ 2 := by
  have h1 := inner_numOp_self hadj ψ
  rw [hψ, inner_smul_right, inner_self_ofReal] at h1
  have h2 := congrArg Complex.re h1
  have h3 := congrArg Complex.im h1
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_add] at h2 h3
  exact ⟨h2.symm, h3.symm⟩

/-- Eigenvalues are real and nonnegative. If `⟪ad u, v⟫ = ⟪u, a v⟫` for all `u v` in `D`, `lam`
is a complex number and `ψ` is a nonzero element of `D` with `N ψ = lam • ψ`, then
`lam = lam.re` (the imaginary part vanishes) and `0 ≤ lam.re`. Here `N = numOp a ad`. -/
theorem eigen_real {a ad : D →ₗ[ℂ] D} (hadj : ∀ u v : D, ⟪ad u, v⟫_ℂ = ⟪u, a v⟫_ℂ)
    {lam : ℂ} {ψ : D} (hψ : numOp a ad ψ = lam • ψ) (h0 : ψ ≠ 0) :
    lam = ((lam.re : ℝ) : ℂ) ∧ 0 ≤ lam.re := by
  obtain ⟨h1, h2⟩ := norm_a_sq_of_eigen hadj hψ
  have hpos : 0 < ‖ψ‖ ^ 2 := by positivity
  have him : lam.im = 0 := by
    rcases mul_eq_zero.mp h2.symm with h3 | h3
    · exact h3
    · exact absurd h3 hpos.ne'
  refine ⟨Complex.ext (by simp) (by simp [him]), ?_⟩
  by_contra hneg
  push_neg at hneg
  have : lam.re * ‖ψ‖ ^ 2 < 0 := mul_neg_of_neg_of_pos hneg hpos
  have : 0 ≤ ‖a ψ‖ ^ 2 := by positivity
  linarith

/-- For any linear map `a` on `D`, every `k : ℕ` and every `ψ` in `D`,
`(a ^ (k + 1)) ψ = a ((a ^ k) ψ)`. -/
theorem pow_succ_apply_left (a : D →ₗ[ℂ] D) (k : ℕ) (ψ : D) :
    (a ^ (k + 1)) ψ = a ((a ^ k) ψ) := by
  rw [pow_succ', Module.End.mul_apply]

/-- Iterated lowering: for a ladder pair `a ad` on `D`, a complex number `lam`, `ψ` in `D` with
`N ψ = lam • ψ`, and every `k : ℕ`, `N ((a ^ k) ψ) = (lam - k) • (a ^ k) ψ`.
Here `N = numOp a ad`. -/
theorem numOp_pow_a_of_eigen {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {lam : ℂ} {ψ : D}
    (hψ : numOp a ad ψ = lam • ψ) (k : ℕ) :
    numOp a ad ((a ^ k) ψ) = (lam - k) • (a ^ k) ψ := by
  induction k with
  | zero => simpa using hψ
  | succ k ih =>
    rw [pow_succ_apply_left, numOp_a_of_eigen h ih]
    congr 1
    push_cast
    ring

/-- Norm recursion along the lowering chain: for a ladder pair `a ad` on `D`, a complex number
`lam`, `ψ` in `D` with `N ψ = lam • ψ`, and every `k : ℕ`,
`‖(a ^ (k + 1)) ψ‖ ^ 2 = (lam.re - k) * ‖(a ^ k) ψ‖ ^ 2`. Here `N = numOp a ad`. -/
theorem norm_pow_a_succ_sq {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {lam : ℂ} {ψ : D}
    (hψ : numOp a ad ψ = lam • ψ) (k : ℕ) :
    ‖(a ^ (k + 1)) ψ‖ ^ 2 = (lam.re - k) * ‖(a ^ k) ψ‖ ^ 2 := by
  rw [pow_succ_apply_left, (norm_a_sq_of_eigen h.adj (numOp_pow_a_of_eigen h hψ k)).1]
  simp

/-- The lowering chain terminates: for a ladder pair `a ad` on `D`, a complex number `lam` and
`ψ` in `D` with `N ψ = lam • ψ`, some iterate kills `ψ`: there is `k : ℕ` with
`(a ^ (k + 1)) ψ = 0`. Here `N = numOp a ad`. -/
theorem exists_pow_a_eq_zero {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {lam : ℂ} {ψ : D}
    (hψ : numOp a ad ψ = lam • ψ) : ∃ k : ℕ, (a ^ (k + 1)) ψ = 0 := by
  by_contra hne
  push_neg at hne
  set k : ℕ := ⌈lam.re⌉₊ + 1 with hk
  have h1 := norm_pow_a_succ_sq h hψ k
  have h2 : 0 < ‖(a ^ (k + 1)) ψ‖ ^ 2 := by
    have := hne k
    positivity
  have h3 : 0 < ‖(a ^ k) ψ‖ ^ 2 := by
    have := hne (⌈lam.re⌉₊)
    rw [hk]
    positivity
  have h4 : lam.re ≤ (⌈lam.re⌉₊ : ℝ) := Nat.le_ceil _
  have h5 : lam.re - (k : ℝ) < 0 := by
    rw [hk]; push_cast; linarith
  have : (lam.re - k) * ‖(a ^ k) ψ‖ ^ 2 < 0 := mul_neg_of_neg_of_pos h5 h3
  linarith

/-- Forced nonnegative integer spectrum. Let `a ad` be a ladder pair on `D`, `lam` a complex
number and `ψ` a nonzero element of `D` with `N ψ = lam • ψ`. Then there is `n : ℕ` with
`lam = n`, `(a ^ n) ψ ≠ 0` and `(a ^ (n + 1)) ψ = 0`. Here `N = numOp a ad`. -/
theorem eigenvalue_nat {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {lam : ℂ} {ψ : D}
    (hψ : numOp a ad ψ = lam • ψ) (h0 : ψ ≠ 0) :
    ∃ n : ℕ, lam = n ∧ (a ^ n) ψ ≠ 0 ∧ (a ^ (n + 1)) ψ = 0 := by
  classical
  have hex := exists_pow_a_eq_zero h hψ
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, (a ^ (n + 1)) ψ = 0 ∧ ∀ m < n, (a ^ (m + 1)) ψ ≠ 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hn' : (a ^ n) ψ ≠ 0 := by
    cases n with
    | zero => simpa using h0
    | succ m => exact hmin m (Nat.lt_succ_self m)
  refine ⟨n, ?_, hn', hn⟩
  have h1 := numOp_pow_a_of_eigen h hψ n
  rw [numOp_apply, ← pow_succ_apply_left, hn, map_zero] at h1
  rcases smul_eq_zero.mp h1.symm with h2 | h2
  · exact sub_eq_zero.mp h2
  · exact absurd h2 hn'

/-! ### Number states -/

/-- The `n`-th number state built from `Ω` with the raising map `ad`:
`numState ad Ω n = (Real.sqrt (n !))⁻¹ • (ad ^ n) Ω`. -/
noncomputable def numState (ad : D →ₗ[ℂ] D) (Ω : D) (n : ℕ) : D :=
  (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • (ad ^ n) Ω

/-- Lowering a raised ground state: for a ladder pair `a ad` on `D`, `Ω` in `D` with `a Ω = 0`
and every `n : ℕ`, `a ((ad ^ (n + 1)) Ω) = (n + 1) • (ad ^ n) Ω`. -/
theorem a_pow_ad_succ {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {Ω : D} (hΩ : a Ω = 0) (n : ℕ) :
    a ((ad ^ (n + 1)) Ω) = ((n : ℂ) + 1) • (ad ^ n) Ω := by
  induction n with
  | zero => simp [a_ad_apply h, hΩ]
  | succ n ih =>
    rw [pow_succ_apply_left, a_ad_apply h, ih, map_smul, ← pow_succ_apply_left]
    push_cast
    module

/-- Inner products of raised ground states: for a ladder pair `a ad` on `D`, `Ω` in `D` with
`a Ω = 0` and `‖Ω‖ = 1`, and all `m n : ℕ`,
`⟪(ad ^ m) Ω, (ad ^ n) Ω⟫ = if m = n then m ! else 0`. -/
theorem inner_pow_ad {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {Ω : D} (hΩ : a Ω = 0)
    (hΩ1 : ‖Ω‖ = 1) (m n : ℕ) :
    ⟪(ad ^ m) Ω, (ad ^ n) Ω⟫_ℂ = if m = n then (m.factorial : ℂ) else 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [hΩ1]
    | succ n =>
      rw [pow_succ_apply_left, inner_ad_right h.adj]
      simp [hΩ]
  | succ m ih =>
    cases n with
    | zero =>
      rw [pow_succ_apply_left, h.adj]
      simp [hΩ]
    | succ n =>
      rw [pow_succ_apply_left, h.adj, a_pow_ad_succ h hΩ, inner_smul_right, ih]
      by_cases hmn : m = n
      · subst hmn
        simp [Nat.factorial_succ]
      · simp [hmn]

/-- For every `n : ℕ`, `(Real.sqrt (n !))⁻¹ * (Real.sqrt (n !))⁻¹ * n ! = 1`. -/
theorem inv_sqrt_factorial_sq (n : ℕ) :
    (Real.sqrt (n.factorial : ℝ))⁻¹ * (Real.sqrt (n.factorial : ℝ))⁻¹ * (n.factorial : ℝ) = 1 := by
  have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- For every `n : ℕ`, `Real.sqrt ((n + 1) !) = Real.sqrt (n + 1) * Real.sqrt (n !)`. -/
theorem sqrt_factorial_succ (n : ℕ) :
    Real.sqrt ((n + 1).factorial : ℝ) = Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n.factorial : ℝ) := by
  rw [Nat.factorial_succ]
  push_cast
  exact Real.sqrt_mul (by positivity) _

/-- Lowering coefficient: for every `n : ℕ`,
`(Real.sqrt ((n + 1) !))⁻¹ * (n + 1) = Real.sqrt (n + 1) * (Real.sqrt (n !))⁻¹`. -/
theorem coef_lower (n : ℕ) :
    (Real.sqrt ((n + 1).factorial : ℝ))⁻¹ * ((n : ℝ) + 1)
      = Real.sqrt ((n : ℝ) + 1) * (Real.sqrt (n.factorial : ℝ))⁻¹ := by
  have h1 : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : (0 : ℝ) < Real.sqrt (n.factorial : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
  have h3 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  rw [sqrt_factorial_succ]
  field_simp
  linarith

/-- Raising coefficient: for every `n : ℕ`,
`(Real.sqrt (n !))⁻¹ = Real.sqrt (n + 1) * (Real.sqrt ((n + 1) !))⁻¹`. -/
theorem coef_raise (n : ℕ) :
    (Real.sqrt (n.factorial : ℝ))⁻¹
      = Real.sqrt ((n : ℝ) + 1) * (Real.sqrt ((n + 1).factorial : ℝ))⁻¹ := by
  have h1 : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : (0 : ℝ) < Real.sqrt (n.factorial : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
  rw [sqrt_factorial_succ]
  field_simp

/-- Orthonormality of the number states, as a family in `D`. For a ladder pair `a ad` on `D` and
`Ω` in `D` with `a Ω = 0` and `‖Ω‖ = 1`, the family `n ↦ numState ad Ω n` is orthonormal in `D`
(with the inner product of `H` restricted to `D`). -/
theorem numState_orthonormal {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {Ω : D} (hΩ : a Ω = 0)
    (hΩ1 : ‖Ω‖ = 1) : Orthonormal ℂ (fun n : ℕ => numState ad Ω n) := by
  classical
  rw [orthonormal_iff_ite]
  intro m n
  simp only [numState, inner_smul_left, inner_smul_right, inner_pow_ad h hΩ hΩ1, conj_ofReal]
  by_cases hmn : m = n
  · subst hmn
    simp only [if_true]
    have h1 := inv_sqrt_factorial_sq m
    rw [mul_assoc] at h1
    exact_mod_cast h1
  · simp [hmn]

/-- The number states as a family in `H`: under the same hypotheses (a ladder pair `a ad` on `D`,
`Ω` in `D` with `a Ω = 0` and `‖Ω‖ = 1`), the family `n ↦ (numState ad Ω n : H)` is orthonormal
in `H`. -/
theorem numState_orthonormal_H {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {Ω : D} (hΩ : a Ω = 0)
    (hΩ1 : ‖Ω‖ = 1) : Orthonormal ℂ (fun n : ℕ => (numState ad Ω n : H)) :=
  (numState_orthonormal h hΩ hΩ1).comp_linearIsometry D.subtypeₗᵢ

/-- Number of quanta in a raised ground state: for a ladder pair `a ad` on `D`, `Ω` in `D` with
`a Ω = 0`, and every `n : ℕ`, `N ((ad ^ n) Ω) = n • (ad ^ n) Ω`. Here `N = numOp a ad`. -/
theorem numOp_pow_ad {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {Ω : D} (hΩ : a Ω = 0) (n : ℕ) :
    numOp a ad ((ad ^ n) Ω) = (n : ℂ) • (ad ^ n) Ω := by
  cases n with
  | zero => simp [numOp_apply, hΩ]
  | succ n =>
    rw [numOp_apply, a_pow_ad_succ h hΩ, map_smul, ← pow_succ_apply_left]
    push_cast; rfl

/-- The number states satisfy the eigen-equation of `N`: for a ladder pair `a ad` on `D`, `Ω` in
`D` with `a Ω = 0`, and every `n : ℕ`, `N (numState ad Ω n) = n • numState ad Ω n`. Here
`N = numOp a ad`; the states are nonzero when `‖Ω‖ = 1` (`numState_ne_zero`). -/
theorem numOp_numState {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {Ω : D} (hΩ : a Ω = 0) (n : ℕ) :
    numOp a ad (numState ad Ω n) = (n : ℂ) • numState ad Ω n := by
  rw [numState, map_smul, numOp_pow_ad h hΩ, smul_comm]

/-- The zeroth number state is `Ω` itself: for any linear map `ad` on `D` and every `Ω` in `D`,
`numState ad Ω 0 = Ω`. -/
theorem numState_zero (ad : D →ₗ[ℂ] D) (Ω : D) : numState ad Ω 0 = Ω := by
  simp [numState]

/-- `a` kills the number state zero: for any linear maps `a ad` on `D` and `Ω` in `D` with
`a Ω = 0`, `a (numState ad Ω 0) = 0`. -/
theorem a_numState_zero {a ad : D →ₗ[ℂ] D} {Ω : D} (hΩ : a Ω = 0) :
    a (numState ad Ω 0) = 0 := by
  rw [numState_zero, hΩ]

/-- Lowering a number state: for a ladder pair `a ad` on `D`, `Ω` in `D` with `a Ω = 0`, and every
`n : ℕ`, `a (numState ad Ω (n + 1)) = Real.sqrt (n + 1) • numState ad Ω n`. -/
theorem a_numState_succ {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {Ω : D} (hΩ : a Ω = 0) (n : ℕ) :
    a (numState ad Ω (n + 1)) = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • numState ad Ω n := by
  rw [numState, numState, map_smul, a_pow_ad_succ h hΩ, smul_smul, smul_smul]
  congr 1
  exact_mod_cast coef_lower n

/-- Raising a number state: for any linear map `ad` on `D`, every `Ω` in `D` and every `n : ℕ`,
`ad (numState ad Ω n) = Real.sqrt (n + 1) • numState ad Ω (n + 1)`. -/
theorem ad_numState (ad : D →ₗ[ℂ] D) (Ω : D) (n : ℕ) :
    ad (numState ad Ω n) = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • numState ad Ω (n + 1) := by
  rw [numState, numState, map_smul, ← pow_succ_apply_left, smul_smul]
  congr 1
  exact_mod_cast coef_raise n

/-- Number states are nonzero: for a ladder pair `a ad` on `D`, `Ω` in `D` with `a Ω = 0` and
`‖Ω‖ = 1`, and every `n : ℕ`, `numState ad Ω n ≠ 0`. -/
theorem numState_ne_zero {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {Ω : D} (hΩ : a Ω = 0)
    (hΩ1 : ‖Ω‖ = 1) (n : ℕ) : numState ad Ω n ≠ 0 := by
  intro h0
  have h1 : ‖numState ad Ω n‖ = 1 := (numState_orthonormal h hΩ hΩ1).1 n
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- The eigenvalues of `N` are exactly the natural numbers when a ground state exists. For a
ladder pair `a ad` on `D` and `Ω` in `D` with `a Ω = 0` and `‖Ω‖ = 1`, a complex number `lam`
satisfies `N ψ = lam • ψ` for some nonzero `ψ` in `D` if and only if `lam = n` for some
`n : ℕ`. Here `N = numOp a ad`. -/
theorem eigenvalues_numOp {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {Ω : D} (hΩ : a Ω = 0)
    (hΩ1 : ‖Ω‖ = 1) (lam : ℂ) :
    (∃ ψ : D, ψ ≠ 0 ∧ numOp a ad ψ = lam • ψ) ↔ ∃ n : ℕ, lam = n := by
  constructor
  · rintro ⟨ψ, h0, hψ⟩
    obtain ⟨n, hn, -⟩ := eigenvalue_nat h hψ h0
    exact ⟨n, hn⟩
  · rintro ⟨n, rfl⟩
    exact ⟨numState ad Ω n, numState_ne_zero h hΩ hΩ1 n, numOp_numState h hΩ n⟩

/-! ### The oscillator Hamiltonian -/

/-- The position map `X = Real.sqrt (hbar / (2 m om)) • (a + ad)` on `D` (Mathlib's
`Real.sqrt` is `0` on negative numbers and `x / 0 = 0`; the identities below assume
`0 < m`, `0 < om`, `0 < hbar`). -/
noncomputable def posOp (m om hbar : ℝ) (a ad : D →ₗ[ℂ] D) : D →ₗ[ℂ] D :=
  ((Real.sqrt (hbar / (2 * m * om)) : ℝ) : ℂ) • (a + ad)

/-- The momentum map `P = (I * Real.sqrt (m hbar om / 2)) • (ad - a)` on `D` (Mathlib's
`Real.sqrt` is `0` on negative numbers; the identities below assume `0 < m`, `0 < om`,
`0 < hbar`). -/
noncomputable def momOp (m om hbar : ℝ) (a ad : D →ₗ[ℂ] D) : D →ₗ[ℂ] D :=
  (I * ((Real.sqrt (m * hbar * om / 2) : ℝ) : ℂ)) • (ad - a)

/-- The oscillator Hamiltonian `(hbar * om) • (numOp a ad + (1/2) • 1)` on `D`, that is
`hbar om (N + 1/2)` with `N = numOp a ad`. -/
noncomputable def hamOp (om hbar : ℝ) (a ad : D →ₗ[ℂ] D) : D →ₗ[ℂ] D :=
  ((hbar * om : ℝ) : ℂ) • (numOp a ad + (1 / 2 : ℂ) • 1)

/-- The oscillator levels `oscLevel om hbar n = (n + 1/2) * hbar * om`. -/
noncomputable def oscLevel (om hbar : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1 / 2) * hbar * om

/-- Algebraic core of the Hamiltonian identity. For a ladder pair `a ad` on `D` and complex numbers
`A B c1 c2 E` with `c1 * B ^ 2 = E / 4` and `c2 * A ^ 2 = E / 4`, we have
`c1 • (P ∘ P) + c2 • (X ∘ X) = E • (numOp a ad + (1/2) • 1)` where `X = A • (a + ad)` and
`P = (I * B) • (ad - a)`. -/
theorem ham_identity_core {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) (A B c1 c2 E : ℂ)
    (h1 : c1 * B ^ 2 = E / 4) (h2 : c2 * A ^ 2 = E / 4) :
    c1 • (((I * B) • (ad - a)) ∘ₗ ((I * B) • (ad - a))) + c2 • ((A • (a + ad)) ∘ₗ (A • (a + ad)))
      = E • (numOp a ad + (1 / 2 : ℂ) • 1) := by
  have hI : I ^ 2 = -1 := I_sq
  refine LinearMap.ext fun u => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    map_add, map_sub, map_smul, numOp_apply, Module.End.one_apply, a_ad_apply h]
  match_scalars
  · linear_combination (c1 * B ^ 2) * hI - h1 + h2
  · linear_combination (-2 * c1 * B ^ 2) * hI + 2 * h1 + 2 * h2
  · linear_combination (-c1 * B ^ 2) * hI + h1 + h2
  · linear_combination (c1 * B ^ 2) * hI - h1 + h2

/-- Algebraic core of the canonical commutator. For a ladder pair `a ad` on `D` and complex
numbers `A B c` with `A * B = c / 2`, we have `X ∘ P - P ∘ X = (I * c) • 1` where
`X = A • (a + ad)` and `P = (I * B) • (ad - a)`. -/
theorem comm_identity_core {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) (A B c : ℂ)
    (hAB : A * B = c / 2) :
    (A • (a + ad)) ∘ₗ ((I * B) • (ad - a)) - ((I * B) • (ad - a)) ∘ₗ (A • (a + ad))
      = (I * c) • (1 : D →ₗ[ℂ] D) := by
  refine LinearMap.ext fun u => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    map_add, map_sub, map_smul, Module.End.one_apply, a_ad_apply h]
  match_scalars <;> first | ring1 | linear_combination (2 * I) * hAB

/-- Coefficient facts for the Hamiltonian: for real `m om hbar` with `0 < m`, `0 < om`,
`0 < hbar`, `(1 / (2 m)) * Real.sqrt (m hbar om / 2) ^ 2 = hbar om / 4`. -/
theorem ham_coef_mom {m om hbar : ℝ} (hm : 0 < m) (hom : 0 < om) (hh : 0 < hbar) :
    (1 / (2 * m)) * Real.sqrt (m * hbar * om / 2) ^ 2 = hbar * om / 4 := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- Coefficient facts for the Hamiltonian: for real `m om hbar` with `0 < m`, `0 < om`,
`0 < hbar`, `(m om ^ 2 / 2) * Real.sqrt (hbar / (2 m om)) ^ 2 = hbar om / 4`. -/
theorem ham_coef_pos {m om hbar : ℝ} (hm : 0 < m) (hom : 0 < om) (hh : 0 < hbar) :
    (m * om ^ 2 / 2) * Real.sqrt (hbar / (2 * m * om)) ^ 2 = hbar * om / 4 := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- Coefficient facts for the commutator: for real `m om hbar` with `0 < m`, `0 < om`,
`0 < hbar`, `Real.sqrt (hbar / (2 m om)) * Real.sqrt (m hbar om / 2) = hbar / 2`. -/
theorem comm_coef {m om hbar : ℝ} (hm : 0 < m) (hom : 0 < om) (hh : 0 < hbar) :
    Real.sqrt (hbar / (2 * m * om)) * Real.sqrt (m * hbar * om / 2) = hbar / 2 := by
  rw [← Real.sqrt_mul (by positivity)]
  have h1 : hbar / (2 * m * om) * (m * hbar * om / 2) = (hbar / 2) ^ 2 := by
    field_simp
  rw [h1, Real.sqrt_sq (by positivity)]

/-- The oscillator Hamiltonian in terms of position and momentum. For a ladder pair `a ad` on `D`
and real `m om hbar` with `0 < m`, `0 < om`, `0 < hbar`, as linear maps on `D`,
`(1 / (2 m)) • (P ∘ P) + (m om ^ 2 / 2) • (X ∘ X) = hamOp om hbar a ad` where
`X = posOp m om hbar a ad` and `P = momOp m om hbar a ad`. -/
theorem hamOp_eq_kinetic_add_potential {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {m om hbar : ℝ}
    (hm : 0 < m) (hom : 0 < om) (hh : 0 < hbar) :
    ((1 / (2 * m) : ℝ) : ℂ) • (momOp m om hbar a ad ∘ₗ momOp m om hbar a ad)
      + ((m * om ^ 2 / 2 : ℝ) : ℂ) • (posOp m om hbar a ad ∘ₗ posOp m om hbar a ad)
      = hamOp om hbar a ad := by
  have h1 : ((1 / (2 * m) : ℝ) : ℂ) * ((Real.sqrt (m * hbar * om / 2) : ℝ) : ℂ) ^ 2
      = ((hbar * om : ℝ) : ℂ) / 4 := by
    exact_mod_cast ham_coef_mom hm hom hh
  have h2 : ((m * om ^ 2 / 2 : ℝ) : ℂ) * ((Real.sqrt (hbar / (2 * m * om)) : ℝ) : ℂ) ^ 2
      = ((hbar * om : ℝ) : ℂ) / 4 := by
    exact_mod_cast ham_coef_pos hm hom hh
  exact ham_identity_core h _ _ _ _ _ h1 h2

/-- The canonical commutator. For a ladder pair `a ad` on `D` and real `m om hbar` with `0 < m`,
`0 < om`, `0 < hbar`, as linear maps on `D`, `X ∘ P - P ∘ X = (I * hbar) • 1` where
`X = posOp m om hbar a ad` and `P = momOp m om hbar a ad`. -/
theorem posOp_momOp_comm {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {m om hbar : ℝ}
    (hm : 0 < m) (hom : 0 < om) (hh : 0 < hbar) :
    posOp m om hbar a ad ∘ₗ momOp m om hbar a ad - momOp m om hbar a ad ∘ₗ posOp m om hbar a ad
      = (I * (hbar : ℂ)) • (1 : D →ₗ[ℂ] D) := by
  have h1 : ((Real.sqrt (hbar / (2 * m * om)) : ℝ) : ℂ) * ((Real.sqrt (m * hbar * om / 2) : ℝ) : ℂ)
      = (hbar : ℂ) / 2 := by
    exact_mod_cast comm_coef hm hom hh
  exact comm_identity_core h _ _ _ h1

/-- The number states satisfy the energy eigen-equation: for a ladder pair `a ad` on `D`, `Ω` in
`D` with `a Ω = 0`, real `om hbar` and every `n : ℕ`,
`hamOp om hbar a ad (numState ad Ω n) = oscLevel om hbar n • numState ad Ω n`, where
`oscLevel om hbar n = (n + 1/2) * hbar * om`. -/
theorem hamOp_numState {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {Ω : D} (hΩ : a Ω = 0)
    (om hbar : ℝ) (n : ℕ) :
    hamOp om hbar a ad (numState ad Ω n) = ((oscLevel om hbar n : ℝ) : ℂ) • numState ad Ω n := by
  simp only [hamOp, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
    numOp_numState h hΩ n, ← add_smul, smul_smul]
  congr 1
  unfold oscLevel
  push_cast
  ring

/-- The levels are equally spaced: for real `om hbar` and every `n : ℕ`,
`oscLevel om hbar (n + 1) - oscLevel om hbar n = hbar * om`. -/
theorem oscLevel_succ_sub (om hbar : ℝ) (n : ℕ) :
    oscLevel om hbar (n + 1) - oscLevel om hbar n = hbar * om := by
  unfold oscLevel
  push_cast
  ring

/-- The level `n = 0`: for real `om hbar`, `oscLevel om hbar 0 = hbar * om / 2`. -/
theorem oscLevel_zero (om hbar : ℝ) : oscLevel om hbar 0 = hbar * om / 2 := by
  unfold oscLevel
  push_cast
  ring

/-- Energy expectation. If `⟪ad u, v⟫ = ⟪u, a v⟫` for all `u v` in `D`, then for real `om hbar`
and every `ψ` in `D`, `⟪ψ, hamOp om hbar a ad ψ⟫ = hbar om (‖a ψ‖ ^ 2 + ‖ψ‖ ^ 2 / 2)`
(a real number viewed in `ℂ`). -/
theorem inner_hamOp_self {a ad : D →ₗ[ℂ] D} (hadj : ∀ u v : D, ⟪ad u, v⟫_ℂ = ⟪u, a v⟫_ℂ)
    (om hbar : ℝ) (ψ : D) :
    ⟪ψ, hamOp om hbar a ad ψ⟫_ℂ = ((hbar * om * (‖a ψ‖ ^ 2 + ‖ψ‖ ^ 2 / 2) : ℝ) : ℂ) := by
  simp only [hamOp, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
    inner_smul_right, inner_add_right, inner_numOp_self hadj, inner_self_ofReal]
  push_cast
  ring

/-- Lower bound by the ground energy. If `⟪ad u, v⟫ = ⟪u, a v⟫` for all `u v` in `D`, and
`om hbar` are real with `0 < om` and `0 < hbar`, then for every `ψ` in `D`,
`hbar om / 2 * ‖ψ‖ ^ 2 ≤ re ⟪ψ, hamOp om hbar a ad ψ⟫`. -/
theorem re_inner_hamOp_ge {a ad : D →ₗ[ℂ] D} (hadj : ∀ u v : D, ⟪ad u, v⟫_ℂ = ⟪u, a v⟫_ℂ)
    {om hbar : ℝ} (hom : 0 < om) (hh : 0 < hbar) (ψ : D) :
    hbar * om / 2 * ‖ψ‖ ^ 2 ≤ (⟪ψ, hamOp om hbar a ad ψ⟫_ℂ).re := by
  rw [inner_hamOp_self hadj, ofReal_re]
  have h1 : 0 ≤ hbar * om * ‖a ψ‖ ^ 2 := by positivity
  nlinarith [h1]

/-- Equality in the lower bound. If `⟪ad u, v⟫ = ⟪u, a v⟫` for all `u v` in `D`, and `om hbar`
are real with `0 < om` and `0 < hbar`, then for every `ψ` in `D`,
`re ⟪ψ, hamOp om hbar a ad ψ⟫ = hbar om / 2 * ‖ψ‖ ^ 2` if and only if `a ψ = 0`. -/
theorem re_inner_hamOp_eq_iff {a ad : D →ₗ[ℂ] D} (hadj : ∀ u v : D, ⟪ad u, v⟫_ℂ = ⟪u, a v⟫_ℂ)
    {om hbar : ℝ} (hom : 0 < om) (hh : 0 < hbar) (ψ : D) :
    (⟪ψ, hamOp om hbar a ad ψ⟫_ℂ).re = hbar * om / 2 * ‖ψ‖ ^ 2 ↔ a ψ = 0 := by
  rw [inner_hamOp_self hadj, ofReal_re]
  have hc : 0 < hbar * om := mul_pos hh hom
  constructor
  · intro h1
    have h2 : hbar * om * ‖a ψ‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hc.ne'
    · simpa using h3
  · intro h1
    rw [h1, norm_zero]
    ring

/-- The ground energy is the minimum over unit vectors. For a ladder pair `a ad` on `D`, `Ω` in
`D` with `a Ω = 0` and `‖Ω‖ = 1`, and real `om hbar` with `0 < om` and `0 < hbar`, the number
`hbar om / 2` is the least element of the set of values `re ⟪ψ, hamOp om hbar a ad ψ⟫` over all
`ψ` in `D` with `‖ψ‖ = 1`. -/
theorem ground_energy_isLeast {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {Ω : D} (hΩ : a Ω = 0)
    (hΩ1 : ‖Ω‖ = 1) {om hbar : ℝ} (hom : 0 < om) (hh : 0 < hbar) :
    IsLeast {E : ℝ | ∃ ψ : D, ‖ψ‖ = 1 ∧ E = (⟪ψ, hamOp om hbar a ad ψ⟫_ℂ).re} (hbar * om / 2) := by
  refine ⟨⟨Ω, hΩ1, ?_⟩, ?_⟩
  · rw [(re_inner_hamOp_eq_iff h.adj hom hh Ω).mpr hΩ, hΩ1]
    ring
  · rintro E ⟨ψ, hψ1, rfl⟩
    have h1 := re_inner_hamOp_ge h.adj hom hh ψ
    rw [hψ1] at h1
    linarith

/-- The energy spectrum. For a ladder pair `a ad` on `D`, `Ω` in `D` with `a Ω = 0` and
`‖Ω‖ = 1`, and real `om hbar` with `0 < om` and `0 < hbar`, a complex number `E` satisfies
`hamOp om hbar a ad ψ = E • ψ` for some nonzero `ψ` in `D` if and only if
`E = oscLevel om hbar n = (n + 1/2) * hbar * om` for some `n : ℕ`. -/
theorem eigenvalues_hamOp {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) {Ω : D} (hΩ : a Ω = 0)
    (hΩ1 : ‖Ω‖ = 1) {om hbar : ℝ} (hom : 0 < om) (hh : 0 < hbar) (E : ℂ) :
    (∃ ψ : D, ψ ≠ 0 ∧ hamOp om hbar a ad ψ = E • ψ) ↔
      ∃ n : ℕ, E = ((oscLevel om hbar n : ℝ) : ℂ) := by
  constructor
  · rintro ⟨ψ, h0, hψ⟩
    have hc : ((hbar * om : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hh hom).ne'
    have h2 : numOp a ad ψ + (1 / 2 : ℂ) • ψ = (((hbar * om : ℝ) : ℂ)⁻¹ * E) • ψ := by
      rw [mul_smul, ← hψ]
      simp only [hamOp, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply]
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hN : numOp a ad ψ = (((hbar * om : ℝ) : ℂ)⁻¹ * E - 1 / 2) • ψ := by
      rw [sub_smul, ← h2]
      abel
    obtain ⟨n, hn, -⟩ := eigenvalue_nat h hN h0
    refine ⟨n, ?_⟩
    have hE : E = ((hbar * om : ℝ) : ℂ) * ((n : ℂ) + 1 / 2) := by
      rw [← hn, sub_add_cancel, mul_inv_cancel_left₀ hc]
    rw [hE]
    unfold oscLevel
    push_cast
    ring
  · rintro ⟨n, rfl⟩
    exact ⟨numState ad Ω n, numState_ne_zero h hΩ hΩ1 n, hamOp_numState h hΩ om hbar n⟩

/-! ### No finite-dimensional ladder pair -/

/-- For a ladder pair `a ad` on `D`, the commutator of the endomorphisms is the identity:
`a * ad - ad * a = 1` in `Module.End ℂ D`. -/
theorem commutator_eq_one {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad) :
    a * ad - ad * a = (1 : Module.End ℂ D) :=
  LinearMap.ext fun u => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, h.ccr u]

/-- No finite-dimensional representation. If `D` is finite-dimensional over `ℂ` and `a ad` is a
ladder pair on `D`, then every element of `D` is zero. -/
theorem finiteDimensional_forall_eq_zero {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad)
    [FiniteDimensional ℂ D] : ∀ u : D, u = 0 := by
  have h1 : LinearMap.trace ℂ D (a * ad - ad * a) = 0 := by
    rw [map_sub, LinearMap.trace_mul_comm, sub_self]
  rw [commutator_eq_one h, LinearMap.trace_one] at h1
  have h2 : Module.finrank ℂ D = 0 := by exact_mod_cast h1
  exact finrank_zero_iff_forall_zero.mp h2

/-- No finite-dimensional representation, submodule form. If `D` is finite-dimensional over `ℂ`
and `a ad` is a ladder pair on `D`, then `D = ⊥`. -/
theorem finiteDimensional_eq_bot {a ad : D →ₗ[ℂ] D} (h : IsLadder a ad)
    [FiniteDimensional ℂ D] : D = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h1 := finiteDimensional_forall_eq_zero h ⟨x, hx⟩
  simpa using congrArg Subtype.val h1

end Abstract

/-! ### A generic model on the span of an orthonormal sequence -/

section Model

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : ℕ → H}

/-- For every real `x` with `0 ≤ x`, `Real.sqrt x * Real.sqrt x = x` in `ℂ`. -/
theorem ofReal_sqrt_mul_self (x : ℝ) (hx : 0 ≤ x) :
    ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
  rw [← ofReal_mul, Real.mul_self_sqrt hx]

/-- The basis `n ↦ e n` of the span of the range of an orthonormal sequence `e : ℕ → H`. -/
noncomputable def modelBasis (he : Orthonormal ℂ e) :
    Module.Basis ℕ ℂ (Submodule.span ℂ (Set.range e)) :=
  Module.Basis.span he.linearIndependent

/-- For an orthonormal sequence `e : ℕ → H` and every `n : ℕ`, the basis vector
`modelBasis he n`, viewed in `H`, is `e n`. -/
theorem modelBasis_coe (he : Orthonormal ℂ e) (n : ℕ) : (modelBasis he n : H) = e n :=
  Module.Basis.span_apply _ _

/-- For an orthonormal sequence `e : ℕ → H` and all `i j : ℕ`,
`⟪modelBasis he i, modelBasis he j⟫ = if i = j then 1 else 0`. -/
theorem modelBasis_inner (he : Orthonormal ℂ e) (i j : ℕ) :
    ⟪modelBasis he i, modelBasis he j⟫_ℂ = if i = j then 1 else 0 := by
  rw [Submodule.coe_inner, modelBasis_coe, modelBasis_coe]
  exact orthonormal_iff_ite.mp he i j

/-- For an orthonormal sequence `e : ℕ → H` and every `n : ℕ`, the basis vector `modelBasis he n`
has norm one. -/
theorem modelBasis_norm (he : Orthonormal ℂ e) (n : ℕ) : ‖modelBasis he n‖ = 1 := by
  rw [Submodule.coe_norm, modelBasis_coe]
  exact he.1 n

/-- The model annihilation map on the span of an orthonormal sequence `e`: the linear map with
`modelBasis he 0 ↦ 0` and `modelBasis he (n + 1) ↦ Real.sqrt (n + 1) • modelBasis he n`
(defined on the basis as `modelBasis he n ↦ Real.sqrt n • modelBasis he (n - 1)`, natural
subtraction). -/
noncomputable def modelA (he : Orthonormal ℂ e) :
    Submodule.span ℂ (Set.range e) →ₗ[ℂ] Submodule.span ℂ (Set.range e) :=
  (modelBasis he).constr ℂ fun n => ((Real.sqrt (n : ℝ) : ℝ) : ℂ) • modelBasis he (n - 1)

/-- The model creation map on the span of an orthonormal sequence `e`: the linear map with
`modelBasis he n ↦ Real.sqrt (n + 1) • modelBasis he (n + 1)`. -/
noncomputable def modelAd (he : Orthonormal ℂ e) :
    Submodule.span ℂ (Set.range e) →ₗ[ℂ] Submodule.span ℂ (Set.range e) :=
  (modelBasis he).constr ℂ fun n => ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • modelBasis he (n + 1)

/-- For an orthonormal sequence `e : ℕ → H`, `modelA he (modelBasis he 0) = 0`. -/
theorem modelA_basis_zero (he : Orthonormal ℂ e) : modelA he (modelBasis he 0) = 0 := by
  simp [modelA, Module.Basis.constr_basis]

/-- For an orthonormal sequence `e : ℕ → H` and every `n : ℕ`,
`modelA he (modelBasis he (n + 1)) = Real.sqrt (n + 1) • modelBasis he n`. -/
theorem modelA_basis_succ (he : Orthonormal ℂ e) (n : ℕ) :
    modelA he (modelBasis he (n + 1)) = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • modelBasis he n := by
  rw [modelA, Module.Basis.constr_basis, Nat.add_sub_cancel]
  push_cast
  rfl

/-- For an orthonormal sequence `e : ℕ → H` and every `n : ℕ`,
`modelAd he (modelBasis he n) = Real.sqrt (n + 1) • modelBasis he (n + 1)`. -/
theorem modelAd_basis (he : Orthonormal ℂ e) (n : ℕ) :
    modelAd he (modelBasis he n)
      = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • modelBasis he (n + 1) := by
  rw [modelAd, Module.Basis.constr_basis]

/-- For an orthonormal sequence `e : ℕ → H` and every `n : ℕ`,
`modelA he (modelAd he (modelBasis he n)) = (n + 1) • modelBasis he n`. -/
theorem modelA_modelAd_basis (he : Orthonormal ℂ e) (n : ℕ) :
    modelA he (modelAd he (modelBasis he n)) = ((n : ℂ) + 1) • modelBasis he n := by
  rw [modelAd_basis, map_smul, modelA_basis_succ, smul_smul]
  congr 1
  have hs := ofReal_sqrt_mul_self ((n : ℝ) + 1) (by positivity)
  push_cast at hs
  exact hs

/-- For an orthonormal sequence `e : ℕ → H` and every `n : ℕ`,
`modelAd he (modelA he (modelBasis he n)) = n • modelBasis he n`. -/
theorem modelAd_modelA_basis (he : Orthonormal ℂ e) (n : ℕ) :
    modelAd he (modelA he (modelBasis he n)) = (n : ℂ) • modelBasis he n := by
  cases n with
  | zero => simp [modelA_basis_zero]
  | succ k =>
    rw [modelA_basis_succ, map_smul, modelAd_basis, smul_smul]
    congr 1
    have hs := ofReal_sqrt_mul_self ((k : ℝ) + 1) (by positivity)
    push_cast at hs ⊢
    exact hs

/-- Formal adjointness in the model: for an orthonormal sequence `e : ℕ → H` and all `u v` in
the span of the range of `e`, `⟪modelAd he u, v⟫ = ⟪u, modelA he v⟫`. -/
theorem model_adj (he : Orthonormal ℂ e) (u v : Submodule.span ℂ (Set.range e)) :
    ⟪modelAd he u, v⟫_ℂ = ⟪u, modelA he v⟫_ℂ := by
  have key : ∀ i j : ℕ, ⟪modelAd he (modelBasis he i), modelBasis he j⟫_ℂ
      = ⟪modelBasis he i, modelA he (modelBasis he j)⟫_ℂ := by
    intro i j
    rw [modelAd_basis, inner_smul_left, conj_ofReal, modelBasis_inner]
    cases j with
    | zero => simp [modelA_basis_zero]
    | succ k =>
      rw [modelA_basis_succ, inner_smul_right, modelBasis_inner]
      by_cases hik : i = k
      · subst hik
        simp
      · simp [hik]
  have hB : (innerₛₗ ℂ).comp (modelAd he) = (innerₛₗ ℂ).compl₂ (modelA he) :=
    LinearMap.ext_basis (modelBasis he) (modelBasis he) fun i j => by
      simpa using key i j
  have h1 := congrArg (fun F => F u v) hB
  simpa using h1

/-- Canonical commutation relation in the model: for an orthonormal sequence `e : ℕ → H` and
every `u` in the span of the range of `e`,
`modelA he (modelAd he u) - modelAd he (modelA he u) = u`. -/
theorem model_ccr (he : Orthonormal ℂ e) (u : Submodule.span ℂ (Set.range e)) :
    modelA he (modelAd he u) - modelAd he (modelA he u) = u := by
  have hB : modelA he ∘ₗ modelAd he - modelAd he ∘ₗ modelA he = LinearMap.id :=
    (modelBasis he).ext fun n => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        modelA_modelAd_basis, modelAd_modelA_basis]
      module
  have h1 := congrArg (fun F => F u) hB
  simpa using h1

/-- The model is a ladder pair: for an orthonormal sequence `e : ℕ → H`,
`IsLadder (modelA he) (modelAd he)` holds on the span of the range of `e`. -/
theorem model_isLadder (he : Orthonormal ℂ e) : IsLadder (modelA he) (modelAd he) :=
  ⟨model_adj he, model_ccr he⟩

/-- Raised ground state in the model: for an orthonormal sequence `e : ℕ → H` and every `n : ℕ`,
`(modelAd he ^ n) (modelBasis he 0) = Real.sqrt (n !) • modelBasis he n`. -/
theorem modelAd_pow_basis_zero (he : Orthonormal ℂ e) (n : ℕ) :
    (modelAd he ^ n) (modelBasis he 0)
      = ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) • modelBasis he n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ_apply_left, ih, map_smul, modelAd_basis, smul_smul, sqrt_factorial_succ]
    congr 1
    push_cast
    ring

/-- The number states of the model are the basis vectors: for an orthonormal sequence
`e : ℕ → H` and every `n : ℕ`, `numState (modelAd he) (modelBasis he 0) n = modelBasis he n`
(as elements of the span of the range of `e`; `modelBasis he n` is `e n` viewed in `H`). -/
theorem model_numState (he : Orthonormal ℂ e) (n : ℕ) :
    numState (modelAd he) (modelBasis he 0) n = modelBasis he n := by
  have hpos : (0 : ℝ) < Real.sqrt (n.factorial : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
  rw [numState, modelAd_pow_basis_zero, smul_smul, ← ofReal_mul, inv_mul_cancel₀ hpos.ne',
    ofReal_one, one_smul]

/-- The model ground state: for an orthonormal sequence `e : ℕ → H`, the basis vector
`modelBasis he 0` of the span (which is `e 0` in `H`) has norm one and
`modelA he (modelBasis he 0) = 0`. -/
theorem model_ground (he : Orthonormal ℂ e) :
    ‖modelBasis he 0‖ = 1 ∧ modelA he (modelBasis he 0) = 0 :=
  ⟨modelBasis_norm he 0, modelA_basis_zero he⟩

end Model

/-! ### The Fock model on square-summable sequences -/

/-- The unit sequences `fockE n = lp.single 2 n 1` in `lp (fun _ : ℕ => ℂ) 2`. -/
noncomputable def fockE (n : ℕ) : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 n 1

/-- The unit sequences `n ↦ lp.single 2 n 1` are orthonormal in `lp (fun _ : ℕ => ℂ) 2`. -/
theorem fockE_orthonormal : Orthonormal ℂ fockE := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [fockE, fockE, lp.inner_single_left]
  simp [Pi.single_apply]

/-- The Fock annihilation map on the span of the unit sequences of `lp (fun _ : ℕ => ℂ) 2`. -/
noncomputable def fockA :
    Submodule.span ℂ (Set.range fockE) →ₗ[ℂ] Submodule.span ℂ (Set.range fockE) :=
  modelA fockE_orthonormal

/-- The Fock creation map on the span of the unit sequences of `lp (fun _ : ℕ => ℂ) 2`. -/
noncomputable def fockAd :
    Submodule.span ℂ (Set.range fockE) →ₗ[ℂ] Submodule.span ℂ (Set.range fockE) :=
  modelAd fockE_orthonormal

/-- The Fock vacuum `lp.single 2 0 1`, as an element of the span of the unit sequences. -/
noncomputable def fockVac : Submodule.span ℂ (Set.range fockE) := modelBasis fockE_orthonormal 0

/-- The concrete Fock model. On the span `D` of the unit sequences `lp.single 2 n 1` in
`lp (fun _ : ℕ => ℂ) 2`: `IsLadder fockA fockAd` holds; the vacuum `fockVac` has norm one,
satisfies `fockA fockVac = 0` and equals `lp.single 2 0 1` in `lp`; and for every `n : ℕ` the
number state `numState fockAd fockVac n`, viewed in `lp`, is `lp.single 2 n 1`. -/
theorem fock_model :
    IsLadder fockA fockAd ∧ ‖fockVac‖ = 1 ∧ fockA fockVac = 0 ∧
      (fockVac : lp (fun _ : ℕ => ℂ) 2) = lp.single 2 0 1 ∧
      ∀ n : ℕ, (numState fockAd fockVac n : lp (fun _ : ℕ => ℂ) 2) = lp.single 2 n 1 := by
  refine ⟨model_isLadder _, modelBasis_norm _ 0, modelA_basis_zero _, modelBasis_coe _ 0, ?_⟩
  intro n
  rw [fockAd, fockVac, model_numState, modelBasis_coe]
  rfl

/-! ### Summary -/

/-- Summary of the ladder-operator theory. Let `H` be a complex inner product space, `D` a
submodule of `H`, and `a ad` linear maps on `D` forming a ladder pair (`⟪ad u, v⟫ = ⟪u, a v⟫`
and `a (ad u) - ad (a u) = u` for all `u v` in `D`); write `N = numOp a ad = ad ∘ a`. Then:
1. for every `ψ` in `D`, `⟪ψ, N ψ⟫ = ‖a ψ‖ ^ 2`, `N ψ = 0` if and only if `a ψ = 0`, and
   `‖ad ψ‖ ^ 2 = ‖a ψ‖ ^ 2 + ‖ψ‖ ^ 2`;
2. for every `ψ` in `D`, `N (a ψ) - a (N ψ) = - a ψ` and `N (ad ψ) - ad (N ψ) = ad ψ`;
3. for every complex `lam` and `ψ` in `D` with `N ψ = lam • ψ`, `N (a ψ) = (lam - 1) • a ψ`,
   `N (ad ψ) = (lam + 1) • ad ψ` and `‖a ψ‖ ^ 2 = lam.re * ‖ψ‖ ^ 2`;
4. for every complex `lam` and nonzero `ψ` in `D` with `N ψ = lam • ψ`, there is `n : ℕ` with
   `lam = n`, `(a ^ n) ψ ≠ 0` and `(a ^ (n + 1)) ψ = 0`;
5. for every `Ω` in `D` with `a Ω = 0` and `‖Ω‖ = 1`, the number states
   `numState ad Ω n = (Real.sqrt (n !))⁻¹ • (ad ^ n) Ω` form an orthonormal family in `D`, satisfy
   `N (numState ad Ω n) = n • numState ad Ω n`,
   `a (numState ad Ω (n + 1)) = Real.sqrt (n + 1) • numState ad Ω n`, `a (numState ad Ω 0) = 0`,
   `ad (numState ad Ω n) = Real.sqrt (n + 1) • numState ad Ω (n + 1)`, and a complex `lam` is an
   eigenvalue of `N` on `D` (some nonzero `ψ` in `D` has `N ψ = lam • ψ`) if and only if
   `lam = n` for some `n : ℕ`;
6. for all real `m om hbar` with `0 < m`, `0 < om`, `0 < hbar`, with `X = posOp m om hbar a ad`,
   `P = momOp m om hbar a ad` and `Hosc = hamOp om hbar a ad`:
   `(1 / (2 m)) • (P ∘ P) + (m om ^ 2 / 2) • (X ∘ X) = Hosc`, `X ∘ P - P ∘ X = (I * hbar) • 1`,
   `hbar om / 2 * ‖ψ‖ ^ 2 ≤ re ⟪ψ, Hosc ψ⟫` for every `ψ` in `D`, and for every `Ω` in `D` with
   `a Ω = 0` and `‖Ω‖ = 1`: `Hosc (numState ad Ω n) = oscLevel om hbar n • numState ad Ω n`
   for every `n : ℕ` (where `oscLevel om hbar n = (n + 1/2) hbar om`), the value `hbar om / 2`
   is the least value of `re ⟪ψ, Hosc ψ⟫` over unit vectors `ψ` of `D`, and a complex `E`
   satisfies `Hosc ψ = E • ψ` for some nonzero `ψ` in `D` if and only if
   `E = oscLevel om hbar n` for some `n : ℕ`;
7. for all real `om hbar` and every `n : ℕ`, `oscLevel om hbar (n + 1) - oscLevel om hbar n =
   hbar * om`, and `oscLevel om hbar 0 = hbar * om / 2`;
8. if `D` is finite-dimensional over `ℂ`, then `D = ⊥`;
9. for every orthonormal sequence `e : ℕ → H`, the model maps `modelA he`, `modelAd he` on the
   span of the range of `e` form a ladder pair, the basis vector `modelBasis he 0` (which is `e 0`
   in `H`) has norm one and is killed by `modelA he`, and the number states built from it are the
   basis vectors `modelBasis he n` (which are `e n` in `H`);
10. on the span of the unit sequences of `lp (fun _ : ℕ => ℂ) 2`, `IsLadder fockA fockAd` holds,
   `‖fockVac‖ = 1`, `fockA fockVac = 0`, and for every `n : ℕ` the number state
   `numState fockAd fockVac n`, viewed in `lp`, is `lp.single 2 n 1`. -/
theorem ladder_summary (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (a ad : D →ₗ[ℂ] D) (h : IsLadder a ad) :
    (∀ ψ : D, ⟪ψ, numOp a ad ψ⟫_ℂ = ((‖a ψ‖ ^ 2 : ℝ) : ℂ) ∧ (numOp a ad ψ = 0 ↔ a ψ = 0) ∧
        ‖ad ψ‖ ^ 2 = ‖a ψ‖ ^ 2 + ‖ψ‖ ^ 2) ∧
    (∀ ψ : D, numOp a ad (a ψ) - a (numOp a ad ψ) = - a ψ ∧
        numOp a ad (ad ψ) - ad (numOp a ad ψ) = ad ψ) ∧
    (∀ (lam : ℂ) (ψ : D), numOp a ad ψ = lam • ψ →
        numOp a ad (a ψ) = (lam - 1) • a ψ ∧ numOp a ad (ad ψ) = (lam + 1) • ad ψ ∧
        ‖a ψ‖ ^ 2 = lam.re * ‖ψ‖ ^ 2) ∧
    (∀ (lam : ℂ) (ψ : D), ψ ≠ 0 → numOp a ad ψ = lam • ψ →
        ∃ n : ℕ, lam = n ∧ (a ^ n) ψ ≠ 0 ∧ (a ^ (n + 1)) ψ = 0) ∧
    (∀ Ω : D, a Ω = 0 → ‖Ω‖ = 1 →
        Orthonormal ℂ (fun n : ℕ => numState ad Ω n) ∧
        (∀ n : ℕ, numOp a ad (numState ad Ω n) = (n : ℂ) • numState ad Ω n) ∧
        (∀ n : ℕ, a (numState ad Ω (n + 1))
          = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • numState ad Ω n) ∧
        a (numState ad Ω 0) = 0 ∧
        (∀ n : ℕ, ad (numState ad Ω n)
          = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • numState ad Ω (n + 1)) ∧
        (∀ lam : ℂ, (∃ ψ : D, ψ ≠ 0 ∧ numOp a ad ψ = lam • ψ) ↔ ∃ n : ℕ, lam = n)) ∧
    (∀ m om hbar : ℝ, 0 < m → 0 < om → 0 < hbar →
        ((1 / (2 * m) : ℝ) : ℂ) • (momOp m om hbar a ad ∘ₗ momOp m om hbar a ad)
          + ((m * om ^ 2 / 2 : ℝ) : ℂ) • (posOp m om hbar a ad ∘ₗ posOp m om hbar a ad)
          = hamOp om hbar a ad ∧
        posOp m om hbar a ad ∘ₗ momOp m om hbar a ad
          - momOp m om hbar a ad ∘ₗ posOp m om hbar a ad = (I * (hbar : ℂ)) • (1 : D →ₗ[ℂ] D) ∧
        (∀ ψ : D, hbar * om / 2 * ‖ψ‖ ^ 2 ≤ (⟪ψ, hamOp om hbar a ad ψ⟫_ℂ).re) ∧
        (∀ Ω : D, a Ω = 0 → ‖Ω‖ = 1 →
          (∀ n : ℕ, hamOp om hbar a ad (numState ad Ω n)
            = ((oscLevel om hbar n : ℝ) : ℂ) • numState ad Ω n) ∧
          IsLeast {E : ℝ | ∃ ψ : D, ‖ψ‖ = 1 ∧ E = (⟪ψ, hamOp om hbar a ad ψ⟫_ℂ).re}
            (hbar * om / 2) ∧
          (∀ E : ℂ, (∃ ψ : D, ψ ≠ 0 ∧ hamOp om hbar a ad ψ = E • ψ) ↔
            ∃ n : ℕ, E = ((oscLevel om hbar n : ℝ) : ℂ)))) ∧
    (∀ (om hbar : ℝ) (n : ℕ), oscLevel om hbar (n + 1) - oscLevel om hbar n = hbar * om ∧
        oscLevel om hbar 0 = hbar * om / 2) ∧
    (FiniteDimensional ℂ D → D = ⊥) ∧
    (∀ (e : ℕ → H) (he : Orthonormal ℂ e),
        IsLadder (modelA he) (modelAd he) ∧ (modelBasis he 0 : H) = e 0 ∧
        ‖modelBasis he 0‖ = 1 ∧ modelA he (modelBasis he 0) = 0 ∧
        ∀ n : ℕ, numState (modelAd he) (modelBasis he 0) n = modelBasis he n ∧
          (modelBasis he n : H) = e n) ∧
    (IsLadder fockA fockAd ∧ ‖fockVac‖ = 1 ∧ fockA fockVac = 0 ∧
      ∀ n : ℕ, (numState fockAd fockVac n : lp (fun _ : ℕ => ℂ) 2) = lp.single 2 n 1) := by
  refine ⟨fun ψ => ⟨inner_numOp_self h.adj ψ, numOp_eq_zero_iff h.adj ψ, norm_ad_sq h ψ⟩,
    fun ψ => ⟨numOp_a_comm h ψ, numOp_ad_comm h ψ⟩,
    fun lam ψ hψ => ⟨numOp_a_of_eigen h hψ, numOp_ad_of_eigen h hψ,
      (norm_a_sq_of_eigen h.adj hψ).1⟩,
    fun lam ψ h0 hψ => eigenvalue_nat h hψ h0,
    fun Ω hΩ hΩ1 => ⟨numState_orthonormal h hΩ hΩ1, numOp_numState h hΩ, a_numState_succ h hΩ,
      a_numState_zero hΩ, ad_numState ad Ω, eigenvalues_numOp h hΩ hΩ1⟩,
    fun m om hbar hm hom hh => ⟨hamOp_eq_kinetic_add_potential h hm hom hh,
      posOp_momOp_comm h hm hom hh, re_inner_hamOp_ge h.adj hom hh,
      fun Ω hΩ hΩ1 => ⟨hamOp_numState h hΩ om hbar, ground_energy_isLeast h hΩ hΩ1 hom hh,
        eigenvalues_hamOp h hΩ hΩ1 hom hh⟩⟩,
    fun om hbar n => ⟨oscLevel_succ_sub om hbar n, oscLevel_zero om hbar⟩,
    fun _ => finiteDimensional_eq_bot h,
    fun e he => ⟨model_isLadder he, modelBasis_coe he 0, modelBasis_norm he 0,
      modelA_basis_zero he, fun n => ⟨model_numState he n, modelBasis_coe he n⟩⟩, ?_⟩
  obtain ⟨h1, h2, h3, -, h5⟩ := fock_model
  exact ⟨h1, h2, h3, h5⟩

end W22Q0059

end Part_P3_Ladder

section Part_P3b_LadderL2

namespace W22Q0059

open Complex MeasureTheory Filter
open scoped InnerProductSpace

/-! ## The concrete `L²(ℝ)` realization of the ladder pair -/

/-- The Hermite functions of scale `a > 0` are orthonormal in `L²(ℝ)`. -/
theorem hermL2_orthonormal {a : ℝ} (ha : 0 < a) : Orthonormal ℂ (W22Q0058.hermL2 a) :=
  W22Q0058.orthonormal_hermL2 ha

/-- **The `L²(ℝ)` oscillator model satisfies the ladder relations.** For `0 < a`, on the span
`D` of the Hermite functions `ψ_n = hermL2 a n` in `L²(ℝ)`, the model maps `A = modelA` and
`A† = modelAd` (with `A ψ_0 = 0`, `A ψ_{n+1} = √(n+1) ψ_n`, `A† ψ_n = √(n+1) ψ_{n+1}`) form a ladder
pair (`IsLadder`: formal adjoints with `A A† - A† A = 1` on `D`); `ψ_0` has norm one and
`A ψ_0 = 0`, and the number states built from `ψ_0` are the `ψ_n`. -/
theorem l2_model {a : ℝ} (ha : 0 < a) :
    IsLadder (modelA (hermL2_orthonormal ha)) (modelAd (hermL2_orthonormal ha)) ∧
      ‖modelBasis (hermL2_orthonormal ha) 0‖ = 1 ∧
      modelA (hermL2_orthonormal ha) (modelBasis (hermL2_orthonormal ha) 0) = 0 ∧
      ∀ n : ℕ, ((numState (modelAd (hermL2_orthonormal ha)) (modelBasis (hermL2_orthonormal ha) 0) n :
        Submodule.span ℂ (Set.range (W22Q0058.hermL2 a))) : Lp ℂ 2 (volume : Measure ℝ)) =
          W22Q0058.hermL2 a n := by
  refine ⟨model_isLadder _, (model_ground _).1, (model_ground _).2, fun n => ?_⟩
  rw [model_numState, modelBasis_coe]

/-- **The abstract annihilation map is the differential operator.** For `0 < a` and `n ∈ ℕ`,
`modelA ψ_{n+1}` is, as an element of `L²(ℝ)`, almost everywhere equal to
`x ↦ (aOp a ψ_{n+1})(x) = (a x ψ_{n+1}(x) + a⁻¹ ψ_{n+1}'(x)) / √2`; moreover `aOp a ψ_0 = 0`
(everywhere) and `modelA ψ_0 = 0`. -/
theorem l2_model_ann_eq_diff {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ((modelA (hermL2_orthonormal ha) (modelBasis (hermL2_orthonormal ha) (n + 1)) :
        Submodule.span ℂ (Set.range (W22Q0058.hermL2 a))) : ℝ → ℂ) =ᵐ[volume]
      (fun x => (W22Q0058.aOp a (W22Q0058.hermFun a (n + 1)) x : ℂ)) ∧
    W22Q0058.aOp a (W22Q0058.hermFun a 0) = 0 ∧
      modelA (hermL2_orthonormal ha) (modelBasis (hermL2_orthonormal ha) 0) = 0 := by
  refine ⟨?_, W22Q0058.aOp_hermFun_zero ha, modelA_basis_zero _⟩
  rw [modelA_basis_succ, Submodule.coe_smul, modelBasis_coe, W22Q0058.aOp_hermFun_succ ha n]
  filter_upwards [Lp.coeFn_smul (((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) (W22Q0058.hermL2 a n),
    W22Q0058.hermL2_ae a n] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  push_cast
  ring

/-- **The abstract creation map is the differential operator.** For `0 < a` and `n ∈ ℕ`,
`modelAd ψ_n` is, as an element of `L²(ℝ)`, almost everywhere equal to
`x ↦ (adOp a ψ_n)(x) = (a x ψ_n(x) - a⁻¹ ψ_n'(x)) / √2`. -/
theorem l2_model_cre_eq_diff {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ((modelAd (hermL2_orthonormal ha) (modelBasis (hermL2_orthonormal ha) n) :
        Submodule.span ℂ (Set.range (W22Q0058.hermL2 a))) : ℝ → ℂ) =ᵐ[volume]
      (fun x => (W22Q0058.adOp a (W22Q0058.hermFun a n) x : ℂ)) := by
  rw [modelAd_basis, Submodule.coe_smul, modelBasis_coe, W22Q0058.adOp_hermFun ha n]
  filter_upwards [Lp.coeFn_smul (((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)) (W22Q0058.hermL2 a (n + 1)),
    W22Q0058.hermL2_ae a (n + 1)] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  push_cast
  ring

/-- **The abstract Hamiltonian is the Schrodinger operator.** For `0 < m, om, ħ`, `n ∈ ℕ` and
the scale `α = alphaOsc m om ħ = √(m om/ħ)`: the model Hamiltonian
`hamOp om ħ = ħ om (modelAd ∘ modelA + 1/2)` maps `ψ_n = hermL2 α n` to `(n + 1/2) ħ om ψ_n`, and this
element of `L²(ℝ)` is almost everywhere equal to
`x ↦ -(ħ^2/(2m)) ψ_n''(x) + (m om^2/2) x^2 ψ_n(x)` (`W22Q0058.hamOp`). -/
theorem l2_model_ham_eq_diff {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (n : ℕ) :
    let he := hermL2_orthonormal (W22Q0058.alphaOsc_pos hm hom hħ)
    hamOp om ħ (modelA he) (modelAd he) (modelBasis he n) =
        ((oscLevel om ħ n : ℝ) : ℂ) • modelBasis he n ∧
      ((hamOp om ħ (modelA he) (modelAd he) (modelBasis he n) :
          Submodule.span ℂ (Set.range (W22Q0058.hermL2 (W22Q0058.alphaOsc m om ħ)))) : ℝ → ℂ)
        =ᵐ[volume] fun x =>
          (W22Q0058.hamOp m om ħ (W22Q0058.hermFun (W22Q0058.alphaOsc m om ħ) n) x : ℂ) := by
  intro he
  have h1 : hamOp om ħ (modelA he) (modelAd he) (modelBasis he n) =
      ((oscLevel om ħ n : ℝ) : ℂ) • modelBasis he n := by
    have h := hamOp_numState (model_isLadder he) (model_ground he).2 om ħ n
    rwa [model_numState] at h
  refine ⟨h1, ?_⟩
  rw [h1, Submodule.coe_smul, modelBasis_coe]
  filter_upwards [Lp.coeFn_smul (((oscLevel om ħ n : ℝ) : ℂ))
    (W22Q0058.hermL2 (W22Q0058.alphaOsc m om ħ) n),
    W22Q0058.hermL2_ae (W22Q0058.alphaOsc m om ħ) n] with x h2 h3
  rw [h2, Pi.smul_apply, h3, smul_eq_mul,
    show W22Q0058.hamOp m om ħ (W22Q0058.hermFun (W22Q0058.alphaOsc m om ħ) n) x =
      ((n : ℝ) + 1 / 2) * ħ * om * W22Q0058.hermFun (W22Q0058.alphaOsc m om ħ) n x from
      W22Q0058.psiOsc_ode hm hom hħ n x, oscLevel]
  push_cast
  ring

/-- **The Hermite-basis unitary on the model.** For `0 < a` and `n ∈ ℕ`, the unitary
`U = (hermBasis ha).repr : L²(ℝ) → ℓ²(ℕ)` sends `ψ_n = hermL2 a n` to `lp.single 2 n 1`, sends
`modelA ψ_{n+1}` to `√(n+1) • lp.single 2 n 1`, and sends `modelAd ψ_n` to
`√(n+1) • lp.single 2 (n+1) 1`. -/
theorem l2_fock_unitary {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (W22Q0058.hermBasis ha).repr (W22Q0058.hermL2 a n) = lp.single 2 n 1 ∧
    (W22Q0058.hermBasis ha).repr
        ((modelA (hermL2_orthonormal ha) (modelBasis (hermL2_orthonormal ha) (n + 1)) :
          Submodule.span ℂ (Set.range (W22Q0058.hermL2 a))) : Lp ℂ 2 (volume : Measure ℝ)) =
      ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • lp.single 2 n 1 ∧
    (W22Q0058.hermBasis ha).repr
        ((modelAd (hermL2_orthonormal ha) (modelBasis (hermL2_orthonormal ha) n) :
          Submodule.span ℂ (Set.range (W22Q0058.hermL2 a))) : Lp ℂ 2 (volume : Measure ℝ)) =
      ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • lp.single 2 (n + 1) 1 := by
  have hself : ∀ k, (W22Q0058.hermBasis ha).repr (W22Q0058.hermL2 a k) = lp.single 2 k 1 := by
    intro k
    rw [← W22Q0058.coe_hermBasis ha]
    exact (W22Q0058.hermBasis ha).repr_self k
  refine ⟨hself n, ?_, ?_⟩
  · rw [modelA_basis_succ, Submodule.coe_smul, modelBasis_coe, map_smul, hself]
  · rw [modelAd_basis, Submodule.coe_smul, modelBasis_coe, map_smul, hself]

end W22Q0059

end Part_P3b_LadderL2

section Part_P4a_CoherentFock

namespace W22Q0047


open Complex

/-! ### Fock-basis amplitudes, ladder operators, the oscillator Hamiltonian -/

/-- Annihilation operator on number-basis amplitudes `c : ℕ → ℂ`:
`(annihilate c) n = √(n+1) * c (n+1)` (real square root, cast to `ℂ`). -/
noncomputable def annihilate (c : ℕ → ℂ) : ℕ → ℂ :=
  fun n => ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * c (n + 1)

/-- Creation operator on number-basis amplitudes: `(create c) 0 = 0` and
`(create c) (n+1) = √(n+1) * c n`. -/
noncomputable def create (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * c n

/-- Number operator `N = a† a` on amplitudes. -/
noncomputable def number (c : ℕ → ℂ) : ℕ → ℂ := create (annihilate c)

/-- Oscillator Hamiltonian on amplitudes: `(ham ħ ω c) n = ħ ω (n + 1/2) c n`. -/
noncomputable def ham (ħ ω : ℝ) (c : ℕ → ℂ) : ℕ → ℂ :=
  fun n => (ħ : ℂ) * ω * ((n : ℂ) + 1 / 2) * c n

/-- The pairing `ip c d = ∑' n, conj (c n) * d n` (Mathlib's `tsum`, which is `0` when the series
is not summable; every value computed below comes with a `HasSum` statement). -/
noncomputable def ip (c d : ℕ → ℂ) : ℂ := ∑' n, (starRingEnd ℂ) (c n) * d n

/-- Coherent state amplitudes: `coh α n = exp (-‖α‖^2 / 2) * α^n / √(n!)`. -/
noncomputable def coh (α : ℂ) (n : ℕ) : ℂ :=
  ((Real.exp (-‖α‖ ^ 2 / 2) : ℝ) : ℂ) * α ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)

/-- The same amplitudes with the complex exponential: `coh α n = cexp (-‖α‖^2 / 2) * α^n / √(n!)`. -/
theorem coh_eq_cexp (α : ℂ) (n : ℕ) :
    coh α n = cexp (-((‖α‖ : ℂ) ^ 2) / 2) * α ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) := by
  simp [coh, Complex.ofReal_exp]

/-- `√(n+1) * √(n+1) = n + 1` in `ℂ` (real square root cast to `ℂ`), for every `n : ℕ`. -/
theorem sqrt_succ_mul_self (n : ℕ) :
    ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) = (n : ℂ) + 1 := by
  rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  ring

/-- `√(n+1) ≠ 0` in `ℂ`, for every `n : ℕ`. -/
theorem sqrt_succ_ne_zero (n : ℕ) : ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
  rw [ofReal_ne_zero]
  positivity

/-- `√(n!) * √(n!) = n!` in `ℂ`, for every `n : ℕ`. -/
theorem sqrt_fact_mul_self (n : ℕ) :
    ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)
      = (n.factorial : ℂ) := by
  rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  rfl

/-- `√(n!) ≠ 0` in `ℂ`, for every `n : ℕ`. -/
theorem sqrt_fact_ne_zero (n : ℕ) : ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
  rw [ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr (by exact_mod_cast n.factorial_pos)).ne'

/-- `√((n+1)!) = √(n+1) * √(n!)` in `ℂ`, for every `n : ℕ`. -/
theorem sqrt_fact_succ (n : ℕ) :
    ((Real.sqrt ((n + 1).factorial : ℝ) : ℝ) : ℂ)
      = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) := by
  rw [← ofReal_mul, Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  push_cast
  rfl

/-- Complex conjugation fixes the cast of a real square root. -/
theorem conj_sqrt (x : ℝ) : (starRingEnd ℂ) ((Real.sqrt x : ℝ) : ℂ) = ((Real.sqrt x : ℝ) : ℂ) :=
  conj_ofReal _

/-- The number operator acts as `(number c) n = n * c n` for every sequence `c : ℕ → ℂ`. -/
theorem number_apply (c : ℕ → ℂ) (n : ℕ) : number c n = n * c n := by
  cases n with
  | zero => simp [number, create]
  | succ k =>
    simp only [number, create, annihilate]
    rw [← mul_assoc, sqrt_succ_mul_self]
    push_cast
    ring

/-- `H = ħ ω (N + 1/2)`: for every sequence `c`, `ham ħ ω c n = ħ ω (number c n + c n / 2)`. -/
theorem ham_eq_number (ħ ω : ℝ) (c : ℕ → ℂ) :
    ham ħ ω c = fun n => (ħ : ℂ) * ω * (number c n + (1 / 2 : ℂ) * c n) := by
  funext n
  rw [number_apply]
  simp only [ham]
  ring

/-! ### Normalization, overlaps, square summability -/

/-- Exponential series: `∑ n, z^n / n! = cexp z` (convergent) for every `z : ℂ`. -/
theorem hasSum_exp_series (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (cexp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp ℂ z

/-- Termwise overlap: `conj (coh α n) * coh β n = exp(-‖α‖^2/2) exp(-‖β‖^2/2) (conj α β)^n / n!`. -/
theorem conj_coh_mul_coh (α β : ℂ) (n : ℕ) :
    (starRingEnd ℂ) (coh α n) * coh β n
      = ((Real.exp (-‖α‖ ^ 2 / 2) * Real.exp (-‖β‖ ^ 2 / 2) : ℝ) : ℂ)
          * (((starRingEnd ℂ) α * β) ^ n / (n.factorial : ℂ)) := by
  simp only [coh, map_div₀, map_mul, map_pow, conj_ofReal]
  rw [← sqrt_fact_mul_self n]
  have h := sqrt_fact_ne_zero n
  field_simp
  push_cast
  ring

/-- Overlap of two coherent states, as a convergent series:
`∑ n, conj (coh α n) * coh β n = cexp (-(‖α‖^2 + ‖β‖^2)/2 + conj α * β)`, for all `α β : ℂ`. -/
theorem hasSum_ip_coh (α β : ℂ) :
    HasSum (fun n => (starRingEnd ℂ) (coh α n) * coh β n)
      (cexp (-((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) / 2 + (starRingEnd ℂ) α * β)) := by
  have h := (hasSum_exp_series ((starRingEnd ℂ) α * β)).mul_left
    (((Real.exp (-‖α‖ ^ 2 / 2) * Real.exp (-‖β‖ ^ 2 / 2) : ℝ) : ℂ))
  convert h using 1
  · funext n
    exact conj_coh_mul_coh α β n
  · rw [Complex.exp_add]
    congr 1
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring

/-- Overlap formula: `ip (coh α) (coh β) = cexp (-(‖α‖^2 + ‖β‖^2)/2 + conj α * β)` for all `α β`. -/
theorem ip_coh (α β : ℂ) :
    ip (coh α) (coh β) = cexp (-((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) / 2 + (starRingEnd ℂ) α * β) :=
  (hasSum_ip_coh α β).tsum_eq

/-- The overlap exponent at `β = α` vanishes: `cexp (-(‖α‖^2 + ‖α‖^2)/2 + conj α * α) = 1`. -/
theorem exp_self_overlap (α : ℂ) :
    cexp (-((‖α‖ ^ 2 + ‖α‖ ^ 2 : ℝ) : ℂ) / 2 + (starRingEnd ℂ) α * α) = 1 := by
  rw [Complex.conj_mul']
  convert Complex.exp_zero using 2
  push_cast
  ring

/-- Normalization as a convergent series: `∑ n, conj (coh α n) * coh α n = 1` for every `α`. -/
theorem hasSum_ip_coh_self (α : ℂ) :
    HasSum (fun n => (starRingEnd ℂ) (coh α n) * coh α n) 1 := by
  have h := hasSum_ip_coh α α
  rwa [exp_self_overlap] at h

/-- Unit norm: `ip (coh α) (coh α) = 1` for every `α : ℂ`. -/
theorem ip_coh_self (α : ℂ) : ip (coh α) (coh α) = 1 :=
  (hasSum_ip_coh_self α).tsum_eq

/-- `∑ n, ‖coh α n‖^2 = 1` as a convergent real series, for every `α : ℂ`. -/
theorem hasSum_norm_sq_coh (α : ℂ) : HasSum (fun n => ‖coh α n‖ ^ 2) 1 := by
  rw [← Complex.hasSum_ofReal]
  convert hasSum_ip_coh_self α using 1
  · funext n
    rw [Complex.conj_mul']
    push_cast
    rfl

/-- Coherent amplitudes are square summable: `Memℓp (coh α) 2` for every `α : ℂ`. -/
theorem memℓp_coh (α : ℂ) : Memℓp (coh α) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (hasSum_norm_sq_coh α).summable

/-- The coherent state as an element of `ℓ²(ℕ, ℂ)`. -/
noncomputable def cohLp (α : ℂ) : lp (fun _ : ℕ => ℂ) 2 := ⟨coh α, memℓp_coh α⟩

/-- In `ℓ²(ℕ, ℂ)` the coherent state has norm `1`, for every `α : ℂ`. -/
theorem norm_cohLp (α : ℂ) : ‖cohLp α‖ = 1 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  change (∑' i, ‖coh α i‖ ^ 2) ^ (1 / (2 : ℝ)) = 1
  rw [(hasSum_norm_sq_coh α).tsum_eq, Real.one_rpow]

/-- In `ℓ²(ℕ, ℂ)` (inner product conjugate-linear in the first slot),
`⟪cohLp α, cohLp β⟫ = cexp (-(‖α‖^2 + ‖β‖^2)/2 + conj α * β)` for all `α β : ℂ`. -/
theorem inner_cohLp (α β : ℂ) :
    inner ℂ (cohLp α) (cohLp β)
      = cexp (-((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) / 2 + (starRingEnd ℂ) α * β) := by
  rw [lp.inner_eq_tsum]
  simp only [RCLike.inner_apply]
  change ∑' i, coh β i * (starRingEnd ℂ) (coh α i) = _
  simp_rw [mul_comm (coh β _)]
  exact (hasSum_ip_coh α β).tsum_eq

/-- Overlap modulus: `‖ip (coh α) (coh β)‖^2 = exp (-‖α - β‖^2)` for all `α β : ℂ`. -/
theorem norm_sq_ip_coh (α β : ℂ) :
    ‖ip (coh α) (coh β)‖ ^ 2 = Real.exp (-‖α - β‖ ^ 2) := by
  rw [ip_coh, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  have e : (-((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) / 2 + (starRingEnd ℂ) α * β).re
      = -(‖α‖ ^ 2 + ‖β‖ ^ 2) / 2 + (α.re * β.re + α.im * β.im) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re,
      Complex.div_ofNat_re, Complex.ofReal_re]
    ring
  rw [e]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  push_cast
  ring

/-! ### Annihilation eigenstates -/

/-- Eigen-equation: `annihilate (coh α) = α • coh α` for every `α : ℂ`. -/
theorem annihilate_coh (α : ℂ) : annihilate (coh α) = α • coh α := by
  funext n
  simp only [annihilate, coh, Pi.smul_apply, smul_eq_mul]
  rw [sqrt_fact_succ]
  have h1 := sqrt_succ_ne_zero n
  have h2 := sqrt_fact_ne_zero n
  field_simp
  ring

/-- Any sequence `c : ℕ → ℂ` with `annihilate c = α • c` has `c n = c 0 * α^n / √(n!)`
(no summability is assumed). -/
theorem coeff_of_annihilate_eq {α : ℂ} {c : ℕ → ℂ} (h : annihilate c = α • c) (n : ℕ) :
    c n = c 0 * α ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := congrFun h k
    simp only [annihilate, Pi.smul_apply, smul_eq_mul] at hk
    have h1 := sqrt_succ_ne_zero k
    have h2 := sqrt_fact_ne_zero k
    have hc : c (k + 1) = α * c k / ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) := by
      rw [eq_div_iff h1, mul_comm]
      exact hk
    rw [hc, ih, sqrt_fact_succ]
    field_simp
    ring

/-- Every sequence `c : ℕ → ℂ` with `annihilate c = α • c` is the multiple
`(c 0 * exp (‖α‖^2/2)) • coh α` of the coherent state (no summability is assumed). -/
theorem smul_coh_of_annihilate_eq {α : ℂ} {c : ℕ → ℂ} (h : annihilate c = α • c) :
    c = (c 0 * ((Real.exp (‖α‖ ^ 2 / 2) : ℝ) : ℂ)) • coh α := by
  funext n
  rw [coeff_of_annihilate_eq h n]
  simp only [coh, Pi.smul_apply, smul_eq_mul]
  have hE : ((Real.exp (‖α‖ ^ 2 / 2) : ℝ) : ℂ) * ((Real.exp (-‖α‖ ^ 2 / 2) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, show ‖α‖ ^ 2 / 2 + -‖α‖ ^ 2 / 2 = 0 by ring, Real.exp_zero,
      ofReal_one]
  calc c 0 * α ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)
      = c 0 * (((Real.exp (‖α‖ ^ 2 / 2) : ℝ) : ℂ) * ((Real.exp (-‖α‖ ^ 2 / 2) : ℝ) : ℂ))
          * α ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) := by rw [hE, mul_one]
    _ = _ := by ring

/-- Uniqueness of normalized annihilation eigenstates: if `c : ℕ → ℂ` satisfies
`annihilate c = α • c` and `∑' n, ‖c n‖^2 = 1` (a `tsum` equal to `1`, so the series converges),
then `c = u • coh α` for some `u : ℂ` with `‖u‖ = 1`. -/
theorem unit_eigen_eq_smul_coh {α : ℂ} {c : ℕ → ℂ} (h : annihilate c = α • c)
    (hn : ∑' n, ‖c n‖ ^ 2 = 1) : ∃ u : ℂ, ‖u‖ = 1 ∧ c = u • coh α := by
  have hc := smul_coh_of_annihilate_eq h
  set u := c 0 * ((Real.exp (‖α‖ ^ 2 / 2) : ℝ) : ℂ) with hu
  refine ⟨u, ?_, hc⟩
  have key : ∀ n, ‖c n‖ ^ 2 = ‖u‖ ^ 2 * ‖coh α n‖ ^ 2 := by
    intro n
    rw [congrFun hc n, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  simp_rw [key] at hn
  rw [tsum_mul_left, (hasSum_norm_sq_coh α).tsum_eq, mul_one] at hn
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).mp hn

/-! ### Time evolution -/

/-- Oscillator evolution of amplitudes: `evolve ω t c n = cexp (-I ω (n + 1/2) t) * c n`. -/
noncomputable def evolve (ω t : ℝ) (c : ℕ → ℂ) : ℕ → ℂ :=
  fun n => cexp (-I * ω * ((n : ℂ) + 1 / 2) * t) * c n

/-- Each evolved amplitude has time derivative `-I ω (n + 1/2) * evolve ω t c n`
(any `ω t : ℝ`, any `c : ℕ → ℂ`). -/
theorem hasDerivAt_evolve (ω : ℝ) (c : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => evolve ω s c n) (-I * ω * ((n : ℂ) + 1 / 2) * evolve ω t c n) t := by
  have h1 : HasDerivAt (fun s : ℝ => -I * ω * ((n : ℂ) + 1 / 2) * (s : ℂ))
      (-I * ω * ((n : ℂ) + 1 / 2)) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-I * ω * ((n : ℂ) + 1 / 2))
  have h2 := (h1.cexp).mul_const (c n)
  convert h2 using 1
  simp only [evolve]
  ring

/-- Schrödinger equation in the number basis: for all `ħ ω t : ℝ`, `c : ℕ → ℂ`, `n : ℕ`,
`I * ħ * d/dt (evolve ω t c n) = ham ħ ω (evolve ω t c) n`. -/
theorem schrodinger_evolve (ħ ω : ℝ) (c : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    I * ħ * deriv (fun s : ℝ => evolve ω s c n) t = ham ħ ω (evolve ω t c) n := by
  rw [(hasDerivAt_evolve ω c n t).deriv]
  simp only [ham]
  linear_combination (-((ħ : ℂ) * ω * ((n : ℂ) + 1 / 2) * evolve ω t c n)) * I_sq

/-- `‖cexp (-I x)‖ = 1` for real `x`. -/
theorem norm_cexp_neg_I_mul (x : ℝ) : ‖cexp (-I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- A coherent state stays coherent: for all `ω t : ℝ` and `α : ℂ`,
`evolve ω t (coh α) = cexp (-I ω t / 2) • coh (α * cexp (-I ω t))`. -/
theorem evolve_coh (ω t : ℝ) (α : ℂ) :
    evolve ω t (coh α) = cexp (-I * ω * t / 2) • coh (α * cexp (-I * ω * t)) := by
  have hn : ‖α * cexp (-I * ω * t)‖ = ‖α‖ := by
    rw [norm_mul, Complex.norm_exp]
    simp
  funext n
  simp only [evolve, coh, Pi.smul_apply, smul_eq_mul, hn, mul_pow]
  rw [← Complex.exp_nat_mul]
  have e : cexp (-I * ω * ((n : ℂ) + 1 / 2) * t)
      = cexp (-I * ω * t / 2) * cexp (n * (-I * ω * t)) := by
    rw [← Complex.exp_add]
    ring_nf
  rw [e]
  ring

/-! ### Expectation values in a normalized annihilation eigenstate -/

/-- A sequence with `f 0 = 0` whose shift `n ↦ f (n+1)` has sum `a` has sum `a`. -/
theorem hasSum_of_shift {f : ℕ → ℂ} {a : ℂ} (h0 : f 0 = 0) (h : HasSum (fun n => f (n + 1)) a) :
    HasSum f a := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [h0] using h

/-- If `annihilate ψ = β • ψ` then `annihilate ψ n = β * ψ n` for every `n`. -/
theorem annihilate_apply_of {ψ : ℕ → ℂ} {β : ℂ} (h1 : annihilate ψ = β • ψ) (n : ℕ) :
    annihilate ψ n = β * ψ n := by
  rw [h1]
  rfl

/-- `⟨a⟩ = β`: for `ψ : ℕ → ℂ` with `annihilate ψ = β • ψ` and `∑ n, conj (ψ n) * ψ n = 1`
(a convergent series), `∑ n, conj (ψ n) * annihilate ψ n = β`. -/
theorem hasSum_ann {ψ : ℕ → ℂ} {β : ℂ} (h1 : annihilate ψ = β • ψ)
    (h2 : HasSum (fun n => (starRingEnd ℂ) (ψ n) * ψ n) 1) :
    HasSum (fun n => (starRingEnd ℂ) (ψ n) * annihilate ψ n) β := by
  have h := h2.mul_left β
  rw [mul_one] at h
  convert h using 1
  funext n
  rw [annihilate_apply_of h1]
  ring

/-- `⟨a†⟩ = conj β`: under `annihilate ψ = β • ψ` and `∑ n, conj (ψ n) * ψ n = 1` (convergent),
`∑ n, conj (ψ n) * create ψ n = conj β`. -/
theorem hasSum_cre {ψ : ℕ → ℂ} {β : ℂ} (h1 : annihilate ψ = β • ψ)
    (h2 : HasSum (fun n => (starRingEnd ℂ) (ψ n) * ψ n) 1) :
    HasSum (fun n => (starRingEnd ℂ) (ψ n) * create ψ n) ((starRingEnd ℂ) β) := by
  apply hasSum_of_shift (by simp [create])
  have h := h2.mul_left ((starRingEnd ℂ) β)
  rw [mul_one] at h
  convert h using 1
  funext k
  have hk := annihilate_apply_of h1 k
  simp only [annihilate] at hk
  have hk' := congrArg (starRingEnd ℂ) hk
  simp only [map_mul, conj_sqrt] at hk'
  simp only [create]
  linear_combination (ψ k) * hk'

/-- `∑ n, n * conj (ψ n) * ψ n = conj β * β` under `annihilate ψ = β • ψ` and
`∑ n, conj (ψ n) * ψ n = 1` (convergent). -/
theorem hasSum_num {ψ : ℕ → ℂ} {β : ℂ} (h1 : annihilate ψ = β • ψ)
    (h2 : HasSum (fun n => (starRingEnd ℂ) (ψ n) * ψ n) 1) :
    HasSum (fun n : ℕ => (n : ℂ) * ((starRingEnd ℂ) (ψ n) * ψ n)) ((starRingEnd ℂ) β * β) := by
  apply hasSum_of_shift (by simp)
  have h := h2.mul_left ((starRingEnd ℂ) β * β)
  rw [mul_one] at h
  convert h using 1
  funext k
  have hk := annihilate_apply_of h1 k
  simp only [annihilate] at hk
  have hk' := congrArg (starRingEnd ℂ) hk
  simp only [map_mul, conj_sqrt] at hk'
  have hs := sqrt_succ_mul_self k
  push_cast
  linear_combination (-((starRingEnd ℂ) (ψ (k + 1)) * ψ (k + 1))) * hs
    + (((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) * ψ (k + 1)) * hk'
    + ((starRingEnd ℂ) β * (starRingEnd ℂ) (ψ k)) * hk

/-- `∑ n, ‖create ψ n‖^2 = 1 + |β|^2`, stated as `∑ n, conj (create ψ n) * create ψ n = 1 + conj β * β`, under
`annihilate ψ = β • ψ` and `∑ n, conj (ψ n) * ψ n = 1` (convergent). -/
theorem hasSum_crcr {ψ : ℕ → ℂ} {β : ℂ} (h1 : annihilate ψ = β • ψ)
    (h2 : HasSum (fun n => (starRingEnd ℂ) (ψ n) * ψ n) 1) :
    HasSum (fun n => (starRingEnd ℂ) (create ψ n) * create ψ n) (1 + (starRingEnd ℂ) β * β) := by
  apply hasSum_of_shift (by simp [create])
  convert h2.add (hasSum_num h1 h2) using 1
  funext k
  simp only [create, map_mul, conj_sqrt]
  rw [show ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) * (starRingEnd ℂ) (ψ k)
      * (((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) * ψ k)
      = (((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) * ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ))
        * ((starRingEnd ℂ) (ψ k) * ψ k) by ring, sqrt_succ_mul_self]
  ring

/-- `∑ n, conj (create ψ n) * ψ n = β` under `annihilate ψ = β • ψ` and
`∑ n, conj (ψ n) * ψ n = 1` (convergent). -/
theorem hasSum_crψ {ψ : ℕ → ℂ} {β : ℂ} (h1 : annihilate ψ = β • ψ)
    (h2 : HasSum (fun n => (starRingEnd ℂ) (ψ n) * ψ n) 1) :
    HasSum (fun n => (starRingEnd ℂ) (create ψ n) * ψ n) β := by
  apply hasSum_of_shift (by simp [create])
  have h := h2.mul_left β
  rw [mul_one] at h
  convert h using 1
  funext k
  have hk := annihilate_apply_of h1 k
  simp only [annihilate] at hk
  simp only [create, map_mul, conj_sqrt]
  linear_combination ((starRingEnd ℂ) (ψ k)) * hk

/-- The deviation `create ψ - conj β • ψ` has squared norm sum `1`: under `annihilate ψ = β • ψ`
and `∑ n, conj (ψ n) * ψ n = 1` (convergent), `∑ n, ‖create ψ n - conj β * ψ n‖^2 = 1`. -/
theorem hasSum_norm_sq_dev {ψ : ℕ → ℂ} {β : ℂ} (h1 : annihilate ψ = β • ψ)
    (h2 : HasSum (fun n => (starRingEnd ℂ) (ψ n) * ψ n) 1) :
    HasSum (fun n => ‖create ψ n - (starRingEnd ℂ) β * ψ n‖ ^ 2) 1 := by
  rw [← Complex.hasSum_ofReal]
  have H := (((hasSum_crcr h1 h2).sub ((hasSum_crψ h1 h2).mul_left ((starRingEnd ℂ) β))).sub
    ((hasSum_cre h1 h2).mul_left β)).add (h2.mul_left (β * (starRingEnd ℂ) β))
  convert H using 1
  · funext n
    rw [ofReal_pow, ← Complex.conj_mul']
    simp only [map_sub, map_mul, Complex.conj_conj]
    ring
  · push_cast
    ring

/-! ### Position and momentum quadratures -/

/-- Position quadrature `x = √(ħ / (2 m ω)) (a + a†)` on amplitudes (real square root cast to `ℂ`;
Mathlib's `√` is `0` on negative reals and `/` by `0` is `0`; the physical reading needs
`0 < ħ`, `0 < m`, `0 < ω`, which the trajectory and variance-value theorems assume). -/
noncomputable def X (ħ m ω : ℝ) (c : ℕ → ℂ) : ℕ → ℂ :=
  ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) • (annihilate c + create c)

/-- Momentum quadrature `p = I √(m ħ ω / 2) (a† - a)` on amplitudes (real square root cast to `ℂ`;
Mathlib's `√` is `0` on negative reals; the physical reading needs `0 < ħ`, `0 < m`, `0 < ω`). -/
noncomputable def P (ħ m ω : ℝ) (c : ℕ → ℂ) : ℕ → ℂ :=
  (I * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ)) • (create c - annihilate c)

/-- Position variance `∑' n, ‖x ψ n - ⟨x⟩ ψ n‖^2` with the real mean `⟨x⟩ = Re (ip ψ (x ψ))`
(Mathlib's `tsum`, `0` for a non-summable series; `hasSum_varX` proves convergence when
`annihilate ψ = β • ψ` and `∑ n, conj (ψ n) * ψ n = 1`). -/
noncomputable def varX (ħ m ω : ℝ) (ψ : ℕ → ℂ) : ℝ :=
  ∑' n, ‖X ħ m ω ψ n - (((ip ψ (X ħ m ω ψ)).re : ℝ) : ℂ) * ψ n‖ ^ 2

/-- Momentum variance `∑' n, ‖p ψ n - ⟨p⟩ ψ n‖^2` with the real mean `⟨p⟩ = Re (ip ψ (p ψ))`
(Mathlib's `tsum`, `0` for a non-summable series; `hasSum_varP` proves convergence when
`annihilate ψ = β • ψ` and `∑ n, conj (ψ n) * ψ n = 1`). -/
noncomputable def varP (ħ m ω : ℝ) (ψ : ℕ → ℂ) : ℝ :=
  ∑' n, ‖P ħ m ω ψ n - (((ip ψ (P ħ m ω ψ)).re : ℝ) : ℂ) * ψ n‖ ^ 2

/-- Mean position in an eigenstate: if `annihilate ψ = β • ψ` and `∑ n, conj (ψ n) * ψ n = 1`
(convergent), then `∑ n, conj (ψ n) * X ħ m ω ψ n = √(ħ/(2mω)) * 2 Re β` (any real `ħ m ω`). -/
theorem hasSum_X {ħ m ω : ℝ} {ψ : ℕ → ℂ} {β : ℂ} (h1 : annihilate ψ = β • ψ)
    (h2 : HasSum (fun n => (starRingEnd ℂ) (ψ n) * ψ n) 1) :
    HasSum (fun n => (starRingEnd ℂ) (ψ n) * X ħ m ω ψ n)
      (((Real.sqrt (ħ / (2 * m * ω)) * (2 * β.re) : ℝ) : ℂ)) := by
  have h := ((hasSum_ann h1 h2).add (hasSum_cre h1 h2)).mul_left
    ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ)
  convert h using 1
  · funext n
    simp only [X, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  · rw [Complex.add_conj]
    push_cast
    ring

/-- Mean momentum in an eigenstate: if `annihilate ψ = β • ψ` and `∑ n, conj (ψ n) * ψ n = 1`
(convergent), then `∑ n, conj (ψ n) * P ħ m ω ψ n = √(mħω/2) * 2 Im β` (any real `ħ m ω`). -/
theorem hasSum_P {ħ m ω : ℝ} {ψ : ℕ → ℂ} {β : ℂ} (h1 : annihilate ψ = β • ψ)
    (h2 : HasSum (fun n => (starRingEnd ℂ) (ψ n) * ψ n) 1) :
    HasSum (fun n => (starRingEnd ℂ) (ψ n) * P ħ m ω ψ n)
      (((Real.sqrt (m * ħ * ω / 2) * (2 * β.im) : ℝ) : ℂ)) := by
  have h := ((hasSum_cre h1 h2).sub (hasSum_ann h1 h2)).mul_left
    (I * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ))
  convert h using 1
  · funext n
    simp only [P, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · have hs := Complex.sub_conj β
    push_cast at hs ⊢
    linear_combination (I * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ)) * hs
      + (2 * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ) * (β.im : ℂ)) * I_sq

/-- `ip ψ (X ħ m ω ψ) = √(ħ/(2mω)) * 2 Re β` when `annihilate ψ = β • ψ` and
`∑ n, conj (ψ n) * ψ n = 1` (convergent). -/
theorem ip_X {ħ m ω : ℝ} {ψ : ℕ → ℂ} {β : ℂ} (h1 : annihilate ψ = β • ψ)
    (h2 : HasSum (fun n => (starRingEnd ℂ) (ψ n) * ψ n) 1) :
    ip ψ (X ħ m ω ψ) = ((Real.sqrt (ħ / (2 * m * ω)) * (2 * β.re) : ℝ) : ℂ) :=
  (hasSum_X h1 h2).tsum_eq

/-- `ip ψ (P ħ m ω ψ) = √(mħω/2) * 2 Im β` when `annihilate ψ = β • ψ` and
`∑ n, conj (ψ n) * ψ n = 1` (convergent). -/
theorem ip_P {ħ m ω : ℝ} {ψ : ℕ → ℂ} {β : ℂ} (h1 : annihilate ψ = β • ψ)
    (h2 : HasSum (fun n => (starRingEnd ℂ) (ψ n) * ψ n) 1) :
    ip ψ (P ħ m ω ψ) = ((Real.sqrt (m * ħ * ω / 2) * (2 * β.im) : ℝ) : ℂ) :=
  (hasSum_P h1 h2).tsum_eq

/-- Position variance in an eigenstate: if `annihilate ψ = β • ψ` and
`∑ n, conj (ψ n) * ψ n = 1` (convergent), the variance series converges to `√(ħ/(2mω))^2`
(any real `ħ m ω`). -/
theorem hasSum_varX {ħ m ω : ℝ} {ψ : ℕ → ℂ} {β : ℂ} (h1 : annihilate ψ = β • ψ)
    (h2 : HasSum (fun n => (starRingEnd ℂ) (ψ n) * ψ n) 1) :
    HasSum (fun n => ‖X ħ m ω ψ n - (((ip ψ (X ħ m ω ψ)).re : ℝ) : ℂ) * ψ n‖ ^ 2)
      (Real.sqrt (ħ / (2 * m * ω)) ^ 2) := by
  rw [ip_X h1 h2, Complex.ofReal_re]
  have h := (hasSum_norm_sq_dev h1 h2).mul_left (Real.sqrt (ħ / (2 * m * ω)) ^ 2)
  rw [mul_one] at h
  convert h using 1
  funext n
  have e : X ħ m ω ψ n - ((Real.sqrt (ħ / (2 * m * ω)) * (2 * β.re) : ℝ) : ℂ) * ψ n
      = ((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) * (create ψ n - (starRingEnd ℂ) β * ψ n) := by
    simp only [X, Pi.smul_apply, Pi.add_apply, smul_eq_mul, annihilate_apply_of h1]
    have hc := Complex.add_conj β
    push_cast at hc ⊢
    linear_combination (((Real.sqrt (ħ / (2 * m * ω)) : ℝ) : ℂ) * ψ n) * hc
  rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Momentum variance in an eigenstate: if `annihilate ψ = β • ψ` and
`∑ n, conj (ψ n) * ψ n = 1` (convergent), the variance series converges to `√(mħω/2)^2`
(any real `ħ m ω`). -/
theorem hasSum_varP {ħ m ω : ℝ} {ψ : ℕ → ℂ} {β : ℂ} (h1 : annihilate ψ = β • ψ)
    (h2 : HasSum (fun n => (starRingEnd ℂ) (ψ n) * ψ n) 1) :
    HasSum (fun n => ‖P ħ m ω ψ n - (((ip ψ (P ħ m ω ψ)).re : ℝ) : ℂ) * ψ n‖ ^ 2)
      (Real.sqrt (m * ħ * ω / 2) ^ 2) := by
  rw [ip_P h1 h2, Complex.ofReal_re]
  have h := (hasSum_norm_sq_dev h1 h2).mul_left (Real.sqrt (m * ħ * ω / 2) ^ 2)
  rw [mul_one] at h
  convert h using 1
  funext n
  have e : P ħ m ω ψ n - ((Real.sqrt (m * ħ * ω / 2) * (2 * β.im) : ℝ) : ℂ) * ψ n
      = (I * ((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ)) * (create ψ n - (starRingEnd ℂ) β * ψ n) := by
    simp only [P, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, annihilate_apply_of h1]
    have hs := Complex.sub_conj β
    push_cast at hs ⊢
    linear_combination (-(((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ) * ψ n * I)) * hs
      + (-(((Real.sqrt (m * ħ * ω / 2) : ℝ) : ℂ) * ψ n * 2 * (β.im : ℂ))) * I_sq
  rw [e, norm_mul, norm_mul, Complex.norm_I, one_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-! ### The evolved coherent state -/

/-- `annihilate` is homogeneous: `annihilate (u • c) = u • annihilate c`. -/
theorem annihilate_smul (u : ℂ) (c : ℕ → ℂ) : annihilate (u • c) = u • annihilate c := by
  funext n
  simp only [annihilate, Pi.smul_apply, smul_eq_mul]
  ring

/-- `annihilate (u • coh β) = β • (u • coh β)` for all `u β : ℂ`. -/
theorem annihilate_smul_coh (u β : ℂ) : annihilate (u • coh β) = β • (u • coh β) := by
  rw [annihilate_smul, annihilate_coh, smul_comm]

/-- For `‖u‖ = 1`, `∑ n, conj ((u • coh β) n) * (u • coh β) n = 1` (convergent). -/
theorem hasSum_smul_coh (u β : ℂ) (hu : ‖u‖ = 1) :
    HasSum (fun n => (starRingEnd ℂ) ((u • coh β) n) * (u • coh β) n) 1 := by
  have h := (hasSum_ip_coh_self β).mul_left ((starRingEnd ℂ) u * u)
  rw [Complex.conj_mul', hu] at h
  convert h using 1
  · funext n
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    rw [show (starRingEnd ℂ) u * (starRingEnd ℂ) (coh β n) * (u * coh β n)
        = ((starRingEnd ℂ) u * u) * ((starRingEnd ℂ) (coh β n) * coh β n) by ring,
      Complex.conj_mul', hu]
  · simp

/-- The coherent state evolved for time `t` under the oscillator: `psi ω t α = evolve ω t (coh α)`. -/
noncomputable def psi (ω t : ℝ) (α : ℂ) : ℕ → ℂ := evolve ω t (coh α)

/-- Initial position `x₀ = √(2ħ/(mω)) Re α` (Mathlib's `√` is `0` on negative reals and `/ 0 = 0`;
the physical reading needs `0 < ħ, m, ω`). -/
noncomputable def x0 (ħ m ω : ℝ) (α : ℂ) : ℝ := Real.sqrt (2 * ħ / (m * ω)) * α.re

/-- Initial momentum `p₀ = √(2 m ħ ω) Im α` (Mathlib's `√` is `0` on negative reals; the physical
reading needs `0 < ħ, m, ω`). -/
noncomputable def p0 (ħ m ω : ℝ) (α : ℂ) : ℝ := Real.sqrt (2 * m * ħ * ω) * α.im

/-- Classical oscillator position `x₀ cos (ω t) + (p₀ / (m ω)) sin (ω t)` (Mathlib's `/`, `0` when
`m ω = 0`). -/
noncomputable def xcl (ħ m ω : ℝ) (α : ℂ) (t : ℝ) : ℝ :=
  x0 ħ m ω α * Real.cos (ω * t) + p0 ħ m ω α / (m * ω) * Real.sin (ω * t)

/-- Classical oscillator momentum `p₀ cos (ω t) - m ω x₀ sin (ω t)`. -/
noncomputable def pcl (ħ m ω : ℝ) (α : ℂ) (t : ℝ) : ℝ :=
  p0 ħ m ω α * Real.cos (ω * t) - m * ω * x0 ħ m ω α * Real.sin (ω * t)

/-- `Re (cexp (-I ω t)) = cos (ω t)` for real `ω t`. -/
theorem phase_re (ω t : ℝ) : (cexp (-I * ω * t)).re = Real.cos (ω * t) := by
  rw [show -I * (ω : ℂ) * t = ((-(ω * t) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- `Im (cexp (-I ω t)) = -sin (ω t)` for real `ω t`. -/
theorem phase_im (ω t : ℝ) : (cexp (-I * ω * t)).im = -Real.sin (ω * t) := by
  rw [show -I * (ω : ℂ) * t = ((-(ω * t) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]

/-- `‖cexp (-I ω t / 2)‖ = 1` for real `ω t`. -/
theorem norm_half_phase (ω t : ℝ) : ‖cexp (-I * ω * t / 2)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- The evolved coherent state is an annihilation eigenstate with eigenvalue `α cexp (-I ω t)`
(all real `ω t`, all `α : ℂ`). -/
theorem annihilate_psi (ω t : ℝ) (α : ℂ) :
    annihilate (psi ω t α) = (α * cexp (-I * ω * t)) • psi ω t α := by
  rw [psi, evolve_coh]
  exact annihilate_smul_coh _ _

/-- The evolved coherent state stays normalized: `∑ n, conj (psi n) * psi n = 1` (convergent),
for all real `ω t` and `α : ℂ`. -/
theorem hasSum_psi (ω t : ℝ) (α : ℂ) :
    HasSum (fun n => (starRingEnd ℂ) (psi ω t α n) * psi ω t α n) 1 := by
  rw [psi, evolve_coh]
  exact hasSum_smul_coh _ _ (norm_half_phase ω t)

/-- For `0 < ħ`, `0 < m`, `0 < ω`: `2 √(ħ/(2mω)) = √(2ħ/(mω))`. -/
theorem sqrt_rel_x {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    2 * Real.sqrt (ħ / (2 * m * ω)) = Real.sqrt (2 * ħ / (m * ω)) := by
  rw [show 2 * ħ / (m * ω) = 2 ^ 2 * (ħ / (2 * m * ω)) by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- For all real `ħ m ω`: `2 √(mħω/2) = √(2mħω)` (Mathlib's `√`, `0` on negatives, on both sides). -/
theorem sqrt_rel_p (ħ m ω : ℝ) :
    2 * Real.sqrt (m * ħ * ω / 2) = Real.sqrt (2 * m * ħ * ω) := by
  rw [show 2 * m * ħ * ω = 2 ^ 2 * (m * ħ * ω / 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- For `0 < ħ`, `0 < m`, `0 < ω`: `√(2mħω) = m ω √(2ħ/(mω))`. -/
theorem sqrt_rel_xp {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    Real.sqrt (2 * m * ħ * ω) = m * ω * Real.sqrt (2 * ħ / (m * ω)) := by
  rw [show 2 * m * ħ * ω = (m * ω) ^ 2 * (2 * ħ / (m * ω)) by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Mean position follows the classical trajectory: for `0 < ħ`, `0 < m`, `0 < ω`, all `t`, `α`,
`ip (psi ω t α) (X ħ m ω (psi ω t α)) = xcl ħ m ω α t`. -/
theorem ip_X_psi {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (α : ℂ) (t : ℝ) :
    ip (psi ω t α) (X ħ m ω (psi ω t α)) = (xcl ħ m ω α t : ℂ) := by
  rw [ip_X (annihilate_psi ω t α) (hasSum_psi ω t α)]
  congr 1
  simp only [xcl, x0, p0, Complex.mul_re, phase_re, phase_im]
  rw [show Real.sqrt (ħ / (2 * m * ω)) * (2 * (α.re * Real.cos (ω * t) - α.im * -Real.sin (ω * t)))
      = (2 * Real.sqrt (ħ / (2 * m * ω))) * (α.re * Real.cos (ω * t) + α.im * Real.sin (ω * t))
      by ring, sqrt_rel_x hħ hm hω, sqrt_rel_xp hħ hm hω]
  have : m * ω ≠ 0 := by positivity
  field_simp

/-- Mean momentum follows the classical trajectory: for `0 < ħ`, `0 < m`, `0 < ω`, all `t`, `α`,
`ip (psi ω t α) (P ħ m ω (psi ω t α)) = pcl ħ m ω α t`. -/
theorem ip_P_psi {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (α : ℂ) (t : ℝ) :
    ip (psi ω t α) (P ħ m ω (psi ω t α)) = (pcl ħ m ω α t : ℂ) := by
  rw [ip_P (annihilate_psi ω t α) (hasSum_psi ω t α)]
  congr 1
  simp only [pcl, x0, p0, Complex.mul_im, phase_re, phase_im]
  rw [show Real.sqrt (m * ħ * ω / 2) * (2 * (α.re * -Real.sin (ω * t) + α.im * Real.cos (ω * t)))
      = (2 * Real.sqrt (m * ħ * ω / 2)) * (α.im * Real.cos (ω * t) - α.re * Real.sin (ω * t))
      by ring, sqrt_rel_p ħ m ω, sqrt_rel_xp hħ hm hω]
  ring

/-- Newton's equations for the classical trajectory: for `m ≠ 0`, `ω ≠ 0`, every `ħ`, `α`, `t`,
`d/dt xcl = pcl / m` and `d/dt pcl = -m ω^2 xcl`. -/
theorem hasDerivAt_xcl_pcl {ħ m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) (α : ℂ) (t : ℝ) :
    HasDerivAt (xcl ħ m ω α) (pcl ħ m ω α t / m) t ∧
      HasDerivAt (pcl ħ m ω α) (-(m * ω ^ 2 * xcl ħ m ω α t)) t := by
  have hc : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * (ω * 1)) t :=
    ((hasDerivAt_id' t).const_mul ω).cos
  have hs : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * (ω * 1)) t :=
    ((hasDerivAt_id' t).const_mul ω).sin
  constructor
  · have h := (hc.const_mul (x0 ħ m ω α)).add (hs.const_mul (p0 ħ m ω α / (m * ω)))
    convert h using 1
    simp only [pcl]
    field_simp
    ring
  · have h := (hc.const_mul (p0 ħ m ω α)).sub (hs.const_mul (m * ω * x0 ħ m ω α))
    convert h using 1
    simp only [xcl]
    field_simp
    ring

/-- No spreading: for `0 < ħ`, `0 < m`, `0 < ω`, every `α : ℂ` and every time `t`,
`varX ħ m ω (psi ω t α) = ħ / (2 m ω)`, `varP ħ m ω (psi ω t α) = m ħ ω / 2`, and the product is
`ħ^2 / 4` (both variance series converge). -/
theorem var_psi {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (α : ℂ) (t : ℝ) :
    varX ħ m ω (psi ω t α) = ħ / (2 * m * ω) ∧ varP ħ m ω (psi ω t α) = m * ħ * ω / 2 ∧
      varX ħ m ω (psi ω t α) * varP ħ m ω (psi ω t α) = ħ ^ 2 / 4 := by
  have hX : varX ħ m ω (psi ω t α) = ħ / (2 * m * ω) := by
    rw [varX, (hasSum_varX (annihilate_psi ω t α) (hasSum_psi ω t α)).tsum_eq,
      Real.sq_sqrt (by positivity)]
  have hP : varP ħ m ω (psi ω t α) = m * ħ * ω / 2 := by
    rw [varP, (hasSum_varP (annihilate_psi ω t α) (hasSum_psi ω t α)).tsum_eq,
      Real.sq_sqrt (by positivity)]
  refine ⟨hX, hP, ?_⟩
  rw [hX, hP]
  field_simp
  ring

/-- Fock-space summary (conjunct (1) of the Q-0047 flagship
`Q0047_oscillator_coherent_states_classical_trajectories_complete`). For `0 < ħ`, `0 < m`, `0 < ω`
and every `α : ℂ`:
(1) `coh α` is normalized, `ip (coh α) (coh α) = 1`, and lies in `ℓ²` (`Memℓp (coh α) 2`), with
`‖cohLp α‖ = 1` in `ℓ²(ℕ, ℂ)`; for every `β : ℂ`,
`ip (coh α) (coh β) = cexp (-(‖α‖^2 + ‖β‖^2) / 2 + conj α * β)` and
`‖ip (coh α) (coh β)‖^2 = exp (-‖α - β‖^2)`;
(2) `annihilate (coh α) = α • coh α`;
(3) every sequence `c` with `annihilate c = α • c` and `∑' n, ‖c n‖^2 = 1` is `u • coh α` with `‖u‖ = 1`;
(4) every amplitude of the evolved state `psi ω t α = evolve ω t (coh α)` solves
`I ħ (d/dt) psi_n(t) = (ham ħ ω (psi ω t α)) n` (Mathlib's `deriv`; the derivative exists by
`hasDerivAt_evolve`), and `psi ω t α = cexp (-I ω t / 2) • coh (α cexp (-I ω t))`
for every `t`;
(5) its mean position and momentum are the classical `xcl`, `pcl`, which satisfy
`d xcl/dt = pcl/m` and `d pcl/dt = -m ω^2 xcl`;
(6) its variances are `ħ/(2mω)` and `mħω/2` at every `t`, with product `ħ^2/4`. -/
theorem fock_coherent_summary {ħ m ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    (α : ℂ) :
    (ip (coh α) (coh α) = 1 ∧ Memℓp (coh α) 2 ∧ ‖cohLp α‖ = 1 ∧
      ∀ β : ℂ, ip (coh α) (coh β) =
          cexp (-((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) / 2 + (starRingEnd ℂ) α * β) ∧
        ‖ip (coh α) (coh β)‖ ^ 2 = Real.exp (-‖α - β‖ ^ 2)) ∧
    annihilate (coh α) = α • coh α ∧
    (∀ c : ℕ → ℂ, annihilate c = α • c → ∑' n, ‖c n‖ ^ 2 = 1 →
      ∃ u : ℂ, ‖u‖ = 1 ∧ c = u • coh α) ∧
    (∀ (n : ℕ) (t : ℝ), I * ħ * deriv (fun s : ℝ => psi ω s α n) t = ham ħ ω (psi ω t α) n) ∧
    (∀ t : ℝ, psi ω t α = cexp (-I * ω * t / 2) • coh (α * cexp (-I * ω * t))) ∧
    (∀ t : ℝ, ip (psi ω t α) (X ħ m ω (psi ω t α)) = (xcl ħ m ω α t : ℂ) ∧
      ip (psi ω t α) (P ħ m ω (psi ω t α)) = (pcl ħ m ω α t : ℂ) ∧
      HasDerivAt (xcl ħ m ω α) (pcl ħ m ω α t / m) t ∧
      HasDerivAt (pcl ħ m ω α) (-(m * ω ^ 2 * xcl ħ m ω α t)) t) ∧
    (∀ t : ℝ, varX ħ m ω (psi ω t α) = ħ / (2 * m * ω) ∧
      varP ħ m ω (psi ω t α) = m * ħ * ω / 2 ∧
      varX ħ m ω (psi ω t α) * varP ħ m ω (psi ω t α) = ħ ^ 2 / 4) := by
  refine ⟨⟨ip_coh_self α, memℓp_coh α, norm_cohLp α, fun β => ⟨ip_coh α β, norm_sq_ip_coh α β⟩⟩,
    annihilate_coh α,
    fun c hc hn => unit_eigen_eq_smul_coh hc hn, fun n t => ?_, fun t => evolve_coh ω t α,
    fun t => ⟨ip_X_psi hħ hm hω α t, ip_P_psi hħ hm hω α t,
      (hasDerivAt_xcl_pcl hm.ne' hω.ne' α t).1, (hasDerivAt_xcl_pcl hm.ne' hω.ne' α t).2⟩,
    fun t => var_psi hħ hm hω α t⟩
  exact schrodinger_evolve ħ ω (coh α) n t


end W22Q0047

end Part_P4a_CoherentFock

section Part_P4p_Gauss

namespace W22Q0047

open Real MeasureTheory ProbabilityTheory

section GaussianMoments

/-- The normal density with mean `μ` and variance parameter `v`:
`gpdf μ v x = (√(2 π v))⁻¹ * exp (-(x - μ)^2 / (2 v))`. Every theorem below that uses it as a
density assumes `0 < v`. -/
noncomputable def gpdf (μ v x : ℝ) : ℝ :=
  (√(2 * π * v))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v))

/-- For `0 ≤ v`, `gpdf μ v` is Mathlib's `gaussianPDFReal μ v.toNNReal`. -/
theorem gpdf_eq_gaussianPDFReal (μ : ℝ) {v : ℝ} (hv : 0 ≤ v) (x : ℝ) :
    gpdf μ v x = gaussianPDFReal μ v.toNNReal x := by
  simp [gpdf, gaussianPDFReal, Real.coe_toNNReal _ hv]

/-- For `0 < v` the density is strictly positive at every point. -/
theorem gpdf_pos (μ : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) : 0 < gpdf μ v x := by
  unfold gpdf
  have : 0 < 2 * π * v := by positivity
  positivity

/-- The density is continuous in `x` (for every `μ`, `v`; Mathlib's `√` and `/` are total). -/
theorem continuous_gpdf (μ v : ℝ) : Continuous (gpdf μ v) := by
  unfold gpdf
  fun_prop

/-- The exponent rewritten as `-(1 / (2 v)) * (x - μ)^2`. -/
theorem gpdf_eq_exp (μ v x : ℝ) :
    gpdf μ v x = (√(2 * π * v))⁻¹ * Real.exp (-(1 / (2 * v)) * (x - μ) ^ 2) := by
  unfold gpdf
  congr 2
  ring

/-- For `0 < v` and every natural `k`, `(x - μ)^k * gpdf μ v x` is Lebesgue integrable on `ℝ`. -/
theorem integrable_pow_mul_gpdf (μ : ℝ) {v : ℝ} (hv : 0 < v) (k : ℕ) :
    Integrable (fun x => (x - μ) ^ k * gpdf μ v x) := by
  have hb : 0 < 1 / (2 * v) := by positivity
  have h1 : Integrable (fun y : ℝ => y ^ (k : ℝ) * Real.exp (-(1 / (2 * v)) * y ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq hb (by have := k.cast_nonneg (α := ℝ); linarith)
  have h2 := (h1.comp_sub_right μ).const_mul (√(2 * π * v))⁻¹
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_natCast, gpdf_eq_exp]
  ring

/-- For `0 < v`, `gpdf μ v` is Lebesgue integrable. -/
theorem integrable_gpdf (μ : ℝ) {v : ℝ} (hv : 0 < v) : Integrable (gpdf μ v) := by
  simpa using integrable_pow_mul_gpdf μ hv 0

/-- For `0 < v`, `x * gpdf μ v x` is integrable. -/
theorem integrable_mul_gpdf (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun x => x * gpdf μ v x) := by
  have h := (integrable_pow_mul_gpdf μ hv 1).add ((integrable_gpdf μ hv).const_mul μ)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, pow_one]
  ring

/-- For `0 < v`, `x^2 * gpdf μ v x` is integrable. -/
theorem integrable_sq_mul_gpdf (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun x => x ^ 2 * gpdf μ v x) := by
  have h := ((integrable_pow_mul_gpdf μ hv 2).add
    ((integrable_pow_mul_gpdf μ hv 1).const_mul (2 * μ))).add ((integrable_gpdf μ hv).const_mul (μ ^ 2))
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, pow_one]
  ring

/-- Normalization: for `0 < v`, `∫ gpdf μ v = 1`. -/
theorem integral_gpdf (μ : ℝ) {v : ℝ} (hv : 0 < v) : ∫ x, gpdf μ v x = 1 := by
  have h := integral_gaussianPDFReal_eq_one μ (Real.toNNReal_pos.mpr hv).ne'
  rw [← h]
  congr 1
  funext x
  exact gpdf_eq_gaussianPDFReal μ hv.le x

/-- Mean: for `0 < v`, `∫ x * gpdf μ v x = μ`. -/
theorem integral_mul_gpdf (μ : ℝ) {v : ℝ} (hv : 0 < v) : ∫ x, x * gpdf μ v x = μ := by
  have h := integral_id_gaussianReal (μ := μ) (v := v.toNNReal)
  rw [integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr hv).ne'] at h
  refine Eq.trans ?_ h
  congr 1
  funext x
  rw [gpdf_eq_gaussianPDFReal μ hv.le, smul_eq_mul, mul_comm]

/-- Centred first moment: for `0 < v`, `∫ (x - μ) * gpdf μ v x = 0`. -/
theorem integral_sub_mul_gpdf (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    ∫ x, (x - μ) * gpdf μ v x = 0 := by
  have e : (fun x => (x - μ) * gpdf μ v x) = fun x => x * gpdf μ v x - μ * gpdf μ v x := by
    funext x; ring
  rw [e, integral_sub (integrable_mul_gpdf μ hv) ((integrable_gpdf μ hv).const_mul μ),
    integral_const_mul, integral_mul_gpdf μ hv, integral_gpdf μ hv]
  ring

/-- Variance: for `0 < v`, `∫ (x - μ)^2 * gpdf μ v x = v`. -/
theorem integral_sq_mul_gpdf (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    ∫ x, (x - μ) ^ 2 * gpdf μ v x = v := by
  have h := variance_fun_id_gaussianReal (μ := μ) (v := v.toNNReal)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  have hm : ∫ x, x ∂gaussianReal μ v.toNNReal = μ := integral_id_gaussianReal
  simp only [hm] at h
  rw [integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr hv).ne',
    Real.coe_toNNReal _ hv.le] at h
  refine Eq.trans ?_ h
  congr 1
  funext x
  rw [gpdf_eq_gaussianPDFReal μ hv.le, smul_eq_mul, mul_comm]

end GaussianMoments

end W22Q0047

end Part_P4p_Gauss

section Part_P4c_FockExtra

namespace W22Q0047

open Complex MeasureTheory Set

/-! ### Uniqueness for the Schrodinger initial value problem in the number basis -/

/-- Scalar linear ODE uniqueness: for real `ħ ≠ 0`, a complex constant `κ` and a function
`f : ℝ → ℂ` differentiable at every real time with `I * ħ * deriv f t = ħ * κ * f t` for every `t`,
one has `f t = cexp (-I * κ * t) * f 0` for every `t`. -/
theorem ode_solution_eq {ħ : ℝ} (hħ : ħ ≠ 0) (κ : ℂ) {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hode : ∀ t : ℝ, I * ħ * deriv f t = ħ * κ * f t) (t : ℝ) :
    f t = cexp (-I * κ * t) * f 0 := by
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hħ
  have hd : ∀ s : ℝ, deriv f s = -I * κ * f s := by
    intro s
    apply mul_left_cancel₀ hħ'
    linear_combination (-I) * hode s + ((ħ : ℂ) * deriv f s) * I_sq
  have hg : ∀ s : ℝ, HasDerivAt (fun x : ℝ => cexp (I * κ * x) * f x) 0 s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => I * κ * (x : ℂ)) (I * κ) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (I * κ)
    have h2 := h1.cexp.mul (hf s).hasDerivAt
    convert h2 using 1
    rw [hd s]
    ring
  have hconst := is_const_of_deriv_eq_zero (f := fun x : ℝ => cexp (I * κ * x) * f x)
    (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hconst
  rw [← hconst, ← mul_assoc, ← Complex.exp_add]
  rw [show -I * κ * (t : ℂ) + I * κ * t = 0 by ring, Complex.exp_zero, one_mul]

/-- Uniqueness for the number-basis Schrodinger equation: let `ħ ≠ 0` and `ω` be real, `c : ℕ → ℂ`,
and `φ : ℝ → ℕ → ℂ` a family such that for every `n` the amplitude `t ↦ φ t n` is differentiable
at every real time and satisfies `I * ħ * deriv (fun s => φ s n) t = ham ħ ω (φ t) n` for every
`t`, with initial value `φ 0 = c`. Then `φ t = evolve ω t c` for every real `t`. -/
theorem evolve_unique {ħ ω : ℝ} (hħ : ħ ≠ 0) {φ : ℝ → ℕ → ℂ} {c : ℕ → ℂ}
    (hd : ∀ n : ℕ, Differentiable ℝ (fun s : ℝ => φ s n))
    (hs : ∀ (n : ℕ) (t : ℝ), I * ħ * deriv (fun s : ℝ => φ s n) t = ham ħ ω (φ t) n)
    (h0 : φ 0 = c) (t : ℝ) : φ t = evolve ω t c := by
  funext n
  have h := ode_solution_eq hħ (ω * ((n : ℂ) + 1 / 2)) (hd n)
    (fun s => by rw [hs n s]; simp only [ham]; ring) t
  rw [h, h0]
  simp only [evolve]
  congr 2
  ring

/-- Initial value of the evolution: `evolve ω 0 c = c` for every real `ω` and `c : ℕ → ℂ`. -/
theorem evolve_zero (ω : ℝ) (c : ℕ → ℂ) : evolve ω 0 c = c := by
  funext n
  simp [evolve]

/-- Each evolved amplitude `t ↦ evolve ω t c n` is differentiable at every real time
(any real `ω`, any `c : ℕ → ℂ`, any `n : ℕ`). -/
theorem differentiable_evolve (ω : ℝ) (c : ℕ → ℂ) (n : ℕ) :
    Differentiable ℝ (fun s : ℝ => evolve ω s c n) :=
  fun t => (hasDerivAt_evolve ω c n t).differentiableAt

/-- Existence and uniqueness for the number-basis Schrodinger initial value problem: for real
`ħ ≠ 0`, real `ω` and every `c : ℕ → ℂ`, there is exactly one family `φ : ℝ → ℕ → ℂ` such that
every amplitude `t ↦ φ t n` is differentiable at every real time, satisfies
`I * ħ * deriv (fun s => φ s n) t = ham ħ ω (φ t) n` for all `n` and `t`, and `φ 0 = c`;
it is `t ↦ evolve ω t c`. -/
theorem schrodinger_ivp_existsUnique {ħ ω : ℝ} (hħ : ħ ≠ 0) (c : ℕ → ℂ) :
    ∃! φ : ℝ → ℕ → ℂ, (∀ n : ℕ, Differentiable ℝ (fun s : ℝ => φ s n)) ∧
      (∀ (n : ℕ) (t : ℝ), I * ħ * deriv (fun s : ℝ => φ s n) t = ham ħ ω (φ t) n) ∧ φ 0 = c := by
  refine ⟨fun t => evolve ω t c, ⟨fun n => differentiable_evolve ω c n,
    fun n t => schrodinger_evolve ħ ω c n t, evolve_zero ω c⟩, ?_⟩
  rintro φ ⟨hd, hs, h0⟩
  funext t
  exact evolve_unique hħ hd hs h0 t

/-- Every solution with coherent initial data is the evolved coherent state: for real `ħ ≠ 0`,
real `ω`, `α : ℂ`, and any family `φ : ℝ → ℕ → ℂ` whose amplitudes `t ↦ φ t n` are differentiable
at every real time and satisfy `I * ħ * deriv (fun s => φ s n) t = ham ħ ω (φ t) n` for all `n`
and `t`, with `φ 0 = coh α`: for every real `t`, `φ t = psi ω t α` and
`φ t = cexp (-I ω t / 2) • coh (α * cexp (-I ω t))`. -/
theorem coh_solution_unique {ħ ω : ℝ} (hħ : ħ ≠ 0) (α : ℂ) {φ : ℝ → ℕ → ℂ}
    (hd : ∀ n : ℕ, Differentiable ℝ (fun s : ℝ => φ s n))
    (hs : ∀ (n : ℕ) (t : ℝ), I * ħ * deriv (fun s : ℝ => φ s n) t = ham ħ ω (φ t) n)
    (h0 : φ 0 = coh α) (t : ℝ) :
    φ t = psi ω t α ∧ φ t = cexp (-I * ω * t / 2) • coh (α * cexp (-I * ω * t)) := by
  have h := evolve_unique hħ hd hs h0 t
  exact ⟨h, h.trans (evolve_coh ω t α)⟩

/-! ### Poisson number statistics -/

/-- Modulus of a coherent amplitude: `‖coh α n‖ = exp (-‖α‖^2/2) * ‖α‖^n / √(n!)` for every
`α : ℂ` and `n : ℕ`. -/
theorem norm_coh (α : ℂ) (n : ℕ) :
    ‖coh α n‖ = Real.exp (-‖α‖ ^ 2 / 2) * ‖α‖ ^ n / Real.sqrt (n.factorial : ℝ) := by
  simp only [coh, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Poisson weights: `‖coh α n‖^2 = exp (-‖α‖^2) * ‖α‖^(2n) / n!` for every `α : ℂ` and `n : ℕ`. -/
theorem norm_sq_coh (α : ℂ) (n : ℕ) :
    ‖coh α n‖ ^ 2 = Real.exp (-‖α‖ ^ 2) * ‖α‖ ^ (2 * n) / (n.factorial : ℝ) := by
  rw [norm_coh, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.exp_nat_mul, pow_mul']
  congr 3
  push_cast
  ring

/-- The Poisson weights `exp (-‖α‖^2) * ‖α‖^(2n) / n!` form a convergent series with sum `1`,
for every `α : ℂ`. -/
theorem hasSum_poisson (α : ℂ) :
    HasSum (fun n : ℕ => Real.exp (-‖α‖ ^ 2) * ‖α‖ ^ (2 * n) / (n.factorial : ℝ)) 1 := by
  have h := hasSum_norm_sq_coh α
  simp_rw [norm_sq_coh] at h
  exact h

/-- Mean of the number distribution: `∑ n, n * ‖coh α n‖^2 = ‖α‖^2` (a convergent series), for
every `α : ℂ`. -/
theorem hasSum_mean_number (α : ℂ) :
    HasSum (fun n : ℕ => (n : ℝ) * ‖coh α n‖ ^ 2) (‖α‖ ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have h := (hasSum_norm_sq_coh α).mul_left (‖α‖ ^ 2)
  rw [mul_one] at h
  convert h using 1
  funext k
  rw [norm_sq_coh, norm_sq_coh, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Second moment of the number distribution: `∑ n, n^2 * ‖coh α n‖^2 = ‖α‖^4 + ‖α‖^2`
(a convergent series), for every `α : ℂ`. -/
theorem hasSum_second_moment (α : ℂ) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * ‖coh α n‖ ^ 2) (‖α‖ ^ 4 + ‖α‖ ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero]
  have h := ((hasSum_mean_number α).add (hasSum_norm_sq_coh α)).mul_left (‖α‖ ^ 2)
  convert h using 1
  · funext k
    rw [norm_sq_coh, norm_sq_coh, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · ring

/-! ### Resolution of the identity: number-state matrix elements -/

/-- Normalization integral: `∫ α : ℂ, ‖coh α n‖^2 = π` (Lebesgue measure `volume` on `ℂ`),
for every `n : ℕ`. -/
theorem integral_norm_sq_coh (n : ℕ) : ∫ α : ℂ, ‖coh α n‖ ^ 2 = Real.pi := by
  have key := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((2 * n : ℕ) : ℝ))
    (by norm_num) (by have := (Nat.cast_nonneg (2 * n) : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ)); linarith)
  have hpt : ∀ α : ℂ, ‖coh α n‖ ^ 2
      = (n.factorial : ℝ)⁻¹ * (‖α‖ ^ (((2 * n : ℕ) : ℝ)) * Real.exp (-‖α‖ ^ (2 : ℝ))) := by
    intro α
    rw [norm_sq_coh, Real.rpow_natCast, Real.rpow_two]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, key,
    show (((2 * n : ℕ) : ℝ) + 2) / 2 = (n : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Diagonal matrix element: `∫ α : ℂ, conj (coh α n) * coh α n = π` (Lebesgue measure on `ℂ`),
for every `n : ℕ`. -/
theorem integral_conj_coh_mul_coh_self (n : ℕ) :
    ∫ α : ℂ, (starRingEnd ℂ) (coh α n) * coh α n = (Real.pi : ℂ) := by
  have h : ∀ α : ℂ, (starRingEnd ℂ) (coh α n) * coh α n = ((‖coh α n‖ ^ 2 : ℝ) : ℂ) := by
    intro α
    rw [Complex.conj_mul', ofReal_pow]
  simp_rw [h]
  rw [integral_complex_ofReal, integral_norm_sq_coh]

/-- Polar form of Mathlib's complex polar coordinates: for every `p : ℝ × ℝ`,
`Complex.polarCoord.symm p = p.1 * cexp (p.2 * I)`. -/
theorem polarCoord_symm_eq_exp (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * cexp ((p.2 : ℂ) * I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]

/-- Coherent amplitude in polar form: for all real `r θ` and `n : ℕ`,
`coh (r * cexp (θ I)) n = (exp (-r^2/2) * r^n / √(n!)) * cexp (θ I)^n`. -/
theorem coh_polar (r θ : ℝ) (n : ℕ) :
    coh ((r : ℂ) * cexp ((θ : ℂ) * I)) n
      = ((Real.exp (-r ^ 2 / 2) * r ^ n / Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)
        * cexp ((θ : ℂ) * I) ^ n := by
  have hn : ‖(r : ℂ) * cexp ((θ : ℂ) * I)‖ ^ 2 = r ^ 2 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  simp only [coh, hn, mul_pow]
  push_cast
  ring

/-- Product of polar phases: for all real `θ` and `m n : ℕ`,
`conj (cexp (θ I)^m) * cexp (θ I)^n = cexp ((n - m) * I * θ)` with `n - m` computed in `ℤ`. -/
theorem conj_phase_mul_phase (θ : ℝ) (m n : ℕ) :
    (starRingEnd ℂ) (cexp ((θ : ℂ) * I) ^ m) * cexp ((θ : ℂ) * I) ^ n
      = cexp ((((n : ℤ) - m : ℤ) : ℂ) * I * θ) := by
  rw [map_pow, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I]
  push_cast
  ring

/-- The coherent-state integrand in polar coordinates: for all `m n : ℕ` and `p : ℝ × ℝ`,
`p.1 • (conj (coh α m) * coh α n)` at `α = Complex.polarCoord.symm p` equals
`(p.1^(m+n+1) * exp (-p.1^2) / (√(m!) * √(n!))) * cexp ((n - m) * I * p.2)`
(with `n - m` computed in `ℤ`). -/
theorem polar_integrand (m n : ℕ) (p : ℝ × ℝ) :
    p.1 • ((starRingEnd ℂ) (coh (Complex.polarCoord.symm p) m) * coh (Complex.polarCoord.symm p) n)
      = ((p.1 ^ (m + n + 1) * Real.exp (-p.1 ^ 2)
          / (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ)) : ℝ) : ℂ)
        * cexp ((((n : ℤ) - m : ℤ) : ℂ) * I * p.2) := by
  rw [polarCoord_symm_eq_exp, coh_polar, coh_polar, ← conj_phase_mul_phase, Complex.real_smul]
  have hx : Real.exp (-p.1 ^ 2) = Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.1 ^ 2 / 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hx]
  simp only [map_mul, conj_ofReal]
  push_cast
  ring

/-- Angular integral: for every nonzero integer `k`,
`∫ θ in Ioo (-π) π, cexp (k * I * θ) = 0` (Lebesgue measure). -/
theorem integral_cexp_int_mul_I {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in Ioo (-Real.pi) Real.pi, cexp ((k : ℂ) * I * θ) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_exp_mul_complex (by simp [hk, I_ne_zero])]
  have h : cexp ((k : ℂ) * I * (Real.pi : ℂ)) = cexp ((k : ℂ) * I * ((-Real.pi : ℝ) : ℂ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩
  rw [h, sub_self, zero_div]

/-- Off-diagonal matrix elements vanish: for `m n : ℕ` with `m ≠ n`,
`∫ α : ℂ, conj (coh α m) * coh α n = 0` (Bochner integral for Lebesgue measure on `ℂ`; the
integrand is integrable by `integrable_conj_coh_mul_coh`, so the value is not the default `0` of
a non-integrable function). -/
theorem integral_conj_coh_mul_coh_of_ne {m n : ℕ} (hmn : m ≠ n) :
    ∫ α : ℂ, (starRingEnd ℂ) (coh α m) * coh α n = 0 := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  simp_rw [polar_integrand m n]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul
    (fun r : ℝ => ((r ^ (m + n + 1) * Real.exp (-r ^ 2)
          / (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ)) : ℝ) : ℂ))
    (fun θ : ℝ => cexp ((((n : ℤ) - m : ℤ) : ℂ) * I * θ)),
    integral_cexp_int_mul_I (by omega), mul_zero]

/-- Number-state matrix elements of the coherent-state integral: for all `m n : ℕ`,
`∫ α : ℂ, conj (coh α m) * coh α n = if m = n then π else 0` (Lebesgue measure on `ℂ`). -/
theorem integral_conj_coh_mul_coh (m n : ℕ) :
    ∫ α : ℂ, (starRingEnd ℂ) (coh α m) * coh α n = if m = n then (Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h
    exact integral_conj_coh_mul_coh_self m
  · exact integral_conj_coh_mul_coh_of_ne h

/-- Resolution of the identity on number states: for all `m n : ℕ`,
`(1/π) * ∫ α : ℂ, conj (coh α m) * coh α n = if m = n then 1 else 0`
(Bochner integral for Lebesgue measure `volume` on `ℂ`; the integrand is integrable by
`integrable_conj_coh_mul_coh`). -/
theorem resolution_fock (m n : ℕ) :
    (1 / (Real.pi : ℂ)) * ∫ α : ℂ, (starRingEnd ℂ) (coh α m) * coh α n
      = if m = n then 1 else 0 := by
  rw [integral_conj_coh_mul_coh]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  split_ifs
  · field_simp
  · simp

/-- For every `k : ℕ`, `x ↦ ‖x‖ ^ (k : ℝ) * exp (-‖x‖ ^ (2 : ℝ))` is Lebesgue integrable on `ℂ`. -/
theorem integrable_norm_pow_mul_gauss (k : ℕ) :
    Integrable (fun x : ℂ => ‖x‖ ^ (k : ℝ) * Real.exp (-‖x‖ ^ (2 : ℝ))) := by
  apply Integrable.of_integral_ne_zero
  rw [Complex.integral_rpow_mul_exp_neg_rpow (by norm_num)
    (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)]
  have hG : 0 < Real.Gamma (((k : ℝ) + 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
  exact (mul_pos (by positivity) hG).ne'

/-- For all `m n : ℕ`, `α ↦ conj (coh α m) * coh α n` is Lebesgue integrable on `ℂ`. -/
theorem integrable_conj_coh_mul_coh (m n : ℕ) :
    Integrable (fun α : ℂ => (starRingEnd ℂ) (coh α m) * coh α n) := by
  have hc : Continuous (fun α : ℂ => (starRingEnd ℂ) (coh α m) * coh α n) := by
    unfold coh
    fun_prop
  refine ((integrable_norm_pow_mul_gauss (m + n)).const_mul
    (1 / (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ)))).mono'
    hc.aestronglyMeasurable (Filter.Eventually.of_forall (fun α => le_of_eq ?_))
  rw [norm_mul, Complex.norm_conj, norm_coh, norm_coh, Real.rpow_natCast, Real.rpow_two]
  have hx : Real.exp (-‖α‖ ^ 2) = Real.exp (-‖α‖ ^ 2 / 2) * Real.exp (-‖α‖ ^ 2 / 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hx]
  ring

/-- Resolution of the identity for finitely supported amplitudes: for every finite set
`s : Finset ℕ` and all `φ ψ : ℕ → ℂ`, with `A α = ∑_{m ∈ s} conj (coh α m) * φ m` and
`B α = ∑_{n ∈ s} conj (coh α n) * ψ n`, one has
`(1/π) * ∫ α : ℂ, conj (A α) * B α = ∑_{n ∈ s} conj (φ n) * ψ n` (Bochner integral for Lebesgue
measure on `ℂ`; the integrand is a finite sum of constant multiples of the integrable functions of
`integrable_conj_coh_mul_coh`). -/
theorem resolution_finset (s : Finset ℕ) (φ ψ : ℕ → ℂ) :
    (1 / (Real.pi : ℂ)) * ∫ α : ℂ, (starRingEnd ℂ) (∑ m ∈ s, (starRingEnd ℂ) (coh α m) * φ m)
        * ∑ n ∈ s, (starRingEnd ℂ) (coh α n) * ψ n
      = ∑ n ∈ s, (starRingEnd ℂ) (φ n) * ψ n := by
  have expand : ∀ α : ℂ, (starRingEnd ℂ) (∑ m ∈ s, (starRingEnd ℂ) (coh α m) * φ m)
        * ∑ n ∈ s, (starRingEnd ℂ) (coh α n) * ψ n
      = ∑ m ∈ s, ∑ n ∈ s,
          ((starRingEnd ℂ) (φ m) * ψ n) * ((starRingEnd ℂ) (coh α n) * coh α m) := by
    intro α
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
    simp only [map_mul, Complex.conj_conj]
    ring
  have inner : ∀ m ∈ s, ∫ α : ℂ, ∑ n ∈ s,
        ((starRingEnd ℂ) (φ m) * ψ n) * ((starRingEnd ℂ) (coh α n) * coh α m)
      = (starRingEnd ℂ) (φ m) * ψ m * (Real.pi : ℂ) := by
    intro m hm
    rw [integral_finset_sum s (fun n _ => (integrable_conj_coh_mul_coh n m).const_mul _)]
    simp_rw [integral_const_mul, integral_conj_coh_mul_coh, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' s m, if_pos hm]
  simp_rw [expand]
  rw [integral_finset_sum s (fun m _ => integrable_finset_sum s
      (fun n _ => (integrable_conj_coh_mul_coh n m).const_mul _)),
    Finset.sum_congr rfl inner, ← Finset.sum_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

open Filter Topology

/-! ### Resolution of the identity on square-summable sequences -/

/-- Coherent-state overlap `cohOverlap ψ α = ∑' n, conj (coh α n) * ψ n` (Mathlib's `tsum`, which
is `0` for a non-summable family; for square-summable `ψ` the series converges, see
`hasSum_cohOverlap`). -/
noncomputable def cohOverlap (ψ : ℕ → ℂ) (α : ℂ) : ℂ :=
  ∑' n, (starRingEnd ℂ) (coh α n) * ψ n

/-- Truncated overlap `cohOverlapN N ψ α = ∑_{n < N} conj (coh α n) * ψ n` (a finite sum). -/
noncomputable def cohOverlapN (N : ℕ) (ψ : ℕ → ℂ) (α : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, (starRingEnd ℂ) (coh α n) * ψ n

/-- A sequence `ψ : ℕ → ℂ` with `Memℓp ψ 2` has summable squared norms `n ↦ ‖ψ n‖^2`. -/
theorem summable_norm_sq_of_memℓp {ψ : ℕ → ℂ} (hψ : Memℓp ψ 2) :
    Summable (fun n => ‖ψ n‖ ^ 2) := by
  have h := hψ.summable (by norm_num)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- If `n ↦ ‖a n‖^2` and `n ↦ ‖b n‖^2` are summable (`a b : ℕ → ℂ`), then
`n ↦ conj (a n) * b n` is summable. -/
theorem summable_conj_mul {a b : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖ ^ 2))
    (hb : Summable (fun n => ‖b n‖ ^ 2)) :
    Summable (fun n => (starRingEnd ℂ) (a n) * b n) := by
  refine Summable.of_norm_bounded ((ha.add hb).div_const 2) (fun n => ?_)
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖a n‖ - ‖b n‖)]

/-- For `ψ : ℕ → ℂ` with `Memℓp ψ 2` and every `α : ℂ`, the series
`∑ n, conj (coh α n) * ψ n` converges to `cohOverlap ψ α`. -/
theorem hasSum_cohOverlap {ψ : ℕ → ℂ} (hψ : Memℓp ψ 2) (α : ℂ) :
    HasSum (fun n => (starRingEnd ℂ) (coh α n) * ψ n) (cohOverlap ψ α) :=
  (summable_conj_mul (hasSum_norm_sq_coh α).summable (summable_norm_sq_of_memℓp hψ)).hasSum

/-- For `ψ : ℕ → ℂ` with `Memℓp ψ 2` and every `α : ℂ`, `cohOverlapN N ψ α → cohOverlap ψ α`
as `N → ∞`. -/
theorem tendsto_cohOverlapN {ψ : ℕ → ℂ} (hψ : Memℓp ψ 2) (α : ℂ) :
    Tendsto (fun N => cohOverlapN N ψ α) atTop (𝓝 (cohOverlap ψ α)) :=
  (hasSum_cohOverlap hψ α).tendsto_sum_nat

/-- Each amplitude `α ↦ coh α n` is continuous on `ℂ` (every `n : ℕ`). -/
theorem continuous_coh (n : ℕ) : Continuous (fun α : ℂ => coh α n) := by
  unfold coh
  fun_prop

/-- For every `N : ℕ` and `ψ : ℕ → ℂ`, `α ↦ cohOverlapN N ψ α` is continuous on `ℂ`. -/
theorem continuous_cohOverlapN (N : ℕ) (ψ : ℕ → ℂ) : Continuous (cohOverlapN N ψ) := by
  unfold cohOverlapN
  exact continuous_finset_sum _
    (fun n _ => (Complex.continuous_conj.comp (continuous_coh n)).mul continuous_const)

/-- For `ψ : ℕ → ℂ` with `Memℓp ψ 2`, `α ↦ cohOverlap ψ α` is measurable on `ℂ`. -/
theorem measurable_cohOverlap {ψ : ℕ → ℂ} (hψ : Memℓp ψ 2) : Measurable (cohOverlap ψ) :=
  measurable_of_tendsto_metrizable (fun N => (continuous_cohOverlapN N ψ).measurable)
    (tendsto_pi_nhds.2 (fun α => tendsto_cohOverlapN hψ α))

/-- For every `n : ℕ` and `c : ℂ`, `α ↦ conj (coh α n) * c` is in `L²(ℂ)` (Lebesgue measure). -/
theorem memLp_conj_coh_mul (n : ℕ) (c : ℂ) :
    MemLp (fun α : ℂ => (starRingEnd ℂ) (coh α n) * c) 2 := by
  have hc : Continuous (fun α : ℂ => (starRingEnd ℂ) (coh α n) * c) :=
    (Complex.continuous_conj.comp (continuous_coh n)).mul continuous_const
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have hi : Integrable (fun α : ℂ => ‖coh α n‖ ^ 2) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_norm_sq_coh]
    exact Real.pi_ne_zero
  refine (hi.mul_const (‖c‖ ^ 2)).congr (Eventually.of_forall (fun α => ?_))
  simp only [norm_mul, Complex.norm_conj, mul_pow]

/-- For every finite `s : Finset ℕ` and `χ : ℕ → ℂ`, `α ↦ ∑_{n ∈ s} conj (coh α n) * χ n` is in
`L²(ℂ)` (Lebesgue measure). -/
theorem memLp_finset_overlap (s : Finset ℕ) (χ : ℕ → ℂ) :
    MemLp (fun α : ℂ => ∑ n ∈ s, (starRingEnd ℂ) (coh α n) * χ n) 2 :=
  memLp_finset_sum s (fun n _ => memLp_conj_coh_mul n (χ n))

/-- For every `N : ℕ` and `ψ : ℕ → ℂ`, `cohOverlapN N ψ` is in `L²(ℂ)` (Lebesgue measure). -/
theorem memLp_cohOverlapN (N : ℕ) (ψ : ℕ → ℂ) : MemLp (cohOverlapN N ψ) 2 :=
  memLp_finset_overlap (Finset.range N) ψ

/-- Finite isometry, real form: for every finite `s : Finset ℕ` and `χ : ℕ → ℂ`,
`∫ α : ℂ, ‖∑_{n ∈ s} conj (coh α n) * χ n‖^2 = π * ∑_{n ∈ s} ‖χ n‖^2`. -/
theorem integral_norm_sq_finset_overlap (s : Finset ℕ) (χ : ℕ → ℂ) :
    ∫ α : ℂ, ‖∑ n ∈ s, (starRingEnd ℂ) (coh α n) * χ n‖ ^ 2
      = Real.pi * ∑ n ∈ s, ‖χ n‖ ^ 2 := by
  have h := resolution_finset s χ χ
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
  have e1 : ∀ α : ℂ, (((‖∑ n ∈ s, (starRingEnd ℂ) (coh α n) * χ n‖ ^ 2 : ℝ)) : ℂ)
      = (starRingEnd ℂ) (∑ n ∈ s, (starRingEnd ℂ) (coh α n) * χ n)
          * ∑ n ∈ s, (starRingEnd ℂ) (coh α n) * χ n := fun α => by
    rw [ofReal_pow, Complex.conj_mul']
  simp_rw [e1]
  have e2 : ∑ n ∈ s, (starRingEnd ℂ) (χ n) * χ n = ((∑ n ∈ s, ‖χ n‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl (fun n _ => Complex.conj_mul' (χ n))
  rw [e2] at h
  push_cast at h ⊢
  rw [← h]
  field_simp

/-- Finite isometry, lower-integral form: for every finite `s : Finset ℕ` and `χ : ℕ → ℂ`,
`∫⁻ α : ℂ, ‖∑_{n ∈ s} conj (coh α n) * χ n‖ₑ^2 = ENNReal.ofReal (π * ∑_{n ∈ s} ‖χ n‖^2)`. -/
theorem lintegral_finset_overlap (s : Finset ℕ) (χ : ℕ → ℂ) :
    ∫⁻ α : ℂ, ‖∑ n ∈ s, (starRingEnd ℂ) (coh α n) * χ n‖ₑ ^ 2
      = ENNReal.ofReal (Real.pi * ∑ n ∈ s, ‖χ n‖ ^ 2) := by
  have hint := (memLp_two_iff_integrable_sq_norm (memLp_finset_overlap s χ).1).mp
    (memLp_finset_overlap s χ)
  have e : ∀ α : ℂ, ‖∑ n ∈ s, (starRingEnd ℂ) (coh α n) * χ n‖ₑ ^ 2
      = ENNReal.ofReal (‖∑ n ∈ s, (starRingEnd ℂ) (coh α n) * χ n‖ ^ 2) := fun α => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun α => by positivity)),
    integral_norm_sq_finset_overlap]

/-- For nonnegative summable `f : ℕ → ℝ` and all `N M : ℕ`,
`∑_{n ∈ [N, M)} f n ≤ ∑' k, f (k + N)`. -/
theorem sum_Ico_le_tail {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf : Summable f) (N M : ℕ) :
    ∑ n ∈ Finset.Ico N M, f n ≤ ∑' k, f (k + N) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [add_comm N]
  exact ((summable_nat_add_iff N).mpr hf).sum_le_tsum _ (fun k _ => hf0 _)

/-- For `N ≤ M`, `cohOverlapN M ψ α - cohOverlapN N ψ α = ∑_{n ∈ [N, M)} conj (coh α n) * ψ n`
(any `ψ : ℕ → ℂ`, `α : ℂ`). -/
theorem cohOverlapN_sub {N M : ℕ} (h : N ≤ M) (ψ : ℕ → ℂ) (α : ℂ) :
    cohOverlapN M ψ α - cohOverlapN N ψ α
      = ∑ n ∈ Finset.Ico N M, (starRingEnd ℂ) (coh α n) * ψ n := by
  rw [Finset.sum_Ico_eq_sub _ h]
  rfl

/-- Tail bound (Fatou): for `ψ : ℕ → ℂ` with `Memℓp ψ 2` and every `N : ℕ`,
`∫⁻ α : ℂ, ‖cohOverlap ψ α - cohOverlapN N ψ α‖ₑ^2 ≤ ENNReal.ofReal (π * ∑' k, ‖ψ (k + N)‖^2)`. -/
theorem lintegral_sub_cohOverlapN_le {ψ : ℕ → ℂ} (hψ : Memℓp ψ 2) (N : ℕ) :
    ∫⁻ α : ℂ, ‖cohOverlap ψ α - cohOverlapN N ψ α‖ₑ ^ 2
      ≤ ENNReal.ofReal (Real.pi * ∑' k, ‖ψ (k + N)‖ ^ 2) := by
  have hlim : ∀ α : ℂ, Tendsto (fun M => ‖cohOverlapN M ψ α - cohOverlapN N ψ α‖ₑ ^ 2) atTop
      (𝓝 (‖cohOverlap ψ α - cohOverlapN N ψ α‖ₑ ^ 2)) := by
    intro α
    have h1 := (tendsto_cohOverlapN hψ α).sub_const (cohOverlapN N ψ α)
    exact ((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_enorm.tendsto _).comp h1)
  have hmeas : ∀ M : ℕ, AEMeasurable (fun α : ℂ => ‖cohOverlapN M ψ α - cohOverlapN N ψ α‖ₑ ^ 2) :=
    fun M => ((ENNReal.continuous_pow 2).comp (continuous_enorm.comp
      ((continuous_cohOverlapN M ψ).sub (continuous_cohOverlapN N ψ)))).measurable.aemeasurable
  calc ∫⁻ α : ℂ, ‖cohOverlap ψ α - cohOverlapN N ψ α‖ₑ ^ 2
      = ∫⁻ α : ℂ, liminf (fun M => ‖cohOverlapN M ψ α - cohOverlapN N ψ α‖ₑ ^ 2) atTop := by
        congr 1
        funext α
        exact ((hlim α).liminf_eq).symm
    _ ≤ liminf (fun M => ∫⁻ α : ℂ, ‖cohOverlapN M ψ α - cohOverlapN N ψ α‖ₑ ^ 2) atTop :=
        lintegral_liminf_le' hmeas
    _ ≤ ENNReal.ofReal (Real.pi * ∑' k, ‖ψ (k + N)‖ ^ 2) := by
        refine liminf_le_of_frequently_le' (Eventually.frequently
          ((eventually_ge_atTop N).mono (fun M hM => ?_)))
        simp_rw [cohOverlapN_sub hM]
        rw [lintegral_finset_overlap]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (sum_Ico_le_tail (fun n => by positivity) (summable_norm_sq_of_memℓp hψ) N M)
          Real.pi_pos.le)

/-- `eLpNorm f 2 = (∫⁻ α, ‖f α‖ₑ^2)^(1/2)` for every `f : ℂ → ℂ` (Lebesgue measure on `ℂ`). -/
theorem eLpNorm_two_eq (f : ℂ → ℂ) :
    eLpNorm f 2 volume = (∫⁻ α : ℂ, ‖f α‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

/-- For `ψ : ℕ → ℂ` with `Memℓp ψ 2`, `cohOverlap ψ` is in `L²(ℂ)` (Lebesgue measure). -/
theorem memLp_cohOverlap {ψ : ℕ → ℂ} (hψ : Memℓp ψ 2) : MemLp (cohOverlap ψ) 2 := by
  refine ⟨(measurable_cohOverlap hψ).aestronglyMeasurable, ?_⟩
  have h := lintegral_sub_cohOverlapN_le hψ 0
  simp only [cohOverlapN, Finset.range_zero, Finset.sum_empty, sub_zero] at h
  rw [eLpNorm_two_eq]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)

/-- For `ψ : ℕ → ℂ` with `Memℓp ψ 2`, the truncations `cohOverlapN N ψ` converge to
`cohOverlap ψ` in `L²(ℂ)` (as elements of `Lp ℂ 2 volume`) when `N → ∞`. -/
theorem tendsto_toLp_cohOverlapN {ψ : ℕ → ℂ} (hψ : Memℓp ψ 2) :
    Tendsto (fun N => (memLp_cohOverlapN N ψ).toLp (cohOverlapN N ψ)) atTop
      (𝓝 ((memLp_cohOverlap hψ).toLp (cohOverlap ψ))) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have hb : ∀ N : ℕ, eLpNorm (cohOverlapN N ψ - cohOverlap ψ) 2 volume
      ≤ ENNReal.ofReal (Real.pi * ∑' k, ‖ψ (k + N)‖ ^ 2) ^ (1 / 2 : ℝ) := by
    intro N
    rw [eLpNorm_sub_comm, eLpNorm_two_eq]
    exact ENNReal.rpow_le_rpow (lintegral_sub_cohOverlapN_le hψ N) (by norm_num)
  have ht : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.pi * ∑' k, ‖ψ (k + N)‖ ^ 2) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ∑' k, ‖ψ (k + N)‖ ^ 2) atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun n => ‖ψ n‖ ^ 2)
    have h2 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto _).comp (h1.const_mul Real.pi))
    simpa using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun N => zero_le _) hb

/-- `L²` inner product of two `toLp` classes: for `f g : ℂ → ℂ` in `L²(ℂ)`,
`inner ℂ (toLp f) (toLp g) = ∫ α, conj (f α) * g α`. -/
theorem inner_toLp_eq {f g : ℂ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ α : ℂ, (starRingEnd ℂ) (f α) * g α := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with α h1 h2
  rw [h1, h2, RCLike.inner_apply']

/-- For all `φ ψ : lp (fun _ : ℕ => ℂ) 2`, `α ↦ conj (cohOverlap φ α) * cohOverlap ψ α` is
Lebesgue integrable on `ℂ`. -/
theorem integrable_conj_cohOverlap_mul (φ ψ : lp (fun _ : ℕ => ℂ) 2) :
    Integrable (fun α : ℂ => (starRingEnd ℂ) (cohOverlap φ α) * cohOverlap ψ α) := by
  have hf := memLp_cohOverlap (lp.memℓp φ)
  have hg := memLp_cohOverlap (lp.memℓp ψ)
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp _) (hg.toLp _)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with α h1 h2
  rw [h1, h2, RCLike.inner_apply']

/-- Resolution of the identity on `ℓ²(ℕ, ℂ)`: for all `φ ψ : lp (fun _ : ℕ => ℂ) 2`, with
`cohOverlap ψ α = ∑' n, conj (coh α n) * ψ n` (Mathlib's `tsum`),
`(1/π) * ∫ α : ℂ, conj (cohOverlap φ α) * cohOverlap ψ α = ∑' n, conj (φ n) * ψ n`
(Bochner integral for Lebesgue measure on `ℂ`, Mathlib's `tsum` on the right; the series
converge by `hasSum_cohOverlap` and `summable_conj_mul`, and the integrand is integrable by
`integrable_conj_cohOverlap_mul`). -/
theorem resolution_lp (φ ψ : lp (fun _ : ℕ => ℂ) 2) :
    (1 / (Real.pi : ℂ)) * ∫ α : ℂ, (starRingEnd ℂ) (cohOverlap φ α) * cohOverlap ψ α
      = ∑' n, (starRingEnd ℂ) (φ n) * ψ n := by
  have hφ := lp.memℓp φ
  have hψ := lp.memℓp ψ
  have hlim := (tendsto_toLp_cohOverlapN hφ).inner (𝕜 := ℂ) (tendsto_toLp_cohOverlapN hψ)
  rw [inner_toLp_eq] at hlim
  have hval : ∀ N : ℕ, inner ℂ ((memLp_cohOverlapN N φ).toLp (cohOverlapN N φ))
      ((memLp_cohOverlapN N ψ).toLp (cohOverlapN N ψ))
      = (Real.pi : ℂ) * ∑ n ∈ Finset.range N, (starRingEnd ℂ) (φ n) * ψ n := by
    intro N
    rw [inner_toLp_eq, ← resolution_finset (Finset.range N) φ ψ]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    rfl
  simp_rw [hval] at hlim
  have hsum := ((summable_conj_mul (summable_norm_sq_of_memℓp hφ)
    (summable_norm_sq_of_memℓp hψ)).hasSum.tendsto_sum_nat).const_mul (Real.pi : ℂ)
  have heq := tendsto_nhds_unique hlim hsum
  rw [heq]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Resolution of the identity on `ℓ²(ℕ, ℂ)` in inner-product form: for all
`φ ψ : lp (fun _ : ℕ => ℂ) 2`,
`(1/π) * ∫ α : ℂ, conj (cohOverlap φ α) * cohOverlap ψ α = inner ℂ φ ψ`
(Lebesgue measure on `ℂ`; the `ℓ²` inner product is conjugate-linear in its first argument). -/
theorem resolution_lp_inner (φ ψ : lp (fun _ : ℕ => ℂ) 2) :
    (1 / (Real.pi : ℂ)) * ∫ α : ℂ, (starRingEnd ℂ) (cohOverlap φ α) * cohOverlap ψ α
      = inner ℂ φ ψ := by
  rw [resolution_lp, lp.inner_eq_tsum]
  simp only [RCLike.inner_apply']

/-- Isometry of the coherent-state transform: for every `ψ : lp (fun _ : ℕ => ℂ) 2`,
`∫ α : ℂ, ‖cohOverlap ψ α‖^2 = π * ‖ψ‖^2` (Lebesgue measure on `ℂ`, `ℓ²` norm on the right). -/
theorem integral_norm_sq_cohOverlap (ψ : lp (fun _ : ℕ => ℂ) 2) :
    ∫ α : ℂ, ‖cohOverlap ψ α‖ ^ 2 = Real.pi * ‖ψ‖ ^ 2 := by
  have h := resolution_lp_inner ψ ψ
  have e : ∀ α : ℂ, (starRingEnd ℂ) (cohOverlap ψ α) * cohOverlap ψ α
      = ((‖cohOverlap ψ α‖ ^ 2 : ℝ) : ℂ) := fun α => by
    rw [Complex.conj_mul', ofReal_pow]
  simp_rw [e] at h
  rw [integral_complex_ofReal] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : ((∫ α : ℂ, ‖cohOverlap ψ α‖ ^ 2 : ℝ) : ℂ) = (Real.pi : ℂ) * inner ℂ ψ ψ := by
    rw [← h]
    field_simp
  have h3 := congrArg Complex.re h2
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h3
  rw [h3]
  congr 1
  exact inner_self_eq_norm_sq (𝕜 := ℂ) ψ

/-! ### Summary -/

/-- Summary of this part (all statements unconditional except where a hypothesis is written):
(1) for real `ħ ≠ 0`, real `ω` and every `c : ℕ → ℂ`, exactly one family `φ : ℝ → ℕ → ℂ` has
every amplitude `t ↦ φ t n` differentiable at every real time, solves
`I * ħ * deriv (fun s => φ s n) t = ham ħ ω (φ t) n` for all `n` and `t`, and has `φ 0 = c`;
(2) for real `ħ ≠ 0`, real `ω`, `α : ℂ` and every family `φ : ℝ → ℕ → ℂ` whose amplitudes
`t ↦ φ t n` are differentiable at every real time and satisfy
`I * ħ * deriv (fun s => φ s n) t = ham ħ ω (φ t) n` for all `n` and `t`, with `φ 0 = coh α`:
`φ t = cexp (-I ω t / 2) • coh (α * cexp (-I ω t))` for every real `t`;
(3) for all `α : ℂ` and `n : ℕ`, `‖coh α n‖^2 = exp (-‖α‖^2) * ‖α‖^(2n) / n!`;
(4) for every `α : ℂ`, the series `∑ n, exp (-‖α‖^2) * ‖α‖^(2n) / n!` converges to `1`,
`∑ n, n * ‖coh α n‖^2` converges to `‖α‖^2`, and `∑ n, n^2 * ‖coh α n‖^2` converges to
`‖α‖^4 + ‖α‖^2`;
(5) for all `m n : ℕ`, `α ↦ conj (coh α m) * coh α n` is Lebesgue integrable on `ℂ` and
`(1/π) * ∫ α : ℂ, conj (coh α m) * coh α n = if m = n then 1 else 0`;
(6) for every finite set `s : Finset ℕ` and all `φ ψ : ℕ → ℂ`,
`(1/π) * ∫ α : ℂ, conj (∑_{m ∈ s} conj (coh α m) * φ m) * (∑_{n ∈ s} conj (coh α n) * ψ n)
= ∑_{n ∈ s} conj (φ n) * ψ n`;
(7) for every `ψ : lp (fun _ : ℕ => ℂ) 2` and `α : ℂ`, the series `∑ n, conj (coh α n) * ψ n`
converges to `cohOverlap ψ α`, and `cohOverlap ψ` is in `L²(ℂ)` (`MemLp (cohOverlap ψ) 2`);
(8) for all `φ ψ : lp (fun _ : ℕ => ℂ) 2`, `α ↦ conj (cohOverlap φ α) * cohOverlap ψ α` is
Lebesgue integrable on `ℂ`, and `(1/π) * ∫ α : ℂ, conj (cohOverlap φ α) * cohOverlap ψ α` equals
`∑' n, conj (φ n) * ψ n` and equals the `ℓ²` inner product `inner ℂ φ ψ`;
(9) for every `ψ : lp (fun _ : ℕ => ℂ) 2`, `∫ α : ℂ, ‖cohOverlap ψ α‖^2 = π * ‖ψ‖^2`. -/
theorem fock_extra_summary :
    (∀ (ħ ω : ℝ), ħ ≠ 0 → ∀ c : ℕ → ℂ, ∃! φ : ℝ → ℕ → ℂ,
      (∀ n : ℕ, Differentiable ℝ (fun s : ℝ => φ s n)) ∧
      (∀ (n : ℕ) (t : ℝ), I * ħ * deriv (fun s : ℝ => φ s n) t = ham ħ ω (φ t) n) ∧ φ 0 = c) ∧
    (∀ (ħ ω : ℝ), ħ ≠ 0 → ∀ (α : ℂ) (φ : ℝ → ℕ → ℂ),
      (∀ n : ℕ, Differentiable ℝ (fun s : ℝ => φ s n)) →
      (∀ (n : ℕ) (t : ℝ), I * ħ * deriv (fun s : ℝ => φ s n) t = ham ħ ω (φ t) n) →
      φ 0 = coh α → ∀ t : ℝ, φ t = cexp (-I * ω * t / 2) • coh (α * cexp (-I * ω * t))) ∧
    (∀ (α : ℂ) (n : ℕ),
      ‖coh α n‖ ^ 2 = Real.exp (-‖α‖ ^ 2) * ‖α‖ ^ (2 * n) / (n.factorial : ℝ)) ∧
    (∀ α : ℂ,
      HasSum (fun n : ℕ => Real.exp (-‖α‖ ^ 2) * ‖α‖ ^ (2 * n) / (n.factorial : ℝ)) 1 ∧
      HasSum (fun n : ℕ => (n : ℝ) * ‖coh α n‖ ^ 2) (‖α‖ ^ 2) ∧
      HasSum (fun n : ℕ => (n : ℝ) ^ 2 * ‖coh α n‖ ^ 2) (‖α‖ ^ 4 + ‖α‖ ^ 2)) ∧
    (∀ m n : ℕ, Integrable (fun α : ℂ => (starRingEnd ℂ) (coh α m) * coh α n) ∧
      (1 / (Real.pi : ℂ)) * ∫ α : ℂ, (starRingEnd ℂ) (coh α m) * coh α n
        = if m = n then 1 else 0) ∧
    (∀ (s : Finset ℕ) (φ ψ : ℕ → ℂ),
      (1 / (Real.pi : ℂ)) * ∫ α : ℂ, (starRingEnd ℂ) (∑ m ∈ s, (starRingEnd ℂ) (coh α m) * φ m)
        * ∑ n ∈ s, (starRingEnd ℂ) (coh α n) * ψ n
      = ∑ n ∈ s, (starRingEnd ℂ) (φ n) * ψ n) ∧
    (∀ ψ : lp (fun _ : ℕ => ℂ) 2,
      (∀ α : ℂ, HasSum (fun n => (starRingEnd ℂ) (coh α n) * ψ n) (cohOverlap ψ α)) ∧
      MemLp (cohOverlap ψ) 2) ∧
    (∀ φ ψ : lp (fun _ : ℕ => ℂ) 2,
      Integrable (fun α : ℂ => (starRingEnd ℂ) (cohOverlap φ α) * cohOverlap ψ α) ∧
      (1 / (Real.pi : ℂ)) * ∫ α : ℂ, (starRingEnd ℂ) (cohOverlap φ α) * cohOverlap ψ α
        = ∑' n, (starRingEnd ℂ) (φ n) * ψ n ∧
      (1 / (Real.pi : ℂ)) * ∫ α : ℂ, (starRingEnd ℂ) (cohOverlap φ α) * cohOverlap ψ α
        = inner ℂ φ ψ) ∧
    (∀ ψ : lp (fun _ : ℕ => ℂ) 2, ∫ α : ℂ, ‖cohOverlap ψ α‖ ^ 2 = Real.pi * ‖ψ‖ ^ 2) :=
  ⟨fun _ _ hħ c => schrodinger_ivp_existsUnique hħ c,
    fun _ _ hħ α _ hd hs h0 t => (coh_solution_unique hħ α hd hs h0 t).2,
    norm_sq_coh,
    fun α => ⟨hasSum_poisson α, hasSum_mean_number α, hasSum_second_moment α⟩,
    fun m n => ⟨integrable_conj_coh_mul_coh m n, resolution_fock m n⟩, resolution_finset,
    fun ψ => ⟨fun α => hasSum_cohOverlap (lp.memℓp ψ) α, memLp_cohOverlap (lp.memℓp ψ)⟩,
    fun φ ψ => ⟨integrable_conj_cohOverlap_mul φ ψ, resolution_lp φ ψ, resolution_lp_inner φ ψ⟩,
    integral_norm_sq_cohOverlap⟩

end W22Q0047

end Part_P4c_FockExtra

section Part_P4b_CoherentL2

namespace W22Q0047

open Complex MeasureTheory Filter Topology Polynomial
open scoped InnerProductSpace
open W22Q0058 (hermFun normC normC_pos hermPhys hermPoly hermFun_eq_poly hermL2 hermL2_ae
  inner_hermL2_left hermBasis coe_hermBasis adOp adOp_hermFun alphaOsc alphaOsc_pos alphaOsc_sq
  gaussTest dGauss hasDerivAt_gaussTest gaussTest_hermPoly memLp_two_poly_gauss)

/-! ## Gaussian integrability with a complex linear term -/

/-- For `0 < b` and a real polynomial `p`, `x ↦ p(x) exp (-b x^2)` is integrable on `ℝ`. -/
theorem integrable_poly_gauss {b : ℝ} (hb : 0 < b) (p : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval x * Real.exp (-b * x ^ 2)) := by
  have e : (fun x : ℝ => p.eval x * Real.exp (-b * x ^ 2)) =
      fun x => ∑ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i * (x ^ (i : ℝ) * Real.exp (-b * x ^ 2)) := by
    funext x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.rpow_natCast]
    ring
  rw [e]
  refine integrable_finset_sum _ fun i _ => ?_
  exact (integrable_rpow_mul_exp_neg_mul_sq hb
    (by have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; linarith)).const_mul _

/-- For `0 < b`, complex `B, C` and a real polynomial `p`,
`x ↦ p(x) exp (-b x^2 + B x + C)` (complex exponential) is integrable on `ℝ`. -/
theorem integrable_poly_cexp_quad {b : ℝ} (hb : 0 < b) (B C : ℂ) (p : ℝ[X]) :
    Integrable (fun x : ℝ => ((p.eval x : ℝ) : ℂ) * cexp (-(b : ℂ) * (x : ℂ) ^ 2 + B * x + C)) := by
  have hb2 : 0 < b / 2 := by positivity
  have hI := ((integrable_poly_gauss hb2 p).norm).const_mul
    (Real.exp (C.re + B.re ^ 2 / (2 * b)))
  refine hI.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, norm_mul, Real.norm_eq_abs (p.eval x),
    Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  have hre : (-(b : ℂ) * (x : ℂ) ^ 2 + B * x + C).re = -b * x ^ 2 + B.re * x + C.re := by
    simp [pow_two]
  rw [hre]
  have key : -b * x ^ 2 + B.re * x + C.re ≤ C.re + B.re ^ 2 / (2 * b) + (-(b / 2) * x ^ 2) := by
    have h0 : 0 ≤ (b * x - B.re) ^ 2 / (2 * b) := by positivity
    have e : (b * x - B.re) ^ 2 / (2 * b) = b / 2 * x ^ 2 - B.re * x + B.re ^ 2 / (2 * b) := by
      field_simp
      ring
    linarith
  calc |p.eval x| * Real.exp (-b * x ^ 2 + B.re * x + C.re)
      ≤ |p.eval x| * Real.exp (C.re + B.re ^ 2 / (2 * b) + (-(b / 2) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr key) (abs_nonneg _)
    _ = Real.exp (C.re + B.re ^ 2 / (2 * b)) * (|p.eval x| * Real.exp (-(b / 2) * x ^ 2)) := by
        rw [Real.exp_add]; ring

/-! ## The coherent-state wavefunction in `L²(ℝ)` -/

/-- The exponent of the coherent wavefunction of scale `a` and label `α ∈ ℂ`:
`-(a^2/2) x^2 + √2 a α x - α^2/2 - |α|^2/2`. -/
noncomputable def cohArg (a : ℝ) (α : ℂ) (x : ℝ) : ℂ :=
  -((a : ℂ) ^ 2 / 2) * (x : ℂ) ^ 2 + Real.sqrt 2 * a * α * x - α ^ 2 / 2 - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2

/-- The coherent-state wavefunction of scale `a` (meant for `0 < a`; for `a ≤ 0` the prefactor
`Real.sqrt (a/√π)` is `0`, so `cohWF a α = 0`):
`Φ_α(x) = (a/√π)^{1/2} exp (-(a^2/2) x^2 + √2 a α x - α^2/2 - |α|^2/2)`; for `0 < m, om, ħ` and
`a = √(m om/ħ)` this is the displaced Gaussian
`(m om/(π ħ))^{1/4} exp (-(m om/(2ħ))(x - x_α)^2 + i p_α x/ħ - i x_α p_α/(2ħ))`,
`x_α = √2 Re α / a`, `p_α = √2 ħ a Im α`. -/
noncomputable def cohWF (a : ℝ) (α : ℂ) (x : ℝ) : ℂ := (normC a 0 : ℂ) * cexp (cohArg a α x)

/-- `x ↦ (x : ℂ)` has derivative `1`. -/
theorem hasDerivAt_ofReal_id (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp

/-- Derivative of the exponent: `(cohArg a α)'(x) = -a^2 x + √2 a α`. -/
theorem hasDerivAt_cohArg (a : ℝ) (α : ℂ) (x : ℝ) :
    HasDerivAt (cohArg a α) (-(a : ℂ) ^ 2 * x + Real.sqrt 2 * a * α) x := by
  have h1 := hasDerivAt_ofReal_id x
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
    simpa using h1.pow 2
  have h3 := (h2.const_mul (-((a : ℂ) ^ 2 / 2))).add (h1.const_mul ((Real.sqrt 2 : ℂ) * a * α))
  have h4 := (h3.sub_const (α ^ 2 / 2)).sub_const (((‖α‖ ^ 2 : ℝ) : ℂ) / 2)
  refine (h4.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [cohArg, Pi.add_apply]

/-- Derivative of the coherent wavefunction: `Φ_α'(x) = Φ_α(x) (-a^2 x + √2 a α)`. -/
theorem hasDerivAt_cohWF (a : ℝ) (α : ℂ) (x : ℝ) :
    HasDerivAt (cohWF a α) (cohWF a α x * (-(a : ℂ) ^ 2 * x + Real.sqrt 2 * a * α)) x := by
  have h := ((hasDerivAt_cohArg a α x).cexp).const_mul (normC a 0 : ℂ)
  convert h using 1
  simp only [cohWF]
  ring

/-- **The coherent state is an eigenfunction of the annihilation operator.** For `a ≠ 0`, every
`α ∈ ℂ` and real `x`: `(a x Φ_α(x) + a⁻¹ Φ_α'(x)) / √2 = α Φ_α(x)`. -/
theorem ann_cohWF {a : ℝ} (ha : a ≠ 0) (α : ℂ) (x : ℝ) :
    (((a * x : ℝ) : ℂ) * cohWF a α x + ((a⁻¹ : ℝ) : ℂ) * deriv (cohWF a α) x) /
      ((Real.sqrt 2 : ℝ) : ℂ) = α * cohWF a α x := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; positivity
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
  rw [(hasDerivAt_cohWF a α x).deriv, div_eq_iff hs]
  push_cast
  field_simp
  ring

/-- The squared modulus of `Φ_α` is a normal density: for `0 < a`,
`|Φ_α(x)|^2 = gpdf (√2 Re α / a) (1/(2 a^2)) x`. -/
theorem norm_sq_cohWF {a : ℝ} (ha : 0 < a) (α : ℂ) (x : ℝ) :
    ‖cohWF a α x‖ ^ 2 = gpdf (Real.sqrt 2 * α.re / a) (1 / (2 * a ^ 2)) x := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [cohWF, norm_mul, Complex.norm_exp, Complex.norm_real, mul_pow, Real.norm_eq_abs,
    sq_abs, normC, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, gpdf]
  have hn : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : (cohArg a α x).re = -(a ^ 2 / 2) * x ^ 2 + Real.sqrt 2 * a * α.re * x -
      (α.re ^ 2 - α.im ^ 2) / 2 - (α.re ^ 2 + α.im ^ 2) / 2 := by
    simp only [cohArg, sub_re, add_re, mul_re, neg_re, div_re, ofReal_re, ofReal_im, pow_two,
      mul_im, neg_im, div_im]
    norm_num
    linear_combination (-(1 : ℝ) / 2) * hn
  rw [hre]
  have h2v : Real.sqrt (2 * Real.pi * (1 / (2 * a ^ 2))) = Real.sqrt Real.pi / a := by
    rw [show 2 * Real.pi * (1 / (2 * a ^ 2)) = Real.pi / a ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_sq ha.le]
  rw [h2v]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
  rw [inv_div]
  congr 2
  · field_simp
    ring_nf
    rw [hs]
    ring

/-- The quadratic exponent of a test function times `Φ_α`. -/
noncomputable def prodArg (a : ℝ) (α : ℂ) (x : ℝ) : ℂ :=
  -((a ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 + (Real.sqrt 2 * a * α) * x +
    (-α ^ 2 / 2 - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2)

/-- A test function `q(x) e^{-a^2 x^2/2}` times `Φ_α` is `N_0(a) q(x) exp (prodArg a α x)`. -/
theorem gaussTest_mul_cohWF (a : ℝ) (α : ℂ) (q : ℝ[X]) (x : ℝ) :
    ((gaussTest (a ^ 2 / 2) q x : ℝ) : ℂ) * cohWF a α x =
      (normC a 0 : ℂ) * (((q.eval x : ℝ)) : ℂ) * cexp (prodArg a α x) := by
  have key : ∀ u N e1 e2 : ℂ, u * cexp e1 * (N * cexp e2) = N * u * cexp (e1 + e2) := by
    intro u N e1 e2; rw [Complex.exp_add]; ring
  rw [gaussTest, ofReal_mul, ofReal_exp, cohWF, key]
  congr 2
  simp only [prodArg, cohArg]
  push_cast
  ring

/-- For `a ≠ 0` and every real polynomial `q`, `x ↦ q(x) e^{-a^2 x^2/2} Φ_α(x)` is integrable. -/
theorem integrable_gaussTest_mul_cohWF {a : ℝ} (ha : a ≠ 0) (α : ℂ) (q : ℝ[X]) :
    Integrable (fun x => ((gaussTest (a ^ 2 / 2) q x : ℝ) : ℂ) * cohWF a α x) := by
  have h := (integrable_poly_cexp_quad (b := a ^ 2) (by positivity) (Real.sqrt 2 * a * α)
    (-α ^ 2 / 2 - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2) q).const_mul (normC a 0 : ℂ)
  refine h.congr (Eventually.of_forall fun x => ?_)
  show _ = ((gaussTest (a ^ 2 / 2) q x : ℝ) : ℂ) * cohWF a α x
  rw [gaussTest_mul_cohWF, prodArg]
  ring

/-- **Overlap with the ground state.** For `0 < a` and every `α ∈ ℂ`:
`∫ ψ_0(x) Φ_α(x) dx = e^{-|α|^2/2}`, the Fock coefficient `coh α 0`. -/
theorem integral_hermFun_zero_mul_cohWF {a : ℝ} (ha : 0 < a) (α : ℂ) :
    ∫ x, (hermFun a 0 x : ℂ) * cohWF a α x = coh α 0 := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have e : (fun x => (hermFun a 0 x : ℂ) * cohWF a α x) =
      fun x : ℝ => ((normC a 0 : ℂ) * (normC a 0 : ℂ)) *
        cexp (-((a ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 + (Real.sqrt 2 * a * α) * x +
          (-α ^ 2 / 2 - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2)) := by
    funext x
    rw [← gaussTest_hermPoly, gaussTest_mul_cohWF, prodArg]
    simp [hermPoly, W22Q0058.hermPhys_zero]
  have hb : (-((a ^ 2 : ℝ) : ℂ)).re < 0 := by
    simp only [neg_re, ofReal_re]; nlinarith [sq_pos_of_pos ha]
  rw [e, integral_const_mul, integral_cexp_quadratic hb]
  have h1 : ((Real.pi : ℂ) / -(-((a ^ 2 : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
      ((Real.sqrt Real.pi / a : ℝ) : ℂ) := by
    rw [neg_neg, ← ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div' _ (sq_nonneg a),
      Real.sqrt_sq ha.le]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have h2 : (-α ^ 2 / 2 - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2) -
      ((Real.sqrt 2 : ℂ) * a * α) ^ 2 / (4 * -((a ^ 2 : ℝ) : ℂ)) = -((‖α‖ ^ 2 : ℝ) : ℂ) / 2 := by
    rw [mul_pow, mul_pow, hs2]
    push_cast
    field_simp
    ring
  have h3 : (normC a 0 : ℂ) * (normC a 0 : ℂ) * ((Real.sqrt Real.pi / a : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← ofReal_mul, W22Q0058.normC_sq ha.le]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [show a / Real.sqrt Real.pi * (Real.sqrt Real.pi / a) = 1 by field_simp]
    simp
  rw [h1, h2, ← mul_assoc, h3, one_mul, coh]
  simp [ofReal_exp]

/-- **Ladder recursion for the overlaps.** For `0 < a`, `α ∈ ℂ` and `n ∈ ℕ`:
`∫ ψ_{n+1} Φ_α = (α / √(n+1)) ∫ ψ_n Φ_α` (integration by parts with `a† ψ_n = √(n+1) ψ_{n+1}`
and `a Φ_α = α Φ_α`). -/
theorem integral_hermFun_succ_mul_cohWF {a : ℝ} (ha : 0 < a) (α : ℂ) (n : ℕ) :
    ∫ x, (hermFun a (n + 1) x : ℂ) * cohWF a α x =
      α / ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * ∫ x, (hermFun a n x : ℂ) * cohWF a α x := by
  set q := hermPoly a n with hq
  set G : ℝ[X] → ℝ → ℂ := fun r x => ((gaussTest (a ^ 2 / 2) r x : ℝ) : ℂ) * cohWF a α x with hG
  have hIG : ∀ r, Integrable (G r) := fun r => integrable_gaussTest_mul_cohWF ha.ne' α r
  have hψ : ∀ x, hermFun a n x = gaussTest (a ^ 2 / 2) q x := fun x => by
    rw [hq, gaussTest_hermPoly]
  have hxψ : ∀ x, x * hermFun a n x = gaussTest (a ^ 2 / 2) (Polynomial.X * q) x := fun x => by
    rw [hψ]; simp only [gaussTest, eval_mul, eval_X]; ring
  have hdψ : ∀ x, deriv (hermFun a n) x = gaussTest (a ^ 2 / 2) (dGauss (a ^ 2 / 2) q) x :=
    fun x => by rw [hq, ← gaussTest_hermPoly]; exact (hasDerivAt_gaussTest _ _ x).deriv
  -- `ψ_{n+1}` through the creation operator
  have hsucc : ∀ x, (hermFun a (n + 1) x : ℂ) * cohWF a α x =
      (((Real.sqrt ((n : ℝ) + 1))⁻¹ * a / Real.sqrt 2 : ℝ) : ℂ) * G (Polynomial.X * q) x -
        (((Real.sqrt ((n : ℝ) + 1))⁻¹ * a⁻¹ / Real.sqrt 2 : ℝ) : ℂ) * G (dGauss (a ^ 2 / 2) q) x := by
    intro x
    have h1 := congrFun (adOp_hermFun ha n) x
    simp only [adOp] at h1
    have hn : Real.sqrt ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : hermFun a (n + 1) x = (Real.sqrt ((n : ℝ) + 1))⁻¹ *
        ((a * (x * hermFun a n x) - a⁻¹ * deriv (hermFun a n) x) / Real.sqrt 2) := by
      rw [show a * (x * hermFun a n x) = a * x * hermFun a n x by ring, h1]
      field_simp
    rw [h2, hxψ, hdψ]
    simp only [hG]
    push_cast
    ring
  -- integration by parts
  have hIBP : ∫ x, G (dGauss (a ^ 2 / 2) q) x =
      ((a : ℂ) ^ 2) * (∫ x, G (Polynomial.X * q) x) - (Real.sqrt 2 * a * α) * ∫ x, G q x := by
    have hu : ∀ x, HasDerivAt (cohWF a α) (cohWF a α x * (-(a : ℂ) ^ 2 * x + Real.sqrt 2 * a * α)) x :=
      hasDerivAt_cohWF a α
    have hv : ∀ x, HasDerivAt (fun x => ((gaussTest (a ^ 2 / 2) q x : ℝ) : ℂ))
        ((gaussTest (a ^ 2 / 2) (dGauss (a ^ 2 / 2) q) x : ℝ) : ℂ) x :=
      fun x => (hasDerivAt_gaussTest _ q x).ofReal_comp
    have huv' : Integrable (fun x => cohWF a α x *
        ((gaussTest (a ^ 2 / 2) (dGauss (a ^ 2 / 2) q) x : ℝ) : ℂ)) :=
      (hIG _).congr (Eventually.of_forall fun x => by simp only [hG]; ring)
    have hlin : ∀ x, cohWF a α x * (-(a : ℂ) ^ 2 * x + Real.sqrt 2 * a * α) *
        ((gaussTest (a ^ 2 / 2) q x : ℝ) : ℂ) =
        -((a : ℂ) ^ 2) * G (Polynomial.X * q) x + (Real.sqrt 2 * a * α) * G q x := by
      intro x
      simp only [hG, gaussTest, eval_mul, eval_X]
      push_cast
      ring
    have hu'v : Integrable (fun x => cohWF a α x * (-(a : ℂ) ^ 2 * x + Real.sqrt 2 * a * α) *
        ((gaussTest (a ^ 2 / 2) q x : ℝ) : ℂ)) :=
      (((hIG _).const_mul _).add ((hIG q).const_mul _)).congr
        (Eventually.of_forall fun x => (hlin x).symm)
    have huv : Integrable (fun x => cohWF a α x * ((gaussTest (a ^ 2 / 2) q x : ℝ) : ℂ)) :=
      (hIG q).congr (Eventually.of_forall fun x => by simp only [hG]; ring)
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
    have e1 : ∫ x, G (dGauss (a ^ 2 / 2) q) x = ∫ x, cohWF a α x *
        ((gaussTest (a ^ 2 / 2) (dGauss (a ^ 2 / 2) q) x : ℝ) : ℂ) := by
      congr 1; funext x; simp only [hG]; ring
    rw [e1, h]
    have e2 : ∫ x, cohWF a α x * (-(a : ℂ) ^ 2 * x + Real.sqrt 2 * a * α) *
        ((gaussTest (a ^ 2 / 2) q x : ℝ) : ℂ) =
        -((a : ℂ) ^ 2) * (∫ x, G (Polynomial.X * q) x) + (Real.sqrt 2 * a * α) * ∫ x, G q x := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hIG _).const_mul _)
        ((hIG q).const_mul _)]
      congr 1; funext x; exact hlin x
    rw [e2]
    ring
  have e0 : ∫ x, (hermFun a n x : ℂ) * cohWF a α x = ∫ x, G q x := by
    congr 1; funext x; simp only [hG, hψ]
  have e3 : ∫ x, (hermFun a (n + 1) x : ℂ) * cohWF a α x =
      (((Real.sqrt ((n : ℝ) + 1))⁻¹ * a / Real.sqrt 2 : ℝ) : ℂ) * (∫ x, G (Polynomial.X * q) x) -
        (((Real.sqrt ((n : ℝ) + 1))⁻¹ * a⁻¹ / Real.sqrt 2 : ℝ) : ℂ) *
          ∫ x, G (dGauss (a ^ 2 / 2) q) x := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((hIG _).const_mul _)
      ((hIG _).const_mul _)]
    congr 1; funext x; exact hsucc x
  rw [e3, hIBP, e0]
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by rw [ofReal_ne_zero]; positivity
  have hn : ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by rw [ofReal_ne_zero]; positivity
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  push_cast
  field_simp
  ring

/-- **The coherent state's Hermite coefficients are the Fock amplitudes.** For `0 < a`, every
`α ∈ ℂ` and `n ∈ ℕ`: `∫ ψ_n(x) Φ_α(x) dx = e^{-|α|^2/2} α^n / √(n!)`. -/
theorem integral_hermFun_mul_cohWF {a : ℝ} (ha : 0 < a) (α : ℂ) (n : ℕ) :
    ∫ x, (hermFun a n x : ℂ) * cohWF a α x = coh α n := by
  induction n with
  | zero => exact integral_hermFun_zero_mul_cohWF ha α
  | succ n ih =>
    rw [integral_hermFun_succ_mul_cohWF ha α n, ih, coh, coh, sqrt_fact_succ, pow_succ]
    have hn : ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by rw [ofReal_ne_zero]; positivity
    have hf : ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
      rw [ofReal_ne_zero]; exact (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)).ne'
    field_simp
    ring

/-! ## The coherent state as a vector of `L²(ℝ)` and its Fock representation -/

/-- `Φ_α` is continuous. -/
theorem continuous_cohWF (a : ℝ) (α : ℂ) : Continuous (cohWF a α) := by
  unfold cohWF cohArg
  fun_prop

/-- For every real `a` and `α ∈ ℂ`, `Φ_α` is square integrable on `ℝ` (for `a ≤ 0` it is the zero
function, since then `N_0(a) = √(a/√π) = 0`). -/
theorem memLp_cohWF (a : ℝ) (α : ℂ) : MemLp (cohWF a α) 2 := by
  rcases le_or_gt a 0 with ha | ha
  · have h0 : cohWF a α = 0 := by
      funext x
      have : normC a 0 = 0 := Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ha
        (by positivity))
      simp [cohWF, this]
    rw [h0]; exact MemLp.zero
  · rw [memLp_two_iff_integrable_sq_norm (continuous_cohWF a α).aestronglyMeasurable]
    have hv : (0 : ℝ) < 1 / (2 * a ^ 2) := by positivity
    refine (integrable_gpdf (Real.sqrt 2 * α.re / a) hv).congr
      (Eventually.of_forall fun x => ?_)
    exact (norm_sq_cohWF ha α x).symm

/-- The coherent state `Φ_α` as an element of `L²(ℝ)`. -/
noncomputable def cohL2 (a : ℝ) (α : ℂ) : Lp ℂ 2 (volume : Measure ℝ) := (memLp_cohWF a α).toLp _

/-- `Φ_α` is normalized: `∫ |Φ_α|^2 = 1` for `0 < a`. -/
theorem integral_norm_sq_cohWF {a : ℝ} (ha : 0 < a) (α : ℂ) : ∫ x, ‖cohWF a α x‖ ^ 2 = 1 := by
  have hv : (0 : ℝ) < 1 / (2 * a ^ 2) := by positivity
  simp_rw [norm_sq_cohWF ha α]
  exact integral_gpdf _ hv

/-- **The `L²(ℝ)` coherent state is the Fock coherent state.** For `0 < a` and `α ∈ ℂ`, the
coordinates of `Φ_α` in the Hermite basis of `L²(ℝ)` are the Fock amplitudes:
`(hermBasis ha).repr (Φ_α) = |α⟩ = (e^{-|α|^2/2} α^n/√(n!))_n ∈ ℓ²(ℕ)`. -/
theorem hermBasis_repr_cohL2 {a : ℝ} (ha : 0 < a) (α : ℂ) :
    (hermBasis ha).repr (cohL2 a α) = cohLp α := by
  ext n
  rw [HilbertBasis.repr_apply_apply, coe_hermBasis, inner_hermL2_left]
  have e : ∫ x, (hermFun a n x : ℂ) * (cohL2 a α) x = ∫ x, (hermFun a n x : ℂ) * cohWF a α x := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_cohWF a α)] with x hx
    rw [cohL2, hx]
  rw [e, integral_hermFun_mul_cohWF ha α n]
  rfl

/-- For `0 < a`: `⟪ψ_n, Φ_α⟫ = e^{-|α|^2/2} α^n / √(n!)` in `L²(ℝ)`, `‖Φ_α‖ = 1`, and
`Φ_α = ∑ (e^{-|α|^2/2} α^n / √(n!)) ψ_n` with convergence in `L²(ℝ)`. -/
theorem cohL2_fock_expansion {a : ℝ} (ha : 0 < a) (α : ℂ) :
    (∀ n, ⟪hermL2 a n, cohL2 a α⟫_ℂ = coh α n) ∧ ‖cohL2 a α‖ = 1 ∧
      HasSum (fun n => coh α n • hermL2 a n) (cohL2 a α) := by
  have hc : ∀ n, ⟪hermL2 a n, cohL2 a α⟫_ℂ = coh α n := by
    intro n
    have h := congrArg (fun f : lp (fun _ : ℕ => ℂ) 2 => f n) (hermBasis_repr_cohL2 ha α)
    simp only [HilbertBasis.repr_apply_apply, coe_hermBasis] at h
    exact h
  refine ⟨hc, ?_, ?_⟩
  · rw [← (hermBasis ha).repr.norm_map, hermBasis_repr_cohL2, norm_cohLp]
  · have h := (W22Q0058.hermL2_expansion ha (cohL2 a α) (cohL2 a α)).1
    simp only [hc] at h
    exact h

/-! ## Position and momentum statistics of `Φ_α` (as integrals over `ℝ`) -/

/-- Mean position: `∫ x |Φ_α(x)|^2 dx = √2 Re α / a` for `0 < a`. -/
theorem integral_x_norm_sq_cohWF {a : ℝ} (ha : 0 < a) (α : ℂ) :
    ∫ x, x * ‖cohWF a α x‖ ^ 2 = Real.sqrt 2 * α.re / a := by
  have hv : (0 : ℝ) < 1 / (2 * a ^ 2) := by positivity
  simp_rw [norm_sq_cohWF ha α]
  exact integral_mul_gpdf _ hv

/-- Position variance: `∫ (x - √2 Re α / a)^2 |Φ_α(x)|^2 dx = 1/(2 a^2)` for `0 < a`. -/
theorem integral_var_x_cohWF {a : ℝ} (ha : 0 < a) (α : ℂ) :
    ∫ x, (x - Real.sqrt 2 * α.re / a) ^ 2 * ‖cohWF a α x‖ ^ 2 = 1 / (2 * a ^ 2) := by
  have hv : (0 : ℝ) < 1 / (2 * a ^ 2) := by positivity
  simp_rw [norm_sq_cohWF ha α]
  exact integral_sq_mul_gpdf _ hv

/-- `conj (Φ_α(x)) Φ_α'(x) = |Φ_α(x)|^2 (-a^2 x + √2 a α)`. -/
theorem conj_mul_deriv_cohWF (a : ℝ) (α : ℂ) (x : ℝ) :
    (starRingEnd ℂ) (cohWF a α x) * deriv (cohWF a α) x =
      ((‖cohWF a α x‖ ^ 2 : ℝ) : ℂ) * (-(a : ℂ) ^ 2 * x + Real.sqrt 2 * a * α) := by
  rw [(hasDerivAt_cohWF a α x).deriv, ← mul_assoc, Complex.conj_mul']
  push_cast
  ring

/-- **Mean momentum.** For `0 < a`, real `ħ` and `α ∈ ℂ`, with `p = -iħ d/dx`:
`∫ conj(Φ_α(x)) (-iħ Φ_α'(x)) dx = ħ √2 a Im α` (a real number). -/
theorem integral_momentum_cohWF {a : ℝ} (ha : 0 < a) (ħ : ℝ) (α : ℂ) :
    ∫ x, (starRingEnd ℂ) (cohWF a α x) * (-I * ħ * deriv (cohWF a α) x) =
      ((ħ * Real.sqrt 2 * a * α.im : ℝ) : ℂ) := by
  have hv : (0 : ℝ) < 1 / (2 * a ^ 2) := by positivity
  have hI0 : Integrable (fun x => ‖cohWF a α x‖ ^ 2) := by
    simp_rw [norm_sq_cohWF ha α]; exact integrable_gpdf _ hv
  have hI1 : Integrable (fun x => x * ‖cohWF a α x‖ ^ 2) := by
    simp_rw [norm_sq_cohWF ha α]; exact integrable_mul_gpdf _ hv
  have e : (fun x => (starRingEnd ℂ) (cohWF a α x) * (-I * ħ * deriv (cohWF a α) x)) =
      fun x => (I * ((ħ * a ^ 2 : ℝ) : ℂ)) * ((x * ‖cohWF a α x‖ ^ 2 : ℝ) : ℂ) +
        (-I * ((ħ * Real.sqrt 2 * a : ℝ) : ℂ) * α) * ((‖cohWF a α x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [show (starRingEnd ℂ) (cohWF a α x) * (-I * ħ * deriv (cohWF a α) x) =
      -I * ħ * ((starRingEnd ℂ) (cohWF a α x) * deriv (cohWF a α) x) by ring,
      conj_mul_deriv_cohWF]
    push_cast
    ring
  rw [e, integral_add ((hI1.ofReal).const_mul _) ((hI0.ofReal).const_mul _), integral_const_mul,
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_x_norm_sq_cohWF ha, integral_norm_sq_cohWF ha]
  have hk : ħ * a ^ 2 * (Real.sqrt 2 * α.re / a) = ħ * Real.sqrt 2 * a * α.re := by
    field_simp
  rw [mul_assoc I, ← ofReal_mul, hk]
  apply Complex.ext
  · simp only [add_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, neg_re, neg_im,
      ofReal_one, one_re, one_im]
    ring
  · simp only [add_im, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, neg_re, neg_im,
      ofReal_one, one_re, one_im]
    ring

/-- `|Φ_α'(x)|^2 = |Φ_α(x)|^2 (a^4 (x - √2 Re α / a)^2 + 2 a^2 (Im α)^2)` for `a ≠ 0`. -/
theorem norm_sq_deriv_cohWF {a : ℝ} (ha : a ≠ 0) (α : ℂ) (x : ℝ) :
    ‖deriv (cohWF a α) x‖ ^ 2 = ‖cohWF a α x‖ ^ 2 *
      (a ^ 4 * (x - Real.sqrt 2 * α.re / a) ^ 2 + 2 * a ^ 2 * α.im ^ 2) := by
  rw [(hasDerivAt_cohWF a α x).deriv, norm_mul, mul_pow]
  congr 1
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [add_re, add_im, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, pow_two]
  field_simp
  ring_nf
  rw [hs]
  ring

/-- **Second moment of momentum.** For `0 < a`, real `ħ` and `α ∈ ℂ`:
`∫ |ħ Φ_α'(x)|^2 dx = ħ^2 a^2 / 2 + (ħ √2 a Im α)^2`, i.e. `⟨p^2⟩ = ħ^2 a^2/2 + ⟨p⟩^2`. -/
theorem integral_momentum_sq_cohWF {a : ℝ} (ha : 0 < a) (ħ : ℝ) (α : ℂ) :
    ∫ x, ‖(ħ : ℂ) * deriv (cohWF a α) x‖ ^ 2 =
      ħ ^ 2 * a ^ 2 / 2 + (ħ * Real.sqrt 2 * a * α.im) ^ 2 := by
  have hv : (0 : ℝ) < 1 / (2 * a ^ 2) := by positivity
  have hI0 : Integrable (fun x => ‖cohWF a α x‖ ^ 2) := by
    simp_rw [norm_sq_cohWF ha α]; exact integrable_gpdf _ hv
  have hI2 : Integrable (fun x => (x - Real.sqrt 2 * α.re / a) ^ 2 * ‖cohWF a α x‖ ^ 2) := by
    simp_rw [norm_sq_cohWF ha α]
    have h := integrable_sq_mul_gpdf (Real.sqrt 2 * α.re / a) hv
    have h1 := integrable_mul_gpdf (Real.sqrt 2 * α.re / a) hv
    have h0 := integrable_gpdf (Real.sqrt 2 * α.re / a) hv
    refine ((h.sub (h1.const_mul (2 * (Real.sqrt 2 * α.re / a)))).add
      (h0.const_mul ((Real.sqrt 2 * α.re / a) ^ 2))).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have e : (fun x => ‖(ħ : ℂ) * deriv (cohWF a α) x‖ ^ 2) =
      fun x => (ħ ^ 2 * a ^ 4) * ((x - Real.sqrt 2 * α.re / a) ^ 2 * ‖cohWF a α x‖ ^ 2) +
        (2 * ħ ^ 2 * a ^ 2 * α.im ^ 2) * ‖cohWF a α x‖ ^ 2 := by
    funext x
    rw [norm_mul, mul_pow, norm_sq_deriv_cohWF ha.ne', Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [e, integral_add (hI2.const_mul _) (hI0.const_mul _), integral_const_mul, integral_const_mul,
    integral_var_x_cohWF ha, integral_norm_sq_cohWF ha]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  ring_nf
  rw [hs]
  ring

/-! ## Time evolution: the exact time-dependent Schrodinger equation -/

/-- The evolved coherent state `Φ(t, x) = e^{-i om t/2} Φ_{α e^{-i om t}}(x)`. -/
noncomputable def cohWFt (a om : ℝ) (α : ℂ) (t x : ℝ) : ℂ :=
  cexp (-I * om * t / 2) * cohWF a (α * cexp (-I * om * t)) x

/-- `|α e^{-i om t}| = |α|`. -/
theorem norm_rot (α : ℂ) (om t : ℝ) : ‖α * cexp (-I * om * t)‖ = ‖α‖ := by
  rw [norm_mul, Complex.norm_exp]
  simp

/-- Closed form of `Φ(t, x)` with the exponent written out. -/
theorem cohWFt_eq (a om : ℝ) (α : ℂ) (t x : ℝ) :
    cohWFt a om α t x = (normC a 0 : ℂ) * cexp (-I * om * t / 2 +
      (-((a : ℂ) ^ 2 / 2) * (x : ℂ) ^ 2 + Real.sqrt 2 * a * (α * cexp (-I * om * t)) * x -
        (α * cexp (-I * om * t)) ^ 2 / 2 - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2)) := by
  rw [cohWFt, cohWF, cohArg, norm_rot, Complex.exp_add]
  ring

/-- Time derivative of `Φ(t, x)`:
`∂_t Φ = Φ (-i om/2 - i om √2 a x β + i om β^2)`, `β = α e^{-i om t}`. -/
theorem hasDerivAt_cohWFt_t (a om : ℝ) (α : ℂ) (t x : ℝ) :
    HasDerivAt (fun s => cohWFt a om α s x)
      (cohWFt a om α t x * (-I * om / 2 - I * om * Real.sqrt 2 * a * x * (α * cexp (-I * om * t)) +
        I * om * (α * cexp (-I * om * t)) ^ 2)) t := by
  have hu : HasDerivAt (fun s : ℝ => cexp (-I * om * s)) (cexp (-I * om * t) * (-I * om)) t := by
    have := ((hasDerivAt_ofReal_id t).const_mul (-I * om)).cexp
    simpa using this
  have hT : HasDerivAt (fun s : ℝ => -I * om * s / 2 +
      (-((a : ℂ) ^ 2 / 2) * (x : ℂ) ^ 2 + Real.sqrt 2 * a * (α * cexp (-I * om * s)) * x -
        (α * cexp (-I * om * s)) ^ 2 / 2 - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2))
      (-I * om / 2 - I * om * Real.sqrt 2 * a * x * (α * cexp (-I * om * t)) +
        I * om * (α * cexp (-I * om * t)) ^ 2) t := by
    have h1 := ((hasDerivAt_ofReal_id t).const_mul (-I * om)).div_const 2
    have h2 := (hu.const_mul α).const_mul ((Real.sqrt 2 : ℂ) * a) |>.mul_const (x : ℂ)
    have h3 := ((hu.const_mul α).pow 2).div_const 2
    have h := ((h1.add ((h2.const_add (-((a : ℂ) ^ 2 / 2) * (x : ℂ) ^ 2)).sub h3)).sub_const
      (((‖α‖ ^ 2 : ℝ) : ℂ) / 2))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp only [Nat.cast_ofNat]; ring
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]; ring
  have h := (hT.cexp).const_mul (normC a 0 : ℂ)
  have e : (fun s => cohWFt a om α s x) = fun s : ℝ => (normC a 0 : ℂ) * cexp (-I * om * s / 2 +
      (-((a : ℂ) ^ 2 / 2) * (x : ℂ) ^ 2 + Real.sqrt 2 * a * (α * cexp (-I * om * s)) * x -
        (α * cexp (-I * om * s)) ^ 2 / 2 - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2)) := by
    funext s; exact cohWFt_eq a om α s x
  rw [e]
  convert h using 1
  rw [cohWFt_eq]
  ring

/-- First space derivative of `Φ(t, ·)` (all real `a, om, t`, every `α ∈ ℂ`):
`∂_yΦ(t, y) = Φ(t, y) L(y)` with `L(y) = -a^2 y + √2 a β`, `β = α e^{-i om t}`. -/
theorem deriv_cohWFt_x (a om : ℝ) (α : ℂ) (t : ℝ) :
    deriv (fun y => cohWFt a om α t y) = fun y => cohWFt a om α t y *
      (-(a : ℂ) ^ 2 * y + Real.sqrt 2 * a * (α * cexp (-I * om * t))) := by
  funext y
  have h := (hasDerivAt_cohWF a (α * cexp (-I * om * t)) y).const_mul (cexp (-I * om * t / 2))
  rw [show (fun y => cohWFt a om α t y) = fun y => cexp (-I * om * t / 2) *
    cohWF a (α * cexp (-I * om * t)) y from rfl, h.deriv, cohWFt]
  ring

/-- Second space derivative of `Φ(t, ·)` (all real `a, om, t, x`, every `α ∈ ℂ`):
`∂_x^2Φ(t, x) = Φ(t, x) (L(x)^2 - a^2)` with `L(x) = -a^2 x + √2 a β`, `β = α e^{-i om t}`. -/
theorem deriv2_cohWFt_x (a om : ℝ) (α : ℂ) (t x : ℝ) :
    deriv (deriv (fun y => cohWFt a om α t y)) x = cohWFt a om α t x *
      ((-(a : ℂ) ^ 2 * x + Real.sqrt 2 * a * (α * cexp (-I * om * t))) ^ 2 - (a : ℂ) ^ 2) := by
  rw [deriv_cohWFt_x]
  set β := α * cexp (-I * om * t)
  have hΦ : HasDerivAt (fun y => cohWFt a om α t y)
      (cohWFt a om α t x * (-(a : ℂ) ^ 2 * x + Real.sqrt 2 * a * β)) x := by
    have h := (hasDerivAt_cohWF a β x).const_mul (cexp (-I * om * t / 2))
    convert h using 1
    rw [cohWFt]; ring
  have hL : HasDerivAt (fun y : ℝ => -(a : ℂ) ^ 2 * y + Real.sqrt 2 * a * β) (-(a : ℂ) ^ 2) x := by
    simpa using ((hasDerivAt_ofReal_id x).const_mul (-(a : ℂ) ^ 2)).add_const
      ((Real.sqrt 2 : ℂ) * a * β)
  have h : HasDerivAt (fun y => cohWFt a om α t y * (-(a : ℂ) ^ 2 * y + Real.sqrt 2 * a * β))
      (cohWFt a om α t x * (-(a : ℂ) ^ 2 * x + Real.sqrt 2 * a * β) *
        (-(a : ℂ) ^ 2 * x + Real.sqrt 2 * a * β) + cohWFt a om α t x * -(a : ℂ) ^ 2) x :=
    hΦ.mul hL
  rw [h.deriv]
  ring

/-- **The coherent state solves the time-dependent Schrodinger equation exactly.** For every
`0 < m`, `0 < om`, `0 < ħ`, `α ∈ ℂ` and all real `t, x`, with `a = √(m om/ħ)`:
`i ħ ∂_t Φ(t, x) = -(ħ^2/(2m)) ∂_x^2 Φ(t, x) + (m om^2/2) x^2 Φ(t, x)`. -/
theorem tdse_cohWFt {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (α : ℂ) (t x : ℝ) :
    I * ħ * deriv (fun s => cohWFt (alphaOsc m om ħ) om α s x) t =
      -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv (deriv (fun y => cohWFt (alphaOsc m om ħ) om α t y)) x +
        ((m * om ^ 2 / 2 * x ^ 2 : ℝ) : ℂ) * cohWFt (alphaOsc m om ħ) om α t x := by
  rw [(hasDerivAt_cohWFt_t _ om α t x).deriv, deriv2_cohWFt_x]
  have ha2 := alphaOsc_sq hm hom hħ
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set A := alphaOsc m om ħ
  set β := α * cexp (-I * om * t)
  have hm0 : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hom0 : (om : ℂ) ≠ 0 := ofReal_ne_zero.mpr hom.ne'
  have hħ0 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hħ.ne'
  have hm' : (m : ℂ) = ħ * (A : ℂ) ^ 2 / om := by
    rw [← ofReal_pow, ha2]; push_cast; field_simp
  push_cast
  rw [hm']
  have hA0 : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr (alphaOsc_pos hm hom hħ).ne'
  field_simp
  ring_nf
  rw [hs]
  ring_nf
  simp only [I_sq]
  ring

/-! ## Classical trajectories without spreading -/

/-- For all real `om`, `t`: `‖e^{-i om t/2}‖ = 1`. -/
theorem norm_half_phase' (om t : ℝ) : ‖cexp (-I * om * t / 2)‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- `|Φ(t, x)| = |Φ_β(x)|`, `β = α e^{-i om t}`. -/
theorem norm_cohWFt (a om : ℝ) (α : ℂ) (t x : ℝ) :
    ‖cohWFt a om α t x‖ = ‖cohWF a (α * cexp (-I * om * t)) x‖ := by
  rw [cohWFt, norm_mul, norm_half_phase', one_mul]

/-- `conj(Φ(t,x)) ∂_xΦ(t,x) = conj(Φ_β(x)) Φ_β'(x)`, `β = α e^{-i om t}`. -/
theorem conj_mul_deriv_cohWFt (a om : ℝ) (α : ℂ) (t x : ℝ) :
    (starRingEnd ℂ) (cohWFt a om α t x) * deriv (fun y => cohWFt a om α t y) x =
      (starRingEnd ℂ) (cohWF a (α * cexp (-I * om * t)) x) *
        deriv (cohWF a (α * cexp (-I * om * t))) x := by
  have h := (hasDerivAt_cohWF a (α * cexp (-I * om * t)) x).const_mul (cexp (-I * om * t / 2))
  rw [show (fun y => cohWFt a om α t y) = fun y => cexp (-I * om * t / 2) *
    cohWF a (α * cexp (-I * om * t)) y from rfl, h.deriv, (hasDerivAt_cohWF _ _ x).deriv, cohWFt,
    map_mul]
  have hc : (starRingEnd ℂ) (cexp (-I * om * t / 2)) * cexp (-I * om * t / 2) = 1 := by
    rw [Complex.conj_mul', norm_half_phase']; simp
  linear_combination ((starRingEnd ℂ) (cohWF a (α * cexp (-I * om * t)) x) *
    (cohWF a (α * cexp (-I * om * t)) x *
      (-(a : ℂ) ^ 2 * x + Real.sqrt 2 * a * (α * cexp (-I * om * t))))) * hc

/-- `|ħ ∂_xΦ(t,x)| = |ħ Φ_β'(x)|`, `β = α e^{-i om t}`. -/
theorem norm_deriv_cohWFt (a om ħ : ℝ) (α : ℂ) (t x : ℝ) :
    ‖(ħ : ℂ) * deriv (fun y => cohWFt a om α t y) x‖ =
      ‖(ħ : ℂ) * deriv (cohWF a (α * cexp (-I * om * t))) x‖ := by
  have h := (hasDerivAt_cohWF a (α * cexp (-I * om * t)) x).const_mul (cexp (-I * om * t / 2))
  rw [show (fun y => cohWFt a om α t y) = fun y => cexp (-I * om * t / 2) *
    cohWF a (α * cexp (-I * om * t)) y from rfl, h.deriv, (hasDerivAt_cohWF _ _ x).deriv]
  simp only [norm_mul, norm_half_phase', one_mul]

/-- `√2 / α_osc = √(2ħ/(m om))` for `0 < m, om, ħ`. -/
theorem sqrt_two_div_alphaOsc {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) :
    Real.sqrt 2 / alphaOsc m om ħ = Real.sqrt (2 * ħ / (m * om)) := by
  rw [alphaOsc, ← Real.sqrt_div' _ (by positivity)]
  congr 1
  field_simp

/-- `ħ √2 α_osc = √(2 m ħ om)` for `0 < m, om, ħ`. -/
theorem hbar_sqrt_two_mul_alphaOsc {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) :
    ħ * Real.sqrt 2 * alphaOsc m om ħ = Real.sqrt (2 * m * ħ * om) := by
  have hA := alphaOsc_sq hm hom hħ
  have hApos := alphaOsc_pos hm hom hħ
  rw [← Real.sqrt_sq (show 0 ≤ ħ * Real.sqrt 2 * alphaOsc m om ħ by positivity)]
  congr 1
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hA]
  field_simp

/-- Re and Im of `α e^{-i om t}`. -/
theorem rot_re_im (α : ℂ) (om t : ℝ) :
    (α * cexp (-I * om * t)).re = α.re * Real.cos (om * t) + α.im * Real.sin (om * t) ∧
      (α * cexp (-I * om * t)).im = α.im * Real.cos (om * t) - α.re * Real.sin (om * t) := by
  constructor
  · rw [mul_re, phase_re, phase_im]; ring
  · rw [mul_im, phase_re, phase_im]; ring

/-- **Mean position follows the classical trajectory.** For `0 < m, om, ħ`, `α ∈ ℂ`, every `t`:
`∫ x |Φ(t,x)|^2 dx = x₀ cos (om t) + (p₀/(m om)) sin (om t)` (`xcl`), with
`x₀ = √(2ħ/(m om)) Re α`, `p₀ = √(2 m ħ om) Im α`. -/
theorem meanX_cohWFt {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (α : ℂ) (t : ℝ) :
    ∫ x, x * ‖cohWFt (alphaOsc m om ħ) om α t x‖ ^ 2 = xcl ħ m om α t := by
  simp_rw [norm_cohWFt]
  have hApos := alphaOsc_pos hm hom hħ
  rw [integral_x_norm_sq_cohWF hApos, (rot_re_im α om t).1, xcl, x0, p0,
    sqrt_rel_xp hħ hm hom, ← sqrt_two_div_alphaOsc hm hom hħ]
  field_simp

/-- **Mean momentum follows the classical trajectory.** For `0 < m, om, ħ`, `α ∈ ℂ`, every `t`,
with `p = -iħ ∂_x`: `∫ conj(Φ(t,x)) (-iħ ∂_xΦ(t,x)) dx = p₀ cos (om t) - m om x₀ sin (om t)` (`pcl`). -/
theorem meanP_cohWFt {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (α : ℂ) (t : ℝ) :
    ∫ x, (starRingEnd ℂ) (cohWFt (alphaOsc m om ħ) om α t x) *
      (-I * ħ * deriv (fun y => cohWFt (alphaOsc m om ħ) om α t y) x) = (pcl ħ m om α t : ℂ) := by
  have e : (fun x => (starRingEnd ℂ) (cohWFt (alphaOsc m om ħ) om α t x) *
      (-I * ħ * deriv (fun y => cohWFt (alphaOsc m om ħ) om α t y) x)) =
      fun x => (starRingEnd ℂ) (cohWF (alphaOsc m om ħ) (α * cexp (-I * om * t)) x) *
        (-I * ħ * deriv (cohWF (alphaOsc m om ħ) (α * cexp (-I * om * t))) x) := by
    funext x
    rw [show ∀ u v : ℂ, u * (-I * ħ * v) = -I * ħ * (u * v) from fun u v => by ring,
      show ∀ u v : ℂ, u * (-I * ħ * v) = -I * ħ * (u * v) from fun u v => by ring,
      conj_mul_deriv_cohWFt]
  rw [e, integral_momentum_cohWF (alphaOsc_pos hm hom hħ), (rot_re_im α om t).2,
    hbar_sqrt_two_mul_alphaOsc hm hom hħ, pcl, x0, p0, sqrt_rel_xp hħ hm hom]
  push_cast
  ring

/-- **No spreading in position.** For `0 < m, om, ħ`, `α ∈ ℂ`, every `t`:
`∫ (x - ⟨x⟩(t))^2 |Φ(t,x)|^2 dx = ħ/(2 m om)`, with `⟨x⟩(t) = xcl`. -/
theorem varX_cohWFt {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (α : ℂ) (t : ℝ) :
    ∫ x, (x - xcl ħ m om α t) ^ 2 * ‖cohWFt (alphaOsc m om ħ) om α t x‖ ^ 2 =
      ħ / (2 * m * om) := by
  have hApos := alphaOsc_pos hm hom hħ
  have hx : xcl ħ m om α t = Real.sqrt 2 * (α * cexp (-I * om * t)).re / alphaOsc m om ħ := by
    rw [← integral_x_norm_sq_cohWF hApos, ← meanX_cohWFt hm hom hħ α t]
    simp_rw [norm_cohWFt]
  simp_rw [norm_cohWFt, hx]
  rw [integral_var_x_cohWF hApos, alphaOsc_sq hm hom hħ]
  field_simp

/-- **No spreading in momentum.** For `0 < m, om, ħ`, `α ∈ ℂ`, every `t`:
`∫ |ħ ∂_xΦ(t,x)|^2 dx - ⟨p⟩(t)^2 = m ħ om / 2`, with `⟨p⟩(t) = pcl`. -/
theorem varP_cohWFt {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (α : ℂ) (t : ℝ) :
    (∫ x, ‖(ħ : ℂ) * deriv (fun y => cohWFt (alphaOsc m om ħ) om α t y) x‖ ^ 2) -
      pcl ħ m om α t ^ 2 = m * ħ * om / 2 := by
  have hApos := alphaOsc_pos hm hom hħ
  have hp : pcl ħ m om α t = ħ * Real.sqrt 2 * alphaOsc m om ħ * (α * cexp (-I * om * t)).im := by
    rw [(rot_re_im α om t).2, hbar_sqrt_two_mul_alphaOsc hm hom hħ, pcl, x0, p0,
      sqrt_rel_xp hħ hm hom]
    ring
  simp_rw [norm_deriv_cohWFt]
  rw [integral_momentum_sq_cohWF hApos, hp, alphaOsc_sq hm hom hħ]
  field_simp
  ring

/-- For `0 < m, om, ħ`: `√(ħ/(2 m om)) √(m ħ om/2) = ħ/2`; together with `varX_cohWFt` and
`varP_cohWFt` this gives `Δx Δp = ħ/2` for every `α` and `t`. -/
theorem uncertainty_product {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) :
    Real.sqrt (ħ / (2 * m * om)) * Real.sqrt (m * ħ * om / 2) = ħ / 2 := by
  rw [← Real.sqrt_mul (by positivity)]
  rw [show ħ / (2 * m * om) * (m * ħ * om / 2) = (ħ / 2) ^ 2 by field_simp]
  exact Real.sqrt_sq (by positivity)

/-! ## The evolved coherent state in `L²(ℝ)`: Fock coordinates and weak uniqueness -/

/-- The evolved coherent state as an element of `L²(ℝ)`: `e^{-i om t/2} Φ_{α e^{-i om t}}`. -/
noncomputable def cohL2t (a om : ℝ) (α : ℂ) (t : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  cexp (-I * om * t / 2) • cohL2 a (α * cexp (-I * om * t))

/-- `cohL2t a om α t` is almost everywhere equal to `x ↦ Φ(t, x)`. -/
theorem cohL2t_ae (a om : ℝ) (α : ℂ) (t : ℝ) :
    (cohL2t a om α t : ℝ → ℂ) =ᵐ[volume] fun x => cohWFt a om α t x := by
  filter_upwards [Lp.coeFn_smul (cexp (-I * om * t / 2)) (cohL2 a (α * cexp (-I * om * t))),
    MemLp.coeFn_toLp (memLp_cohWF a (α * cexp (-I * om * t)))] with x h1 h2
  rw [cohL2t, h1, Pi.smul_apply, smul_eq_mul, cohL2, h2, cohWFt]

/-- **The `L²` evolution is the Fock evolution.** For `0 < a`, real `om, t`, `α ∈ ℂ`, `n ∈ ℕ`:
`⟪ψ_n, cohL2t a om α t⟫ = e^{-i om (n+1/2) t} e^{-|α|^2/2} α^n/√(n!)` (`psi om t α n`). -/
theorem inner_hermL2_cohL2t {a : ℝ} (ha : 0 < a) (om : ℝ) (α : ℂ) (t : ℝ) (n : ℕ) :
    ⟪hermL2 a n, cohL2t a om α t⟫_ℂ = psi om t α n := by
  rw [cohL2t, inner_smul_right, (cohL2_fock_expansion ha _).1 n, psi, evolve_coh]
  rfl

/-- At `t = 0` the evolved state is `Φ_α`. -/
theorem cohL2t_zero (a om : ℝ) (α : ℂ) : cohL2t a om α 0 = cohL2 a α := by
  simp [cohL2t]

/-- The evolved state keeps norm `1` (for `0 < a`). -/
theorem norm_cohL2t {a : ℝ} (ha : 0 < a) (om : ℝ) (α : ℂ) (t : ℝ) : ‖cohL2t a om α t‖ = 1 := by
  rw [cohL2t, norm_smul, norm_half_phase', one_mul, (cohL2_fock_expansion ha _).2.1]

/-- Scalar linear ODE uniqueness: if `c' = -i κ c` everywhere then `c t = e^{-i κ t} c 0`. -/
theorem ode_exp_unique (κ : ℂ) (c : ℝ → ℂ) (hc : ∀ t, HasDerivAt c (-I * κ * c t) t) (t : ℝ) :
    c t = cexp (-I * κ * t) * c 0 := by
  let g : ℝ → ℂ := fun s => cexp (I * κ * s) * c s
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have he : HasDerivAt (fun s : ℝ => cexp (I * κ * s)) (cexp (I * κ * s) * (I * κ)) s := by
      have := ((hasDerivAt_ofReal_id s).const_mul (I * κ)).cexp
      simpa using this
    have h := he.mul (hc s)
    convert h using 1
    ring
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero
    (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  simp only [g, ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hconst
  have h1 : cexp (-I * κ * t) * cexp (I * κ * t) = 1 := by
    rw [← Complex.exp_add]; simp
  calc c t = (cexp (-I * κ * t) * cexp (I * κ * t)) * c t := by rw [h1, one_mul]
    _ = cexp (-I * κ * t) * (cexp (I * κ * t) * c t) := by ring
    _ = cexp (-I * κ * t) * c 0 := by rw [hconst]

/-- **Uniqueness of the weak `L²` solution.** Let `0 < m, om, ħ`, `a = √(m om/ħ)`, `α ∈ ℂ`, and let
`Φ : ℝ → L²(ℝ)` solve the Schrodinger equation `iħ ∂_tΦ = HΦ` weakly against every test function
`φ_p(x) = p(x) exp (-a^2 x^2/2)` (`p` a real polynomial): for every such `p` and every `t`, the map
`s ↦ ∫ φ_p(x) Φ(s)(x) dx` has derivative `-(i/ħ) ∫ (H φ_p)(x) Φ(t)(x) dx` at `t`, where
`H f = -(ħ^2/(2m)) f'' + (m om^2/2) x^2 f` (`W22Q0058.hamOp`). If `Φ(0) = Φ_α` then `Φ(t)` is the
evolved coherent state `cohL2t a om α t` for every `t`. -/
theorem weak_schrodinger_unique {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (α : ℂ)
    (Φ : ℝ → Lp ℂ 2 (volume : Measure ℝ))
    (hΦ : ∀ (p : ℝ[X]) (t : ℝ),
      HasDerivAt (fun s => ∫ x, (gaussTest (alphaOsc m om ħ ^ 2 / 2) p x : ℂ) * Φ s x)
        (-(I / ħ) * ∫ x, (W22Q0058.hamOp m om ħ (gaussTest (alphaOsc m om ħ ^ 2 / 2) p) x : ℂ) *
          Φ t x) t)
    (h0 : Φ 0 = cohL2 (alphaOsc m om ħ) α) (t : ℝ) : Φ t = cohL2t (alphaOsc m om ħ) om α t := by
  set A := alphaOsc m om ħ with hA
  have ha : 0 < A := alphaOsc_pos hm hom hħ
  have hħ0 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hħ.ne'
  have hcoef : ∀ n s, ⟪hermL2 A n, Φ s⟫_ℂ = psi om s α n := by
    intro n s
    have hd : ∀ u, HasDerivAt (fun s => ⟪hermL2 A n, Φ s⟫_ℂ)
        (-I * (om * ((n : ℂ) + 1 / 2)) * ⟪hermL2 A n, Φ u⟫_ℂ) u := by
      intro u
      have h := hΦ (hermPoly A n) u
      rw [gaussTest_hermPoly] at h
      have hH : W22Q0058.hamOp m om ħ (hermFun A n) =
          fun x => ((n : ℝ) + 1 / 2) * ħ * om * hermFun A n x := by
        funext x; exact W22Q0058.psiOsc_ode hm hom hħ n x
      rw [hH] at h
      simp_rw [inner_hermL2_left]
      convert h using 1
      rw [← integral_const_mul, ← integral_const_mul]
      congr 1
      funext x
      push_cast
      field_simp
    rw [ode_exp_unique _ _ hd s, h0, (cohL2_fock_expansion ha α).1 n, psi, evolve]
    ring_nf
  rw [← sub_eq_zero]
  apply W22Q0058.hermL2_eq_zero_of_inner ha
  intro n
  rw [inner_sub_right, hcoef, inner_hermL2_cohL2t ha, sub_self]

/-- Every real polynomial lies in the real span of `N_n H_n(a X)` (`0 < a`). -/
theorem mem_span_hermPoly {a : ℝ} (ha : 0 < a) (p : ℝ[X]) :
    p ∈ Submodule.span ℝ (Set.range (hermPoly a)) := by
  have h := W22Q0058.linearMap_eq_zero_of_degrees
    (Submodule.mkQ (Submodule.span ℝ (Set.range (hermPoly a)))) (hermPoly a)
    (W22Q0058.hermPoly_ne_zero ha) (W22Q0058.natDegree_hermPoly ha)
    (fun n => (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_range_self n))) p
  exact (Submodule.Quotient.mk_eq_zero _).mp h

/-- **Existence: the evolved coherent state solves the weak Schrodinger equation.** For
`0 < m, om, ħ`, `a = √(m om/ħ)`, `α ∈ ℂ`, every real polynomial `p` and every `t`: the map
`s ↦ ∫ φ_p(x) Φ(s)(x) dx` has derivative `-(i/ħ) ∫ (H φ_p)(x) Φ(t)(x) dx` at `t`, with
`Φ(s) = cohL2t a om α s`, `φ_p(x) = p(x) exp (-a^2 x^2/2)` and
`H f = -(ħ^2/(2m)) f'' + (m om^2/2) x^2 f` (`W22Q0058.hamOp`). -/
theorem cohL2t_weak_schrodinger {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (α : ℂ)
    (p : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, (gaussTest (alphaOsc m om ħ ^ 2 / 2) p x : ℂ) *
        cohL2t (alphaOsc m om ħ) om α s x)
      (-(I / ħ) * ∫ x, (W22Q0058.hamOp m om ħ (gaussTest (alphaOsc m om ħ ^ 2 / 2) p) x : ℂ) *
        cohL2t (alphaOsc m om ħ) om α t x) t := by
  set A := alphaOsc m om ħ with hA
  set b := A ^ 2 / 2 with hb
  have ha : 0 < A := alphaOsc_pos hm hom hħ
  have hbpos : 0 < b := by positivity
  have hħ0 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hħ.ne'
  let F : ℝ[X] → ℝ → ℂ := fun q s => ∫ x, (gaussTest b q x : ℂ) * cohL2t A om α s x
  have hint : ∀ q s, Integrable (fun x => (gaussTest b q x : ℂ) * cohL2t A om α s x) := by
    intro q s
    have h1 : MemLp (fun x => (gaussTest b q x : ℂ)) 2 := (memLp_two_poly_gauss hbpos q).ofReal
    exact h1.integrable_mul (Lp.memLp _)
  have hFadd : ∀ q r s, F (q + r) s = F q s + F r s := by
    intro q r s
    simp only [F]
    rw [← integral_add (hint q s) (hint r s)]
    congr 1; funext x
    simp only [gaussTest, eval_add]; push_cast; ring
  have hFsmul : ∀ (c : ℝ) q s, F (c • q) s = (c : ℂ) * F q s := by
    intro c q s
    simp only [F]
    rw [← integral_const_mul]
    congr 1; funext x
    simp only [gaussTest, eval_smul, smul_eq_mul]; push_cast; ring
  -- the claim for each polynomial in the span
  let P : ℝ[X] → Prop := fun q => ∀ u, HasDerivAt (F q)
    (-(I / ħ) * F (W22Q0058.hamPoly m om ħ b q) u) u
  have hP : ∀ q ∈ Submodule.span ℝ (Set.range (hermPoly A)), P q := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨k, rfl⟩ := hq
      intro u
      have hFk : ∀ s, F (hermPoly A k) s = cexp (-I * om * ((k : ℂ) + 1 / 2) * s) * coh α k := by
        intro s
        simp only [F]
        rw [hb, gaussTest_hermPoly, ← inner_hermL2_left, inner_hermL2_cohL2t ha, psi, evolve]
      have hHk : F (W22Q0058.hamPoly m om ħ b (hermPoly A k)) u =
          (((k : ℝ) + 1 / 2) * ħ * om : ℝ) * F (hermPoly A k) u := by
        simp only [F]
        rw [← W22Q0058.hamOp_gaussTest, hb, gaussTest_hermPoly, ← integral_const_mul]
        congr 1; funext x
        rw [show W22Q0058.hamOp m om ħ (hermFun A k) x = ((k : ℝ) + 1 / 2) * ħ * om * hermFun A k x
          from W22Q0058.psiOsc_ode hm hom hħ k x]
        push_cast; ring
      rw [hHk, hFk u]
      have hfun : F (hermPoly A k) = fun s : ℝ => cexp (-I * om * ((k : ℂ) + 1 / 2) * s) * coh α k := by
        funext s; exact hFk s
      rw [hfun]
      have he := (((hasDerivAt_ofReal_id u).const_mul (-I * om * ((k : ℂ) + 1 / 2))).cexp).mul_const
        (coh α k)
      convert he using 1
      push_cast
      field_simp
    | zero =>
      intro u
      have hz : ∀ s, F 0 s = 0 := fun s => by simp [F, gaussTest]
      have hH0 : W22Q0058.hamPoly m om ħ b 0 = 0 := by
        simp [W22Q0058.hamPoly, W22Q0058.dGauss]
      rw [hH0, hz u, mul_zero, show F 0 = fun _ => (0 : ℂ) from funext hz]
      exact hasDerivAt_const u 0
    | add q r _ _ hq hr =>
      intro u
      rw [W22Q0058.hamPoly_add, hFadd, mul_add,
        show F (q + r) = fun s => F q s + F r s from funext (hFadd q r)]
      exact (hq u).add (hr u)
    | smul c q _ hq =>
      intro u
      rw [W22Q0058.hamPoly_smul, hFsmul, show F (c • q) = fun s => (c : ℂ) * F q s from
        funext (hFsmul c q)]
      have h := (hq u).const_mul (c : ℂ)
      convert h using 1
      ring
  have h := hP p (mem_span_hermPoly ha p) t
  have e : W22Q0058.hamOp m om ħ (gaussTest b p) = gaussTest b (W22Q0058.hamPoly m om ħ b p) :=
    W22Q0058.hamOp_gaussTest m om ħ b p
  rw [e]
  exact h

end W22Q0047

end Part_P4b_CoherentL2

section Part_P5_Flagships

/-! ## Flagship theorems -/

universe u

namespace W22Q0053

open Matrix Complex
open scoped ComplexOrder ComplexConjugate

/-- **Q-0053 flagship: the Bloch sphere of qubit states.** Over the complex `2 x 2` matrices:
(1) `r ↦ ρ(r) = (1 + r_x σ_x + r_y σ_y + r_z σ_z)/2` maps the closed unit ball `sq3 r ≤ 1` into the
density matrices (positive semidefinite, trace one); every density matrix has `sq3 (bloch ρ) ≤ 1`
and `ρ(bloch ρ) = ρ`; `bloch (ρ(r)) = r` for every `r`; and `densityEquivBall` is a bijection whose
forward map is `bloch`. (2) A density matrix `ρ` is pure (`ψ ψ†` for a unit `ψ`) iff
`sq3 (bloch ρ) = 1` iff `tr ρ^2 = 1`, and it is not pure iff `sq3 (bloch ρ) < 1`; `pureEquivSphere`
and `mixedEquivInterior` are bijections. (3) Pure states as rays (unit vectors modulo a phase)
correspond one to one to the unit sphere (`rayPoint` bijective), and two unit vectors give the
same pure state iff they differ by a phase. (4) The conjunction `bloch_ext_summary`: for every
density matrix `ρ` with `r = bloch ρ`, `tr ρ^2 = (1 + |r|^2)/2`; for every `r`, the characteristic
polynomial of `ρ(r)` factors with roots `(1 + |r|)/2`, `(1 - |r|)/2` (`|r| = Real.sqrt (sq3 r)`),
both have eigenvectors, and they are the only eigenvalues; for density matrices both lie in
`[0, 1]`, and `ρ` is pure iff its set of eigenvalues is `{1, 0}`; the spectral decomposition of
`ρ(r)` for `r ≠ 0`; for unit vectors `ψ`, `φ` with Bloch vectors `b`, `c`:
`|⟨ψ|φ⟩|^2 = (1 + b·c)/2`, and `⟨ψ|φ⟩ = 0` iff `c = -b`; the SU(2) characterization
`U = !![a, -conj b; b, conj a]` with `|a|^2 + |b|^2 = 1`; for unitary `U`, `bloch (U ρ(r) U†) = rot U r`
and conjugation preserves density matrices and purity; for unitary `U`, `V`: `rot (U V) = rot U rot V`; `rot 1 = 1`; for
`U ∈ SU(2)`, `rot U ∈ SO(3)`; a group homomorphism `SU(2) → SO(3)` with matrices `rot U`; for
`U, V ∈ SU(2)`, `rot U = 1` iff `U = 1` or `U = -1`, and `rot U = rot V` iff `U = V` or `U = -V`;
every element of `SO(3)` is `rot U` for some `U ∈ SU(2)`. -/
theorem Q0053_bloch_sphere_qubit_states_complete :
    ((∀ r : Fin 3 → ℝ, sq3 r ≤ 1 → IsDensity (densityOf r)) ∧
      (∀ ρ : M2, IsDensity ρ → sq3 (bloch ρ) ≤ 1 ∧ densityOf (bloch ρ) = ρ) ∧
      (∀ r : Fin 3 → ℝ, bloch (densityOf r) = r) ∧
      Function.Bijective densityEquivBall ∧
      (∀ ρ : {ρ : M2 // IsDensity ρ}, (densityEquivBall ρ : Fin 3 → ℝ) = bloch ρ.1)) ∧
    ((∀ ρ : M2, IsDensity ρ → (IsPure ρ ↔ sq3 (bloch ρ) = 1) ∧ (IsPure ρ ↔ (ρ * ρ).trace = 1) ∧
        (¬ IsPure ρ ↔ sq3 (bloch ρ) < 1)) ∧
      Function.Bijective pureEquivSphere ∧ Function.Bijective mixedEquivInterior) ∧
    (Function.Bijective rayPoint ∧
      (∀ ψ φ : Fin 2 → ℂ, IsUnitVec ψ → IsUnitVec φ →
        (proj ψ = proj φ ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ))) ∧
    ((∀ ρ : M2, IsDensity ρ → (ρ * ρ).trace = (((1 + sq3 (bloch ρ)) / 2 : ℝ) : ℂ)) ∧
          (∀ (r : Fin 3 → ℝ) (lam : ℂ), (densityOf r - lam • (1 : M2)).det =
            (lam - (((1 + Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ)) *
              (lam - (((1 - Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ))) ∧
          (∀ r : Fin 3 → ℝ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
            densityOf r *ᵥ v = (((1 + Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) • v) ∧
            (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
              densityOf r *ᵥ v = (((1 - Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) • v)) ∧
          (∀ (r : Fin 3 → ℝ) (lam : ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ densityOf r *ᵥ v = lam • v) ↔
            (lam = (((1 + Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) ∨
              lam = (((1 - Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ))) ∧
          (∀ ρ : M2, IsDensity ρ →
            (1 + Real.sqrt (sq3 (bloch ρ))) / 2 ∈ Set.Icc (0 : ℝ) 1 ∧
              (1 - Real.sqrt (sq3 (bloch ρ))) / 2 ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ ρ : M2, IsDensity ρ →
            (IsPure ρ ↔ {lam : ℂ | ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ρ *ᵥ v = lam • v} = {1, 0})) ∧
          (∀ r : Fin 3 → ℝ, r ≠ 0 → densityOf r =
            (((1 + Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) • proj (spinor ((Real.sqrt (sq3 r))⁻¹ • r)) +
              (((1 - Real.sqrt (sq3 r)) / 2 : ℝ) : ℂ) •
                proj (spinor (-((Real.sqrt (sq3 r))⁻¹ • r)))) ∧
          (∀ ψ φ : Fin 2 → ℂ, IsUnitVec ψ → IsUnitVec φ →
            Complex.normSq (star ψ ⬝ᵥ φ) =
              (1 + (bloch (proj ψ) 0 * bloch (proj φ) 0 + bloch (proj ψ) 1 * bloch (proj φ) 1 +
                bloch (proj ψ) 2 * bloch (proj φ) 2)) / 2) ∧
          (∀ ψ φ : Fin 2 → ℂ, IsUnitVec ψ → IsUnitVec φ →
            (star ψ ⬝ᵥ φ = 0 ↔ bloch (proj φ) = - bloch (proj ψ))) ∧
          (∀ U : M2, U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔
            ∃ a b : ℂ, normSq a + normSq b = 1 ∧ U = !![a, -conj b; b, conj a]) ∧
          (∀ U : M2, U ∈ Matrix.unitaryGroup (Fin 2) ℂ → ∀ r : Fin 3 → ℝ,
            bloch (U * densityOf r * Uᴴ) = rot U *ᵥ r) ∧
          (∀ U : M2, U ∈ Matrix.unitaryGroup (Fin 2) ℂ → ∀ ρ : M2, IsDensity ρ →
            IsDensity (U * ρ * Uᴴ) ∧ (IsPure (U * ρ * Uᴴ) ↔ IsPure ρ)) ∧
          (∀ U : M2, U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
            rot U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
          (∀ U V : M2, U ∈ Matrix.unitaryGroup (Fin 2) ℂ → V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
            rot (U * V) = rot U * rot V) ∧
          rot 1 = 1 ∧
          (∃ f : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.specialOrthogonalGroup (Fin 3) ℝ,
            ∀ U : Matrix.specialUnitaryGroup (Fin 2) ℂ,
              ((f U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = rot U.1) ∧
          (∀ U : M2, U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ → (rot U = 1 ↔ U = 1 ∨ U = -1)) ∧
          (∀ U V : M2, U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
            V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ → (rot U = rot V ↔ U = V ∨ U = -V)) ∧
          (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
            ∃ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, rot U = R)) := by
  refine ⟨⟨fun r hr => isDensity_densityOf hr, fun ρ hρ => ⟨sq3_bloch_le hρ,
    densityOf_bloch hρ.1.1 hρ.2⟩, bloch_densityOf, densityEquivBall.bijective, fun _ => rfl⟩,
    ⟨fun ρ hρ => ⟨isPure_iff_sphere hρ, isPure_iff_purity hρ, mixed_iff_interior hρ⟩,
      pureEquivSphere.bijective, mixedEquivInterior.bijective⟩,
    ⟨⟨rayPoint_injective, rayPoint_surjective⟩, fun ψ φ hψ hφ => proj_eq_proj_iff hψ hφ⟩,
    bloch_ext_summary⟩

end W22Q0053

namespace W22Q0058

open Polynomial MeasureTheory
open scoped InnerProductSpace

/-- **Q-0058 flagship: the equally spaced spectrum `(n + 1/2) ħ om` of the harmonic oscillator and
its Hermite-function eigenstates.** The conjunction of: (1) the Rodrigues formula
`H_n(y) = (-1)^n e^{y^2} (d^n/dy^n) e^{-y^2}` for the physicists' Hermite polynomials and (2)
`deg H_n = n`; for every scale `0 < a`, with `ψ_n(x) = (a/(√π 2^n n!))^{1/2} H_n(a x) e^{-a^2 x^2/2}`:
(3) `∫ ψ_m ψ_n = δ_{mn}`, (4) orthonormality in `L²(ℝ)`, (5) completeness (only `0` is orthogonal
to every `ψ_n`), (6) the span is dense, (7) the Hilbert basis `hermBasis` has vectors `ψ_n`, (8) the
expansion `F = ∑ ⟪ψ_n, F⟫ ψ_n` and Parseval's identity; (9)-(11) `a ψ_0 = 0`,
`a ψ_{n+1} = √(n+1) ψ_n`, `a† ψ_n = √(n+1) ψ_{n+1}` for the differential operators
`(a x f ± a⁻¹ f')/√2`; for `0 < m, om, ħ` and `a = √(m om/ħ)`: (12) each `ψ_n` is a nonzero,
twice continuously differentiable, square-integrable solution with energy `(n + 1/2) ħ om`, (13) the
eigenvalue equation pointwise, (14) every nonzero such classical solution has energy
`(n + 1/2) ħ om` and is a multiple of `ψ_n`, (15) every nonzero `F ∈ L²(ℝ)` solving `H F = E F`
weakly against all polynomial-times-Gaussian test functions has `E = (n + 1/2) ħ om` and
`F = c ψ_n` with `c ≠ 0`, (16) each `ψ_n` solves that weak equation with `E = (n + 1/2) ħ om`;
(17) consecutive levels differ by `ħ om`. -/
theorem Q0058_harmonic_oscillator_spectrum_hermite_complete :
    (∀ (n : ℕ) (y : ℝ),
      (hermPhys n).eval y =
    (-1) ^ n * Real.exp (y ^ 2) * iteratedDeriv n (fun y : ℝ => Real.exp (-y ^ 2)) y) ∧
    (∀ (n : ℕ),
      (hermPhys n).natDegree = n) ∧
    (∀ (a : ℝ) (_ : 0 < a) (m n : ℕ),
      ∫ x, hermFun a m x * hermFun a n x = if m = n then 1 else 0) ∧
    (∀ {a : ℝ} (_ : 0 < a),
      Orthonormal ℂ (hermL2 a)) ∧
    (∀ {a : ℝ} (_ : 0 < a) (F : Lp ℂ 2 (volume : Measure ℝ)) (_ : ∀ n, ⟪hermL2 a n, F⟫_ℂ = 0),
      F = 0) ∧
    (∀ {a : ℝ} (_ : 0 < a),
      (Submodule.span ℂ (Set.range (hermL2 a))).topologicalClosure = ⊤) ∧
    (∀ {a : ℝ} (ha : 0 < a),
      ⇑(hermBasis ha) = hermL2 a) ∧
    (∀ {a : ℝ} (_ : 0 < a) (F G : Lp ℂ 2 (volume : Measure ℝ)),
      HasSum (fun n => ⟪hermL2 a n, F⟫_ℂ • hermL2 a n) F ∧
    HasSum (fun n => ⟪F, hermL2 a n⟫_ℂ * ⟪hermL2 a n, G⟫_ℂ) ⟪F, G⟫_ℂ) ∧
    (∀ {a : ℝ} (_ : 0 < a),
      aOp a (hermFun a 0) = 0) ∧
    (∀ {a : ℝ} (_ : 0 < a) (n : ℕ),
      aOp a (hermFun a (n + 1)) = fun x => Real.sqrt ((n : ℝ) + 1) * hermFun a n x) ∧
    (∀ {a : ℝ} (_ : 0 < a) (n : ℕ),
      adOp a (hermFun a n) = fun x => Real.sqrt ((n : ℝ) + 1) * hermFun a (n + 1) x) ∧
    (∀ {m om ħ : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ) (n : ℕ),
      IsPhysSol m om ħ (((n : ℝ) + 1 / 2) * ħ * om) (psiOsc m om ħ n) ∧ psiOsc m om ħ n ≠ 0) ∧
    (∀ {m om ħ : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ) (n : ℕ) (x : ℝ),
      -(ħ ^ 2 / (2 * m)) * deriv (deriv (psiOsc m om ħ n)) x +
    m * om ^ 2 / 2 * x ^ 2 * psiOsc m om ħ n x =
    ((n : ℝ) + 1 / 2) * ħ * om * psiOsc m om ħ n x) ∧
    (∀ {m om ħ E : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ) {ψ : ℝ → ℝ} (_ : IsPhysSol m om ħ E ψ) (_ : ψ ≠ 0),
      ∃ n : ℕ, E = ((n : ℝ) + 1 / 2) * ħ * om ∧
    ∃ c : ℝ, c ≠ 0 ∧ ψ = fun x => c * psiOsc m om ħ n x) ∧
    (∀ {m om ħ : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ) (E : ℂ) (F : Lp ℂ 2 (volume : Measure ℝ)) (_ : F ≠ 0) (_ : ∀ p : ℝ[X], ∫ x, (hamOp m om ħ (gaussTest (alphaOsc m om ħ ^ 2 / 2) p) x : ℂ) * F x = E * ∫ x, (gaussTest (alphaOsc m om ħ ^ 2 / 2) p x : ℂ) * F x),
      ∃ n : ℕ, E = ((((n : ℝ) + 1 / 2) * ħ * om : ℝ) : ℂ) ∧
    ∃ c : ℂ, c ≠ 0 ∧ F = c • hermL2 (alphaOsc m om ħ) n) ∧
    (∀ {m om ħ : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ) (n : ℕ) (p : ℝ[X]),
      ∫ x, (hamOp m om ħ (gaussTest (alphaOsc m om ħ ^ 2 / 2) p) x : ℂ) * hermL2 (alphaOsc m om ħ) n x =
    ((((n : ℝ) + 1 / 2) * ħ * om : ℝ) : ℂ) *
    ∫ x, (gaussTest (alphaOsc m om ħ ^ 2 / 2) p x : ℂ) * hermL2 (alphaOsc m om ħ) n x) ∧
    (∀ (ħ om : ℝ) (n : ℕ),
      (((n + 1 : ℕ) : ℝ) + 1 / 2) * ħ * om - (((n : ℕ) : ℝ) + 1 / 2) * ħ * om = ħ * om) :=
  ⟨hermPhys_rodrigues, natDegree_hermPhys, integral_hermFun_mul, orthonormal_hermL2, hermL2_eq_zero_of_inner, dense_span_hermL2, coe_hermBasis, hermL2_expansion, aOp_hermFun_zero, aOp_hermFun_succ, adOp_hermFun, psiOsc_isPhysSol, psiOsc_ode, psiOsc_spectrum, weak_eigen_exhaustion, hermL2_weak_eigen, levels_equally_spaced⟩

end W22Q0058

namespace W22Q0059

open Complex MeasureTheory
open scoped InnerProductSpace

/-- **Q-0059 flagship: ladder operators of the oscillator and the number states they generate.**
The conjunction of: (1) `ladder_summary`: for every complex inner product space `H`, submodule
`D` and pair of linear maps `a, a†` on `D` with `IsLadder a a†` (`a†` is the formal adjoint of `a`
on `D` and `a a† - a† a = 1` on `D`): positivity of `N = a† a`, the commutators `[N, a] = -a`,
`[N, a†] = a†`, the ladder shifts, the forced spectrum (every eigenvalue of `N` with a nonzero
eigenvector is a natural number `n` with `a^n ψ ≠ 0`, `a^{n+1} ψ = 0`), the orthonormal number
states `|n⟩ = (a†)^n Ω/√(n!)` of any ground state `Ω` (`a Ω = 0`, `‖Ω‖ = 1`) with their ladder
actions and the eigenvalues of `N` exactly `ℕ`; for `0 < m, om, ħ`: the Hamiltonian identity
`P^2/(2m) + m om^2 X^2/2 = ħ om (N + 1/2)`, `[X, P] = iħ`, the lower bound
`Re ⟨ψ, Hψ⟩ ≥ (ħ om/2) ‖ψ‖^2`, and, when such a ground state `Ω` exists, the energies
`(n + 1/2) ħ om` of the number states, the ground energy `ħ om/2` as the least value of
`Re ⟨ψ, Hψ⟩` on unit vectors, and the set of eigenvalues of `H` on `D` (with a nonzero eigenvector)
equal to `{(n + 1/2) ħ om : n ∈ ℕ}`; the equally spaced levels; the
absence of a nonzero finite-dimensional representation; the generic model on the span of any
orthonormal sequence; and the Fock model on `ℓ²(ℕ)`. (2) `l2_model`: for every `0 < a`, the same
ladder relations (`IsLadder`) for `modelA`, `modelAd` on the span of the Hermite functions
`ψ_n = hermL2 a n` in `L²(ℝ)`, with ground state `ψ_0` and number states `ψ_n`. (3)-(4) for every
`0 < a` and `n`: `modelA ψ_{n+1}` and `modelAd ψ_n` are almost everywhere the differential operators
`aOp a`, `adOp a` (`(a x f ± a⁻¹ f')/√2`) applied to `ψ_{n+1}`, `ψ_n`, and `aOp a ψ_0 = 0`,
`modelA ψ_0 = 0`. (5) for `0 < m, om, ħ` and the scale `α = √(m om/ħ)`: the model Hamiltonian maps
`ψ_n` to `(n + 1/2) ħ om ψ_n`, which is almost everywhere `-(ħ^2/(2m)) ψ_n'' + (m om^2/2) x^2 ψ_n`.
(6) for every `0 < a` and `n`: `(hermBasis ha).repr` sends `ψ_n` to `lp.single 2 n 1`, `modelA ψ_{n+1}`
to `√(n+1) • lp.single 2 n 1` and `modelAd ψ_n` to `√(n+1) • lp.single 2 (n+1) 1`. (7) for every
`a ≠ 0`, every twice continuously differentiable `f` and every `x`:
`aOp a (adOp a f) x - adOp a (aOp a f) x = f x`. (8) for `0 < m, om, ħ`, `α = √(m om/ħ)` and every
twice continuously differentiable `f`: `ħ om (a† a f + f/2) = -(ħ^2/(2m)) f'' + (m om^2/2) x^2 f` at
every `x`. (9) for `0 < m, om, ħ`, `α = √(m om/ħ)`, every `f : ℝ → ℝ` (`f'` is Mathlib's `deriv f`, `0`
where `f` is not differentiable) and every `x`: `√(ħ/(2 m om)) ((a f)(x) + (a† f)(x)) = x f(x)` and
`√(m ħ om/2) ((a f)(x) - (a† f)(x)) = ħ f'(x)`. -/
theorem Q0059_oscillator_ladder_operators_number_states_complete :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (D : Submodule ℂ H) (a ad : D →ₗ[ℂ] D) (_ : IsLadder a ad),
      (∀ ψ : D, ⟪ψ, numOp a ad ψ⟫_ℂ = ((‖a ψ‖ ^ 2 : ℝ) : ℂ) ∧ (numOp a ad ψ = 0 ↔ a ψ = 0) ∧
    ‖ad ψ‖ ^ 2 = ‖a ψ‖ ^ 2 + ‖ψ‖ ^ 2) ∧
    (∀ ψ : D, numOp a ad (a ψ) - a (numOp a ad ψ) = - a ψ ∧
    numOp a ad (ad ψ) - ad (numOp a ad ψ) = ad ψ) ∧
    (∀ (lam : ℂ) (ψ : D), numOp a ad ψ = lam • ψ →
    numOp a ad (a ψ) = (lam - 1) • a ψ ∧ numOp a ad (ad ψ) = (lam + 1) • ad ψ ∧
    ‖a ψ‖ ^ 2 = lam.re * ‖ψ‖ ^ 2) ∧
    (∀ (lam : ℂ) (ψ : D), ψ ≠ 0 → numOp a ad ψ = lam • ψ →
    ∃ n : ℕ, lam = n ∧ (a ^ n) ψ ≠ 0 ∧ (a ^ (n + 1)) ψ = 0) ∧
    (∀ Ω : D, a Ω = 0 → ‖Ω‖ = 1 →
    Orthonormal ℂ (fun n : ℕ => numState ad Ω n) ∧
    (∀ n : ℕ, numOp a ad (numState ad Ω n) = (n : ℂ) • numState ad Ω n) ∧
    (∀ n : ℕ, a (numState ad Ω (n + 1))
    = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • numState ad Ω n) ∧
    a (numState ad Ω 0) = 0 ∧
    (∀ n : ℕ, ad (numState ad Ω n)
    = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • numState ad Ω (n + 1)) ∧
    (∀ lam : ℂ, (∃ ψ : D, ψ ≠ 0 ∧ numOp a ad ψ = lam • ψ) ↔ ∃ n : ℕ, lam = n)) ∧
    (∀ m om hbar : ℝ, 0 < m → 0 < om → 0 < hbar →
    ((1 / (2 * m) : ℝ) : ℂ) • (momOp m om hbar a ad ∘ₗ momOp m om hbar a ad)
    + ((m * om ^ 2 / 2 : ℝ) : ℂ) • (posOp m om hbar a ad ∘ₗ posOp m om hbar a ad)
    = hamOp om hbar a ad ∧
    posOp m om hbar a ad ∘ₗ momOp m om hbar a ad
    - momOp m om hbar a ad ∘ₗ posOp m om hbar a ad = (I * (hbar : ℂ)) • (1 : D →ₗ[ℂ] D) ∧
    (∀ ψ : D, hbar * om / 2 * ‖ψ‖ ^ 2 ≤ (⟪ψ, hamOp om hbar a ad ψ⟫_ℂ).re) ∧
    (∀ Ω : D, a Ω = 0 → ‖Ω‖ = 1 →
    (∀ n : ℕ, hamOp om hbar a ad (numState ad Ω n)
    = ((oscLevel om hbar n : ℝ) : ℂ) • numState ad Ω n) ∧
    IsLeast {E : ℝ | ∃ ψ : D, ‖ψ‖ = 1 ∧ E = (⟪ψ, hamOp om hbar a ad ψ⟫_ℂ).re}
    (hbar * om / 2) ∧
    (∀ E : ℂ, (∃ ψ : D, ψ ≠ 0 ∧ hamOp om hbar a ad ψ = E • ψ) ↔
    ∃ n : ℕ, E = ((oscLevel om hbar n : ℝ) : ℂ)))) ∧
    (∀ (om hbar : ℝ) (n : ℕ), oscLevel om hbar (n + 1) - oscLevel om hbar n = hbar * om ∧
    oscLevel om hbar 0 = hbar * om / 2) ∧
    (FiniteDimensional ℂ D → D = ⊥) ∧
    (∀ (e : ℕ → H) (he : Orthonormal ℂ e),
    IsLadder (modelA he) (modelAd he) ∧ (modelBasis he 0 : H) = e 0 ∧
    ‖modelBasis he 0‖ = 1 ∧ modelA he (modelBasis he 0) = 0 ∧
    ∀ n : ℕ, numState (modelAd he) (modelBasis he 0) n = modelBasis he n ∧
    (modelBasis he n : H) = e n) ∧
    (IsLadder fockA fockAd ∧ ‖fockVac‖ = 1 ∧ fockA fockVac = 0 ∧
    ∀ n : ℕ, (numState fockAd fockVac n : lp (fun _ : ℕ => ℂ) 2) = lp.single 2 n 1)) ∧
    (∀ {a : ℝ} (ha : 0 < a),
      IsLadder (modelA (hermL2_orthonormal ha)) (modelAd (hermL2_orthonormal ha)) ∧
    ‖modelBasis (hermL2_orthonormal ha) 0‖ = 1 ∧
    modelA (hermL2_orthonormal ha) (modelBasis (hermL2_orthonormal ha) 0) = 0 ∧
    ∀ n : ℕ, ((numState (modelAd (hermL2_orthonormal ha)) (modelBasis (hermL2_orthonormal ha) 0) n :
    Submodule.span ℂ (Set.range (W22Q0058.hermL2 a))) : Lp ℂ 2 (volume : Measure ℝ)) =
    W22Q0058.hermL2 a n) ∧
    (∀ {a : ℝ} (ha : 0 < a) (n : ℕ),
      ((modelA (hermL2_orthonormal ha) (modelBasis (hermL2_orthonormal ha) (n + 1)) :
    Submodule.span ℂ (Set.range (W22Q0058.hermL2 a))) : ℝ → ℂ) =ᵐ[volume]
    (fun x => (W22Q0058.aOp a (W22Q0058.hermFun a (n + 1)) x : ℂ)) ∧
    W22Q0058.aOp a (W22Q0058.hermFun a 0) = 0 ∧
    modelA (hermL2_orthonormal ha) (modelBasis (hermL2_orthonormal ha) 0) = 0) ∧
    (∀ {a : ℝ} (ha : 0 < a) (n : ℕ),
      ((modelAd (hermL2_orthonormal ha) (modelBasis (hermL2_orthonormal ha) n) :
    Submodule.span ℂ (Set.range (W22Q0058.hermL2 a))) : ℝ → ℂ) =ᵐ[volume]
    (fun x => (W22Q0058.adOp a (W22Q0058.hermFun a n) x : ℂ))) ∧
    (∀ {m om ħ : ℝ} (hm : 0 < m) (hom : 0 < om) (hħ : 0 < ħ) (n : ℕ),
      let he := hermL2_orthonormal (W22Q0058.alphaOsc_pos hm hom hħ)
    hamOp om ħ (modelA he) (modelAd he) (modelBasis he n) =
    ((oscLevel om ħ n : ℝ) : ℂ) • modelBasis he n ∧
    ((hamOp om ħ (modelA he) (modelAd he) (modelBasis he n) :
    Submodule.span ℂ (Set.range (W22Q0058.hermL2 (W22Q0058.alphaOsc m om ħ)))) : ℝ → ℂ)
    =ᵐ[volume] fun x =>
    (W22Q0058.hamOp m om ħ (W22Q0058.hermFun (W22Q0058.alphaOsc m om ħ) n) x : ℂ)) ∧
    (∀ {a : ℝ} (ha : 0 < a) (n : ℕ),
      (W22Q0058.hermBasis ha).repr (W22Q0058.hermL2 a n) = lp.single 2 n 1 ∧
    (W22Q0058.hermBasis ha).repr
    ((modelA (hermL2_orthonormal ha) (modelBasis (hermL2_orthonormal ha) (n + 1)) :
    Submodule.span ℂ (Set.range (W22Q0058.hermL2 a))) : Lp ℂ 2 (volume : Measure ℝ)) =
    ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • lp.single 2 n 1 ∧
    (W22Q0058.hermBasis ha).repr
    ((modelAd (hermL2_orthonormal ha) (modelBasis (hermL2_orthonormal ha) n) :
    Submodule.span ℂ (Set.range (W22Q0058.hermL2 a))) : Lp ℂ 2 (volume : Measure ℝ)) =
    ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • lp.single 2 (n + 1) 1) ∧
    (∀ {a : ℝ} (_ : a ≠ 0) {f : ℝ → ℝ} (_ : ContDiff ℝ 2 f) (x : ℝ),
      W22Q0058.aOp a (W22Q0058.adOp a f) x - W22Q0058.adOp a (W22Q0058.aOp a f) x = f x) ∧
    (∀ {m om ħ : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ) {f : ℝ → ℝ} (_ : ContDiff ℝ 2 f) (x : ℝ),
      ħ * om * (W22Q0058.adOp (W22Q0058.alphaOsc m om ħ) (W22Q0058.aOp (W22Q0058.alphaOsc m om ħ) f) x + f x / 2) = W22Q0058.hamOp m om ħ f x) ∧
    (∀ {m om ħ : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ) (f : ℝ → ℝ) (x : ℝ),
      Real.sqrt (ħ / (2 * m * om)) * (W22Q0058.aOp (W22Q0058.alphaOsc m om ħ) f x + W22Q0058.adOp (W22Q0058.alphaOsc m om ħ) f x) =
    x * f x ∧
    Real.sqrt (m * ħ * om / 2) * (W22Q0058.aOp (W22Q0058.alphaOsc m om ħ) f x - W22Q0058.adOp (W22Q0058.alphaOsc m om ħ) f x) =
    ħ * deriv f x) :=
  ⟨ladder_summary, l2_model, l2_model_ann_eq_diff, l2_model_cre_eq_diff, l2_model_ham_eq_diff, l2_fock_unitary, W22Q0058.ccr_diffOp, W22Q0058.ham_eq_ladder, W22Q0058.position_momentum_ladder⟩

end W22Q0059

namespace W22Q0047

open Complex MeasureTheory Polynomial
open scoped InnerProductSpace
open W22Q0058 (hermFun normC hermL2 hermBasis alphaOsc alphaOsc_pos gaussTest)

/-- **Q-0047 flagship: coherent states of the oscillator follow classical trajectories without
spreading.** The conjunction of: (1) `fock_coherent_summary` (for `0 < ħ`, `0 < m`, `0 < ω` and every
`α`): the Fock coherent state `|α⟩ = e^{-|α|^2/2} ∑ α^n/√(n!) |n⟩` is normalized and lies in `ℓ²`,
the overlaps `⟨α|β⟩` and `|⟨α|β⟩|^2 = e^{-|α-β|^2}`, `a|α⟩ = α|α⟩`, every eigenvector `c` of `a`
with eigenvalue `α` and `∑ ‖c n‖^2 = 1` is a phase times `|α⟩`, the evolved amplitudes solve
`iħ d/dt c_n = (H c)_n`, the evolution is `e^{-iωt/2}|α e^{-iωt}⟩`, the means follow `xcl`, `pcl`
with Newton's equations, and the variances are `ħ/(2mω)` and `mħω/2`; (2) `fock_extra_summary`:
existence and uniqueness for the Fock initial value problem (`ħ ≠ 0`, componentwise differentiable
families), the coherent corollary, Poisson number statistics with mean `|α|^2`, and the resolution of
identity `(1/π) ∫ ⟨φ|α⟩⟨α|ψ⟩ d²α = ⟨φ|ψ⟩` on number states, on finite sums and on all of `ℓ²(ℕ)`
(with the integrability statements). In `L²(ℝ)`, for the displaced Gaussian `Φ_α = cohWF a α`:
(3) `(a x Φ_α + a⁻¹ Φ_α')/√2 = α Φ_α` at every `x` (`a ≠ 0`); for `0 < a`: (4) `∫ |Φ_α|^2 = 1`,
(5) `|Φ_α|^2` is the normal density with mean `√2 Re α / a` and variance `1/(2a^2)`, (6) the
Hermite coefficients `∫ ψ_n Φ_α = e^{-|α|^2/2} α^n/√(n!)`, (7) the Fock representation
`(hermBasis ha).repr Φ_α = |α⟩`, (8) `⟪ψ_n, Φ_α⟫ = ⟨n|α⟩`, `‖Φ_α‖ = 1` and the expansion
`Φ_α = ∑ ⟨n|α⟩ ψ_n`; for `0 < m, om, ħ` and `a = √(m om/ħ)`: (9) the exact time-dependent
Schrodinger equation of `Φ(t, x) = e^{-i om t/2} Φ_{α e^{-i om t}}(x)` at every `t, x`, (10) the
Hermite coefficients `e^{-i om (n+1/2) t} ⟨n|α⟩` of `Φ(t)` (`0 < a`), (11) `Φ(0) = Φ_α`, (12)
`‖Φ(t)‖ = 1` (`0 < a`), (13)-(14) mean position `xcl` and mean momentum `pcl` (with `p = -iħ ∂_x`) at
every `t`, (15)-(16) position variance `ħ/(2 m om)` and momentum variance `m ħ om/2` at every `t`,
(17) `√(ħ/(2 m om)) √(m ħ om/2) = ħ/2`, (18) Newton's equations for `xcl`, `pcl` (`m ≠ 0`,
`om ≠ 0`), (19) `Φ(t)` solves `iħ ∂_tΦ = HΦ` weakly against the test functions
`φ_p(x) = p(x) e^{-a^2 x^2/2}` (`p` a real polynomial), in the form
`d/dt ∫ φ_p Φ(t) = -(i/ħ) ∫ (H φ_p) Φ(t)`, and (20) every `Φ : ℝ → L²(ℝ)` solving that weak equation
with `Φ(0) = Φ_α` equals the evolved coherent state at every `t`. -/
theorem Q0047_oscillator_coherent_states_classical_trajectories_complete :
    (∀ {ħ m ω : ℝ} (_ : 0 < ħ) (_ : 0 < m) (_ : 0 < ω) (α : ℂ),
      (ip (coh α) (coh α) = 1 ∧ Memℓp (coh α) 2 ∧ ‖cohLp α‖ = 1 ∧
    ∀ β : ℂ, ip (coh α) (coh β) =
    cexp (-((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) / 2 + (starRingEnd ℂ) α * β) ∧
    ‖ip (coh α) (coh β)‖ ^ 2 = Real.exp (-‖α - β‖ ^ 2)) ∧
    annihilate (coh α) = α • coh α ∧
    (∀ c : ℕ → ℂ, annihilate c = α • c → ∑' n, ‖c n‖ ^ 2 = 1 →
    ∃ u : ℂ, ‖u‖ = 1 ∧ c = u • coh α) ∧
    (∀ (n : ℕ) (t : ℝ), I * ħ * deriv (fun s : ℝ => psi ω s α n) t = ham ħ ω (psi ω t α) n) ∧
    (∀ t : ℝ, psi ω t α = cexp (-I * ω * t / 2) • coh (α * cexp (-I * ω * t))) ∧
    (∀ t : ℝ, ip (psi ω t α) (X ħ m ω (psi ω t α)) = (xcl ħ m ω α t : ℂ) ∧
    ip (psi ω t α) (P ħ m ω (psi ω t α)) = (pcl ħ m ω α t : ℂ) ∧
    HasDerivAt (xcl ħ m ω α) (pcl ħ m ω α t / m) t ∧
    HasDerivAt (pcl ħ m ω α) (-(m * ω ^ 2 * xcl ħ m ω α t)) t) ∧
    (∀ t : ℝ, varX ħ m ω (psi ω t α) = ħ / (2 * m * ω) ∧
    varP ħ m ω (psi ω t α) = m * ħ * ω / 2 ∧
    varX ħ m ω (psi ω t α) * varP ħ m ω (psi ω t α) = ħ ^ 2 / 4)) ∧
    ((∀ (ħ ω : ℝ), ħ ≠ 0 → ∀ c : ℕ → ℂ, ∃! φ : ℝ → ℕ → ℂ,
    (∀ n : ℕ, Differentiable ℝ (fun s : ℝ => φ s n)) ∧
    (∀ (n : ℕ) (t : ℝ), I * ħ * deriv (fun s : ℝ => φ s n) t = ham ħ ω (φ t) n) ∧ φ 0 = c) ∧
    (∀ (ħ ω : ℝ), ħ ≠ 0 → ∀ (α : ℂ) (φ : ℝ → ℕ → ℂ),
    (∀ n : ℕ, Differentiable ℝ (fun s : ℝ => φ s n)) →
    (∀ (n : ℕ) (t : ℝ), I * ħ * deriv (fun s : ℝ => φ s n) t = ham ħ ω (φ t) n) →
    φ 0 = coh α → ∀ t : ℝ, φ t = cexp (-I * ω * t / 2) • coh (α * cexp (-I * ω * t))) ∧
    (∀ (α : ℂ) (n : ℕ),
    ‖coh α n‖ ^ 2 = Real.exp (-‖α‖ ^ 2) * ‖α‖ ^ (2 * n) / (n.factorial : ℝ)) ∧
    (∀ α : ℂ,
    HasSum (fun n : ℕ => Real.exp (-‖α‖ ^ 2) * ‖α‖ ^ (2 * n) / (n.factorial : ℝ)) 1 ∧
    HasSum (fun n : ℕ => (n : ℝ) * ‖coh α n‖ ^ 2) (‖α‖ ^ 2) ∧
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * ‖coh α n‖ ^ 2) (‖α‖ ^ 4 + ‖α‖ ^ 2)) ∧
    (∀ m n : ℕ, Integrable (fun α : ℂ => (starRingEnd ℂ) (coh α m) * coh α n) ∧
    (1 / (Real.pi : ℂ)) * ∫ α : ℂ, (starRingEnd ℂ) (coh α m) * coh α n
    = if m = n then 1 else 0) ∧
    (∀ (s : Finset ℕ) (φ ψ : ℕ → ℂ),
    (1 / (Real.pi : ℂ)) * ∫ α : ℂ, (starRingEnd ℂ) (∑ m ∈ s, (starRingEnd ℂ) (coh α m) * φ m)
    * ∑ n ∈ s, (starRingEnd ℂ) (coh α n) * ψ n
    = ∑ n ∈ s, (starRingEnd ℂ) (φ n) * ψ n) ∧
    (∀ ψ : lp (fun _ : ℕ => ℂ) 2,
    (∀ α : ℂ, HasSum (fun n => (starRingEnd ℂ) (coh α n) * ψ n) (cohOverlap ψ α)) ∧
    MemLp (cohOverlap ψ) 2) ∧
    (∀ φ ψ : lp (fun _ : ℕ => ℂ) 2,
    Integrable (fun α : ℂ => (starRingEnd ℂ) (cohOverlap φ α) * cohOverlap ψ α) ∧
    (1 / (Real.pi : ℂ)) * ∫ α : ℂ, (starRingEnd ℂ) (cohOverlap φ α) * cohOverlap ψ α
    = ∑' n, (starRingEnd ℂ) (φ n) * ψ n ∧
    (1 / (Real.pi : ℂ)) * ∫ α : ℂ, (starRingEnd ℂ) (cohOverlap φ α) * cohOverlap ψ α
    = inner ℂ φ ψ) ∧
    (∀ ψ : lp (fun _ : ℕ => ℂ) 2, ∫ α : ℂ, ‖cohOverlap ψ α‖ ^ 2 = Real.pi * ‖ψ‖ ^ 2)) ∧
    (∀ {a : ℝ} (_ : a ≠ 0) (α : ℂ) (x : ℝ),
      (((a * x : ℝ) : ℂ) * cohWF a α x + ((a⁻¹ : ℝ) : ℂ) * deriv (cohWF a α) x) /
    ((Real.sqrt 2 : ℝ) : ℂ) = α * cohWF a α x) ∧
    (∀ {a : ℝ} (_ : 0 < a) (α : ℂ),
      ∫ x, ‖cohWF a α x‖ ^ 2 = 1) ∧
    (∀ {a : ℝ} (_ : 0 < a) (α : ℂ) (x : ℝ),
      ‖cohWF a α x‖ ^ 2 = gpdf (Real.sqrt 2 * α.re / a) (1 / (2 * a ^ 2)) x) ∧
    (∀ {a : ℝ} (_ : 0 < a) (α : ℂ) (n : ℕ),
      ∫ x, (hermFun a n x : ℂ) * cohWF a α x = coh α n) ∧
    (∀ {a : ℝ} (ha : 0 < a) (α : ℂ),
      (hermBasis ha).repr (cohL2 a α) = cohLp α) ∧
    (∀ {a : ℝ} (_ : 0 < a) (α : ℂ),
      (∀ n, ⟪hermL2 a n, cohL2 a α⟫_ℂ = coh α n) ∧ ‖cohL2 a α‖ = 1 ∧
    HasSum (fun n => coh α n • hermL2 a n) (cohL2 a α)) ∧
    (∀ {m om ħ : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ) (α : ℂ) (t x : ℝ),
      I * ħ * deriv (fun s => cohWFt (alphaOsc m om ħ) om α s x) t =
    -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv (deriv (fun y => cohWFt (alphaOsc m om ħ) om α t y)) x +
    ((m * om ^ 2 / 2 * x ^ 2 : ℝ) : ℂ) * cohWFt (alphaOsc m om ħ) om α t x) ∧
    (∀ {a : ℝ} (_ : 0 < a) (om : ℝ) (α : ℂ) (t : ℝ) (n : ℕ),
      ⟪hermL2 a n, cohL2t a om α t⟫_ℂ = psi om t α n) ∧
    (∀ (a om : ℝ) (α : ℂ),
      cohL2t a om α 0 = cohL2 a α) ∧
    (∀ {a : ℝ} (_ : 0 < a) (om : ℝ) (α : ℂ) (t : ℝ),
      ‖cohL2t a om α t‖ = 1) ∧
    (∀ {m om ħ : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ) (α : ℂ) (t : ℝ),
      ∫ x, x * ‖cohWFt (alphaOsc m om ħ) om α t x‖ ^ 2 = xcl ħ m om α t) ∧
    (∀ {m om ħ : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ) (α : ℂ) (t : ℝ),
      ∫ x, (starRingEnd ℂ) (cohWFt (alphaOsc m om ħ) om α t x) *
    (-I * ħ * deriv (fun y => cohWFt (alphaOsc m om ħ) om α t y) x) = (pcl ħ m om α t : ℂ)) ∧
    (∀ {m om ħ : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ) (α : ℂ) (t : ℝ),
      ∫ x, (x - xcl ħ m om α t) ^ 2 * ‖cohWFt (alphaOsc m om ħ) om α t x‖ ^ 2 =
    ħ / (2 * m * om)) ∧
    (∀ {m om ħ : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ) (α : ℂ) (t : ℝ),
      (∫ x, ‖(ħ : ℂ) * deriv (fun y => cohWFt (alphaOsc m om ħ) om α t y) x‖ ^ 2) -
    pcl ħ m om α t ^ 2 = m * ħ * om / 2) ∧
    (∀ {m om ħ : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ),
      Real.sqrt (ħ / (2 * m * om)) * Real.sqrt (m * ħ * om / 2) = ħ / 2) ∧
    (∀ {ħ m ω : ℝ} (_ : m ≠ 0) (_ : ω ≠ 0) (α : ℂ) (t : ℝ),
      HasDerivAt (xcl ħ m ω α) (pcl ħ m ω α t / m) t ∧
    HasDerivAt (pcl ħ m ω α) (-(m * ω ^ 2 * xcl ħ m ω α t)) t) ∧
    (∀ {m om ħ : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ) (α : ℂ) (p : ℝ[X]) (t : ℝ),
      HasDerivAt (fun s => ∫ x, (gaussTest (alphaOsc m om ħ ^ 2 / 2) p x : ℂ) *
    cohL2t (alphaOsc m om ħ) om α s x)
    (-(I / ħ) * ∫ x, (W22Q0058.hamOp m om ħ (gaussTest (alphaOsc m om ħ ^ 2 / 2) p) x : ℂ) *
    cohL2t (alphaOsc m om ħ) om α t x) t) ∧
    (∀ {m om ħ : ℝ} (_ : 0 < m) (_ : 0 < om) (_ : 0 < ħ) (α : ℂ) (Φ : ℝ → Lp ℂ 2 (volume : Measure ℝ)) (_ : ∀ (p : ℝ[X]) (t : ℝ), HasDerivAt (fun s => ∫ x, (gaussTest (alphaOsc m om ħ ^ 2 / 2) p x : ℂ) * Φ s x) (-(I / ħ) * ∫ x, (W22Q0058.hamOp m om ħ (gaussTest (alphaOsc m om ħ ^ 2 / 2) p) x : ℂ) * Φ t x) t) (_ : Φ 0 = cohL2 (alphaOsc m om ħ) α) (t : ℝ),
      Φ t = cohL2t (alphaOsc m om ħ) om α t) :=
  ⟨fock_coherent_summary, fock_extra_summary, ann_cohWF, integral_norm_sq_cohWF, norm_sq_cohWF, integral_hermFun_mul_cohWF, hermBasis_repr_cohL2, cohL2_fock_expansion, tdse_cohWFt, inner_hermL2_cohL2t, cohL2t_zero, norm_cohL2t, meanX_cohWFt, meanP_cohWFt, varX_cohWFt, varP_cohWFt, uncertainty_product, hasDerivAt_xcl_pcl, cohL2t_weak_schrodinger, weak_schrodinger_unique⟩

end W22Q0047

end Part_P5_Flagships

import Mathlib

/-!
# Oscillators, phase space and the electromagnetic field: five classical derivations

Standalone file (`import Mathlib` only). Five namespaces, one per map square, each ending in a
flagship theorem that is the conjunction of the section's main results with their hypotheses.

* `W22S0062`, square S-0062. Catalog statement: "Derive sinusoidal motion with
  amplitude-independent period for a linear restoring force."
  Flagship `W22S0062.S0062_simple_harmonic_oscillator_complete`. For `m > 0`, `k > 0` and every
  function `x` with `x`, `x'` differentiable on `ℝ` and `m x'' + k x = 0`: the closed form
  `x(0) cos ω t + (x'(0)/ω) sin ω t` (`ω = √(k/m)`), uniqueness, the amplitude-phase form
  `A cos (ω t - φ)`, energy conservation, the phase-space ellipse, the period `2π √(m/k)`, which is
  the least positive period of every solution that is not identically zero, the same for all
  amplitudes. Contrast: for the odd restoring force `F(x) = -sin x / cos³ x` on `(-π/2, π/2)`
  (unit mass, `F'(0) = -1`, not linear) the explicit motions `arcsin (sin A sin (t / cos A))` have
  amplitude `A` and least period `2π cos A`, strictly decreasing in `A`; and for the cubic law
  `x'' = -ε x³` the rescaled motion `λ x(λ t)` has least period divided by `λ`.

* `W22S0112`, square S-0112. Catalog statement: "Derive the response of a damped driven
  oscillator, its resonance peak and its quality factor."
  Flagship `W22S0112.S0112_damped_driven_oscillator_resonance_q_complete`. For
  `x'' + 2γ x' + ω₀² x = f₀ cos (ω t)` with `γ > 0`, `ω > 0` (and `ω₀ > 0`, `f₀ > 0`, `m > 0` where
  stated): the steady state `A(ω) cos (ω t - δ)`, `A = f₀/√((ω₀² - ω²)² + 4γ²ω²)`; every solution
  minus the steady state solves the free equation, with closed forms in the underdamped, critical
  and overdamped cases, and decays exponentially together with its derivative; the amplitude peak
  at `√(ω₀² - 2γ²)` when `ω₀² > 2γ²` and none otherwise; the cycle-averaged power
  `m γ f₀² ω²/((ω₀² - ω²)² + 4γ²ω²)` (computed as an integral over one period, equal to the
  dissipated power), its strict maximum at `ω₀`, the exact half-power frequencies
  `√(γ² + ω₀²) ∓ γ`, the exact width `2γ`, and `Q = ω₀/(2γ)`, also as
  `ω₀ (stored energy)/(mean power)` at `ω = ω₀`.

* `W22S0108`, square S-0108. Catalog statement: "Derive Poisson brackets, canonical
  transformations and the symplectic structure of phase space."
  Flagship `W22S0108.S0108_poisson_brackets_canonical_symplectic_complete`. On `ℝ^{2n}` with
  coordinates indexed by `l ⊕ l` for any finite type `l` (`l = Fin n` is `ℝ^{2n}`) and
  `J = [[0, I], [-I, 0]]`: bilinearity, skew-symmetry, Leibniz rule and the Jacobi identity (for
  `C²` functions) of `{f, g} = ∇f · J ∇g`, the canonical brackets, Hamilton's evolution law; for a
  map differentiable at a point, the equivalence of `Mᵀ J M = J`, `M J Mᵀ = J`, preservation of all
  brackets, and the fundamental brackets of the new coordinates; the symplectic group properties,
  `det M² = 1` and `|det M| = 1`; transport of Hamiltonian vector fields and solutions; zero
  divergence of `J ∇H`; and the canonicity of the Hamiltonian flow: if `(t, z) ↦ φ_t(z)` is `C²`,
  solves `∂_t φ = J ∇H(φ)` with `H` of class `C²`, and `φ_0 = id`, every `Dφ_t(z)` is symplectic.

* `W22E0087`, square E-0087. Catalog statement: "Derive the two Lorentz invariants E² − c²B² and
  E·B of the electromagnetic field."
  Flagship `W22E0087.E0087_electromagnetic_lorentz_invariants_complete`. With the contravariant
  tensor `F^{μν}(E, B)` (`x⁰ = c t`, `η = diag(1, -1, -1, -1)`), the dual
  `(⋆F)_{μν} = (1/2) ε_{μνρσ} F^{ρσ}` (`ε^{0123} = 1`, indices lowered with `η`), and `c > 0`:
  `-(1/2) F_{μν}F^{μν} = (|E|² - c²|B|²)/c²` and `-(1/4) F^{μν}(⋆F)_{μν} = (E·B)/c`; under
  `F ↦ Λ F Λᵀ` the first is invariant for every `Λ` with `Λᵀ η Λ = η` and the second is multiplied
  by `det Λ` for every `Λ`; parity, the explicit boost, frame independence of `E ⊥ B`, of the sign
  of `|E| - c|B|` and of null fields, and the functional independence of the two invariants.

* `W22E0024`, square E-0024. Catalog statement: "Derive why the potentials can change by the
  gradient of an arbitrary function without changing E or B."
  Flagship `W22E0024.E0024_electromagnetic_potential_gauge_freedom_complete`. On `ℝ⁴`
  (coordinate `0` is `t`) with `E = -∇φ - ∂_t A`, `B = curl A`, `F_{μν} = ∂_μ A_ν - ∂_ν A_μ`: gauge
  invariance of `E`, `B` and `F` under `C²` gauge functions (symmetry of mixed second derivatives),
  the Bianchi identity, `div B = 0`, `curl E + ∂_t B = 0` for `C²` potentials, the Poincaré lemma
  on `ℝ⁴` by the radial integral `∫₀¹ Σ_μ a_μ(s x) x_μ ds`, and the converse: `C¹` potentials with
  the same fields everywhere differ by the gradient of a `C²` function.

Conventions. `fderiv`, `deriv` and the partial derivatives `pd` built from `fderiv` are Mathlib's
total functions (value `0` at a point of non-differentiability); every theorem that uses a
derivative states the differentiability it needs. `Real.sqrt` is applied only to quantities the
statements show to be nonnegative, `Real.arccos` only to arguments in `[-1, 1]`, and divisions
carry the needed nonzero hypotheses.
-/

/-! # S-0062: simple harmonic motion, amplitude-independent period -/

namespace W22S0062

open Real Filter Topology

section Harmonic

theorem hasDerivAt_cos_mul (w t : ℝ) :
    HasDerivAt (fun t => Real.cos (w * t)) (-(w * Real.sin (w * t))) t := by
  have := ((hasDerivAt_id t).const_mul w).cos
  simp only [id, mul_one] at this
  convert this using 1; ring

theorem hasDerivAt_sin_mul (w t : ℝ) :
    HasDerivAt (fun t => Real.sin (w * t)) (w * Real.cos (w * t)) t := by
  have := ((hasDerivAt_id t).const_mul w).sin
  simp only [id, mul_one] at this
  convert this using 1; ring

/-- **General solution of `y'' = -ν² y`** in any real normed space, `ν ≠ 0`: if `y' = v` and
`v' = -ν² y` at every time, then `y t = cos (ν t) y 0 + (sin (ν t) / ν) v 0`. The proof uses the
two functions `cos (ν s) y s - (sin (ν s)/ν) v s` and `sin (ν s) y s + (cos (ν s)/ν) v s`, whose
derivatives vanish identically. -/
theorem harmonic_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : ℝ} (hν : ν ≠ 0)
    {y v : ℝ → E} (hy : ∀ t, HasDerivAt y (v t) t) (hv : ∀ t, HasDerivAt v (-(ν ^ 2) • y t) t)
    (t : ℝ) : y t = Real.cos (ν * t) • y 0 + (Real.sin (ν * t) / ν) • v 0 := by
  let C : ℝ → E := fun s => Real.cos (ν * s) • y s - (Real.sin (ν * s) / ν) • v s
  let S : ℝ → E := fun s => Real.sin (ν * s) • y s + (Real.cos (ν * s) / ν) • v s
  have hC : ∀ s, HasDerivAt C 0 s := by
    intro s
    have h1 := (hasDerivAt_cos_mul ν s).smul (hy s)
    have h2 := ((hasDerivAt_sin_mul ν s).div_const ν).smul (hv s)
    have := h1.sub h2
    convert this using 1
    rw [smul_smul]
    have e1 : Real.sin (ν * s) / ν * -(ν ^ 2) = -(ν * Real.sin (ν * s)) := by field_simp
    have e2 : ν * Real.cos (ν * s) / ν = Real.cos (ν * s) := by field_simp
    rw [e1, e2]; module
  have hS : ∀ s, HasDerivAt S 0 s := by
    intro s
    have h1 := (hasDerivAt_sin_mul ν s).smul (hy s)
    have h2 := ((hasDerivAt_cos_mul ν s).div_const ν).smul (hv s)
    have := h1.add h2
    convert this using 1
    rw [smul_smul]
    have e1 : Real.cos (ν * s) / ν * -(ν ^ 2) = -(ν * Real.cos (ν * s)) := by field_simp
    have e2 : -(ν * Real.sin (ν * s)) / ν = -Real.sin (ν * s) := by field_simp
    rw [e1, e2]; module
  have hCt : C t = C 0 :=
    is_const_of_deriv_eq_zero (fun s => (hC s).differentiableAt) (fun s => (hC s).deriv) t 0
  have hSt : S t = S 0 :=
    is_const_of_deriv_eq_zero (fun s => (hS s).differentiableAt) (fun s => (hS s).deriv) t 0
  simp only [C, S, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_div, zero_smul,
    sub_zero, zero_add] at hCt hSt
  have key : y t = Real.cos (ν * t) • C t + Real.sin (ν * t) • S t := by
    simp only [C, S, smul_sub, smul_add, smul_smul]
    have h := Real.sin_sq_add_cos_sq (ν * t)
    linear_combination (norm := module) (-h) • y t
  rw [key]
  simp only [C, S]
  rw [hCt, hSt, smul_smul, mul_one_div]

/-- **Least period of a sinusoid.** If `a ≠ 0`, `ω > 0`, `T > 0` and
`a cos (ω (t + T) - φ) = a cos (ω t - φ)` for every `t`, then `2π/ω ≤ T`. -/
theorem cos_least_period {a ω φ T : ℝ} (ha : a ≠ 0) (hω : 0 < ω) (hT : 0 < T)
    (hper : ∀ t, a * Real.cos (ω * (t + T) - φ) = a * Real.cos (ω * t - φ)) :
    2 * π / ω ≤ T := by
  have h := hper (φ / ω)
  have e1 : ω * (φ / ω + T) - φ = ω * T := by field_simp; ring
  have e2 : ω * (φ / ω) - φ = 0 := by field_simp; ring
  rw [e1, e2, Real.cos_zero, mul_one] at h
  have hc : Real.cos (ω * T) = 1 := by
    have := mul_left_cancel₀ ha (h.trans (mul_one a).symm)
    exact this
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc
  have hωT : 0 < ω * T := mul_pos hω hT
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) < n := by
      by_contra hc'
      push_neg at hc'
      have : (n : ℝ) * (2 * π) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc' (by positivity)
      linarith
    have : (0 : ℤ) < n := by exact_mod_cast this
    exact_mod_cast this
  rw [div_le_iff₀ hω]
  nlinarith [Real.pi_pos]

/-- The sinusoid `a cos (ω t - φ)` with `ω ≠ 0` repeats after `2π/ω`. -/
theorem cos_periodic (a ω φ : ℝ) (hω : ω ≠ 0) :
    Function.Periodic (fun t => a * Real.cos (ω * t - φ)) (2 * π / ω) := by
  intro t
  simp only
  have : ω * (t + 2 * π / ω) - φ = (ω * t - φ) + 2 * π := by field_simp; ring
  rw [this, Real.cos_add_two_pi]

/-- Polar form of a point of the plane: `a = √(a² + b²) cos φ` and `b = √(a² + b²) sin φ` for the
argument `φ` of the complex number `a + b i`. -/
theorem polar_form (a b : ℝ) :
    a = Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (Complex.arg ⟨a, b⟩) ∧
    b = Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (Complex.arg ⟨a, b⟩) := by
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  constructor
  · have := Complex.norm_mul_cos_arg (⟨a, b⟩ : ℂ)
    rw [hn] at this; exact this.symm
  · have := Complex.norm_mul_sin_arg (⟨a, b⟩ : ℂ)
    rw [hn] at this; exact this.symm

end Harmonic

section SHO

/-- The angular frequency `ω = √(k/m)`. -/
noncomputable def omega (m k : ℝ) : ℝ := Real.sqrt (k / m)

/-- The period `T = 2π/ω`. -/
noncomputable def period (m k : ℝ) : ℝ := 2 * π / omega m k

theorem omega_pos {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : 0 < omega m k :=
  Real.sqrt_pos.2 (div_pos hk hm)

theorem omega_sq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : omega m k ^ 2 = k / m :=
  Real.sq_sqrt (div_pos hk hm).le

/-- `T = 2π/ω = 2π √(m/k)`. -/
theorem period_eq (m k : ℝ) :
    period m k = 2 * π * Real.sqrt (m / k) := by
  unfold period omega
  rw [div_eq_mul_inv, ← Real.sqrt_inv, inv_div]

theorem period_pos {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : 0 < period m k :=
  div_pos (by positivity) (omega_pos hm hk)

/-- A solution of `m x'' + k x = 0`: `x` and `x'` are differentiable on `ℝ` (so `x` is twice
differentiable; every `C²` function qualifies) and `m x''(t) + k x(t) = 0` for every `t`. -/
def IsSHOSol (m k : ℝ) (x : ℝ → ℝ) : Prop :=
  Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧ ∀ t, m * deriv (deriv x) t + k * x t = 0

/-- The amplitude `A = √(x(0)² + (x'(0)/ω)²)`. -/
noncomputable def amp (m k x0 v0 : ℝ) : ℝ := Real.sqrt (x0 ^ 2 + (v0 / omega m k) ^ 2)

/-- The phase `φ`, the argument of `x(0) + (x'(0)/ω) i`. -/
noncomputable def phase (m k x0 v0 : ℝ) : ℝ := Complex.arg ⟨x0, v0 / omega m k⟩

theorem IsSHOSol.hasDerivAt {m k : ℝ} {x : ℝ → ℝ} (h : IsSHOSol m k x) (t : ℝ) :
    HasDerivAt x (deriv x t) t := (h.1 t).hasDerivAt

theorem IsSHOSol.hasDerivAt_deriv {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x : ℝ → ℝ}
    (h : IsSHOSol m k x) (t : ℝ) :
    HasDerivAt (deriv x) (-(omega m k ^ 2) • x t) t := by
  have h2 := (h.2.1 t).hasDerivAt
  have e : deriv (deriv x) t = -(omega m k ^ 2) • x t := by
    rw [omega_sq hm hk, smul_eq_mul]
    have := h.2.2 t
    field_simp
    linarith
  rwa [e] at h2

/-- **Every solution, no solution missed.** For `m > 0`, `k > 0` and every solution `x` of
`m x'' + k x = 0`: `x(t) = x(0) cos (ω t) + (x'(0)/ω) sin (ω t)`, `ω = √(k/m)`. -/
theorem sho_solution {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x : ℝ → ℝ} (h : IsSHOSol m k x)
    (t : ℝ) :
    x t = x 0 * Real.cos (omega m k * t) + deriv x 0 / omega m k * Real.sin (omega m k * t) := by
  have := harmonic_solution (omega_pos hm hk).ne' h.hasDerivAt (h.hasDerivAt_deriv hm hk) t
  rw [this, smul_eq_mul, smul_eq_mul]; ring

/-- **Uniqueness.** Two solutions with the same `x(0)` and `x'(0)` are equal. -/
theorem sho_unique {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x y : ℝ → ℝ} (hx : IsSHOSol m k x)
    (hy : IsSHOSol m k y) (h0 : x 0 = y 0) (h1 : deriv x 0 = deriv y 0) : x = y := by
  funext t
  rw [sho_solution hm hk hx t, sho_solution hm hk hy t, h0, h1]

/-- **Every member of the family is a solution.** For `m > 0`, `k > 0` and all `a, b`,
`x(t) = a cos (ω t) + b sin (ω t)` solves `m x'' + k x = 0`, with `x(0) = a` and `x'(0) = b ω`. -/
theorem sho_family_solves {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (a b : ℝ) :
    IsSHOSol m k (fun t => a * Real.cos (omega m k * t) + b * Real.sin (omega m k * t)) ∧
    (fun t => a * Real.cos (omega m k * t) + b * Real.sin (omega m k * t)) 0 = a ∧
    deriv (fun t => a * Real.cos (omega m k * t) + b * Real.sin (omega m k * t)) 0
      = b * omega m k := by
  set ω := omega m k with hω
  have hd : ∀ t, HasDerivAt (fun t => a * Real.cos (ω * t) + b * Real.sin (ω * t))
      (-(a * ω) * Real.sin (ω * t) + b * ω * Real.cos (ω * t)) t := by
    intro t
    have := ((hasDerivAt_cos_mul ω t).const_mul a).add ((hasDerivAt_sin_mul ω t).const_mul b)
    convert this using 1; ring
  have hdd : ∀ t, HasDerivAt (fun t => -(a * ω) * Real.sin (ω * t) + b * ω * Real.cos (ω * t))
      (-(ω ^ 2) * (a * Real.cos (ω * t) + b * Real.sin (ω * t))) t := by
    intro t
    have := ((hasDerivAt_sin_mul ω t).const_mul (-(a * ω))).add
      ((hasDerivAt_cos_mul ω t).const_mul (b * ω))
    convert this using 1; ring
  have e1 : deriv (fun t => a * Real.cos (ω * t) + b * Real.sin (ω * t)) =
      fun t => -(a * ω) * Real.sin (ω * t) + b * ω * Real.cos (ω * t) :=
    funext fun t => (hd t).deriv
  refine ⟨⟨fun t => (hd t).differentiableAt, ?_, ?_⟩, ?_, ?_⟩
  · rw [e1]; exact fun t => (hdd t).differentiableAt
  · intro t
    rw [e1, (hdd t).deriv, omega_sq hm hk]
    field_simp; ring
  · simp
  · rw [e1]; simp

/-- **Amplitude-phase form.** Every solution is `x(t) = A cos (ω t - φ)` with
`A = √(x(0)² + (x'(0)/ω)²)` and `φ` the argument of `x(0) + (x'(0)/ω) i`. -/
theorem sho_amplitude_phase {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x : ℝ → ℝ}
    (h : IsSHOSol m k x) (t : ℝ) :
    x t = amp m k (x 0) (deriv x 0) * Real.cos (omega m k * t - phase m k (x 0) (deriv x 0)) := by
  obtain ⟨ha, hb⟩ := polar_form (x 0) (deriv x 0 / omega m k)
  rw [sho_solution hm hk h t, Real.cos_sub]
  unfold amp phase
  linear_combination Real.cos (omega m k * t) * ha + Real.sin (omega m k * t) * hb

/-- **Energy conservation.** For every solution, `(1/2) m x'(t)² + (1/2) k x(t)²` is the constant
`(1/2) k A²`, `A = √(x(0)² + (x'(0)/ω)²)`. The proof differentiates the energy:
its derivative is `x' (m x'' + k x) = 0`. -/
theorem sho_energy {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x : ℝ → ℝ} (h : IsSHOSol m k x)
    (t : ℝ) :
    (1 / 2) * m * deriv x t ^ 2 + (1 / 2) * k * x t ^ 2
      = (1 / 2) * k * amp m k (x 0) (deriv x 0) ^ 2 := by
  let En : ℝ → ℝ := fun s => (1 / 2) * m * deriv x s ^ 2 + (1 / 2) * k * x s ^ 2
  have hE : ∀ s, HasDerivAt En 0 s := by
    intro s
    have h1 := ((h.2.1 s).hasDerivAt.pow 2).const_mul ((1 / 2) * m)
    have h2 := ((h.hasDerivAt s).pow 2).const_mul ((1 / 2) * k)
    have := h1.add h2
    convert this using 1
    have := h.2.2 s
    simp only [Nat.cast_ofNat]
    linear_combination (-(deriv x s)) * this
  have hc : En t = En 0 :=
    is_const_of_deriv_eq_zero (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t 0
  simp only [En] at hc
  rw [hc]
  unfold amp
  rw [Real.sq_sqrt (by positivity), div_pow, omega_sq hm hk]
  field_simp
  ring

/-- **Phase-space ellipse.** For every solution, `x(t)² + (x'(t)/ω)² = A²`: the point
`(x(t), x'(t))` stays on the ellipse with semi-axes `A` and `ω A`. -/
theorem sho_ellipse {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x : ℝ → ℝ} (h : IsSHOSol m k x)
    (t : ℝ) :
    x t ^ 2 + (deriv x t / omega m k) ^ 2 = amp m k (x 0) (deriv x 0) ^ 2 := by
  have hE := sho_energy hm hk h t
  rw [div_pow, omega_sq hm hk]
  field_simp
  field_simp at hE
  linarith

/-- **Period.** Every solution repeats after `T = 2π/ω = 2π √(m/k)`. -/
theorem sho_periodic {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x : ℝ → ℝ} (h : IsSHOSol m k x) :
    Function.Periodic x (period m k) := by
  have hx : x = fun t => amp m k (x 0) (deriv x 0) *
      Real.cos (omega m k * t - phase m k (x 0) (deriv x 0)) :=
    funext fun t => sho_amplitude_phase hm hk h t
  rw [hx]
  exact cos_periodic _ _ _ (omega_pos hm hk).ne'

/-- A solution is nonzero somewhere iff its amplitude is positive. -/
theorem amp_pos_iff {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x : ℝ → ℝ} (h : IsSHOSol m k x) :
    0 < amp m k (x 0) (deriv x 0) ↔ ∃ t, x t ≠ 0 := by
  constructor
  · intro hA
    by_contra hz
    push_neg at hz
    have hx0 : x 0 = 0 := hz 0
    have hω := omega_pos hm hk
    have hv : deriv x 0 = 0 := by
      have h1 := sho_solution hm hk h (π / 2 / omega m k)
      have e : omega m k * (π / 2 / omega m k) = π / 2 := by field_simp
      rw [e, Real.cos_pi_div_two, Real.sin_pi_div_two, hz] at h1
      field_simp at h1
      linarith
    unfold amp at hA
    rw [hx0, hv] at hA
    simp at hA
  · rintro ⟨t, ht⟩
    unfold amp
    apply Real.sqrt_pos.2
    rcases (eq_or_ne (x 0) 0) with h0 | h0
    · rcases (eq_or_ne (deriv x 0) 0) with h1 | h1
      · exact absurd (by rw [sho_solution hm hk h t, h0, h1]; simp) ht
      · have : 0 < (deriv x 0 / omega m k) ^ 2 := lt_of_le_of_ne (sq_nonneg _)
          (Ne.symm (pow_ne_zero 2 (div_ne_zero h1 (omega_pos hm hk).ne')))
        positivity
    · have : 0 < x 0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h0))
      positivity

/-- **Least period, independent of amplitude and phase.** For every solution that is not
identically zero, `T = 2π/ω = 2π √(m/k)` is the least positive period. It depends on `m` and `k`
only. -/
theorem sho_least_period {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x : ℝ → ℝ} (h : IsSHOSol m k x)
    (hne : ∃ t, x t ≠ 0) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic x T} (period m k) := by
  refine ⟨⟨period_pos hm hk, sho_periodic hm hk h⟩, ?_⟩
  rintro T ⟨hT, hper⟩
  have hA := (amp_pos_iff hm hk h).2 hne
  apply cos_least_period hA.ne' (omega_pos hm hk) hT
  intro t
  rw [← sho_amplitude_phase hm hk h, ← sho_amplitude_phase hm hk h]
  exact hper t

/-- **Isochrony.** Any two solutions of the same equation that are not identically zero have the
same least positive period, whatever their amplitudes and phases. -/
theorem sho_isochronous {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x y : ℝ → ℝ} (hx : IsSHOSol m k x)
    (hy : IsSHOSol m k y) (hxne : ∃ t, x t ≠ 0) (hyne : ∃ t, y t ≠ 0) {Tx Ty : ℝ}
    (hTx : IsLeast {T : ℝ | 0 < T ∧ Function.Periodic x T} Tx)
    (hTy : IsLeast {T : ℝ | 0 < T ∧ Function.Periodic y T} Ty) : Tx = Ty := by
  rw [(sho_least_period hm hk hx hxne).unique hTx |>.symm,
    (sho_least_period hm hk hy hyne).unique hTy |>.symm]

end SHO

section Anharmonic

/-- The anharmonic restoring force `F(x) = -sin x / cos³ x` (unit mass), the force of the potential
`(1/2) tan² x` on `(-π/2, π/2)`. -/
noncomputable def Fanh (x : ℝ) : ℝ := -(Real.sin x / Real.cos x ^ 3)

/-- The explicit solution of amplitude `A`: `x(t) = arcsin (sin A sin (t / cos A))`. -/
noncomputable def xanh (A t : ℝ) : ℝ := Real.arcsin (Real.sin A * Real.sin (t / Real.cos A))

/-- Its velocity, `(sin A / cos A) cos (t / cos A) / √(1 - sin² A sin² (t / cos A))`. -/
noncomputable def vanh (A t : ℝ) : ℝ :=
  Real.sin A * (1 / Real.cos A) * Real.cos (t / Real.cos A) /
    Real.sqrt (1 - (Real.sin A * Real.sin (t / Real.cos A)) ^ 2)

theorem Fanh_odd (x : ℝ) : Fanh (-x) = -Fanh x := by
  simp [Fanh, Real.sin_neg, Real.cos_neg, neg_div]

/-- `F` is the force of the potential `(1/2) tan² x`: where `cos x ≠ 0`, the derivative of
`(1/2) tan² x` is `-F(x)`. -/
theorem Fanh_potential {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun y => Real.tan y ^ 2 / 2) (-Fanh x) x := by
  have h := ((Real.hasDerivAt_tan hx).pow 2).div_const 2
  convert h using 1
  rw [Fanh, Real.tan_eq_sin_div_cos]
  norm_num
  field_simp

/-- `F` is restoring: `F(x) < 0` for `0 < x < π/2`. -/
theorem Fanh_neg {x : ℝ} (h0 : 0 < x) (h1 : x < π / 2) : Fanh x < 0 := by
  unfold Fanh
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have : 0 < Real.sin x / Real.cos x ^ 3 := by positivity
  linarith

/-- Linear part of `F` at the equilibrium: `F'(0) = -1`, the unit harmonic oscillator. -/
theorem Fanh_hasDerivAt_zero : HasDerivAt Fanh (-1) 0 := by
  have hc := (Real.hasDerivAt_cos 0).pow 3
  have hq := (Real.hasDerivAt_sin 0).div hc (by simp)
  have := hq.neg
  convert this using 1
  simp

/-- `F` is not linear on `(-π/2, π/2)`: no `k` gives `F(x) = -k x` there. -/
theorem Fanh_not_linear : ¬ ∃ k : ℝ, ∀ x ∈ Set.Ioo (-(π / 2)) (π / 2), Fanh x = -(k * x) := by
  rintro ⟨k, hk⟩
  have hpi := Real.pi_pos
  have h4 := hk (π / 4) ⟨by linarith, by linarith⟩
  have h3 := hk (π / 3) ⟨by linarith, by linarith⟩
  simp only [Fanh, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_three,
    Real.cos_pi_div_three] at h4 h3
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s2p : 0 < Real.sqrt 2 := by positivity
  have s3 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have e4 : Real.sqrt 2 / 2 / (Real.sqrt 2 / 2) ^ 3 = 2 := by
    field_simp
    nlinarith
  have e3 : Real.sqrt 3 / 2 / (1 / 2) ^ 3 = 4 * Real.sqrt 3 := by ring
  rw [e4] at h4
  rw [e3] at h3
  have hk1 : k * π = 8 := by linarith
  have hk2 : k * π = 12 * Real.sqrt 3 := by linarith
  linarith

/-- **The explicit anharmonic motion, general form.** For `0 ≤ s < 1` and `w² (1 - s²) = 1`,
`X(u) = arcsin (s sin (w u))` has derivative `V(u) = s w cos (w u) / √(1 - (s sin (w u))²)` and
`V` has derivative `F(X(u))`, `F(x) = -sin x / cos³ x`. -/
theorem anh_solves_aux {s w : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hw : w ^ 2 * (1 - s ^ 2) = 1)
    (t : ℝ) :
    HasDerivAt (fun u => Real.arcsin (s * Real.sin (w * u)))
      (s * w * Real.cos (w * t) / Real.sqrt (1 - (s * Real.sin (w * t)) ^ 2)) t ∧
    HasDerivAt (fun u => s * w * Real.cos (w * u) / Real.sqrt (1 - (s * Real.sin (w * u)) ^ 2))
      (Fanh (Real.arcsin (s * Real.sin (w * t)))) t := by
  have hy : ∀ u, HasDerivAt (fun u => s * Real.sin (w * u)) (s * w * Real.cos (w * u)) u := by
    intro u
    have := (hasDerivAt_sin_mul w u).const_mul s
    convert this using 1; ring
  have hy' : ∀ u, HasDerivAt (fun u => s * w * Real.cos (w * u))
      (-(w ^ 2) * (s * Real.sin (w * u))) u := by
    intro u
    have := (hasDerivAt_cos_mul w u).const_mul (s * w)
    convert this using 1; ring
  have hlt : |s * Real.sin (w * t)| < 1 := by
    rw [abs_mul, abs_of_nonneg hs0]
    calc s * |Real.sin (w * t)| ≤ s * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hs0
      _ < 1 := by linarith
  have hy1 : s * Real.sin (w * t) ≠ 1 := fun h => by rw [h] at hlt; simp at hlt
  have hym1 : s * Real.sin (w * t) ≠ -1 := fun h => by rw [h] at hlt; simp at hlt
  have h1y : 0 < 1 - (s * Real.sin (w * t)) ^ 2 := by
    have : (s * Real.sin (w * t)) ^ 2 < 1 := by
      have := sq_lt_sq' (abs_lt.1 hlt).1 (abs_lt.1 hlt).2
      simpa using this
    linarith
  have hcpos : 0 < Real.sqrt (1 - (s * Real.sin (w * t)) ^ 2) := Real.sqrt_pos.2 h1y
  have hcsq : Real.sqrt (1 - (s * Real.sin (w * t)) ^ 2) ^ 2 = 1 - (s * Real.sin (w * t)) ^ 2 :=
    Real.sq_sqrt h1y.le
  constructor
  · have := (Real.hasDerivAt_arcsin hym1 hy1).comp t (hy t)
    convert this using 1
    ring
  · have hsq : HasDerivAt (fun u => Real.sqrt (1 - (s * Real.sin (w * u)) ^ 2))
        ((-(2 * (s * Real.sin (w * t)) * (s * w * Real.cos (w * t)))) /
          (2 * Real.sqrt (1 - (s * Real.sin (w * t)) ^ 2))) t := by
      have h1 : HasDerivAt (fun u => 1 - (s * Real.sin (w * u)) ^ 2)
          (-(2 * (s * Real.sin (w * t)) * (s * w * Real.cos (w * t)))) t := by
        have := ((hy t).pow 2).const_sub 1
        convert this using 1
        simp
      exact h1.sqrt h1y.ne'
    have hv := (hy' t).div hsq hcpos.ne'
    convert hv using 1
    unfold Fanh
    rw [Real.sin_arcsin (by linarith [(abs_lt.1 hlt).1]) (by linarith [(abs_lt.1 hlt).2]),
      Real.cos_arcsin]
    set c := Real.sqrt (1 - (s * Real.sin (w * t)) ^ 2) with hc_def
    set y := s * Real.sin (w * t) with hy_def
    have hsc : Real.sin (w * t) ^ 2 + Real.cos (w * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have e1 : (s * w * Real.cos (w * t)) ^ 2 = w ^ 2 * c ^ 2 - 1 := by
      rw [hcsq, hy_def]
      linear_combination (s ^ 2 * w ^ 2) * hsc - hw
    have hc0 : c ≠ 0 := hcpos.ne'
    symm
    calc (-(w ^ 2) * y * c - s * w * Real.cos (w * t) * (-(2 * y * (s * w * Real.cos (w * t))) /
          (2 * c))) / c ^ 2
        = (-(w ^ 2) * y * c + y * (s * w * Real.cos (w * t)) ^ 2 / c) / c ^ 2 := by
          field_simp; ring
      _ = (-(w ^ 2) * y * c + y * (w ^ 2 * c ^ 2 - 1) / c) / c ^ 2 := by rw [e1]
      _ = -(y / c ^ 3) := by field_simp; ring

/-- `0 < sin A < 1`, `cos A > 0` and `(1/cos A)² (1 - sin² A) = 1` for `0 < A < π/2`. -/
theorem anh_params {A : ℝ} (hA0 : 0 < A) (hA1 : A < π / 2) :
    0 < Real.sin A ∧ Real.sin A < 1 ∧ 0 < Real.cos A ∧
    (1 / Real.cos A) ^ 2 * (1 - Real.sin A ^ 2) = 1 := by
  have hc : 0 < Real.cos A := Real.cos_pos_of_mem_Ioo ⟨by linarith, hA1⟩
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hA0 (by linarith), ?_, hc, ?_⟩
  · rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hA1
  · rw [← Real.cos_sq']; field_simp

theorem xanh_eq (A : ℝ) : xanh A = fun u => Real.arcsin (Real.sin A * Real.sin ((1 / Real.cos A) * u)) := by
  funext u; unfold xanh; congr 2; ring_nf

theorem vanh_eq (A : ℝ) : vanh A = fun u => Real.sin A * (1 / Real.cos A) *
    Real.cos ((1 / Real.cos A) * u) / Real.sqrt (1 - (Real.sin A * Real.sin ((1 / Real.cos A) * u)) ^ 2) := by
  funext u; unfold vanh; ring_nf

/-- **The explicit anharmonic motion solves `x'' = F(x)`.** For `0 < A < π/2`,
`x(t) = arcsin (sin A sin (t / cos A))` has derivative `vanh A t`, and `vanh A` has derivative
`F(x(t)) = -sin x(t) / cos³ x(t)` at every `t`. -/
theorem xanh_solves {A : ℝ} (hA0 : 0 < A) (hA1 : A < π / 2) (t : ℝ) :
    HasDerivAt (xanh A) (vanh A t) t ∧ HasDerivAt (vanh A) (Fanh (xanh A t)) t := by
  obtain ⟨hs0, hs1, hc, hw⟩ := anh_params hA0 hA1
  have := anh_solves_aux hs0.le hs1 hw t
  rw [xanh_eq, vanh_eq]
  exact this

/-- **Amplitude of the anharmonic motion.** For `0 < A < π/2`, `-A ≤ x(t) ≤ A` for every `t`,
`x(0) = 0` and `x((π/2) cos A) = A`: the amplitude is exactly `A`. -/
theorem xanh_amplitude {A : ℝ} (hA0 : 0 < A) (hA1 : A < π / 2) :
    (∀ t, -A ≤ xanh A t ∧ xanh A t ≤ A) ∧ xanh A 0 = 0 ∧ xanh A (π / 2 * Real.cos A) = A := by
  obtain ⟨hs0, hs1, hc, hw⟩ := anh_params hA0 hA1
  have hAs : Real.arcsin (Real.sin A) = A := Real.arcsin_sin (by linarith) hA1.le
  refine ⟨fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold xanh
    have : -Real.sin A ≤ Real.sin A * Real.sin (t / Real.cos A) := by
      have := Real.neg_one_le_sin (t / Real.cos A)
      nlinarith
    have := Real.monotone_arcsin this
    rwa [Real.arcsin_neg, hAs] at this
  · unfold xanh
    have : Real.sin A * Real.sin (t / Real.cos A) ≤ Real.sin A := by
      have := Real.sin_le_one (t / Real.cos A)
      nlinarith
    have := Real.monotone_arcsin this
    rwa [hAs] at this
  · simp [xanh]
  · unfold xanh
    rw [show π / 2 * Real.cos A / Real.cos A = π / 2 by field_simp, Real.sin_pi_div_two, mul_one,
      hAs]

/-- **Least period of the anharmonic motion: `2π cos A`.** For `0 < A < π/2`, the motion of
amplitude `A` repeats after `2π cos A` and after no smaller positive time. -/
theorem xanh_least_period {A : ℝ} (hA0 : 0 < A) (hA1 : A < π / 2) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (xanh A) T} (2 * π * Real.cos A) := by
  obtain ⟨hs0, hs1, hc, hw⟩ := anh_params hA0 hA1
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · intro t
    unfold xanh
    rw [show (t + 2 * π * Real.cos A) / Real.cos A = t / Real.cos A + 2 * π by field_simp,
      Real.sin_add_two_pi]
  · rintro T ⟨hT, hper⟩
    have hmem : ∀ u, Real.sin A * Real.sin (u / Real.cos A) ∈ Set.Icc (-1 : ℝ) 1 := by
      intro u
      have h1 := Real.neg_one_le_sin (u / Real.cos A)
      have h2 := Real.sin_le_one (u / Real.cos A)
      constructor <;> nlinarith
    have hy : ∀ t, Real.sin A * Real.cos ((1 / Real.cos A) * (t + T) - π / 2) =
        Real.sin A * Real.cos ((1 / Real.cos A) * t - π / 2) := by
      intro t
      have := hper t
      unfold xanh at this
      have := Real.injOn_arcsin (hmem _) (hmem _) this
      rw [Real.cos_sub_pi_div_two, Real.cos_sub_pi_div_two]
      convert this using 3 <;> ring
    have := cos_least_period hs0.ne' (by positivity) hT hy
    rwa [show 2 * π / (1 / Real.cos A) = 2 * π * Real.cos A by field_simp] at this

/-- **The anharmonic period depends strictly on the amplitude.** For `0 < A₁ < A₂ < π/2` the least
periods satisfy `2π cos A₂ < 2π cos A₁`; two motions of different amplitude never share their least
period. -/
theorem xanh_period_strict_anti {A₁ A₂ : ℝ} (h1 : 0 < A₁) (h12 : A₁ < A₂) (h2 : A₂ < π / 2) :
    2 * π * Real.cos A₂ < 2 * π * Real.cos A₁ := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two h1.le h2.le h12
  have hpi := Real.pi_pos
  nlinarith

theorem xanh_period_injective {A₁ A₂ T₁ T₂ : ℝ} (h1 : 0 < A₁) (h1' : A₁ < π / 2) (h2 : 0 < A₂)
    (h2' : A₂ < π / 2) (hT1 : IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (xanh A₁) T} T₁)
    (hT2 : IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (xanh A₂) T} T₂) : T₁ = T₂ ↔ A₁ = A₂ := by
  rw [← (xanh_least_period h1 h1').unique hT1, ← (xanh_least_period h2 h2').unique hT2]
  constructor
  · intro h
    rcases lt_trichotomy A₁ A₂ with h' | h' | h'
    · exact absurd h (xanh_period_strict_anti h1 h' h2').ne'
    · exact h'
    · exact absurd h (xanh_period_strict_anti h2 h' h1').ne
  · rintro rfl; rfl

/-- A solution of the purely cubic law `x'' = -ε x³`. -/
def IsCubicSol (ε : ℝ) (x : ℝ → ℝ) : Prop :=
  Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧ ∀ t, deriv (deriv x) t = -(ε * x t ^ 3)

/-- **Scaling of the cubic oscillator.** If `x` solves `x'' = -ε x³` then, for every `λ > 0`,
`x_λ(t) = λ x(λ t)` solves the same law, and `T` is a period of `x` iff `T/λ` is a period of
`x_λ`; a least positive period `T₀` of `x` becomes the least positive period `T₀/λ` of `x_λ`.
So the rescaled motion, whose values are `λ` times those of `x`, has its least period divided
by `λ`. -/
theorem cubic_scaling {ε : ℝ} {x : ℝ → ℝ} (hx : IsCubicSol ε x) {lam : ℝ} (hl : 0 < lam) :
    IsCubicSol ε (fun t => lam * x (lam * t)) ∧
    (∀ T, Function.Periodic x T ↔ Function.Periodic (fun t => lam * x (lam * t)) (T / lam)) ∧
    (∀ T₀, IsLeast {T : ℝ | 0 < T ∧ Function.Periodic x T} T₀ →
      IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (fun t => lam * x (lam * t)) T} (T₀ / lam)) := by
  obtain ⟨hd, hd2, heq⟩ := hx
  have h1 : ∀ t, HasDerivAt (fun t => lam * x (lam * t)) (lam ^ 2 * deriv x (lam * t)) t := by
    intro t
    have := ((hd (lam * t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul lam)).const_mul lam
    convert this using 1; simp; ring
  have e1 : deriv (fun t => lam * x (lam * t)) = fun t => lam ^ 2 * deriv x (lam * t) :=
    funext fun t => (h1 t).deriv
  have h2 : ∀ t, HasDerivAt (fun t => lam ^ 2 * deriv x (lam * t))
      (lam ^ 3 * deriv (deriv x) (lam * t)) t := by
    intro t
    have := ((hd2 (lam * t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul lam)).const_mul (lam ^ 2)
    convert this using 1; simp; ring
  have hper : ∀ T, Function.Periodic x T ↔
      Function.Periodic (fun t => lam * x (lam * t)) (T / lam) := by
    intro T
    constructor
    · intro h t
      simp only
      rw [show lam * (t + T / lam) = lam * t + T by field_simp, h]
    · intro h t
      have := h (t / lam)
      simp only at this
      rw [show lam * (t / lam + T / lam) = t + T by field_simp,
        show lam * (t / lam) = t by field_simp] at this
      exact mul_left_cancel₀ hl.ne' this
  refine ⟨⟨fun t => (h1 t).differentiableAt, ?_, ?_⟩, hper, ?_⟩
  · rw [e1]; exact fun t => (h2 t).differentiableAt
  · intro t
    rw [e1, (h2 t).deriv, heq]; ring
  · rintro T₀ ⟨⟨hT0, hp0⟩, hmin⟩
    refine ⟨⟨div_pos hT0 hl, (hper T₀).1 hp0⟩, ?_⟩
    rintro T ⟨hT, hpT⟩
    have : Function.Periodic x (T * lam) := by
      rw [hper]; rwa [show T * lam / lam = T by field_simp]
    have := hmin ⟨mul_pos hT hl, this⟩
    rw [div_le_iff₀ hl]; exact this

end Anharmonic

/-- **S-0062 flagship: simple harmonic motion with amplitude-independent period.**
For every `m > 0`, `k > 0`, with `ω = √(k/m)` and `T = 2π/ω`, and every solution `x` of
`m x'' + k x = 0` (`x` and `x'` differentiable on `ℝ`):
(1) `x(t) = x(0) cos (ω t) + (x'(0)/ω) sin (ω t)`; (2) every `a cos (ω t) + b sin (ω t)` is a
solution with `x(0) = a`, `x'(0) = b ω`; (3) solutions with equal `x(0)`, `x'(0)` are equal;
(4) `x(t) = A cos (ω t - φ)` with `A = √(x(0)² + (x'(0)/ω)²)`; (5) the energy
`(1/2) m x'² + (1/2) k x²` equals `(1/2) k A²` at every time; (6) `x² + (x'/ω)² = A²`;
(7) `T = 2π √(m/k)` and `x` repeats after `T`; (8) a solution not identically zero has least
positive period exactly `T`; (9) any two such solutions have the same least period.
Contrast, for the restoring force `F(x) = -sin x / cos³ x` on `(-π/2, π/2)` (unit mass): (10) `F`
is odd, `F(x) < 0` for `0 < x < π/2`, `F` is the force of the potential `(1/2) tan² x`, `F'(0) = -1`,
and no `k` gives `F(x) = -k x` on `(-π/2, π/2)`; (11) for `0 < A < π/2`,
`x(t) = arcsin (sin A sin (t / cos A))` solves `x'' = F(x)`; (12) its amplitude is `A`; (13) its
least period is `2π cos A`; (14) that period is strictly decreasing in `A`, so different
amplitudes have different least periods. (15) For the cubic law `x'' = -ε x³` and `λ > 0`,
`λ x(λ t)` is again a solution and a least positive period `T₀` of `x` becomes `T₀/λ`. -/
theorem S0062_simple_harmonic_oscillator_complete :
    (∀ m k : ℝ, 0 < m → 0 < k → ∀ x : ℝ → ℝ, IsSHOSol m k x → ∀ t,
      x t = x 0 * Real.cos (omega m k * t) + deriv x 0 / omega m k * Real.sin (omega m k * t)) ∧
    (∀ m k : ℝ, 0 < m → 0 < k → ∀ a b : ℝ,
      IsSHOSol m k (fun t => a * Real.cos (omega m k * t) + b * Real.sin (omega m k * t)) ∧
      (fun t => a * Real.cos (omega m k * t) + b * Real.sin (omega m k * t)) 0 = a ∧
      deriv (fun t => a * Real.cos (omega m k * t) + b * Real.sin (omega m k * t)) 0
        = b * omega m k) ∧
    (∀ m k : ℝ, 0 < m → 0 < k → ∀ x y : ℝ → ℝ, IsSHOSol m k x → IsSHOSol m k y →
      x 0 = y 0 → deriv x 0 = deriv y 0 → x = y) ∧
    (∀ m k : ℝ, 0 < m → 0 < k → ∀ x : ℝ → ℝ, IsSHOSol m k x → ∀ t,
      x t = amp m k (x 0) (deriv x 0) *
        Real.cos (omega m k * t - phase m k (x 0) (deriv x 0))) ∧
    (∀ m k : ℝ, 0 < m → 0 < k → ∀ x : ℝ → ℝ, IsSHOSol m k x → ∀ t,
      (1 / 2) * m * deriv x t ^ 2 + (1 / 2) * k * x t ^ 2
        = (1 / 2) * k * amp m k (x 0) (deriv x 0) ^ 2) ∧
    (∀ m k : ℝ, 0 < m → 0 < k → ∀ x : ℝ → ℝ, IsSHOSol m k x → ∀ t,
      x t ^ 2 + (deriv x t / omega m k) ^ 2 = amp m k (x 0) (deriv x 0) ^ 2) ∧
    (∀ m k : ℝ, 0 < m → 0 < k → period m k = 2 * π * Real.sqrt (m / k) ∧
      ∀ x : ℝ → ℝ, IsSHOSol m k x → Function.Periodic x (period m k)) ∧
    (∀ m k : ℝ, 0 < m → 0 < k → ∀ x : ℝ → ℝ, IsSHOSol m k x → (∃ t, x t ≠ 0) →
      IsLeast {T : ℝ | 0 < T ∧ Function.Periodic x T} (period m k)) ∧
    (∀ m k : ℝ, 0 < m → 0 < k → ∀ x y : ℝ → ℝ, IsSHOSol m k x → IsSHOSol m k y →
      (∃ t, x t ≠ 0) → (∃ t, y t ≠ 0) → ∀ Tx Ty : ℝ,
      IsLeast {T : ℝ | 0 < T ∧ Function.Periodic x T} Tx →
      IsLeast {T : ℝ | 0 < T ∧ Function.Periodic y T} Ty → Tx = Ty) ∧
    ((∀ x, Fanh (-x) = -Fanh x) ∧ (∀ x, 0 < x → x < π / 2 → Fanh x < 0) ∧
      (∀ x, Real.cos x ≠ 0 → HasDerivAt (fun y => Real.tan y ^ 2 / 2) (-Fanh x) x) ∧
      HasDerivAt Fanh (-1) 0 ∧
      ¬ ∃ k : ℝ, ∀ x ∈ Set.Ioo (-(π / 2)) (π / 2), Fanh x = -(k * x)) ∧
    (∀ A : ℝ, 0 < A → A < π / 2 → ∀ t,
      HasDerivAt (xanh A) (vanh A t) t ∧ HasDerivAt (vanh A) (Fanh (xanh A t)) t) ∧
    (∀ A : ℝ, 0 < A → A < π / 2 →
      (∀ t, -A ≤ xanh A t ∧ xanh A t ≤ A) ∧ xanh A 0 = 0 ∧ xanh A (π / 2 * Real.cos A) = A) ∧
    (∀ A : ℝ, 0 < A → A < π / 2 →
      IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (xanh A) T} (2 * π * Real.cos A)) ∧
    (∀ A₁ A₂ : ℝ, 0 < A₁ → A₁ < A₂ → A₂ < π / 2 →
      2 * π * Real.cos A₂ < 2 * π * Real.cos A₁) ∧
    (∀ ε : ℝ, ∀ x : ℝ → ℝ, IsCubicSol ε x → ∀ lam : ℝ, 0 < lam →
      IsCubicSol ε (fun t => lam * x (lam * t)) ∧
      ∀ T₀, IsLeast {T : ℝ | 0 < T ∧ Function.Periodic x T} T₀ →
        IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (fun t => lam * x (lam * t)) T} (T₀ / lam)) :=
  ⟨fun _ _ hm hk _ h t => sho_solution hm hk h t,
   fun _ _ hm hk a b => sho_family_solves hm hk a b,
   fun _ _ hm hk _ _ hx hy h0 h1 => sho_unique hm hk hx hy h0 h1,
   fun _ _ hm hk _ h t => sho_amplitude_phase hm hk h t,
   fun _ _ hm hk _ h t => sho_energy hm hk h t,
   fun _ _ hm hk _ h t => sho_ellipse hm hk h t,
   fun m k hm hk => ⟨period_eq m k, fun _ h => sho_periodic hm hk h⟩,
   fun _ _ hm hk _ h hne => sho_least_period hm hk h hne,
   fun _ _ hm hk _ _ hx hy hxne hyne _ _ hTx hTy => sho_isochronous hm hk hx hy hxne hyne hTx hTy,
   ⟨Fanh_odd, fun _ h0 h1 => Fanh_neg h0 h1, fun _ hx => Fanh_potential hx, Fanh_hasDerivAt_zero,
    Fanh_not_linear⟩,
   fun _ h0 h1 t => xanh_solves h0 h1 t,
   fun _ h0 h1 => xanh_amplitude h0 h1,
   fun _ h0 h1 => xanh_least_period h0 h1,
   fun _ _ h1 h12 h2 => xanh_period_strict_anti h1 h12 h2,
   fun _ _ hx _ hl => ⟨(cubic_scaling hx hl).1, (cubic_scaling hx hl).2.2⟩⟩

end W22S0062

/-! # S-0112: damped driven oscillator, resonance peak and quality factor -/

namespace W22S0112

open Real Filter Topology
open W22S0062 (hasDerivAt_cos_mul hasDerivAt_sin_mul harmonic_solution)

section Basics

theorem hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun t => Real.exp (c * t)) (c * Real.exp (c * t)) t := by
  have := ((hasDerivAt_id t).const_mul c).exp
  simp only [id, mul_one] at this
  convert this using 1; ring

theorem hasDerivAt_cosh_mul (w t : ℝ) :
    HasDerivAt (fun t => Real.cosh (w * t)) (w * Real.sinh (w * t)) t := by
  have := ((hasDerivAt_id t).const_mul w).cosh
  simp only [id, mul_one] at this
  convert this using 1; ring

theorem hasDerivAt_sinh_mul (w t : ℝ) :
    HasDerivAt (fun t => Real.sinh (w * t)) (w * Real.cosh (w * t)) t := by
  have := ((hasDerivAt_id t).const_mul w).sinh
  simp only [id, mul_one] at this
  convert this using 1; ring

/-- **General solution of `y'' = κ² y`**, `κ ≠ 0`: if `y' = v` and `v' = κ² y` at every time, then
`y t = cosh (κ t) y 0 + (sinh (κ t)/κ) v 0`. -/
theorem hyperbolic_solution {κ : ℝ} (hκ : κ ≠ 0) {y v : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (v t) t) (hv : ∀ t, HasDerivAt v (κ ^ 2 * y t) t) (t : ℝ) :
    y t = Real.cosh (κ * t) * y 0 + Real.sinh (κ * t) / κ * v 0 := by
  let C : ℝ → ℝ := fun s => Real.cosh (κ * s) * y s - Real.sinh (κ * s) / κ * v s
  let S : ℝ → ℝ := fun s => -(Real.sinh (κ * s) * y s) + Real.cosh (κ * s) / κ * v s
  have hC : ∀ s, HasDerivAt C 0 s := by
    intro s
    have := ((hasDerivAt_cosh_mul κ s).mul (hy s)).sub
      (((hasDerivAt_sinh_mul κ s).div_const κ).mul (hv s))
    convert this using 1
    field_simp; ring
  have hS : ∀ s, HasDerivAt S 0 s := by
    intro s
    have := ((hasDerivAt_sinh_mul κ s).mul (hy s)).neg.add
      (((hasDerivAt_cosh_mul κ s).div_const κ).mul (hv s))
    convert this using 1
    field_simp; ring
  have hCt : C t = C 0 :=
    is_const_of_deriv_eq_zero (fun s => (hC s).differentiableAt) (fun s => (hC s).deriv) t 0
  have hSt : S t = S 0 :=
    is_const_of_deriv_eq_zero (fun s => (hS s).differentiableAt) (fun s => (hS s).deriv) t 0
  have h := Real.cosh_sq_sub_sinh_sq (κ * t)
  have key : y t = Real.cosh (κ * t) * C t + Real.sinh (κ * t) * S t := by
    simp only [C, S]
    linear_combination (-(y t)) * h
  rw [key, hCt, hSt]
  simp only [C, S, mul_zero, Real.cosh_zero, Real.sinh_zero]
  ring

/-- Derivatives of `a cos (ω t) + b sin (ω t)`. -/
theorem trig_hasDerivAt (a b ω t : ℝ) :
    HasDerivAt (fun t => a * Real.cos (ω * t) + b * Real.sin (ω * t))
      (-(a * ω) * Real.sin (ω * t) + b * ω * Real.cos (ω * t)) t := by
  have := ((hasDerivAt_cos_mul ω t).const_mul a).add ((hasDerivAt_sin_mul ω t).const_mul b)
  convert this using 1; ring

theorem trig_hasDerivAt' (a b ω t : ℝ) :
    HasDerivAt (fun t => -(a * ω) * Real.sin (ω * t) + b * ω * Real.cos (ω * t))
      (-(ω ^ 2) * (a * Real.cos (ω * t) + b * Real.sin (ω * t))) t := by
  have := ((hasDerivAt_sin_mul ω t).const_mul (-(a * ω))).add
    ((hasDerivAt_cos_mul ω t).const_mul (b * ω))
  convert this using 1; ring

theorem tendsto_exp_decay (M : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t => M * Real.exp (-α * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => -α * t) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hα) tendsto_id
  have := (Real.tendsto_exp_atBot.comp h1).const_mul M
  simpa using this

end Basics

section Equation

/-- A solution of the driven equation `x'' + 2γ x' + ω₀² x = f₀ cos (ω t)`: `x` and `x'` are
differentiable on `ℝ` and the equation holds at every `t`. (`f₀ = F₀/m` is the force amplitude per
unit mass.) -/
def IsDrivenSol (ω0 γ f0 ω : ℝ) (x : ℝ → ℝ) : Prop :=
  Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
    ∀ t, deriv (deriv x) t + 2 * γ * deriv x t + ω0 ^ 2 * x t = f0 * Real.cos (ω * t)

/-- A solution of the free damped equation `x'' + 2γ x' + ω₀² x = 0`. -/
def IsHomSol (ω0 γ : ℝ) (x : ℝ → ℝ) : Prop :=
  Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
    ∀ t, deriv (deriv x) t + 2 * γ * deriv x t + ω0 ^ 2 * x t = 0

/-- `D(ω) = (ω₀² - ω²)² + 4 γ² ω²`. -/
noncomputable def Dn (ω0 γ ω : ℝ) : ℝ := (ω0 ^ 2 - ω ^ 2) ^ 2 + 4 * γ ^ 2 * ω ^ 2

/-- The steady-state amplitude `A(ω) = f₀ / √D(ω)`. -/
noncomputable def Amp (ω0 γ f0 ω : ℝ) : ℝ := f0 / Real.sqrt (Dn ω0 γ ω)

/-- The phase lag `δ(ω) = arccos ((ω₀² - ω²)/√D(ω))`. -/
noncomputable def delta (ω0 γ ω : ℝ) : ℝ := Real.arccos ((ω0 ^ 2 - ω ^ 2) / Real.sqrt (Dn ω0 γ ω))

/-- The steady-state motion `x_p(t) = A(ω) cos (ω t - δ(ω))`. -/
noncomputable def xp (ω0 γ f0 ω t : ℝ) : ℝ := Amp ω0 γ f0 ω * Real.cos (ω * t - delta ω0 γ ω)

theorem Dn_pos {ω0 γ ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω) : 0 < Dn ω0 γ ω := by
  unfold Dn; positivity

/-- Completed square: `D(ω) = (ω² - (ω₀² - 2γ²))² + 4γ² (ω₀² - γ²)`. -/
theorem Dn_eq (ω0 γ ω : ℝ) :
    Dn ω0 γ ω = (ω ^ 2 - (ω0 ^ 2 - 2 * γ ^ 2)) ^ 2 + 4 * γ ^ 2 * (ω0 ^ 2 - γ ^ 2) := by
  unfold Dn; ring

/-- **The phase lag.** `cos δ = (ω₀² - ω²)/√D` and `sin δ = 2γω/√D` (for `γ > 0`, `ω > 0`). -/
theorem cos_sin_delta {ω0 γ ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω) :
    Real.cos (delta ω0 γ ω) = (ω0 ^ 2 - ω ^ 2) / Real.sqrt (Dn ω0 γ ω) ∧
    Real.sin (delta ω0 γ ω) = 2 * γ * ω / Real.sqrt (Dn ω0 γ ω) := by
  have hD := Dn_pos (ω0 := ω0) hγ hω
  have hs := Real.sqrt_pos.2 hD
  have hsq : Real.sqrt (Dn ω0 γ ω) ^ 2 = Dn ω0 γ ω := Real.sq_sqrt hD.le
  have hle : ((ω0 ^ 2 - ω ^ 2) / Real.sqrt (Dn ω0 γ ω)) ^ 2 ≤ 1 := by
    rw [div_pow, hsq, div_le_one hD]
    unfold Dn; nlinarith [sq_nonneg (γ * ω)]
  have habs := (sq_le_one_iff_abs_le_one _).1 hle
  have hab := abs_le.1 habs
  unfold delta
  constructor
  · exact Real.cos_arccos hab.1 hab.2
  · rw [Real.sin_arccos, div_pow, hsq]
    have : 1 - (ω0 ^ 2 - ω ^ 2) ^ 2 / Dn ω0 γ ω = (2 * γ * ω / Real.sqrt (Dn ω0 γ ω)) ^ 2 := by
      rw [div_pow, hsq]; unfold Dn; field_simp; ring
    rw [this, Real.sqrt_sq (by positivity)]

/-- Cosine coefficient of the steady state, `f₀ (ω₀² - ω²)/D`. -/
noncomputable def ca (ω0 γ f0 ω : ℝ) : ℝ := f0 * (ω0 ^ 2 - ω ^ 2) / Dn ω0 γ ω

/-- Sine coefficient of the steady state, `f₀ 2γω/D`. -/
noncomputable def cb (ω0 γ f0 ω : ℝ) : ℝ := f0 * (2 * γ * ω) / Dn ω0 γ ω

/-- `x_p(t) = a cos (ω t) + b sin (ω t)` with `a = f₀ (ω₀² - ω²)/D`, `b = 2γω f₀/D`. -/
theorem xp_expand {ω0 γ f0 ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω) :
    xp ω0 γ f0 ω = fun t => ca ω0 γ f0 ω * Real.cos (ω * t) + cb ω0 γ f0 ω * Real.sin (ω * t) := by
  funext t
  obtain ⟨hc, hs⟩ := cos_sin_delta (ω0 := ω0) hγ hω
  have hD := Dn_pos (ω0 := ω0) hγ hω
  have hsq : Real.sqrt (Dn ω0 γ ω) ^ 2 = Dn ω0 γ ω := Real.sq_sqrt hD.le
  have hsp := Real.sqrt_pos.2 hD
  unfold xp Amp ca cb
  rw [Real.cos_sub, hc, hs]
  field_simp
  rw [hsq]
  ring

theorem xp_hasDerivAt {ω0 γ f0 ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω) (t : ℝ) :
    HasDerivAt (xp ω0 γ f0 ω) (-(ca ω0 γ f0 ω * ω) * Real.sin (ω * t) +
      cb ω0 γ f0 ω * ω * Real.cos (ω * t)) t := by
  rw [xp_expand hγ hω]; exact trig_hasDerivAt _ _ _ t

theorem deriv_xp {ω0 γ f0 ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω) :
    deriv (xp ω0 γ f0 ω) = fun t => -(ca ω0 γ f0 ω * ω) * Real.sin (ω * t) +
      cb ω0 γ f0 ω * ω * Real.cos (ω * t) :=
  funext fun t => (xp_hasDerivAt hγ hω t).deriv

/-- **The steady state solves the driven equation.** For `γ > 0`, `ω > 0`, every `ω₀` and `f₀`,
`x_p(t) = A(ω) cos (ω t - δ(ω))` with `A(ω) = f₀/√((ω₀² - ω²)² + 4γ²ω²)` solves
`x'' + 2γ x' + ω₀² x = f₀ cos (ω t)`. -/
theorem xp_solves {ω0 γ f0 ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω) :
    IsDrivenSol ω0 γ f0 ω (xp ω0 γ f0 ω) := by
  refine ⟨fun t => (xp_hasDerivAt hγ hω t).differentiableAt, ?_, ?_⟩
  · rw [deriv_xp hγ hω]; exact fun t => (trig_hasDerivAt' _ _ _ t).differentiableAt
  · intro t
    rw [deriv_xp hγ hω, (trig_hasDerivAt' _ _ _ t).deriv, xp_expand hγ hω]
    have hD := Dn_pos (ω0 := ω0) hγ hω
    unfold ca cb
    field_simp
    unfold Dn
    ring

theorem deriv_sub_fun {x y : ℝ → ℝ} (hx : Differentiable ℝ x) (hy : Differentiable ℝ y) :
    deriv (fun t => x t - y t) = fun t => deriv x t - deriv y t :=
  funext fun t => deriv_sub (hx t) (hy t)

theorem deriv_add_fun {x y : ℝ → ℝ} (hx : Differentiable ℝ x) (hy : Differentiable ℝ y) :
    deriv (fun t => x t + y t) = fun t => deriv x t + deriv y t :=
  funext fun t => deriv_add (hx t) (hy t)

/-- **Every solution is transient plus steady state.** If `x` solves the driven equation then
`x_h = x - x_p` solves the free damped equation (and `x = x_h + x_p`). -/
theorem sub_xp_hom {ω0 γ f0 ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω) {x : ℝ → ℝ}
    (hx : IsDrivenSol ω0 γ f0 ω x) : IsHomSol ω0 γ (fun t => x t - xp ω0 γ f0 ω t) := by
  obtain ⟨p1, p2, p3⟩ := xp_solves (ω0 := ω0) (f0 := f0) hγ hω
  obtain ⟨h1, h2, h3⟩ := hx
  have e1 := deriv_sub_fun h1 p1
  have e2 : deriv (deriv (fun t => x t - xp ω0 γ f0 ω t)) =
      fun t => deriv (deriv x) t - deriv (deriv (xp ω0 γ f0 ω)) t := by
    rw [e1]; exact deriv_sub_fun h2 p2
  refine ⟨h1.sub p1, ?_, ?_⟩
  · rw [e1]; exact h2.sub p2
  · intro t
    rw [e2, e1]
    simp only
    linear_combination h3 t - p3 t

/-- Conversely, the steady state plus any free solution solves the driven equation. -/
theorem add_xp_driven {ω0 γ f0 ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω) {y : ℝ → ℝ}
    (hy : IsHomSol ω0 γ y) : IsDrivenSol ω0 γ f0 ω (fun t => y t + xp ω0 γ f0 ω t) := by
  obtain ⟨p1, p2, p3⟩ := xp_solves (ω0 := ω0) (f0 := f0) hγ hω
  obtain ⟨h1, h2, h3⟩ := hy
  have e1 := deriv_add_fun h1 p1
  have e2 : deriv (deriv (fun t => y t + xp ω0 γ f0 ω t)) =
      fun t => deriv (deriv y) t + deriv (deriv (xp ω0 γ f0 ω)) t := by
    rw [e1]; exact deriv_add_fun h2 p2
  refine ⟨h1.add p1, ?_, ?_⟩
  · rw [e1]; exact h2.add p2
  · intro t
    rw [e2, e1]
    simp only
    linear_combination h3 t + p3 t

/-- **Reduction of the free damped equation.** For a free solution `x`, `u = e^{γt} x` and
`v = e^{γt} (x' + γ x)` satisfy `u' = v` and `v' = (γ² - ω₀²) u`. -/
theorem hom_reduce {ω0 γ : ℝ} {x : ℝ → ℝ} (hx : IsHomSol ω0 γ x) (t : ℝ) :
    HasDerivAt (fun t => Real.exp (γ * t) * x t)
      (Real.exp (γ * t) * (deriv x t + γ * x t)) t ∧
    HasDerivAt (fun t => Real.exp (γ * t) * (deriv x t + γ * x t))
      ((γ ^ 2 - ω0 ^ 2) * (Real.exp (γ * t) * x t)) t := by
  obtain ⟨h1, h2, h3⟩ := hx
  constructor
  · have := (hasDerivAt_exp_mul γ t).mul (h1 t).hasDerivAt
    convert this using 1; ring
  · have hs : HasDerivAt (fun t => deriv x t + γ * x t) (deriv (deriv x) t + γ * deriv x t) t :=
      (h2 t).hasDerivAt.add ((h1 t).hasDerivAt.const_mul γ)
    have := (hasDerivAt_exp_mul γ t).mul hs
    convert this using 1
    have := h3 t
    linear_combination (-(Real.exp (γ * t))) * this

/-- **Conversely**: if `u' = v` and `v' = (γ² - ω₀²) u` everywhere, then `x = e^{-γt} u` is a free
solution with `x(0) = u(0)` and `x'(0) = v(0) - γ u(0)`. -/
theorem hom_of_reduced {ω0 γ : ℝ} {u v : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (v t) t)
    (hv : ∀ t, HasDerivAt v ((γ ^ 2 - ω0 ^ 2) * u t) t) :
    IsHomSol ω0 γ (fun t => Real.exp (-γ * t) * u t) ∧ (fun t => Real.exp (-γ * t) * u t) 0 = u 0 ∧
    deriv (fun t => Real.exp (-γ * t) * u t) 0 = v 0 - γ * u 0 := by
  have d1 : ∀ t, HasDerivAt (fun t => Real.exp (-γ * t) * u t)
      (Real.exp (-γ * t) * (v t - γ * u t)) t := by
    intro t
    have := (hasDerivAt_exp_mul (-γ) t).mul (hu t)
    convert this using 1; ring
  have d2 : ∀ t, HasDerivAt (fun t => Real.exp (-γ * t) * (v t - γ * u t))
      (Real.exp (-γ * t) * ((2 * γ ^ 2 - ω0 ^ 2) * u t - 2 * γ * v t)) t := by
    intro t
    have := (hasDerivAt_exp_mul (-γ) t).mul ((hv t).sub ((hu t).const_mul γ))
    convert this using 1; simp only [Pi.sub_apply]; ring
  have e1 : deriv (fun t => Real.exp (-γ * t) * u t) =
      fun t => Real.exp (-γ * t) * (v t - γ * u t) := funext fun t => (d1 t).deriv
  refine ⟨⟨fun t => (d1 t).differentiableAt, ?_, ?_⟩, ?_, ?_⟩
  · rw [e1]; exact fun t => (d2 t).differentiableAt
  · intro t
    rw [e1, (d2 t).deriv]
    ring
  · simp
  · rw [e1]; simp

end Equation

section Regimes

/-- `Ω = √(ω₀² - γ²)`, the frequency of the underdamped motion. -/
noncomputable def Omg (ω0 γ : ℝ) : ℝ := Real.sqrt (ω0 ^ 2 - γ ^ 2)

/-- `κ = √(γ² - ω₀²)`, the rate parameter of the overdamped motion. -/
noncomputable def kap (ω0 γ : ℝ) : ℝ := Real.sqrt (γ ^ 2 - ω0 ^ 2)

theorem sq_lt_sq_of_pos {a b : ℝ} (ha : 0 < a) (h : a < b) : a ^ 2 < b ^ 2 := by nlinarith

/-- **Underdamped motion (`0 < γ < ω₀`).** Every free solution is
`x(t) = e^{-γt} (x(0) cos (Ω t) + ((x'(0) + γ x(0))/Ω) sin (Ω t))`, `Ω = √(ω₀² - γ²)`; and
`e^{γt}(x' + γ x) = (x'(0) + γ x(0)) cos (Ω t) - Ω x(0) sin (Ω t)`. -/
theorem underdamped_form {ω0 γ : ℝ} (hγ : 0 < γ) (h : γ < ω0) {x : ℝ → ℝ} (hx : IsHomSol ω0 γ x)
    (t : ℝ) :
    x t = Real.exp (-γ * t) * (x 0 * Real.cos (Omg ω0 γ * t) +
      (deriv x 0 + γ * x 0) / Omg ω0 γ * Real.sin (Omg ω0 γ * t)) ∧
    Real.exp (γ * t) * (deriv x t + γ * x t) =
      (deriv x 0 + γ * x 0) * Real.cos (Omg ω0 γ * t) - Omg ω0 γ * x 0 * Real.sin (Omg ω0 γ * t) := by
  have hpos : 0 < ω0 ^ 2 - γ ^ 2 := by nlinarith
  have hO : 0 < Omg ω0 γ := Real.sqrt_pos.2 hpos
  have hO2 : Omg ω0 γ ^ 2 = ω0 ^ 2 - γ ^ 2 := Real.sq_sqrt hpos.le
  have hu : ∀ t, HasDerivAt (fun t => Real.exp (γ * t) * x t)
      (Real.exp (γ * t) * (deriv x t + γ * x t)) t := fun t => (hom_reduce hx t).1
  have hv : ∀ t, HasDerivAt (fun t => Real.exp (γ * t) * (deriv x t + γ * x t))
      (-(Omg ω0 γ ^ 2) • (Real.exp (γ * t) * x t)) t := by
    intro t
    have := (hom_reduce hx t).2
    rw [smul_eq_mul, hO2]; convert this using 1; ring
  have hw : ∀ t, HasDerivAt (fun t => (γ ^ 2 - ω0 ^ 2) * (Real.exp (γ * t) * x t))
      (-(Omg ω0 γ ^ 2) • (Real.exp (γ * t) * (deriv x t + γ * x t))) t := by
    intro t
    have := (hu t).const_mul (γ ^ 2 - ω0 ^ 2)
    rw [smul_eq_mul, hO2]; convert this using 1; ring
  have hv' : ∀ t, HasDerivAt (fun t => Real.exp (γ * t) * (deriv x t + γ * x t))
      ((γ ^ 2 - ω0 ^ 2) * (Real.exp (γ * t) * x t)) t := fun t => (hom_reduce hx t).2
  have k1 := harmonic_solution hO.ne' hu hv t
  have k2 := harmonic_solution hO.ne' hv' hw t
  simp only [smul_eq_mul, mul_zero, Real.exp_zero, one_mul] at k1 k2
  constructor
  · have : x t = Real.exp (-γ * t) * (Real.exp (γ * t) * x t) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [this, k1]; ring
  · rw [k2]
    field_simp
    linear_combination (x 0 * Real.sin (Omg ω0 γ * t)) * hO2

/-- **Critically damped motion (`γ = ω₀`).** Every free solution is
`x(t) = e^{-γt} (x(0) + (x'(0) + γ x(0)) t)`; and `e^{γt}(x' + γ x)` is constant. -/
theorem critical_form {ω0 γ : ℝ} (h : γ = ω0) {x : ℝ → ℝ} (hx : IsHomSol ω0 γ x) (t : ℝ) :
    x t = Real.exp (-γ * t) * (x 0 + (deriv x 0 + γ * x 0) * t) ∧
    Real.exp (γ * t) * (deriv x t + γ * x t) = deriv x 0 + γ * x 0 := by
  have hv : ∀ t, HasDerivAt (fun t => Real.exp (γ * t) * (deriv x t + γ * x t)) 0 t := by
    intro t
    have := (hom_reduce hx t).2
    have h0 : γ ^ 2 - ω0 ^ 2 = 0 := by rw [h]; ring
    rw [h0, zero_mul] at this; exact this
  have hvc : ∀ t, Real.exp (γ * t) * (deriv x t + γ * x t) = deriv x 0 + γ * x 0 := by
    intro t
    have := is_const_of_deriv_eq_zero (fun s => (hv s).differentiableAt) (fun s => (hv s).deriv) t 0
    simpa using this
  have hu : ∀ t, HasDerivAt (fun t => Real.exp (γ * t) * x t - (deriv x 0 + γ * x 0) * t) 0 t := by
    intro t
    have := ((hom_reduce hx t).1).sub ((hasDerivAt_id t).const_mul (deriv x 0 + γ * x 0))
    rw [hvc t] at this
    convert this using 1; simp
  have huc := is_const_of_deriv_eq_zero (fun s => (hu s).differentiableAt) (fun s => (hu s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, one_mul, sub_zero] at huc
  refine ⟨?_, hvc t⟩
  have : x t = Real.exp (-γ * t) * (Real.exp (γ * t) * x t) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [this]
  congr 1
  linarith

/-- **Overdamped motion (`0 < ω₀ < γ`).** Every free solution is
`x(t) = e^{-γt} (x(0) cosh (κ t) + ((x'(0) + γ x(0))/κ) sinh (κ t))`, `κ = √(γ² - ω₀²)`,
equivalently `C₊ e^{(-γ+κ)t} + C₋ e^{(-γ-κ)t}` with `C± = (x(0) ± (x'(0) + γ x(0))/κ)/2`; and
`e^{γt}(x' + γ x) = (x'(0) + γ x(0)) cosh (κ t) + κ x(0) sinh (κ t)`. -/
theorem overdamped_form {ω0 γ : ℝ} (hω0 : 0 < ω0) (h : ω0 < γ) {x : ℝ → ℝ} (hx : IsHomSol ω0 γ x)
    (t : ℝ) :
    x t = Real.exp (-γ * t) * (x 0 * Real.cosh (kap ω0 γ * t) +
      (deriv x 0 + γ * x 0) / kap ω0 γ * Real.sinh (kap ω0 γ * t)) ∧
    x t = (x 0 + (deriv x 0 + γ * x 0) / kap ω0 γ) / 2 * Real.exp ((-γ + kap ω0 γ) * t) +
      (x 0 - (deriv x 0 + γ * x 0) / kap ω0 γ) / 2 * Real.exp ((-γ - kap ω0 γ) * t) ∧
    Real.exp (γ * t) * (deriv x t + γ * x t) =
      (deriv x 0 + γ * x 0) * Real.cosh (kap ω0 γ * t) + kap ω0 γ * x 0 * Real.sinh (kap ω0 γ * t) := by
  have hpos : 0 < γ ^ 2 - ω0 ^ 2 := by nlinarith
  have hK : 0 < kap ω0 γ := Real.sqrt_pos.2 hpos
  have hK2 : kap ω0 γ ^ 2 = γ ^ 2 - ω0 ^ 2 := Real.sq_sqrt hpos.le
  have hu : ∀ t, HasDerivAt (fun t => Real.exp (γ * t) * x t)
      (Real.exp (γ * t) * (deriv x t + γ * x t)) t := fun t => (hom_reduce hx t).1
  have hv : ∀ t, HasDerivAt (fun t => Real.exp (γ * t) * (deriv x t + γ * x t))
      (kap ω0 γ ^ 2 * (Real.exp (γ * t) * x t)) t := by
    intro t; rw [hK2]; exact (hom_reduce hx t).2
  have hw : ∀ t, HasDerivAt (fun t => (γ ^ 2 - ω0 ^ 2) * (Real.exp (γ * t) * x t))
      (kap ω0 γ ^ 2 * (Real.exp (γ * t) * (deriv x t + γ * x t))) t := by
    intro t; rw [hK2]; exact (hu t).const_mul _
  have hv' : ∀ t, HasDerivAt (fun t => Real.exp (γ * t) * (deriv x t + γ * x t))
      ((γ ^ 2 - ω0 ^ 2) * (Real.exp (γ * t) * x t)) t := fun t => (hom_reduce hx t).2
  have k1 := hyperbolic_solution hK.ne' hu hv t
  have k2 := hyperbolic_solution hK.ne' hv' hw t
  simp only [mul_zero, Real.exp_zero, one_mul] at k1 k2
  have hxu : x t = Real.exp (-γ * t) * (Real.exp (γ * t) * x t) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  have f1 : x t = Real.exp (-γ * t) * (x 0 * Real.cosh (kap ω0 γ * t) +
      (deriv x 0 + γ * x 0) / kap ω0 γ * Real.sinh (kap ω0 γ * t)) := by
    rw [hxu, k1]; ring
  refine ⟨f1, ?_, ?_⟩
  · rw [f1, Real.cosh_eq, Real.sinh_eq]
    have ea : Real.exp ((-γ + kap ω0 γ) * t) = Real.exp (-γ * t) * Real.exp (kap ω0 γ * t) := by
      rw [← Real.exp_add]; ring_nf
    have eb : Real.exp ((-γ - kap ω0 γ) * t) = Real.exp (-γ * t) * Real.exp (-(kap ω0 γ * t)) := by
      rw [← Real.exp_add]; ring_nf
    rw [ea, eb]; ring
  · rw [k2]
    field_simp
    linear_combination (-(x 0 * Real.sinh (kap ω0 γ * t))) * hK2

/-- **Decay from growth bounds.** For `γ > 0`, any function `x` and any `M`, `β`: if, for every
`t ≥ 0`, `|e^{γt} x(t)| ≤ M e^{βt}` and `|e^{γt}(x'(t) + γ x(t))| ≤ M e^{βt}`, then
`|x(t)| ≤ (1+γ) M e^{-(γ-β)t}` and `|x'(t)| ≤ (1+γ) M e^{-(γ-β)t}` for every `t ≥ 0` (a decay
when `β < γ`). -/
theorem decay_of_bounds {γ : ℝ} (hγ : 0 < γ) {x : ℝ → ℝ} {M β : ℝ}
    (hb : ∀ t, 0 ≤ t → |Real.exp (γ * t) * x t| ≤ M * Real.exp (β * t) ∧
      |Real.exp (γ * t) * (deriv x t + γ * x t)| ≤ M * Real.exp (β * t)) (t : ℝ) (ht : 0 ≤ t) :
    |x t| ≤ (1 + γ) * M * Real.exp (-(γ - β) * t) ∧
    |deriv x t| ≤ (1 + γ) * M * Real.exp (-(γ - β) * t) := by
  obtain ⟨b1, b2⟩ := hb t ht
  have hE : Real.exp (-(γ - β) * t) = Real.exp (-γ * t) * Real.exp (β * t) := by
    rw [← Real.exp_add]; ring_nf
  have hx : x t = Real.exp (-γ * t) * (Real.exp (γ * t) * x t) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  have hd : deriv x t = Real.exp (-γ * t) * (Real.exp (γ * t) * (deriv x t + γ * x t)) - γ * x t := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  have hpos := Real.exp_pos (-γ * t)
  have hM : 0 ≤ M := by
    have := (abs_nonneg _).trans b1
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _) |> fun h => by
      by_contra hc; push_neg at hc
      have : M * Real.exp (β * t) < 0 := mul_neg_of_neg_of_pos hc (Real.exp_pos _)
      linarith [(abs_nonneg (Real.exp (γ * t) * x t)).trans b1]
  have bx : |x t| ≤ M * Real.exp (-(γ - β) * t) := by
    rw [hx, abs_mul, abs_of_pos hpos, hE]
    calc Real.exp (-γ * t) * |Real.exp (γ * t) * x t| ≤ Real.exp (-γ * t) * (M * Real.exp (β * t)) :=
          mul_le_mul_of_nonneg_left b1 hpos.le
      _ = M * (Real.exp (-γ * t) * Real.exp (β * t)) := by ring
  have bv : |Real.exp (-γ * t) * (Real.exp (γ * t) * (deriv x t + γ * x t))| ≤
      M * Real.exp (-(γ - β) * t) := by
    rw [abs_mul, abs_of_pos hpos, hE]
    calc Real.exp (-γ * t) * |Real.exp (γ * t) * (deriv x t + γ * x t)|
        ≤ Real.exp (-γ * t) * (M * Real.exp (β * t)) := mul_le_mul_of_nonneg_left b2 hpos.le
      _ = M * (Real.exp (-γ * t) * Real.exp (β * t)) := by ring
  have hEp := Real.exp_pos (-(γ - β) * t)
  constructor
  · nlinarith [mul_nonneg hγ.le (mul_nonneg hM hEp.le)]
  · rw [hd]
    calc |Real.exp (-γ * t) * (Real.exp (γ * t) * (deriv x t + γ * x t)) - γ * x t|
        ≤ |Real.exp (-γ * t) * (Real.exp (γ * t) * (deriv x t + γ * x t))| + |γ * x t| :=
          abs_sub _ _
      _ ≤ M * Real.exp (-(γ - β) * t) + γ * (M * Real.exp (-(γ - β) * t)) := by
          rw [abs_mul γ (x t), abs_of_pos hγ]
          exact add_le_add bv (mul_le_mul_of_nonneg_left bx hγ.le)
      _ = (1 + γ) * M * Real.exp (-(γ - β) * t) := by ring

theorem t_le_exp {a : ℝ} (ha : 0 < a) (t : ℝ) : t ≤ Real.exp (a * t) / a := by
  rw [le_div_iff₀ ha]
  have := Real.add_one_le_exp (a * t)
  nlinarith

/-- **Exponential decay of every free solution, in all three regimes.** For `ω₀ > 0`, `γ > 0` and
every free solution `x`, there are `M` and `α > 0` with `|x(t)| ≤ M e^{-αt}` and
`|x'(t)| ≤ M e^{-αt}` for all `t ≥ 0`. -/
theorem hom_decay {ω0 γ : ℝ} (hω0 : 0 < ω0) (hγ : 0 < γ) {x : ℝ → ℝ} (hx : IsHomSol ω0 γ x) :
    ∃ M α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t → |x t| ≤ M * Real.exp (-α * t) ∧
      |deriv x t| ≤ M * Real.exp (-α * t) := by
  suffices H : ∃ M β : ℝ, β < γ ∧ ∀ t, 0 ≤ t → |Real.exp (γ * t) * x t| ≤ M * Real.exp (β * t) ∧
      |Real.exp (γ * t) * (deriv x t + γ * x t)| ≤ M * Real.exp (β * t) by
    obtain ⟨M, β, hβ, hb⟩ := H
    refine ⟨(1 + γ) * M, γ - β, by linarith, fun t ht => ?_⟩
    have := decay_of_bounds hγ hb t ht
    simpa using this
  rcases lt_trichotomy γ ω0 with h | h | h
  · -- underdamped
    have hpos : 0 < ω0 ^ 2 - γ ^ 2 := by nlinarith
    have hO : 0 < Omg ω0 γ := Real.sqrt_pos.2 hpos
    refine ⟨|(x 0)| + |(deriv x 0 + γ * x 0)| / Omg ω0 γ + |(deriv x 0 + γ * x 0)| + Omg ω0 γ * |(x 0)|, 0, hγ, fun t _ => ?_⟩
    obtain ⟨f1, f2⟩ := underdamped_form hγ h hx t
    have hu : Real.exp (γ * t) * x t = (x 0) * Real.cos (Omg ω0 γ * t) +
        (deriv x 0 + γ * x 0) / Omg ω0 γ * Real.sin (Omg ω0 γ * t) := by
      rw [f1, ← mul_assoc, ← Real.exp_add]; simp
    simp only [zero_mul, Real.exp_zero, mul_one]
    have c1 := Real.abs_cos_le_one (Omg ω0 γ * t)
    have s1 := Real.abs_sin_le_one (Omg ω0 γ * t)
    have hq : 0 ≤ |(deriv x 0 + γ * x 0)| / Omg ω0 γ := by positivity
    constructor
    · rw [hu]
      calc |(x 0) * Real.cos (Omg ω0 γ * t) + (deriv x 0 + γ * x 0) / Omg ω0 γ * Real.sin (Omg ω0 γ * t)|
          ≤ |(x 0)| * 1 + |(deriv x 0 + γ * x 0)| / Omg ω0 γ * 1 := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_left c1 (abs_nonneg _)
            · rw [abs_mul, abs_div, abs_of_pos hO]; exact mul_le_mul_of_nonneg_left s1 hq
        _ ≤ _ := by nlinarith [abs_nonneg (deriv x 0 + γ * x 0), abs_nonneg (x 0), mul_nonneg hO.le (abs_nonneg (x 0))]
    · rw [f2]
      calc |(deriv x 0 + γ * x 0) * Real.cos (Omg ω0 γ * t) - Omg ω0 γ * (x 0) * Real.sin (Omg ω0 γ * t)|
          ≤ |(deriv x 0 + γ * x 0)| * 1 + Omg ω0 γ * |(x 0)| * 1 := by
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_left c1 (abs_nonneg _)
            · rw [abs_mul, abs_mul, abs_of_pos hO]
              exact mul_le_mul_of_nonneg_left s1 (by positivity)
        _ ≤ _ := by nlinarith [abs_nonneg (deriv x 0 + γ * x 0), abs_nonneg (x 0), hq]
  · -- critical
    refine ⟨|(x 0)| + |(deriv x 0 + γ * x 0)| * (2 / γ) + |(deriv x 0 + γ * x 0)|, γ / 2, by linarith, fun t ht => ?_⟩
    obtain ⟨f1, f2⟩ := critical_form h hx t
    have hu : Real.exp (γ * t) * x t = (x 0) + (deriv x 0 + γ * x 0) * t := by
      rw [f1, ← mul_assoc, ← Real.exp_add]; simp
    have hE : 1 ≤ Real.exp (γ / 2 * t) := Real.one_le_exp (by positivity)
    have htb := t_le_exp (a := γ / 2) (by linarith) t
    constructor
    · rw [hu]
      calc |(x 0) + (deriv x 0 + γ * x 0) * t| ≤ |(x 0)| + |(deriv x 0 + γ * x 0)| * t := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg ht]
        _ ≤ |(x 0)| * Real.exp (γ / 2 * t) + |(deriv x 0 + γ * x 0)| * (Real.exp (γ / 2 * t) / (γ / 2)) := by
            gcongr
            nlinarith [abs_nonneg (x 0)]
        _ ≤ _ := by
            rw [show Real.exp (γ / 2 * t) / (γ / 2) = 2 / γ * Real.exp (γ / 2 * t) by
              field_simp]
            nlinarith [abs_nonneg (x 0), abs_nonneg (deriv x 0 + γ * x 0), Real.exp_pos (γ / 2 * t)]
    · rw [f2]
      have : 0 ≤ |(x 0)| + |(deriv x 0 + γ * x 0)| * (2 / γ) := by positivity
      nlinarith [abs_nonneg (deriv x 0 + γ * x 0), Real.exp_pos (γ / 2 * t)]
  · -- overdamped
    have hpos : 0 < γ ^ 2 - ω0 ^ 2 := by nlinarith
    have hK : 0 < kap ω0 γ := Real.sqrt_pos.2 hpos
    have hK2 : kap ω0 γ ^ 2 = γ ^ 2 - ω0 ^ 2 := Real.sq_sqrt hpos.le
    have hKg : kap ω0 γ < γ := by nlinarith
    refine ⟨|(x 0)| + |(deriv x 0 + γ * x 0)| / kap ω0 γ + |(deriv x 0 + γ * x 0)| + kap ω0 γ * |(x 0)|, kap ω0 γ, hKg, fun t ht => ?_⟩
    obtain ⟨f1, -, f3⟩ := overdamped_form hω0 h hx t
    have hu : Real.exp (γ * t) * x t = (x 0) * Real.cosh (kap ω0 γ * t) +
        (deriv x 0 + γ * x 0) / kap ω0 γ * Real.sinh (kap ω0 γ * t) := by
      rw [f1, ← mul_assoc, ← Real.exp_add]; simp
    have hc : Real.cosh (kap ω0 γ * t) ≤ Real.exp (kap ω0 γ * t) := by
      rw [Real.cosh_eq]
      have : Real.exp (-(kap ω0 γ * t)) ≤ Real.exp (kap ω0 γ * t) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
    have hs : |Real.sinh (kap ω0 γ * t)| ≤ Real.exp (kap ω0 γ * t) := by
      rw [Real.sinh_eq, abs_le]
      have h1 : Real.exp (-(kap ω0 γ * t)) ≤ Real.exp (kap ω0 γ * t) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h2 := Real.exp_pos (-(kap ω0 γ * t))
      have h3 := Real.exp_pos (kap ω0 γ * t)
      constructor <;> linarith
    have hc0 : 0 ≤ Real.cosh (kap ω0 γ * t) := (Real.cosh_pos _).le
    have hEp := Real.exp_pos (kap ω0 γ * t)
    have hq : 0 ≤ |(deriv x 0 + γ * x 0)| / kap ω0 γ := by positivity
    constructor
    · rw [hu]
      calc |(x 0) * Real.cosh (kap ω0 γ * t) + (deriv x 0 + γ * x 0) / kap ω0 γ * Real.sinh (kap ω0 γ * t)|
          ≤ |(x 0)| * Real.exp (kap ω0 γ * t) + |(deriv x 0 + γ * x 0)| / kap ω0 γ * Real.exp (kap ω0 γ * t) := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
            · rw [abs_mul, abs_div, abs_of_pos hK]; exact mul_le_mul_of_nonneg_left hs hq
        _ ≤ _ := by nlinarith [abs_nonneg (deriv x 0 + γ * x 0), abs_nonneg (x 0), mul_nonneg hK.le (abs_nonneg (x 0))]
    · rw [f3]
      calc |(deriv x 0 + γ * x 0) * Real.cosh (kap ω0 γ * t) + kap ω0 γ * (x 0) * Real.sinh (kap ω0 γ * t)|
          ≤ |(deriv x 0 + γ * x 0)| * Real.exp (kap ω0 γ * t) + kap ω0 γ * |(x 0)| * Real.exp (kap ω0 γ * t) := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
            · rw [abs_mul, abs_mul, abs_of_pos hK]
              exact mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ _ := by nlinarith [abs_nonneg (deriv x 0 + γ * x 0), abs_nonneg (x 0), hq]

/-- **Every solution approaches the steady state.** For `ω₀ > 0`, `γ > 0`, `ω > 0` and every
solution `x` of the driven equation, `x_h = x - x_p` and `x_h'` are bounded by `M e^{-αt}`
(`α > 0`) for `t ≥ 0`, and both tend to `0` as `t → +∞`. -/
theorem transient_decay {ω0 γ f0 ω : ℝ} (hω0 : 0 < ω0) (hγ : 0 < γ) (hω : 0 < ω) {x : ℝ → ℝ}
    (hx : IsDrivenSol ω0 γ f0 ω x) :
    (∃ M α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t → |x t - xp ω0 γ f0 ω t| ≤ M * Real.exp (-α * t) ∧
      |deriv x t - deriv (xp ω0 γ f0 ω) t| ≤ M * Real.exp (-α * t)) ∧
    Tendsto (fun t => x t - xp ω0 γ f0 ω t) atTop (𝓝 0) ∧
    Tendsto (fun t => deriv x t - deriv (xp ω0 γ f0 ω) t) atTop (𝓝 0) := by
  have hh := sub_xp_hom hγ hω hx
  have e1 := deriv_sub_fun hx.1 (xp_solves (ω0 := ω0) (f0 := f0) hγ hω).1
  obtain ⟨M, α, hα, hb⟩ := hom_decay hω0 hγ hh
  rw [e1] at hb
  refine ⟨⟨M, α, hα, hb⟩, ?_, ?_⟩
  · refine squeeze_zero_norm' ?_ (tendsto_exp_decay M hα)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hb t ht).1
  · refine squeeze_zero_norm' ?_ (tendsto_exp_decay M hα)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hb t ht).2

/-- **The regime families are solutions.** For `ω₀ > 0`, `γ > 0`, `ω > 0` and every `a, b`, the
steady state plus
`e^{-γt}(a cos Ω t + b sin Ω t)` (if `γ < ω₀`), `e^{-γt}(a + b t)` (if `γ = ω₀`), or
`e^{-γt}(a cosh κ t + b sinh κ t)` (if `ω₀ < γ`) solves the driven equation. -/
theorem regime_families_solve {ω0 γ f0 ω : ℝ} (hω0 : 0 < ω0) (hγ : 0 < γ) (hω : 0 < ω) (a b : ℝ) :
    (γ < ω0 → IsDrivenSol ω0 γ f0 ω (fun t => Real.exp (-γ * t) *
      (a * Real.cos (Omg ω0 γ * t) + b * Real.sin (Omg ω0 γ * t)) + xp ω0 γ f0 ω t)) ∧
    (γ = ω0 → IsDrivenSol ω0 γ f0 ω (fun t => Real.exp (-γ * t) * (a + b * t) + xp ω0 γ f0 ω t)) ∧
    (ω0 < γ → IsDrivenSol ω0 γ f0 ω (fun t => Real.exp (-γ * t) *
      (a * Real.cosh (kap ω0 γ * t) + b * Real.sinh (kap ω0 γ * t)) + xp ω0 γ f0 ω t)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hpos : 0 ≤ ω0 ^ 2 - γ ^ 2 := by nlinarith
    have hO2 : Omg ω0 γ ^ 2 = ω0 ^ 2 - γ ^ 2 := Real.sq_sqrt hpos
    have := hom_of_reduced (ω0 := ω0) (γ := γ) (fun t => trig_hasDerivAt a b (Omg ω0 γ) t)
      (fun t => by
        have := trig_hasDerivAt' a b (Omg ω0 γ) t
        rw [hO2] at this; convert this using 1; ring)
    exact add_xp_driven hγ hω this.1
  · have := hom_of_reduced (ω0 := ω0) (γ := γ) (u := fun t => a + b * t) (v := fun _ => b)
      (fun t => by
        have := ((hasDerivAt_id t).const_mul b).const_add a
        convert this using 1; simp)
      (fun t => by
        rw [show γ ^ 2 - ω0 ^ 2 = 0 by rw [h]; ring, zero_mul]; exact hasDerivAt_const t b)
    exact add_xp_driven hγ hω this.1
  · have hpos : 0 ≤ γ ^ 2 - ω0 ^ 2 := by nlinarith
    have hK2 : kap ω0 γ ^ 2 = γ ^ 2 - ω0 ^ 2 := Real.sq_sqrt hpos
    have := hom_of_reduced (ω0 := ω0) (γ := γ)
      (u := fun t => a * Real.cosh (kap ω0 γ * t) + b * Real.sinh (kap ω0 γ * t))
      (v := fun t => a * kap ω0 γ * Real.sinh (kap ω0 γ * t) + b * kap ω0 γ * Real.cosh (kap ω0 γ * t))
      (fun t => by
        have := ((hasDerivAt_cosh_mul (kap ω0 γ) t).const_mul a).add
          ((hasDerivAt_sinh_mul (kap ω0 γ) t).const_mul b)
        convert this using 1; ring)
      (fun t => by
        have := ((hasDerivAt_sinh_mul (kap ω0 γ) t).const_mul (a * kap ω0 γ)).add
          ((hasDerivAt_cosh_mul (kap ω0 γ) t).const_mul (b * kap ω0 γ))
        rw [← hK2]; convert this using 1; ring)
    exact add_xp_driven hγ hω this.1

end Regimes

section Resonance

/-- The amplitude-resonance frequency `ω_r = √(ω₀² - 2γ²)`. -/
noncomputable def omr (ω0 γ : ℝ) : ℝ := Real.sqrt (ω0 ^ 2 - 2 * γ ^ 2)

theorem Amp_lt_of_Dn_lt {ω0 γ f0 ω ω' : ℝ} (hf : 0 < f0) (hD : 0 < Dn ω0 γ ω)
    (h : Dn ω0 γ ω < Dn ω0 γ ω') : Amp ω0 γ f0 ω' < Amp ω0 γ f0 ω := by
  unfold Amp
  exact div_lt_div_of_pos_left hf (Real.sqrt_pos.2 hD) (Real.sqrt_lt_sqrt hD.le h)

/-- **Amplitude resonance peak.** For `γ > 0`, `f₀ > 0` and `ω₀² > 2γ²`: `ω_r = √(ω₀² - 2γ²) > 0`,
`A(ω) < A(ω_r)` for every `ω > 0` with `ω ≠ ω_r` (a strict, unique global maximum on `(0, ∞)`),
and `A(ω_r) = f₀ / (2γ √(ω₀² - γ²))`. -/
theorem amp_resonance {ω0 γ f0 : ℝ} (hγ : 0 < γ) (hf : 0 < f0) (h : 2 * γ ^ 2 < ω0 ^ 2) :
    0 < omr ω0 γ ∧ (∀ ω, 0 < ω → ω ≠ omr ω0 γ → Amp ω0 γ f0 ω < Amp ω0 γ f0 (omr ω0 γ)) ∧
    Amp ω0 γ f0 (omr ω0 γ) = f0 / (2 * γ * Real.sqrt (ω0 ^ 2 - γ ^ 2)) := by
  have hpos : 0 < ω0 ^ 2 - 2 * γ ^ 2 := by linarith
  have hr : 0 < omr ω0 γ := Real.sqrt_pos.2 hpos
  have hr2 : omr ω0 γ ^ 2 = ω0 ^ 2 - 2 * γ ^ 2 := Real.sq_sqrt hpos.le
  have hDr : Dn ω0 γ (omr ω0 γ) = 4 * γ ^ 2 * (ω0 ^ 2 - γ ^ 2) := by
    rw [Dn_eq, hr2]; ring
  have hDr0 : 0 < Dn ω0 γ (omr ω0 γ) := by
    have hg2 : 0 < γ ^ 2 := by positivity
    have : 0 < ω0 ^ 2 - γ ^ 2 := by linarith
    rw [hDr]; positivity
  refine ⟨hr, fun ω hω hne => ?_, ?_⟩
  · apply Amp_lt_of_Dn_lt hf hDr0
    rw [hDr, Dn_eq]
    have : ω ^ 2 ≠ ω0 ^ 2 - 2 * γ ^ 2 := by
      rw [← hr2]; intro h'
      exact hne (by nlinarith [sq_nonneg (ω - omr ω0 γ), sq_nonneg (ω + omr ω0 γ)])
    have : 0 < (ω ^ 2 - (ω0 ^ 2 - 2 * γ ^ 2)) ^ 2 := by
      have := sub_ne_zero.2 this; positivity
    linarith
  · unfold Amp
    rw [hDr, Real.sqrt_mul (by positivity), Real.sqrt_mul' _ (by nlinarith),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_sq hγ.le]

/-- **No interior amplitude peak when `ω₀² ≤ 2γ²`.** Then `A` is strictly decreasing on `(0, ∞)`
(for `f₀ > 0`, `γ > 0`). -/
theorem amp_no_peak {ω0 γ f0 : ℝ} (hγ : 0 < γ) (hf : 0 < f0) (h : ω0 ^ 2 ≤ 2 * γ ^ 2) :
    StrictAntiOn (Amp ω0 γ f0) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  apply Amp_lt_of_Dn_lt hf (Dn_pos hγ ha)
  rw [Dn_eq, Dn_eq]
  have h1 : 0 < a ^ 2 - (ω0 ^ 2 - 2 * γ ^ 2) := by nlinarith
  have h2 : a ^ 2 - (ω0 ^ 2 - 2 * γ ^ 2) < b ^ 2 - (ω0 ^ 2 - 2 * γ ^ 2) := by nlinarith
  nlinarith

/-- The cycle-averaged power delivered to the steady state by the drive force `m f₀ cos (ω t)`:
`(ω/2π) ∫₀^{2π/ω} m f₀ cos (ω t) x_p'(t) dt`. -/
noncomputable def Pavg (m ω0 γ f0 ω : ℝ) : ℝ :=
  ω / (2 * π) * ∫ t in (0 : ℝ)..2 * π / ω, m * f0 * Real.cos (ω * t) * deriv (xp ω0 γ f0 ω) t

/-- The cycle-averaged power dissipated by the friction force `-m 2γ x_p'`:
`(ω/2π) ∫₀^{2π/ω} m 2γ x_p'(t)² dt`. -/
noncomputable def Pdiss (m ω0 γ f0 ω : ℝ) : ℝ :=
  ω / (2 * π) * ∫ t in (0 : ℝ)..2 * π / ω, m * (2 * γ) * deriv (xp ω0 γ f0 ω) t ^ 2

theorem integral_drive (a b ω : ℝ) (hω : 0 < ω) :
    ∫ t in (0 : ℝ)..2 * π / ω,
      Real.cos (ω * t) * (-(a * ω) * Real.sin (ω * t) + b * ω * Real.cos (ω * t)) = π * b := by
  let G : ℝ → ℝ := fun t =>
    b * (ω * t / 2 + Real.sin (ω * t) * Real.cos (ω * t) / 2) - a * Real.sin (ω * t) ^ 2 / 2
  have hG : ∀ t, HasDerivAt G
      (Real.cos (ω * t) * (-(a * ω) * Real.sin (ω * t) + b * ω * Real.cos (ω * t))) t := by
    intro t
    have hs := hasDerivAt_sin_mul ω t
    have hc := hasDerivAt_cos_mul ω t
    have h1 := ((((hasDerivAt_id t).const_mul ω).div_const 2).add ((hs.mul hc).div_const 2)).const_mul b
    have h2 := ((hs.pow 2).const_mul a).div_const 2
    have := h1.sub h2
    convert this using 1
    simp only [Nat.cast_ofNat]
    have := Real.sin_sq_add_cos_sq (ω * t)
    linear_combination (b * ω / 2) * this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [G]
  rw [show ω * (2 * π / ω) = 2 * π by field_simp]
  simp
  ring

theorem integral_diss (a b ω : ℝ) (hω : 0 < ω) :
    ∫ t in (0 : ℝ)..2 * π / ω,
      (-(a * ω) * Real.sin (ω * t) + b * ω * Real.cos (ω * t)) ^ 2 = π * ω * (a ^ 2 + b ^ 2) := by
  let H : ℝ → ℝ := fun t =>
    a ^ 2 * ω * (ω * t / 2 - Real.sin (ω * t) * Real.cos (ω * t) / 2)
      - a * b * ω * Real.sin (ω * t) ^ 2
      + b ^ 2 * ω * (ω * t / 2 + Real.sin (ω * t) * Real.cos (ω * t) / 2)
  have hH : ∀ t, HasDerivAt H
      ((-(a * ω) * Real.sin (ω * t) + b * ω * Real.cos (ω * t)) ^ 2) t := by
    intro t
    have hs := hasDerivAt_sin_mul ω t
    have hc := hasDerivAt_cos_mul ω t
    have hl := ((hasDerivAt_id t).const_mul ω).div_const 2
    have h1 := (hl.sub ((hs.mul hc).div_const 2)).const_mul (a ^ 2 * ω)
    have h2 := (hs.pow 2).const_mul (a * b * ω)
    have h3 := (hl.add ((hs.mul hc).div_const 2)).const_mul (b ^ 2 * ω)
    have := (h1.sub h2).add h3
    convert this using 1
    simp only [Nat.cast_ofNat]
    have := Real.sin_sq_add_cos_sq (ω * t)
    linear_combination (ω ^ 2 * (a ^ 2 + b ^ 2) / 2) * this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hH t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [H]
  rw [show ω * (2 * π / ω) = 2 * π by field_simp]
  simp
  ring

/-- **Mean absorbed power.** For `γ > 0`, `ω > 0` and every `m`, `ω₀`, `f₀`:
`P_avg(ω) = m γ f₀² ω² / ((ω₀² - ω²)² + 4γ²ω²) = (1/2) m (2γ) ω² A(ω)²`, and the mean power
dissipated by friction equals it. -/
theorem power_formula {m ω0 γ f0 ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω) :
    Pavg m ω0 γ f0 ω = m * γ * f0 ^ 2 * ω ^ 2 / Dn ω0 γ ω ∧
    Pavg m ω0 γ f0 ω = (1 / 2) * m * (2 * γ) * ω ^ 2 * Amp ω0 γ f0 ω ^ 2 ∧
    Pdiss m ω0 γ f0 ω = Pavg m ω0 γ f0 ω := by
  have hD := Dn_pos (ω0 := ω0) hγ hω
  have hpi := Real.pi_pos
  have e1 : Pavg m ω0 γ f0 ω = m * γ * f0 ^ 2 * ω ^ 2 / Dn ω0 γ ω := by
    unfold Pavg
    rw [deriv_xp hγ hω]
    have : (fun t => m * f0 * Real.cos (ω * t) * (-(ca ω0 γ f0 ω * ω) * Real.sin (ω * t) +
        cb ω0 γ f0 ω * ω * Real.cos (ω * t))) = fun t => (m * f0) * (Real.cos (ω * t) *
        (-(ca ω0 γ f0 ω * ω) * Real.sin (ω * t) + cb ω0 γ f0 ω * ω * Real.cos (ω * t))) := by
      funext t; ring
    rw [this, intervalIntegral.integral_const_mul, integral_drive _ _ _ hω]
    unfold cb
    field_simp
  refine ⟨e1, ?_, ?_⟩
  · rw [e1]; unfold Amp
    rw [div_pow, Real.sq_sqrt hD.le]
    field_simp
  · rw [e1]
    unfold Pdiss
    rw [deriv_xp hγ hω, intervalIntegral.integral_const_mul, integral_diss _ _ _ hω]
    unfold ca cb
    field_simp
    unfold Dn
    ring

/-- **Power resonance at `ω₀` for every `γ > 0`.** For `m > 0`, `γ > 0`, `f₀ > 0`, `ω₀ > 0`:
`P_avg(ω₀) = m f₀²/(4γ)` and `P_avg(ω) < P_avg(ω₀)` for every `ω > 0`, `ω ≠ ω₀`. -/
theorem power_peak {m ω0 γ f0 : ℝ} (hm : 0 < m) (hγ : 0 < γ) (hf : 0 < f0) (hω0 : 0 < ω0) :
    Pavg m ω0 γ f0 ω0 = m * f0 ^ 2 / (4 * γ) ∧
    ∀ ω, 0 < ω → ω ≠ ω0 → Pavg m ω0 γ f0 ω < Pavg m ω0 γ f0 ω0 := by
  have h0 : Pavg m ω0 γ f0 ω0 = m * f0 ^ 2 / (4 * γ) := by
    rw [(power_formula hγ hω0).1]; unfold Dn; field_simp; ring
  refine ⟨h0, fun ω hω hne => ?_⟩
  rw [h0, (power_formula hγ hω).1]
  have hD := Dn_pos (ω0 := ω0) hγ hω
  have hsq : ω0 ^ 2 - ω ^ 2 ≠ 0 := by
    intro h'
    apply hne
    nlinarith [sq_nonneg (ω - ω0), sq_nonneg (ω + ω0)]
  have : 0 < (ω0 ^ 2 - ω ^ 2) ^ 2 := by positivity
  rw [div_lt_div_iff₀ hD (by positivity)]
  unfold Dn
  have hmf : 0 < m * f0 ^ 2 := by positivity
  nlinarith [mul_pos hmf this]

/-- The half-power frequencies `ω∓ = √(γ² + ω₀²) ∓ γ`. -/
noncomputable def omMinus (ω0 γ : ℝ) : ℝ := Real.sqrt (γ ^ 2 + ω0 ^ 2) - γ
noncomputable def omPlus (ω0 γ : ℝ) : ℝ := Real.sqrt (γ ^ 2 + ω0 ^ 2) + γ

theorem half_key (ω0 γ ω : ℝ) :
    (ω0 ^ 2 - ω ^ 2) ^ 2 - 4 * γ ^ 2 * ω ^ 2 =
      (ω - omMinus ω0 γ) * (ω + omPlus ω0 γ) * ((ω - omPlus ω0 γ) * (ω + omMinus ω0 γ)) := by
  have hR : Real.sqrt (γ ^ 2 + ω0 ^ 2) ^ 2 = γ ^ 2 + ω0 ^ 2 := Real.sq_sqrt (by positivity)
  unfold omMinus omPlus
  linear_combination ((ω + γ) ^ 2 + (ω - γ) ^ 2 - Real.sqrt (γ ^ 2 + ω0 ^ 2) ^ 2 -
    (γ ^ 2 + ω0 ^ 2)) * hR

/-- **Half-maximum frequencies, full width and quality factor, exact for every `γ > 0`.**
For `m > 0`, `γ > 0`, `f₀ > 0`, `ω₀ > 0`, with `ω∓ = √(γ² + ω₀²) ∓ γ`: `0 < ω₋ < ω₊`,
`ω₋ ω₊ = ω₀²`; for `ω > 0`, `P_avg(ω) = P_avg(ω₀)/2` iff `ω = ω₋` or `ω = ω₊`, and
`P_avg(ω) > P_avg(ω₀)/2` iff `ω₋ < ω < ω₊`; `ω₊ - ω₋ = 2γ`; hence
`Q = ω₀/(ω₊ - ω₋) = ω₀/(2γ)`. -/
theorem half_power {m ω0 γ f0 : ℝ} (hm : 0 < m) (hγ : 0 < γ) (hf : 0 < f0) (hω0 : 0 < ω0) :
    0 < omMinus ω0 γ ∧ omMinus ω0 γ < omPlus ω0 γ ∧ omMinus ω0 γ * omPlus ω0 γ = ω0 ^ 2 ∧
    (∀ ω, 0 < ω → (Pavg m ω0 γ f0 ω = Pavg m ω0 γ f0 ω0 / 2 ↔
      ω = omMinus ω0 γ ∨ ω = omPlus ω0 γ)) ∧
    (∀ ω, 0 < ω → (Pavg m ω0 γ f0 ω0 / 2 < Pavg m ω0 γ f0 ω ↔
      omMinus ω0 γ < ω ∧ ω < omPlus ω0 γ)) ∧
    omPlus ω0 γ - omMinus ω0 γ = 2 * γ ∧
    ω0 / (omPlus ω0 γ - omMinus ω0 γ) = ω0 / (2 * γ) := by
  have hR : Real.sqrt (γ ^ 2 + ω0 ^ 2) ^ 2 = γ ^ 2 + ω0 ^ 2 := Real.sq_sqrt (by positivity)
  have hRg : γ < Real.sqrt (γ ^ 2 + ω0 ^ 2) := by
    rw [Real.lt_sqrt hγ.le]; nlinarith
  have hm0 : 0 < omMinus ω0 γ := by unfold omMinus; linarith
  have hp0 : 0 < omPlus ω0 γ := by unfold omPlus; linarith
  have hlt : omMinus ω0 γ < omPlus ω0 γ := by unfold omMinus omPlus; linarith
  have h0 : Pavg m ω0 γ f0 ω0 = m * f0 ^ 2 / (4 * γ) := (power_peak hm hγ hf hω0).1
  have hP : ∀ ω, 0 < ω → (Pavg m ω0 γ f0 ω - Pavg m ω0 γ f0 ω0 / 2) =
      -(m * f0 ^ 2 / (8 * γ)) * ((ω0 ^ 2 - ω ^ 2) ^ 2 - 4 * γ ^ 2 * ω ^ 2) / Dn ω0 γ ω := by
    intro ω hω
    have hD := Dn_pos (ω0 := ω0) hγ hω
    rw [h0, (power_formula hγ hω).1]
    field_simp
    unfold Dn
    ring
  have hc : 0 < m * f0 ^ 2 / (8 * γ) := by positivity
  refine ⟨hm0, hlt, ?_, fun ω hω => ?_, fun ω hω => ?_, ?_, ?_⟩
  · unfold omMinus omPlus; linear_combination hR
  · have hD := Dn_pos (ω0 := ω0) hγ hω
    rw [← sub_eq_zero, hP ω hω, half_key]
    have a1 : 0 < ω + omPlus ω0 γ := by linarith
    have a2 : 0 < ω + omMinus ω0 γ := by linarith
    constructor
    · intro h
      have : (ω - omMinus ω0 γ) * (ω + omPlus ω0 γ) * ((ω - omPlus ω0 γ) * (ω + omMinus ω0 γ)) = 0 := by
        rcases div_eq_zero_iff.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h (neg_ne_zero.2 hc.ne')
          · exact h
        · exact absurd h hD.ne'
      rcases mul_eq_zero.1 this with h | h
      · rcases mul_eq_zero.1 h with h | h
        · left; linarith
        · linarith
      · rcases mul_eq_zero.1 h with h | h
        · right; linarith
        · linarith
    · rintro (h | h) <;> rw [h] <;> simp
  · have hD := Dn_pos (ω0 := ω0) hγ hω
    rw [← sub_pos, hP ω hω, half_key]
    have a1 : 0 < ω + omPlus ω0 γ := by linarith
    have a2 : 0 < ω + omMinus ω0 γ := by linarith
    rw [div_pos_iff_of_pos_right hD]
    constructor
    · intro h
      have h' : (ω - omMinus ω0 γ) * (ω - omPlus ω0 γ) < 0 := by
        by_contra hc'
        push_neg at hc'
        have : 0 ≤ (ω - omMinus ω0 γ) * (ω + omPlus ω0 γ) * ((ω - omPlus ω0 γ) * (ω + omMinus ω0 γ)) := by
          have := mul_nonneg hc' (mul_pos a1 a2).le
          nlinarith
        nlinarith
      constructor
      · by_contra h1; push_neg at h1; nlinarith
      · by_contra h1; push_neg at h1; nlinarith
    · rintro ⟨h1, h2⟩
      have : (ω - omMinus ω0 γ) * (ω + omPlus ω0 γ) * ((ω - omPlus ω0 γ) * (ω + omMinus ω0 γ)) < 0 := by
        have u1 : 0 < (ω - omMinus ω0 γ) * (ω + omPlus ω0 γ) := mul_pos (by linarith) a1
        have u2 : (ω - omPlus ω0 γ) * (ω + omMinus ω0 γ) < 0 := mul_neg_of_neg_of_pos (by linarith) a2
        exact mul_neg_of_pos_of_neg u1 u2
      nlinarith
  · unfold omMinus omPlus; ring
  · unfold omMinus omPlus; ring_nf

/-- **Stored energy at resonance and `Q` as an energy ratio.** For `γ > 0`, `ω₀ > 0`, driving at
`ω = ω₀`, the steady-state energy `(1/2) m x_p'² + (1/2) m ω₀² x_p²` is constant and equals
`(1/2) m ω₀² A(ω₀)²`; and for `m > 0`, `f₀ ≠ 0`,
`ω₀ · (stored energy) / P_avg(ω₀) = ω₀/(2γ) = Q`. -/
theorem stored_energy_Q {m ω0 γ f0 : ℝ} (hγ : 0 < γ) (hω0 : 0 < ω0) :
    (∀ t, (1 / 2) * m * deriv (xp ω0 γ f0 ω0) t ^ 2 + (1 / 2) * m * ω0 ^ 2 * xp ω0 γ f0 ω0 t ^ 2
      = (1 / 2) * m * ω0 ^ 2 * Amp ω0 γ f0 ω0 ^ 2) ∧
    (0 < m → f0 ≠ 0 →
      ω0 * ((1 / 2) * m * ω0 ^ 2 * Amp ω0 γ f0 ω0 ^ 2) / Pavg m ω0 γ f0 ω0 = ω0 / (2 * γ)) := by
  have hD : Dn ω0 γ ω0 = 4 * γ ^ 2 * ω0 ^ 2 := by unfold Dn; ring
  have hA2 : Amp ω0 γ f0 ω0 ^ 2 = f0 ^ 2 / (4 * γ ^ 2 * ω0 ^ 2) := by
    unfold Amp; rw [div_pow, Real.sq_sqrt (by rw [hD]; positivity), hD]
  constructor
  · intro t
    rw [deriv_xp hγ hω0, xp_expand hγ hω0, hA2]
    unfold ca cb
    rw [hD]
    simp only [sub_self, mul_zero, zero_div, zero_mul, neg_zero, zero_add]
    have := Real.sin_sq_add_cos_sq (ω0 * t)
    field_simp
    linear_combination (4 * m * f0 ^ 2) * this
  · intro hm hf
    rw [(power_formula hγ hω0).1, hA2, hD]
    field_simp

end Resonance

/-- **S-0112 flagship: damped driven oscillator, resonance and quality factor.**
For the equation `x'' + 2γ x' + ω₀² x = f₀ cos (ω t)`, with `D(ω) = (ω₀² - ω²)² + 4γ²ω²`,
`A(ω) = f₀/√D(ω)`, `δ = arccos ((ω₀² - ω²)/√D)`, each item with its own hypotheses:
(1) for `γ > 0`, `ω > 0`: `cos δ = (ω₀² - ω²)/√D`, `sin δ = 2γω/√D`; (2) for `γ > 0`, `ω > 0`:
`x_p = A cos (ω t - δ)` solves the equation; (3) for `γ > 0`, `ω > 0` and every solution `x`,
`x - x_p` solves the free equation; (4) for `ω₀ > 0`, `γ > 0`: underdamped (`γ < ω₀`), critical
(`γ = ω₀`) and overdamped (`ω₀ < γ`) closed forms of every free solution; (5) for `ω₀ > 0`, `γ > 0`,
`ω > 0` and every solution `x`: `x - x_p` and `x' - x_p'` are bounded by `M e^{-αt}` (`α > 0`) for
`t ≥ 0` and tend to `0`; (6) for `ω₀ > 0`, `γ > 0`, `ω > 0`: the regime families plus `x_p` are
solutions; (7) for `γ > 0`, `f₀ > 0`, `ω₀² > 2γ²`: `A` has its strict unique maximum on `(0, ∞)` at
`ω_r = √(ω₀² - 2γ²)` with `A(ω_r) = f₀/(2γ √(ω₀² - γ²))`; (8) for `γ > 0`, `f₀ > 0`,
`ω₀² ≤ 2γ²`: `A` is strictly decreasing on `(0, ∞)`; (9) for `γ > 0`, `ω > 0`:
`P_avg = m γ f₀² ω²/D = (1/2) m (2γ) ω² A²`, equal to the dissipated power; (10) for `m > 0`,
`γ > 0`, `f₀ > 0`, `ω₀ > 0`: `P_avg(ω₀) = m f₀²/(4γ)` is the strict unique maximum on `(0, ∞)`;
(11) same hypotheses: the half-power frequencies are exactly `ω∓ = √(γ² + ω₀²) ∓ γ`, with
`0 < ω₋ < ω₊`, `ω₋ ω₊ = ω₀²`, `P_avg > P_avg(ω₀)/2` exactly on `(ω₋, ω₊)`, width `2γ` and
`ω₀/(ω₊ - ω₋) = ω₀/(2γ)`; (12) for `γ > 0`, `ω₀ > 0`, driving at `ω₀`: the stored energy is
`(1/2) m ω₀² A(ω₀)²` at every time, and for `m > 0`, `f₀ ≠ 0`,
`ω₀ (stored energy)/P_avg(ω₀) = ω₀/(2γ)`. -/
theorem S0112_damped_driven_oscillator_resonance_q_complete :
    (∀ ω0 γ ω : ℝ, 0 < γ → 0 < ω →
      Real.cos (delta ω0 γ ω) = (ω0 ^ 2 - ω ^ 2) / Real.sqrt (Dn ω0 γ ω) ∧
      Real.sin (delta ω0 γ ω) = 2 * γ * ω / Real.sqrt (Dn ω0 γ ω)) ∧
    (∀ ω0 γ f0 ω : ℝ, 0 < γ → 0 < ω → IsDrivenSol ω0 γ f0 ω (xp ω0 γ f0 ω)) ∧
    (∀ ω0 γ f0 ω : ℝ, 0 < γ → 0 < ω → ∀ x : ℝ → ℝ, IsDrivenSol ω0 γ f0 ω x →
      IsHomSol ω0 γ (fun t => x t - xp ω0 γ f0 ω t)) ∧
    (∀ ω0 γ : ℝ, 0 < ω0 → 0 < γ → ∀ x : ℝ → ℝ, IsHomSol ω0 γ x → ∀ t,
      (γ < ω0 → x t = Real.exp (-γ * t) * (x 0 * Real.cos (Omg ω0 γ * t) +
        (deriv x 0 + γ * x 0) / Omg ω0 γ * Real.sin (Omg ω0 γ * t))) ∧
      (γ = ω0 → x t = Real.exp (-γ * t) * (x 0 + (deriv x 0 + γ * x 0) * t)) ∧
      (ω0 < γ → x t = (x 0 + (deriv x 0 + γ * x 0) / kap ω0 γ) / 2 * Real.exp ((-γ + kap ω0 γ) * t) +
        (x 0 - (deriv x 0 + γ * x 0) / kap ω0 γ) / 2 * Real.exp ((-γ - kap ω0 γ) * t))) ∧
    (∀ ω0 γ f0 ω : ℝ, 0 < ω0 → 0 < γ → 0 < ω → ∀ x : ℝ → ℝ, IsDrivenSol ω0 γ f0 ω x →
      (∃ M α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t → |x t - xp ω0 γ f0 ω t| ≤ M * Real.exp (-α * t) ∧
        |deriv x t - deriv (xp ω0 γ f0 ω) t| ≤ M * Real.exp (-α * t)) ∧
      Tendsto (fun t => x t - xp ω0 γ f0 ω t) atTop (𝓝 0) ∧
      Tendsto (fun t => deriv x t - deriv (xp ω0 γ f0 ω) t) atTop (𝓝 0)) ∧
    (∀ ω0 γ f0 ω : ℝ, 0 < ω0 → 0 < γ → 0 < ω → ∀ a b : ℝ,
      (γ < ω0 → IsDrivenSol ω0 γ f0 ω (fun t => Real.exp (-γ * t) *
        (a * Real.cos (Omg ω0 γ * t) + b * Real.sin (Omg ω0 γ * t)) + xp ω0 γ f0 ω t)) ∧
      (γ = ω0 → IsDrivenSol ω0 γ f0 ω (fun t => Real.exp (-γ * t) * (a + b * t) + xp ω0 γ f0 ω t)) ∧
      (ω0 < γ → IsDrivenSol ω0 γ f0 ω (fun t => Real.exp (-γ * t) *
        (a * Real.cosh (kap ω0 γ * t) + b * Real.sinh (kap ω0 γ * t)) + xp ω0 γ f0 ω t))) ∧
    (∀ ω0 γ f0 : ℝ, 0 < γ → 0 < f0 → 2 * γ ^ 2 < ω0 ^ 2 →
      0 < omr ω0 γ ∧ (∀ ω, 0 < ω → ω ≠ omr ω0 γ → Amp ω0 γ f0 ω < Amp ω0 γ f0 (omr ω0 γ)) ∧
      Amp ω0 γ f0 (omr ω0 γ) = f0 / (2 * γ * Real.sqrt (ω0 ^ 2 - γ ^ 2))) ∧
    (∀ ω0 γ f0 : ℝ, 0 < γ → 0 < f0 → ω0 ^ 2 ≤ 2 * γ ^ 2 →
      StrictAntiOn (Amp ω0 γ f0) (Set.Ioi 0)) ∧
    (∀ m ω0 γ f0 ω : ℝ, 0 < γ → 0 < ω →
      Pavg m ω0 γ f0 ω = m * γ * f0 ^ 2 * ω ^ 2 / Dn ω0 γ ω ∧
      Pavg m ω0 γ f0 ω = (1 / 2) * m * (2 * γ) * ω ^ 2 * Amp ω0 γ f0 ω ^ 2 ∧
      Pdiss m ω0 γ f0 ω = Pavg m ω0 γ f0 ω) ∧
    (∀ m ω0 γ f0 : ℝ, 0 < m → 0 < γ → 0 < f0 → 0 < ω0 →
      Pavg m ω0 γ f0 ω0 = m * f0 ^ 2 / (4 * γ) ∧
      ∀ ω, 0 < ω → ω ≠ ω0 → Pavg m ω0 γ f0 ω < Pavg m ω0 γ f0 ω0) ∧
    (∀ m ω0 γ f0 : ℝ, 0 < m → 0 < γ → 0 < f0 → 0 < ω0 →
      0 < omMinus ω0 γ ∧ omMinus ω0 γ < omPlus ω0 γ ∧ omMinus ω0 γ * omPlus ω0 γ = ω0 ^ 2 ∧
      (∀ ω, 0 < ω → (Pavg m ω0 γ f0 ω = Pavg m ω0 γ f0 ω0 / 2 ↔
        ω = omMinus ω0 γ ∨ ω = omPlus ω0 γ)) ∧
      (∀ ω, 0 < ω → (Pavg m ω0 γ f0 ω0 / 2 < Pavg m ω0 γ f0 ω ↔
        omMinus ω0 γ < ω ∧ ω < omPlus ω0 γ)) ∧
      omPlus ω0 γ - omMinus ω0 γ = 2 * γ ∧
      ω0 / (omPlus ω0 γ - omMinus ω0 γ) = ω0 / (2 * γ)) ∧
    (∀ m ω0 γ f0 : ℝ, 0 < γ → 0 < ω0 →
      (∀ t, (1 / 2) * m * deriv (xp ω0 γ f0 ω0) t ^ 2 + (1 / 2) * m * ω0 ^ 2 * xp ω0 γ f0 ω0 t ^ 2
        = (1 / 2) * m * ω0 ^ 2 * Amp ω0 γ f0 ω0 ^ 2) ∧
      (0 < m → f0 ≠ 0 →
        ω0 * ((1 / 2) * m * ω0 ^ 2 * Amp ω0 γ f0 ω0 ^ 2) / Pavg m ω0 γ f0 ω0 = ω0 / (2 * γ))) :=
  ⟨fun _ _ _ hγ hω => cos_sin_delta hγ hω,
   fun _ _ _ _ hγ hω => xp_solves hγ hω,
   fun _ _ _ _ hγ hω _ hx => sub_xp_hom hγ hω hx,
   fun _ _ hω0 hγ _ hx t => ⟨fun h => (underdamped_form hγ h hx t).1,
     fun h => (critical_form h hx t).1, fun h => (overdamped_form hω0 h hx t).2.1⟩,
   fun _ _ _ _ hω0 hγ hω _ hx => transient_decay hω0 hγ hω hx,
   fun _ _ _ _ hω0 hγ hω a b => regime_families_solve hω0 hγ hω a b,
   fun _ _ _ hγ hf h => amp_resonance hγ hf h,
   fun _ _ _ hγ hf h => amp_no_peak hγ hf h,
   fun _ _ _ _ _ hγ hω => power_formula hγ hω,
   fun _ _ _ _ hm hγ hf hω0 => power_peak hm hγ hf hω0,
   fun _ _ _ _ hm hγ hf hω0 => half_power hm hγ hf hω0,
   fun _ _ _ _ hγ hω0 => stored_energy_Q hγ hω0⟩

end W22S0112

/-! # S-0108: Poisson brackets, canonical transformations, symplectic structure of phase space -/

namespace W22S0108

open Matrix

variable {l : Type*} [Fintype l] [DecidableEq l]

section Basics

/-- The canonical symplectic matrix `J = [[0, I], [-I, 0]]` on phase space `ℝ^{2n}`, whose
coordinates `(q, p)` are indexed by `l ⊕ l` (`Sum.inl i` is `q_i`, `Sum.inr i` is `p_i`; `l = Fin n`
gives `ℝ^{2n}`). -/
def Jc (l : Type*) [DecidableEq l] : Matrix (l ⊕ l) (l ⊕ l) ℝ := Matrix.fromBlocks 0 1 (-1) 0

/-- `J` is the negative of Mathlib's `Matrix.J l ℝ = [[0, -I], [I, 0]]`. -/
theorem Jc_eq_neg_J : Jc l = -Matrix.J l ℝ := by
  unfold Jc Matrix.J
  rw [Matrix.fromBlocks_neg]; simp

/-- `Jᵀ = -J`. -/
theorem Jc_transpose : (Jc l)ᵀ = -Jc l := by
  rw [Jc_eq_neg_J, transpose_neg, Matrix.J_transpose]

/-- `J² = -I`. -/
theorem Jc_mul_Jc : Jc l * Jc l = -1 := by
  rw [Jc_eq_neg_J, neg_mul_neg, Matrix.J_squared]

theorem Jc_apply_swap (a b : l ⊕ l) : Jc l a b = -Jc l b a := by
  have := congrFun (congrFun (Jc_transpose (l := l)) b) a
  simpa using this

theorem Jc_mulVec_inl (v : l ⊕ l → ℝ) (i : l) : (Jc l *ᵥ v) (Sum.inl i) = v (Sum.inr i) := by
  simp [Jc, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

theorem Jc_mulVec_inr (v : l ⊕ l → ℝ) (i : l) : (Jc l *ᵥ v) (Sum.inr i) = -v (Sum.inl i) := by
  simp [Jc, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- `u · (J w) = -((J u) · w)`. -/
theorem dot_Jc (u w : l ⊕ l → ℝ) : u ⬝ᵥ (Jc l *ᵥ w) = -((Jc l *ᵥ u) ⬝ᵥ w) := by
  have h : u ᵥ* Jc l = -(Jc l *ᵥ u) := by
    rw [← mulVec_transpose, Jc_transpose, neg_mulVec]
  rw [dotProduct_mulVec, h, neg_dotProduct]

omit [DecidableEq l] in
/-- For a symmetric matrix `S`, `u · (S v) = v · (S u)`. -/
theorem sym_dot {S : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hS : Sᵀ = S) (u v : l ⊕ l → ℝ) :
    u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
  rw [dotProduct_mulVec, ← hS, vecMul_transpose, hS, dotProduct_comm]

/-- Partial derivative `∂f/∂z_a (z)`: the derivative of `f` at `z` applied to the basis vector
`e_a` (Mathlib's `fderiv`, which is `0` where `f` is not differentiable). -/
noncomputable def pd (f : (l ⊕ l → ℝ) → ℝ) (a : l ⊕ l) (z : l ⊕ l → ℝ) : ℝ :=
  fderiv ℝ f z (Pi.single a 1)

/-- The gradient `∇f(z) = (∂f/∂z_a (z))_a`. -/
noncomputable def grad (f : (l ⊕ l → ℝ) → ℝ) (z : l ⊕ l → ℝ) : l ⊕ l → ℝ := fun a => pd f a z

/-- The **Poisson bracket** `{f, g}(z) = ⟨∇f(z), J ∇g(z)⟩`. -/
noncomputable def pb (f g : (l ⊕ l → ℝ) → ℝ) (z : l ⊕ l → ℝ) : ℝ :=
  grad f z ⬝ᵥ (Jc l *ᵥ grad g z)

/-- Coordinate form: `{f, g} = Σ_i (∂f/∂q_i ∂g/∂p_i - ∂f/∂p_i ∂g/∂q_i)`. -/
theorem pb_coord (f g : (l ⊕ l → ℝ) → ℝ) (z : l ⊕ l → ℝ) :
    pb f g z = ∑ i, (pd f (Sum.inl i) z * pd g (Sum.inr i) z -
      pd f (Sum.inr i) z * pd g (Sum.inl i) z) := by
  unfold pb
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [Jc_mulVec_inl, Jc_mulVec_inr, grad, ← Finset.sum_add_distrib]
  congr 1; funext i; ring

/-- A continuous linear functional on phase space is `L v = Σ_a v_a L(e_a)`. -/
theorem clm_eq_sum (L : (l ⊕ l → ℝ) →L[ℝ] ℝ) (v : l ⊕ l → ℝ) :
    L v = ∑ a, v a * L (Pi.single a 1) := by
  have hv : v = ∑ a, v a • (Pi.single a (1 : ℝ) : l ⊕ l → ℝ) := by
    ext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

/-- `Df(z) v = ∇f(z) · v`. -/
theorem fderiv_eq_dot (f : (l ⊕ l → ℝ) → ℝ) (z v : l ⊕ l → ℝ) :
    fderiv ℝ f z v = grad f z ⬝ᵥ v := by
  rw [clm_eq_sum, dotProduct]
  congr 1; funext a; simp [grad, pd, mul_comm]

theorem pd_add {f g : (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (a : l ⊕ l) :
    pd (fun w => f w + g w) a z = pd f a z + pd g a z := by
  unfold pd; rw [fderiv_fun_add hf hg]; rfl

theorem pd_const_mul {f : (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ} (hf : DifferentiableAt ℝ f z) (c : ℝ)
    (a : l ⊕ l) : pd (fun w => c * f w) a z = c * pd f a z := by
  unfold pd; rw [fderiv_const_mul hf]; rfl

theorem pd_mul {f g : (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (a : l ⊕ l) :
    pd (fun w => f w * g w) a z = pd f a z * g z + f z * pd g a z := by
  unfold pd; rw [fderiv_fun_mul hf hg]; simp; ring

theorem pd_sum {ι : Type*} (s : Finset ι) {F : ι → (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ}
    (hF : ∀ i, DifferentiableAt ℝ (F i) z) (a : l ⊕ l) :
    pd (fun w => ∑ i ∈ s, F i w) a z = ∑ i ∈ s, pd (F i) a z := by
  unfold pd; rw [fderiv_fun_sum (fun i _ => hF i)]; simp

end Basics

section Algebra

/-- **Bilinearity (left).** `{f₁ + f₂, g} = {f₁, g} + {f₂, g}` at `z` when `f₁, f₂` are
differentiable at `z`. -/
theorem pb_add_left {f₁ f₂ g : (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ} (h₁ : DifferentiableAt ℝ f₁ z)
    (h₂ : DifferentiableAt ℝ f₂ z) : pb (fun w => f₁ w + f₂ w) g z = pb f₁ g z + pb f₂ g z := by
  have : grad (fun w => f₁ w + f₂ w) z = grad f₁ z + grad f₂ z := by
    funext a; exact pd_add h₁ h₂ a
  unfold pb; rw [this, add_dotProduct]

/-- `{c f, g} = c {f, g}` at `z` when `f` is differentiable at `z`. -/
theorem pb_smul_left (c : ℝ) {f g : (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ}
    (hf : DifferentiableAt ℝ f z) : pb (fun w => c * f w) g z = c * pb f g z := by
  have : grad (fun w => c * f w) z = c • grad f z := by
    funext a; exact pd_const_mul hf c a
  unfold pb; rw [this, smul_dotProduct, smul_eq_mul]

/-- **Skew-symmetry.** `{f, g} = -{g, f}` (no hypothesis). -/
theorem pb_skew (f g : (l ⊕ l → ℝ) → ℝ) (z : l ⊕ l → ℝ) : pb f g z = -pb g f z := by
  unfold pb
  rw [dot_Jc (grad g z), dotProduct_comm, neg_neg]

/-- **Bilinearity (right).** `{f, g₁ + g₂} = {f, g₁} + {f, g₂}` at `z` when `g₁, g₂` are
differentiable at `z`. -/
theorem pb_add_right {f g₁ g₂ : (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ} (h₁ : DifferentiableAt ℝ g₁ z)
    (h₂ : DifferentiableAt ℝ g₂ z) : pb f (fun w => g₁ w + g₂ w) z = pb f g₁ z + pb f g₂ z := by
  rw [pb_skew, pb_add_left h₁ h₂, pb_skew g₁, pb_skew g₂]; ring

/-- `{f, c g} = c {f, g}` at `z` when `g` is differentiable at `z`. -/
theorem pb_smul_right (c : ℝ) {f g : (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ}
    (hg : DifferentiableAt ℝ g z) : pb f (fun w => c * g w) z = c * pb f g z := by
  rw [pb_skew, pb_smul_left c hg, pb_skew g]; ring

/-- **Leibniz rule.** `{f, g h} = {f, g} h + g {f, h}` at `z` when `g, h` are differentiable at
`z`. -/
theorem pb_leibniz {f g h : (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ} (hg : DifferentiableAt ℝ g z)
    (hh : DifferentiableAt ℝ h z) : pb f (fun w => g w * h w) z = pb f g z * h z + g z * pb f h z := by
  have : grad (fun w => g w * h w) z = h z • grad g z + g z • grad h z := by
    funext a; rw [grad, pd_mul hg hh a]; simp [grad]; ring
  unfold pb; rw [this, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- The Hessian matrix `(∂²f/∂z_c ∂z_a)(z)`: the second derivative of `f` at `z` on `(e_c, e_a)`. -/
noncomputable def hess (f : (l ⊕ l → ℝ) → ℝ) (z : l ⊕ l → ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ :=
  fun c a => fderiv ℝ (fderiv ℝ f) z (Pi.single c 1) (Pi.single a 1)

/-- **Schwarz.** For `C²` `f`, the Hessian is symmetric. -/
theorem hess_symm {f : (l ⊕ l → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (z : l ⊕ l → ℝ) :
    (hess f z)ᵀ = hess f z := by
  have hs := (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  funext c a
  exact hs _ _

theorem hasFDerivAt_pd {f : (l ⊕ l → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (a : l ⊕ l)
    (z : l ⊕ l → ℝ) :
    HasFDerivAt (fun w => pd f a w)
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) z)) z := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 := (h1.differentiable (by norm_num) z).hasFDerivAt
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).hasFDerivAt.comp z h2

theorem differentiableAt_pd {f : (l ⊕ l → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (a : l ⊕ l)
    (z : l ⊕ l → ℝ) : DifferentiableAt ℝ (fun w => pd f a w) z :=
  (hasFDerivAt_pd hf a z).differentiableAt

/-- `∂/∂z_c (∂f/∂z_a) = (Hess f)_{c a}`. -/
theorem pd_pd {f : (l ⊕ l → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (a c : l ⊕ l) (z : l ⊕ l → ℝ) :
    pd (fun w => pd f a w) c z = hess f z c a := by
  show fderiv ℝ (fun w => pd f a w) z (Pi.single c 1) = _
  rw [(hasFDerivAt_pd hf a z).fderiv]
  rfl

theorem pb_eq_sum (g h : (l ⊕ l → ℝ) → ℝ) :
    pb g h = fun w => ∑ a, pd g a w * ∑ b, Jc l a b * pd h b w := rfl

/-- **Gradient of a bracket.** For `C²` `g, h`:
`∇{g, h} = (Hess g) J ∇h - (Hess h) J ∇g`. -/
theorem pd_pb {g h : (l ⊕ l → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (c : l ⊕ l)
    (z : l ⊕ l → ℝ) :
    pd (pb g h) c z = (hess g z *ᵥ (Jc l *ᵥ grad h z) - hess h z *ᵥ (Jc l *ᵥ grad g z)) c := by
  have dg : ∀ a, DifferentiableAt ℝ (fun w => pd g a w) z := fun a => differentiableAt_pd hg a z
  have dh : ∀ b, DifferentiableAt ℝ (fun w => pd h b w) z := fun b => differentiableAt_pd hh b z
  have dJh : ∀ a, DifferentiableAt ℝ (fun w => ∑ b, Jc l a b * pd h b w) z := fun a =>
    DifferentiableAt.fun_sum (fun b _ => (dh b).const_mul _)
  have e1 : ∀ a, pd (fun w => pd g a w * ∑ b, Jc l a b * pd h b w) c z =
      hess g z c a * (∑ b, Jc l a b * pd h b z) + pd g a z * ∑ b, Jc l a b * hess h z c b := by
    intro a
    rw [pd_mul (dg a) (dJh a), pd_pd hg]
    congr 1
    rw [pd_sum (F := fun b w => Jc l a b * pd h b w) Finset.univ (fun b => (dh b).const_mul _)]
    congr 1
    apply Finset.sum_congr rfl; intro b _
    rw [pd_const_mul (dh b), pd_pd hh]
  rw [pb_eq_sum, pd_sum (F := fun a w => pd g a w * ∑ b, Jc l a b * pd h b w) Finset.univ
    (fun a => (dg a).mul (dJh a))]
  simp only [e1]
  rw [Finset.sum_add_distrib, Pi.sub_apply]
  have A2 : ∑ a, pd g a z * ∑ b, Jc l a b * hess h z c b = -(hess h z *ᵥ (Jc l *ᵥ grad g z)) c := by
    calc ∑ a, pd g a z * ∑ b, Jc l a b * hess h z c b
        = ∑ a, ∑ b, pd g a z * (Jc l a b * hess h z c b) := by simp only [Finset.mul_sum]
      _ = ∑ b, ∑ a, pd g a z * (Jc l a b * hess h z c b) := Finset.sum_comm
      _ = ∑ b, -(hess h z c b * ∑ a, Jc l b a * pd g a z) := by
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro a _
          rw [Jc_apply_swap a b]; ring
      _ = -(hess h z *ᵥ (Jc l *ᵥ grad g z)) c := by rw [Finset.sum_neg_distrib]; rfl
  rw [A2]
  rfl

/-- The pure algebra behind the Jacobi identity: for the canonical `J` (`Jᵀ = -J`), symmetric
`A, B, C` and vectors
`F, G, H`, `F·J(B J H - C J G) + G·J(C J F - A J H) + H·J(A J G - B J F) = 0`. -/
theorem jacobi_alg {A B C : Matrix (l ⊕ l) (l ⊕ l) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) (hC : Cᵀ = C)
    (F G H : l ⊕ l → ℝ) :
    F ⬝ᵥ (Jc l *ᵥ (B *ᵥ (Jc l *ᵥ H) - C *ᵥ (Jc l *ᵥ G))) +
    G ⬝ᵥ (Jc l *ᵥ (C *ᵥ (Jc l *ᵥ F) - A *ᵥ (Jc l *ᵥ H))) +
    H ⬝ᵥ (Jc l *ᵥ (A *ᵥ (Jc l *ᵥ G) - B *ᵥ (Jc l *ᵥ F))) = 0 := by
  rw [dot_Jc F, dot_Jc G, dot_Jc H]
  simp only [dotProduct_sub]
  have e1 := sym_dot hB (Jc l *ᵥ F) (Jc l *ᵥ H)
  have e2 := sym_dot hC (Jc l *ᵥ F) (Jc l *ᵥ G)
  have e3 := sym_dot hA (Jc l *ᵥ G) (Jc l *ᵥ H)
  linear_combination (-1 : ℝ) * e1 + e2 + e3

/-- **Jacobi identity.** For `C²` functions `f, g, h` and every `z`:
`{f, {g, h}} + {g, {h, f}} + {h, {f, g}} = 0`. -/
theorem jacobi {f g h : (l ⊕ l → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 2 h) (z : l ⊕ l → ℝ) :
    pb f (pb g h) z + pb g (pb h f) z + pb h (pb f g) z = 0 := by
  have g1 : grad (pb g h) z = hess g z *ᵥ (Jc l *ᵥ grad h z) - hess h z *ᵥ (Jc l *ᵥ grad g z) :=
    funext fun c => pd_pb hg hh c z
  have g2 : grad (pb h f) z = hess h z *ᵥ (Jc l *ᵥ grad f z) - hess f z *ᵥ (Jc l *ᵥ grad h z) :=
    funext fun c => pd_pb hh hf c z
  have g3 : grad (pb f g) z = hess f z *ᵥ (Jc l *ᵥ grad g z) - hess g z *ᵥ (Jc l *ᵥ grad f z) :=
    funext fun c => pd_pb hf hg c z
  have k1 : pb f (pb g h) z = grad f z ⬝ᵥ (Jc l *ᵥ grad (pb g h) z) := rfl
  have k2 : pb g (pb h f) z = grad g z ⬝ᵥ (Jc l *ᵥ grad (pb h f) z) := rfl
  have k3 : pb h (pb f g) z = grad h z ⬝ᵥ (Jc l *ᵥ grad (pb f g) z) := rfl
  rw [k1, k2, k3, g1, g2, g3]
  exact jacobi_alg (hess_symm hf z) (hess_symm hg z) (hess_symm hh z) _ _ _

/-- `∂z_b/∂z_a = δ_{ab}`: the coordinate function `z ↦ z_b` has gradient `e_b`. -/
theorem pd_coordinate (b a : l ⊕ l) (z : l ⊕ l → ℝ) :
    pd (fun w : l ⊕ l → ℝ => w b) a z = (Pi.single a (1 : ℝ) : l ⊕ l → ℝ) b := by
  unfold pd
  rw [(hasFDerivAt_apply b z).fderiv]
  rfl

theorem grad_coordinate (b : l ⊕ l) (z : l ⊕ l → ℝ) :
    grad (fun w : l ⊕ l → ℝ => w b) z = Pi.single b 1 := by
  funext a
  rw [grad, pd_coordinate]
  simp [Pi.single_apply, eq_comm]

/-- `{z_a, z_b} = J_{ab}`. -/
theorem pb_coordinates (a b : l ⊕ l) (z : l ⊕ l → ℝ) :
    pb (fun w : l ⊕ l → ℝ => w a) (fun w => w b) z = Jc l a b := by
  unfold pb
  rw [grad_coordinate, grad_coordinate, single_dotProduct, mulVec_single_one]
  simp [Matrix.col]

/-- **Canonical brackets.** `{q_i, q_j} = 0`, `{p_i, p_j} = 0`, `{q_i, p_j} = δ_{ij}`. -/
theorem canonical_brackets (i j : l) (z : l ⊕ l → ℝ) :
    pb (fun w : l ⊕ l → ℝ => w (Sum.inl i)) (fun w => w (Sum.inl j)) z = 0 ∧
    pb (fun w : l ⊕ l → ℝ => w (Sum.inr i)) (fun w => w (Sum.inr j)) z = 0 ∧
    pb (fun w : l ⊕ l → ℝ => w (Sum.inl i)) (fun w => w (Sum.inr j)) z =
      if i = j then 1 else 0 := by
  simp only [pb_coordinates]
  simp [Jc, Matrix.one_apply]

/-- **Hamilton's evolution law.** If `z(t)` solves Hamilton's equations `z' = J ∇H(z)` at `t` and
`f` is differentiable at `z(t)`, then `d/dt f(z(t)) = {f, H}(z(t))`. -/
theorem hamilton_evolution {H f : (l ⊕ l → ℝ) → ℝ} {z : ℝ → (l ⊕ l → ℝ)} {t : ℝ}
    (hz : HasDerivAt z (Jc l *ᵥ grad H (z t)) t) (hf : DifferentiableAt ℝ f (z t)) :
    HasDerivAt (fun s => f (z s)) (pb f H (z t)) t := by
  have := hf.hasFDerivAt.comp_hasDerivAt t hz
  rwa [fderiv_eq_dot] at this

/-- Hamilton's equations in coordinates: `z' = J ∇H` says `q_i' = ∂H/∂p_i` and
`p_i' = -∂H/∂q_i`. -/
theorem hamilton_coords (H : (l ⊕ l → ℝ) → ℝ) (z : l ⊕ l → ℝ) (i : l) :
    (Jc l *ᵥ grad H z) (Sum.inl i) = pd H (Sum.inr i) z ∧
    (Jc l *ᵥ grad H z) (Sum.inr i) = -pd H (Sum.inl i) z :=
  ⟨Jc_mulVec_inl _ i, Jc_mulVec_inr _ i⟩

/-- `{H, H} = 0`. -/
theorem pb_self (H : (l ⊕ l → ℝ) → ℝ) (z : l ⊕ l → ℝ) : pb H H z = 0 := by
  have := pb_skew H H z; linarith

/-- **Conservation of the Hamiltonian.** If `z(t)` solves `z' = J ∇H(z)` at `t` and `H` is
differentiable at `z(t)`, then `d/dt H(z(t)) = 0` at `t`. -/
theorem hamiltonian_conserved {H : (l ⊕ l → ℝ) → ℝ} {z : ℝ → (l ⊕ l → ℝ)} {t : ℝ}
    (hz : HasDerivAt z (Jc l *ᵥ grad H (z t)) t) (hH : DifferentiableAt ℝ H (z t)) :
    HasDerivAt (fun s => H (z s)) 0 t := by
  have := hamilton_evolution hz hH
  rwa [pb_self] at this

end Algebra

section Canonical

/-- The Jacobian matrix `M_{ab} = ∂Φ_a/∂z_b (z)` of a map `Φ` of phase space. -/
noncomputable def jac (Φ : (l ⊕ l → ℝ) → (l ⊕ l → ℝ)) (z : l ⊕ l → ℝ) :
    Matrix (l ⊕ l) (l ⊕ l) ℝ := fun a b => fderiv ℝ Φ z (Pi.single b 1) a

/-- `DΦ(z) v = M v`. -/
theorem fderiv_eq_jac_mulVec (Φ : (l ⊕ l → ℝ) → (l ⊕ l → ℝ)) (z v : l ⊕ l → ℝ) :
    fderiv ℝ Φ z v = jac Φ z *ᵥ v := by
  have hv : v = ∑ b, v b • (Pi.single b (1 : ℝ) : l ⊕ l → ℝ) := by
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  ext a
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    jac]
  apply Finset.sum_congr rfl; intro b _; ring

/-- The components of `Φ` have gradients the rows of `M`: `∂Φ_a/∂z_b = M_{ab}`. -/
theorem pd_component {Φ : (l ⊕ l → ℝ) → (l ⊕ l → ℝ)} {z : l ⊕ l → ℝ}
    (hΦ : DifferentiableAt ℝ Φ z) (a b : l ⊕ l) : pd (fun w => Φ w a) b z = jac Φ z a b := by
  unfold pd jac
  rw [show (fun w => Φ w a) = (fun f : l ⊕ l → ℝ => f a) ∘ Φ from rfl,
    ((hasFDerivAt_apply a (Φ z)).comp z hΦ.hasFDerivAt).fderiv]
  rfl

omit [DecidableEq l] in
theorem differentiableAt_component {Φ : (l ⊕ l → ℝ) → (l ⊕ l → ℝ)} {z : l ⊕ l → ℝ}
    (hΦ : DifferentiableAt ℝ Φ z) (a : l ⊕ l) : DifferentiableAt ℝ (fun w => Φ w a) z := by
  show DifferentiableAt ℝ ((fun f : l ⊕ l → ℝ => f a) ∘ Φ) z
  exact ((hasFDerivAt_apply a (Φ z)).comp z hΦ.hasFDerivAt).differentiableAt

/-- **Chain rule for gradients.** `∇(f ∘ Φ)(z) = Mᵀ ∇f(Φ z)`. -/
theorem grad_comp {f : (l ⊕ l → ℝ) → ℝ} {Φ : (l ⊕ l → ℝ) → (l ⊕ l → ℝ)} {z : l ⊕ l → ℝ}
    (hΦ : DifferentiableAt ℝ Φ z) (hf : DifferentiableAt ℝ f (Φ z)) :
    grad (fun w => f (Φ w)) z = (jac Φ z)ᵀ *ᵥ grad f (Φ z) := by
  funext b
  have h := (hf.hasFDerivAt.comp z hΦ.hasFDerivAt).fderiv
  simp only [grad, pd]
  rw [show (fun w => f (Φ w)) = f ∘ Φ from rfl, h, ContinuousLinearMap.comp_apply, fderiv_eq_dot,
    dotProduct_comm]
  simp only [mulVec, dotProduct, transpose_apply, jac, grad, pd]

/-- **Brackets of composed functions.** `{f ∘ Φ, g ∘ Φ}(z) = ∇f(Φz) · (M J Mᵀ) ∇g(Φz)`. -/
theorem pb_comp {f g : (l ⊕ l → ℝ) → ℝ} {Φ : (l ⊕ l → ℝ) → (l ⊕ l → ℝ)} {z : l ⊕ l → ℝ}
    (hΦ : DifferentiableAt ℝ Φ z) (hf : DifferentiableAt ℝ f (Φ z))
    (hg : DifferentiableAt ℝ g (Φ z)) :
    pb (fun w => f (Φ w)) (fun w => g (Φ w)) z =
      grad f (Φ z) ⬝ᵥ ((jac Φ z * Jc l * (jac Φ z)ᵀ) *ᵥ grad g (Φ z)) := by
  unfold pb
  rw [grad_comp hΦ hf, grad_comp hΦ hg, mulVec_transpose (jac Φ z) (grad f (Φ z)),
    ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

/-- **Brackets of the components.** `{Φ_a, Φ_b}(z) = (M J Mᵀ)_{ab}`. -/
theorem pb_components {Φ : (l ⊕ l → ℝ) → (l ⊕ l → ℝ)} {z : l ⊕ l → ℝ}
    (hΦ : DifferentiableAt ℝ Φ z) (a b : l ⊕ l) :
    pb (fun w => Φ w a) (fun w => Φ w b) z = (jac Φ z * Jc l * (jac Φ z)ᵀ) a b := by
  have := pb_comp (f := fun w : l ⊕ l → ℝ => w a) (g := fun w : l ⊕ l → ℝ => w b) hΦ
    (differentiableAt_apply a (Φ z)) (differentiableAt_apply b (Φ z))
  rw [this, grad_coordinate, grad_coordinate, single_dotProduct, mulVec_single_one]
  simp [Matrix.col]

/-- `Mᵀ J M = J` iff `M` lies in Mathlib's symplectic group `Sp(2n, ℝ)`. -/
theorem isSymp_iff_mem (M : Matrix (l ⊕ l) (l ⊕ l) ℝ) :
    Mᵀ * Jc l * M = Jc l ↔ M ∈ symplecticGroup l ℝ := by
  rw [SymplecticGroup.mem_iff', Jc_eq_neg_J, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- `Mᵀ J M = J ⟺ M J Mᵀ = J`. -/
theorem isSymp_iff_right (M : Matrix (l ⊕ l) (l ⊕ l) ℝ) :
    Mᵀ * Jc l * M = Jc l ↔ M * Jc l * Mᵀ = Jc l := by
  rw [isSymp_iff_mem, SymplecticGroup.mem_iff, Jc_eq_neg_J, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- **Characterization of canonical transformations.** For a map `Φ` differentiable at `z` with
Jacobian `M = DΦ(z)`, the following are equivalent:
(1) `Mᵀ J M = J`; (1') `M J Mᵀ = J`;
(2) `{f ∘ Φ, g ∘ Φ}(z) = {f, g}(Φ z)` for all `f, g` differentiable at `Φ z`;
(3) `{Φ_a, Φ_b}(z) = J_{ab}` for all `a, b`;
(3') the fundamental brackets of the new coordinates `Q_i = Φ_{q_i}`, `P_i = Φ_{p_i}`:
`{Q_i, Q_j} = 0`, `{P_i, P_j} = 0`, `{Q_i, P_j} = δ_{ij}` at `z`. -/
theorem canonical_equiv {Φ : (l ⊕ l → ℝ) → (l ⊕ l → ℝ)} {z : l ⊕ l → ℝ}
    (hΦ : DifferentiableAt ℝ Φ z) :
    ((jac Φ z)ᵀ * Jc l * jac Φ z = Jc l ↔ jac Φ z * Jc l * (jac Φ z)ᵀ = Jc l) ∧
    ((jac Φ z)ᵀ * Jc l * jac Φ z = Jc l ↔
      ∀ f g : (l ⊕ l → ℝ) → ℝ, DifferentiableAt ℝ f (Φ z) → DifferentiableAt ℝ g (Φ z) →
        pb (fun w => f (Φ w)) (fun w => g (Φ w)) z = pb f g (Φ z)) ∧
    ((jac Φ z)ᵀ * Jc l * jac Φ z = Jc l ↔
      ∀ a b, pb (fun w => Φ w a) (fun w => Φ w b) z = Jc l a b) ∧
    ((jac Φ z)ᵀ * Jc l * jac Φ z = Jc l ↔
      ∀ i j : l, pb (fun w => Φ w (Sum.inl i)) (fun w => Φ w (Sum.inl j)) z = 0 ∧
        pb (fun w => Φ w (Sum.inr i)) (fun w => Φ w (Sum.inr j)) z = 0 ∧
        pb (fun w => Φ w (Sum.inl i)) (fun w => Φ w (Sum.inr j)) z = if i = j then 1 else 0) := by
  have h13 : (jac Φ z)ᵀ * Jc l * jac Φ z = Jc l ↔
      ∀ a b, pb (fun w => Φ w a) (fun w => Φ w b) z = Jc l a b := by
    rw [isSymp_iff_right]
    simp only [pb_components hΦ]
    constructor
    · intro h a b; rw [h]
    · intro h; funext a b; exact h a b
  refine ⟨isSymp_iff_right _, ?_, h13, ?_⟩
  · rw [isSymp_iff_right]
    constructor
    · intro h f g hf hg
      rw [pb_comp hΦ hf hg, h]; rfl
    · intro h
      have : ∀ a b, pb (fun w => Φ w a) (fun w => Φ w b) z = Jc l a b := by
        intro a b
        have := h (fun w => w a) (fun w => w b) (differentiableAt_apply a (Φ z))
          (differentiableAt_apply b (Φ z))
        rw [this, pb_coordinates]
      rw [← isSymp_iff_right]; exact h13.2 this
  · rw [h13]
    constructor
    · intro h i j
      refine ⟨?_, ?_, ?_⟩
      · rw [h]; simp [Jc]
      · rw [h]; simp [Jc]
      · rw [h]; simp [Jc, Matrix.one_apply]
    · intro h a b
      rcases a with i | i <;> rcases b with j | j
      · rw [(h i j).1]; simp [Jc]
      · rw [(h i j).2.2]; simp [Jc, Matrix.one_apply]
      · rw [pb_skew, (h j i).2.2]; simp [Jc, Matrix.one_apply, eq_comm]
      · rw [(h i j).2.1]; simp [Jc]

/-- **The symplectic group.** `J` and `1` are symplectic; products, transposes and inverses of
symplectic matrices are symplectic; a symplectic `M` is invertible with `M⁻¹ = -J Mᵀ J`;
`det M² = 1` and `|det M| = 1` (phase-space volume is preserved). -/
theorem symplectic_group_props :
    (1 : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ * Jc l * 1 = Jc l ∧ (Jc l)ᵀ * Jc l * Jc l = Jc l ∧
    (∀ M N : Matrix (l ⊕ l) (l ⊕ l) ℝ, Mᵀ * Jc l * M = Jc l → Nᵀ * Jc l * N = Jc l →
      (M * N)ᵀ * Jc l * (M * N) = Jc l) ∧
    (∀ M : Matrix (l ⊕ l) (l ⊕ l) ℝ, Mᵀ * Jc l * M = Jc l → Mᵀᵀ * Jc l * Mᵀ = Jc l) ∧
    (∀ M : Matrix (l ⊕ l) (l ⊕ l) ℝ, Mᵀ * Jc l * M = Jc l →
      (-(Jc l) * Mᵀ * Jc l) * M = 1 ∧ M * (-(Jc l) * Mᵀ * Jc l) = 1 ∧
      M⁻¹ = -(Jc l) * Mᵀ * Jc l ∧ (M⁻¹)ᵀ * Jc l * M⁻¹ = Jc l) ∧
    (∀ M : Matrix (l ⊕ l) (l ⊕ l) ℝ, Mᵀ * Jc l * M = Jc l → M.det ^ 2 = 1 ∧ |M.det| = 1) := by
  have hJ2 := Jc_mul_Jc (l := l)
  have hJt := Jc_transpose (l := l)
  have hdetJ : (Jc l).det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hJ2
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_neg, Matrix.det_one, mul_one] at this
    exact (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) this.symm
  have hleft : ∀ M : Matrix (l ⊕ l) (l ⊕ l) ℝ, Mᵀ * Jc l * M = Jc l →
      (-(Jc l) * Mᵀ * Jc l) * M = 1 := by
    intro M hM
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, hM, Matrix.neg_mul, hJ2, neg_neg]
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hJt, Matrix.neg_mul, hJ2, neg_neg, Matrix.one_mul]
  · intro M N hM hN
    calc (M * N)ᵀ * Jc l * (M * N) = Nᵀ * (Mᵀ * Jc l * M) * N := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Jc l := by rw [hM, hN]
  · intro M hM
    rw [transpose_transpose, ← isSymp_iff_right]; exact hM
  · intro M hM
    have h1 := hleft M hM
    have h2 : M * (-(Jc l) * Mᵀ * Jc l) = 1 := Matrix.mul_eq_one_comm.1 h1
    have h3 : M⁻¹ = -(Jc l) * Mᵀ * Jc l := Matrix.inv_eq_right_inv h2
    refine ⟨h1, h2, h3, ?_⟩
    have hMinv : M * M⁻¹ = 1 := by rw [h3]; exact h2
    calc (M⁻¹)ᵀ * Jc l * M⁻¹ = (M⁻¹)ᵀ * (Mᵀ * Jc l * M) * M⁻¹ := by rw [hM]
      _ = (M * M⁻¹)ᵀ * Jc l * (M * M⁻¹) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Jc l := by rw [hMinv]; simp
  · intro M hM
    have := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
    have h2 : M.det ^ 2 = 1 := by
      have : (M.det * M.det - 1) * (Jc l).det = 0 := by linear_combination this
      rcases mul_eq_zero.1 this with h | h
      · linear_combination h
      · exact absurd h hdetJ
    refine ⟨h2, ?_⟩
    have h3 : |M.det| ^ 2 = 1 := by rw [sq_abs]; exact h2
    nlinarith [abs_nonneg M.det]

/-- **Symplectic maps carry Hamilton's equations to Hamilton's equations.** If `M = DΦ(z)` is
symplectic and `K` is differentiable at `Φ z`, then `M (J ∇(K ∘ Φ)(z)) = J ∇K(Φ z)`: the
Hamiltonian vector field of `H = K ∘ Φ` is carried to the Hamiltonian vector field of `K`. -/
theorem symplectic_pushes_hamiltonian {Φ : (l ⊕ l → ℝ) → (l ⊕ l → ℝ)} {K : (l ⊕ l → ℝ) → ℝ}
    {z : l ⊕ l → ℝ} (hΦ : DifferentiableAt ℝ Φ z) (hK : DifferentiableAt ℝ K (Φ z))
    (hM : (jac Φ z)ᵀ * Jc l * jac Φ z = Jc l) :
    jac Φ z *ᵥ (Jc l *ᵥ grad (fun w => K (Φ w)) z) = Jc l *ᵥ grad K (Φ z) := by
  rw [grad_comp hΦ hK, mulVec_mulVec, mulVec_mulVec, (isSymp_iff_right _).1 hM]

/-- **Trajectories.** If at time `t` the curve `z` satisfies Hamilton's equations for `H = K ∘ Φ`,
`Φ` is differentiable at `z(t)` with symplectic Jacobian there and `K` is differentiable at
`Φ(z(t))`, then at time `t` the curve `Φ ∘ z` satisfies Hamilton's equations for `K`. -/
theorem symplectic_maps_trajectories {Φ : (l ⊕ l → ℝ) → (l ⊕ l → ℝ)} {K : (l ⊕ l → ℝ) → ℝ}
    {z : ℝ → (l ⊕ l → ℝ)} {t : ℝ} (hΦ : DifferentiableAt ℝ Φ (z t))
    (hK : DifferentiableAt ℝ K (Φ (z t))) (hM : (jac Φ (z t))ᵀ * Jc l * jac Φ (z t) = Jc l)
    (hz : HasDerivAt z (Jc l *ᵥ grad (fun w => K (Φ w)) (z t)) t) :
    HasDerivAt (fun s => Φ (z s)) (Jc l *ᵥ grad K (Φ (z t))) t := by
  have := hΦ.hasFDerivAt.comp_hasDerivAt t hz
  rw [fderiv_eq_jac_mulVec, symplectic_pushes_hamiltonian hΦ hK hM] at this
  exact this

/-- **With a left inverse.** If `Ψ (Φ w) = w` for every `w` (so `H ∘ Ψ` is `H` written in the new
coordinates), `Φ` is differentiable at `z(t)` with symplectic Jacobian there, `Ψ` is differentiable
at `Φ(z(t))` and `H` at `z(t)`, and `z` satisfies Hamilton's equations for `H` at time `t`, then
`Φ ∘ z` satisfies Hamilton's equations for `H ∘ Ψ` at time `t`. -/
theorem symplectic_maps_trajectories_inv {Φ Ψ : (l ⊕ l → ℝ) → (l ⊕ l → ℝ)} {H : (l ⊕ l → ℝ) → ℝ}
    (hΨΦ : ∀ w, Ψ (Φ w) = w) {z : ℝ → (l ⊕ l → ℝ)} {t : ℝ} (hΦ : DifferentiableAt ℝ Φ (z t))
    (hΨ : DifferentiableAt ℝ Ψ (Φ (z t))) (hH : DifferentiableAt ℝ H (z t))
    (hM : (jac Φ (z t))ᵀ * Jc l * jac Φ (z t) = Jc l)
    (hz : HasDerivAt z (Jc l *ᵥ grad H (z t)) t) :
    HasDerivAt (fun s => Φ (z s)) (Jc l *ᵥ grad (fun w => H (Ψ w)) (Φ (z t))) t := by
  have hK : DifferentiableAt ℝ (fun w => H (Ψ w)) (Φ (z t)) := by
    apply DifferentiableAt.comp (Φ (z t)) _ hΨ
    rw [hΨΦ]; exact hH
  have e : (fun w => (fun w => H (Ψ w)) (Φ w)) = H := by funext w; simp [hΨΦ]
  apply symplectic_maps_trajectories hΦ hK hM
  rw [e]; exact hz

/-- **Hamiltonian vector fields are divergence-free** (Liouville, infinitesimal form): for `C²`
`H`, `Σ_a ∂/∂z_a (J ∇H)_a = 0` (the proof writes the sum as `Σ_{a,b} J_{ab} (Hess H)_{ab}`). -/
theorem hamiltonian_div_free {H : (l ⊕ l → ℝ) → ℝ} (hH : ContDiff ℝ 2 H) (z : l ⊕ l → ℝ) :
    ∑ a, pd (fun w => (Jc l *ᵥ grad H w) a) a z = 0 := by
  have dh : ∀ b, DifferentiableAt ℝ (fun w => pd H b w) z := fun b => differentiableAt_pd hH b z
  have e : ∀ a, pd (fun w => (Jc l *ᵥ grad H w) a) a z = ∑ b, Jc l a b * hess H z a b := by
    intro a
    rw [show (fun w => (Jc l *ᵥ grad H w) a) = fun w => ∑ b, Jc l a b * pd H b w from rfl,
      pd_sum (F := fun b w => Jc l a b * pd H b w) Finset.univ (fun b => (dh b).const_mul _)]
    apply Finset.sum_congr rfl; intro b _
    rw [pd_const_mul (dh b), pd_pd hH]
  simp only [e]
  have hs := hess_symm hH z
  have hsym : ∀ a b, hess H z b a = hess H z a b := fun a b => by
    have := congrFun (congrFun hs a) b
    simpa using this
  have : ∑ a, ∑ b, Jc l a b * hess H z a b = -∑ a, ∑ b, Jc l a b * hess H z a b := by
    calc ∑ a, ∑ b, Jc l a b * hess H z a b = ∑ a, ∑ b, Jc l b a * hess H z b a := Finset.sum_comm
      _ = ∑ a, ∑ b, -(Jc l a b * hess H z a b) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          rw [Jc_apply_swap b a, hsym]; ring
      _ = -∑ a, ∑ b, Jc l a b * hess H z a b := by simp only [Finset.sum_neg_distrib]
  linarith

/-- Entries of `Xᵀ J Y`: `(Xᵀ J Y)_{ab} = Σ_{c,d} X_{ca} J_{cd} Y_{db}`. -/
theorem quad_entry (X Y : Matrix (l ⊕ l) (l ⊕ l) ℝ) (a b : l ⊕ l) :
    (Xᵀ * Jc l * Y) a b = ∑ c, ∑ d, X c a * Jc l c d * Y d b := by
  simp only [mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **Linearized Hamiltonian flow is symplectic.** If `M(t)` is a matrix function with
`M' = J S(t) M` entrywise, `S(t)` symmetric for every `t`, then `M(t)ᵀ J M(t)` is constant; in
particular if `M(0)` is symplectic (e.g. `M(0) = 1`), every `M(t)` is symplectic. -/
theorem variational_symplectic {M S : ℝ → Matrix (l ⊕ l) (l ⊕ l) ℝ} (hS : ∀ t, (S t)ᵀ = S t)
    (hM : ∀ t a b, HasDerivAt (fun s => M s a b) ((Jc l * S t * M t) a b) t)
    (h0 : (M 0)ᵀ * Jc l * M 0 = Jc l) (t : ℝ) : (M t)ᵀ * Jc l * M t = Jc l := by
  have key : ∀ a b, ∀ s, HasDerivAt (fun s => ((M s)ᵀ * Jc l * M s) a b) 0 s := by
    intro a b s
    have hfun : (fun s => ((M s)ᵀ * Jc l * M s) a b) =
        fun s => ∑ c, ∑ d, M s c a * Jc l c d * M s d b := by
      funext s; exact quad_entry _ _ a b
    rw [hfun]
    have hd : HasDerivAt (fun s => ∑ c, ∑ d, M s c a * Jc l c d * M s d b)
        (∑ c, ∑ d, ((Jc l * S s * M s) c a * Jc l c d * M s d b +
          M s c a * Jc l c d * (Jc l * S s * M s) d b)) s := by
      apply HasDerivAt.fun_sum; intro c _
      apply HasDerivAt.fun_sum; intro d _
      have := ((hM s c a).mul_const (Jc l c d)).mul (hM s d b)
      convert this using 1
    convert hd using 1
    have hz : (Jc l * S s * M s)ᵀ * Jc l * M s + (M s)ᵀ * Jc l * (Jc l * S s * M s) = 0 := by
      rw [transpose_mul, transpose_mul, Jc_transpose, hS s]
      simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
      rw [← Matrix.mul_assoc (Jc l) (Jc l), Jc_mul_Jc, ← Matrix.mul_assoc (Jc l) (Jc l), Jc_mul_Jc]
      simp
    have := congrFun (congrFun hz a) b
    rw [add_apply, quad_entry, quad_entry, zero_apply] at this
    have hsplit : ∑ c, ∑ d, ((Jc l * S s * M s) c a * Jc l c d * M s d b +
        M s c a * Jc l c d * (Jc l * S s * M s) d b) =
        ∑ c, ∑ d, (Jc l * S s * M s) c a * Jc l c d * M s d b +
        ∑ c, ∑ d, M s c a * Jc l c d * (Jc l * S s * M s) d b := by
      simp only [Finset.sum_add_distrib]
    rw [hsplit, this]
  funext a b
  have := is_const_of_deriv_eq_zero (fun s => (key a b s).differentiableAt)
    (fun s => (key a b s).deriv) t 0
  rw [this, h0]

end Canonical

section Flow

/-- `jac id = 1`. -/
theorem jac_id (z : l ⊕ l → ℝ) : jac (fun w : l ⊕ l → ℝ => w) z = 1 := by
  funext a b
  unfold jac
  rw [show (fun w : l ⊕ l → ℝ => w) = id from rfl, fderiv_id]
  simp [Matrix.one_apply, Pi.single_apply]

/-- The second derivative of `H` along `u` then `e_c`: `D²H(w)(u)(e_c) = Σ_d u_d (Hess H)_{dc}`. -/
theorem fderiv2_apply_eq (H : (l ⊕ l → ℝ) → ℝ) (w u : l ⊕ l → ℝ) (c : l ⊕ l) :
    fderiv ℝ (fderiv ℝ H) w u (Pi.single c 1) = ∑ d, u d * hess H w d c := by
  have hu : u = ∑ d, u d • (Pi.single d (1 : ℝ) : l ⊕ l → ℝ) := by
    ext e; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, hess]

/-- **The Hamiltonian flow is canonical.** Let `H` be `C²` and let `φ : ℝ → ℝ^{2n} → ℝ^{2n}` be a
flow of Hamilton's equations: `∂φ_t(z)/∂t = J ∇H(φ_t(z))` for all `t, z`, `φ_0 = id`, with
`(t, z) ↦ φ_t(z)` of class `C²` on `ℝ × ℝ^{2n}`. Then for every `t` and `z` the Jacobian
`M = Dφ_t(z)` is symplectic: `Mᵀ J M = J`. (The proof derives the variational equation
`dM/dt = J (Hess H)(φ_t z) M` from the symmetry of mixed second derivatives of `(t, z) ↦ φ_t(z)`.) -/
theorem flow_canonical {H : (l ⊕ l → ℝ) → ℝ} {φ : ℝ → (l ⊕ l → ℝ) → (l ⊕ l → ℝ)}
    (hH : ContDiff ℝ 2 H) (hG : ContDiff ℝ 2 (fun p : ℝ × (l ⊕ l → ℝ) => φ p.1 p.2))
    (hflow : ∀ t z, HasDerivAt (fun s => φ s z) (Jc l *ᵥ grad H (φ t z)) t)
    (h0 : ∀ z, φ 0 z = z) (t : ℝ) (z : l ⊕ l → ℝ) :
    (jac (φ t) z)ᵀ * Jc l * jac (φ t) z = Jc l := by
  set G : ℝ × (l ⊕ l → ℝ) → (l ⊕ l → ℝ) := fun p => φ p.1 p.2 with hGdef
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hDd : Differentiable ℝ (fderiv ℝ G) := hD.differentiable (by norm_num)
  -- the Jacobian of `φ s` read from `DG`
  have hjac : ∀ s a b, jac (φ s) z a b = fderiv ℝ G (s, z) (0, Pi.single b 1) a := by
    intro s a b
    have h1 : HasFDerivAt (fun w => G (s, w))
        ((fderiv ℝ G (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ (l ⊕ l → ℝ))) z :=
      (hGd (s, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)
    unfold jac
    rw [show φ s = fun w => G (s, w) from rfl, h1.fderiv]
    rfl
  have hpath : ∀ (w : l ⊕ l → ℝ) s,
      HasDerivAt (fun s => ((s, w) : ℝ × (l ⊕ l → ℝ))) ((1 : ℝ), (0 : l ⊕ l → ℝ)) s :=
    fun w s => (hasDerivAt_id s).prodMk (hasDerivAt_const s w)
  -- the time derivative of `G` is the Hamiltonian vector field
  have hvel : ∀ p : ℝ × (l ⊕ l → ℝ), fderiv ℝ G p (1, 0) = Jc l *ᵥ grad H (G p) := by
    intro p
    have h1 := (hGd (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.1 (hpath p.2 p.1)
    exact h1.unique (hflow p.1 p.2)
  -- evaluation maps
  let ev : (ℝ × (l ⊕ l → ℝ)) → (l ⊕ l) →
      ((ℝ × (l ⊕ l → ℝ)) →L[ℝ] (l ⊕ l → ℝ)) →L[ℝ] ℝ := fun v a =>
    (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.apply ℝ (l ⊕ l → ℝ) v)
  have hev : ∀ v a L, ev v a L = L v a := fun _ _ _ => rfl
  -- derivative of `M(s)_{ab}`
  have hMd : ∀ s a b, HasDerivAt (fun s => jac (φ s) z a b)
      (fderiv ℝ (fderiv ℝ G) (s, z) (0, Pi.single b 1) (1, 0) a) s := by
    intro s a b
    have h1 := (ev (0, Pi.single b 1) a).hasFDerivAt.comp_hasDerivAt s
      ((hDd (s, z)).hasFDerivAt.comp_hasDerivAt s (hpath z s))
    have hsymm := (hG.contDiffAt (x := (s, z))).isSymmSndFDerivAt (by simp)
    simp only [Function.comp_def, hev] at h1
    rw [hsymm] at h1
    convert h1 using 1
    funext s'
    exact hjac s' a b
  -- the mixed derivative from the Hamiltonian vector field
  have hmix : ∀ s a b, fderiv ℝ (fderiv ℝ G) (s, z) (0, Pi.single b 1) (1, 0) a =
      (Jc l * hess H (φ s z) * jac (φ s) z) a b := by
    intro s a b
    -- the function `p ↦ DG(p)(1,0)_a` in two forms
    have hA : HasFDerivAt (fun p => fderiv ℝ G p (1, 0) a)
        ((ev (1, 0) a).comp (fderiv ℝ (fderiv ℝ G) (s, z))) (s, z) :=
      (ev (1, 0) a).hasFDerivAt.comp (s, z) (hDd (s, z)).hasFDerivAt
    have hpdH : ∀ c, HasFDerivAt (fun p => pd H c (G p))
        (((ContinuousLinearMap.apply ℝ ℝ (Pi.single c (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ H) (G (s, z)))).comp (fderiv ℝ G (s, z))) (s, z) :=
      fun c => (hasFDerivAt_pd hH c (G (s, z))).comp (s, z) (hGd (s, z)).hasFDerivAt
    have hB : HasFDerivAt (fun p => ∑ c, Jc l a c * pd H c (G p))
        (∑ c, Jc l a c • (((ContinuousLinearMap.apply ℝ ℝ (Pi.single c (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ H) (G (s, z)))).comp (fderiv ℝ G (s, z)))) (s, z) :=
      HasFDerivAt.fun_sum (fun c _ => (hpdH c).const_mul (Jc l a c))
    have hfun : (fun p => fderiv ℝ G p (1, 0) a) = fun p => ∑ c, Jc l a c * pd H c (G p) := by
      funext p; rw [hvel p]; rfl
    rw [hfun] at hA
    have huniq := hA.unique hB
    have := congrArg (fun L : (ℝ × (l ⊕ l → ℝ)) →L[ℝ] ℝ => L (0, Pi.single b 1)) huniq
    simp only [ContinuousLinearMap.comp_apply, hev, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.apply_apply] at this
    rw [this]
    simp only [fderiv2_apply_eq]
    have hsym : ∀ c d, hess H (φ s z) d c = hess H (φ s z) c d := fun c d => by
      have := congrFun (congrFun (hess_symm hH (φ s z)) c) d
      simpa using this
    simp only [mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro c _
    rw [← hjac s d b, hsym]
    show Jc l a c * (jac (φ s) z d b * hess H (φ s z) c d) =
      Jc l a c * hess H (φ s z) c d * jac (φ s) z d b
    ring
  have hM0 : (jac (φ 0) z)ᵀ * Jc l * jac (φ 0) z = Jc l := by
    rw [show φ 0 = fun w => w from funext h0, jac_id]; simp
  exact variational_symplectic (M := fun s => jac (φ s) z) (S := fun s => hess H (φ s z))
    (fun s => hess_symm hH (φ s z)) (fun s a b => by rw [← hmix]; exact hMd s a b) hM0 t

end Flow

/-- **S-0108 flagship: Poisson brackets, canonical transformations and the symplectic structure of
phase space**, on `ℝ^{2n}` with coordinates `(q, p)` indexed by `l ⊕ l` for any finite `l`
(`l = Fin n` is `ℝ^{2n}`), `J = [[0, I], [-I, 0]]`, `{f, g} = ∇f · J ∇g`:
(1) `Jᵀ = -J`, `J² = -I`, `J` is minus Mathlib's `Matrix.J`; (2) `{f, g} = Σ_i (∂_{q_i} f ∂_{p_i} g - ∂_{p_i} f ∂_{q_i} g)`;
(3) bilinearity (for functions differentiable at the point) and skew-symmetry; (4) Leibniz rule;
(5) Jacobi identity for `C²` functions; (6) `{q_i, q_j} = 0`, `{p_i, p_j} = 0`, `{q_i, p_j} = δ_{ij}`;
(7) where `z' = J ∇H(z)` at `t`, `d/dt f(z) = {f, H}(z)` for `f` differentiable at `z(t)`, and
`d/dt H(z) = 0` for `H` differentiable at `z(t)`; Hamilton's equations in coordinates
(`q_i' = ∂H/∂p_i`, `p_i' = -∂H/∂q_i`); `{H, H} = 0`;
(8) for `Φ` differentiable at `z` with Jacobian `M`: `Mᵀ J M = J` ⟺ `M J Mᵀ = J` ⟺ `Φ` preserves
all brackets at `z` ⟺ `{Φ_a, Φ_b}(z) = J_{ab}` ⟺ the fundamental brackets of `Q = Φ_q`, `P = Φ_p`;
(9) `Mᵀ J M = J` iff `M ∈ Sp(2n, ℝ)` (Mathlib's `symplecticGroup`); the group properties, the
inverse `-J Mᵀ J`, `det M² = 1`, `|det M| = 1`; (10) symplectic Jacobians carry `J ∇(K ∘ Φ)` to
`J ∇K` and solutions to solutions; (11) `J ∇H` is divergence-free for `C²` `H`; (12) a matrix
solution of `M' = J S M` with symmetric `S` keeps `Mᵀ J M`; (13) the flow of a `C²` Hamiltonian
(with `(t, z) ↦ φ_t(z)` of class `C²`) has symplectic Jacobian at every time. -/
theorem S0108_poisson_brackets_canonical_symplectic_complete :
    ((Jc l)ᵀ = -Jc l ∧ Jc l * Jc l = -1 ∧ Jc l = -Matrix.J l ℝ) ∧
    (∀ (f g : (l ⊕ l → ℝ) → ℝ) z, pb f g z = ∑ i, (pd f (Sum.inl i) z * pd g (Sum.inr i) z -
      pd f (Sum.inr i) z * pd g (Sum.inl i) z)) ∧
    ((∀ (f₁ f₂ g : (l ⊕ l → ℝ) → ℝ) z, DifferentiableAt ℝ f₁ z → DifferentiableAt ℝ f₂ z →
        pb (fun w => f₁ w + f₂ w) g z = pb f₁ g z + pb f₂ g z) ∧
      (∀ (c : ℝ) (f g : (l ⊕ l → ℝ) → ℝ) z, DifferentiableAt ℝ f z →
        pb (fun w => c * f w) g z = c * pb f g z) ∧
      (∀ (f g₁ g₂ : (l ⊕ l → ℝ) → ℝ) z, DifferentiableAt ℝ g₁ z → DifferentiableAt ℝ g₂ z →
        pb f (fun w => g₁ w + g₂ w) z = pb f g₁ z + pb f g₂ z) ∧
      (∀ (c : ℝ) (f g : (l ⊕ l → ℝ) → ℝ) z, DifferentiableAt ℝ g z →
        pb f (fun w => c * g w) z = c * pb f g z) ∧
      (∀ (f g : (l ⊕ l → ℝ) → ℝ) z, pb f g z = -pb g f z)) ∧
    (∀ (f g h : (l ⊕ l → ℝ) → ℝ) z, DifferentiableAt ℝ g z → DifferentiableAt ℝ h z →
      pb f (fun w => g w * h w) z = pb f g z * h z + g z * pb f h z) ∧
    (∀ (f g h : (l ⊕ l → ℝ) → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 g → ContDiff ℝ 2 h → ∀ z,
      pb f (pb g h) z + pb g (pb h f) z + pb h (pb f g) z = 0) ∧
    (∀ (i j : l) z,
      pb (fun w : l ⊕ l → ℝ => w (Sum.inl i)) (fun w => w (Sum.inl j)) z = 0 ∧
      pb (fun w : l ⊕ l → ℝ => w (Sum.inr i)) (fun w => w (Sum.inr j)) z = 0 ∧
      pb (fun w : l ⊕ l → ℝ => w (Sum.inl i)) (fun w => w (Sum.inr j)) z =
        if i = j then 1 else 0) ∧
    ((∀ (H f : (l ⊕ l → ℝ) → ℝ) (z : ℝ → (l ⊕ l → ℝ)) (t : ℝ),
        HasDerivAt z (Jc l *ᵥ grad H (z t)) t → DifferentiableAt ℝ f (z t) →
        HasDerivAt (fun s => f (z s)) (pb f H (z t)) t) ∧
      (∀ (H : (l ⊕ l → ℝ) → ℝ) (z : ℝ → (l ⊕ l → ℝ)) (t : ℝ),
        HasDerivAt z (Jc l *ᵥ grad H (z t)) t → DifferentiableAt ℝ H (z t) →
        HasDerivAt (fun s => H (z s)) 0 t) ∧
      (∀ (H : (l ⊕ l → ℝ) → ℝ) z (i : l), (Jc l *ᵥ grad H z) (Sum.inl i) = pd H (Sum.inr i) z ∧
        (Jc l *ᵥ grad H z) (Sum.inr i) = -pd H (Sum.inl i) z) ∧
      (∀ (H : (l ⊕ l → ℝ) → ℝ) z, pb H H z = 0)) ∧
    (∀ (Φ : (l ⊕ l → ℝ) → (l ⊕ l → ℝ)) z, DifferentiableAt ℝ Φ z →
      ((jac Φ z)ᵀ * Jc l * jac Φ z = Jc l ↔ jac Φ z * Jc l * (jac Φ z)ᵀ = Jc l) ∧
      ((jac Φ z)ᵀ * Jc l * jac Φ z = Jc l ↔
        ∀ f g : (l ⊕ l → ℝ) → ℝ, DifferentiableAt ℝ f (Φ z) → DifferentiableAt ℝ g (Φ z) →
          pb (fun w => f (Φ w)) (fun w => g (Φ w)) z = pb f g (Φ z)) ∧
      ((jac Φ z)ᵀ * Jc l * jac Φ z = Jc l ↔
        ∀ a b, pb (fun w => Φ w a) (fun w => Φ w b) z = Jc l a b) ∧
      ((jac Φ z)ᵀ * Jc l * jac Φ z = Jc l ↔
        ∀ i j : l, pb (fun w => Φ w (Sum.inl i)) (fun w => Φ w (Sum.inl j)) z = 0 ∧
          pb (fun w => Φ w (Sum.inr i)) (fun w => Φ w (Sum.inr j)) z = 0 ∧
          pb (fun w => Φ w (Sum.inl i)) (fun w => Φ w (Sum.inr j)) z = if i = j then 1 else 0)) ∧
    ((∀ M : Matrix (l ⊕ l) (l ⊕ l) ℝ, Mᵀ * Jc l * M = Jc l ↔ M ∈ symplecticGroup l ℝ) ∧
      (1 : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ * Jc l * 1 = Jc l ∧ (Jc l)ᵀ * Jc l * Jc l = Jc l ∧
      (∀ M N : Matrix (l ⊕ l) (l ⊕ l) ℝ, Mᵀ * Jc l * M = Jc l → Nᵀ * Jc l * N = Jc l →
        (M * N)ᵀ * Jc l * (M * N) = Jc l) ∧
      (∀ M : Matrix (l ⊕ l) (l ⊕ l) ℝ, Mᵀ * Jc l * M = Jc l → Mᵀᵀ * Jc l * Mᵀ = Jc l) ∧
      (∀ M : Matrix (l ⊕ l) (l ⊕ l) ℝ, Mᵀ * Jc l * M = Jc l →
        (-(Jc l) * Mᵀ * Jc l) * M = 1 ∧ M * (-(Jc l) * Mᵀ * Jc l) = 1 ∧
        M⁻¹ = -(Jc l) * Mᵀ * Jc l ∧ (M⁻¹)ᵀ * Jc l * M⁻¹ = Jc l) ∧
      (∀ M : Matrix (l ⊕ l) (l ⊕ l) ℝ, Mᵀ * Jc l * M = Jc l → M.det ^ 2 = 1 ∧ |M.det| = 1)) ∧
    ((∀ (Φ : (l ⊕ l → ℝ) → (l ⊕ l → ℝ)) (K : (l ⊕ l → ℝ) → ℝ) z,
        DifferentiableAt ℝ Φ z → DifferentiableAt ℝ K (Φ z) →
        (jac Φ z)ᵀ * Jc l * jac Φ z = Jc l →
        jac Φ z *ᵥ (Jc l *ᵥ grad (fun w => K (Φ w)) z) = Jc l *ᵥ grad K (Φ z)) ∧
      (∀ (Φ : (l ⊕ l → ℝ) → (l ⊕ l → ℝ)) (K : (l ⊕ l → ℝ) → ℝ) (z : ℝ → (l ⊕ l → ℝ)) (t : ℝ),
        DifferentiableAt ℝ Φ (z t) → DifferentiableAt ℝ K (Φ (z t)) →
        (jac Φ (z t))ᵀ * Jc l * jac Φ (z t) = Jc l →
        HasDerivAt z (Jc l *ᵥ grad (fun w => K (Φ w)) (z t)) t →
        HasDerivAt (fun s => Φ (z s)) (Jc l *ᵥ grad K (Φ (z t))) t)) ∧
    (∀ H : (l ⊕ l → ℝ) → ℝ, ContDiff ℝ 2 H → ∀ z,
      ∑ a, pd (fun w => (Jc l *ᵥ grad H w) a) a z = 0) ∧
    (∀ M S : ℝ → Matrix (l ⊕ l) (l ⊕ l) ℝ, (∀ t, (S t)ᵀ = S t) →
      (∀ t a b, HasDerivAt (fun s => M s a b) ((Jc l * S t * M t) a b) t) →
      (M 0)ᵀ * Jc l * M 0 = Jc l → ∀ t, (M t)ᵀ * Jc l * M t = Jc l) ∧
    (∀ (H : (l ⊕ l → ℝ) → ℝ) (φ : ℝ → (l ⊕ l → ℝ) → (l ⊕ l → ℝ)), ContDiff ℝ 2 H →
      ContDiff ℝ 2 (fun p : ℝ × (l ⊕ l → ℝ) => φ p.1 p.2) →
      (∀ t z, HasDerivAt (fun s => φ s z) (Jc l *ᵥ grad H (φ t z)) t) → (∀ z, φ 0 z = z) →
      ∀ t z, (jac (φ t) z)ᵀ * Jc l * jac (φ t) z = Jc l) :=
  ⟨⟨Jc_transpose, Jc_mul_Jc, Jc_eq_neg_J⟩,
   pb_coord,
   ⟨fun _ _ _ _ h₁ h₂ => pb_add_left h₁ h₂, fun c _ _ _ hf => pb_smul_left c hf,
    fun _ _ _ _ h₁ h₂ => pb_add_right h₁ h₂, fun c _ _ _ hg => pb_smul_right c hg, pb_skew⟩,
   fun _ _ _ _ hg hh => pb_leibniz hg hh,
   fun _ _ _ hf hg hh z => jacobi hf hg hh z,
   canonical_brackets,
   ⟨fun _ _ _ _ hz hf => hamilton_evolution hz hf, fun _ _ _ hz hH => hamiltonian_conserved hz hH,
    hamilton_coords, pb_self⟩,
   fun _ _ hΦ => canonical_equiv hΦ,
   ⟨isSymp_iff_mem, symplectic_group_props⟩,
   ⟨fun _ _ _ hΦ hK hM => symplectic_pushes_hamiltonian hΦ hK hM,
    fun _ _ _ _ hΦ hK hM hz => symplectic_maps_trajectories hΦ hK hM hz⟩,
   fun _ hH z => hamiltonian_div_free hH z,
   fun _ _ hS hM h0 t => variational_symplectic hS hM h0 t,
   fun _ _ hH hG hflow h0 t z => flow_canonical hH hG hflow h0 t z⟩

end W22S0108

/-! # E-0087: the Lorentz invariants `E² - c²B²` and `E·B` of the electromagnetic field -/

namespace W22E0087

open Matrix

section Setup

/-- The Minkowski metric `η = diag(1, -1, -1, -1)` (coordinates `x⁰ = c t, x¹, x², x³`). -/
def eta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]

/-- `Λ` is a Lorentz transformation: `Λᵀ η Λ = η` (the group `O(1,3)`). -/
def IsLorentz (L : Matrix (Fin 4) (Fin 4) ℝ) : Prop := Lᵀ * eta * L = eta

/-- The contravariant field tensor `F^{μν}` of the fields `E, B` (speed of light `c`):
`F^{0i} = -E_i/c`, `F^{i0} = E_i/c`, `F^{ij} = -ε_{ijk} B_k` (spatial indices `0, 1, 2` of
`Fin 3` are the axes `x, y, z`). -/
noncomputable def Fup (c : ℝ) (E B : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -(E 0 / c), -(E 1 / c), -(E 2 / c);
     E 0 / c, 0, -B 2, B 1;
     E 1 / c, B 2, 0, -B 0;
     E 2 / c, -B 1, B 0, 0]

/-- The Levi-Civita symbol on `Fin 4` as an integer: the sign of the Vandermonde product
`(b-a)(c-a)(d-a)(c-b)(d-b)(d-c)`. By `leviZ_props` it is the totally antisymmetric symbol with
`leviZ 0 1 2 3 = 1`, zero when an index repeats. -/
def leviZ (a b c d : Fin 4) : ℤ :=
  Int.sign (((b : ℤ) - a) * ((c : ℤ) - a) * ((d : ℤ) - a) * ((c : ℤ) - b) * ((d : ℤ) - b) *
    ((d : ℤ) - c))

/-- **The Levi-Civita symbol.** `leviZ 0 1 2 3 = 1`; it changes sign when any two adjacent
indices are exchanged; it vanishes when two indices are equal; its values lie in `{-1, 0, 1}`. -/
theorem leviZ_props :
    leviZ 0 1 2 3 = 1 ∧
    (∀ a b c d : Fin 4, leviZ b a c d = -leviZ a b c d) ∧
    (∀ a b c d : Fin 4, leviZ a c b d = -leviZ a b c d) ∧
    (∀ a b c d : Fin 4, leviZ a b d c = -leviZ a b c d) ∧
    (∀ a b c d : Fin 4, (a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) → leviZ a b c d = 0) ∧
    (∀ a b c d : Fin 4, leviZ a b c d = -1 ∨ leviZ a b c d = 0 ∨ leviZ a b c d = 1) := by
  decide

/-- `ε^{μνρσ}` with `ε^{0123} = +1`. -/
def epsU (μ ν ρ σ : Fin 4) : ℝ := (leviZ μ ν ρ σ : ℝ)

/-- `ε_{μνρσ}`, the symbol with indices lowered by `η`: `ε_{μνρσ} = -ε^{μνρσ}`, so `ε_{0123} = -1`. -/
def epsL (μ ν ρ σ : Fin 4) : ℝ := -(leviZ μ ν ρ σ : ℝ)

/-- The diagonal of `η` as integers. -/
def etaD : Fin 4 → ℤ := ![1, -1, -1, -1]

theorem leviZ_lower_int : ∀ μ ν ρ σ : Fin 4,
    -leviZ μ ν ρ σ = etaD μ * etaD ν * etaD ρ * etaD σ * leviZ μ ν ρ σ := by decide

/-- **Lowering the Levi-Civita symbol with `η`.** `ε_{μνρσ} = η_{μμ} η_{νν} η_{ρρ} η_{σσ} ε^{μνρσ}`
(`η` is diagonal; the full contraction is `epsL_contract`). -/
theorem epsL_eq (μ ν ρ σ : Fin 4) :
    epsL μ ν ρ σ = eta μ μ * eta ν ν * eta ρ ρ * eta σ σ * epsU μ ν ρ σ := by
  have hd : ∀ i, eta i i = (etaD i : ℝ) := by
    intro i; fin_cases i <;> simp [eta, etaD]
  rw [hd, hd, hd, hd, epsL, epsU]
  exact_mod_cast leviZ_lower_int μ ν ρ σ

/-- The full contraction: `ε_{μνρσ} = Σ_{αβγδ} η_{μα} η_{νβ} η_{ργ} η_{σδ} ε^{αβγδ}`. -/
theorem epsL_contract (μ ν ρ σ : Fin 4) :
    epsL μ ν ρ σ = ∑ α, ∑ β, ∑ γ, ∑ δ, eta μ α * eta ν β * eta ρ γ * eta σ δ * epsU α β γ δ := by
  rw [epsL_eq]
  simp only [eta, Matrix.diagonal_apply]
  simp [ite_mul, Finset.sum_ite_eq]

/-- The dual tensor `(⋆F)_{μν} = (1/2) ε_{μνρσ} F^{ρσ}`. -/
noncomputable def dual (F : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν => (1 / 2) * ∑ ρ, ∑ σ, epsL μ ν ρ σ * F ρ σ

/-- `I₁(F) = -(1/2) F_{μν} F^{μν}` with `F_{μν} = (η F η)_{μν}`. -/
noncomputable def I1 (F : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -(1 / 2) * ∑ μ, ∑ ν, F μ ν * (eta * F * eta) μ ν

/-- `I₂(F) = -(1/4) F^{μν} (⋆F)_{μν}`. -/
noncomputable def I2 (F : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -(1 / 4) * ∑ μ, ∑ ν, F μ ν * dual F μ ν

/-- The Pfaffian `F₀₁F₂₃ - F₀₂F₁₃ + F₀₃F₁₂`. -/
def pf (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

/-- The electric field read from `F`: `E_i = c F^{i0}`. -/
noncomputable def Efield (c : ℝ) (F : Matrix (Fin 4) (Fin 4) ℝ) : Fin 3 → ℝ :=
  ![c * F 1 0, c * F 2 0, c * F 3 0]

/-- The magnetic field read from `F`: `B_x = F^{32}`, `B_y = F^{13}`, `B_z = F^{21}`. -/
def Bfield (F : Matrix (Fin 4) (Fin 4) ℝ) : Fin 3 → ℝ := ![F 3 2, F 1 3, F 2 1]

end Setup

section Invariants

theorem Fup_antisymm (c : ℝ) (E B : Fin 3 → ℝ) : (Fup c E B)ᵀ = -Fup c E B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fup]

/-- **First contraction.** For `c ≠ 0`: `I₁(F(E,B)) = (|E|² - c²|B|²)/c²`. -/
theorem I1_Fup {c : ℝ} (hc : c ≠ 0) (E B : Fin 3 → ℝ) :
    I1 (Fup c E B) = (E ⬝ᵥ E - c ^ 2 * (B ⬝ᵥ B)) / c ^ 2 := by
  simp only [I1, eta, Matrix.mul_apply, Fin.sum_univ_four, dotProduct, Fin.sum_univ_three]
  simp [Fup, Matrix.diagonal]
  field_simp
  ring

/-- `Σ_{μνρσ} ε^{μνρσ} A^{μν} A^{ρσ} = 8 Pf(A)` for antisymmetric `A`. -/
theorem levi_contract (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = -A) :
    ∑ μ, ∑ ν, ∑ ρ, ∑ σ, epsU μ ν ρ σ * A μ ν * A ρ σ = 8 * pf A := by
  have h : ∀ i j, A j i = -A i j := fun i j => by
    have := congrFun (congrFun hA i) j; simpa using this
  have h12 : Int.sign 12 = 1 := rfl
  simp only [Fin.sum_univ_four, epsU, leviZ]
  norm_num [h12]
  rw [h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]
  unfold pf
  ring

/-- `I₂(A) = Pf(A)` for antisymmetric `A`. -/
theorem I2_eq_pf (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = -A) : I2 A = pf A := by
  have := levi_contract A hA
  have e : I2 A = (1 / 8) * ∑ μ, ∑ ν, ∑ ρ, ∑ σ, epsU μ ν ρ σ * A μ ν * A ρ σ := by
    simp only [I2, dual, epsL, epsU, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro μ _
    apply Finset.sum_congr rfl; intro ν _
    apply Finset.sum_congr rfl; intro ρ _
    apply Finset.sum_congr rfl; intro σ _
    ring
  rw [e, this]; ring

/-- **Second contraction.** For `c ≠ 0`: `I₂(F(E,B)) = (E·B)/c`. -/
theorem I2_Fup {c : ℝ} (hc : c ≠ 0) (E B : Fin 3 → ℝ) : I2 (Fup c E B) = (E ⬝ᵥ B) / c := by
  rw [I2_eq_pf _ (Fup_antisymm c E B)]
  simp [pf, Fup, dotProduct, Fin.sum_univ_three]
  field_simp

/-- `I₂` with the indices placed the other way: `-(1/4) F_{μν} (⋆F)^{μν} = I₂(F)`, where
`F_{μν} = (ηFη)_{μν}` and `(⋆F)^{μν} = (η (⋆F) η)^{μν}`. -/
theorem I2_alt (F : Matrix (Fin 4) (Fin 4) ℝ) :
    -(1 / 4) * ∑ μ, ∑ ν, (eta * F * eta) μ ν * (eta * dual F * eta) μ ν = I2 F := by
  have he : ∀ (X : Matrix (Fin 4) (Fin 4) ℝ) μ ν, (eta * X * eta) μ ν = eta μ μ * X μ ν * eta ν ν := by
    intro X μ ν
    simp [eta, Matrix.mul_apply, Matrix.diagonal]
  have hsq : ∀ i, eta i i * eta i i = 1 := by intro i; fin_cases i <;> simp [eta]
  unfold I2
  congr 1
  apply Finset.sum_congr rfl; intro μ _
  apply Finset.sum_congr rfl; intro ν _
  rw [he, he]
  linear_combination (F μ ν * dual F μ ν * eta ν ν * eta ν ν) * hsq μ +
    (F μ ν * dual F μ ν) * hsq ν

/-- `Σ_{μν} A_{μν} X_{μν} = tr (Aᵀ X)`. -/
theorem sum_entrywise_eq_trace (A X : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ μ, ∑ ν, A μ ν * X μ ν = Matrix.trace (Aᵀ * X) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]

/-- **`I₁` is invariant under every `Λ ∈ O(1,3)`**: `I₁(Λ F Λᵀ) = I₁(F)` for every matrix `F`. -/
theorem I1_lorentz {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : IsLorentz L) (F : Matrix (Fin 4) (Fin 4) ℝ) :
    I1 (L * F * Lᵀ) = I1 F := by
  unfold I1
  rw [sum_entrywise_eq_trace, sum_entrywise_eq_trace]
  congr 1
  have hL' : Lᵀ * eta * L = eta := hL
  calc Matrix.trace ((L * F * Lᵀ)ᵀ * (eta * (L * F * Lᵀ) * eta))
      = Matrix.trace (L * (Fᵀ * (Lᵀ * eta * L) * F * Lᵀ * eta)) := by
        rw [transpose_mul, transpose_mul, transpose_transpose]
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Fᵀ * eta * F * Lᵀ * eta) * L) := by
        rw [hL', Matrix.trace_mul_comm]
    _ = Matrix.trace (Fᵀ * (eta * F * eta)) := by
        simp only [Matrix.mul_assoc]
        first | rw [hL'] | rw [← Matrix.mul_assoc Lᵀ eta L, hL']

/-- The `4 × 4` determinant, expanded along the first row. -/
theorem det4 (A : Matrix (Fin 4) (Fin 4) ℝ) : A.det =
    A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3
      + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
    - A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3
      + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
    + A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3
      + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
    - A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2
      + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_three, submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

/-- `Pf(Λ A Λᵀ) = det Λ · Pf(A)` for every `Λ` and antisymmetric `A`. -/
theorem pf_congr (L A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = -A) :
    pf (L * A * Lᵀ) = L.det * pf A := by
  have h : ∀ i j, A j i = -A i j := fun i j => by
    have := congrFun (congrFun hA i) j; simpa using this
  have h00 : A 0 0 = 0 := by have := h 0 0; linarith
  have h11 : A 1 1 = 0 := by have := h 1 1; linarith
  have h22 : A 2 2 = 0 := by have := h 2 2; linarith
  have h33 : A 3 3 = 0 := by have := h 3 3; linarith
  rw [det4]
  simp only [pf, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, h00, h11, h22, h33,
    h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]
  ring

theorem congr_antisymm (L A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = -A) :
    (L * A * Lᵀ)ᵀ = -(L * A * Lᵀ) := by
  rw [transpose_mul, transpose_mul, transpose_transpose, hA]
  simp [Matrix.mul_assoc]

/-- **`I₂` is a pseudoscalar**: `I₂(Λ A Λᵀ) = det Λ · I₂(A)` for every `Λ` and antisymmetric `A`. -/
theorem I2_transform (L A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = -A) :
    I2 (L * A * Lᵀ) = L.det * I2 A := by
  rw [I2_eq_pf _ (congr_antisymm L A hA), I2_eq_pf _ hA, pf_congr L A hA]

theorem det_eta : eta.det = -1 := by
  simp [eta, Matrix.det_diagonal, Fin.prod_univ_four]

/-- Every Lorentz transformation has `(det Λ)² = 1`. -/
theorem lorentz_det {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : IsLorentz L) : L.det ^ 2 = 1 := by
  have := congrArg Matrix.det hL
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_eta] at this
  linear_combination -this

/-- Reading the fields back: `E(F(E,B)) = E` and `B(F(E,B)) = B` for `c ≠ 0`. -/
theorem fields_Fup {c : ℝ} (hc : c ≠ 0) (E B : Fin 3 → ℝ) :
    Efield c (Fup c E B) = E ∧ Bfield (Fup c E B) = B := by
  constructor
  · ext i; fin_cases i <;> simp [Efield, Fup] <;> field_simp
  · ext i; fin_cases i <;> simp [Bfield, Fup]

/-- Every antisymmetric `F` is the field tensor of its own fields: `F = F(E(F), B(F))`, `c ≠ 0`. -/
theorem Fup_fields {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = -A) :
    Fup c (Efield c A) (Bfield A) = A := by
  have h : ∀ i j, A j i = -A i j := fun i j => by
    have := congrFun (congrFun hA i) j; simpa using this
  have h00 : A 0 0 = 0 := by have := h 0 0; linarith
  have h11 : A 1 1 = 0 := by have := h 1 1; linarith
  have h22 : A 2 2 = 0 := by have := h 2 2; linarith
  have h33 : A 3 3 = 0 := by have := h 3 3; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fup, Efield, Bfield, h00, h11, h22, h33, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3] <;>
    (try field_simp)

end Invariants

section Fields

/-- The electric field in the frame `Λ`: read from `F' = Λ F Λᵀ`. -/
noncomputable def Eprime (c : ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ) (E B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Efield c (L * Fup c E B * Lᵀ)

/-- The magnetic field in the frame `Λ`: read from `F' = Λ F Λᵀ`. -/
noncomputable def Bprime (c : ℝ) (L : Matrix (Fin 4) (Fin 4) ℝ) (E B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Bfield (L * Fup c E B * Lᵀ)

/-- `F' = Λ F Λᵀ` is the field tensor of `E' , B'`. -/
theorem Fup_prime {c : ℝ} (hc : c ≠ 0) (L : Matrix (Fin 4) (Fin 4) ℝ) (E B : Fin 3 → ℝ) :
    Fup c (Eprime c L E B) (Bprime c L E B) = L * Fup c E B * Lᵀ :=
  Fup_fields hc _ (congr_antisymm L _ (Fup_antisymm c E B))

/-- **`|E|² - c²|B|²` is Lorentz invariant** (every `Λ ∈ O(1,3)`, `c ≠ 0`). -/
theorem EB_square_invariant {c : ℝ} (hc : c ≠ 0) {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : IsLorentz L)
    (E B : Fin 3 → ℝ) :
    Eprime c L E B ⬝ᵥ Eprime c L E B - c ^ 2 * (Bprime c L E B ⬝ᵥ Bprime c L E B) =
      E ⬝ᵥ E - c ^ 2 * (B ⬝ᵥ B) := by
  have h := I1_lorentz hL (Fup c E B)
  rw [← Fup_prime hc, I1_Fup hc, I1_Fup hc] at h
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp at h
  linarith

/-- **`E·B` is a pseudoscalar**: `E'·B' = det Λ · (E·B)` for every `Λ` (`c ≠ 0`). -/
theorem EdotB_transform {c : ℝ} (hc : c ≠ 0) (L : Matrix (Fin 4) (Fin 4) ℝ) (E B : Fin 3 → ℝ) :
    Eprime c L E B ⬝ᵥ Bprime c L E B = L.det * (E ⬝ᵥ B) := by
  have h := I2_transform L (Fup c E B) (Fup_antisymm c E B)
  rw [← Fup_prime hc, I2_Fup hc, I2_Fup hc] at h
  field_simp at h
  linarith

/-- **`E·B` is invariant under `SO(1,3)`**: if `Λ` is Lorentz with `det Λ = 1`, `E'·B' = E·B`. -/
theorem EdotB_invariant {c : ℝ} (hc : c ≠ 0) {L : Matrix (Fin 4) (Fin 4) ℝ} (hdet : L.det = 1)
    (E B : Fin 3 → ℝ) : Eprime c L E B ⬝ᵥ Bprime c L E B = E ⬝ᵥ B := by
  rw [EdotB_transform hc, hdet, one_mul]

/-- **Parity** `P = diag(1, -1, -1, -1)` (as a matrix, the same as `η`): `P` is Lorentz with
`det P = -1`, `E' = -E`, `B' = B`, so `E'·B' = -(E·B)` (for `c ≠ 0`). -/
theorem parity {c : ℝ} (hc : c ≠ 0) (E B : Fin 3 → ℝ) :
    IsLorentz eta ∧ eta.det = -1 ∧ Eprime c eta E B = -E ∧ Bprime c eta E B = B ∧
    Eprime c eta E B ⬝ᵥ Bprime c eta E B = -(E ⬝ᵥ B) := by
  have hL : IsLorentz eta := by
    unfold IsLorentz eta
    rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp
  have hE : Eprime c eta E B = -E := by
    ext i; fin_cases i <;>
      simp [Eprime, Efield, eta, Fup, Matrix.mul_apply, Matrix.diagonal] <;>
      field_simp
  have hB : Bprime c eta E B = B := by
    ext i; fin_cases i <;>
      simp [Bprime, Bfield, eta, Fup, Matrix.mul_apply, Matrix.diagonal]
  refine ⟨hL, det_eta, hE, hB, ?_⟩
  rw [hE, hB, neg_dotProduct]

/-- The Lorentz factor `γ = 1/√(1 - β²)`. -/
noncomputable def gam (β : ℝ) : ℝ := 1 / Real.sqrt (1 - β ^ 2)

theorem gam_sq {β : ℝ} (hβ : |β| < 1) : gam β ^ 2 * (1 - β ^ 2) = 1 := by
  have h : 0 < 1 - β ^ 2 := by
    have := sq_lt_one_iff_abs_lt_one β |>.2 hβ
    linarith
  unfold gam
  rw [div_pow, Real.sq_sqrt h.le]
  field_simp

/-- The boost along `x` with velocity `v = β c`. -/
noncomputable def boostX (β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![gam β, -(gam β * β), 0, 0;
     -(gam β * β), gam β, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- **Explicit boost.** For `|β| < 1` the boost is Lorentz with `det = 1`, and the fields in the
moving frame are `E' = (E_x, γ (E_y - β c B_z), γ (E_z + β c B_y))`,
`B' = (B_x, γ (B_y + β E_z / c), γ (B_z - β E_y / c))`. -/
theorem boostX_props {c β : ℝ} (hc : c ≠ 0) (hβ : |β| < 1) (E B : Fin 3 → ℝ) :
    IsLorentz (boostX β) ∧ (boostX β).det = 1 ∧
    Eprime c (boostX β) E B = ![E 0, gam β * (E 1 - β * c * B 2), gam β * (E 2 + β * c * B 1)] ∧
    Bprime c (boostX β) E B = ![B 0, gam β * (B 1 + β * E 2 / c), gam β * (B 2 - β * E 1 / c)] := by
  have hg := gam_sq hβ
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsLorentz
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boostX, eta, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;>
      first | ring1 | linear_combination hg | linear_combination (-1 : ℝ) * hg
  · rw [det4]
    simp [boostX]
    linear_combination hg
  · ext i; fin_cases i <;>
      simp [Eprime, Efield, boostX, Fup, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp <;>
      first | ring1 | linear_combination (E 0) * hg
  · ext i; fin_cases i <;>
      simp [Bprime, Bfield, boostX, Fup, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp <;> ring

/-- `c √y < √x ⟺ c² y < x` for `y ≥ 0`, `c > 0`. -/
theorem sqrt_gt_iff {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 < c) :
    c * Real.sqrt y < Real.sqrt x ↔ c ^ 2 * y < x := by
  rw [show c * Real.sqrt y = Real.sqrt (c ^ 2 * y) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]]
  exact Real.sqrt_lt_sqrt_iff (by positivity)

/-- **Physical consequences, every frame `Λ ∈ O(1,3)`, `c > 0`.** `E·B = 0` iff `E'·B' = 0`;
`c |B| < |E|` (with `|v| = √(v·v)`) iff `c |B'| < |E'|`; `c² B·B = E·E` iff `c² B'·B' = E'·E'`;
`E·E < c² B·B` iff `E'·E' < c² B'·B'`; a null field (`E·B = 0`, `E·E = c² B·B`) has `I₁ = I₂ = 0`
for the transformed tensor `Λ F Λᵀ`. -/
theorem lorentz_consequences {c : ℝ} (hc : 0 < c) {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : IsLorentz L)
    (E B : Fin 3 → ℝ) :
    (E ⬝ᵥ B = 0 ↔ Eprime c L E B ⬝ᵥ Bprime c L E B = 0) ∧
    (c * Real.sqrt (B ⬝ᵥ B) < Real.sqrt (E ⬝ᵥ E) ↔
      c * Real.sqrt (Bprime c L E B ⬝ᵥ Bprime c L E B) <
        Real.sqrt (Eprime c L E B ⬝ᵥ Eprime c L E B)) ∧
    (c ^ 2 * (B ⬝ᵥ B) = E ⬝ᵥ E ↔
      c ^ 2 * (Bprime c L E B ⬝ᵥ Bprime c L E B) = Eprime c L E B ⬝ᵥ Eprime c L E B) ∧
    (E ⬝ᵥ E < c ^ 2 * (B ⬝ᵥ B) ↔
      Eprime c L E B ⬝ᵥ Eprime c L E B < c ^ 2 * (Bprime c L E B ⬝ᵥ Bprime c L E B)) ∧
    (E ⬝ᵥ B = 0 → E ⬝ᵥ E = c ^ 2 * (B ⬝ᵥ B) →
      I1 (L * Fup c E B * Lᵀ) = 0 ∧ I2 (L * Fup c E B * Lᵀ) = 0) := by
  have hc0 := hc.ne'
  have hinv := EB_square_invariant hc0 hL E B
  have hdot := EdotB_transform hc0 L E B
  have hdet := lorentz_det hL
  have hdet0 : L.det ≠ 0 := by intro h; rw [h] at hdet; norm_num at hdet
  have hnn : ∀ v : Fin 3 → ℝ, 0 ≤ v ⬝ᵥ v := fun v => by
    simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hdot]; constructor
    · intro h; rw [h, mul_zero]
    · intro h; exact (mul_eq_zero.1 h).resolve_left hdet0
  · rw [sqrt_gt_iff (hnn _) hc, sqrt_gt_iff (hnn _) hc]
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · intro h1 h2
    constructor
    · rw [I1_lorentz hL, I1_Fup hc0, h2]; ring
    · rw [I2_transform L _ (Fup_antisymm c E B), I2_Fup hc0, h1]; simp

/-- **Functional independence of the invariants.** For `c > 0`, `(E, B) ↦ (I₁, I₂)` maps onto
`ℝ²`; hence neither invariant is a function of the other. -/
theorem invariants_independent {c : ℝ} (hc : 0 < c) :
    (∀ a b : ℝ, ∃ E B : Fin 3 → ℝ, I1 (Fup c E B) = a ∧ I2 (Fup c E B) = b) ∧
    (¬ ∃ g : ℝ → ℝ, ∀ E B : Fin 3 → ℝ, I2 (Fup c E B) = g (I1 (Fup c E B))) ∧
    (¬ ∃ g : ℝ → ℝ, ∀ E B : Fin 3 → ℝ, I1 (Fup c E B) = g (I2 (Fup c E B))) := by
  have hc0 := hc.ne'
  have surj : ∀ a b : ℝ, ∃ E B : Fin 3 → ℝ, I1 (Fup c E B) = a ∧ I2 (Fup c E B) = b := by
    intro a b
    set t : ℝ := 1 + |a| + |b| with ht
    have ht1 : 1 ≤ t := by rw [ht]; linarith [abs_nonneg a, abs_nonneg b]
    have ht0 : 0 < t := by linarith
    have hq : 0 ≤ t ^ 2 - b ^ 2 / t ^ 2 - a := by
      have h1 : b ^ 2 / t ^ 2 ≤ b ^ 2 := div_le_self (sq_nonneg b) (by nlinarith)
      have h2 : a ≤ |a| := le_abs_self a
      have h3 : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
      nlinarith [abs_nonneg a, abs_nonneg b]
    refine ⟨![c * t, 0, 0], ![b / t, Real.sqrt (t ^ 2 - b ^ 2 / t ^ 2 - a), 0], ?_, ?_⟩
    · rw [I1_Fup hc0]
      simp only [dotProduct, Fin.sum_univ_three]
      simp [Real.mul_self_sqrt hq]
      field_simp
      ring
    · rw [I2_Fup hc0]
      simp [dotProduct, Fin.sum_univ_three]
      field_simp
  refine ⟨surj, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    obtain ⟨E0, B0, h01, h02⟩ := surj 0 0
    obtain ⟨E1, B1, h11, h12⟩ := surj 0 1
    have := hg E0 B0; have := hg E1 B1
    simp_all
  · rintro ⟨g, hg⟩
    obtain ⟨E0, B0, h01, h02⟩ := surj 0 0
    obtain ⟨E1, B1, h11, h12⟩ := surj 1 0
    have := hg E0 B0; have := hg E1 B1
    simp_all

end Fields

/-- **E-0087 flagship: the two Lorentz invariants of the electromagnetic field.**
On `3+1` Minkowski space (`x⁰ = c t`, `η = diag(1, -1, -1, -1)`), with the contravariant field
tensor `F^{μν}(E, B)`, the Levi-Civita symbol `ε^{μνρσ}` (`ε^{0123} = 1`), `ε_{μνρσ}` its
`η`-lowering, the dual `(⋆F)_{μν} = (1/2) ε_{μνρσ} F^{ρσ}`, `I₁ = -(1/2) F_{μν}F^{μν}` and
`I₂ = -(1/4) F^{μν}(⋆F)_{μν}`, each item with its own hypotheses:
(0) `leviZ` is the totally antisymmetric symbol with `ε^{0123} = 1`, and `ε_{μνρσ}` equals both
`η_{μμ}η_{νν}η_{ρρ}η_{σσ} ε^{μνρσ}` and the full contraction with four `η`;
(1) for `c > 0`: `F(E, B)` is antisymmetric, `I₁(F) = (|E|² - c²|B|²)/c²`, `I₂(F) = (E·B)/c`;
(2) for every `F`: `-(1/4) F_{μν}(⋆F)^{μν} = I₂(F)`; (3) for `c > 0`: every antisymmetric tensor is
`F(E, B)` of its own fields; (4) for `Λᵀ η Λ = η`: `(det Λ)² = 1` and `I₁(ΛFΛᵀ) = I₁(F)` for every
`F`; (5) for every `Λ` and antisymmetric `F`: `I₂(ΛFΛᵀ) = det Λ · I₂(F)`; (6) for `c > 0` and every
`Λ`: `|E'|² - c²|B'|² = |E|² - c²|B|²` when `Λ` is Lorentz, `E'·B' = det Λ (E·B)`, and
`E'·B' = E·B` when `det Λ = 1`; (7) for `c > 0`, parity `P = η`: `P` is Lorentz, `det P = -1`,
`E' = -E`, `B' = B`, `E'·B' = -(E·B)`; (8) for `c > 0`, `|β| < 1`: the `x`-boost is Lorentz with
`det = 1` and the explicit field formulas; (9) for `c > 0` and Lorentz `Λ`: `E·B = 0`, `c|B| < |E|`,
`c²B·B = E·E` and `E·E < c²B·B` are each frame-independent, and null fields have
`I₁ = I₂ = 0` after the transformation; (10) for `c > 0`: `(I₁, I₂)` maps onto `ℝ²`, and neither
invariant is a function of the other. -/
theorem E0087_electromagnetic_lorentz_invariants_complete :
    ((leviZ 0 1 2 3 = 1 ∧
      (∀ a b c d : Fin 4, leviZ b a c d = -leviZ a b c d) ∧
      (∀ a b c d : Fin 4, leviZ a c b d = -leviZ a b c d) ∧
      (∀ a b c d : Fin 4, leviZ a b d c = -leviZ a b c d) ∧
      (∀ a b c d : Fin 4, (a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) → leviZ a b c d = 0) ∧
      (∀ a b c d : Fin 4, leviZ a b c d = -1 ∨ leviZ a b c d = 0 ∨ leviZ a b c d = 1)) ∧
      (∀ μ ν ρ σ : Fin 4, epsL μ ν ρ σ = eta μ μ * eta ν ν * eta ρ ρ * eta σ σ * epsU μ ν ρ σ) ∧
      (∀ μ ν ρ σ : Fin 4, epsL μ ν ρ σ =
        ∑ α, ∑ β, ∑ γ, ∑ δ, eta μ α * eta ν β * eta ρ γ * eta σ δ * epsU α β γ δ)) ∧
    (∀ c : ℝ, 0 < c → ∀ E B : Fin 3 → ℝ, (Fup c E B)ᵀ = -Fup c E B ∧
      I1 (Fup c E B) = (E ⬝ᵥ E - c ^ 2 * (B ⬝ᵥ B)) / c ^ 2 ∧ I2 (Fup c E B) = (E ⬝ᵥ B) / c) ∧
    (∀ F : Matrix (Fin 4) (Fin 4) ℝ,
      -(1 / 4) * ∑ μ, ∑ ν, (eta * F * eta) μ ν * (eta * dual F * eta) μ ν = I2 F) ∧
    (∀ c : ℝ, 0 < c → ∀ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ = -A → Fup c (Efield c A) (Bfield A) = A) ∧
    (∀ L : Matrix (Fin 4) (Fin 4) ℝ, IsLorentz L → L.det ^ 2 = 1 ∧
      ∀ F : Matrix (Fin 4) (Fin 4) ℝ, I1 (L * F * Lᵀ) = I1 F) ∧
    (∀ L A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ = -A → I2 (L * A * Lᵀ) = L.det * I2 A) ∧
    (∀ c : ℝ, 0 < c → ∀ L : Matrix (Fin 4) (Fin 4) ℝ, ∀ E B : Fin 3 → ℝ,
      (IsLorentz L → Eprime c L E B ⬝ᵥ Eprime c L E B - c ^ 2 * (Bprime c L E B ⬝ᵥ Bprime c L E B) =
        E ⬝ᵥ E - c ^ 2 * (B ⬝ᵥ B)) ∧
      Eprime c L E B ⬝ᵥ Bprime c L E B = L.det * (E ⬝ᵥ B) ∧
      (L.det = 1 → Eprime c L E B ⬝ᵥ Bprime c L E B = E ⬝ᵥ B)) ∧
    (∀ c : ℝ, 0 < c → ∀ E B : Fin 3 → ℝ,
      IsLorentz eta ∧ eta.det = -1 ∧ Eprime c eta E B = -E ∧ Bprime c eta E B = B ∧
      Eprime c eta E B ⬝ᵥ Bprime c eta E B = -(E ⬝ᵥ B)) ∧
    (∀ c β : ℝ, 0 < c → |β| < 1 → ∀ E B : Fin 3 → ℝ,
      IsLorentz (boostX β) ∧ (boostX β).det = 1 ∧
      Eprime c (boostX β) E B = ![E 0, gam β * (E 1 - β * c * B 2), gam β * (E 2 + β * c * B 1)] ∧
      Bprime c (boostX β) E B = ![B 0, gam β * (B 1 + β * E 2 / c), gam β * (B 2 - β * E 1 / c)]) ∧
    (∀ c : ℝ, 0 < c → ∀ L : Matrix (Fin 4) (Fin 4) ℝ, IsLorentz L → ∀ E B : Fin 3 → ℝ,
      (E ⬝ᵥ B = 0 ↔ Eprime c L E B ⬝ᵥ Bprime c L E B = 0) ∧
      (c * Real.sqrt (B ⬝ᵥ B) < Real.sqrt (E ⬝ᵥ E) ↔
        c * Real.sqrt (Bprime c L E B ⬝ᵥ Bprime c L E B) <
          Real.sqrt (Eprime c L E B ⬝ᵥ Eprime c L E B)) ∧
      (c ^ 2 * (B ⬝ᵥ B) = E ⬝ᵥ E ↔
        c ^ 2 * (Bprime c L E B ⬝ᵥ Bprime c L E B) = Eprime c L E B ⬝ᵥ Eprime c L E B) ∧
      (E ⬝ᵥ E < c ^ 2 * (B ⬝ᵥ B) ↔
        Eprime c L E B ⬝ᵥ Eprime c L E B < c ^ 2 * (Bprime c L E B ⬝ᵥ Bprime c L E B)) ∧
      (E ⬝ᵥ B = 0 → E ⬝ᵥ E = c ^ 2 * (B ⬝ᵥ B) →
        I1 (L * Fup c E B * Lᵀ) = 0 ∧ I2 (L * Fup c E B * Lᵀ) = 0)) ∧
    (∀ c : ℝ, 0 < c →
      (∀ a b : ℝ, ∃ E B : Fin 3 → ℝ, I1 (Fup c E B) = a ∧ I2 (Fup c E B) = b) ∧
      (¬ ∃ g : ℝ → ℝ, ∀ E B : Fin 3 → ℝ, I2 (Fup c E B) = g (I1 (Fup c E B))) ∧
      (¬ ∃ g : ℝ → ℝ, ∀ E B : Fin 3 → ℝ, I1 (Fup c E B) = g (I2 (Fup c E B)))) :=
  ⟨⟨leviZ_props, epsL_eq, epsL_contract⟩,
   fun _ hc E B => ⟨Fup_antisymm _ E B, I1_Fup hc.ne' E B, I2_Fup hc.ne' E B⟩,
   I2_alt,
   fun _ hc A hA => Fup_fields hc.ne' A hA,
   fun _ hL => ⟨lorentz_det hL, I1_lorentz hL⟩,
   fun L A hA => I2_transform L A hA,
   fun _ hc L E B => ⟨fun hL => EB_square_invariant hc.ne' hL E B, EdotB_transform hc.ne' L E B,
     fun hd => EdotB_invariant hc.ne' hd E B⟩,
   fun _ hc E B => parity hc.ne' E B,
   fun _ _ hc hβ E B => boostX_props hc.ne' hβ E B,
   fun _ hc _ hL E B => lorentz_consequences hc hL E B,
   fun _ hc => invariants_independent hc⟩

end W22E0087

/-! # E-0024: gauge freedom of the electromagnetic potentials -/

namespace W22E0024

open Filter Topology Metric MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Calculus

/-- Partial derivative `∂_μ f (x)`: the derivative of `f` at `x` applied to the basis vector
`e_μ` (Mathlib's `fderiv`, which is `0` where `f` is not differentiable). -/
noncomputable def pd (f : (ι → ℝ) → ℝ) (μ : ι) (x : ι → ℝ) : ℝ := fderiv ℝ f x (Pi.single μ 1)

theorem pd_add {f g : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (μ : ι) : pd (fun y => f y + g y) μ x = pd f μ x + pd g μ x := by
  unfold pd; rw [fderiv_fun_add hf hg]; rfl

theorem pd_sub {f g : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (μ : ι) : pd (fun y => f y - g y) μ x = pd f μ x - pd g μ x := by
  unfold pd; rw [fderiv_fun_sub hf hg]; rfl

theorem pd_neg (f : (ι → ℝ) → ℝ) (x : ι → ℝ) (μ : ι) : pd (fun y => -f y) μ x = -pd f μ x := by
  unfold pd; rw [fderiv_fun_neg]; rfl

/-- `Df(x) v = Σ_μ v_μ ∂_μ f(x)`. -/
theorem fderiv_eq_sum (f : (ι → ℝ) → ℝ) (x v : ι → ℝ) :
    fderiv ℝ f x v = ∑ μ, v μ * pd f μ x := by
  have hv : v = ∑ μ, v μ • (Pi.single μ (1 : ℝ) : ι → ℝ) := by
    ext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, pd]

theorem hasFDerivAt_pd {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (μ : ι) (x : ι → ℝ) :
    HasFDerivAt (fun y => pd f μ y)
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single μ (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 := (h1.differentiable (by norm_num) x).hasFDerivAt
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single μ (1 : ℝ))).hasFDerivAt.comp x h2

theorem differentiable_pd {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (μ : ι) :
    Differentiable ℝ (fun y => pd f μ y) := fun x => (hasFDerivAt_pd hf μ x).differentiableAt

/-- **Schwarz.** For `C²` `f`, `∂_μ ∂_ν f = ∂_ν ∂_μ f`. -/
theorem pd_pd_symm {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (μ ν : ι) (x : ι → ℝ) :
    pd (fun y => pd f ν y) μ x = pd (fun y => pd f μ y) ν x := by
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  show fderiv ℝ (fun y => pd f ν y) x (Pi.single μ 1) = fderiv ℝ (fun y => pd f μ y) x (Pi.single ν 1)
  rw [(hasFDerivAt_pd hf ν x).fderiv, (hasFDerivAt_pd hf μ x).fderiv]
  exact hs _ _

end Calculus

section Poincare

/-- The radial integrand `g(x, s) = Σ_μ a_μ(s x) x_μ`. -/
noncomputable def gI (a : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (s : ℝ) : ℝ := ∑ μ, a μ (s • x) * x μ

/-- **The radial homotopy potential** `χ(x) = ∫₀¹ Σ_μ a_μ(s x) x_μ ds`. -/
noncomputable def chiP (a : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := ∫ s in (0 : ℝ)..1, gI a x s

/-- The `x`-derivative of the integrand. -/
noncomputable def gD (a : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (s : ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ μ, (a μ (s • x) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) μ +
    x μ • (fderiv ℝ (a μ) (s • x)).comp (s • ContinuousLinearMap.id ℝ (ι → ℝ)))

omit [DecidableEq ι] in
theorem hasFDerivAt_gI {a : ι → (ι → ℝ) → ℝ} (ha : ∀ μ, Differentiable ℝ (a μ)) (x : ι → ℝ)
    (s : ℝ) : HasFDerivAt (fun y => gI a y s) (gD a x s) x := by
  unfold gI gD
  apply HasFDerivAt.fun_sum
  intro μ _
  have h1 : HasFDerivAt (fun y : ι → ℝ => a μ (s • y))
      ((fderiv ℝ (a μ) (s • x)).comp (s • ContinuousLinearMap.id ℝ (ι → ℝ))) x :=
    (ha μ (s • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul s)
  have h2 : HasFDerivAt (fun y : ι → ℝ => y μ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) μ) x :=
    hasFDerivAt_apply μ x
  exact h1.mul h2

theorem gD_apply_single {a : ι → (ι → ℝ) → ℝ} (x : ι → ℝ) (s : ℝ) (ν : ι) :
    gD a x s (Pi.single ν 1) = a ν (s • x) + s * ∑ μ, x μ * pd (a μ) ν (s • x) := by
  simp only [gD, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_id', id_eq,
    map_smul, Finset.sum_add_distrib, Finset.mul_sum, pd]
  congr 1
  · simp [Pi.single_apply]
  · apply Finset.sum_congr rfl; intro μ _; ring

omit [DecidableEq ι] in
/-- Continuity of `(x, s) ↦ gD a x s` for `C¹` coefficients. -/
theorem continuous_gD {a : ι → (ι → ℝ) → ℝ} (ha : ∀ μ, ContDiff ℝ 1 (a μ)) :
    Continuous (fun p : (ι → ℝ) × ℝ => gD a p.1 p.2) := by
  unfold gD
  have hc : ∀ μ, Continuous (fderiv ℝ (a μ)) := fun μ => (ha μ).continuous_fderiv (by norm_num)
  apply continuous_finset_sum
  intro μ _
  apply Continuous.add
  · exact ((ha μ).continuous.comp (continuous_snd.smul continuous_fst)).smul continuous_const
  · apply Continuous.smul ((continuous_apply μ).comp continuous_fst)
    exact ((hc μ).comp (continuous_snd.smul continuous_fst)).clm_comp
      (continuous_snd.smul continuous_const)

omit [DecidableEq ι] in
theorem continuous_gI {a : ι → (ι → ℝ) → ℝ} (ha : ∀ μ, Continuous (a μ)) :
    Continuous (fun p : (ι → ℝ) × ℝ => gI a p.1 p.2) := by
  unfold gI
  apply continuous_finset_sum
  intro μ _
  exact ((ha μ).comp (continuous_snd.smul continuous_fst)).mul
    ((continuous_apply μ).comp continuous_fst)

omit [DecidableEq ι] in
/-- **Differentiation under the integral.** For `C¹` coefficients, `χ` has derivative
`∫₀¹ gD a x s ds` at every `x`. -/
theorem hasFDerivAt_chiP {a : ι → (ι → ℝ) → ℝ} (ha : ∀ μ, ContDiff ℝ 1 (a μ)) (x₀ : ι → ℝ) :
    HasFDerivAt (chiP a) (∫ s in (0 : ℝ)..1, gD a x₀ s) x₀ := by
  have hd : ∀ μ, Differentiable ℝ (a μ) := fun μ => (ha μ).differentiable (by norm_num)
  have hcD := continuous_gD ha
  have hcI := continuous_gI (fun μ => (ha μ).continuous)
  -- a uniform bound for `‖gD a x s‖` on `closedBall x₀ 1 × [0, 1]`
  have hK : IsCompact (closedBall x₀ 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcD.continuousOn
  unfold chiP
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (ε := 1) one_pos
  · exact Eventually.of_forall fun x =>
      (hcI.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
  · exact (hcI.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable _ _
  · exact (hcD.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun s hs x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    exact hC (x, s) ⟨ball_subset_closedBall hx, ⟨hs.1.le, hs.2⟩⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun s _ x _ => hasFDerivAt_gI hd x s

/-- **The Poincaré lemma on all of `ℝ^n`.** If every `a_μ` is `C¹` and
`∂_μ a_ν = ∂_ν a_μ` everywhere, the radial potential `χ(x) = ∫₀¹ Σ_μ a_μ(s x) x_μ ds` is `C²` and
`∂_μ χ = a_μ` everywhere. -/
theorem poincare {a : ι → (ι → ℝ) → ℝ} (ha : ∀ μ, ContDiff ℝ 1 (a μ))
    (hclosed : ∀ μ ν x, pd (a ν) μ x = pd (a μ) ν x) :
    (∀ ν x, pd (chiP a) ν x = a ν x) ∧ ContDiff ℝ 2 (chiP a) := by
  have hd : ∀ μ, Differentiable ℝ (a μ) := fun μ => (ha μ).differentiable (by norm_num)
  have hcD := continuous_gD ha
  have hpd : ∀ ν x, pd (chiP a) ν x = a ν x := by
    intro ν x
    unfold pd
    rw [(hasFDerivAt_chiP ha x).fderiv]
    have hint : IntervalIntegrable (fun s => gD a x s) volume 0 1 :=
      (hcD.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable _ _
    rw [ContinuousLinearMap.intervalIntegral_apply hint]
    simp only [gD_apply_single]
    -- the integrand is `d/ds (s a_ν(s x))`
    have hderiv : ∀ s, HasDerivAt (fun s => s * a ν (s • x))
        (a ν (s • x) + s * ∑ μ, x μ * pd (a μ) ν (s • x)) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => s • x) x s := by
        simpa using (hasDerivAt_id s).smul_const x
      have h2 := (hd ν (s • x)).hasFDerivAt.comp_hasDerivAt s h1
      have h3 := (hasDerivAt_id s).mul h2
      convert h3 using 1
      simp only [id, one_mul, Function.comp_apply]
      rw [fderiv_eq_sum]
      congr 1
      congr 1
      apply Finset.sum_congr rfl; intro μ _
      rw [hclosed]
    have hcont : Continuous (fun s => a ν (s • x) + s * ∑ μ, x μ * pd (a μ) ν (s • x)) := by
      have hc : ∀ μ, Continuous (fderiv ℝ (a μ)) := fun μ => (ha μ).continuous_fderiv (by norm_num)
      apply Continuous.add ((ha ν).continuous.comp (continuous_id.smul continuous_const))
      apply continuous_id.mul
      apply continuous_finset_sum; intro μ _
      apply continuous_const.mul
      unfold pd
      exact ((hc μ).comp (continuous_id.smul continuous_const)).clm_apply continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont.intervalIntegrable _ _)]
    simp
  refine ⟨hpd, ?_⟩
  -- `C²`: the derivative is `x ↦ Σ_ν a_ν(x) • proj_ν`, which is `C¹`
  have hdiff : Differentiable ℝ (chiP a) := fun x => (hasFDerivAt_chiP ha x).differentiableAt
  have hfd : fderiv ℝ (chiP a) = fun x => ∑ ν, a ν x • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => ℝ) ν := by
    funext x
    ext v
    rw [fderiv_eq_sum]
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hpd]
    apply Finset.sum_congr rfl; intro ν _; ring
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨hdiff, by simp, ?_⟩
  rw [hfd]
  exact ContDiff.sum fun ν _ => (ha ν).smul contDiff_const

end Poincare

section Covariant

/-- The field strength `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` of a covariant potential `A_μ`. -/
noncomputable def Fs (A : ι → (ι → ℝ) → ℝ) (μ ν : ι) (x : ι → ℝ) : ℝ := pd (A ν) μ x - pd (A μ) ν x

/-- The gauge transform `A'_μ = A_μ + ∂_μ χ`. -/
noncomputable def gaugeC (A : ι → (ι → ℝ) → ℝ) (χ : (ι → ℝ) → ℝ) : ι → (ι → ℝ) → ℝ :=
  fun μ x => A μ x + pd χ μ x

/-- **Gauge invariance of `F`.** For differentiable `A_μ` and every `C²` gauge function `χ`,
`F(A + dχ) = F(A)`. -/
theorem Fs_gauge {A : ι → (ι → ℝ) → ℝ} (hA : ∀ μ, Differentiable ℝ (A μ)) {χ : (ι → ℝ) → ℝ}
    (hχ : ContDiff ℝ 2 χ) (μ ν : ι) (x : ι → ℝ) : Fs (gaugeC A χ) μ ν x = Fs A μ ν x := by
  unfold Fs gaugeC
  rw [pd_add (hA ν x) (differentiable_pd hχ ν x), pd_add (hA μ x) (differentiable_pd hχ μ x),
    pd_pd_symm hχ μ ν x]
  ring

/-- **Bianchi identity** (the homogeneous Maxwell equations): for `C²` `A_μ`,
`∂_λ F_{μν} + ∂_μ F_{νλ} + ∂_ν F_{λμ} = 0`. -/
theorem bianchi {A : ι → (ι → ℝ) → ℝ} (hA : ∀ μ, ContDiff ℝ 2 (A μ)) (l m n : ι) (x : ι → ℝ) :
    pd (Fs A m n) l x + pd (Fs A n l) m x + pd (Fs A l m) n x = 0 := by
  have d : ∀ μ ν, DifferentiableAt ℝ (fun y => pd (A μ) ν y) x :=
    fun μ ν => differentiable_pd (hA μ) ν x
  unfold Fs
  rw [pd_sub (d n m) (d m n), pd_sub (d l n) (d n l), pd_sub (d m l) (d l m),
    pd_pd_symm (hA n) l m, pd_pd_symm (hA m) l n, pd_pd_symm (hA l) m n]
  ring

/-- `F(A₂) - F(A₁) = F(A₂ - A₁)` for differentiable potentials. -/
theorem Fs_sub {A₁ A₂ : ι → (ι → ℝ) → ℝ} (h₁ : ∀ μ, Differentiable ℝ (A₁ μ))
    (h₂ : ∀ μ, Differentiable ℝ (A₂ μ)) (μ ν : ι) (x : ι → ℝ) :
    Fs (fun μ y => A₂ μ y - A₁ μ y) μ ν x = Fs A₂ μ ν x - Fs A₁ μ ν x := by
  unfold Fs
  rw [pd_sub (h₂ ν x) (h₁ ν x), pd_sub (h₂ μ x) (h₁ μ x)]
  ring

/-- **The kernel of `A ↦ F` is exactly the gauge transformations** (on all of `ℝ^n`). For `C¹`
potentials `A₁, A₂`: `F(A₁) = F(A₂)` everywhere iff there is a `C²` function `χ` with
`A₂ = A₁ + dχ`; one such `χ` is the radial integral `∫₀¹ Σ_μ (A₂ - A₁)_μ(s x) x_μ ds`. -/
theorem gauge_kernel {A₁ A₂ : ι → (ι → ℝ) → ℝ} (h₁ : ∀ μ, ContDiff ℝ 1 (A₁ μ))
    (h₂ : ∀ μ, ContDiff ℝ 1 (A₂ μ)) :
    (∀ μ ν x, Fs A₁ μ ν x = Fs A₂ μ ν x) ↔
      ∃ χ : (ι → ℝ) → ℝ, ContDiff ℝ 2 χ ∧ ∀ μ x, A₂ μ x = gaugeC A₁ χ μ x := by
  have d₁ : ∀ μ, Differentiable ℝ (A₁ μ) := fun μ => (h₁ μ).differentiable (by norm_num)
  have d₂ : ∀ μ, Differentiable ℝ (A₂ μ) := fun μ => (h₂ μ).differentiable (by norm_num)
  constructor
  · intro hF
    set a : ι → (ι → ℝ) → ℝ := fun μ y => A₂ μ y - A₁ μ y with ha_def
    have ha : ∀ μ, ContDiff ℝ 1 (a μ) := fun μ => (h₂ μ).sub (h₁ μ)
    have hclosed : ∀ μ ν x, pd (a ν) μ x = pd (a μ) ν x := by
      intro μ ν x
      have := Fs_sub d₁ d₂ μ ν x
      rw [← hF μ ν x, sub_self] at this
      unfold Fs at this
      linarith
    obtain ⟨hpd, hC2⟩ := poincare ha hclosed
    refine ⟨chiP a, hC2, fun μ x => ?_⟩
    unfold gaugeC
    rw [hpd μ x]
    simp [ha_def]
  · rintro ⟨χ, hχ, hA⟩ μ ν x
    have e : A₂ = gaugeC A₁ χ := funext fun μ => funext fun x => hA μ x
    rw [e, Fs_gauge d₁ hχ]

end Covariant

section ThreePlusOne

/-- Spatial index `i : Fin 3` (axes `x, y, z`) as a spacetime index `i + 1 : Fin 4`; index `0` is
time `t`. -/
def sp (i : Fin 3) : Fin 4 := i.succ

/-- The electric field `E_i = -∂_i φ - ∂_t A_i`. -/
noncomputable def Ef (φ : (Fin 4 → ℝ) → ℝ) (A : Fin 3 → (Fin 4 → ℝ) → ℝ) (i : Fin 3)
    (x : Fin 4 → ℝ) : ℝ := -pd φ (sp i) x - pd (A i) 0 x

/-- The magnetic field `B = curl A`: `B_i = ∂_{i+1} A_{i+2} - ∂_{i+2} A_{i+1}` (indices mod 3). -/
noncomputable def Bf (A : Fin 3 → (Fin 4 → ℝ) → ℝ) (i : Fin 3) (x : Fin 4 → ℝ) : ℝ :=
  pd (A (i + 2)) (sp (i + 1)) x - pd (A (i + 1)) (sp (i + 2)) x

/-- The gauge-transformed scalar potential `φ' = φ - ∂_t χ`. -/
noncomputable def phiG (φ χ : (Fin 4 → ℝ) → ℝ) : (Fin 4 → ℝ) → ℝ := fun x => φ x - pd χ 0 x

/-- The gauge-transformed vector potential `A' = A + ∇χ`. -/
noncomputable def AG (A : Fin 3 → (Fin 4 → ℝ) → ℝ) (χ : (Fin 4 → ℝ) → ℝ) :
    Fin 3 → (Fin 4 → ℝ) → ℝ := fun i x => A i x + pd χ (sp i) x

/-- **Gauge invariance of `E` and `B`.** For differentiable `φ, A` and every `C²` `χ`:
`E(φ - ∂_t χ, A + ∇χ) = E(φ, A)` and `B(A + ∇χ) = B(A)`. -/
theorem gauge_31 {φ : (Fin 4 → ℝ) → ℝ} {A : Fin 3 → (Fin 4 → ℝ) → ℝ} (hφ : Differentiable ℝ φ)
    (hA : ∀ i, Differentiable ℝ (A i)) {χ : (Fin 4 → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ) (i : Fin 3)
    (x : Fin 4 → ℝ) : Ef (phiG φ χ) (AG A χ) i x = Ef φ A i x ∧ Bf (AG A χ) i x = Bf A i x := by
  have dχ : ∀ μ, DifferentiableAt ℝ (fun y => pd χ μ y) x := fun μ => differentiable_pd hχ μ x
  constructor
  · unfold Ef phiG AG
    rw [pd_sub (hφ x) (dχ 0), pd_add (hA i x) (dχ (sp i)), pd_pd_symm hχ (sp i) 0 x]
    ring
  · unfold Bf AG
    rw [pd_add (hA _ x) (dχ _), pd_add (hA _ x) (dχ _), pd_pd_symm hχ (sp (i + 1)) (sp (i + 2)) x]
    ring

/-- **`div B = 0`** for `C²` `A`. -/
theorem div_B {A : Fin 3 → (Fin 4 → ℝ) → ℝ} (hA : ∀ i, ContDiff ℝ 2 (A i)) (x : Fin 4 → ℝ) :
    ∑ i, pd (Bf A i) (sp i) x = 0 := by
  have d : ∀ i μ, DifferentiableAt ℝ (fun y => pd (A i) μ y) x :=
    fun i μ => differentiable_pd (hA i) μ x
  unfold Bf
  rw [Fin.sum_univ_three, pd_sub (d _ _) (d _ _), pd_sub (d _ _) (d _ _), pd_sub (d _ _) (d _ _)]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  rw [pd_pd_symm (hA 2) (sp 0) (sp 1), pd_pd_symm (hA 1) (sp 0) (sp 2),
    pd_pd_symm (hA 0) (sp 1) (sp 2)]
  ring

/-- **Faraday's law `curl E + ∂_t B = 0`** for `C²` `φ, A`:
`∂_{i+1} E_{i+2} - ∂_{i+2} E_{i+1} + ∂_t B_i = 0`. -/
theorem faraday {φ : (Fin 4 → ℝ) → ℝ} {A : Fin 3 → (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (i : Fin 3) (x : Fin 4 → ℝ) :
    pd (Ef φ A (i + 2)) (sp (i + 1)) x - pd (Ef φ A (i + 1)) (sp (i + 2)) x + pd (Bf A i) 0 x = 0 := by
  have dA : ∀ j μ, DifferentiableAt ℝ (fun y => pd (A j) μ y) x :=
    fun j μ => differentiable_pd (hA j) μ x
  have dφ : ∀ μ, DifferentiableAt ℝ (fun y => pd φ μ y) x := fun μ => differentiable_pd hφ μ x
  have dn : ∀ μ, DifferentiableAt ℝ (fun y => -pd φ μ y) x := fun μ => (dφ μ).neg
  unfold Ef Bf
  rw [pd_sub (dn _) (dA _ _), pd_sub (dn _) (dA _ _), pd_sub (dA _ _) (dA _ _),
    pd_neg, pd_neg, pd_pd_symm hφ (sp (i + 1)) (sp (i + 2)),
    pd_pd_symm (hA (i + 2)) (sp (i + 1)) 0, pd_pd_symm (hA (i + 1)) (sp (i + 2)) 0]
  ring

/-- The covariant potential of `(φ, A)`: `A_0 = φ`, `A_{i+1} = -A_i` (indices lowered with
`η = diag(1, -1, -1, -1)`, units with `c = 1`). -/
noncomputable def covA (φ : (Fin 4 → ℝ) → ℝ) (A : Fin 3 → (Fin 4 → ℝ) → ℝ) :
    Fin 4 → (Fin 4 → ℝ) → ℝ := Fin.cons φ (fun i x => -A i x)

/-- **Dictionary.** With `sp j = j + 1 ∈ Fin 4` and `i + 1`, `i + 2` taken mod 3:
`F_{0, sp i} = E_i`, `F_{sp i, 0} = -E_i`, `F_{sp (i+1), sp (i+2)} = -B_i`, and the `3+1` gauge
transformation by `χ` is the covariant gauge transformation by `-χ`. -/
theorem dictionary (φ : (Fin 4 → ℝ) → ℝ) (A : Fin 3 → (Fin 4 → ℝ) → ℝ) (i : Fin 3)
    (x : Fin 4 → ℝ) :
    Fs (covA φ A) 0 (sp i) x = Ef φ A i x ∧ Fs (covA φ A) (sp i) 0 x = -Ef φ A i x ∧
    Fs (covA φ A) (sp (i + 1)) (sp (i + 2)) x = -Bf A i x ∧
    (∀ χ : (Fin 4 → ℝ) → ℝ, ∀ μ, covA (phiG φ χ) (AG A χ) μ =
      gaugeC (covA φ A) (fun y => -χ y) μ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fs, Ef, covA, sp, Fin.cons_succ, Fin.cons_zero, pd_neg]; ring
  · simp only [Fs, Ef, covA, sp, Fin.cons_succ, Fin.cons_zero, pd_neg]; ring
  · simp only [Fs, Bf, covA, sp, Fin.cons_succ, pd_neg]; ring
  · intro χ μ
    funext y
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp only [covA, phiG, gaugeC, Fin.cons_zero, pd_neg]; ring
    · simp only [covA, AG, gaugeC, Fin.cons_succ, pd_neg, sp]; ring

theorem covA_contDiff {φ : (Fin 4 → ℝ) → ℝ} {A : Fin 3 → (Fin 4 → ℝ) → ℝ} {n : WithTop ℕ∞}
    (hφ : ContDiff ℝ n φ) (hA : ∀ i, ContDiff ℝ n (A i)) (μ : Fin 4) :
    ContDiff ℝ n (covA φ A μ) := by
  refine Fin.cases ?_ (fun j => ?_) μ
  · simpa [covA] using hφ
  · simpa [covA] using (hA j).neg

/-- **Converse in `3+1` form.** If `C¹` potentials `(φ₁, A₁)` and `(φ₂, A₂)` on all of `ℝ⁴` give the
same `E` and the same `B` at every point, there is a `C²` function `χ` with `φ₂ = φ₁ - ∂_t χ` and
`A₂ = A₁ + ∇χ`. -/
theorem gauge_converse_31 {φ₁ φ₂ : (Fin 4 → ℝ) → ℝ} {A₁ A₂ : Fin 3 → (Fin 4 → ℝ) → ℝ}
    (hφ₁ : ContDiff ℝ 1 φ₁) (hφ₂ : ContDiff ℝ 1 φ₂) (hA₁ : ∀ i, ContDiff ℝ 1 (A₁ i))
    (hA₂ : ∀ i, ContDiff ℝ 1 (A₂ i)) (hE : ∀ i x, Ef φ₁ A₁ i x = Ef φ₂ A₂ i x)
    (hB : ∀ i x, Bf A₁ i x = Bf A₂ i x) :
    ∃ χ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ 2 χ ∧ (∀ x, φ₂ x = phiG φ₁ χ x) ∧
      ∀ i x, A₂ i x = AG A₁ χ i x := by
  have h₁ := covA_contDiff hφ₁ hA₁
  have h₂ := covA_contDiff hφ₂ hA₂
  have hF : ∀ μ ν x, Fs (covA φ₁ A₁) μ ν x = Fs (covA φ₂ A₂) μ ν x := by
    have anti : ∀ (A : Fin 4 → (Fin 4 → ℝ) → ℝ) μ ν x, Fs A ν μ x = -Fs A μ ν x := by
      intro A μ ν x; unfold Fs; ring
    have diag : ∀ (A : Fin 4 → (Fin 4 → ℝ) → ℝ) μ x, Fs A μ μ x = 0 := by
      intro A μ x; unfold Fs; ring
    have e0 : ∀ i x, Fs (covA φ₁ A₁) 0 (sp i) x = Fs (covA φ₂ A₂) 0 (sp i) x := by
      intro i x; rw [(dictionary φ₁ A₁ i x).1, (dictionary φ₂ A₂ i x).1, hE]
    have eB : ∀ i x, Fs (covA φ₁ A₁) (sp (i + 1)) (sp (i + 2)) x =
        Fs (covA φ₂ A₂) (sp (i + 1)) (sp (i + 2)) x := by
      intro i x; rw [(dictionary φ₁ A₁ i x).2.2.1, (dictionary φ₂ A₂ i x).2.2.1, hB]
    intro μ ν x
    have f01 : Fs (covA φ₁ A₁) 0 1 x = Fs (covA φ₂ A₂) 0 1 x := e0 0 x
    have f02 : Fs (covA φ₁ A₁) 0 2 x = Fs (covA φ₂ A₂) 0 2 x := e0 1 x
    have f03 : Fs (covA φ₁ A₁) 0 3 x = Fs (covA φ₂ A₂) 0 3 x := e0 2 x
    have f23 : Fs (covA φ₁ A₁) 2 3 x = Fs (covA φ₂ A₂) 2 3 x := eB 0 x
    have f31 : Fs (covA φ₁ A₁) 3 1 x = Fs (covA φ₂ A₂) 3 1 x := eB 1 x
    have f12 : Fs (covA φ₁ A₁) 1 2 x = Fs (covA φ₂ A₂) 1 2 x := eB 2 x
    have f10 : Fs (covA φ₁ A₁) 1 0 x = Fs (covA φ₂ A₂) 1 0 x := by
      rw [anti _ 0 1, anti (covA φ₂ A₂) 0 1, f01]
    have f20 : Fs (covA φ₁ A₁) 2 0 x = Fs (covA φ₂ A₂) 2 0 x := by
      rw [anti _ 0 2, anti (covA φ₂ A₂) 0 2, f02]
    have f30 : Fs (covA φ₁ A₁) 3 0 x = Fs (covA φ₂ A₂) 3 0 x := by
      rw [anti _ 0 3, anti (covA φ₂ A₂) 0 3, f03]
    have f32 : Fs (covA φ₁ A₁) 3 2 x = Fs (covA φ₂ A₂) 3 2 x := by
      rw [anti _ 2 3, anti (covA φ₂ A₂) 2 3, f23]
    have f13 : Fs (covA φ₁ A₁) 1 3 x = Fs (covA φ₂ A₂) 1 3 x := by
      rw [anti _ 3 1, anti (covA φ₂ A₂) 3 1, f31]
    have f21 : Fs (covA φ₁ A₁) 2 1 x = Fs (covA φ₂ A₂) 2 1 x := by
      rw [anti _ 1 2, anti (covA φ₂ A₂) 1 2, f12]
    have fd : ∀ μ, Fs (covA φ₁ A₁) μ μ x = Fs (covA φ₂ A₂) μ μ x := fun μ => by
      rw [diag, diag]
    fin_cases μ <;> fin_cases ν
    all_goals first
      | exact fd _ | exact f01 | exact f02 | exact f03 | exact f10 | exact f20 | exact f30
      | exact f12 | exact f13 | exact f21 | exact f23 | exact f31 | exact f32
  obtain ⟨ψ, hψ, hA⟩ := (gauge_kernel h₁ h₂).1 hF
  refine ⟨fun y => -ψ y, hψ.neg, fun x => ?_, fun i x => ?_⟩
  · have := hA 0 x
    simp only [covA, gaugeC, Fin.cons_zero] at this
    simp only [phiG, pd_neg]
    linarith
  · have := hA (sp i) x
    simp only [covA, gaugeC, sp, Fin.cons_succ] at this
    simp only [AG, pd_neg, sp]
    linarith

end ThreePlusOne

/-- **E-0024 flagship: gauge freedom of the electromagnetic potentials** on spacetime `ℝ⁴`
(coordinate `0` is `t`, `1, 2, 3` are `x, y, z`), `E = -∇φ - ∂_t A`, `B = curl A`,
`F_{μν} = ∂_μ A_ν - ∂_ν A_μ`:
(1) for differentiable `φ, A` and every `C²` `χ`, `φ' = φ - ∂_t χ`, `A' = A + ∇χ` give
`E' = E` and `B' = B`; (2) for differentiable `A_μ` and every `C²` `χ`, `A'_μ = A_μ + ∂_μ χ` gives
`F' = F`; (3) the dictionary, for `A_μ = (φ, -A)` and `sp j = j + 1 ∈ Fin 4`:
`F_{0, sp i} = E_i`, `F_{sp i, 0} = -E_i`, `F_{sp (i+1), sp (i+2)} = -B_i` (`i + 1`, `i + 2` mod 3),
with the `3+1` gauge by `χ` equal to the covariant gauge by `-χ`; (4) for `C²`
potentials: the Bianchi identity, `div B = 0` and `curl E + ∂_t B = 0`; (5) the Poincaré lemma:
for `C¹` `a_μ` with `∂_μ a_ν = ∂_ν a_μ` everywhere, `χ(x) = ∫₀¹ Σ_μ a_μ(s x) x_μ ds` is `C²` with
`∂_μ χ = a_μ`; (6) for `C¹` covariant potentials, `F(A₁) = F(A₂)` everywhere iff
`A₂ = A₁ + dχ` for some `C²` `χ`; (7) for `C¹` `3+1` potentials with the same `E` and `B`
everywhere, `φ₂ = φ₁ - ∂_t χ` and `A₂ = A₁ + ∇χ` for some `C²` `χ`. -/
theorem E0024_electromagnetic_potential_gauge_freedom_complete :
    (∀ (φ : (Fin 4 → ℝ) → ℝ) (A : Fin 3 → (Fin 4 → ℝ) → ℝ) (χ : (Fin 4 → ℝ) → ℝ),
      Differentiable ℝ φ → (∀ i, Differentiable ℝ (A i)) → ContDiff ℝ 2 χ → ∀ i x,
      Ef (phiG φ χ) (AG A χ) i x = Ef φ A i x ∧ Bf (AG A χ) i x = Bf A i x) ∧
    (∀ (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (χ : (Fin 4 → ℝ) → ℝ),
      (∀ μ, Differentiable ℝ (A μ)) → ContDiff ℝ 2 χ → ∀ μ ν x,
      Fs (gaugeC A χ) μ ν x = Fs A μ ν x) ∧
    (∀ (φ : (Fin 4 → ℝ) → ℝ) (A : Fin 3 → (Fin 4 → ℝ) → ℝ) (i : Fin 3) (x : Fin 4 → ℝ),
      Fs (covA φ A) 0 (sp i) x = Ef φ A i x ∧ Fs (covA φ A) (sp i) 0 x = -Ef φ A i x ∧
      Fs (covA φ A) (sp (i + 1)) (sp (i + 2)) x = -Bf A i x ∧
      (∀ χ : (Fin 4 → ℝ) → ℝ, ∀ μ, covA (phiG φ χ) (AG A χ) μ =
        gaugeC (covA φ A) (fun y => -χ y) μ)) ∧
    (∀ A : Fin 4 → (Fin 4 → ℝ) → ℝ, (∀ μ, ContDiff ℝ 2 (A μ)) → ∀ l m n x,
      pd (Fs A m n) l x + pd (Fs A n l) m x + pd (Fs A l m) n x = 0) ∧
    (∀ A : Fin 3 → (Fin 4 → ℝ) → ℝ, (∀ i, ContDiff ℝ 2 (A i)) → ∀ x,
      ∑ i, pd (Bf A i) (sp i) x = 0) ∧
    (∀ (φ : (Fin 4 → ℝ) → ℝ) (A : Fin 3 → (Fin 4 → ℝ) → ℝ), ContDiff ℝ 2 φ →
      (∀ i, ContDiff ℝ 2 (A i)) → ∀ i x,
      pd (Ef φ A (i + 2)) (sp (i + 1)) x - pd (Ef φ A (i + 1)) (sp (i + 2)) x + pd (Bf A i) 0 x = 0) ∧
    (∀ a : Fin 4 → (Fin 4 → ℝ) → ℝ, (∀ μ, ContDiff ℝ 1 (a μ)) →
      (∀ μ ν x, pd (a ν) μ x = pd (a μ) ν x) →
      (∀ ν x, pd (chiP a) ν x = a ν x) ∧ ContDiff ℝ 2 (chiP a)) ∧
    (∀ A₁ A₂ : Fin 4 → (Fin 4 → ℝ) → ℝ, (∀ μ, ContDiff ℝ 1 (A₁ μ)) → (∀ μ, ContDiff ℝ 1 (A₂ μ)) →
      ((∀ μ ν x, Fs A₁ μ ν x = Fs A₂ μ ν x) ↔
        ∃ χ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ 2 χ ∧ ∀ μ x, A₂ μ x = gaugeC A₁ χ μ x)) ∧
    (∀ (φ₁ φ₂ : (Fin 4 → ℝ) → ℝ) (A₁ A₂ : Fin 3 → (Fin 4 → ℝ) → ℝ),
      ContDiff ℝ 1 φ₁ → ContDiff ℝ 1 φ₂ → (∀ i, ContDiff ℝ 1 (A₁ i)) → (∀ i, ContDiff ℝ 1 (A₂ i)) →
      (∀ i x, Ef φ₁ A₁ i x = Ef φ₂ A₂ i x) → (∀ i x, Bf A₁ i x = Bf A₂ i x) →
      ∃ χ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ 2 χ ∧ (∀ x, φ₂ x = phiG φ₁ χ x) ∧
        ∀ i x, A₂ i x = AG A₁ χ i x) :=
  ⟨fun _ _ _ hφ hA hχ i x => gauge_31 hφ hA hχ i x,
   fun _ _ hA hχ μ ν x => Fs_gauge hA hχ μ ν x,
   dictionary,
   fun _ hA l m n x => bianchi hA l m n x,
   fun _ hA x => div_B hA x,
   fun _ _ hφ hA i x => faraday hφ hA i x,
   fun _ ha hc => poincare ha hc,
   fun _ _ h₁ h₂ => gauge_kernel h₁ h₂,
   fun _ _ _ _ hφ₁ hφ₂ hA₁ hA₂ hE hB => gauge_converse_31 hφ₁ hφ₂ hA₁ hA₂ hE hB⟩

end W22E0024

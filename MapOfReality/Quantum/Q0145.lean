import Mathlib

/-!
# Q-0145. The Pauli equation, with its spin-magnetic coupling, as the low-velocity limit of the
# Dirac equation

Catalog sentence: derive the Pauli equation with its spin-magnetic coupling as the low-velocity
limit of the Dirac equation.

The only starting point is the one the sentence names: the Dirac equation with minimal coupling,
`i ħ D_t ψ = c α · π ψ + m c² β ψ + q Φ ψ`, `π_j = -i ħ D_j - q A_j`, for a four-component wave
function `ψ` in potentials `Φ`, `A` (both arbitrary, they may depend on time). No law of motion
of any other kind is used.

## Setting

Wave functions are the elements of a commutative complex algebra `F` with a time derivation `Dt`
and three space derivations `Dx j` (derivation: linear, with the product rule). The space
derivations are asked to commute wherever the field enters. Sections 11 to 13 prove that the
smooth complex functions on spacetime `Fin 4 → ℝ`, with the honest coordinate derivatives
(`fderiv` applied to a unit vector), are such an algebra, and state the results for them.

Conventions: `ħ`, `m`, `c`, `q` are real numbers. In the limit `c` grows while `ħ`, `m`, `q`, the
potentials and the coordinates `t`, `x` are held fixed (SI form: `π` does not contain `c`).

## What is proved

1. `alpha_anticomm`, `alpha_beta_anticomm`, `beta_mul_self`: the matrices of `IsDirac` obey the
   Clifford relations (built from the Pauli matrices, `sigma_anticomm`).
2. `mom_comm`: `[π_j, π_k] f = i ħ q (D_j A_k - D_k A_j) f`. The commutator of the kinetic
   momenta is the field, derived from the product rule and the commuting of the derivatives.
3. `sigmaPi_sq`: `(σ · π)² = π² - q ħ σ · B` with `B = curl A` (`magB`). This is where the
   spin-magnetic coupling comes from.
4. `dirac_iff_blocks`: the Dirac equation for `u (φ, χ)`, `u` the rest-energy phase, is exactly
   the two-block system `(i ħ D_t - q Φ) φ = c σ·π χ`,
   `(i ħ D_t - q Φ) χ + 2 m c² χ = c σ·π φ`. The energy is not read as `m c² + e`: the phase is
   a factor of the wave function and the time law stays first order.
5. `blocks_iff_scaled`, `pauli_iff_scaled_zero`: in the variables `φ`, `υ = c χ` the block
   system depends on `c` only through `ε = 1 / c²`, and at `ε = 0` it is exactly the Pauli
   equation `i ħ D_t φ = (π² / 2m - (q ħ / 2m) σ · B + q Φ) φ` (`IsPauli`, `pauliH`).
6. `pauliDefect_of_blocks`, `norm_defect_of_blocks` (exact reduction): for every solution the
   large pair fails the Pauli equation by exactly `-(1 / (2 m c²)) σ·π (i ħ D_t - q Φ) (c χ)`.
   No term is dropped.
7. `pauli_limit`, `pauli_limit_iff` (the low-velocity limit): along solutions with `c → ∞`, if
   the scaled remainder stays bounded under a linear functional, the Pauli defect of the large
   pair tends to zero under it; and the defect tends to zero if and only if the remainder over
   `2 |m| c²` does.
8. `stationary_blocks`, `stationary_defect`, `stationary_blocks_pauli`, `eUp_*`, `eDown_*`:
   in a static magnetic field every eigenfunction of `(σ · π)²` gives exact Dirac solutions on
   both energy roots; the upper root lies within `ε² / (2 m c²)` below the Pauli energy `ε` and
   tends to it.
9. Smooth functions (sections 11 to 13): `dirac_reduction_smooth` and `pauli_limit_smooth` are
   items 6 and 7 for honest smooth wave functions, pointwise in spacetime. In the uniform
   magnetic field `B₀` (`landauA`, `landau_field_smooth`): `landau_upper_dirac` gives exact
   solutions for every `c`; `landau_upper_tendsto` shows their Pauli defect tends to zero;
   `landau_upper_remainder_le` shows they meet the boundedness clause of item 7;
   `landau_pauli_up`, `landau_pauli_down` are the two Pauli spin states of one orbital, with
   energies `0` and `ħ q B₀ / m`, split by the spin-magnetic coupling; and
   `landau_lower_dirac`, `landau_lower_not_tendsto` show the boundedness clause cannot be
   dropped: the lower-root solutions are exact, and their defect grows like `2 m c²`.

## Scope and limits

* "Low velocity" is the clause of item 7: the spin step of the energy operator on the
  velocity-scaled small pair `c χ` stays bounded (equivalently, by `pauli_limit_iff`, the Pauli
  defect goes to zero). It is shown to hold for the exact upper-root solutions in a uniform
  field and to fail on the lower root. For general time-dependent potentials the file does not
  prove that solutions meeting the clause exist (no existence theory for the Dirac equation is
  developed); it proves what follows for every family that meets it.
* The limit is taken under linear functionals, on smooth functions under the value at each
  spacetime point. No norm on a space of wave functions is used.
* Not claimed: that any physical particle obeys the Dirac equation, any measured value, or
  terms of higher order in `1 / c²` (spin-orbit, Darwin).
-/

namespace W51_Q0145

open Complex
open scoped ContDiff

/-! ## 1. Spin matrices and Dirac matrices -/

/-- The three Pauli matrices (index 0, 1, 2 for the x, y, z axes). -/
def sigma : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

theorem sigma_zero : sigma 0 = !![0, 1; 1, 0] := rfl

theorem sigma_one : sigma 1 = !![0, -I; I, 0] := rfl

theorem sigma_two : sigma 2 = !![1, 0; 0, -1] := rfl

/-- Pauli algebra: `σ_j σ_k + σ_k σ_j = 2 δ_jk`. -/
theorem sigma_anticomm (j k : Fin 3) :
    sigma j * sigma k + sigma k * sigma j = if j = k then (2 : ℂ) • 1 else 0 := by
  fin_cases j <;> fin_cases k <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [sigma] <;> norm_num

/-- Dirac's alpha matrices in the standard representation: off-diagonal blocks `σ_j`. -/
def alpha (j : Fin 3) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 0 (sigma j) (sigma j) 0

/-- Dirac's beta matrix in the standard representation: diagonal blocks `1` and `-1`. -/
def beta : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Clifford relation: `α_j α_k + α_k α_j = 2 δ_jk`. -/
theorem alpha_anticomm (j k : Fin 3) :
    alpha j * alpha k + alpha k * alpha j = if j = k then (2 : ℂ) • 1 else 0 := by
  have h := sigma_anticomm j k
  simp only [alpha, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, zero_mul, mul_zero,
    add_zero, zero_add]
  rw [h]
  split_ifs
  · rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  · exact Matrix.fromBlocks_zero

/-- Clifford relation: `α_j β + β α_j = 0`. -/
theorem alpha_beta_anticomm (j : Fin 3) : alpha j * beta + beta * alpha j = 0 := by
  simp only [alpha, beta, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, zero_mul, mul_zero,
    add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_add_cancel, add_neg_cancel]
  exact Matrix.fromBlocks_zero

/-- Clifford relation: `β² = 1`. -/
theorem beta_mul_self : beta * beta = 1 := by
  simp only [beta, Matrix.fromBlocks_multiply, mul_zero, add_zero, zero_add, mul_one,
    mul_neg, neg_neg, neg_zero]
  rw [Matrix.fromBlocks_one]

/-! ## 2. Kinetic momentum, field, and the spin step -/

/-- Kinetic momentum along space axis `j`: `π_j f = -(i ħ) D_j f - q A_j f`. -/
def mom {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q : ℝ) (Dx : Fin 3 → Derivation ℂ F F)
    (A : Fin 3 → F) (j : Fin 3) : F →ₗ[ℂ] F :=
  -((I * (ħ : ℂ)) • (Dx j : F →ₗ[ℂ] F)) - (q : ℂ) • LinearMap.mulLeft ℂ (A j)

theorem mom_apply {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q : ℝ)
    (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (j : Fin 3) (f : F) :
    mom ħ q Dx A j f = -((I * (ħ : ℂ)) • Dx j f) - (q : ℂ) • (A j * f) := rfl

/-- The energy operator less the scalar potential: `i ħ D_t f - q Φ f`. -/
def enOp {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q : ℝ) (Dt : Derivation ℂ F F) (Φ : F) :
    F →ₗ[ℂ] F :=
  (I * (ħ : ℂ)) • (Dt : F →ₗ[ℂ] F) - (q : ℂ) • LinearMap.mulLeft ℂ Φ

theorem enOp_apply {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q : ℝ) (Dt : Derivation ℂ F F)
    (Φ : F) (f : F) :
    enOp ħ q Dt Φ f = (I * (ħ : ℂ)) • Dt f - (q : ℂ) • (Φ * f) := rfl

/-- The magnetic field of the vector potential: `B = curl A`. -/
def magB {F : Type*} [CommRing F] [Algebra ℂ F] (Dx : Fin 3 → Derivation ℂ F F)
    (A : Fin 3 → F) : Fin 3 → F :=
  ![Dx 1 (A 2) - Dx 2 (A 1), Dx 2 (A 0) - Dx 0 (A 2), Dx 0 (A 1) - Dx 1 (A 0)]

/-- The spin step `σ · π` on two-component wave functions. -/
def sigmaPi {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q : ℝ) (Dx : Fin 3 → Derivation ℂ F F)
    (A : Fin 3 → F) (φ : Fin 2 → F) : Fin 2 → F :=
  fun a => ∑ j, ∑ b, sigma j a b • mom ħ q Dx A j (φ b)

theorem sigmaPi_zero {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q : ℝ)
    (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (φ : Fin 2 → F) :
    sigmaPi ħ q Dx A φ 0
      = mom ħ q Dx A 2 (φ 0) + mom ħ q Dx A 0 (φ 1) - I • mom ħ q Dx A 1 (φ 1) := by
  simp [sigmaPi, Fin.sum_univ_three, Fin.sum_univ_two, sigma]
  module

theorem sigmaPi_one {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q : ℝ)
    (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (φ : Fin 2 → F) :
    sigmaPi ħ q Dx A φ 1
      = mom ħ q Dx A 0 (φ 0) + I • mom ħ q Dx A 1 (φ 0) - mom ħ q Dx A 2 (φ 1) := by
  simp [sigmaPi, Fin.sum_univ_three, Fin.sum_univ_two, sigma]
  module

theorem sigmaPi_add {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q : ℝ)
    (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (φ χ : Fin 2 → F) (a : Fin 2) :
    sigmaPi ħ q Dx A (fun b => φ b + χ b) a = sigmaPi ħ q Dx A φ a + sigmaPi ħ q Dx A χ a := by
  simp only [sigmaPi, map_add, smul_add, Finset.sum_add_distrib]

theorem sigmaPi_smul {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q : ℝ)
    (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (z : ℂ) (φ : Fin 2 → F) (a : Fin 2) :
    sigmaPi ħ q Dx A (fun b => z • φ b) a = z • sigmaPi ħ q Dx A φ a := by
  simp only [sigmaPi, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => smul_comm _ _ _

/-! ## 3. The commutator is the field; the square of the spin step -/

/-- The commutator of two kinetic momenta is the field through their face:
`[π_j, π_k] f = i ħ q (D_j A_k - D_k A_j) f`. Derived from the product rule and the
commuting of the space derivatives; nothing is read in. -/
theorem mom_comm {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q : ℝ)
    (Dx : Fin 3 → Derivation ℂ F F) (hxx : ∀ j k f, Dx j (Dx k f) = Dx k (Dx j f))
    (A : Fin 3 → F) (j k : Fin 3) (f : F) :
    mom ħ q Dx A j (mom ħ q Dx A k f) - mom ħ q Dx A k (mom ħ q Dx A j f)
      = (I * (ħ : ℂ) * (q : ℂ)) • ((Dx j (A k) - Dx k (A j)) * f) := by
  simp only [mom_apply, map_sub, map_neg, map_smul, Derivation.leibniz, smul_eq_mul]
  simp only [Algebra.smul_def, map_mul]
  linear_combination
    (algebraMap ℂ F I * algebraMap ℂ F (ħ : ℂ)) ^ 2 * hxx j k f

/-- `(σ · π)² = π² - q ħ σ · B`: the square of the spin step is the kinetic term plus the
spin-magnetic coupling, with `B = curl A`. -/
theorem sigmaPi_sq {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q : ℝ)
    (Dx : Fin 3 → Derivation ℂ F F) (hxx : ∀ j k f, Dx j (Dx k f) = Dx k (Dx j f))
    (A : Fin 3 → F) (φ : Fin 2 → F) (a : Fin 2) :
    sigmaPi ħ q Dx A (sigmaPi ħ q Dx A φ) a
      = ∑ j, mom ħ q Dx A j (mom ħ q Dx A j (φ a))
        - ((q : ℂ) * (ħ : ℂ)) • ∑ j, ∑ b, sigma j a b • (magB Dx A j * φ b) := by
  have h01 : ∀ f, mom ħ q Dx A 0 (mom ħ q Dx A 1 f)
      = mom ħ q Dx A 1 (mom ħ q Dx A 0 f) + (I * (ħ : ℂ) * (q : ℂ)) • (magB Dx A 2 * f) := by
    intro f
    have h := mom_comm ħ q Dx hxx A 0 1 f
    rw [sub_eq_iff_eq_add'] at h
    rw [h]
    rfl
  have h12 : ∀ f, mom ħ q Dx A 1 (mom ħ q Dx A 2 f)
      = mom ħ q Dx A 2 (mom ħ q Dx A 1 f) + (I * (ħ : ℂ) * (q : ℂ)) • (magB Dx A 0 * f) := by
    intro f
    have h := mom_comm ħ q Dx hxx A 1 2 f
    rw [sub_eq_iff_eq_add'] at h
    rw [h]
    rfl
  have h20 : ∀ f, mom ħ q Dx A 2 (mom ħ q Dx A 0 f)
      = mom ħ q Dx A 0 (mom ħ q Dx A 2 f) + (I * (ħ : ℂ) * (q : ℂ)) • (magB Dx A 1 * f) := by
    intro f
    have h := mom_comm ħ q Dx hxx A 2 0 f
    rw [sub_eq_iff_eq_add'] at h
    rw [h]
    rfl
  fin_cases a
  · simp only [Fin.zero_eta, sigmaPi_zero, sigmaPi_one, map_add, map_sub, map_smul, h01, h12, h20,
      Fin.sum_univ_three, Fin.sum_univ_two]
    simp [sigma_zero, sigma_one, sigma_two, smul_add, smul_sub, smul_smul, ← mul_assoc]
    module
  · simp only [Fin.mk_one, sigmaPi_zero, sigmaPi_one, map_add, map_sub, map_smul, h01, h12, h20,
      Fin.sum_univ_three, Fin.sum_univ_two]
    simp [sigma_zero, sigma_one, sigma_two, smul_add, smul_sub, smul_smul, ← mul_assoc]
    module

/-! ## 4. The Dirac equation and its two blocks -/

/-- The Dirac equation for a four-component wave function `ψ` (components indexed by
`Fin 2 ⊕ Fin 2`: the first two and the last two), in potentials `Φ`, `A`, with minimal coupling:
`i ħ D_t ψ = c α · π ψ + m c² β ψ + q Φ ψ`. First order in time. -/
def IsDirac {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m c q : ℝ) (Dt : Derivation ℂ F F)
    (Dx : Fin 3 → Derivation ℂ F F) (Φ : F) (A : Fin 3 → F) (ψ : Fin 2 ⊕ Fin 2 → F) : Prop :=
  ∀ a, (I * (ħ : ℂ)) • Dt (ψ a)
    = (c : ℂ) • ∑ j, ∑ b, alpha j a b • mom ħ q Dx A j (ψ b)
      + ((m : ℂ) * (c : ℂ) ^ 2) • ∑ b, beta a b • ψ b + (q : ℂ) • (Φ * ψ a)

/-- The Dirac equation written for the first two and the last two components. -/
theorem dirac_split {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m c q : ℝ)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F) (Φ : F) (A : Fin 3 → F)
    (φ χ : Fin 2 → F) :
    IsDirac ħ m c q Dt Dx Φ A (Sum.elim φ χ) ↔
      (∀ a, (I * (ħ : ℂ)) • Dt (φ a)
          = (c : ℂ) • sigmaPi ħ q Dx A χ a + ((m : ℂ) * (c : ℂ) ^ 2) • φ a
            + (q : ℂ) • (Φ * φ a)) ∧
      (∀ a, (I * (ħ : ℂ)) • Dt (χ a)
          = (c : ℂ) • sigmaPi ħ q Dx A φ a - ((m : ℂ) * (c : ℂ) ^ 2) • χ a
            + (q : ℂ) • (Φ * χ a)) := by
  simp only [IsDirac, Sum.forall, Fintype.sum_sum_type, alpha, beta, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
    add_zero, Matrix.one_apply, Matrix.neg_apply, ite_smul, one_smul, neg_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_neg_distrib, smul_neg, sigmaPi,
    sub_eq_add_neg]

/-- The two-block form of the Dirac equation once the rest-energy phase is taken out: `φ` is the
large pair of components and `χ` the small pair. -/
def IsDiracBlocks {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m c q : ℝ) (Dt : Derivation ℂ F F)
    (Dx : Fin 3 → Derivation ℂ F F) (Φ : F) (A : Fin 3 → F) (φ χ : Fin 2 → F) : Prop :=
  (∀ a, enOp ħ q Dt Φ (φ a) = (c : ℂ) • sigmaPi ħ q Dx A χ a) ∧
  (∀ a, enOp ħ q Dt Φ (χ a) + (2 * (m : ℂ) * (c : ℂ) ^ 2) • χ a
      = (c : ℂ) • sigmaPi ħ q Dx A φ a)

theorem mom_mul_of_const {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q : ℝ)
    (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (j : Fin 3) (u : F) (hu : Dx j u = 0)
    (f : F) : mom ħ q Dx A j (u * f) = u * mom ħ q Dx A j f := by
  simp only [mom_apply, Derivation.leibniz, hu, smul_eq_mul, mul_zero, add_zero]
  simp only [Algebra.smul_def]
  ring

theorem sigmaPi_mul_of_const {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q : ℝ)
    (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (u : F) (hu : ∀ j, Dx j u = 0)
    (φ : Fin 2 → F) (a : Fin 2) :
    sigmaPi ħ q Dx A (fun b => u * φ b) a = u * sigmaPi ħ q Dx A φ a := by
  simp only [sigmaPi, mom_mul_of_const ħ q Dx A _ u (hu _), Finset.mul_sum, mul_smul_comm]

/-- The first-order time law, with the rest-energy phase `u` taken out
(`i ħ D_t u = m c² u`, `u` constant in space, `u` invertible), is exactly the two-block
system. Nothing about the energy is read in: the phase is a factor of the wave function. -/
theorem dirac_iff_blocks {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m c q : ℝ)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F) (Φ : F) (A : Fin 3 → F)
    (u : F) (hu0 : (I * (ħ : ℂ)) • Dt u = ((m : ℂ) * (c : ℂ) ^ 2) • u)
    (hux : ∀ j, Dx j u = 0) (hu : IsUnit u) (φ χ : Fin 2 → F) :
    IsDirac ħ m c q Dt Dx Φ A (Sum.elim (fun a => u * φ a) (fun a => u * χ a)) ↔
      IsDiracBlocks ħ m c q Dt Dx Φ A φ χ := by
  rw [dirac_split]
  constructor
  · intro h
    constructor
    · intro a
      have h1 := h.1 a
      rw [Derivation.leibniz, sigmaPi_mul_of_const ħ q Dx A u hux] at h1
      apply hu.mul_left_cancel
      simp only [enOp_apply, smul_eq_mul] at h1 ⊢
      simp only [Algebra.smul_def, map_mul, map_pow] at h1 hu0 ⊢
      linear_combination h1 - φ a * hu0
    · intro a
      have h2 := h.2 a
      rw [Derivation.leibniz, sigmaPi_mul_of_const ħ q Dx A u hux] at h2
      apply hu.mul_left_cancel
      simp only [enOp_apply, smul_eq_mul] at h2 ⊢
      simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat] at h2 hu0 ⊢
      linear_combination h2 - χ a * hu0
  · intro h
    constructor
    · intro a
      have h1 := h.1 a
      rw [Derivation.leibniz, sigmaPi_mul_of_const ħ q Dx A u hux]
      simp only [enOp_apply, smul_eq_mul] at h1 ⊢
      simp only [Algebra.smul_def, map_mul, map_pow] at h1 hu0 ⊢
      linear_combination u * h1 + φ a * hu0
    · intro a
      have h2 := h.2 a
      rw [Derivation.leibniz, sigmaPi_mul_of_const ħ q Dx A u hux]
      simp only [enOp_apply, smul_eq_mul] at h2 ⊢
      simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat] at h2 hu0 ⊢
      linear_combination u * h2 + χ a * hu0

/-! ## 5. The Pauli equation -/

/-- The Pauli Hamiltonian: kinetic term, spin-magnetic coupling `-(q ħ / 2m) σ · B` with
`B = curl A`, and scalar potential. -/
noncomputable def pauliH {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m q : ℝ) (Dx : Fin 3 → Derivation ℂ F F)
    (Φ : F) (A : Fin 3 → F) (φ : Fin 2 → F) (a : Fin 2) : F :=
  (1 / (2 * (m : ℂ))) • ∑ j, mom ħ q Dx A j (mom ħ q Dx A j (φ a))
    - ((q : ℂ) * (ħ : ℂ) / (2 * (m : ℂ))) • ∑ j, ∑ b, sigma j a b • (magB Dx A j * φ b)
    + (q : ℂ) • (Φ * φ a)

/-- The Pauli equation `i ħ D_t φ = H φ` for a two-component wave function. -/
def IsPauli {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m q : ℝ) (Dt : Derivation ℂ F F)
    (Dx : Fin 3 → Derivation ℂ F F) (Φ : F) (A : Fin 3 → F) (φ : Fin 2 → F) : Prop :=
  ∀ a, (I * (ħ : ℂ)) • Dt (φ a) = pauliH ħ m q Dx Φ A φ a

/-- The amount by which `φ` fails the Pauli equation. -/
noncomputable def pauliDefect {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m q : ℝ) (Dt : Derivation ℂ F F)
    (Dx : Fin 3 → Derivation ℂ F F) (Φ : F) (A : Fin 3 → F) (φ : Fin 2 → F) (a : Fin 2) : F :=
  (I * (ħ : ℂ)) • Dt (φ a) - pauliH ħ m q Dx Φ A φ a

theorem isPauli_iff_defect {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m q : ℝ)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F) (Φ : F) (A : Fin 3 → F)
    (φ : Fin 2 → F) :
    IsPauli ħ m q Dt Dx Φ A φ ↔ ∀ a, pauliDefect ħ m q Dt Dx Φ A φ a = 0 := by
  simp only [IsPauli, pauliDefect, sub_eq_zero]

/-- The Pauli defect through the squared spin step. -/
theorem pauliDefect_eq {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m q : ℝ)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F)
    (hxx : ∀ j k f, Dx j (Dx k f) = Dx k (Dx j f)) (Φ : F) (A : Fin 3 → F)
    (φ : Fin 2 → F) (a : Fin 2) :
    pauliDefect ħ m q Dt Dx Φ A φ a
      = enOp ħ q Dt Φ (φ a)
        - (1 / (2 * (m : ℂ))) • sigmaPi ħ q Dx A (sigmaPi ħ q Dx A φ) a := by
  rw [sigmaPi_sq ħ q Dx hxx A φ a]
  simp only [pauliDefect, pauliH, enOp_apply]
  module

/-! ## 6. The Dirac system in velocity-scaled form and the exact reduction -/

/-- The Dirac block system in the variables `φ` (large pair) and `υ = c χ` (velocity-scaled
small pair), with `ε` standing for `1 / c²`. It depends on the speed of light only through `ε`. -/
def IsDiracScaled {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m ε q : ℝ) (Dt : Derivation ℂ F F)
    (Dx : Fin 3 → Derivation ℂ F F) (Φ : F) (A : Fin 3 → F) (φ υ : Fin 2 → F) : Prop :=
  (∀ a, enOp ħ q Dt Φ (φ a) = sigmaPi ħ q Dx A υ a) ∧
  (∀ a, (ε : ℂ) • enOp ħ q Dt Φ (υ a) + (2 * (m : ℂ)) • υ a = sigmaPi ħ q Dx A φ a)

/-- The block system at speed of light `c` is the scaled system at `ε = 1 / c²`. -/
theorem blocks_iff_scaled {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m c q : ℝ) (hc : c ≠ 0)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F) (Φ : F) (A : Fin 3 → F)
    (φ χ : Fin 2 → F) :
    IsDiracBlocks ħ m c q Dt Dx Φ A φ χ ↔
      IsDiracScaled ħ m ((c ^ 2)⁻¹) q Dt Dx Φ A φ (fun a => (c : ℂ) • χ a) := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  constructor
  · intro h
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [sigmaPi_smul]
      exact h.1 a
    · have h2 := h.2 a
      have e : sigmaPi ħ q Dx A φ a
          = (c : ℂ)⁻¹ • (enOp ħ q Dt Φ (χ a) + (2 * (m : ℂ) * (c : ℂ) ^ 2) • χ a) := by
        rw [h2, smul_smul, inv_mul_cancel₀ hc', one_smul]
      rw [e, map_smul]
      push_cast
      match_scalars <;> field_simp
  · intro h
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have h1 := h.1 a
      rw [sigmaPi_smul] at h1
      exact h1
    · have h2 := h.2 a
      rw [map_smul] at h2
      rw [← h2]
      push_cast
      match_scalars <;> field_simp

/-- Exact reduction in scaled form: the large pair of any solution of the scaled Dirac system
fails the Pauli equation by exactly `ε / (2m)` times the spin step of the energy operator on
the scaled small pair. -/
theorem scaled_defect {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m ε q : ℝ) (hm : m ≠ 0)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F)
    (hxx : ∀ j k f, Dx j (Dx k f) = Dx k (Dx j f)) (Φ : F) (A : Fin 3 → F)
    (φ υ : Fin 2 → F) (h : IsDiracScaled ħ m ε q Dt Dx Φ A φ υ) (a : Fin 2) :
    pauliDefect ħ m q Dt Dx Φ A φ a
      = -(((ε : ℂ) / (2 * (m : ℂ))) •
          sigmaPi ħ q Dx A (fun b => enOp ħ q Dt Φ (υ b)) a) := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have h2 : sigmaPi ħ q Dx A (sigmaPi ħ q Dx A φ) a
      = (ε : ℂ) • sigmaPi ħ q Dx A (fun b => enOp ħ q Dt Φ (υ b)) a
        + (2 * (m : ℂ)) • enOp ħ q Dt Φ (φ a) := by
    have e : sigmaPi ħ q Dx A φ
        = fun b => (ε : ℂ) • enOp ħ q Dt Φ (υ b) + (2 * (m : ℂ)) • υ b :=
      funext fun b => (h.2 b).symm
    rw [e, sigmaPi_add, sigmaPi_smul, sigmaPi_smul, ← h.1 a]
  rw [pauliDefect_eq ħ m q Dt Dx hxx Φ A φ a, h2]
  match_scalars <;> field_simp
  ring

/-- In the scaled system at `ε = 0` the small pair is fixed by the large pair. -/
theorem scaled_zero_small {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m q : ℝ) (hm : m ≠ 0)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F) (Φ : F) (A : Fin 3 → F)
    (φ υ : Fin 2 → F) (h : IsDiracScaled ħ m 0 q Dt Dx Φ A φ υ) (a : Fin 2) :
    υ a = (1 / (2 * (m : ℂ))) • sigmaPi ħ q Dx A φ a := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have h2 := h.2 a
  rw [ofReal_zero, zero_smul, zero_add] at h2
  rw [← h2, smul_smul]
  have e : 1 / (2 * (m : ℂ)) * (2 * (m : ℂ)) = 1 := by field_simp
  rw [e, one_smul]

/-- The Pauli equation is exactly the Dirac system at `1 / c² = 0`: `φ` solves the Pauli
equation if and only if it is the large pair of a solution of the scaled Dirac system with
`ε = 0`. -/
theorem pauli_iff_scaled_zero {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m q : ℝ) (hm : m ≠ 0)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F)
    (hxx : ∀ j k f, Dx j (Dx k f) = Dx k (Dx j f)) (Φ : F) (A : Fin 3 → F)
    (φ : Fin 2 → F) :
    IsPauli ħ m q Dt Dx Φ A φ ↔ ∃ υ, IsDiracScaled ħ m 0 q Dt Dx Φ A φ υ := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  constructor
  · intro h
    refine ⟨fun a => (1 / (2 * (m : ℂ))) • sigmaPi ħ q Dx A φ a, fun a => ?_, fun a => ?_⟩
    · have hd := (isPauli_iff_defect ħ m q Dt Dx Φ A φ).1 h a
      rw [pauliDefect_eq ħ m q Dt Dx hxx Φ A φ a, sub_eq_zero] at hd
      rw [sigmaPi_smul]
      exact hd
    · rw [ofReal_zero, zero_smul, zero_add, smul_smul]
      have e : 2 * (m : ℂ) * (1 / (2 * (m : ℂ))) = 1 := by field_simp
      rw [e, one_smul]
  · rintro ⟨υ, h⟩
    rw [isPauli_iff_defect]
    intro a
    rw [scaled_defect ħ m 0 q hm Dt Dx hxx Φ A φ υ h a, ofReal_zero, zero_div, zero_smul,
      neg_zero]

/-- Exact reduction. For every solution of the Dirac block system at speed of light `c` the
large pair fails the Pauli equation by exactly `1 / (2 m c²)` times the spin step of the energy
operator on the velocity-scaled small pair `c χ`. No term is dropped. -/
theorem pauliDefect_of_blocks {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m c q : ℝ)
    (hm : m ≠ 0) (hc : c ≠ 0) (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F)
    (hxx : ∀ j k f, Dx j (Dx k f) = Dx k (Dx j f)) (Φ : F) (A : Fin 3 → F)
    (φ χ : Fin 2 → F) (h : IsDiracBlocks ħ m c q Dt Dx Φ A φ χ) (a : Fin 2) :
    pauliDefect ħ m q Dt Dx Φ A φ a
      = -((1 / (2 * (m : ℂ) * (c : ℂ) ^ 2)) •
          sigmaPi ħ q Dx A (fun b => enOp ħ q Dt Φ ((c : ℂ) • χ b)) a) := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  rw [scaled_defect ħ m ((c ^ 2)⁻¹) q hm Dt Dx hxx Φ A φ _
    ((blocks_iff_scaled ħ m c q hc Dt Dx Φ A φ χ).1 h) a]
  have e : (((c ^ 2)⁻¹ : ℝ) : ℂ) / (2 * (m : ℂ)) = 1 / (2 * (m : ℂ) * (c : ℂ) ^ 2) := by
    push_cast
    field_simp
  rw [e]

/-- The exact size of the Pauli defect under any linear functional (for example the value at
a point). -/
theorem norm_defect_of_blocks {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m c q : ℝ)
    (hm : m ≠ 0) (hc : c ≠ 0) (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F)
    (hxx : ∀ j k f, Dx j (Dx k f) = Dx k (Dx j f)) (Φ : F) (A : Fin 3 → F)
    (φ χ : Fin 2 → F) (h : IsDiracBlocks ħ m c q Dt Dx Φ A φ χ) (ℓ : F →ₗ[ℂ] ℂ) (a : Fin 2) :
    ‖ℓ (pauliDefect ħ m q Dt Dx Φ A φ a)‖
      = ‖ℓ (sigmaPi ħ q Dx A (fun b => enOp ħ q Dt Φ ((c : ℂ) • χ b)) a)‖
          / (2 * |m| * c ^ 2) := by
  rw [pauliDefect_of_blocks ħ m c q hm hc Dt Dx hxx Φ A φ χ h a, map_neg, map_smul, norm_neg,
    smul_eq_mul, norm_mul]
  have e : (1 / (2 * (m : ℂ) * (c : ℂ) ^ 2)) = ((1 / (2 * m * c ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, abs_mul, abs_mul, abs_two,
    abs_pow, sq_abs]
  ring

/-! ## 7. The low-velocity limit -/

/-- The low-velocity limit. Along any family of solutions of the Dirac equation whose speed of
light tends to infinity, if the spin step of the energy operator on the velocity-scaled small
pair stays bounded under a linear functional, then the Pauli defect of the large pair tends to
zero under that functional. -/
theorem pauli_limit {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m q : ℝ) (hm : m ≠ 0)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F)
    (hxx : ∀ j k f, Dx j (Dx k f) = Dx k (Dx j f)) (Φ : F) (A : Fin 3 → F)
    (c : ℕ → ℝ) (hc : Filter.Tendsto c Filter.atTop Filter.atTop)
    (φ χ : ℕ → Fin 2 → F) (hD : ∀ n, IsDiracBlocks ħ m (c n) q Dt Dx Φ A (φ n) (χ n))
    (ℓ : F →ₗ[ℂ] ℂ) (a : Fin 2) (M : ℝ)
    (hM : ∀ n, ‖ℓ (sigmaPi ħ q Dx A (fun b => enOp ħ q Dt Φ ((c n : ℂ) • χ n b)) a)‖ ≤ M) :
    Filter.Tendsto (fun n => ℓ (pauliDefect ħ m q Dt Dx Φ A (φ n) a)) Filter.atTop (nhds 0) := by
  have hev : ∀ᶠ n in Filter.atTop, 0 < c n := hc.eventually_gt_atTop 0
  have hm2 : 0 < 2 * |m| := by
    have := abs_pos.2 hm
    linarith
  have hg : Filter.Tendsto (fun n => M / (2 * |m| * (c n) ^ 2)) Filter.atTop (nhds 0) := by
    apply Filter.Tendsto.div_atTop tendsto_const_nhds
    apply Filter.Tendsto.const_mul_atTop hm2
    exact (Filter.tendsto_pow_atTop two_ne_zero).comp hc
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hev] with n hn
  rw [norm_defect_of_blocks ħ m (c n) q hm hn.ne' Dt Dx hxx Φ A (φ n) (χ n) (hD n) ℓ a]
  gcongr
  exact hM n

/-- Sharp form of the limit: along a family of Dirac solutions with speed of light tending to
infinity, the Pauli defect of the large pair tends to zero under a linear functional if and
only if the scaled remainder does. -/
theorem pauli_limit_iff {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m q : ℝ) (hm : m ≠ 0)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F)
    (hxx : ∀ j k f, Dx j (Dx k f) = Dx k (Dx j f)) (Φ : F) (A : Fin 3 → F)
    (c : ℕ → ℝ) (hc : Filter.Tendsto c Filter.atTop Filter.atTop)
    (φ χ : ℕ → Fin 2 → F) (hD : ∀ n, IsDiracBlocks ħ m (c n) q Dt Dx Φ A (φ n) (χ n))
    (ℓ : F →ₗ[ℂ] ℂ) (a : Fin 2) :
    Filter.Tendsto (fun n => ℓ (pauliDefect ħ m q Dt Dx Φ A (φ n) a)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto
        (fun n => ‖ℓ (sigmaPi ħ q Dx A (fun b => enOp ħ q Dt Φ ((c n : ℂ) • χ n b)) a)‖
          / (2 * |m| * (c n) ^ 2)) Filter.atTop (nhds 0) := by
  have hev : ∀ᶠ n in Filter.atTop, 0 < c n := hc.eventually_gt_atTop 0
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply Filter.tendsto_congr'
  filter_upwards [hev] with n hn
  exact norm_defect_of_blocks ħ m (c n) q hm hn.ne' Dt Dx hxx Φ A (φ n) (χ n) (hD n) ℓ a

/-! ## 8. Stationary states in a static magnetic field: exact Dirac solutions -/

/-- Exact stationary solutions, scalar form. If `φ` is constant in time, `(σ · π)² φ = lam φ`,
and the numbers `e`, `κ` satisfy `c κ lam = e` and `κ (e + 2 m c²) = c`, then `w φ` and
`w κ (σ · π) φ` solve the Dirac block system (no scalar potential) for every time factor `w`
of energy `e`. -/
theorem stationary_blocks_aux {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m c q : ℝ)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (φ : Fin 2 → F)
    (lam e : ℝ) (κ : ℂ)
    (hφt : ∀ a, Dt (φ a) = 0) (hχt : ∀ a, Dt (sigmaPi ħ q Dx A φ a) = 0)
    (hlam : ∀ a, sigmaPi ħ q Dx A (sigmaPi ħ q Dx A φ) a = (lam : ℂ) • φ a)
    (h1 : (c : ℂ) * κ * (lam : ℂ) = (e : ℂ))
    (h2 : κ * ((e : ℂ) + 2 * (m : ℂ) * (c : ℂ) ^ 2) = (c : ℂ))
    (w : F) (hw0 : (I * (ħ : ℂ)) • Dt w = (e : ℂ) • w) (hwx : ∀ j, Dx j w = 0) :
    IsDiracBlocks ħ m c q Dt Dx 0 A (fun a => w * φ a)
      (fun a => w * (κ • sigmaPi ħ q Dx A φ a)) := by
  constructor
  · intro a
    show enOp ħ q Dt 0 (w * φ a)
      = (c : ℂ) • sigmaPi ħ q Dx A (fun b => w * (κ • sigmaPi ħ q Dx A φ b)) a
    rw [sigmaPi_mul_of_const ħ q Dx A w hwx, sigmaPi_smul, hlam a]
    simp only [enOp_apply, Derivation.leibniz, hφt a, smul_eq_mul, smul_zero,
      zero_mul, sub_zero]
    have h1F := congrArg (algebraMap ℂ F) h1
    simp only [Algebra.smul_def, map_mul] at hw0 h1F ⊢
    linear_combination φ a * hw0 - (w * φ a) * h1F
  · intro a
    show enOp ħ q Dt 0 (w * (κ • sigmaPi ħ q Dx A φ a))
        + (2 * (m : ℂ) * (c : ℂ) ^ 2) • (w * (κ • sigmaPi ħ q Dx A φ a))
      = (c : ℂ) • sigmaPi ħ q Dx A (fun b => w * φ b) a
    rw [sigmaPi_mul_of_const ħ q Dx A w hwx]
    simp only [enOp_apply, Derivation.leibniz, Derivation.map_smul, hχt a, smul_eq_mul,
      smul_zero, mul_zero, zero_add, zero_mul, sub_zero]
    have h2F := congrArg (algebraMap ℂ F) h2
    simp only [Algebra.smul_def, map_mul, map_add, map_pow, map_ofNat] at hw0 h2F ⊢
    linear_combination (algebraMap ℂ F κ * sigmaPi ħ q Dx A φ a) * hw0
      + (w * sigmaPi ħ q Dx A φ a) * h2F

/-- Exact stationary solutions. If `φ` is constant in time with `(σ · π)² φ = lam φ` and `e` is
a root of `e (e + 2 m c²) = c² lam` with `e + 2 m c² ≠ 0`, then the pair `w φ`,
`w (c / (e + 2 m c²)) (σ · π) φ` solves the Dirac block system exactly. Both roots qualify. -/
theorem stationary_blocks {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m c q : ℝ)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (φ : Fin 2 → F)
    (lam e : ℝ)
    (hφt : ∀ a, Dt (φ a) = 0) (hχt : ∀ a, Dt (sigmaPi ħ q Dx A φ a) = 0)
    (hlam : ∀ a, sigmaPi ħ q Dx A (sigmaPi ħ q Dx A φ) a = (lam : ℂ) • φ a)
    (he : e * (e + 2 * m * c ^ 2) = c ^ 2 * lam) (hne : e + 2 * m * c ^ 2 ≠ 0)
    (w : F) (hw0 : (I * (ħ : ℂ)) • Dt w = (e : ℂ) • w) (hwx : ∀ j, Dx j w = 0) :
    IsDiracBlocks ħ m c q Dt Dx 0 A (fun a => w * φ a)
      (fun a => w * (((c : ℂ) / ((e : ℂ) + 2 * (m : ℂ) * (c : ℂ) ^ 2))
        • sigmaPi ħ q Dx A φ a)) := by
  have hne' : (e : ℂ) + 2 * (m : ℂ) * (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hne
  have he' : (e : ℂ) * ((e : ℂ) + 2 * (m : ℂ) * (c : ℂ) ^ 2) = (c : ℂ) ^ 2 * (lam : ℂ) := by
    exact_mod_cast he
  refine stationary_blocks_aux ħ m c q Dt Dx A φ lam e _ hφt hχt hlam ?_ ?_ w hw0 hwx
  · calc (c : ℂ) * ((c : ℂ) / ((e : ℂ) + 2 * (m : ℂ) * (c : ℂ) ^ 2)) * (lam : ℂ)
        = ((c : ℂ) ^ 2 * (lam : ℂ)) / ((e : ℂ) + 2 * (m : ℂ) * (c : ℂ) ^ 2) := by ring
      _ = ((e : ℂ) * ((e : ℂ) + 2 * (m : ℂ) * (c : ℂ) ^ 2))
            / ((e : ℂ) + 2 * (m : ℂ) * (c : ℂ) ^ 2) := by rw [he']
      _ = (e : ℂ) := mul_div_cancel_right₀ _ hne'
  · exact div_mul_cancel₀ _ hne'

/-- The Pauli defect of a stationary state: the time factor of energy `e` on an eigenfunction of
`(σ · π)²` with eigenvalue `lam` fails the Pauli equation by `(e - lam / (2m))` times itself. -/
theorem stationary_defect {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m q : ℝ)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F)
    (hxx : ∀ j k f, Dx j (Dx k f) = Dx k (Dx j f)) (A : Fin 3 → F) (φ : Fin 2 → F)
    (lam e : ℝ) (hφt : ∀ a, Dt (φ a) = 0)
    (hlam : ∀ a, sigmaPi ħ q Dx A (sigmaPi ħ q Dx A φ) a = (lam : ℂ) • φ a)
    (w : F) (hw0 : (I * (ħ : ℂ)) • Dt w = (e : ℂ) • w) (hwx : ∀ j, Dx j w = 0) (a : Fin 2) :
    pauliDefect ħ m q Dt Dx 0 A (fun b => w * φ b) a
      = ((e : ℂ) - (lam : ℂ) / (2 * (m : ℂ))) • (w * φ a) := by
  rw [pauliDefect_eq ħ m q Dt Dx hxx 0 A _ a]
  have e1 : sigmaPi ħ q Dx A (sigmaPi ħ q Dx A (fun b => w * φ b)) a
      = w * ((lam : ℂ) • φ a) := by
    have e0 : sigmaPi ħ q Dx A (fun b => w * φ b) = fun b => w * sigmaPi ħ q Dx A φ b :=
      funext fun b => sigmaPi_mul_of_const ħ q Dx A w hwx φ b
    rw [e0, sigmaPi_mul_of_const ħ q Dx A w hwx, hlam a]
  have hs : (e : ℂ) - (lam : ℂ) / (2 * (m : ℂ)) = (e : ℂ) - 1 / (2 * (m : ℂ)) * (lam : ℂ) := by
    ring
  rw [e1, hs]
  simp only [enOp_apply, Derivation.leibniz, hφt a, smul_eq_mul, smul_zero,
    zero_mul, sub_zero]
  simp only [Algebra.smul_def, map_mul, map_sub] at hw0 ⊢
  linear_combination φ a * hw0

/-- A stationary solution of the Dirac block system in a magnetic field has a large pair that
is an exact eigenfunction of `(σ · π)²`: `c² (σ · π)² φ = e (e + 2 m c²) φ`. So the large pair
obeys the Pauli eigenvalue equation with the energy `e + e² / (2 m c²)`: the correction to the
Pauli energy is the energy times `e / (2 m c²)`. -/
theorem stationary_blocks_pauli {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m c q : ℝ)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F) (Φ : F) (A : Fin 3 → F)
    (φ χ : Fin 2 → F) (e : ℝ) (h : IsDiracBlocks ħ m c q Dt Dx Φ A φ χ)
    (hφ : ∀ a, enOp ħ q Dt Φ (φ a) = (e : ℂ) • φ a)
    (hχ : ∀ a, enOp ħ q Dt Φ (χ a) = (e : ℂ) • χ a) (a : Fin 2) :
    ((c : ℂ) ^ 2) • sigmaPi ħ q Dx A (sigmaPi ħ q Dx A φ) a
      = ((e : ℂ) * ((e : ℂ) + 2 * (m : ℂ) * (c : ℂ) ^ 2)) • φ a := by
  have e2 : (fun b => (c : ℂ) • sigmaPi ħ q Dx A φ b)
      = fun b => ((e : ℂ) + 2 * (m : ℂ) * (c : ℂ) ^ 2) • χ b := by
    funext b
    rw [← h.2 b, hχ b, add_smul]
  have h3 : (c : ℂ) • sigmaPi ħ q Dx A (sigmaPi ħ q Dx A φ) a
      = ((e : ℂ) + 2 * (m : ℂ) * (c : ℂ) ^ 2) • sigmaPi ħ q Dx A χ a := by
    rw [← sigmaPi_smul, e2, sigmaPi_smul]
  have h1 := h.1 a
  rw [hφ a] at h1
  calc ((c : ℂ) ^ 2) • sigmaPi ħ q Dx A (sigmaPi ħ q Dx A φ) a
      = (c : ℂ) • ((c : ℂ) • sigmaPi ħ q Dx A (sigmaPi ħ q Dx A φ) a) := by
        rw [smul_smul, sq]
    _ = ((e : ℂ) + 2 * (m : ℂ) * (c : ℂ) ^ 2) • ((c : ℂ) • sigmaPi ħ q Dx A χ a) := by
        rw [h3, smul_comm]
    _ = ((e : ℂ) * ((e : ℂ) + 2 * (m : ℂ) * (c : ℂ) ^ 2)) • φ a := by
        rw [← h1, smul_smul, mul_comm]

/-! ## 9. The two energy roots -/

/-- The upper (particle) root of `e (e + 2 m c²) = 2 m c² ε`: the Dirac energy above the rest
energy of a state whose Pauli energy is `ε`. -/
noncomputable def eUp (m c ε : ℝ) : ℝ :=
  Real.sqrt ((m * c ^ 2) ^ 2 + 2 * (m * c ^ 2) * ε) - m * c ^ 2

/-- The lower root of the same equation. -/
noncomputable def eDown (m c ε : ℝ) : ℝ :=
  -Real.sqrt ((m * c ^ 2) ^ 2 + 2 * (m * c ^ 2) * ε) - m * c ^ 2

theorem eUp_root (m c ε : ℝ) (hrad : 0 ≤ (m * c ^ 2) ^ 2 + 2 * (m * c ^ 2) * ε) :
    eUp m c ε * (eUp m c ε + 2 * m * c ^ 2) = c ^ 2 * (2 * m * ε) := by
  have h := Real.sq_sqrt hrad
  unfold eUp
  linear_combination h

theorem eDown_root (m c ε : ℝ) (hrad : 0 ≤ (m * c ^ 2) ^ 2 + 2 * (m * c ^ 2) * ε) :
    eDown m c ε * (eDown m c ε + 2 * m * c ^ 2) = c ^ 2 * (2 * m * ε) := by
  have h := Real.sq_sqrt hrad
  unfold eDown
  linear_combination h

theorem rest_le_sqrt (m c ε : ℝ) (hm : 0 < m) (hε : 0 ≤ ε) :
    m * c ^ 2 ≤ Real.sqrt ((m * c ^ 2) ^ 2 + 2 * (m * c ^ 2) * ε) := by
  have hM : 0 ≤ m * c ^ 2 := by positivity
  calc m * c ^ 2 = Real.sqrt ((m * c ^ 2) ^ 2) := (Real.sqrt_sq hM).symm
    _ ≤ Real.sqrt ((m * c ^ 2) ^ 2 + 2 * (m * c ^ 2) * ε) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hM hε])

/-- The upper root is not negative. -/
theorem eUp_nonneg (m c ε : ℝ) (hm : 0 < m) (hε : 0 ≤ ε) : 0 ≤ eUp m c ε := by
  have h := rest_le_sqrt m c ε hm hε
  unfold eUp
  linarith

/-- The upper root is at most the Pauli energy. -/
theorem eUp_le (m c ε : ℝ) (hm : 0 < m) (hε : 0 ≤ ε) : eUp m c ε ≤ ε := by
  have hM : 0 ≤ m * c ^ 2 := by positivity
  have h : Real.sqrt ((m * c ^ 2) ^ 2 + 2 * (m * c ^ 2) * ε) ≤ m * c ^ 2 + ε := by
    calc Real.sqrt ((m * c ^ 2) ^ 2 + 2 * (m * c ^ 2) * ε)
        ≤ Real.sqrt ((m * c ^ 2 + ε) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
      _ = m * c ^ 2 + ε := Real.sqrt_sq (by linarith)
  unfold eUp
  linarith

/-- The upper root falls short of the Pauli energy by at most `ε² / (2 m c²)`. -/
theorem eUp_gap_le (m c ε : ℝ) (hm : 0 < m) (hc : c ≠ 0) (hε : 0 ≤ ε) :
    ε - eUp m c ε ≤ ε ^ 2 / (2 * (m * c ^ 2)) := by
  have hrad : 0 ≤ (m * c ^ 2) ^ 2 + 2 * (m * c ^ 2) * ε := by positivity
  have hroot := eUp_root m c ε hrad
  have h0 := eUp_nonneg m c ε hm hε
  have h1 := eUp_le m c ε hm hε
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- As the speed of light grows the upper root tends to the Pauli energy. -/
theorem eUp_tendsto (m ε : ℝ) (hm : 0 < m) (hε : 0 ≤ ε) :
    Filter.Tendsto (fun c : ℝ => eUp m c ε) Filter.atTop (nhds ε) := by
  have h0 : Filter.Tendsto (fun c : ℝ => ε ^ 2 / (2 * (m * c ^ 2))) Filter.atTop (nhds 0) := by
    apply Filter.Tendsto.div_atTop tendsto_const_nhds
    apply Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    exact Filter.Tendsto.const_mul_atTop hm (Filter.tendsto_pow_atTop two_ne_zero)
  have hlow : Filter.Tendsto (fun c : ℝ => ε - ε ^ 2 / (2 * (m * c ^ 2))) Filter.atTop
      (nhds ε) := by
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with c hc
    have := eUp_gap_le m c ε hm hc.ne' hε
    linarith
  · exact Filter.Eventually.of_forall fun c => eUp_le m c ε hm hε

/-- The upper root keeps `e + 2 m c²` away from zero. -/
theorem eUp_add_ne (m c ε : ℝ) (hm : 0 < m) (hc : c ≠ 0) (hε : 0 ≤ ε) :
    eUp m c ε + 2 * m * c ^ 2 ≠ 0 := by
  have hM : 0 < m * c ^ 2 := by positivity
  have h0 := eUp_nonneg m c ε hm hε
  nlinarith

/-- The lower root lies below minus twice the rest energy. -/
theorem eDown_le (m c ε : ℝ) (hm : 0 < m) (hε : 0 ≤ ε) :
    eDown m c ε ≤ -(2 * (m * c ^ 2)) := by
  have h := rest_le_sqrt m c ε hm hε
  unfold eDown
  linarith

/-- For a positive Pauli energy the lower root keeps `e + 2 m c²` away from zero. -/
theorem eDown_add_ne (m c ε : ℝ) (hm : 0 < m) (hc : c ≠ 0) (hε : 0 < ε) :
    eDown m c ε + 2 * m * c ^ 2 ≠ 0 := by
  have hM : 0 < m * c ^ 2 := by positivity
  have h : m * c ^ 2 < Real.sqrt ((m * c ^ 2) ^ 2 + 2 * (m * c ^ 2) * ε) := by
    calc m * c ^ 2 = Real.sqrt ((m * c ^ 2) ^ 2) := (Real.sqrt_sq hM.le).symm
      _ < Real.sqrt ((m * c ^ 2) ^ 2 + 2 * (m * c ^ 2) * ε) :=
          Real.sqrt_lt_sqrt (by positivity) (by nlinarith [mul_pos hM hε])
  unfold eDown
  intro h0
  linarith

/-! ## 10. A uniform magnetic field: the two lowest spin states -/

/-- The potential `A = (0, B₀ X, 0)` has the uniform field `B = (0, 0, B₀)`. -/
theorem landau_field {F : Type*} [CommRing F] [Algebra ℂ F] (B₀ : ℝ)
    (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (X : F)
    (hA0 : A 0 = 0) (hA1 : A 1 = (B₀ : ℂ) • X) (hA2 : A 2 = 0)
    (hX0 : Dx 0 X = 1) (hX2 : Dx 2 X = 0) :
    magB Dx A 0 = 0 ∧ magB Dx A 1 = 0 ∧ magB Dx A 2 = (B₀ : ℂ) • 1 := by
  refine ⟨?_, ?_, ?_⟩
  · show Dx 1 (A 2) - Dx 2 (A 1) = 0
    rw [hA2, hA1, Derivation.map_smul, hX2, map_zero, smul_zero, sub_zero]
  · show Dx 2 (A 0) - Dx 0 (A 2) = 0
    rw [hA0, hA2, map_zero, map_zero, sub_zero]
  · show Dx 0 (A 1) - Dx 1 (A 0) = (B₀ : ℂ) • 1
    rw [hA1, hA0, Derivation.map_smul, hX0, map_zero, sub_zero]

/-- Spin along the field on the lowest orbital: the spin step vanishes. -/
theorem landau_up {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q B₀ β : ℝ) (hβ : ħ * β = q * B₀)
    (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (X G : F)
    (hA0 : A 0 = 0) (hA1 : A 1 = (B₀ : ℂ) • X) (hA2 : A 2 = 0)
    (hG0 : Dx 0 G = -((β : ℂ) • (X * G))) (hG1 : Dx 1 G = 0) (hG2 : Dx 2 G = 0)
    (φ : Fin 2 → F) (hφ0 : φ 0 = G) (hφ1 : φ 1 = 0) (a : Fin 2) :
    sigmaPi ħ q Dx A φ a = 0 := by
  have hβF : algebraMap ℂ F (ħ : ℂ) * algebraMap ℂ F (β : ℂ)
      = algebraMap ℂ F (q : ℂ) * algebraMap ℂ F (B₀ : ℂ) := by
    rw [← map_mul, ← map_mul]
    congr 1
    exact_mod_cast hβ
  fin_cases a
  · simp only [Fin.zero_eta, sigmaPi_zero, hφ0, hφ1, map_zero, mom_apply, hA2, hG2]
    simp only [Algebra.smul_def]
    ring
  · simp only [Fin.mk_one, sigmaPi_one, hφ0, hφ1, map_zero, mom_apply, hA0, hA1, hG0, hG1]
    simp only [Algebra.smul_def, map_mul]
    linear_combination (algebraMap ℂ F I * X * G) * hβF

/-- Spin against the field on the lowest orbital: one spin step. -/
theorem landau_down_step {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q B₀ β : ℝ)
    (hβ : ħ * β = q * B₀)
    (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (X G : F)
    (hA0 : A 0 = 0) (hA1 : A 1 = (B₀ : ℂ) • X) (hA2 : A 2 = 0)
    (hG0 : Dx 0 G = -((β : ℂ) • (X * G))) (hG1 : Dx 1 G = 0) (hG2 : Dx 2 G = 0)
    (φ : Fin 2 → F) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = G) :
    sigmaPi ħ q Dx A φ 0 = (2 * I * (q : ℂ) * (B₀ : ℂ)) • (X * G) ∧
      sigmaPi ħ q Dx A φ 1 = 0 := by
  have hβF : algebraMap ℂ F (ħ : ℂ) * algebraMap ℂ F (β : ℂ)
      = algebraMap ℂ F (q : ℂ) * algebraMap ℂ F (B₀ : ℂ) := by
    rw [← map_mul, ← map_mul]
    congr 1
    exact_mod_cast hβ
  constructor
  · simp only [sigmaPi_zero, hφ0, hφ1, map_zero, mom_apply, hA0, hA1, hG0, hG1]
    simp only [Algebra.smul_def, map_mul, map_ofNat]
    linear_combination (algebraMap ℂ F I * X * G) * hβF
  · simp only [sigmaPi_one, hφ0, hφ1, map_zero, mom_apply, hA2, hG2]
    simp only [Algebra.smul_def]
    ring

/-- Spin against the field on the lowest orbital: the second spin step. -/
theorem landau_down_step2 {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q B₀ β : ℝ)
    (hβ : ħ * β = q * B₀)
    (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (X G : F)
    (hA0 : A 0 = 0) (hA1 : A 1 = (B₀ : ℂ) • X) (hA2 : A 2 = 0)
    (hX0 : Dx 0 X = 1) (hX1 : Dx 1 X = 0) (hX2 : Dx 2 X = 0)
    (hG0 : Dx 0 G = -((β : ℂ) • (X * G))) (hG1 : Dx 1 G = 0) (hG2 : Dx 2 G = 0)
    (ψ : Fin 2 → F) (hψ0 : ψ 0 = (2 * I * (q : ℂ) * (B₀ : ℂ)) • (X * G)) (hψ1 : ψ 1 = 0) :
    sigmaPi ħ q Dx A ψ 0 = 0 ∧
      sigmaPi ħ q Dx A ψ 1 = ((2 * ħ * q * B₀ : ℝ) : ℂ) • G := by
  have hβF : algebraMap ℂ F (ħ : ℂ) * algebraMap ℂ F (β : ℂ)
      = algebraMap ℂ F (q : ℂ) * algebraMap ℂ F (B₀ : ℂ) := by
    rw [← map_mul, ← map_mul]
    congr 1
    exact_mod_cast hβ
  have hI : algebraMap ℂ F I * algebraMap ℂ F I = -1 := by
    rw [← map_mul, I_mul_I, map_neg, map_one]
  constructor
  · simp only [sigmaPi_zero, hψ0, hψ1, map_zero, mom_apply, hA2, Derivation.map_smul,
      Derivation.leibniz, hG2, hX2, smul_eq_mul]
    simp only [Algebra.smul_def]
    ring
  · simp only [sigmaPi_one, hψ0, hψ1, map_zero, mom_apply, hA0, hA1, Derivation.map_smul,
      Derivation.leibniz, hG0, hG1, hX0, hX1, smul_eq_mul]
    push_cast
    simp only [Algebra.smul_def, map_mul, map_ofNat]
    linear_combination
      (-2 * algebraMap ℂ F (ħ : ℂ) * algebraMap ℂ F (q : ℂ) * algebraMap ℂ F (B₀ : ℂ) * G
        + 2 * algebraMap ℂ F (ħ : ℂ) * algebraMap ℂ F (β : ℂ) * algebraMap ℂ F (q : ℂ)
            * algebraMap ℂ F (B₀ : ℂ) * X ^ 2 * G
        - 2 * algebraMap ℂ F (q : ℂ) ^ 2 * algebraMap ℂ F (B₀ : ℂ) ^ 2 * X ^ 2 * G) * hI
      - (2 * algebraMap ℂ F (q : ℂ) * algebraMap ℂ F (B₀ : ℂ) * X ^ 2 * G) * hβF

/-- Spin against the field on the lowest orbital is an eigenfunction of the squared spin step
with eigenvalue `2 ħ q B₀`. -/
theorem landau_down_sq {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q B₀ β : ℝ)
    (hβ : ħ * β = q * B₀)
    (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (X G : F)
    (hA0 : A 0 = 0) (hA1 : A 1 = (B₀ : ℂ) • X) (hA2 : A 2 = 0)
    (hX0 : Dx 0 X = 1) (hX1 : Dx 1 X = 0) (hX2 : Dx 2 X = 0)
    (hG0 : Dx 0 G = -((β : ℂ) • (X * G))) (hG1 : Dx 1 G = 0) (hG2 : Dx 2 G = 0)
    (φ : Fin 2 → F) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = G) (a : Fin 2) :
    sigmaPi ħ q Dx A (sigmaPi ħ q Dx A φ) a = ((2 * ħ * q * B₀ : ℝ) : ℂ) • φ a := by
  have h1 := landau_down_step ħ q B₀ β hβ Dx A X G hA0 hA1 hA2 hG0 hG1 hG2 φ hφ0 hφ1
  have h2 := landau_down_step2 ħ q B₀ β hβ Dx A X G hA0 hA1 hA2 hX0 hX1 hX2 hG0 hG1 hG2
    (sigmaPi ħ q Dx A φ) h1.1 h1.2
  fin_cases a
  · simp only [Fin.zero_eta, h2.1, hφ0, smul_zero]
  · simp only [Fin.mk_one, h2.2, hφ1]

/-! ## 10b. Small identities used for the smooth realization -/

theorem aux_mul_smul_ite {F : Type*} [CommRing F] [Algebra ℂ F] (E : F) (s : ℂ) (p : Prop)
    [Decidable p] : E * (s • (if p then (1 : F) else 0)) = if p then s • E else 0 := by
  split_ifs
  · rw [mul_smul_comm, mul_one]
  · rw [smul_zero, mul_zero]

theorem aux_gauss {F : Type*} [CommRing F] [Algebra ℂ F] (E X : F) (b : ℂ) (p : Prop)
    [Decidable p] :
    E * ((-(b / 2)) • (X • (if p then (1 : F) else 0) + X • (if p then (1 : F) else 0)))
      = if p then -(b • (X * E)) else 0 := by
  split_ifs
  · have h2 : algebraMap ℂ F (b / 2) * 2 = algebraMap ℂ F b := by
      rw [← map_ofNat (algebraMap ℂ F) 2, ← map_mul]
      congr 1
      ring
    simp only [smul_eq_mul, mul_one, Algebra.smul_def, map_neg]
    linear_combination (-(X * E)) * h2
  · simp only [smul_zero, add_zero, mul_zero]

theorem aux_deriv_smul_mul {F : Type*} [CommRing F] [Algebra ℂ F] (D : Derivation ℂ F F)
    (s : ℂ) (X G : F) (hX : D X = 0) (hG : D G = 0) : D (s • (X * G)) = 0 := by
  rw [Derivation.map_smul, Derivation.leibniz, hG, hX, smul_zero, smul_zero, add_zero,
    smul_zero]

theorem aux_smul_add {F : Type*} [CommRing F] [Algebra ℂ F] (a b : ℂ) (h : a + b = 0) (X : F) :
    a • X + b • X = 0 := by
  rw [← add_smul, h, zero_smul]

theorem aux_smul_smul {F : Type*} [CommRing F] [Algebra ℂ F] (a b c : ℂ) (h : a * b = c)
    (X : F) : a • (b • X) = c • X := by
  rw [smul_smul, h]

theorem aux_isUnit {F : Type*} [CommRing F] (a b : F) (h : a * b = 1) : IsUnit a :=
  IsUnit.of_mul_eq_one b h

theorem aux_cancel {F : Type*} [CommRing F] (u v x : F) (h : u * v = 1) : u * (v * x) = x := by
  rw [← mul_assoc, h, one_mul]

theorem sigmaPi_of_zero {F : Type*} [CommRing F] [Algebra ℂ F] (ħ q : ℝ)
    (Dx : Fin 3 → Derivation ℂ F F) (A : Fin 3 → F) (φ : Fin 2 → F) (hφ : ∀ b, φ b = 0)
    (a : Fin 2) : sigmaPi ħ q Dx A φ a = 0 := by
  simp only [sigmaPi, hφ, map_zero, smul_zero, Finset.sum_const_zero]

/-- A stationary state whose energy equals `lam / (2m)` solves the Pauli equation. -/
theorem stationary_isPauli {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m q : ℝ)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F)
    (hxx : ∀ j k f, Dx j (Dx k f) = Dx k (Dx j f)) (A : Fin 3 → F) (φ : Fin 2 → F)
    (lam e : ℝ) (hφt : ∀ a, Dt (φ a) = 0)
    (hlam : ∀ a, sigmaPi ħ q Dx A (sigmaPi ħ q Dx A φ) a = (lam : ℂ) • φ a)
    (hs : (e : ℂ) - (lam : ℂ) / (2 * (m : ℂ)) = 0)
    (w : F) (hw0 : (I * (ħ : ℂ)) • Dt w = (e : ℂ) • w) (hwx : ∀ j, Dx j w = 0) :
    IsPauli ħ m q Dt Dx 0 A (fun b => w * φ b) := by
  rw [isPauli_iff_defect]
  intro a
  rw [stationary_defect ħ m q Dt Dx hxx A φ lam e hφt hlam w hw0 hwx a, hs, zero_smul]

/-- A wave function constant in time on which the spin step vanishes solves the Pauli equation
(no scalar potential), with energy zero. -/
theorem static_kernel_isPauli {F : Type*} [CommRing F] [Algebra ℂ F] (ħ m q : ℝ)
    (Dt : Derivation ℂ F F) (Dx : Fin 3 → Derivation ℂ F F)
    (hxx : ∀ j k f, Dx j (Dx k f) = Dx k (Dx j f)) (A : Fin 3 → F) (φ : Fin 2 → F)
    (hφt : ∀ a, Dt (φ a) = 0) (hσ : ∀ a, sigmaPi ħ q Dx A φ a = 0) :
    IsPauli ħ m q Dt Dx 0 A φ := by
  rw [isPauli_iff_defect]
  intro a
  rw [pauliDefect_eq ħ m q Dt Dx hxx 0 A φ a, sigmaPi_of_zero ħ q Dx A _ hσ a, enOp_apply,
    hφt a, smul_zero, zero_mul, smul_zero, sub_zero, smul_zero, sub_zero]

/-- The derivative of `y ↦ (fderiv f y) v` in the direction `w` is the second derivative of `f`
applied to `w` and then to `v`. Stated for any real normed space. -/
theorem fderiv_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    (hf : ContDiff ℝ ∞ f) (v x w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hf).2).1 x
  have h0 : HasFDerivAt (⇑(ContinuousLinearMap.apply ℝ ℂ v) ∘ fderiv ℝ f)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    HasFDerivAt.comp x (ContinuousLinearMap.hasFDerivAt _) hd.hasFDerivAt
  have h : HasFDerivAt (fun y => fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) x)) x := h0
  rw [h.fderiv]
  rfl

/-! ## 11. Smooth functions on spacetime: the literal setting -/

/-- Spacetime points: coordinate 0 is time, coordinates 1, 2, 3 are space. -/
abbrev Pt : Type := Fin 4 → ℝ

/-- Smooth complex functions on spacetime, as a complex subalgebra of all functions. -/
def smoothAlg : Subalgebra ℂ (Pt → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' := fun {a b} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) => ha.mul hb
  add_mem' := fun {a b} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) => ha.add hb
  algebraMap_mem' := fun c => by
    show ContDiff ℝ ∞ (fun _ : Pt => c)
    exact contDiff_const

/-- The coordinate derivative of a function along axis `μ`: the derivative of `f` at `x` applied
to the unit vector of axis `μ`. -/
noncomputable def pdFun (μ : Fin 4) (f : Pt → ℂ) : Pt → ℂ :=
  fun x => fderiv ℝ f x (Pi.single μ 1)

theorem pdFun_contDiff (μ : Fin 4) {f : Pt → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pdFun μ f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

theorem pdFun_add (μ : Fin 4) {f g : Pt → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    pdFun μ (f + g) = pdFun μ f + pdFun μ g := by
  funext x
  have h1 : DifferentiableAt ℝ f x := (contDiff_infty_iff_fderiv.1 hf).1 x
  have h2 : DifferentiableAt ℝ g x := (contDiff_infty_iff_fderiv.1 hg).1 x
  simp only [pdFun, Pi.add_apply, fderiv_add h1 h2, ContinuousLinearMap.add_apply]

theorem pdFun_smul (μ : Fin 4) (c : ℂ) {f : Pt → ℂ} (hf : ContDiff ℝ ∞ f) :
    pdFun μ (c • f) = c • pdFun μ f := by
  funext x
  have h1 : DifferentiableAt ℝ f x := (contDiff_infty_iff_fderiv.1 hf).1 x
  simp only [pdFun, Pi.smul_apply, fderiv_const_smul h1 c, ContinuousLinearMap.smul_apply]

theorem pdFun_mul (μ : Fin 4) {f g : Pt → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    pdFun μ (f * g) = f * pdFun μ g + g * pdFun μ f := by
  funext x
  have h1 : DifferentiableAt ℝ f x := (contDiff_infty_iff_fderiv.1 hf).1 x
  have h2 : DifferentiableAt ℝ g x := (contDiff_infty_iff_fderiv.1 hg).1 x
  simp only [pdFun, Pi.add_apply, Pi.mul_apply, fderiv_mul h1 h2, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem fderiv_pdFun (ν : Fin 4) {f : Pt → ℂ} (hf : ContDiff ℝ ∞ f) (x w : Pt) :
    fderiv ℝ (pdFun ν f) x w = fderiv ℝ (fderiv ℝ f) x w (Pi.single ν 1) :=
  fderiv_fderiv_apply hf (Pi.single ν 1) x w

/-- Coordinate derivatives of a smooth function commute (symmetry of the second derivative). -/
theorem pdFun_comm (μ ν : Fin 4) {f : Pt → ℂ} (hf : ContDiff ℝ ∞ f) :
    pdFun μ (pdFun ν f) = pdFun ν (pdFun μ f) := by
  funext x
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    (contDiff_infty.1 hf 2).contDiffAt.isSymmSndFDerivAt (by simp)
  show fderiv ℝ (pdFun ν f) x (Pi.single μ 1) = fderiv ℝ (pdFun μ f) x (Pi.single ν 1)
  rw [fderiv_pdFun ν hf, fderiv_pdFun μ hf]
  exact hsymm.eq _ _

/-- The coordinate derivative as a complex linear map on smooth functions. -/
noncomputable def pdLin (μ : Fin 4) : smoothAlg →ₗ[ℂ] smoothAlg where
  toFun f := ⟨pdFun μ f.1, pdFun_contDiff μ f.2⟩
  map_add' f g := Subtype.ext (pdFun_add μ f.2 g.2)
  map_smul' c f := Subtype.ext (pdFun_smul μ c f.2)

/-- The coordinate derivative along axis `μ` as a derivation of the algebra of smooth
functions (the product rule holds). -/
noncomputable def pd (μ : Fin 4) : Derivation ℂ smoothAlg smoothAlg :=
  Derivation.mk' (pdLin μ) fun f g => Subtype.ext (pdFun_mul μ f.2 g.2)

/-- `pd μ` is the honest coordinate derivative. -/
theorem pd_val (μ : Fin 4) (f : smoothAlg) (x : Pt) :
    (pd μ f : Pt → ℂ) x = fderiv ℝ (f : Pt → ℂ) x (Pi.single μ 1) := rfl

theorem pd_comm (μ ν : Fin 4) (f : smoothAlg) : pd μ (pd ν f) = pd ν (pd μ f) :=
  Subtype.ext (pdFun_comm μ ν f.2)

/-- The three space derivatives. -/
noncomputable def pdx (j : Fin 3) : Derivation ℂ smoothAlg smoothAlg := pd j.succ

theorem pdx_comm (j k : Fin 3) (f : smoothAlg) : pdx j (pdx k f) = pdx k (pdx j f) :=
  pd_comm _ _ f

/-- The value at a spacetime point, a complex linear functional on smooth functions. -/
def evalAt (x : Pt) : smoothAlg →ₗ[ℂ] ℂ where
  toFun f := (f : Pt → ℂ) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalAt_mul (x : Pt) (f g : smoothAlg) : evalAt x (f * g) = evalAt x f * evalAt x g :=
  rfl

/-- The coordinate function along axis `μ`. -/
noncomputable def coordFn (μ : Fin 4) : smoothAlg :=
  ⟨fun x => ((x μ : ℝ) : ℂ),
    show ContDiff ℝ ∞ (fun x : Pt => ((x μ : ℝ) : ℂ)) from
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ μ)⟩

/-- The exponential of a smooth function. -/
noncomputable def expFn (g : smoothAlg) : smoothAlg :=
  ⟨fun x => Complex.exp ((g : Pt → ℂ) x),
    show ContDiff ℝ ∞ (fun x : Pt => Complex.exp ((g : Pt → ℂ) x)) from
      ContDiff.cexp (show ContDiff ℝ ∞ (g : Pt → ℂ) from g.2)⟩

theorem pd_coordFn (μ ν : Fin 4) :
    pd μ (coordFn ν) = if μ = ν then 1 else 0 := by
  apply Subtype.ext
  funext x
  have h : HasFDerivAt (fun y : Pt => ((y ν : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_apply ν x)
  show fderiv ℝ (fun y : Pt => ((y ν : ℝ) : ℂ)) x (Pi.single μ 1) = _
  rw [h.fderiv]
  by_cases hμν : μ = ν
  · rw [hμν]
    simp
  · simp [hμν, Ne.symm hμν]

theorem pd_expFn (μ : Fin 4) (g : smoothAlg) :
    pd μ (expFn g) = expFn g * pd μ g := by
  apply Subtype.ext
  funext x
  have h1 : DifferentiableAt ℝ (g : Pt → ℂ) x := (contDiff_infty_iff_fderiv.1 g.2).1 x
  show fderiv ℝ (fun y => Complex.exp ((g : Pt → ℂ) y)) x (Pi.single μ 1) = _
  rw [h1.hasFDerivAt.cexp.fderiv]
  rfl

theorem expFn_add (f g : smoothAlg) : expFn (f + g) = expFn f * expFn g := by
  apply Subtype.ext
  funext x
  exact Complex.exp_add _ _

theorem expFn_zero : expFn 0 = 1 := by
  apply Subtype.ext
  funext x
  exact Complex.exp_zero

/-- The time factor `exp(-i om t)` of angular frequency `om`. -/
noncomputable def tPhase (om : ℝ) : smoothAlg := expFn ((-(I * (om : ℂ))) • coordFn 0)

theorem pd_tPhase (μ : Fin 4) (om : ℝ) :
    pd μ (tPhase om) = if μ = 0 then (-(I * (om : ℂ))) • tPhase om else 0 := by
  rw [tPhase, pd_expFn, Derivation.map_smul, pd_coordFn]
  exact aux_mul_smul_ite _ _ _

theorem tPhase_time (om : ℝ) : pd 0 (tPhase om) = (-(I * (om : ℂ))) • tPhase om := by
  rw [pd_tPhase, if_pos rfl]

theorem tPhase_space (om : ℝ) (j : Fin 3) : pdx j (tPhase om) = 0 := by
  show pd j.succ (tPhase om) = 0
  rw [pd_tPhase, if_neg (Fin.succ_ne_zero j)]

theorem tPhase_mul_neg (om : ℝ) : tPhase om * tPhase (-om) = 1 := by
  rw [tPhase, tPhase, ← expFn_add, ← expFn_zero]
  congr 1
  refine aux_smul_add _ _ ?_ _
  push_cast
  ring

theorem tPhase_isUnit (om : ℝ) : IsUnit (tPhase om) :=
  aux_isUnit _ _ (tPhase_mul_neg om)

/-- The time factor of energy `E`: `i ħ D_t w = E w`. -/
theorem tPhase_energy (ħ E : ℝ) (hħ : ħ ≠ 0) :
    (I * (ħ : ℂ)) • pd 0 (tPhase (E / ħ)) = (E : ℂ) • tPhase (E / ħ) := by
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
  rw [tPhase_time]
  refine aux_smul_smul _ _ _ ?_ _
  push_cast
  calc I * (ħ : ℂ) * -(I * ((E : ℂ) / (ħ : ℂ)))
      = -(I * I) * ((ħ : ℂ) * ((E : ℂ) / (ħ : ℂ))) := by ring
    _ = (E : ℂ) := by
        rw [I_mul_I, neg_neg, one_mul]
        field_simp

/-- The time factor has modulus one at every point. -/
theorem norm_tPhase (om : ℝ) (x : Pt) : ‖evalAt x (tPhase om)‖ = 1 := by
  show ‖Complex.exp ((-(I * (om : ℂ))) * ((x 0 : ℝ) : ℂ))‖ = 1
  rw [Complex.norm_exp]
  simp

/-- The rest-energy phase `exp(-i m c² t / ħ)`. -/
noncomputable def restPhase (ħ m c : ℝ) : smoothAlg := tPhase (m * c ^ 2 / ħ)

theorem restPhase_time (ħ m c : ℝ) (hħ : ħ ≠ 0) :
    (I * (ħ : ℂ)) • pd 0 (restPhase ħ m c) = ((m : ℂ) * (c : ℂ) ^ 2) • restPhase ħ m c := by
  have h := tPhase_energy ħ (m * c ^ 2) hħ
  push_cast at h
  exact h

theorem restPhase_space (ħ m c : ℝ) (j : Fin 3) : pdx j (restPhase ħ m c) = 0 :=
  tPhase_space _ j

theorem restPhase_isUnit (ħ m c : ℝ) : IsUnit (restPhase ħ m c) := tPhase_isUnit _

/-! ## 12. The literal statement for smooth wave functions -/

/-- On smooth functions the Dirac equation with the rest-energy phase taken out is the two-block
system. -/
theorem dirac_iff_blocks_smooth (ħ m c q : ℝ) (hħ : ħ ≠ 0) (Φ : smoothAlg)
    (A : Fin 3 → smoothAlg) (φ χ : Fin 2 → smoothAlg) :
    IsDirac ħ m c q (pd 0) pdx Φ A
        (Sum.elim (fun a => restPhase ħ m c * φ a) (fun a => restPhase ħ m c * χ a)) ↔
      IsDiracBlocks ħ m c q (pd 0) pdx Φ A φ χ :=
  dirac_iff_blocks ħ m c q (pd 0) pdx Φ A (restPhase ħ m c) (restPhase_time ħ m c hħ)
    (restPhase_space ħ m c) (restPhase_isUnit ħ m c) φ χ

/-- HEADLINE (exact reduction, smooth wave functions on spacetime, honest coordinate
derivatives, any smooth potentials). Every smooth solution `ψ` of the Dirac equation is the
rest-energy phase times a large pair `φ` and a small pair `χ`; these obey the two-block system;
and at every spacetime point `φ` fails the Pauli equation, with its spin-magnetic coupling, by
exactly `1 / (2 m c²)` times the spin step of the energy operator on `c χ`. -/
theorem dirac_reduction_smooth (ħ m c q : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0)
    (Φ : smoothAlg) (A : Fin 3 → smoothAlg) (ψ : Fin 2 ⊕ Fin 2 → smoothAlg)
    (hψ : IsDirac ħ m c q (pd 0) pdx Φ A ψ) :
    ∃ φ χ : Fin 2 → smoothAlg,
      (∀ a, ψ (Sum.inl a) = restPhase ħ m c * φ a) ∧
      (∀ a, ψ (Sum.inr a) = restPhase ħ m c * χ a) ∧
      IsDiracBlocks ħ m c q (pd 0) pdx Φ A φ χ ∧
      ∀ (a : Fin 2) (x : Pt),
        evalAt x (pauliDefect ħ m q (pd 0) pdx Φ A φ a)
          = -(1 / (2 * (m : ℂ) * (c : ℂ) ^ 2))
            * evalAt x (sigmaPi ħ q pdx A (fun b => enOp ħ q (pd 0) Φ ((c : ℂ) • χ b)) a) := by
  have huv : restPhase ħ m c * tPhase (-(m * c ^ 2 / ħ)) = 1 := tPhase_mul_neg _
  have e : Sum.elim (fun a => restPhase ħ m c * (tPhase (-(m * c ^ 2 / ħ)) * ψ (Sum.inl a)))
      (fun a => restPhase ħ m c * (tPhase (-(m * c ^ 2 / ħ)) * ψ (Sum.inr a))) = ψ := by
    funext s
    rcases s with a | a
    · exact aux_cancel _ _ _ huv
    · exact aux_cancel _ _ _ huv
  have hb : IsDiracBlocks ħ m c q (pd 0) pdx Φ A
      (fun a => tPhase (-(m * c ^ 2 / ħ)) * ψ (Sum.inl a))
      (fun a => tPhase (-(m * c ^ 2 / ħ)) * ψ (Sum.inr a)) := by
    rw [← dirac_iff_blocks_smooth ħ m c q hħ Φ A, e]
    exact hψ
  refine ⟨_, _, fun a => ?_, fun a => ?_, hb, fun a x => ?_⟩
  · exact (aux_cancel _ _ _ huv).symm
  · exact (aux_cancel _ _ _ huv).symm
  · rw [pauliDefect_of_blocks ħ m c q hm hc (pd 0) pdx pdx_comm Φ A _ _ hb a, LinearMap.map_neg,
      LinearMap.map_smul, smul_eq_mul, neg_mul]

/-- HEADLINE (the low-velocity limit, smooth wave functions). Take smooth solutions of the Dirac
equation whose speed of light tends to infinity, in fixed potentials, each written as its
rest-energy phase times a large pair `φ n` and a small pair `χ n`. If at a spacetime point the
spin step of the energy operator on the velocity-scaled small pair `c χ` stays bounded, then at
that point the Pauli defect of the large pair tends to zero. -/
theorem pauli_limit_smooth (ħ m q : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (Φ : smoothAlg)
    (A : Fin 3 → smoothAlg) (c : ℕ → ℝ) (hc : Filter.Tendsto c Filter.atTop Filter.atTop)
    (φ χ : ℕ → Fin 2 → smoothAlg)
    (hD : ∀ n, IsDirac ħ m (c n) q (pd 0) pdx Φ A
      (Sum.elim (fun a => restPhase ħ m (c n) * φ n a) (fun a => restPhase ħ m (c n) * χ n a)))
    (a : Fin 2) (x : Pt) (M : ℝ)
    (hM : ∀ n, ‖evalAt x
      (sigmaPi ħ q pdx A (fun b => enOp ħ q (pd 0) Φ ((c n : ℂ) • χ n b)) a)‖ ≤ M) :
    Filter.Tendsto (fun n => evalAt x (pauliDefect ħ m q (pd 0) pdx Φ A (φ n) a))
      Filter.atTop (nhds 0) :=
  pauli_limit ħ m q hm (pd 0) pdx pdx_comm Φ A c hc φ χ
    (fun n => (dirac_iff_blocks_smooth ħ m (c n) q hħ Φ A (φ n) (χ n)).1 (hD n))
    (evalAt x) a M hM

/-! ## 13. A uniform magnetic field: exact solutions, their limit, and the lower root -/

/-- The Gaussian `exp(-β x² / 2)` in the first space coordinate. -/
noncomputable def gauss (β : ℝ) : smoothAlg :=
  expFn ((-((β : ℂ) / 2)) • (coordFn 1 * coordFn 1))

theorem pd_gauss (μ : Fin 4) (β : ℝ) :
    pd μ (gauss β) = if μ = 1 then -((β : ℂ) • (coordFn 1 * gauss β)) else 0 := by
  rw [gauss, pd_expFn, Derivation.map_smul, Derivation.leibniz, pd_coordFn]
  exact aux_gauss _ _ _ _

theorem gauss_ne_zero (β : ℝ) (x : Pt) : evalAt x (gauss β) ≠ 0 := Complex.exp_ne_zero _

/-- The vector potential `A = (0, B₀ x, 0)` of a uniform magnetic field `B₀` along the third
axis. -/
noncomputable def landauA (B₀ : ℝ) : Fin 3 → smoothAlg := ![0, (B₀ : ℂ) • coordFn 1, 0]

/-- The lowest orbital with spin along the field. -/
noncomputable def spinUp (β : ℝ) : Fin 2 → smoothAlg := ![gauss β, 0]

/-- The lowest orbital with spin against the field. -/
noncomputable def spinDown (β : ℝ) : Fin 2 → smoothAlg := ![0, gauss β]

theorem pdx_coord_zero : pdx 0 (coordFn 1) = 1 := by
  show pd 1 (coordFn 1) = 1
  rw [pd_coordFn, if_pos rfl]

theorem pdx_coord_one : pdx 1 (coordFn 1) = 0 := by
  show pd 2 (coordFn 1) = 0
  rw [pd_coordFn, if_neg (by decide)]

theorem pdx_coord_two : pdx 2 (coordFn 1) = 0 := by
  show pd 3 (coordFn 1) = 0
  rw [pd_coordFn, if_neg (by decide)]

theorem pdx_gauss_zero (β : ℝ) : pdx 0 (gauss β) = -((β : ℂ) • (coordFn 1 * gauss β)) := by
  show pd 1 (gauss β) = _
  rw [pd_gauss, if_pos rfl]

theorem pdx_gauss_one (β : ℝ) : pdx 1 (gauss β) = 0 := by
  show pd 2 (gauss β) = 0
  rw [pd_gauss, if_neg (by decide)]

theorem pdx_gauss_two (β : ℝ) : pdx 2 (gauss β) = 0 := by
  show pd 3 (gauss β) = 0
  rw [pd_gauss, if_neg (by decide)]

theorem pd_time_gauss (β : ℝ) : pd 0 (gauss β) = 0 := by
  rw [pd_gauss, if_neg (by decide)]

theorem pd_time_coord : pd 0 (coordFn 1) = 0 := by
  rw [pd_coordFn, if_neg (by decide)]

/-- The field of `landauA` is uniform: `B = (0, 0, B₀)`. -/
theorem landau_field_smooth (B₀ : ℝ) :
    magB pdx (landauA B₀) 0 = 0 ∧ magB pdx (landauA B₀) 1 = 0 ∧
      magB pdx (landauA B₀) 2 = (B₀ : ℂ) • 1 :=
  landau_field B₀ pdx (landauA B₀) (coordFn 1) rfl rfl rfl pdx_coord_zero pdx_coord_two

/-- Spin along the field: the spin step of the lowest orbital vanishes. -/
theorem spinUp_step (ħ q B₀ : ℝ) (hħ : ħ ≠ 0) (a : Fin 2) :
    sigmaPi ħ q pdx (landauA B₀) (spinUp (q * B₀ / ħ)) a = 0 :=
  landau_up ħ q B₀ (q * B₀ / ħ) (by field_simp) pdx (landauA B₀) (coordFn 1)
    (gauss (q * B₀ / ħ)) rfl rfl rfl (pdx_gauss_zero _) (pdx_gauss_one _) (pdx_gauss_two _)
    (spinUp _) rfl rfl a

/-- Spin against the field: the lowest orbital is an eigenfunction of the squared spin step
with eigenvalue `2 ħ q B₀`. -/
theorem spinDown_sq (ħ q B₀ : ℝ) (hħ : ħ ≠ 0) (a : Fin 2) :
    sigmaPi ħ q pdx (landauA B₀) (sigmaPi ħ q pdx (landauA B₀) (spinDown (q * B₀ / ħ))) a
      = ((2 * ħ * q * B₀ : ℝ) : ℂ) • spinDown (q * B₀ / ħ) a :=
  landau_down_sq ħ q B₀ (q * B₀ / ħ) (by field_simp) pdx (landauA B₀) (coordFn 1)
    (gauss (q * B₀ / ħ)) rfl rfl rfl pdx_coord_zero pdx_coord_one pdx_coord_two
    (pdx_gauss_zero _) (pdx_gauss_one _) (pdx_gauss_two _) (spinDown _) rfl rfl a

theorem spinDown_time (β : ℝ) : ∀ a, pd 0 (spinDown β a) = 0 := by
  rw [Fin.forall_fin_two]
  constructor
  · show pd 0 (0 : smoothAlg) = 0
    exact map_zero _
  · show pd 0 (gauss β) = 0
    exact pd_time_gauss β

theorem spinDown_step_time (ħ q B₀ : ℝ) (hħ : ħ ≠ 0) :
    ∀ a, pd 0 (sigmaPi ħ q pdx (landauA B₀) (spinDown (q * B₀ / ħ)) a) = 0 := by
  have h := landau_down_step ħ q B₀ (q * B₀ / ħ) (by field_simp) pdx (landauA B₀) (coordFn 1)
    (gauss (q * B₀ / ħ)) rfl rfl rfl (pdx_gauss_zero _) (pdx_gauss_one _) (pdx_gauss_two _)
    (spinDown _) rfl rfl
  rw [Fin.forall_fin_two]
  constructor
  · rw [h.1]
    exact aux_deriv_smul_mul (pd 0) _ _ _ pd_time_coord (pd_time_gauss _)
  · rw [h.2, map_zero]

/-- The large pair of the state with spin against the field and energy `e` above rest. -/
noncomputable def landauLarge (ħ β e : ℝ) : Fin 2 → smoothAlg :=
  fun a => tPhase (e / ħ) * spinDown β a

/-- The small pair that goes with `landauLarge` at speed of light `c`. -/
noncomputable def landauSmall (ħ m c q B₀ e : ℝ) : Fin 2 → smoothAlg :=
  fun a => tPhase (e / ħ) * (((c : ℂ) / ((e : ℂ) + 2 * (m : ℂ) * (c : ℂ) ^ 2))
    • sigmaPi ħ q pdx (landauA B₀) (spinDown (q * B₀ / ħ)) a)

/-- For either root `e` of `e (e + 2 m c²) = c² (2 ħ q B₀)` the pairs `landauLarge`,
`landauSmall` solve the Dirac block system in the uniform field exactly. -/
theorem landau_blocks (ħ m c q B₀ e : ℝ) (hħ : ħ ≠ 0)
    (he : e * (e + 2 * m * c ^ 2) = c ^ 2 * (2 * ħ * q * B₀)) (hne : e + 2 * m * c ^ 2 ≠ 0) :
    IsDiracBlocks ħ m c q (pd 0) pdx 0 (landauA B₀) (landauLarge ħ (q * B₀ / ħ) e)
      (landauSmall ħ m c q B₀ e) :=
  stationary_blocks ħ m c q (pd 0) pdx (landauA B₀) (spinDown (q * B₀ / ħ)) (2 * ħ * q * B₀) e
    (spinDown_time _) (spinDown_step_time ħ q B₀ hħ) (spinDown_sq ħ q B₀ hħ) he hne
    (tPhase (e / ħ)) (tPhase_energy ħ e hħ) (tPhase_space _)

/-- The same pairs, with the rest-energy phase put back, solve the Dirac equation itself. -/
theorem landau_dirac (ħ m c q B₀ e : ℝ) (hħ : ħ ≠ 0)
    (he : e * (e + 2 * m * c ^ 2) = c ^ 2 * (2 * ħ * q * B₀)) (hne : e + 2 * m * c ^ 2 ≠ 0) :
    IsDirac ħ m c q (pd 0) pdx 0 (landauA B₀)
      (Sum.elim (fun a => restPhase ħ m c * landauLarge ħ (q * B₀ / ħ) e a)
        (fun a => restPhase ħ m c * landauSmall ħ m c q B₀ e a)) :=
  (dirac_iff_blocks_smooth ħ m c q hħ 0 (landauA B₀) _ _).2 (landau_blocks ħ m c q B₀ e hħ he hne)

/-- The Pauli defect of `landauLarge` at energy `e`, at a point: its size is `|e - ħ q B₀ / m|`
times the size of the orbital there. -/
theorem landau_defect_norm (ħ m q B₀ e : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (a : Fin 2) (x : Pt) :
    ‖evalAt x (pauliDefect ħ m q (pd 0) pdx 0 (landauA B₀) (landauLarge ħ (q * B₀ / ħ) e) a)‖
      = |e - ħ * q * B₀ / m| * ‖evalAt x (spinDown (q * B₀ / ħ) a)‖ := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have hd := stationary_defect ħ m q (pd 0) pdx pdx_comm (landauA B₀) (spinDown (q * B₀ / ħ))
    (2 * ħ * q * B₀) e (spinDown_time _) (spinDown_sq ħ q B₀ hħ) (tPhase (e / ħ))
    (tPhase_energy ħ e hħ) (tPhase_space _) a
  have hs : (e : ℂ) - ((2 * ħ * q * B₀ : ℝ) : ℂ) / (2 * (m : ℂ))
      = ((e - ħ * q * B₀ / m : ℝ) : ℂ) := by
    push_cast
    field_simp
  show ‖evalAt x (pauliDefect ħ m q (pd 0) pdx 0 (landauA B₀)
    (fun b => tPhase (e / ħ) * spinDown (q * B₀ / ħ) b) a)‖ = _
  rw [hd, hs, LinearMap.map_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    evalAt_mul, norm_mul, norm_tPhase, one_mul]

/-- The upper root solves the root equation of the uniform field. -/
theorem landau_upper_root (ħ m c q B₀ : ℝ) (hm : 0 < m) (h0 : 0 ≤ ħ * q * B₀) :
    eUp m c (ħ * q * B₀ / m) * (eUp m c (ħ * q * B₀ / m) + 2 * m * c ^ 2)
      = c ^ 2 * (2 * ħ * q * B₀) := by
  have hrad : 0 ≤ (m * c ^ 2) ^ 2 + 2 * (m * c ^ 2) * (ħ * q * B₀ / m) := by positivity
  rw [eUp_root m c (ħ * q * B₀ / m) hrad]
  field_simp

/-- The lower root solves the same equation. -/
theorem landau_lower_root (ħ m c q B₀ : ℝ) (hm : 0 < m) (h0 : 0 ≤ ħ * q * B₀) :
    eDown m c (ħ * q * B₀ / m) * (eDown m c (ħ * q * B₀ / m) + 2 * m * c ^ 2)
      = c ^ 2 * (2 * ħ * q * B₀) := by
  have hrad : 0 ≤ (m * c ^ 2) ^ 2 + 2 * (m * c ^ 2) * (ħ * q * B₀ / m) := by positivity
  rw [eDown_root m c (ħ * q * B₀ / m) hrad]
  field_simp

/-- HEADLINE (existence in a field that is not zero). For every speed of light the upper root
gives an exact smooth solution of the Dirac equation in the uniform magnetic field `B₀`, with
the lowest orbital and spin against the field as its large pair. -/
theorem landau_upper_dirac (ħ m c q B₀ : ℝ) (hħ : ħ ≠ 0) (hm : 0 < m) (hc : c ≠ 0)
    (h0 : 0 ≤ ħ * q * B₀) :
    IsDirac ħ m c q (pd 0) pdx 0 (landauA B₀)
      (Sum.elim
        (fun a => restPhase ħ m c
          * landauLarge ħ (q * B₀ / ħ) (eUp m c (ħ * q * B₀ / m)) a)
        (fun a => restPhase ħ m c
          * landauSmall ħ m c q B₀ (eUp m c (ħ * q * B₀ / m)) a)) :=
  landau_dirac ħ m c q B₀ _ hħ (landau_upper_root ħ m c q B₀ hm h0)
    (eUp_add_ne m c (ħ * q * B₀ / m) hm hc (div_nonneg h0 hm.le))

/-- The Pauli defect of the upper-root solution at a point is at most `ε² / (2 m c²)` times the
size of the orbital there, `ε = ħ q B₀ / m` the Pauli energy. -/
theorem landau_upper_defect_le (ħ m c q B₀ : ℝ) (hħ : ħ ≠ 0) (hm : 0 < m) (hc : c ≠ 0)
    (h0 : 0 ≤ ħ * q * B₀) (a : Fin 2) (x : Pt) :
    ‖evalAt x (pauliDefect ħ m q (pd 0) pdx 0 (landauA B₀)
        (landauLarge ħ (q * B₀ / ħ) (eUp m c (ħ * q * B₀ / m))) a)‖
      ≤ (ħ * q * B₀ / m) ^ 2 / (2 * (m * c ^ 2)) * ‖evalAt x (spinDown (q * B₀ / ħ) a)‖ := by
  have hε : 0 ≤ ħ * q * B₀ / m := div_nonneg h0 hm.le
  rw [landau_defect_norm ħ m q B₀ _ hħ hm.ne' a x,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (eUp_le m c _ hm hε))]
  exact mul_le_mul_of_nonneg_right (eUp_gap_le m c _ hm hc hε) (norm_nonneg _)

/-- HEADLINE (the limit is reached). As the speed of light grows, the Pauli defect of the exact
upper-root solutions in the uniform field tends to zero at every spacetime point. -/
theorem landau_upper_tendsto (ħ m q B₀ : ℝ) (hħ : ħ ≠ 0) (hm : 0 < m) (h0 : 0 ≤ ħ * q * B₀)
    (a : Fin 2) (x : Pt) :
    Filter.Tendsto (fun c : ℝ => evalAt x (pauliDefect ħ m q (pd 0) pdx 0 (landauA B₀)
        (landauLarge ħ (q * B₀ / ħ) (eUp m c (ħ * q * B₀ / m))) a)) Filter.atTop (nhds 0) := by
  have hg : Filter.Tendsto (fun c : ℝ => (ħ * q * B₀ / m) ^ 2 / (2 * (m * c ^ 2))
      * ‖evalAt x (spinDown (q * B₀ / ħ) a)‖) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun c : ℝ => (ħ * q * B₀ / m) ^ 2 / (2 * (m * c ^ 2)))
        Filter.atTop (nhds 0) := by
      apply Filter.Tendsto.div_atTop tendsto_const_nhds
      apply Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      exact Filter.Tendsto.const_mul_atTop hm (Filter.tendsto_pow_atTop two_ne_zero)
    simpa using h1.mul_const ‖evalAt x (spinDown (q * B₀ / ħ) a)‖
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [Filter.eventually_gt_atTop 0] with c hc
  exact landau_upper_defect_le ħ m c q B₀ hħ hm hc.ne' h0 a x

/-- The energy above rest of the upper-root solution tends to the Pauli energy `ħ q B₀ / m`. -/
theorem landau_upper_energy_tendsto (ħ m q B₀ : ℝ) (hm : 0 < m) (h0 : 0 ≤ ħ * q * B₀) :
    Filter.Tendsto (fun c : ℝ => eUp m c (ħ * q * B₀ / m)) Filter.atTop
      (nhds (ħ * q * B₀ / m)) :=
  eUp_tendsto m _ hm (div_nonneg h0 hm.le)

/-- The upper-root solutions meet the boundedness clause of the limit theorem: at every point
the spin step of the energy operator on `c χ` is at most `ε²` times the size of the orbital. -/
theorem landau_upper_remainder_le (ħ m c q B₀ : ℝ) (hħ : ħ ≠ 0) (hm : 0 < m) (hc : c ≠ 0)
    (h0 : 0 ≤ ħ * q * B₀) (a : Fin 2) (x : Pt) :
    ‖evalAt x (sigmaPi ħ q pdx (landauA B₀) (fun b => enOp ħ q (pd 0) 0
        ((c : ℂ) • landauSmall ħ m c q B₀ (eUp m c (ħ * q * B₀ / m)) b)) a)‖
      ≤ (ħ * q * B₀ / m) ^ 2 * ‖evalAt x (spinDown (q * B₀ / ħ) a)‖ := by
  have hb := landau_blocks ħ m c q B₀ _ hħ (landau_upper_root ħ m c q B₀ hm h0)
    (eUp_add_ne m c (ħ * q * B₀ / m) hm hc (div_nonneg h0 hm.le))
  have hn := norm_defect_of_blocks ħ m c q hm.ne' hc (pd 0) pdx pdx_comm 0 (landauA B₀) _ _ hb
    (evalAt x) a
  have hle := landau_upper_defect_le ħ m c q B₀ hħ hm hc h0 a x
  rw [hn, abs_of_pos hm, div_le_iff₀ (by positivity)] at hle
  calc _ ≤ (ħ * q * B₀ / m) ^ 2 / (2 * (m * c ^ 2))
        * ‖evalAt x (spinDown (q * B₀ / ħ) a)‖ * (2 * m * c ^ 2) := hle
    _ = (ħ * q * B₀ / m) ^ 2 * ‖evalAt x (spinDown (q * B₀ / ħ) a)‖ := by
        field_simp

/-- The two spin states of the lowest orbital solve the Pauli equation in the uniform field:
spin against the field with energy `ħ q B₀ / m`. -/
theorem landau_pauli_down (ħ m q B₀ : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) :
    IsPauli ħ m q (pd 0) pdx 0 (landauA B₀)
      (landauLarge ħ (q * B₀ / ħ) (ħ * q * B₀ / m)) := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have hs : ((ħ * q * B₀ / m : ℝ) : ℂ) - ((2 * ħ * q * B₀ : ℝ) : ℂ) / (2 * (m : ℂ)) = 0 := by
    push_cast
    field_simp
    ring
  exact stationary_isPauli ħ m q (pd 0) pdx pdx_comm (landauA B₀) (spinDown (q * B₀ / ħ))
    (2 * ħ * q * B₀) (ħ * q * B₀ / m) (spinDown_time _) (spinDown_sq ħ q B₀ hħ) hs
    (tPhase (ħ * q * B₀ / m / ħ)) (tPhase_energy ħ _ hħ) (tPhase_space _)

/-- Spin along the field, constant in time, solves the Pauli equation with energy zero. The two
states share the orbital and differ in energy by `ħ q B₀ / m`: that is the spin-magnetic
coupling, twice `(q ħ / 2m) B₀`. -/
theorem landau_pauli_up (ħ m q B₀ : ℝ) (hħ : ħ ≠ 0) :
    IsPauli ħ m q (pd 0) pdx 0 (landauA B₀) (spinUp (q * B₀ / ħ)) := by
  have ht : ∀ a, pd 0 (spinUp (q * B₀ / ħ) a) = 0 := by
    rw [Fin.forall_fin_two]
    constructor
    · show pd 0 (gauss (q * B₀ / ħ)) = 0
      exact pd_time_gauss _
    · show pd 0 (0 : smoothAlg) = 0
      exact map_zero _
  exact static_kernel_isPauli ħ m q (pd 0) pdx pdx_comm (landauA B₀) (spinUp (q * B₀ / ħ)) ht
    (spinUp_step ħ q B₀ hħ)

/-- The lower root also gives exact smooth solutions of the Dirac equation in the same field,
with the same large-pair orbital. -/
theorem landau_lower_dirac (ħ m c q B₀ : ℝ) (hħ : ħ ≠ 0) (hm : 0 < m) (hc : c ≠ 0)
    (h0 : 0 < ħ * q * B₀) :
    IsDirac ħ m c q (pd 0) pdx 0 (landauA B₀)
      (Sum.elim
        (fun a => restPhase ħ m c
          * landauLarge ħ (q * B₀ / ħ) (eDown m c (ħ * q * B₀ / m)) a)
        (fun a => restPhase ħ m c
          * landauSmall ħ m c q B₀ (eDown m c (ħ * q * B₀ / m)) a)) :=
  landau_dirac ħ m c q B₀ _ hħ (landau_lower_root ħ m c q B₀ hm h0.le)
    (eDown_add_ne m c (ħ * q * B₀ / m) hm hc (div_pos h0 hm))

/-- On the lower root the Pauli defect at a point is at least `2 m c²` times the size of the
orbital there: it grows without bound. -/
theorem landau_lower_defect_ge (ħ m c q B₀ : ℝ) (hħ : ħ ≠ 0) (hm : 0 < m)
    (h0 : 0 ≤ ħ * q * B₀) (a : Fin 2) (x : Pt) :
    2 * (m * c ^ 2) * ‖evalAt x (spinDown (q * B₀ / ħ) a)‖
      ≤ ‖evalAt x (pauliDefect ħ m q (pd 0) pdx 0 (landauA B₀)
        (landauLarge ħ (q * B₀ / ħ) (eDown m c (ħ * q * B₀ / m))) a)‖ := by
  have hε : 0 ≤ ħ * q * B₀ / m := div_nonneg h0 hm.le
  have hM : 0 ≤ m * c ^ 2 := by positivity
  have hd := eDown_le m c (ħ * q * B₀ / m) hm hε
  rw [landau_defect_norm ħ m q B₀ _ hħ hm.ne' a x]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- HEADLINE (the boundedness clause cannot be dropped). The lower-root solutions are exact
smooth solutions of the Dirac equation in the same field for every speed of light, yet the Pauli
defect of their large pair does not tend to zero at any spacetime point. -/
theorem landau_lower_not_tendsto (ħ m q B₀ : ℝ) (hħ : ħ ≠ 0) (hm : 0 < m)
    (h0 : 0 ≤ ħ * q * B₀) (x : Pt) :
    ¬ Filter.Tendsto (fun c : ℝ => evalAt x (pauliDefect ħ m q (pd 0) pdx 0 (landauA B₀)
        (landauLarge ħ (q * B₀ / ħ) (eDown m c (ħ * q * B₀ / m))) 1)) Filter.atTop (nhds 0) := by
  intro h
  have hG : 0 < ‖evalAt x (spinDown (q * B₀ / ħ) 1)‖ := norm_pos_iff.2 (gauss_ne_zero _ x)
  have hlt := (tendsto_order.1 (tendsto_zero_iff_norm_tendsto_zero.1 h)).2
    (2 * m * ‖evalAt x (spinDown (q * B₀ / ħ) 1)‖) (by positivity)
  obtain ⟨c, hc1, hc2⟩ := (hlt.and (Filter.eventually_ge_atTop 1)).exists
  have hge := landau_lower_defect_ge ħ m c q B₀ hħ hm h0 1 x
  have hc3 : 1 ≤ c ^ 2 := by nlinarith
  nlinarith [mul_pos hm hG]

end W51_Q0145

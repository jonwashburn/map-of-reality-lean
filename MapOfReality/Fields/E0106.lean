import Mathlib

/-!
# E-0106. Minimal coupling gives a Dirac particle the g-factor 2

Catalog sentence: "Derive why minimal coupling gives a Dirac particle a magnetic moment with
g-factor exactly 2."

## What is in this file

Everything is proved from the definitions below and Mathlib; no statement is assumed.

Setting. `R` is any commutative algebra over `ℂ` (the functions of position) with three
commuting derivations `d j` (section 4) or four (section 11). Section 12 builds the case that
matters: smooth complex functions on `ℝⁿ` with the real coordinate derivatives (the Fréchet
derivative along the axes), and proves that these commute. A wavefunction with `n` components
is a map `n → R`; two components are indexed by `Fin 2`, four by `Fin 2 ⊕ Fin 2` (upper and lower
block). Planck's constant `ħ`, the charge `q`, the mass `m` and the speed of light `c` are
complex numbers; real values are the physical case, and nothing below uses reality except the
limit in `tendsto_dirac_energy_sub_rest` and `dirac_eigen_real`.

The law. Minimal coupling is the replacement of the momentum `p_j = -iħ ∂_j` by
`π_j = -iħ ∂_j - q A_j` (`kinMom`), and covariantly of `iħ ∂_μ` by `P_μ = iħ ∂_μ - q A_μ`
(`kinMom4`). The Dirac Hamiltonian is `H = c α · π + β m c² + q Φ` (`diracHam`) with the explicit
matrices `α`, `β` built from the Pauli matrices `σ`; the covariant Dirac operator is `γ^μ P_μ`
(`diracOp`). The Clifford relations of `σ`, of `α`, `β` and of `γD` are proved
(`σ_clifford`, `α_clifford`, `α_β`, `β_sq`, `γD_clifford`), and the covariant equation is proved
equivalent to the Hamiltonian one (`diracOp_iff_hamiltonian`).

Results.
1. `kinMom_comm`: `[π_j, π_k] = iħq (∂_j A_k - ∂_k A_j)`. The magnetic field `B = curl A` enters
   only through this commutator.
2. `pauli_identity`: `(σ · π)² = π² - ħ q σ · B`.
3. `diracHam_sq`: with no electric potential, `H² = (m c²)² + 2 m c² H_Pauli(g = 2)` exactly.
   `diracOp_sq`: for any matrices with the Clifford relation,
   `(γ · P)² = η^{μν} P_μ P_ν - (iħq / 2) γ^μ γ^ν F_μν`.
4. The g-factor. `pauliHam ħ q m g` is the Pauli Hamiltonian
   `π² / 2m - g (q / 2m) S · B + q Φ` of a particle whose magnetic moment is `μ = g (q / 2m) S`,
   with `S = (ħ / 2) σ` (`spin`). This is the usual definition of `g`.
   `g_factor_eq_two_iff`: in a nonzero magnetic field, `(σ · π)² / 2m + q Φ` equals
   `pauliHam ħ q m g` if and only if `g = 2`. `pauliHam_g_unique`: `g` is determined by the
   Hamiltonian.
5. What fixes the scale of `S` and the meaning of `g`. `spin_comm01`, `spin_comm12`,
   `spin_comm20`, `spin_sq_sum`: `S` obeys `[S_x, S_y] = iħ S_z` (and cyclic) with
   `S² = (3/4) ħ²`; `spin_scale_unique`: no other nonzero multiple of `σ` does. `angMom_comm01`
   (and cyclic): the orbital angular momentum `L = x × p` obeys the same relations.
   `pauliHam_uniform`: in a uniform field `b` (symmetric gauge)
   `H = p² / 2m - b · μ + (q² / 2m) A² + q Φ` with `μ = (q / 2m) (L + g S)` (`magMoment`): the
   orbital moment comes out with coefficient one in the same expansion, so `g` is the ratio of
   the spin coefficient to the orbital one. `moment_coefficients_unique`: the two coefficients
   are determined by the operator.
6. The Pauli equation from the Dirac equation. `pauli_from_dirac`: for every stationary state of
   `H` of energy `m c² + ε` with blocks `φ`, `χ`,
   `H_Pauli(g = 2) φ = ε φ + (1 / 2mc) (σ · π) (ε χ - q Φ χ)`, an exact identity.
   `dirac_iff_NRSystem`, `NRSystem_zero_iff`: in the variables `φ`, `η = 2 m c χ` the stationary
   Dirac equation is a system that is affine in `κ = 1 / (2 m c²)`, and its member `κ = 0` is the
   Pauli equation with `g = 2`.
   `pauli_eigen_of_dirac_eigen`, `dirac_eigen_of_pauli_eigen`, `dirac_eigen_real`,
   `tendsto_dirac_energy_sub_rest`: with no electric potential the Dirac energies are exactly
   `E² = (m c²)² + 2 m c² ε` over the Pauli energies `ε`, with explicit eigenfunctions, and
   `E - m c² → ε` as `c → ∞`.
7. Minimal coupling is needed. `pauli_from_diracHamPauli`: with an added Pauli term of strength
   `a` the same elimination gives `g = 2 + 2a`.
8. Smooth functions. `smoothSub`, `pd`, `pd_comm`, `coord`, `pd_coord` and the theorems named
   `smooth_*` state the results for smooth wavefunctions and potentials on `ℝ³`; `E0106` collects
   three of them.

## The three earlier premises

* "accepted law of motion": the law used here is the Dirac equation with minimal coupling, the
  subject of the catalog sentence. It is written out in the file (`diracHam`, `diracOp`,
  `kinMom`, `kinMom4`) on smooth functions with real derivatives; the commutator of the kinetic
  momenta is derived from the symmetry of second derivatives (`pd_comm`, `kinMom_comm`).
* "g as a ratio of coefficients (a reading)": replaced by the definition `μ = g (q / 2m) S` and by
  the theorems of items 4 and 5, which fix the scale of `S`, give the orbital coefficient one in
  the same expansion and prove that `g` is unique.
* "no scalar hop weight": this was a condition of the earlier lattice statement, which this file
  does not treat. For the continuum Dirac operator no such condition arises: the mass enters
  `diracHam_sq` only through `(m c²)²` and the factor `2 m c²`, and item 7 shows what does change
  `g`.

## Scope / Not claimed

* The Dirac equation with minimal coupling is taken as the object of study. It is not derived
  from anything deeper here, and nothing is claimed about which particles obey it.
* The value 2 is the value of the Dirac equation with minimal coupling. Corrections from the
  quantised electromagnetic field (the anomalous moment) are outside this file.
* Non-relativistic limit. With no electric potential the statements are exact (item 3 and the
  last line of item 6). With an electric potential the file proves the exact identity with its
  remainder and that the `κ = 0` member of the exact family is the Pauli equation. It does not
  prove that solutions or energies converge as `c → ∞`, and it does not derive the next terms
  (spin-orbit, Darwin).
* Operators act on functions algebraically. There is no Hilbert space here: no inner product,
  self-adjointness, domains, normalisable states or spectral theory. "Stationary state" and
  "eigenfunction" mean a solution of the eigenvalue equation in the function algebra.
* The uniform-field theorem is for the symmetric gauge. The magnetic moment is read off as the
  operator multiplying `-b` in the part of the Hamiltonian that is linear in the field.
* The earlier lattice statement (24 bonds, hop weights, the ratio `72 / (36 + 4μ)`) is not
  treated.
* In `diracOp_iff_hamiltonian` the identification of `c P₀` with `iħ ∂_t - q Φ` (that is,
  `x⁰ = c t` and `A₀ = Φ / c`) is a reading of the symbols; the theorem itself is about `P₀`.
-/

namespace W50_E0106

open Complex

noncomputable section

/-! ## 1. The ring engine -/

/-- Squaring a Clifford-linear element of any ring. -/
theorem clifford_sq {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] {ι : Type*} [Fintype ι]
    (s P : ι → 𝒜) (g : ι → ι → ℂ)
    (hcomm : ∀ j k, Commute (P j) (s k))
    (hcl : ∀ j k, s j * s k + s k * s j = (2 * g j k) • (1 : 𝒜)) :
    (∑ j, s j * P j) * (∑ k, s k * P k) =
      ∑ j, ∑ k, g j k • (P j * P k) +
        (1 / 2 : ℂ) • ∑ j, ∑ k, (s j * s k) * (P j * P k - P k * P j) := by
  have h1 : (∑ j, s j * P j) * (∑ k, s k * P k) = ∑ j, ∑ k, (s j * s k) * (P j * P k) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    exact (hcomm j k).mul_mul_mul_comm (s j) (P k)
  have h2 : ∑ j, ∑ k, (s k * s j) * (P j * P k) = ∑ j, ∑ k, (s j * s k) * (P k * P j) := by
    rw [Finset.sum_comm]
  have h4 : ∑ j, ∑ k, (s j * s k) * (P j * P k - P k * P j)
      = ∑ j, ∑ k, (s j * s k) * (P j * P k) - ∑ j, ∑ k, (s k * s j) * (P j * P k) := by
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_sub]
  have h5 : ∑ j, ∑ k, g j k • (P j * P k)
      = (1 / 2 : ℂ) • (∑ j, ∑ k, (s j * s k) * (P j * P k)
          + ∑ j, ∑ k, (s k * s j) * (P j * P k)) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_mul, hcl j k, smul_mul_assoc, one_mul, smul_smul]
    congr 1
    ring
  rw [h1, h4, h5]
  module

/-- Three anticommuting square roots of one (`s`), with products `s 0 * s 1 = I • t 2` and cyclic,
contracted with three elements `P` that commute with them and whose commutators are
`(I * κ) • L`: the square is `P · P - κ • t · L`. -/
theorem pauli_sq_ring {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (s t P L : Fin 3 → 𝒜) (κ : ℂ)
    (hcomm : ∀ j k, Commute (P j) (s k))
    (hcl : ∀ j k, s j * s k + s k * s j = (2 * (if j = k then 1 else 0) : ℂ) • (1 : 𝒜))
    (h01 : s 0 * s 1 = I • t 2) (h12 : s 1 * s 2 = I • t 0) (h20 : s 2 * s 0 = I • t 1)
    (c01 : P 0 * P 1 - P 1 * P 0 = (I * κ) • L 2)
    (c12 : P 1 * P 2 - P 2 * P 1 = (I * κ) • L 0)
    (c20 : P 2 * P 0 - P 0 * P 2 = (I * κ) • L 1) :
    (∑ j, s j * P j) * (∑ k, s k * P k) = ∑ j, P j * P j - κ • ∑ j, t j * L j := by
  have h10 : s 1 * s 0 = -(I • t 2) := by
    have h := hcl 0 1
    rw [h01] at h
    simpa using eq_neg_of_add_eq_zero_right (by simpa using h)
  have h21 : s 2 * s 1 = -(I • t 0) := by
    have h := hcl 1 2
    rw [h12] at h
    simpa using eq_neg_of_add_eq_zero_right (by simpa using h)
  have h02 : s 0 * s 2 = -(I • t 1) := by
    have h := hcl 2 0
    rw [h20] at h
    simpa using eq_neg_of_add_eq_zero_right (by simpa using h)
  have d10 : P 1 * P 0 - P 0 * P 1 = -((I * κ) • L 2) := by rw [← c01, neg_sub]
  have d21 : P 2 * P 1 - P 1 * P 2 = -((I * κ) • L 0) := by rw [← c12, neg_sub]
  have d02 : P 0 * P 2 - P 2 * P 0 = -((I * κ) • L 1) := by rw [← c20, neg_sub]
  have hI : I * (I * κ) = -κ := by rw [← mul_assoc, I_mul_I]; ring
  have key : ∀ x y : 𝒜, (I • x) * ((I * κ) • y) = -(κ • (x * y)) := by
    intro x y
    rw [smul_mul_smul_comm, hI, neg_smul]
  rw [clifford_sq s P _ hcomm hcl]
  have e1 : ∑ j : Fin 3, ∑ k : Fin 3, (if j = k then (1 : ℂ) else 0) • (P j * P k)
      = ∑ j, P j * P j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ite_smul]
  rw [e1]
  simp only [Fin.sum_univ_three, sub_self, mul_zero, add_zero, zero_add, h01, h10, h12, h21, h20,
    h02, c01, d10, c12, d21, c20, d02, neg_mul_neg, key]
  module

/-! ## 2. Pauli matrices and spin one half -/

/-- The Pauli matrices `σ_x, σ_y, σ_z`. -/
def σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

theorem σ_clifford (j k : Fin 3) :
    σ j * σ k + σ k * σ j
      = (2 * (if j = k then 1 else 0) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases j <;> fin_cases k <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [σ] <;> norm_num

theorem σ01 : σ 0 * σ 1 = I • σ 2 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [σ]

theorem σ12 : σ 1 * σ 2 = I • σ 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [σ]

theorem σ20 : σ 2 * σ 0 = I • σ 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [σ]

/-- The spin operators of a spin one half: `S_j = (ħ / 2) σ_j`. -/
def spin (ħ : ℂ) (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := (ħ / 2) • σ j

/-! ## 3. Operators on spinor-valued wavefunctions -/

theorem sumElim_add {X : Type*} [Add X] (f g f' g' : Fin 2 → X) :
    Sum.elim f g + Sum.elim f' g' = Sum.elim (f + f') (g + g') := by
  funext a; rcases a with a | a <;> rfl

theorem sumElim_inj {X : Type*} {f g f' g' : Fin 2 → X} (h : Sum.elim f g = Sum.elim f' g') :
    f = f' ∧ g = g' :=
  ⟨funext fun a => congrFun h (Sum.inl a), funext fun a => congrFun h (Sum.inr a)⟩

section Spinor

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- A complex matrix acting on the spinor index of an `n`-component wavefunction. -/
def matOp {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →ₐ[ℂ] Module.End ℂ (n → R) :=
  AlgHom.ofLinearMap
    { toFun := fun M =>
        { toFun := fun ψ a => ∑ b, M a b • ψ b
          map_add' := fun ψ χ => by
            funext a
            simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
          map_smul' := fun c ψ => by
            funext a
            simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
            exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _ }
      map_add' := fun M N => by
        refine LinearMap.ext fun ψ => funext fun a => ?_
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        refine LinearMap.ext fun ψ => funext fun a => ?_
        simp [mul_smul, Finset.smul_sum] }
    (by
      refine LinearMap.ext fun ψ => funext fun a => ?_
      simp [Matrix.one_apply])
    (fun M N => by
      refine LinearMap.ext fun ψ => funext fun a => ?_
      simp [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm)

theorem matOp_apply {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (ψ : n → R)
    (a : n) : matOp M ψ a = ∑ b, M a b • ψ b := rfl

/-- An operator on scalar wavefunctions acting on every component of a spinor. -/
def liftOp (n : Type*) : Module.End ℂ R →ₐ[ℂ] Module.End ℂ (n → R) :=
  AlgHom.ofLinearMap
    { toFun := fun T => T.compLeft n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    rfl (fun _ _ => rfl)

theorem liftOp_apply (n : Type*) (T : Module.End ℂ R) (ψ : n → R) (a : n) :
    liftOp n T ψ a = T (ψ a) := rfl

theorem liftOp_commute_matOp {n : Type*} [Fintype n] [DecidableEq n] (T : Module.End ℂ R)
    (M : Matrix n n ℂ) : Commute (liftOp n T) (matOp M : Module.End ℂ (n → R)) := by
  show liftOp n T * matOp M = matOp M * liftOp n T
  refine LinearMap.ext fun ψ => funext fun a => ?_
  simp only [Module.End.mul_apply, liftOp_apply, matOp_apply, map_sum, map_smul]

/-- Multiplication by a function. -/
def mulOp (f : R) : Module.End ℂ R := LinearMap.mulLeft ℂ f

theorem mulOp_apply (f g : R) : mulOp f g = f * g := rfl

/-! ## 4. Minimal coupling -/

/-- The kinetic momentum of minimal coupling, `π_j = -iħ ∂_j - q A_j`. -/
def kinMom (ħ q : ℂ) (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) (j : Fin 3) :
    Module.End ℂ R :=
  (-(I * ħ)) • (d j : R →ₗ[ℂ] R) - q • mulOp (A j)

theorem kinMom_apply (ħ q : ℂ) (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) (j : Fin 3)
    (f : R) : kinMom ħ q d A j f = (-(I * ħ)) • d j f - q • (A j * f) := rfl

/-- The magnetic field of a vector potential, `B = curl A`. -/
def curl (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) : Fin 3 → R :=
  ![d 1 (A 2) - d 2 (A 1), d 2 (A 0) - d 0 (A 2), d 0 (A 1) - d 1 (A 0)]

theorem kinMom_comm_apply (ħ q : ℂ) (d : Fin 3 → Derivation ℂ R R)
    (hd : ∀ j k f, d j (d k f) = d k (d j f)) (A : Fin 3 → R) (j k : Fin 3) (f : R) :
    kinMom ħ q d A j (kinMom ħ q d A k f) - kinMom ħ q d A k (kinMom ħ q d A j f)
      = (I * ħ * q) • ((d j (A k) - d k (A j)) * f) := by
  simp only [kinMom_apply, map_sub, Derivation.leibniz, smul_eq_mul, Algebra.smul_def,
    map_mul, map_neg, Derivation.map_algebraMap]
  rw [hd j k f]
  ring

/-- The commutator of two kinetic momenta is the field strength:
`[π_j, π_k] = iħq (∂_j A_k - ∂_k A_j)`. -/
theorem kinMom_comm (ħ q : ℂ) (d : Fin 3 → Derivation ℂ R R)
    (hd : ∀ j k f, d j (d k f) = d k (d j f)) (A : Fin 3 → R) (j k : Fin 3) :
    kinMom ħ q d A j * kinMom ħ q d A k - kinMom ħ q d A k * kinMom ħ q d A j
      = (I * ħ * q) • mulOp (d j (A k) - d k (A j)) :=
  LinearMap.ext fun f => kinMom_comm_apply ħ q d hd A j k f

/-- `σ · π` on two-component wavefunctions. -/
def sigmaPi (ħ q : ℂ) (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) :
    Module.End ℂ (Fin 2 → R) :=
  ∑ j, matOp (σ j) * liftOp (Fin 2) (kinMom ħ q d A j)

/-- `π · π`. -/
def piSq (ħ q : ℂ) (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) : Module.End ℂ R :=
  ∑ j, kinMom ħ q d A j * kinMom ħ q d A j

/-- `σ · B` with `B = curl A`. -/
def sigmaB (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) : Module.End ℂ (Fin 2 → R) :=
  ∑ j, matOp (σ j) * liftOp (Fin 2) (mulOp (curl d A j))

/-- **Pauli identity.** `(σ · π)² = π² - ħ q σ · B`. -/
theorem pauli_identity (ħ q : ℂ) (d : Fin 3 → Derivation ℂ R R)
    (hd : ∀ j k f, d j (d k f) = d k (d j f)) (A : Fin 3 → R) :
    sigmaPi ħ q d A * sigmaPi ħ q d A
      = liftOp (Fin 2) (piSq ħ q d A) - (ħ * q) • sigmaB d A := by
  have h := pauli_sq_ring (fun j => (matOp (σ j) : Module.End ℂ (Fin 2 → R)))
    (fun j => matOp (σ j)) (fun j => liftOp (Fin 2) (kinMom ħ q d A j))
    (fun j => liftOp (Fin 2) (mulOp (curl d A j))) (ħ * q)
    (fun j k => liftOp_commute_matOp _ _)
    (fun j k => by rw [← map_mul, ← map_mul, ← map_add, σ_clifford, map_smul, map_one])
    (by rw [← map_mul, σ01, map_smul]) (by rw [← map_mul, σ12, map_smul])
    (by rw [← map_mul, σ20, map_smul])
    (by rw [← map_mul, ← map_mul, ← map_sub, kinMom_comm ħ q d hd A 0 1, map_smul, mul_assoc]; rfl)
    (by rw [← map_mul, ← map_mul, ← map_sub, kinMom_comm ħ q d hd A 1 2, map_smul, mul_assoc]; rfl)
    (by rw [← map_mul, ← map_mul, ← map_sub, kinMom_comm ħ q d hd A 2 0, map_smul, mul_assoc]; rfl)
  rw [sigmaPi, piSq, sigmaB, map_sum]
  simpa only [map_mul] using h

/-! ## 5. The Pauli Hamiltonian with a general g-factor -/

/-- `S · B`: the spin operators contracted with the magnetic field `B = curl A`. -/
def spinB (ħ : ℂ) (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) : Module.End ℂ (Fin 2 → R) :=
  ∑ j, matOp (spin ħ j) * liftOp (Fin 2) (mulOp (curl d A j))

theorem spinB_eq (ħ : ℂ) (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) :
    spinB ħ d A = (ħ / 2) • sigmaB d A := by
  rw [spinB, sigmaB, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [spin, map_smul, smul_mul_assoc]

/-- The Pauli Hamiltonian of a particle of charge `q`, mass `m` and magnetic moment
`μ = g (q / 2m) S`:  `H = π² / 2m - g (q / 2m) S · B + q Φ`. -/
def pauliHam (ħ q m g : ℂ) (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) (Φ : R) :
    Module.End ℂ (Fin 2 → R) :=
  (1 / (2 * m)) • liftOp (Fin 2) (piSq ħ q d A) - (g * (q / (2 * m))) • spinB ħ d A
    + q • liftOp (Fin 2) (mulOp Φ)

/-- `(σ · π)² / 2m + q Φ` is the Pauli Hamiltonian with `g = 2`. -/
theorem sigmaPi_sq_eq_pauliHam (ħ q m : ℂ) (d : Fin 3 → Derivation ℂ R R)
    (hd : ∀ j k f, d j (d k f) = d k (d j f)) (A : Fin 3 → R) (Φ : R) :
    (1 / (2 * m)) • (sigmaPi ħ q d A * sigmaPi ħ q d A) + q • liftOp (Fin 2) (mulOp Φ)
      = pauliHam ħ q m 2 d A Φ := by
  have e : 1 / (2 * m) * (ħ * q) = 2 * (q / (2 * m)) * (ħ / 2) := by ring
  rw [pauli_identity ħ q d hd A, pauliHam, spinB_eq, smul_sub, smul_smul, smul_smul, e]

theorem spinB_ne_zero (ħ : ℂ) (hħ : ħ ≠ 0) (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R)
    (hB : curl d A ≠ 0) : spinB ħ d A ≠ 0 := by
  intro h0
  apply hB
  have e0 := congrFun (LinearMap.congr_fun h0 ![1, 0]) 0
  have e1 := congrFun (LinearMap.congr_fun h0 ![1, 0]) 1
  have e2 := congrFun (LinearMap.congr_fun h0 ![0, 1]) 0
  simp [spinB, spin, σ, matOp_apply, liftOp_apply, mulOp_apply, Fin.sum_univ_three] at e0 e1 e2
  have hB2 : curl d A 2 = 0 := e0.resolve_left hħ
  have h0' : ħ • curl d A 0 = 0 := by linear_combination (norm := module) e1 + e2
  have h1' : (ħ * I) • curl d A 1 = 0 := by linear_combination (norm := module) e1 - e2
  have hB0 : curl d A 0 = 0 := (smul_eq_zero.mp h0').resolve_left hħ
  have hB1 : curl d A 1 = 0 := (smul_eq_zero.mp h1').resolve_left (mul_ne_zero hħ I_ne_zero)
  funext j
  fin_cases j
  · exact hB0
  · exact hB1
  · exact hB2

/-- The g-factor of a Pauli Hamiltonian is well defined: in a nonzero magnetic field two Pauli
Hamiltonians with the same charge and mass agree only if their g-factors agree. -/
theorem pauliHam_g_unique (ħ q m g g' : ℂ) (hħ : ħ ≠ 0) (hq : q ≠ 0) (hm : m ≠ 0)
    (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) (Φ : R) (hB : curl d A ≠ 0)
    (h : pauliHam ħ q m g d A Φ = pauliHam ħ q m g' d A Φ) : g = g' := by
  have h1 : ((g - g') * (q / (2 * m))) • spinB ħ d A = 0 := by
    rw [pauliHam, pauliHam] at h
    linear_combination (norm := module) -h
  have hk : q / (2 * m) ≠ 0 := div_ne_zero hq (mul_ne_zero two_ne_zero hm)
  exact (smul_eq_zero.mp h1).elim
    (fun h2 => sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hk))
    (fun h2 => absurd h2 (spinB_ne_zero ħ hħ d A hB))

/-- **The g-factor from minimal coupling is exactly 2.** In a nonzero magnetic field the operator
`(σ · π)² / 2m + q Φ` produced by the Dirac equation is a Pauli Hamiltonian with g-factor `g`
if and only if `g = 2`. -/
theorem g_factor_eq_two_iff (ħ q m g : ℂ) (hħ : ħ ≠ 0) (hq : q ≠ 0) (hm : m ≠ 0)
    (d : Fin 3 → Derivation ℂ R R) (hd : ∀ j k f, d j (d k f) = d k (d j f)) (A : Fin 3 → R)
    (Φ : R) (hB : curl d A ≠ 0) :
    (1 / (2 * m)) • (sigmaPi ħ q d A * sigmaPi ħ q d A) + q • liftOp (Fin 2) (mulOp Φ)
      = pauliHam ħ q m g d A Φ ↔ g = 2 := by
  rw [sigmaPi_sq_eq_pauliHam ħ q m d hd A Φ]
  exact ⟨fun h => (pauliHam_g_unique ħ q m 2 g hħ hq hm d A Φ hB h).symm, fun h => by rw [h]⟩

/-! ## 6. Spin one half is an angular momentum -/

theorem spin_comm01 (ħ : ℂ) : spin ħ 0 * spin ħ 1 - spin ħ 1 * spin ħ 0 = (I * ħ) • spin ħ 2 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [spin, σ] <;> ring

theorem spin_comm12 (ħ : ℂ) : spin ħ 1 * spin ħ 2 - spin ħ 2 * spin ħ 1 = (I * ħ) • spin ħ 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [spin, σ] <;> ring

theorem spin_comm20 (ħ : ℂ) : spin ħ 2 * spin ħ 0 - spin ħ 0 * spin ħ 2 = (I * ħ) • spin ħ 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [spin, σ] <;>
    first
      | linear_combination (ħ ^ 2 / 2) * I_sq
      | linear_combination (-(ħ ^ 2 / 2)) * I_sq

/-- `S² = s (s + 1) ħ²` with `s = 1/2`. -/
theorem spin_sq_sum (ħ : ℂ) :
    ∑ j, spin ħ j * spin ħ j = (3 / 4 * ħ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [spin, σ, Fin.sum_univ_three] <;> ring

/-- The angular momentum commutation relation fixes the scale of the spin operators: a multiple
`lam • σ` obeys `[S_x, S_y] = iħ S_z` only for `lam = 0` or `lam = ħ / 2`. -/
theorem spin_scale_unique (ħ lam : ℂ)
    (h : (lam • σ 0) * (lam • σ 1) - (lam • σ 1) * (lam • σ 0) = (I * ħ) • (lam • σ 2)) :
    lam = 0 ∨ lam = ħ / 2 := by
  have e := congrFun (congrFun h 0) 0
  simp [σ] at e
  have h2 : I * (lam * (2 * lam - ħ)) = 0 := by linear_combination e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left I_ne_zero)).imp id
    (fun h3 => by linear_combination h3 / 2)

/-! ## 7. The Dirac Hamiltonian -/

/-- Dirac's `α` matrices in the standard representation, written in 2 × 2 blocks. -/
def α (j : Fin 3) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 0 (σ j) (σ j) 0

/-- Dirac's `β` matrix. -/
def β : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks 1 0 0 (-1)

theorem α_clifford (j k : Fin 3) :
    α j * α k + α k * α j
      = (2 * (if j = k then 1 else 0) : ℂ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  rw [α, α, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp only [zero_mul, mul_zero, zero_add, add_zero]
  rw [σ_clifford j k, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]

theorem α_β (j : Fin 3) : α j * β + β * α j = 0 := by
  simp [α, β, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]

theorem β_sq : β * β = 1 := by
  simp [β, Matrix.fromBlocks_multiply]

theorem sumElim_smul (c : ℂ) (f g : Fin 2 → R) :
    c • Sum.elim f g = Sum.elim (c • f) (c • g) := by
  funext a; rcases a with a | a <;> rfl

theorem mulOp_zero : mulOp (0 : R) = 0 := LinearMap.ext fun g => zero_mul g

/-- **The Dirac Hamiltonian with minimal coupling**, `H = c α · π + β m c² + q Φ`, on
four-component wavefunctions. -/
def diracHam (ħ q m c : ℂ) (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) (Φ : R) :
    Module.End ℂ (Fin 2 ⊕ Fin 2 → R) :=
  c • ∑ j, matOp (α j) * liftOp (Fin 2 ⊕ Fin 2) (kinMom ħ q d A j) + (m * c ^ 2) • matOp β
    + q • liftOp (Fin 2 ⊕ Fin 2) (mulOp Φ)

/-- The Dirac Hamiltonian in upper and lower two-component blocks. -/
theorem diracHam_apply (ħ q m c : ℂ) (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) (Φ : R)
    (φ χ : Fin 2 → R) :
    diracHam ħ q m c d A Φ (Sum.elim φ χ)
      = Sum.elim (c • sigmaPi ħ q d A χ + (m * c ^ 2) • φ + q • liftOp (Fin 2) (mulOp Φ) φ)
          (c • sigmaPi ħ q d A φ - (m * c ^ 2) • χ + q • liftOp (Fin 2) (mulOp Φ) χ) := by
  funext a
  (rcases a with a | a <;>
    simp [diracHam, sigmaPi, α, β, matOp_apply, liftOp_apply, mulOp_apply, Fintype.sum_sum_type,
      Matrix.one_apply])
  rw [sub_eq_add_neg]

/-- **Exact squaring of the Dirac Hamiltonian in a magnetic field.** With no electric potential,
`H² = (m c²)² + 2 m c² H_Pauli(g = 2)` on each two-component block, with no approximation. -/
theorem diracHam_sq (ħ q m c : ℂ) (hm : m ≠ 0) (d : Fin 3 → Derivation ℂ R R)
    (hd : ∀ j k f, d j (d k f) = d k (d j f)) (A : Fin 3 → R) (φ χ : Fin 2 → R) :
    diracHam ħ q m c d A 0 (diracHam ħ q m c d A 0 (Sum.elim φ χ))
      = ((m * c ^ 2) ^ 2) • Sum.elim φ χ
        + (2 * m * c ^ 2) •
          Sum.elim (pauliHam ħ q m 2 d A 0 φ) (pauliHam ħ q m 2 d A 0 χ) := by
  have hZ : liftOp (Fin 2) (mulOp (0 : R)) = 0 := by rw [mulOp_zero, map_zero]
  have hP : ∀ ψ : Fin 2 → R, (2 * m * c ^ 2) • pauliHam ħ q m 2 d A 0 ψ
      = (c ^ 2) • sigmaPi ħ q d A (sigmaPi ħ q d A ψ) := by
    intro ψ
    have e : 2 * m * c ^ 2 * (1 / (2 * m)) = c ^ 2 := by field_simp
    rw [← sigmaPi_sq_eq_pauliHam ħ q m d hd A 0, hZ, smul_zero, add_zero, LinearMap.smul_apply,
      Module.End.mul_apply, smul_smul, e]
  rw [diracHam_apply, diracHam_apply, sumElim_smul, sumElim_smul, sumElim_add, hP, hP, hZ]
  simp only [LinearMap.zero_apply, smul_zero, add_zero, map_add, map_sub, map_smul]
  congr 1 <;> module

/-- **The Pauli equation from the Dirac equation, exactly.** If a four-component wavefunction
with upper block `φ` and lower block `χ` is a stationary state of the minimally coupled Dirac
Hamiltonian with energy `m c² + ε`, then `φ` obeys the Pauli equation with `g = 2` up to the
explicit remainder shown, which carries the factor `1 / (2 m c)` and the lower block. -/
theorem pauli_from_dirac (ħ q m c ε : ℂ) (hm : m ≠ 0) (hc : c ≠ 0)
    (d : Fin 3 → Derivation ℂ R R) (hd : ∀ j k f, d j (d k f) = d k (d j f)) (A : Fin 3 → R)
    (Φ : R) (φ χ : Fin 2 → R)
    (h : diracHam ħ q m c d A Φ (Sum.elim φ χ) = (m * c ^ 2 + ε) • Sum.elim φ χ) :
    pauliHam ħ q m 2 d A Φ φ
      = ε • φ + (1 / (2 * m * c)) •
          sigmaPi ħ q d A (ε • χ - q • liftOp (Fin 2) (mulOp Φ) χ) := by
  rw [diracHam_apply, sumElim_smul] at h
  have hu := (sumElim_inj h).1
  have hl := congrArg (sigmaPi ħ q d A) (sumElim_inj h).2
  simp only [map_add, map_sub, map_smul] at hl
  have hY : c • sigmaPi ħ q d A χ = ε • φ - q • liftOp (Fin 2) (mulOp Φ) φ := by
    linear_combination (norm := module) hu
  have hX : c • sigmaPi ħ q d A (sigmaPi ħ q d A φ)
      = (2 * m * c) • (ε • φ - q • liftOp (Fin 2) (mulOp Φ) φ)
        + (ε • sigmaPi ħ q d A χ - q • sigmaPi ħ q d A (liftOp (Fin 2) (mulOp Φ) χ)) := by
    rw [← hY]
    linear_combination (norm := module) hl
  have h2mc : 2 * m * c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hm) hc
  have e1 : 1 / (2 * m) = 1 / (2 * m * c) * c := by field_simp
  have hP : pauliHam ħ q m 2 d A Φ φ
      = (1 / (2 * m)) • sigmaPi ħ q d A (sigmaPi ħ q d A φ) + q • liftOp (Fin 2) (mulOp Φ) φ := by
    rw [← sigmaPi_sq_eq_pauliHam ħ q m d hd A Φ]
    rfl
  rw [hP, e1, ← smul_smul, hX, map_sub, map_smul, map_smul, smul_add, smul_smul,
    one_div_mul_cancel h2mc, one_smul]
  module


/-- `H_Pauli(g = 2) φ = (σ · π)² φ / 2m + q Φ φ`, pointwise form of `sigmaPi_sq_eq_pauliHam`. -/
theorem pauliHam_two_apply (ħ q m : ℂ) (d : Fin 3 → Derivation ℂ R R)
    (hd : ∀ j k f, d j (d k f) = d k (d j f)) (A : Fin 3 → R) (Φ : R) (φ : Fin 2 → R) :
    pauliHam ħ q m 2 d A Φ φ
      = (1 / (2 * m)) • sigmaPi ħ q d A (sigmaPi ħ q d A φ)
        + q • liftOp (Fin 2) (mulOp Φ) φ := by
  rw [← sigmaPi_sq_eq_pauliHam ħ q m d hd A Φ]
  rfl

/-! ## 8. The non-relativistic limit -/

/-- The stationary Dirac equation with the rest energy removed, written in the upper block `φ`
and the rescaled lower block `η = 2 m c χ`. The speed of light enters only through
`κ = 1 / (2 m c²)`, and the system is affine in `κ`. -/
def NRSystem (ħ q m κ ε : ℂ) (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) (Φ : R)
    (φ η : Fin 2 → R) : Prop :=
  sigmaPi ħ q d A φ = η + κ • (ε • η - q • liftOp (Fin 2) (mulOp Φ) η) ∧
    (1 / (2 * m)) • sigmaPi ħ q d A η = ε • φ - q • liftOp (Fin 2) (mulOp Φ) φ

/-- The stationary Dirac equation at speed of light `c` and energy `m c² + ε` is exactly the
system `NRSystem` at `κ = 1 / (2 m c²)` for `η = 2 m c χ`. -/
theorem dirac_iff_NRSystem (ħ q m c ε : ℂ) (hm : m ≠ 0) (hc : c ≠ 0)
    (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) (Φ : R) (φ χ : Fin 2 → R) :
    diracHam ħ q m c d A Φ (Sum.elim φ χ) = (m * c ^ 2 + ε) • Sum.elim φ χ ↔
      NRSystem ħ q m (1 / (2 * m * c ^ 2)) ε d A Φ φ ((2 * m * c) • χ) := by
  have hU : (c • sigmaPi ħ q d A χ + (m * c ^ 2) • φ + q • liftOp (Fin 2) (mulOp Φ) φ
        = (m * c ^ 2 + ε) • φ) ↔
      ((1 / (2 * m)) • sigmaPi ħ q d A ((2 * m * c) • χ)
        = ε • φ - q • liftOp (Fin 2) (mulOp Φ) φ) := by
    have e : 1 / (2 * m) * (2 * m * c) = c := by field_simp
    rw [map_smul, smul_smul, e]
    constructor <;> intro h <;> linear_combination (norm := module) h
  have hL : (c • sigmaPi ħ q d A φ - (m * c ^ 2) • χ + q • liftOp (Fin 2) (mulOp Φ) χ
        = (m * c ^ 2 + ε) • χ) ↔
      (sigmaPi ħ q d A φ = (2 * m * c) • χ + (1 / (2 * m * c ^ 2)) •
        (ε • (2 * m * c) • χ - q • liftOp (Fin 2) (mulOp Φ) ((2 * m * c) • χ))) := by
    have inj : ∀ x y : Fin 2 → R, c • x = c • y ↔ x = y :=
      fun x y => (smul_right_injective (Fin 2 → R) hc).eq_iff
    have key : c • ((2 * m * c) • χ + (1 / (2 * m * c ^ 2)) •
          (ε • (2 * m * c) • χ - q • liftOp (Fin 2) (mulOp Φ) ((2 * m * c) • χ)))
        = (2 * m * c ^ 2 + ε) • χ - q • liftOp (Fin 2) (mulOp Φ) χ := by
      rw [map_smul]
      match_scalars <;> field_simp
    rw [← inj (sigmaPi ħ q d A φ), key]
    constructor <;> intro h <;> linear_combination (norm := module) h
  rw [diracHam_apply, sumElim_smul, NRSystem]
  exact ⟨fun h => ⟨hL.mp (sumElim_inj h).2, hU.mp (sumElim_inj h).1⟩,
    fun h => congrArg₂ Sum.elim (hU.mpr h.2) (hL.mpr h.1)⟩

/-- **The member `κ = 0` of the exact family is the Pauli equation with `g = 2`.** At `κ = 0`
(formally `c = ∞`) the system `NRSystem` says that `η = (σ · π) φ` and that `φ` solves the Pauli
equation with `g = 2`. This is a statement about the equations; convergence of solutions is not
claimed. -/
theorem NRSystem_zero_iff (ħ q m ε : ℂ) (d : Fin 3 → Derivation ℂ R R)
    (hd : ∀ j k f, d j (d k f) = d k (d j f)) (A : Fin 3 → R) (Φ : R) (φ η : Fin 2 → R) :
    NRSystem ħ q m 0 ε d A Φ φ η ↔
      η = sigmaPi ħ q d A φ ∧ pauliHam ħ q m 2 d A Φ φ = ε • φ := by
  rw [NRSystem, zero_smul, add_zero, pauliHam_two_apply ħ q m d hd A Φ φ]
  constructor
  · intro h
    refine ⟨h.1.symm, ?_⟩
    rw [h.1, h.2]
    module
  · intro h
    refine ⟨h.1.symm, ?_⟩
    rw [h.1]
    linear_combination (norm := module) h.2

/-- In a pure magnetic field every stationary state of the Dirac Hamiltonian, of energy `E`,
has both blocks in the eigenspace of the Pauli Hamiltonian with `g = 2` of energy
`(E² - (m c²)²) / (2 m c²)`. -/
theorem pauli_eigen_of_dirac_eigen (ħ q m c E : ℂ) (hm : m ≠ 0) (hc : c ≠ 0)
    (d : Fin 3 → Derivation ℂ R R) (hd : ∀ j k f, d j (d k f) = d k (d j f)) (A : Fin 3 → R)
    (φ χ : Fin 2 → R) (h : diracHam ħ q m c d A 0 (Sum.elim φ χ) = E • Sum.elim φ χ) :
    pauliHam ħ q m 2 d A 0 φ = ((E ^ 2 - (m * c ^ 2) ^ 2) / (2 * m * c ^ 2)) • φ ∧
      pauliHam ħ q m 2 d A 0 χ = ((E ^ 2 - (m * c ^ 2) ^ 2) / (2 * m * c ^ 2)) • χ := by
  have h2 := diracHam_sq ħ q m c hm d hd A φ χ
  rw [h, map_smul, h, smul_smul, sumElim_smul, sumElim_smul, sumElim_smul, sumElim_add] at h2
  have hk : 2 * m * c ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hm) (pow_ne_zero 2 hc)
  have e : 2 * m * c ^ 2 * ((E ^ 2 - (m * c ^ 2) ^ 2) / (2 * m * c ^ 2))
      = E ^ 2 - (m * c ^ 2) ^ 2 := by field_simp
  have inj : ∀ x y : Fin 2 → R, (2 * m * c ^ 2) • x = (2 * m * c ^ 2) • y ↔ x = y :=
    fun x y => (smul_right_injective (Fin 2 → R) hk).eq_iff
  constructor
  · rw [← inj, smul_smul, e]
    linear_combination (norm := module) -(sumElim_inj h2).1
  · rw [← inj, smul_smul, e]
    linear_combination (norm := module) -(sumElim_inj h2).2

/-- Conversely, in a pure magnetic field every eigenfunction `φ` of the Pauli Hamiltonian with
`g = 2`, of energy `ε`, gives an exact stationary state of the Dirac Hamiltonian for each `E` with
`E² = (m c²)² + 2 m c² ε` and `E + m c² ≠ 0`; the lower block is `c (σ · π) φ / (E + m c²)`. -/
theorem dirac_eigen_of_pauli_eigen (ħ q m c ε E : ℂ) (hm : m ≠ 0)
    (d : Fin 3 → Derivation ℂ R R) (hd : ∀ j k f, d j (d k f) = d k (d j f)) (A : Fin 3 → R)
    (φ : Fin 2 → R) (hφ : pauliHam ħ q m 2 d A 0 φ = ε • φ)
    (hE : E ^ 2 = (m * c ^ 2) ^ 2 + 2 * m * c ^ 2 * ε) (hE0 : E + m * c ^ 2 ≠ 0) :
    diracHam ħ q m c d A 0 (Sum.elim φ ((c / (E + m * c ^ 2)) • sigmaPi ħ q d A φ))
      = E • Sum.elim φ ((c / (E + m * c ^ 2)) • sigmaPi ħ q d A φ) := by
  have hZ : liftOp (Fin 2) (mulOp (0 : R)) = 0 := by rw [mulOp_zero, map_zero]
  have hS : sigmaPi ħ q d A (sigmaPi ħ q d A φ) = (2 * m * ε) • φ := by
    have h1 := pauliHam_two_apply ħ q m d hd A 0 φ
    rw [hφ, hZ, LinearMap.zero_apply, smul_zero, add_zero] at h1
    have e : 2 * m * (1 / (2 * m)) = 1 := by field_simp
    calc sigmaPi ħ q d A (sigmaPi ħ q d A φ)
        = (2 * m) • ((1 / (2 * m)) • sigmaPi ħ q d A (sigmaPi ħ q d A φ)) := by
          rw [smul_smul, e, one_smul]
      _ = (2 * m) • (ε • φ) := by rw [← h1]
      _ = (2 * m * ε) • φ := by rw [smul_smul]
  have e1 : c * (c / (E + m * c ^ 2)) * (2 * m * ε) + m * c ^ 2 = E := by
    have h4 : c * (c / (E + m * c ^ 2)) * (2 * m * ε) = E - m * c ^ 2 := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_iff hE0]
      linear_combination -hE
    linear_combination h4
  have e2 : c - m * c ^ 2 * (c / (E + m * c ^ 2)) = E * (c / (E + m * c ^ 2)) := by
    have h5 : (E + m * c ^ 2) * (c / (E + m * c ^ 2)) = c := by
      rw [mul_div_assoc', mul_div_cancel_left₀ c hE0]
    linear_combination -h5
  have hup : c • (c / (E + m * c ^ 2)) • (2 * m * ε) • φ + (m * c ^ 2) • φ = E • φ := by
    rw [smul_smul, smul_smul, ← add_smul, e1]
  have hlo : c • sigmaPi ħ q d A φ - (m * c ^ 2) • (c / (E + m * c ^ 2)) • sigmaPi ħ q d A φ
      = E • (c / (E + m * c ^ 2)) • sigmaPi ħ q d A φ := by
    rw [smul_smul, smul_smul, ← sub_smul, e2]
  rw [diracHam_apply, sumElim_smul, hZ, map_smul (sigmaPi ħ q d A), hS]
  simp only [LinearMap.zero_apply, smul_zero, add_zero]
  rw [hup, hlo]

end Spinor

open Filter Topology in
/-- The positive Dirac energy `√((m c²)² + 2 m c² ε)` minus the rest energy tends to `ε` as the
speed of light grows without bound. -/
theorem tendsto_dirac_energy_sub_rest (m ε : ℝ) (hm : 0 < m) :
    Tendsto (fun c : ℝ => Real.sqrt ((m * c ^ 2) ^ 2 + 2 * m * c ^ 2 * ε) - m * c ^ 2)
      atTop (𝓝 ε) := by
  have hden : Tendsto (fun c : ℝ => m * c ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop hm (tendsto_pow_atTop two_ne_zero)
  have hu : Tendsto (fun c : ℝ => 2 * ε / (m * c ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hg : ContinuousAt (fun x : ℝ => 2 * ε / (Real.sqrt (1 + x) + 1)) 0 := by
    refine ContinuousAt.div continuousAt_const ?_ ?_
    · exact ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).add
        continuous_const).continuousAt
    · have h0 : (0 : ℝ) ≤ Real.sqrt (1 + 0) := Real.sqrt_nonneg _
      linarith
  have hlim : Tendsto (fun c : ℝ => 2 * ε / (Real.sqrt (1 + 2 * ε / (m * c ^ 2)) + 1)) atTop
      (𝓝 ε) := by
    have h := hg.tendsto.comp hu
    have e0 : 2 * ε / (Real.sqrt (1 + 0) + 1) = ε := by
      rw [add_zero, Real.sqrt_one]
      ring
    rw [e0] at h
    exact h
  refine hlim.congr' ?_
  have hev : ∀ᶠ c : ℝ in atTop, -1 < 2 * ε / (m * c ^ 2) :=
    hu.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with c h1 hc
  have hM : 0 < m * c ^ 2 := mul_pos hm (pow_pos hc 2)
  have hpos : 0 ≤ 1 + 2 * ε / (m * c ^ 2) := by linarith
  have hs := Real.mul_self_sqrt hpos
  have hrad : (m * c ^ 2) ^ 2 + 2 * m * c ^ 2 * ε
      = (m * c ^ 2) ^ 2 * (1 + 2 * ε / (m * c ^ 2)) := by
    field_simp
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM.le]
  have hne : Real.sqrt (1 + 2 * ε / (m * c ^ 2)) + 1 ≠ 0 := by
    have hsn : 0 ≤ Real.sqrt (1 + 2 * ε / (m * c ^ 2)) := Real.sqrt_nonneg _
    linarith
  rw [div_eq_iff hne]
  have hmul : m * c ^ 2 * (2 * ε / (m * c ^ 2)) = 2 * ε := by
    field_simp
  linear_combination (-(m * c ^ 2)) * hs - hmul

section SpinorReal

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- For real mass, speed of light and Pauli energy, the positive root `E = √((m c²)² + 2 m c² ε)`
is an exact Dirac energy in a pure magnetic field, with the eigenfunction built from the Pauli
eigenfunction. Together with `tendsto_dirac_energy_sub_rest` this is the non-relativistic limit
of these energies: `E - m c² → ε`. -/
theorem dirac_eigen_real (ħ q : ℂ) (m c ε : ℝ) (hm : 0 < m) (hc : 0 < c)
    (hr : 0 ≤ (m * c ^ 2) ^ 2 + 2 * m * c ^ 2 * ε)
    (d : Fin 3 → Derivation ℂ R R) (hd : ∀ j k f, d j (d k f) = d k (d j f)) (A : Fin 3 → R)
    (φ : Fin 2 → R) (hφ : pauliHam ħ q (m : ℂ) 2 d A 0 φ = (ε : ℂ) • φ) :
    diracHam ħ q (m : ℂ) (c : ℂ) d A 0
        (Sum.elim φ (((c : ℂ) / ((Real.sqrt ((m * c ^ 2) ^ 2 + 2 * m * c ^ 2 * ε) : ℝ)
          + (m : ℂ) * (c : ℂ) ^ 2)) • sigmaPi ħ q d A φ))
      = ((Real.sqrt ((m * c ^ 2) ^ 2 + 2 * m * c ^ 2 * ε) : ℝ) : ℂ) •
        Sum.elim φ (((c : ℂ) / ((Real.sqrt ((m * c ^ 2) ^ 2 + 2 * m * c ^ 2 * ε) : ℝ)
          + (m : ℂ) * (c : ℂ) ^ 2)) • sigmaPi ħ q d A φ) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hE : ((Real.sqrt ((m * c ^ 2) ^ 2 + 2 * m * c ^ 2 * ε) : ℝ) : ℂ) ^ 2
      = ((m : ℂ) * (c : ℂ) ^ 2) ^ 2 + 2 * (m : ℂ) * (c : ℂ) ^ 2 * (ε : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr]
    push_cast
    ring
  have hE0 : ((Real.sqrt ((m * c ^ 2) ^ 2 + 2 * m * c ^ 2 * ε) : ℝ) : ℂ)
      + (m : ℂ) * (c : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt ((m * c ^ 2) ^ 2 + 2 * m * c ^ 2 * ε) + m * c ^ 2 :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (mul_pos hm (pow_pos hc 2))
    exact_mod_cast hpos.ne'
  exact dirac_eigen_of_pauli_eigen ħ q m c ε _ hm' d hd A φ hφ hE hE0

end SpinorReal

/-! ## 9. Uniform field: orbital and spin magnetic moments in one expansion -/

section Uniform

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The canonical momentum `p_j = -iħ ∂_j`. -/
def mom (ħ : ℂ) (d : Fin 3 → Derivation ℂ R R) (j : Fin 3) : Module.End ℂ R :=
  (-(I * ħ)) • (d j : R →ₗ[ℂ] R)

theorem mom_apply (ħ : ℂ) (d : Fin 3 → Derivation ℂ R R) (j : Fin 3) (f : R) :
    mom ħ d j f = (-(I * ħ)) • d j f := rfl

/-- Orbital angular momentum `L = x × p`. -/
def angMom (ħ : ℂ) (d : Fin 3 → Derivation ℂ R R) (x : Fin 3 → R) : Fin 3 → Module.End ℂ R :=
  ![mulOp (x 1) * mom ħ d 2 - mulOp (x 2) * mom ħ d 1,
    mulOp (x 2) * mom ħ d 0 - mulOp (x 0) * mom ħ d 2,
    mulOp (x 0) * mom ħ d 1 - mulOp (x 1) * mom ħ d 0]

/-- The vector potential `β × x`. -/
def crossGauge (β : Fin 3 → ℂ) (x : Fin 3 → R) : Fin 3 → R :=
  ![β 1 • x 2 - β 2 • x 1, β 2 • x 0 - β 0 • x 2, β 0 • x 1 - β 1 • x 0]

/-- The symmetric gauge of a uniform magnetic field `b`: `A = (b × x) / 2`. -/
def symGauge (b : Fin 3 → ℂ) (x : Fin 3 → R) : Fin 3 → R :=
  crossGauge (fun l => b l / 2) x

theorem curl_crossGauge (d : Fin 3 → Derivation ℂ R R) (x : Fin 3 → R)
    (hx : ∀ j k, d j (x k) = if j = k then 1 else 0) (β : Fin 3 → ℂ) :
    curl d (crossGauge β x) = fun j => algebraMap ℂ R (2 * β j) := by
  funext j
  fin_cases j <;> simp [curl, crossGauge, hx, Algebra.algebraMap_eq_smul_one] <;> module

theorem piSq_crossGauge (ħ q : ℂ) (d : Fin 3 → Derivation ℂ R R) (x : Fin 3 → R)
    (hx : ∀ j k, d j (x k) = if j = k then 1 else 0) (β : Fin 3 → ℂ) :
    piSq ħ q d (crossGauge β x)
      = ∑ j, mom ħ d j * mom ħ d j - (2 * q) • ∑ l, β l • angMom ħ d x l
        + (q ^ 2) • mulOp (∑ j, crossGauge β x j ^ 2) := by
  have hs : ∀ (c : ℂ) (r : R), c • r = algebraMap ℂ R c * r := fun c r => Algebra.smul_def c r
  refine LinearMap.ext fun f => ?_
  simp [piSq, kinMom_apply, mom_apply, angMom, crossGauge, mulOp_apply, Fin.sum_univ_three, hx,
    hs, map_ofNat]
  ring

theorem mulOp_algebraMap (c : ℂ) : mulOp (algebraMap ℂ R c) = c • (1 : Module.End ℂ R) :=
  LinearMap.ext fun g => by
    rw [mulOp_apply, LinearMap.smul_apply, Module.End.one_apply, Algebra.smul_def]

/-- In the symmetric gauge of a uniform field `b`:
`π² = p² - q b · L + q² A²`, with `L = x × p` the orbital angular momentum. -/
theorem piSq_symGauge (ħ q : ℂ) (d : Fin 3 → Derivation ℂ R R) (x : Fin 3 → R)
    (hx : ∀ j k, d j (x k) = if j = k then 1 else 0) (b : Fin 3 → ℂ) :
    piSq ħ q d (symGauge b x)
      = ∑ j, mom ħ d j * mom ħ d j - q • ∑ l, b l • angMom ħ d x l
        + (q ^ 2) • mulOp (∑ j, symGauge b x j ^ 2) := by
  rw [symGauge, piSq_crossGauge ħ q d x hx]
  simp only [Fin.sum_univ_three]
  module

/-- The magnetic moment operator `μ = (q / 2m) (L + g S)` of a particle of charge `q` and mass
`m` whose spin has g-factor `g`; the orbital part has g-factor one. -/
def magMoment (ħ q m g : ℂ) (d : Fin 3 → Derivation ℂ R R) (x : Fin 3 → R) (l : Fin 3) :
    Module.End ℂ (Fin 2 → R) :=
  (q / (2 * m)) • (liftOp (Fin 2) (angMom ħ d x l) + g • matOp (spin ħ l))

/-- **The Pauli Hamiltonian in a uniform magnetic field `b`** (symmetric gauge):
`H = p² / 2m - b · μ + (q² / 2m) A² + q Φ` with `μ = (q / 2m) (L + g S)`. The term linear in the
field is the Zeeman energy `-b · μ` of the orbital and spin magnetic moments together. -/
theorem pauliHam_uniform (ħ q m g : ℂ) (d : Fin 3 → Derivation ℂ R R) (x : Fin 3 → R)
    (hx : ∀ j k, d j (x k) = if j = k then 1 else 0) (b : Fin 3 → ℂ) (Φ : R) :
    pauliHam ħ q m g d (symGauge b x) Φ
      = (1 / (2 * m)) • liftOp (Fin 2) (∑ j, mom ħ d j * mom ħ d j)
        - ∑ l, b l • magMoment ħ q m g d x l
        + (q ^ 2 / (2 * m)) • liftOp (Fin 2) (mulOp (∑ j, symGauge b x j ^ 2))
        + q • liftOp (Fin 2) (mulOp Φ) := by
  have hB : ∀ l, liftOp (Fin 2) (mulOp (curl d (symGauge b x) l))
      = b l • (1 : Module.End ℂ (Fin 2 → R)) := by
    intro l
    have h2 : (2 : ℂ) * (b l / 2) = b l := by ring
    simp only [symGauge, curl_crossGauge d x hx, mulOp_algebraMap, map_smul, map_one, h2]
  rw [pauliHam, piSq_symGauge ħ q d x hx b, spinB]
  simp only [hB, magMoment, Fin.sum_univ_three, map_add, map_sub, map_smul, mul_smul_comm,
    mul_one]
  module

/-- The orbital and the spin g-factors are separately well defined: if the operator `L_z + 2 S_z`
is also `a L_z + g' S_z`, then `a = 1` and `g' = 2`. -/
theorem moment_coefficients_unique [Nontrivial R] (ħ : ℂ) (hħ : ħ ≠ 0)
    (d : Fin 3 → Derivation ℂ R R) (x : Fin 3 → R)
    (hx : ∀ j k, d j (x k) = if j = k then 1 else 0) (a g' : ℂ)
    (h : liftOp (Fin 2) (angMom ħ d x 2) + (2 : ℂ) • matOp (spin ħ 2)
      = a • liftOp (Fin 2) (angMom ħ d x 2)
        + g' • (matOp (spin ħ 2) : Module.End ℂ (Fin 2 → R))) :
    a = 1 ∧ g' = 2 := by
  have e1 := congrFun (LinearMap.congr_fun h ![1, 0]) 0
  have e2 := congrFun (LinearMap.congr_fun h ![x 0, 0]) 0
  simp [angMom, mom_apply, mulOp_apply, matOp_apply, liftOp_apply, spin, σ, hx] at e1 e2
  have h1 : ((2 - g') * (ħ / 2)) • (1 : R) = 0 := by linear_combination (norm := module) e1
  have h3 := (mul_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right one_ne_zero)).resolve_right
    (div_ne_zero hħ two_ne_zero)
  have hg : g' = 2 := by linear_combination -h3
  rw [hg] at e2
  have h2 : ((1 - a) * (I * ħ)) • x 1 = 0 := by linear_combination (norm := module) e2
  have hx1 : x 1 ≠ 0 := by
    intro h0
    have h4 := hx 1 1
    rw [h0, map_zero, if_pos rfl] at h4
    exact zero_ne_one h4
  have h5 := (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hx1)).resolve_right
    (mul_ne_zero I_ne_zero hħ)
  exact ⟨by linear_combination -h5, hg⟩

/-- Orbital angular momentum obeys the angular momentum commutation relations. -/
theorem angMom_comm01 (ħ : ℂ) (d : Fin 3 → Derivation ℂ R R)
    (hd : ∀ j k f, d j (d k f) = d k (d j f)) (x : Fin 3 → R)
    (hx : ∀ j k, d j (x k) = if j = k then 1 else 0) :
    angMom ħ d x 0 * angMom ħ d x 1 - angMom ħ d x 1 * angMom ħ d x 0
      = (I * ħ) • angMom ħ d x 2 := by
  have hs : ∀ (c : ℂ) (r : R), c • r = algebraMap ℂ R c * r := fun c r => Algebra.smul_def c r
  refine LinearMap.ext fun f => ?_
  simp [angMom, mom_apply, mulOp_apply, hx, hs]
  rw [hd 2 0 f, hd 1 0 f, hd 1 2 f]
  ring

theorem angMom_comm12 (ħ : ℂ) (d : Fin 3 → Derivation ℂ R R)
    (hd : ∀ j k f, d j (d k f) = d k (d j f)) (x : Fin 3 → R)
    (hx : ∀ j k, d j (x k) = if j = k then 1 else 0) :
    angMom ħ d x 1 * angMom ħ d x 2 - angMom ħ d x 2 * angMom ħ d x 1
      = (I * ħ) • angMom ħ d x 0 := by
  have hs : ∀ (c : ℂ) (r : R), c • r = algebraMap ℂ R c * r := fun c r => Algebra.smul_def c r
  refine LinearMap.ext fun f => ?_
  simp [angMom, mom_apply, mulOp_apply, hx, hs]
  rw [hd 0 1 f, hd 2 1 f, hd 2 0 f]
  ring

theorem angMom_comm20 (ħ : ℂ) (d : Fin 3 → Derivation ℂ R R)
    (hd : ∀ j k f, d j (d k f) = d k (d j f)) (x : Fin 3 → R)
    (hx : ∀ j k, d j (x k) = if j = k then 1 else 0) :
    angMom ħ d x 2 * angMom ħ d x 0 - angMom ħ d x 0 * angMom ħ d x 2
      = (I * ħ) • angMom ħ d x 1 := by
  have hs : ∀ (c : ℂ) (r : R), c • r = algebraMap ℂ R c * r := fun c r => Algebra.smul_def c r
  refine LinearMap.ext fun f => ?_
  simp [angMom, mom_apply, mulOp_apply, hx, hs]
  rw [hd 1 2 f, hd 0 2 f, hd 0 1 f]
  ring

end Uniform

/-! ## 10. Minimal coupling is needed: a Pauli term shifts g -/

section PauliTerm

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The magnetic part of a non-minimal Pauli coupling, `β S · B` in 2 × 2 blocks. -/
def pauliTerm (ħ : ℂ) (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) :
    Module.End ℂ (Fin 2 ⊕ Fin 2 → R) :=
  ∑ l, matOp (Matrix.fromBlocks (spin ħ l) 0 0 (-(spin ħ l)))
    * liftOp (Fin 2 ⊕ Fin 2) (mulOp (curl d A l))

theorem pauliTerm_apply (ħ : ℂ) (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R)
    (φ χ : Fin 2 → R) :
    pauliTerm ħ d A (Sum.elim φ χ) = Sum.elim (spinB ħ d A φ) (-(spinB ħ d A χ)) := by
  funext a
  (rcases a with a | a <;>
    simp [pauliTerm, spinB, matOp_apply, liftOp_apply, mulOp_apply, Fintype.sum_sum_type])
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by abel

/-- The Dirac Hamiltonian in a magnetic field with a non-minimal Pauli term of strength `a`
added: `H_a = c α · π + β m c² - a (q / m) β S · B`. Minimal coupling is `a = 0`. -/
def diracHamPauli (ħ q m c a : ℂ) (d : Fin 3 → Derivation ℂ R R) (A : Fin 3 → R) :
    Module.End ℂ (Fin 2 ⊕ Fin 2 → R) :=
  diracHam ħ q m c d A 0 - (a * (q / m)) • pauliTerm ħ d A

/-- **Sharpness.** With a Pauli term of strength `a` the same exact elimination gives the Pauli
equation with g-factor `2 + 2a`. The value `2` belongs to minimal coupling alone. -/
theorem pauli_from_diracHamPauli (ħ q m c a ε : ℂ) (hm : m ≠ 0) (hc : c ≠ 0)
    (d : Fin 3 → Derivation ℂ R R) (hd : ∀ j k f, d j (d k f) = d k (d j f)) (A : Fin 3 → R)
    (φ χ : Fin 2 → R)
    (h : diracHamPauli ħ q m c a d A (Sum.elim φ χ) = (m * c ^ 2 + ε) • Sum.elim φ χ) :
    pauliHam ħ q m (2 + 2 * a) d A 0 φ
      = ε • φ + (1 / (2 * m * c)) •
          sigmaPi ħ q d A (ε • χ - (a * (q / m)) • spinB ħ d A χ) := by
  have hZ : liftOp (Fin 2) (mulOp (0 : R)) = 0 := by rw [mulOp_zero, map_zero]
  rw [diracHamPauli, LinearMap.sub_apply, LinearMap.smul_apply, diracHam_apply, pauliTerm_apply,
    sumElim_smul, sumElim_smul, hZ] at h
  simp only [LinearMap.zero_apply, smul_zero, add_zero] at h
  have hu : c • sigmaPi ħ q d A χ + (m * c ^ 2) • φ - (a * (q / m)) • spinB ħ d A φ
      = (m * c ^ 2 + ε) • φ := funext fun i => congrFun h (Sum.inl i)
  have hl0 : c • sigmaPi ħ q d A φ - (m * c ^ 2) • χ - (a * (q / m)) • -(spinB ħ d A χ)
      = (m * c ^ 2 + ε) • χ := funext fun i => congrFun h (Sum.inr i)
  have hl := congrArg (sigmaPi ħ q d A) hl0
  simp only [map_sub, map_smul, map_neg] at hl
  have hY : c • sigmaPi ħ q d A χ = ε • φ + (a * (q / m)) • spinB ħ d A φ := by
    linear_combination (norm := module) hu
  have hX : c • sigmaPi ħ q d A (sigmaPi ħ q d A φ)
      = (2 * m * c) • (ε • φ + (a * (q / m)) • spinB ħ d A φ)
        + (ε • sigmaPi ħ q d A χ - (a * (q / m)) • sigmaPi ħ q d A (spinB ħ d A χ)) := by
    rw [← hY]
    linear_combination (norm := module) hl
  have h2mc : 2 * m * c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hm) hc
  have e1 : 1 / (2 * m) = 1 / (2 * m * c) * c := by field_simp
  have e2 : (2 + 2 * a) * (q / (2 * m)) = 2 * (q / (2 * m)) + a * (q / m) := by
    field_simp
  have hP : pauliHam ħ q m (2 + 2 * a) d A 0 φ
      = (1 / (2 * m)) • sigmaPi ħ q d A (sigmaPi ħ q d A φ)
        - (a * (q / m)) • spinB ħ d A φ := by
    have h2 := pauliHam_two_apply ħ q m d hd A 0 φ
    rw [hZ, LinearMap.zero_apply, smul_zero, add_zero] at h2
    rw [← h2, pauliHam, pauliHam, e2, hZ]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_zero, add_zero]
    module
  rw [hP, e1, ← smul_smul, hX, map_sub, map_smul, map_smul, smul_add, smul_smul,
    one_div_mul_cancel h2mc, one_smul]
  module

end PauliTerm

/-! ## 11. The covariant Dirac operator and its square -/

section Covariant

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The Minkowski metric `diag(1, -1, -1, -1)`. -/
def η (μ ν : Fin 4) : ℂ := if μ = ν then (if μ = 0 then 1 else -1) else 0

/-- The covariant kinetic momentum of minimal coupling, `P_μ = iħ ∂_μ - q A_μ`. -/
def kinMom4 (ħ q : ℂ) (d : Fin 4 → Derivation ℂ R R) (A : Fin 4 → R) (μ : Fin 4) :
    Module.End ℂ R :=
  (I * ħ) • (d μ : R →ₗ[ℂ] R) - q • mulOp (A μ)

theorem kinMom4_apply (ħ q : ℂ) (d : Fin 4 → Derivation ℂ R R) (A : Fin 4 → R) (μ : Fin 4)
    (f : R) : kinMom4 ħ q d A μ f = (I * ħ) • d μ f - q • (A μ * f) := rfl

/-- The field strength `F_μν = ∂_μ A_ν - ∂_ν A_μ`. -/
def fieldStrength (d : Fin 4 → Derivation ℂ R R) (A : Fin 4 → R) (μ ν : Fin 4) : R :=
  d μ (A ν) - d ν (A μ)

/-- `[P_μ, P_ν] = -iħq F_μν`. -/
theorem kinMom4_comm (ħ q : ℂ) (d : Fin 4 → Derivation ℂ R R)
    (hd : ∀ μ ν f, d μ (d ν f) = d ν (d μ f)) (A : Fin 4 → R) (μ ν : Fin 4) :
    kinMom4 ħ q d A μ * kinMom4 ħ q d A ν - kinMom4 ħ q d A ν * kinMom4 ħ q d A μ
      = (-(I * ħ * q)) • mulOp (fieldStrength d A μ ν) := by
  refine LinearMap.ext fun f => ?_
  show kinMom4 ħ q d A μ (kinMom4 ħ q d A ν f) - kinMom4 ħ q d A ν (kinMom4 ħ q d A μ f)
    = (-(I * ħ * q)) • ((d μ (A ν) - d ν (A μ)) * f)
  simp only [kinMom4_apply, map_sub, Derivation.leibniz, smul_eq_mul, Algebra.smul_def,
    map_mul, map_neg, Derivation.map_algebraMap]
  rw [hd μ ν f]
  ring

/-- The Dirac operator `γ^μ P_μ` for any matrices `γ`, on `n`-component wavefunctions. -/
def diracOp {n : Type*} [Fintype n] [DecidableEq n] (γ : Fin 4 → Matrix n n ℂ) (ħ q : ℂ)
    (d : Fin 4 → Derivation ℂ R R) (A : Fin 4 → R) : Module.End ℂ (n → R) :=
  ∑ μ, matOp (γ μ) * liftOp n (kinMom4 ħ q d A μ)

/-- **Exact squaring of the Dirac operator under minimal coupling**, for any matrices obeying
the Clifford relation `γ^μ γ^ν + γ^ν γ^μ = 2 η^{μν}`:
`(γ · P)² = η^{μν} P_μ P_ν - (iħq / 2) γ^μ γ^ν F_μν`. -/
theorem diracOp_sq {n : Type*} [Fintype n] [DecidableEq n] (γ : Fin 4 → Matrix n n ℂ)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * η μ ν) • (1 : Matrix n n ℂ)) (ħ q : ℂ)
    (d : Fin 4 → Derivation ℂ R R) (hd : ∀ μ ν f, d μ (d ν f) = d ν (d μ f)) (A : Fin 4 → R) :
    diracOp γ ħ q d A * diracOp γ ħ q d A
      = ∑ μ, ∑ ν, η μ ν • liftOp n (kinMom4 ħ q d A μ * kinMom4 ħ q d A ν)
        - (I * ħ * q / 2) •
          ∑ μ, ∑ ν, matOp (γ μ * γ ν) * liftOp n (mulOp (fieldStrength d A μ ν)) := by
  have h := clifford_sq (fun μ => (matOp (γ μ) : Module.End ℂ (n → R)))
    (fun μ => liftOp n (kinMom4 ħ q d A μ)) η (fun j k => liftOp_commute_matOp _ _)
    (fun j k => by rw [← map_mul, ← map_mul, ← map_add, hγ, map_smul, map_one])
  have hc : ∀ μ ν, liftOp n (kinMom4 ħ q d A μ) * liftOp n (kinMom4 ħ q d A ν)
      - liftOp n (kinMom4 ħ q d A ν) * liftOp n (kinMom4 ħ q d A μ)
      = (-(I * ħ * q)) • liftOp n (mulOp (fieldStrength d A μ ν)) := fun μ ν => by
    rw [← map_mul, ← map_mul, ← map_sub, kinMom4_comm ħ q d hd A μ ν, map_smul]
  rw [diracOp]
  simp only [hc, mul_smul_comm, ← Finset.smul_sum, smul_smul] at h
  simp only [map_mul]
  rw [h]
  module

/-- Every solution of the Dirac equation `γ · P ψ = m c ψ` solves the second-order equation
`(η^{μν} P_μ P_ν - (iħq / 2) γ^μ γ^ν F_μν) ψ = (m c)² ψ`. -/
theorem diracOp_second_order {n : Type*} [Fintype n] [DecidableEq n] (γ : Fin 4 → Matrix n n ℂ)
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * η μ ν) • (1 : Matrix n n ℂ)) (ħ q m c : ℂ)
    (d : Fin 4 → Derivation ℂ R R) (hd : ∀ μ ν f, d μ (d ν f) = d ν (d μ f)) (A : Fin 4 → R)
    (ψ : n → R) (h : diracOp γ ħ q d A ψ = (m * c) • ψ) :
    (∑ μ, ∑ ν, η μ ν • liftOp n (kinMom4 ħ q d A μ * kinMom4 ħ q d A ν)
        - (I * ħ * q / 2) •
          ∑ μ, ∑ ν, matOp (γ μ * γ ν) * liftOp n (mulOp (fieldStrength d A μ ν))) ψ
      = ((m * c) ^ 2) • ψ := by
  rw [← diracOp_sq γ hγ ħ q d hd A, Module.End.mul_apply, h, map_smul, h, smul_smul, sq]

/-- Dirac's `γ` matrices in the standard representation: `γ⁰ = β`, `γʲ = β αʲ`. -/
def γD (μ : Fin 4) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Fin.cases β (fun j => β * α j) μ

/-- The standard `γ` matrices obey the Clifford relation of the Minkowski metric. -/
theorem γD_clifford (μ ν : Fin 4) :
    γD μ * γD ν + γD ν * γD μ
      = (2 * η μ ν) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  have hαβ : ∀ j, α j * β = -(β * α j) := fun j => eq_neg_of_add_eq_zero_left (α_β j)
  have h1 : ∀ k, β * (β * α k) = α k := fun k => by rw [← mul_assoc, β_sq, one_mul]
  have h2 : ∀ k, (β * α k) * β = -α k := fun k => by
    rw [mul_assoc, hαβ, mul_neg, h1]
  have h3 : ∀ j k, (β * α j) * (β * α k) = -(α j * α k) := fun j k => by
    rw [mul_assoc, ← mul_assoc (α j) β (α k), hαβ, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc,
      β_sq, one_mul]
  refine Fin.cases ?_ (fun j => ?_) μ <;> refine Fin.cases ?_ (fun k => ?_) ν
  · show β * β + β * β = (2 * η 0 0) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    rw [β_sq, η, if_pos rfl, if_pos rfl, mul_one, two_smul]
  · show β * (β * α k) + (β * α k) * β
      = (2 * η 0 k.succ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    rw [h1, h2, η, if_neg (Fin.succ_ne_zero k).symm, mul_zero, zero_smul, add_neg_cancel]
  · show (β * α j) * β + β * (β * α j)
      = (2 * η j.succ 0) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    rw [h1, h2, η, if_neg (Fin.succ_ne_zero j), mul_zero, zero_smul, neg_add_cancel]
  · show (β * α j) * (β * α k) + (β * α k) * (β * α j)
      = (2 * η j.succ k.succ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    rw [h3, h3, ← neg_add, α_clifford j k, η]
    by_cases hjk : j = k
    · rw [if_pos hjk, if_pos (congrArg Fin.succ hjk), if_neg (Fin.succ_ne_zero j)]
      module
    · rw [if_neg hjk, if_neg (fun h => hjk (Fin.succ_injective _ h))]
      module

/-- **The covariant Dirac equation is the Hamiltonian one.** With the standard `γ` matrices,
`γ · P ψ = m c ψ` holds if and only if `c P₀ ψ = H ψ`, where `H` is the Dirac Hamiltonian
`c α · π + β m c²` built from the space components (`π_j = -P_j`). With `x⁰ = c t` and
`A₀ = Φ / c` the left side is `(iħ ∂_t - q Φ) ψ`. -/
theorem diracOp_iff_hamiltonian (ħ q m c : ℂ) (hc : c ≠ 0) (d : Fin 4 → Derivation ℂ R R)
    (A : Fin 4 → R) (ψ : Fin 2 ⊕ Fin 2 → R) :
    diracOp γD ħ q d A ψ = (m * c) • ψ ↔
      c • liftOp (Fin 2 ⊕ Fin 2) (kinMom4 ħ q d A 0) ψ
        = diracHam ħ q m c (fun j => d j.succ) (fun j => -(A j.succ)) 0 ψ := by
  have hπ : ∀ j : Fin 3, kinMom ħ q (fun j => d j.succ) (fun j => -(A j.succ)) j
      = -(kinMom4 ħ q d A j.succ) := by
    intro j
    refine LinearMap.ext fun f => ?_
    show (-(I * ħ)) • d j.succ f - q • (-(A j.succ) * f)
      = -((I * ħ) • d j.succ f - q • (A j.succ * f))
    rw [neg_mul, smul_neg, neg_smul]
    abel
  have hβ : ∀ φ : Fin 2 ⊕ Fin 2 → R, matOp β (matOp β φ) = φ := fun φ => by
    rw [← Module.End.mul_apply, ← map_mul, β_sq, map_one, Module.End.one_apply]
  have hZ : liftOp (Fin 2 ⊕ Fin 2) (mulOp (0 : R)) = 0 := by rw [mulOp_zero, map_zero]
  have hD : matOp β (diracOp γD ħ q d A ψ)
      = liftOp (Fin 2 ⊕ Fin 2) (kinMom4 ħ q d A 0) ψ
        + ∑ j : Fin 3, matOp (α j) (liftOp (Fin 2 ⊕ Fin 2) (kinMom4 ħ q d A j.succ) ψ) := by
    have e0 : ∀ φ : Fin 2 ⊕ Fin 2 → R, matOp β (matOp (γD 0) φ) = φ := fun φ => hβ φ
    have ej : ∀ (j : Fin 3) (φ : Fin 2 ⊕ Fin 2 → R),
        matOp β (matOp (γD j.succ) φ) = matOp (α j) φ := fun j φ => by
      show matOp β (matOp (β * α j) φ) = matOp (α j) φ
      rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, β_sq, one_mul]
    rw [diracOp, LinearMap.sum_apply, map_sum, Fin.sum_univ_succ]
    simp only [Module.End.mul_apply, e0, ej]
  have hH : diracHam ħ q m c (fun j => d j.succ) (fun j => -(A j.succ)) 0 ψ
      = (m * c ^ 2) • matOp β ψ
        - c • ∑ j : Fin 3, matOp (α j) (liftOp (Fin 2 ⊕ Fin 2) (kinMom4 ħ q d A j.succ) ψ) := by
    rw [diracHam, hZ]
    simp only [hπ, map_neg, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.neg_apply, Module.End.mul_apply,
      smul_zero, add_zero, Finset.sum_neg_distrib, smul_neg]
    abel
  rw [hH]
  constructor
  · intro h
    have h2 := congrArg (matOp β) h
    rw [hD, map_smul] at h2
    linear_combination (norm := module) c • h2
  · intro h
    have h3 : matOp β (diracOp γD ħ q d A ψ) = matOp β ((m * c) • ψ) := by
      rw [hD, map_smul]
      have inj : ∀ x y : Fin 2 ⊕ Fin 2 → R, c • x = c • y ↔ x = y :=
        fun x y => (smul_right_injective (Fin 2 ⊕ Fin 2 → R) hc).eq_iff
      rw [← inj]
      linear_combination (norm := module) h
    have h4 := congrArg (matOp β) h3
    rw [hβ, hβ] at h4
    exact h4

end Covariant

/-! ## 12. The concrete setting: smooth wavefunctions on `ℝⁿ` with real coordinate derivatives -/

section Smooth

open scoped ContDiff

/-- Smooth complex-valued functions on `ℝⁿ`, as a commutative algebra over `ℂ`. -/
def smoothSub (n : ℕ) : Subalgebra ℂ ((Fin n → ℝ) → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' := fun {f g} hf hg =>
    ContDiff.mul (show ContDiff ℝ ∞ f from hf) (show ContDiff ℝ ∞ g from hg)
  add_mem' := fun {f g} hf hg =>
    ContDiff.add (show ContDiff ℝ ∞ f from hf) (show ContDiff ℝ ∞ g from hg)
  algebraMap_mem' := fun c => (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin n → ℝ => c))

theorem smooth_of_mem {n : ℕ} (f : smoothSub n) : ContDiff ℝ ∞ (f : (Fin n → ℝ) → ℂ) := f.2

theorem differentiableAt_of_mem {n : ℕ} (f : smoothSub n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (f : (Fin n → ℝ) → ℂ) x :=
  ((contDiff_infty_iff_fderiv.mp (smooth_of_mem f)).1) x

/-- The derivative along the `j`-th coordinate axis, as a derivation of the algebra of smooth
functions. Its value is the Fréchet derivative applied to the `j`-th basis vector. -/
def pd (n : ℕ) (j : Fin n) : Derivation ℂ (smoothSub n) (smoothSub n) where
  toFun f := ⟨fun x => fderiv ℝ (f : (Fin n → ℝ) → ℂ) x (Pi.single j 1),
    ((contDiff_infty_iff_fderiv.mp (smooth_of_mem f)).2).clm_apply contDiff_const⟩
  map_add' f g := by
    refine Subtype.ext (funext fun x => ?_)
    show fderiv ℝ ((f : (Fin n → ℝ) → ℂ) + (g : (Fin n → ℝ) → ℂ)) x (Pi.single j 1)
      = fderiv ℝ (f : (Fin n → ℝ) → ℂ) x (Pi.single j 1)
        + fderiv ℝ (g : (Fin n → ℝ) → ℂ) x (Pi.single j 1)
    rw [fderiv_add (differentiableAt_of_mem f x) (differentiableAt_of_mem g x)]
    rfl
  map_smul' c f := by
    refine Subtype.ext (funext fun x => ?_)
    show fderiv ℝ (c • (f : (Fin n → ℝ) → ℂ)) x (Pi.single j 1)
      = c • fderiv ℝ (f : (Fin n → ℝ) → ℂ) x (Pi.single j 1)
    rw [fderiv_const_smul (differentiableAt_of_mem f x)]
    rfl
  map_one_eq_zero' := by
    refine Subtype.ext (funext fun x => ?_)
    show fderiv ℝ (fun _ : Fin n → ℝ => (1 : ℂ)) x (Pi.single j 1) = 0
    rw [(hasFDerivAt_const (1 : ℂ) x).fderiv]
    rfl
  leibniz' f g := by
    refine Subtype.ext (funext fun x => ?_)
    show fderiv ℝ ((f : (Fin n → ℝ) → ℂ) * (g : (Fin n → ℝ) → ℂ)) x (Pi.single j 1)
      = (f : (Fin n → ℝ) → ℂ) x * fderiv ℝ (g : (Fin n → ℝ) → ℂ) x (Pi.single j 1)
        + (g : (Fin n → ℝ) → ℂ) x * fderiv ℝ (f : (Fin n → ℝ) → ℂ) x (Pi.single j 1)
    rw [fderiv_mul (differentiableAt_of_mem f x) (differentiableAt_of_mem g x)]
    rfl

theorem pd_apply (n : ℕ) (j : Fin n) (f : smoothSub n) (x : Fin n → ℝ) :
    (pd n j f : (Fin n → ℝ) → ℂ) x = fderiv ℝ (f : (Fin n → ℝ) → ℂ) x (Pi.single j 1) := rfl

/-- Coordinate derivatives of smooth functions commute (symmetry of the second derivative). -/
theorem pd_comm (n : ℕ) (j k : Fin n) (f : smoothSub n) :
    pd n j (pd n k f) = pd n k (pd n j f) := by
  refine Subtype.ext (funext fun x => ?_)
  have hd : DifferentiableAt ℝ (fderiv ℝ (f : (Fin n → ℝ) → ℂ)) x :=
    ((contDiff_infty_iff_fderiv.mp
      (contDiff_infty_iff_fderiv.mp (smooth_of_mem f)).2).1) x
  have key : ∀ v w : Fin n → ℝ,
      fderiv ℝ (fun y => fderiv ℝ (f : (Fin n → ℝ) → ℂ) y v) x w
        = fderiv ℝ (fderiv ℝ (f : (Fin n → ℝ) → ℂ)) x w v := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  show fderiv ℝ (fun y => fderiv ℝ (f : (Fin n → ℝ) → ℂ) y (Pi.single k 1)) x (Pi.single j 1)
    = fderiv ℝ (fun y => fderiv ℝ (f : (Fin n → ℝ) → ℂ) y (Pi.single j 1)) x (Pi.single k 1)
  rw [key, key]
  exact second_derivative_symmetric (fun y => (differentiableAt_of_mem f y).hasFDerivAt)
    hd.hasFDerivAt (Pi.single j 1) (Pi.single k 1)

/-- The `k`-th coordinate function. -/
def coord (n : ℕ) (k : Fin n) : smoothSub n :=
  ⟨fun x => ((x k : ℝ) : ℂ),
    (show ContDiff ℝ ∞ (fun x : Fin n → ℝ => ((x k : ℝ) : ℂ)) from
      (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k)).contDiff)⟩

theorem pd_coord (n : ℕ) (j k : Fin n) : pd n j (coord n k) = if j = k then 1 else 0 := by
  have h : ∀ x : Fin n → ℝ, (pd n j (coord n k) : (Fin n → ℝ) → ℂ) x
      = (((Pi.single j (1 : ℝ) : Fin n → ℝ) k : ℝ) : ℂ) := by
    intro x
    show fderiv ℝ (⇑(Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k))) x (Pi.single j 1) = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  by_cases hjk : j = k
  · rw [if_pos hjk]
    refine Subtype.ext (funext fun x => ?_)
    rw [h x, hjk, Pi.single_eq_same]
    simp
  · rw [if_neg hjk]
    refine Subtype.ext (funext fun x => ?_)
    rw [h x, Pi.single_eq_of_ne (Ne.symm hjk)]
    simp

/-- On smooth functions the kinetic momentum is literally `-iħ ∂_j - q A_j` with the real
coordinate derivative. -/
theorem kinMom_smooth_apply (ħ q : ℂ) (A : Fin 3 → smoothSub 3) (j : Fin 3) (f : smoothSub 3)
    (x : Fin 3 → ℝ) :
    (kinMom ħ q (pd 3) A j f : (Fin 3 → ℝ) → ℂ) x
      = -(I * ħ) * fderiv ℝ (f : (Fin 3 → ℝ) → ℂ) x (Pi.single j 1)
        - q * ((A j : (Fin 3 → ℝ) → ℂ) x * (f : (Fin 3 → ℝ) → ℂ) x) := rfl

/-- **Minimal coupling on smooth functions.** For every smooth vector potential on `ℝ³`,
`[π_j, π_k] = iħq (∂_j A_k - ∂_k A_j)`. -/
theorem smooth_kinMom_comm (ħ q : ℂ) (A : Fin 3 → smoothSub 3) (j k : Fin 3) :
    kinMom ħ q (pd 3) A j * kinMom ħ q (pd 3) A k - kinMom ħ q (pd 3) A k * kinMom ħ q (pd 3) A j
      = (I * ħ * q) • mulOp (pd 3 j (A k) - pd 3 k (A j)) :=
  kinMom_comm ħ q (pd 3) (pd_comm 3) A j k

/-- The Pauli identity for smooth wavefunctions and potentials on `ℝ³`. -/
theorem smooth_pauli_identity (ħ q : ℂ) (A : Fin 3 → smoothSub 3) :
    sigmaPi ħ q (pd 3) A * sigmaPi ħ q (pd 3) A
      = liftOp (Fin 2) (piSq ħ q (pd 3) A) - (ħ * q) • sigmaB (pd 3) A :=
  pauli_identity ħ q (pd 3) (pd_comm 3) A

/-- Exact squaring of the Dirac Hamiltonian in any smooth magnetic field on `ℝ³`. -/
theorem smooth_diracHam_sq (ħ q m c : ℂ) (hm : m ≠ 0) (A : Fin 3 → smoothSub 3)
    (φ χ : Fin 2 → smoothSub 3) :
    diracHam ħ q m c (pd 3) A 0 (diracHam ħ q m c (pd 3) A 0 (Sum.elim φ χ))
      = ((m * c ^ 2) ^ 2) • Sum.elim φ χ
        + (2 * m * c ^ 2) •
          Sum.elim (pauliHam ħ q m 2 (pd 3) A 0 φ) (pauliHam ħ q m 2 (pd 3) A 0 χ) :=
  diracHam_sq ħ q m c hm (pd 3) (pd_comm 3) A φ χ

/-- The Pauli equation with `g = 2` from a stationary state of the Dirac Hamiltonian, for smooth
wavefunctions and potentials on `ℝ³`. -/
theorem smooth_pauli_from_dirac (ħ q m c ε : ℂ) (hm : m ≠ 0) (hc : c ≠ 0)
    (A : Fin 3 → smoothSub 3) (Φ : smoothSub 3) (φ χ : Fin 2 → smoothSub 3)
    (h : diracHam ħ q m c (pd 3) A Φ (Sum.elim φ χ) = (m * c ^ 2 + ε) • Sum.elim φ χ) :
    pauliHam ħ q m 2 (pd 3) A Φ φ
      = ε • φ + (1 / (2 * m * c)) •
          sigmaPi ħ q (pd 3) A (ε • χ - q • liftOp (Fin 2) (mulOp Φ) χ) :=
  pauli_from_dirac ħ q m c ε hm hc (pd 3) (pd_comm 3) A Φ φ χ h

/-- The uniform magnetic field `b` in the symmetric gauge, on `ℝ³`, is not zero when `b` is
not. -/
theorem smooth_uniform_curl_ne_zero (b : Fin 3 → ℂ) (hb : b ≠ 0) :
    curl (pd 3) (symGauge b (coord 3)) ≠ 0 := by
  intro h0
  apply hb
  funext l
  have h1 := congrFun h0 l
  rw [symGauge, curl_crossGauge (pd 3) (coord 3) (pd_coord 3)] at h1
  have h2 : (2 : ℂ) * (b l / 2) = b l := by ring
  have h3 : (2 : ℂ) * (b l / 2) = 0 := congrFun (congrArg Subtype.val h1) 0
  rw [← h2]
  exact h3

/-- **The magnetic moment of the Dirac particle in a uniform field, for smooth wavefunctions
on `ℝ³`.** The operator `(σ · π)² / 2m + q Φ` given by the Dirac equation is
`p² / 2m - b · μ + (q² / 2m) A² + q Φ` with magnetic moment `μ = (q / 2m) (L + g S)`
if and only if `g = 2`. -/
theorem smooth_uniform_g_eq_two_iff (ħ q m g : ℂ) (hħ : ħ ≠ 0) (hq : q ≠ 0) (hm : m ≠ 0)
    (b : Fin 3 → ℂ) (hb : b ≠ 0) (Φ : smoothSub 3) :
    (1 / (2 * m)) • (sigmaPi ħ q (pd 3) (symGauge b (coord 3))
          * sigmaPi ħ q (pd 3) (symGauge b (coord 3)))
        + q • liftOp (Fin 2) (mulOp Φ)
      = (1 / (2 * m)) • liftOp (Fin 2) (∑ j, mom ħ (pd 3) j * mom ħ (pd 3) j)
        - ∑ l, b l • magMoment ħ q m g (pd 3) (coord 3) l
        + (q ^ 2 / (2 * m)) • liftOp (Fin 2) (mulOp (∑ j, symGauge b (coord 3) j ^ 2))
        + q • liftOp (Fin 2) (mulOp Φ) ↔ g = 2 := by
  rw [← pauliHam_uniform ħ q m g (pd 3) (coord 3) (pd_coord 3) b Φ]
  exact g_factor_eq_two_iff ħ q m g hħ hq hm (pd 3) (pd_comm 3) (symGauge b (coord 3)) Φ
    (smooth_uniform_curl_ne_zero b hb)

/-- **E-0106.** For smooth wavefunctions and smooth potentials on `ℝ³`, with nonzero `ħ`, `q`,
`m`, `c`:
1. in any magnetic field the Dirac Hamiltonian squares exactly to
   `(m c²)² + 2 m c² H_Pauli(g = 2)`;
2. every stationary state of the Dirac Hamiltonian, of energy `m c² + ε`, has an upper block that
   obeys the Pauli equation with `g = 2` up to the explicit remainder;
3. in every nonzero uniform field the Hamiltonian given by the Dirac equation has the Zeeman form
   with magnetic moment `(q / 2m) (L + g S)` if and only if `g = 2`. -/
theorem E0106 (ħ q m c : ℂ) (hħ : ħ ≠ 0) (hq : q ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0) :
    (∀ (A : Fin 3 → smoothSub 3) (φ χ : Fin 2 → smoothSub 3),
      diracHam ħ q m c (pd 3) A 0 (diracHam ħ q m c (pd 3) A 0 (Sum.elim φ χ))
        = ((m * c ^ 2) ^ 2) • Sum.elim φ χ
          + (2 * m * c ^ 2) •
            Sum.elim (pauliHam ħ q m 2 (pd 3) A 0 φ) (pauliHam ħ q m 2 (pd 3) A 0 χ)) ∧
    (∀ (A : Fin 3 → smoothSub 3) (Φ : smoothSub 3) (φ χ : Fin 2 → smoothSub 3) (ε : ℂ),
      diracHam ħ q m c (pd 3) A Φ (Sum.elim φ χ) = (m * c ^ 2 + ε) • Sum.elim φ χ →
      pauliHam ħ q m 2 (pd 3) A Φ φ
        = ε • φ + (1 / (2 * m * c)) •
            sigmaPi ħ q (pd 3) A (ε • χ - q • liftOp (Fin 2) (mulOp Φ) χ)) ∧
    (∀ (b : Fin 3 → ℂ) (Φ : smoothSub 3) (g : ℂ), b ≠ 0 →
      ((1 / (2 * m)) • (sigmaPi ħ q (pd 3) (symGauge b (coord 3))
            * sigmaPi ħ q (pd 3) (symGauge b (coord 3)))
          + q • liftOp (Fin 2) (mulOp Φ)
        = (1 / (2 * m)) • liftOp (Fin 2) (∑ j, mom ħ (pd 3) j * mom ħ (pd 3) j)
          - ∑ l, b l • magMoment ħ q m g (pd 3) (coord 3) l
          + (q ^ 2 / (2 * m)) • liftOp (Fin 2) (mulOp (∑ j, symGauge b (coord 3) j ^ 2))
          + q • liftOp (Fin 2) (mulOp Φ) ↔ g = 2)) :=
  ⟨fun A φ χ => smooth_diracHam_sq ħ q m c hm A φ χ,
    fun A Φ φ χ ε h => smooth_pauli_from_dirac ħ q m c ε hm hc A Φ φ χ h,
    fun b Φ g hb => smooth_uniform_g_eq_two_iff ħ q m g hħ hq hm b hb Φ⟩

end Smooth

end

end W50_E0106

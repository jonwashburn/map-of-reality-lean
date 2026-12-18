import Mathlib

/-!
# Four open-system and quantum-information theorems: Q-0169, Q-0078, Q-0095, Q-0080

Standalone file (`import Mathlib` only). Each square has its own namespace and one flagship
theorem collecting its results.

## Catalog statements (verbatim)

* Q-0169: "Derive the energy relaxation time T₁ and dephasing time T₂ of a two-level system and
  the bound T₂ ≤ 2T₁."
* Q-0078: "Derive that local measurements on one part of an entangled system cannot change the
  outcome statistics of the other."
* Q-0095: "Derive the decay of off-diagonal density-matrix elements when a system becomes
  correlated with its environment."
* Q-0080: "Derive that expectation values of position and momentum obey Newton's equations when
  the force varies slowly over the wave packet."

## Conventions

* Finite-dimensional Hilbert spaces are `ℂ^A` for an arbitrary finite index type `A`; operators
  are `Matrix A A ℂ`; a bipartite space is indexed by `A × B`; `⊗ₖ` is the Kronecker product.
* `star u ⬝ᵥ v = ∑ a, conj (u a) * v a` is the overlap `⟨u | v⟩`; Mathlib's inner product
  `⟪x, y⟫_ℂ` is conjugate-linear in its first argument.
* Lean's division is total (`x / 0 = 0`); statements that divide by a rate either assume the
  rate is nonzero or say explicitly that the identity also holds in the degenerate case.

## Scope (what each namespace proves, in brief)

* `W21Q0078`: no-signalling for every resolution of the identity (every POVM), every Kraus
  channel and every instrument, in both directions, for every bipartite matrix on arbitrary
  finite dimensions; the singlet as an entangled, correlated, non-signalling witness.
* `W21Q0095`: exact reduced-state formula `ρS' i j = ρS i j * trace ((V j)ᴴ V i ρE)` for the
  pointer-basis interaction `∑ i |i⟩⟨i| ⊗ V i` with mixed system and environment; the
  pure-environment overlap form; visibility bound and its equality case (collinear records) in
  any complex inner product space; `N` independent scatterings give the product of overlaps,
  hence exponential decay, with populations fixed.
* `W21Q0169`: exact closed-form `T₁`, `T₂` evolution for every solution of the phase-covariant
  GKSL equation (and existence); `T₂ ≤ 2 T₁` (rate form `Γ_x + Γ_y ≥ Γ_z` and its cyclic
  versions) for every `2`-positive (in particular completely positive) trace-preserving qubit
  dynamics with a right derivative at `0`; general Kossakowski matrix: rates
  `2 Re (K₀₀ + K₁₁)` etc., the Choi form `4 x† K x`, and complete positivity forces
  `Re (x† K x) ≥ 0`; for the phase-covariant family, complete positivity for all `t ≥ 0` is
  equivalent to `γφ ≥ 0`; a positive, trace-preserving, non-`2`-positive family with
  `Γ_x + Γ_y < Γ_z` shows that complete positivity cannot be weakened to positivity.
  Not formalized here: the sufficiency direction of the GKS theorem for a general positive
  semidefinite `K` (it is proved for the phase-covariant family), and the full
  Fujiwara-Algoet / Ruskai-Szarek-Werner characterization beyond the three rate inequalities.
* `W21Q0080`: abstract Ehrenfest theorem on any complex inner product space from the
  commutators `[H, X] = -(I ħ / m) P`, `[H, P] = -(I ħ) F`, which are derived from the canonical
  relation; concrete Ehrenfest theorem for wave functions on the line (integration by parts and
  differentiation under the integral sign, regularity hypotheses bundled in `TameSolution`,
  satisfied by the normalized stationary Gaussian state of the oscillator); Newton's equation
  for `⟨x⟩`; exact closure for quadratic potentials; the bound `|⟨F⟩ - F (⟨x⟩)| ≤ (M / 2) Var (x)` for every
  probability density on the line and its analogue for every probability measure on any real
  Banach space. The concrete wave-function form is one-dimensional; the abstract form and the
  averaging bound are dimension-free.
-/

namespace W21Q0078

section

open Matrix Kronecker ComplexOrder

variable {A B : Type*}

/-- Partial trace over the first factor: `(ptraceA X) b b' = ∑ a, X (a, b) (a, b')`. -/
noncomputable def ptraceA [Fintype A] (X : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  Matrix.of fun b b' => ∑ a, X (a, b) (a, b')

/-- Partial trace over the second factor: `(ptraceB X) a a' = ∑ b, X (a, b) (a', b)`. -/
noncomputable def ptraceB [Fintype B] (X : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  Matrix.of fun a a' => ∑ b, X (a, b) (a', b)

theorem ptraceA_apply [Fintype A] (X : Matrix (A × B) (A × B) ℂ) (b b' : B) :
    ptraceA X b b' = ∑ a, X (a, b) (a, b') := rfl

theorem ptraceB_apply [Fintype B] (X : Matrix (A × B) (A × B) ℂ) (a a' : A) :
    ptraceB X a a' = ∑ b, X (a, b) (a', b) := rfl

theorem ptraceA_add [Fintype A] (X Y : Matrix (A × B) (A × B) ℂ) :
    ptraceA (X + Y) = ptraceA X + ptraceA Y := by
  ext b b'; simp [ptraceA, Finset.sum_add_distrib]

theorem ptraceA_sum [Fintype A] {κ : Type*} [Fintype κ] (X : κ → Matrix (A × B) (A × B) ℂ) :
    ptraceA (∑ k, X k) = ∑ k, ptraceA (X k) := by
  ext b b'; simp only [ptraceA, Matrix.of_apply, Matrix.sum_apply]; rw [Finset.sum_comm]

theorem ptraceB_sum [Fintype B] {κ : Type*} [Fintype κ] (X : κ → Matrix (A × B) (A × B) ℂ) :
    ptraceB (∑ k, X k) = ∑ k, ptraceB (X k) := by
  ext a a'; simp only [ptraceB, Matrix.of_apply, Matrix.sum_apply]; rw [Finset.sum_comm]

/-- The partial trace keeps the total trace. -/
theorem trace_ptraceA [Fintype A] [Fintype B] (X : Matrix (A × B) (A × B) ℂ) : (ptraceA X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, ptraceA, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem trace_ptraceB [Fintype A] [Fintype B] (X : Matrix (A × B) (A × B) ℂ) : (ptraceB X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, ptraceB, Matrix.of_apply, Fintype.sum_prod_type]

/-- Bob-local expectation: `trace ((1 ⊗ N) X) = trace (N (ptraceA X))`. -/
theorem trace_one_kron_mul [Fintype A] [Fintype B] [DecidableEq A] (N : Matrix B B ℂ)
    (X : Matrix (A × B) (A × B) ℂ) :
    (((1 : Matrix A A ℂ) ⊗ₖ N) * X).trace = (N * ptraceA X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ptraceA, Matrix.of_apply, Finset.mul_sum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

/-- Alice-local expectation: `trace ((M ⊗ 1) X) = trace (M (ptraceB X))`. -/
theorem trace_kron_one_mul [Fintype A] [Fintype B] [DecidableEq B] (M : Matrix A A ℂ)
    (X : Matrix (A × B) (A × B) ℂ) :
    ((M ⊗ₖ (1 : Matrix B B ℂ)) * X).trace = (M * ptraceB X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ptraceB, Matrix.of_apply, Finset.mul_sum]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

theorem sum_kronecker_left {ι : Type*} [Fintype ι] (M : ι → Matrix A A ℂ) (N : Matrix B B ℂ) :
    ∑ i, (M i ⊗ₖ N) = (∑ i, M i) ⊗ₖ N := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

theorem sum_kronecker_right {ι : Type*} [Fintype ι] (M : Matrix A A ℂ) (N : ι → Matrix B B ℂ) :
    ∑ i, (M ⊗ₖ N i) = M ⊗ₖ (∑ i, N i) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

/-- **No-signalling for every local measurement (A to B).** For every matrix `ρ` on
`A × B` (in particular every density operator), every finite family `M : ι → Matrix A A ℂ`
with `∑ i, M i = 1` (in particular every POVM of Alice; positivity of the `M i` is not
needed), and every matrix `N` on `B`: `∑ i, trace ((M i ⊗ N) ρ) = trace (N (ptraceA ρ))`. -/
theorem no_signalling_povm_A [Fintype A] [Fintype B] [DecidableEq A] {ι : Type*} [Fintype ι] (ρ : Matrix (A × B) (A × B) ℂ)
    (M : ι → Matrix A A ℂ) (hM : ∑ i, M i = 1) (N : Matrix B B ℂ) :
    ∑ i, ((M i ⊗ₖ N) * ρ).trace = (N * ptraceA ρ).trace := by
  rw [← trace_one_kron_mul, ← hM, ← sum_kronecker_left, Finset.sum_mul, Matrix.trace_sum]

/-- Bob's outcome statistics do not depend on which resolution of the identity Alice uses:
for any two families `M, M'` with `∑ M = 1` and `∑ M' = 1`, the summed joint values agree. -/
theorem no_signalling_povm_choice_independent [Fintype A] [Fintype B] [DecidableEq A] {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (ρ : Matrix (A × B) (A × B) ℂ) (M : ι → Matrix A A ℂ) (hM : ∑ i, M i = 1)
    (M' : ι' → Matrix A A ℂ) (hM' : ∑ i, M' i = 1) (N : Matrix B B ℂ) :
    ∑ i, ((M i ⊗ₖ N) * ρ).trace = ∑ i, ((M' i ⊗ₖ N) * ρ).trace := by
  rw [no_signalling_povm_A ρ M hM, no_signalling_povm_A ρ M' hM']

/-- **No-signalling for every local measurement (B to A).** -/
theorem no_signalling_povm_B [Fintype A] [Fintype B] [DecidableEq B] {ι : Type*} [Fintype ι] (ρ : Matrix (A × B) (A × B) ℂ)
    (M : Matrix A A ℂ) (N : ι → Matrix B B ℂ) (hN : ∑ i, N i = 1) :
    ∑ i, ((M ⊗ₖ N i) * ρ).trace = (M * ptraceB ρ).trace := by
  rw [← trace_kron_one_mul, ← hN, ← sum_kronecker_right, Finset.sum_mul, Matrix.trace_sum]

/-- Moving an Alice-local factor around inside the partial trace over Alice. -/
theorem ptraceA_kron_one_mul_comm [Fintype A] [Fintype B] [DecidableEq B] (X : Matrix A A ℂ) (Z : Matrix (A × B) (A × B) ℂ) :
    ptraceA ((X ⊗ₖ (1 : Matrix B B ℂ)) * Z) = ptraceA (Z * (X ⊗ₖ (1 : Matrix B B ℂ))) := by
  ext b b'
  simp only [ptraceA, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

/-- Moving a Bob-local factor around inside the partial trace over Bob. -/
theorem ptraceB_one_kron_mul_comm [Fintype A] [Fintype B] [DecidableEq A] (Y : Matrix B B ℂ) (Z : Matrix (A × B) (A × B) ℂ) :
    ptraceB (((1 : Matrix A A ℂ) ⊗ₖ Y) * Z) = ptraceB (Z * ((1 : Matrix A A ℂ) ⊗ₖ Y)) := by
  ext a a'
  simp only [ptraceB, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => mul_comm _ _

/-- Alice's local operation with Kraus operators `K k`: `∑ k (K k ⊗ 1) ρ (K k ⊗ 1)ᴴ`. -/
noncomputable def localA [Fintype A] [Fintype B] [DecidableEq B] {κ : Type*} [Fintype κ] (K : κ → Matrix A A ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  ∑ k, (K k ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (K k ⊗ₖ (1 : Matrix B B ℂ))ᴴ

/-- Bob's local operation with Kraus operators `L k`: `∑ k (1 ⊗ L k) ρ (1 ⊗ L k)ᴴ`. -/
noncomputable def localB [Fintype A] [Fintype B] [DecidableEq A] {κ : Type*} [Fintype κ] (L : κ → Matrix B B ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  ∑ k, ((1 : Matrix A A ℂ) ⊗ₖ L k) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ L k)ᴴ

/-- **No-signalling for every local channel of Alice.** If `∑ k, (K k)ᴴ * K k = 1` (a
trace-preserving Kraus family on `A`, i.e. a CPTP channel), then Bob's reduced matrix is
unchanged: `ptraceA (localA K ρ) = ptraceA ρ`, for every matrix `ρ` on `A × B`. -/
theorem no_signalling_channel_A [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {κ : Type*} [Fintype κ] (K : κ → Matrix A A ℂ)
    (hK : ∑ k, (K k)ᴴ * K k = 1) (ρ : Matrix (A × B) (A × B) ℂ) :
    ptraceA (localA K ρ) = ptraceA ρ := by
  unfold localA
  rw [ptraceA_sum]
  have step : ∀ k, ptraceA ((K k ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (K k ⊗ₖ (1 : Matrix B B ℂ))ᴴ)
      = ptraceA (ρ * (((K k)ᴴ * K k) ⊗ₖ (1 : Matrix B B ℂ))) := by
    intro k
    rw [Matrix.mul_assoc, ptraceA_kron_one_mul_comm, Matrix.mul_assoc,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  simp_rw [step]
  rw [← ptraceA_sum, ← Finset.mul_sum, sum_kronecker_left, hK, Matrix.one_kronecker_one,
    Matrix.mul_one]

/-- **No-signalling for every local channel of Bob** (symmetric direction B to A). -/
theorem no_signalling_channel_B [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {κ : Type*} [Fintype κ] (L : κ → Matrix B B ℂ)
    (hL : ∑ k, (L k)ᴴ * L k = 1) (ρ : Matrix (A × B) (A × B) ℂ) :
    ptraceB (localB L ρ) = ptraceB ρ := by
  unfold localB
  rw [ptraceB_sum]
  have step : ∀ k, ptraceB (((1 : Matrix A A ℂ) ⊗ₖ L k) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ L k)ᴴ)
      = ptraceB (ρ * ((1 : Matrix A A ℂ) ⊗ₖ ((L k)ᴴ * L k))) := by
    intro k
    rw [Matrix.mul_assoc, ptraceB_one_kron_mul_comm, Matrix.mul_assoc,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  simp_rw [step]
  rw [← ptraceB_sum, ← Finset.mul_sum, sum_kronecker_right, hL, Matrix.one_kronecker_one,
    Matrix.mul_one]

/-- **No-signalling for every local instrument of Alice.** Alice's instrument has outcomes
`i : ι` and Kraus operators `K i k`, with `∑ i, ∑ k, (K i k)ᴴ * K i k = 1`. For every matrix
`ρ` on `A × B` and every matrix `N` on `B`, the joint values
`P i = trace ((1 ⊗ N) (localA (K i) ρ))` summed over Alice's outcomes equal
`trace (N (ptraceA ρ))`, whatever instrument Alice uses. -/
theorem no_signalling_instrument_A [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : ι → κ → Matrix A A ℂ) (hK : ∑ i, ∑ k, (K i k)ᴴ * K i k = 1)
    (ρ : Matrix (A × B) (A × B) ℂ) (N : Matrix B B ℂ) :
    ∑ i, (((1 : Matrix A A ℂ) ⊗ₖ N) * localA (K i) ρ).trace = (N * ptraceA ρ).trace := by
  have hK' : ∑ p : ι × κ, (K p.1 p.2)ᴴ * K p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type]; exact hK
  have h := no_signalling_channel_A (fun p : ι × κ => K p.1 p.2) hK' ρ
  simp_rw [trace_one_kron_mul]
  rw [← Matrix.trace_sum, ← Finset.mul_sum, ← ptraceA_sum]
  congr 2
  rw [← h]
  unfold localA
  rw [Fintype.sum_prod_type]

/-! ### The singlet: correlation with zero signalling -/

/-- The singlet vector `(|01⟩ - |10⟩)/√2` on `Fin 2 × Fin 2`. -/
noncomputable def singletVec : Fin 2 × Fin 2 → ℂ := fun p =>
  if p = (0, 1) then (1 / Real.sqrt 2 : ℝ) else if p = (1, 0) then (-(1 / Real.sqrt 2) : ℝ) else 0

/-- The singlet density matrix `|ψ⟩⟨ψ|`. -/
noncomputable def singlet : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec singletVec (star singletVec)

/-- Projector onto the computational basis vector `i` of a qubit. -/
def proj (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun a => if a = i then 1 else 0

/-- Joint outcome value `P(a, b) = trace ((proj a ⊗ proj b) ρ)`. -/
noncomputable def jointZ (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a b : Fin 2) : ℂ :=
  ((proj a ⊗ₖ proj b) * ρ).trace

theorem sum_proj : ∑ i, proj i = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [proj, Matrix.sum_apply]

theorem singlet_density : singlet.PosSemidef ∧ singlet.trace = 1 := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [singlet, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, singletVec, Pi.star_apply]
  simp
  have : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by exact_mod_cast h2
  have h3 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← sq, this]; norm_num
  rw [h3]; norm_num

theorem singletVec_00 : singletVec (0, 0) = 0 := by simp [singletVec]
theorem singletVec_11 : singletVec (1, 1) = 0 := by simp [singletVec]
theorem singletVec_01 : singletVec (0, 1) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by simp [singletVec]
theorem singletVec_10 : singletVec (1, 0) = ((-(1 / Real.sqrt 2) : ℝ) : ℂ) := by simp [singletVec]

theorem half_sq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]

/-- The singlet is entangled: its vector is not a product `u ⊗ v`. -/
theorem singlet_not_product :
    ¬ ∃ u v : Fin 2 → ℂ, ∀ a b, singletVec (a, b) = u a * v b := by
  rintro ⟨u, v, h⟩
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  rw [singletVec_00] at h00
  rw [singletVec_01] at h01
  rw [singletVec_10] at h10
  have hs : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hu0 : u 0 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h01; exact hs (by exact_mod_cast h01)
  have hv0 : v 0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h10; exact hs (by
      have : ((-(1 / Real.sqrt 2) : ℝ) : ℂ) = 0 := h10
      have : (-(1 / Real.sqrt 2) : ℝ) = 0 := by exact_mod_cast this
      linarith)
  exact mul_ne_zero hu0 hv0 h00.symm

/-- Joint value for product-diagonal observables on a pure state. -/
theorem trace_diag_kron_pure (d e : Fin 2 → ℂ) (ψ : Fin 2 × Fin 2 → ℂ) :
    ((Matrix.diagonal d ⊗ₖ Matrix.diagonal e) * Matrix.vecMulVec ψ (star ψ)).trace =
      ∑ a, ∑ b, d a * e b * (ψ (a, b) * star (ψ (a, b))) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Fintype.sum_prod_type, Matrix.vecMulVec_apply, Pi.star_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Singlet joint values in the computational basis: `P(0,0) = P(1,1) = 0`,
`P(0,1) = P(1,0) = 1/2`. -/
theorem singlet_jointZ :
    jointZ singlet 0 0 = 0 ∧ jointZ singlet 1 1 = 0 ∧
      jointZ singlet 0 1 = 1 / 2 ∧ jointZ singlet 1 0 = 1 / 2 := by
  have hc : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [jointZ, singlet, proj, trace_diag_kron_pure, Fin.sum_univ_two, singletVec_00,
    singletVec_11, singletVec_01, singletVec_10, Complex.star_def, Complex.conj_ofReal]
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simp [hc]
  · simp only [Complex.ofReal_neg, neg_mul_neg]; simp [hc]

/-- Bob's reduced matrix of the singlet is `(1/2) • 1`. -/
theorem ptraceA_singlet : ptraceA singlet = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hc : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext b b'
  fin_cases b <;> fin_cases b' <;>
    simp [ptraceA, singlet, Matrix.vecMulVec_apply, Fin.sum_univ_two, singletVec_00,
      singletVec_11, singletVec_01, singletVec_10, Complex.conj_ofReal, hc]

/-- **Correlation without signalling for the singlet.** The computational-basis outcomes
are correlated (`P(0,0) = 0` while both marginals are `1/2`), and yet for every family `M`
of Alice with `∑ M = 1` and every matrix `N` of Bob, Bob's summed value is `trace N / 2`,
the same for every choice of Alice. -/
theorem singlet_correlated_but_no_signalling :
    jointZ singlet 0 0 ≠ (∑ b, jointZ singlet 0 b) * (∑ a, jointZ singlet a 0) ∧
    (∑ b, jointZ singlet 0 b) = 1 / 2 ∧ (∑ a, jointZ singlet a 0) = 1 / 2 ∧
    ∀ {ι : Type} [Fintype ι] (M : ι → Matrix (Fin 2) (Fin 2) ℂ), ∑ i, M i = 1 →
      ∀ N : Matrix (Fin 2) (Fin 2) ℂ,
        ∑ i, ((M i ⊗ₖ N) * singlet).trace = N.trace / 2 := by
  obtain ⟨h00, h11, h01, h10⟩ := singlet_jointZ
  have hA : (∑ b, jointZ singlet 0 b) = 1 / 2 := by rw [Fin.sum_univ_two, h00, h01]; ring
  have hB : (∑ a, jointZ singlet a 0) = 1 / 2 := by rw [Fin.sum_univ_two, h00, h10]; ring
  refine ⟨?_, hA, hB, ?_⟩
  · rw [h00, hA, hB]; norm_num
  · intro ι _ M hM N
    rw [no_signalling_povm_A singlet M hM N, ptraceA_singlet, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul]
    ring

end

section

open Matrix Kronecker ComplexOrder

/-- **Q-0078 flagship: local measurements and local operations on one part cannot change the
outcome statistics of the other part.** For arbitrary finite index types (finite-dimensional
spaces `ℂ^A`, `ℂ^B`) and every matrix `ρ` on `A × B` (in particular every density operator,
entangled or not):
1. for every family `M` of Alice with `∑ i, M i = 1` (every POVM; positivity is not needed)
   and every matrix `N` of Bob, `∑ i, trace ((M i ⊗ N) ρ) = trace (N (ptraceA ρ))`, a value that
   does not depend on `M`;
2. the same from Bob to Alice: `∑ i, trace ((M ⊗ N i) ρ) = trace (M (ptraceB ρ))`;
3. every Kraus family `K` on `A` with `∑ k, (K k)ᴴ * K k = 1` (every CPTP channel of Alice)
   leaves Bob's reduced matrix unchanged, and every such family `L` on `B` leaves Alice's;
4. for every instrument of Alice (Kraus operators `K i k` with `∑ i, ∑ k, (K i k)ᴴ K i k = 1`)
   the joint values `trace ((1 ⊗ N) (localA (K i) ρ))` summed over Alice's outcomes `i` equal
   `trace (N (ptraceA ρ))`;
5. the singlet is a density operator whose vector is not a product, whose
   computational-basis outcomes are correlated (`P(0,0) = 0` while both marginals are `1/2`),
   and for which Bob's summed value is `trace N / 2` for every family `M` of Alice with
   `∑ M = 1`. -/
theorem Q0078_no_signalling_through_entanglement_complete :
    (∀ (A B ι : Type) [Fintype A] [Fintype B] [DecidableEq A] [Fintype ι]
        (ρ : Matrix (A × B) (A × B) ℂ) (M : ι → Matrix A A ℂ), ∑ i, M i = 1 →
        ∀ N : Matrix B B ℂ, ∑ i, ((M i ⊗ₖ N) * ρ).trace = (N * ptraceA ρ).trace) ∧
    (∀ (A B ι : Type) [Fintype A] [Fintype B] [DecidableEq B] [Fintype ι]
        (ρ : Matrix (A × B) (A × B) ℂ) (M : Matrix A A ℂ) (N : ι → Matrix B B ℂ),
        ∑ i, N i = 1 → ∑ i, ((M ⊗ₖ N i) * ρ).trace = (M * ptraceB ρ).trace) ∧
    (∀ (A B κ : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype κ]
        (K : κ → Matrix A A ℂ), ∑ k, (K k)ᴴ * K k = 1 →
        ∀ ρ : Matrix (A × B) (A × B) ℂ, ptraceA (localA K ρ) = ptraceA ρ) ∧
    (∀ (A B κ : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype κ]
        (L : κ → Matrix B B ℂ), ∑ k, (L k)ᴴ * L k = 1 →
        ∀ ρ : Matrix (A × B) (A × B) ℂ, ptraceB (localB L ρ) = ptraceB ρ) ∧
    (∀ (A B ι κ : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype ι]
        [Fintype κ] (K : ι → κ → Matrix A A ℂ), ∑ i, ∑ k, (K i k)ᴴ * K i k = 1 →
        ∀ (ρ : Matrix (A × B) (A × B) ℂ) (N : Matrix B B ℂ),
        ∑ i, (((1 : Matrix A A ℂ) ⊗ₖ N) * localA (K i) ρ).trace = (N * ptraceA ρ).trace) ∧
    (singlet.PosSemidef ∧ singlet.trace = 1 ∧
      ¬ (∃ u v : Fin 2 → ℂ, ∀ a b, singletVec (a, b) = u a * v b) ∧
      jointZ singlet 0 0 = 0 ∧
      jointZ singlet 0 0 ≠ (∑ b, jointZ singlet 0 b) * (∑ a, jointZ singlet a 0) ∧
      (∑ b, jointZ singlet 0 b) = 1 / 2 ∧ (∑ a, jointZ singlet a 0) = 1 / 2 ∧
      ∀ {ι : Type} [Fintype ι] (M : ι → Matrix (Fin 2) (Fin 2) ℂ), ∑ i, M i = 1 →
        ∀ N : Matrix (Fin 2) (Fin 2) ℂ, ∑ i, ((M i ⊗ₖ N) * singlet).trace = N.trace / 2) :=
  ⟨fun _ _ _ _ _ _ _ ρ M hM N => no_signalling_povm_A ρ M hM N,
    fun _ _ _ _ _ _ _ ρ M N hN => no_signalling_povm_B ρ M N hN,
    fun _ _ _ _ _ _ _ _ K hK ρ => no_signalling_channel_A K hK ρ,
    fun _ _ _ _ _ _ _ _ L hL ρ => no_signalling_channel_B L hL ρ,
    fun _ _ _ _ _ _ _ _ _ _ K hK ρ N => no_signalling_instrument_A K hK ρ N,
    singlet_density.1, singlet_density.2, singlet_not_product, singlet_jointZ.1,
    singlet_correlated_but_no_signalling⟩

end

end W21Q0078

namespace W21Q0095

section

open Matrix Kronecker
open scoped ComplexOrder MatrixOrder InnerProductSpace

variable {S E : Type*}

/-! ### Matrix layer: system `S`, environment `E`, both finite -/

/-- Partial trace over the environment: `(ptraceE X) i j = ∑ e, X (i, e) (j, e)`. -/
noncomputable def ptraceE [Fintype E] (X : Matrix (S × E) (S × E) ℂ) : Matrix S S ℂ :=
  Matrix.of fun i j => ∑ e, X (i, e) (j, e)

/-- The pointer-basis controlled interaction `U = ∑ i, |i⟩⟨i| ⊗ V i`:
`U (i, e) (j, f) = if i = j then V i e f else 0`. -/
def ctrl [DecidableEq S] (V : S → Matrix E E ℂ) : Matrix (S × E) (S × E) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then V p.1 p.2 q.2 else 0

/-- Product vector `(u ⊗ v) (i, e) = u i * v e`. -/
def tensorVec (u : S → ℂ) (v : E → ℂ) : S × E → ℂ := fun p => u p.1 * v p.2

theorem ctrl_conjTranspose_apply [DecidableEq S] (V : S → Matrix E E ℂ) (p q : S × E) :
    (ctrl V)ᴴ p q = if q.1 = p.1 then star (V q.1 q.2 p.2) else 0 := by
  simp only [Matrix.conjTranspose_apply, ctrl, Matrix.of_apply]
  split_ifs <;> simp

theorem ctrl_mul_kron_apply [Fintype S] [Fintype E] [DecidableEq S] (V : S → Matrix E E ℂ)
    (ρS : Matrix S S ℂ) (ρE : Matrix E E ℂ) (i k : S) (e g : E) :
    (ctrl V * (ρS ⊗ₖ ρE)) (i, e) (k, g) = ρS i k * (V i * ρE) e g := by
  simp only [Matrix.mul_apply, ctrl, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by ring

/-- Entry formula for the interacted joint state. -/
theorem ctrl_conj_apply [Fintype S] [Fintype E] [DecidableEq S] (V : S → Matrix E E ℂ)
    (ρS : Matrix S S ℂ) (ρE : Matrix E E ℂ) (i j : S) (e f : E) :
    (ctrl V * (ρS ⊗ₖ ρE) * (ctrl V)ᴴ) (i, e) (j, f) = ρS i j * (V i * ρE * (V j)ᴴ) e f := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ctrl_mul_kron_apply, ctrl_conjTranspose_apply, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [Matrix.conjTranspose_apply]; ring

/-- **Exact system-environment coherence formula (mixed environment).** For every system
matrix `ρS`, every environment matrix `ρE` and every family `V : S → Matrix E E ℂ`, the
reduced system matrix after the pointer-basis interaction `U = ctrl V` is
`(ptraceE (U (ρS ⊗ ρE) Uᴴ)) i j = ρS i j * trace ((V j)ᴴ * V i * ρE)`. -/
theorem reduced_after_interaction [Fintype S] [Fintype E] [DecidableEq S]
    (V : S → Matrix E E ℂ) (ρS : Matrix S S ℂ) (ρE : Matrix E E ℂ) (i j : S) :
    ptraceE (ctrl V * (ρS ⊗ₖ ρE) * (ctrl V)ᴴ) i j = ρS i j * ((V j)ᴴ * V i * ρE).trace := by
  simp only [ptraceE, Matrix.of_apply, ctrl_conj_apply]
  rw [← Finset.mul_sum]
  congr 1
  have : ((V j)ᴴ * V i * ρE).trace = (V i * ρE * (V j)ᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [this]; rfl

/-- Trace against a pure state: `trace (W * |e⟩⟨e|) = ⟨e | W e⟩`. -/
theorem trace_mul_pure [Fintype E] (W : Matrix E E ℂ) (e : E → ℂ) :
    (W * Matrix.vecMulVec e (star e)).trace = star e ⬝ᵥ (W *ᵥ e) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Adjoint moves across the overlap: `⟨x | Aᴴ y⟩ = ⟨A x | y⟩`. -/
theorem star_dot_conjTranspose_mulVec [Fintype E] (A : Matrix E E ℂ) (x y : E → ℂ) :
    star x ⬝ᵥ (Aᴴ *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec]

/-- **Pure environment.** With `ρE = |e₀⟩⟨e₀|` and `Eᵢ = V i e₀`, the coherence factor is the
overlap `⟨E_j | E_i⟩ = star (V j e₀) ⬝ᵥ (V i e₀)`. -/
theorem reduced_after_interaction_pure [Fintype S] [Fintype E] [DecidableEq S]
    (V : S → Matrix E E ℂ) (ρS : Matrix S S ℂ) (e₀ : E → ℂ) (i j : S) :
    ptraceE (ctrl V * (ρS ⊗ₖ Matrix.vecMulVec e₀ (star e₀)) * (ctrl V)ᴴ) i j =
      ρS i j * (star (V j *ᵥ e₀) ⬝ᵥ (V i *ᵥ e₀)) := by
  rw [reduced_after_interaction, trace_mul_pure, ← Matrix.mulVec_mulVec,
    star_dot_conjTranspose_mulVec]

/-- The interaction acts as `|i⟩ ⊗ |e⟩ ↦ |i⟩ ⊗ V i |e⟩`. -/
theorem ctrl_mulVec_basis [Fintype S] [Fintype E] [DecidableEq S] (V : S → Matrix E E ℂ)
    (i : S) (e₀ : E → ℂ) :
    ctrl V *ᵥ tensorVec (Pi.single i 1) e₀ = tensorVec (Pi.single i 1) (V i *ᵥ e₀) := by
  funext ⟨k, e⟩
  simp only [Matrix.mulVec, dotProduct, ctrl, Matrix.of_apply, tensorVec, Fintype.sum_prod_type,
    ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

/-- If every `V i` is unitary (`(V i)ᴴ * V i = 1`), the interaction `ctrl V` is unitary. -/
theorem ctrl_unitary [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]
    (V : S → Matrix E E ℂ) (hV : ∀ i, (V i)ᴴ * V i = 1) : (ctrl V)ᴴ * ctrl V = 1 := by
  ext ⟨i, e⟩ ⟨j, f⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ctrl_conjTranspose_apply]
  simp only [ctrl, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  have := congrFun (congrFun (hV i) e) f
  rw [Matrix.mul_apply] at this
  simp only [Matrix.conjTranspose_apply] at this
  rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases hef : e = f
    · subst hef; simp
    · simp [hef]
  · simp [hij]

/-- An isometry keeps overlaps: `(V)ᴴ * V = 1` gives `⟨V x | V y⟩ = ⟨x | y⟩`. -/
theorem isometry_dot [Fintype E] [DecidableEq E] {V : Matrix E E ℂ} (hV : Vᴴ * V = 1) (x y : E → ℂ) :
    star (V *ᵥ x) ⬝ᵥ (V *ᵥ y) = star x ⬝ᵥ y := by
  rw [← star_dot_conjTranspose_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]

/-- Populations are unchanged: if `(V i)ᴴ * V i = 1` and `trace ρE = 1`, the diagonal entry
of the reduced matrix is `ρS i i`. -/
theorem population_invariant [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]
    (V : S → Matrix E E ℂ) (hV : ∀ i, (V i)ᴴ * V i = 1) (ρS : Matrix S S ℂ)
    (ρE : Matrix E E ℂ) (hρE : ρE.trace = 1) (i : S) :
    ptraceE (ctrl V * (ρS ⊗ₖ ρE) * (ctrl V)ᴴ) i i = ρS i i := by
  rw [reduced_after_interaction, hV, Matrix.one_mul, hρE, mul_one]

/-- Cauchy-Schwarz for the overlap of finite vectors, through `EuclideanSpace`. -/
theorem norm_star_dot_le [Fintype E] (u v : E → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have h : star u ⬝ᵥ v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℂ := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h]
  exact norm_inner_le_norm _ _

theorem norm_toLp_sq [Fintype E] (u : E → ℂ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = (star u ⬝ᵥ u).re := by
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl

/-- **Coherence factor bound for a mixed environment.** If `ρE` is positive semidefinite with
`trace ρE = 1` and `V i`, `V j` are isometries, then `‖trace ((V j)ᴴ * V i * ρE)‖ ≤ 1`. -/
theorem norm_coherence_factor_le_one [Fintype E] [DecidableEq E] {Vi Vj : Matrix E E ℂ}
    (hVi : Viᴴ * Vi = 1) (hVj : Vjᴴ * Vj = 1) {ρE : Matrix E E ℂ} (hρ : ρE.PosSemidef)
    (htr : ρE.trace = 1) : ‖(Vjᴴ * Vi * ρE).trace‖ ≤ 1 := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [Matrix.star_eq_conjTranspose] at htr ⊢
  set x : E → E → ℂ := fun k a => star (B k a) with hx
  have hrow : ∀ k, (B * (Vjᴴ * Vi) * Bᴴ) k k = star (Vj *ᵥ x k) ⬝ᵥ (Vi *ᵥ x k) := by
    intro k
    rw [← star_dot_conjTranspose_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, hx,
      Pi.star_apply, star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have htr' : (Vjᴴ * Vi * (Bᴴ * B)).trace = ∑ k, (B * (Vjᴴ * Vi) * Bᴴ) k k := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]; rfl
  have hnorm : ∀ k, ‖star (Vj *ᵥ x k) ⬝ᵥ (Vi *ᵥ x k)‖ ≤ (star (x k) ⬝ᵥ x k).re := by
    intro k
    have h1 := norm_star_dot_le (Vj *ᵥ x k) (Vi *ᵥ x k)
    have hj : ‖WithLp.toLp 2 (Vj *ᵥ x k)‖ ^ 2 = (star (x k) ⬝ᵥ x k).re := by
      rw [norm_toLp_sq, isometry_dot hVj]
    have hi : ‖WithLp.toLp 2 (Vi *ᵥ x k)‖ ^ 2 = (star (x k) ⬝ᵥ x k).re := by
      rw [norm_toLp_sq, isometry_dot hVi]
    have hjn := norm_nonneg (WithLp.toLp 2 (Vj *ᵥ x k))
    have hin := norm_nonneg (WithLp.toLp 2 (Vi *ᵥ x k))
    have : ‖WithLp.toLp 2 (Vj *ᵥ x k)‖ = ‖WithLp.toLp 2 (Vi *ᵥ x k)‖ := by
      have := hj.trans hi.symm
      exact (pow_left_inj₀ hjn hin two_ne_zero).1 this
    calc _ ≤ _ := h1
      _ = ‖WithLp.toLp 2 (Vi *ᵥ x k)‖ ^ 2 := by rw [this, sq]
      _ = _ := hi
  have htrace : ∑ k, (star (x k) ⬝ᵥ x k).re = 1 := by
    have : (Bᴴ * B).trace = ∑ k, star (x k) ⬝ᵥ x k := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        dotProduct, hx, Pi.star_apply, star_star]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [← Complex.re_sum, ← this, htr, Complex.one_re]
  rw [htr']
  calc _ ≤ ∑ k, ‖(B * (Vjᴴ * Vi) * Bᴴ) k k‖ := norm_sum_le _ _
    _ ≤ ∑ k, (star (x k) ⬝ᵥ x k).re := Finset.sum_le_sum fun k _ => by rw [hrow]; exact hnorm k
    _ = 1 := htrace

/-- **Visibility never increases.** If every `V i` satisfies `(V i)ᴴ * V i = 1` and `ρE` is
positive semidefinite with `trace ρE = 1`, then the reduced matrix
`ρS' = ptraceE (ctrl V * (ρS ⊗ ρE) * (ctrl V)ᴴ)` satisfies `‖ρS' i j‖ ≤ ‖ρS i j‖`. -/
theorem visibility_le [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]
    (V : S → Matrix E E ℂ) (hV : ∀ i, (V i)ᴴ * V i = 1) (ρS : Matrix S S ℂ)
    {ρE : Matrix E E ℂ} (hρ : ρE.PosSemidef) (htr : ρE.trace = 1) (i j : S) :
    ‖ptraceE (ctrl V * (ρS ⊗ₖ ρE) * (ctrl V)ᴴ) i j‖ ≤ ‖ρS i j‖ := by
  rw [reduced_after_interaction, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (norm_coherence_factor_le_one (hV i) (hV j) hρ htr)

/-! ### Abstract layer: any complex inner product space for the environment -/

/-- Reduced system matrix of a joint pure state written as amplitude vectors `Ψ i` in the
environment space `H` (the state `∑ i |i⟩ ⊗ Ψ i`): `(redS Ψ) i j = ⟪Ψ j, Ψ i⟫`. -/
def redS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Ψ : S → H) :
    Matrix S S ℂ :=
  Matrix.of fun i j => ⟪Ψ j, Ψ i⟫_ℂ

/-- **Exact coherence formula, any environment space.** Let `E₀` be a unit vector and `Ei` any
family of environment vectors in a complex inner product space. The joint state
`∑ i c i |i⟩ ⊗ E₀` has reduced matrix entries `c i * conj (c j)`, and the joint state
`∑ i c i |i⟩ ⊗ Ei i` (record `Ei i` written for pointer state `i`) has reduced matrix entries
`redS (c • E₀) i j * ⟪Ei j, Ei i⟫`. -/
theorem redS_after_interaction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : S → ℂ) (E₀ : H) (hE₀ : ‖E₀‖ = 1) (Ei : S → H) (i j : S) :
    redS (fun k => c k • E₀) i j = c i * star (c j) ∧
    redS (fun k => c k • Ei k) i j = redS (fun k => c k • E₀) i j * ⟪Ei j, Ei i⟫_ℂ := by
  have h0 : ⟪E₀, E₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hE₀]; simp
  have hA : redS (fun k => c k • E₀) i j = c i * star (c j) := by
    simp only [redS, Matrix.of_apply, inner_smul_left, inner_smul_right, h0]
    simp [mul_comm]
  refine ⟨hA, ?_⟩
  rw [hA]
  simp only [redS, Matrix.of_apply, inner_smul_left, inner_smul_right]
  simp only [Complex.star_def]
  ring

/-- **Visibility bound and its equality case.** For unit vectors `Ei`, `Ej` in any complex
inner product space: `‖⟪Ej, Ei⟫‖ ≤ 1`, with equality iff `Ei = r • Ej` for some nonzero `r`
(records that do not distinguish the two pointer states). -/
theorem overlap_le_one_and_eq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ei Ej : H} (hi : ‖Ei‖ = 1) (hj : ‖Ej‖ = 1) :
    ‖⟪Ej, Ei⟫_ℂ‖ ≤ 1 ∧ (‖⟪Ej, Ei⟫_ℂ‖ = 1 ↔ ∃ r : ℂ, r ≠ 0 ∧ Ei = r • Ej) := by
  have hi0 : Ei ≠ 0 := by intro h; rw [h, norm_zero] at hi; exact zero_ne_one hi
  have hj0 : Ej ≠ 0 := by intro h; rw [h, norm_zero] at hj; exact zero_ne_one hj
  refine ⟨?_, ?_⟩
  · calc _ ≤ ‖Ej‖ * ‖Ei‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hi, hj, one_mul]
  · have := norm_inner_eq_norm_iff (𝕜 := ℂ) hj0 hi0
    rw [hi, hj, mul_one] at this
    exact this

/-- **Complete destruction.** If the environment records are orthogonal, `⟪Ei j, Ei i⟫ = 0`,
the coherence `redS (c • Ei) i j` vanishes. -/
theorem redS_zero_of_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : S → ℂ) (Ei : S → H) (i j : S) (h : ⟪Ei j, Ei i⟫_ℂ = 0) :
    redS (fun k => c k • Ei k) i j = 0 := by
  simp [redS, h]

/-- Isometric records: `E i = V i E₀` for linear isometries `V i` and a unit `E₀` are unit
vectors, so `overlap_le_one_and_eq_iff` applies. -/
theorem isometric_record_unit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : S → H →ₗᵢ[ℂ] H) (E₀ : H) (hE₀ : ‖E₀‖ = 1) (i : S) : ‖V i E₀‖ = 1 := by
  rw [LinearIsometry.norm_map, hE₀]

/-! ### Repeated independent scattering -/

/-- Entrywise product with an overlap matrix `η`: `(dephase η ρ) i j = ρ i j * η i j`. By
`reduced_after_interaction_pure` this is the action of one scattering event on the reduced
matrix, with `η i j = ⟨E_j | E_i⟩`. -/
def dephase (η ρ : Matrix S S ℂ) : Matrix S S ℂ := Matrix.of fun i j => ρ i j * η i j

theorem dephase_iterate (η ρ : Matrix S S ℂ) (N : ℕ) (i j : S) :
    ((dephase η)^[N] ρ) i j = ρ i j * η i j ^ N := by
  induction N generalizing ρ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [dephase, pow_succ, mul_assoc, mul_comm (η i j)]

/-- Product vector of `N` environment particles: `prodVec x f = ∏ n, x n (f n)`. -/
def prodVec {N : ℕ} (x : Fin N → E → ℂ) : (Fin N → E) → ℂ := fun f => ∏ n, x n (f n)

/-- Tensor product of `N` single-particle matrices. -/
def tensorMat {N : ℕ} (W : Fin N → Matrix E E ℂ) : Matrix (Fin N → E) (Fin N → E) ℂ :=
  Matrix.of fun f g => ∏ n, W n (f n) (g n)

theorem tensorMat_mulVec [Fintype E] [DecidableEq E] {N : ℕ} (W : Fin N → Matrix E E ℂ)
    (x : Fin N → E → ℂ) : tensorMat W *ᵥ prodVec x = prodVec fun n => W n *ᵥ x n := by
  funext f
  simp only [Matrix.mulVec, dotProduct, tensorMat, prodVec, Matrix.of_apply]
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) (fun n e => W n (f n) e * x n e),
    Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.prod_mul_distrib]

theorem prodVec_dot [Fintype E] [DecidableEq E] {N : ℕ} (x y : Fin N → E → ℂ) :
    star (prodVec x) ⬝ᵥ prodVec y = ∏ n, star (x n) ⬝ᵥ y n := by
  simp only [dotProduct, prodVec, Pi.star_apply, star_prod]
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) (fun n e => star (x n e) * y n e),
    Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.prod_mul_distrib]

/-- **N independent scattering events, joint form.** Each of `N` environment particles starts
in `e₀ n` and scatters by `V n i` when the system is in pointer state `i`; the total
interaction is `ctrl (fun i => tensorMat (fun n => V n i))` on the product environment in the
product state `prodVec e₀`. The reduced system matrix is `ρS i j * ∏ n, η n i j` with
single-event overlaps `η n i j = star (V n j e₀ n) ⬝ᵥ (V n i e₀ n)`. -/
theorem reduced_after_N_scatterings [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]
    {N : ℕ} (V : Fin N → S → Matrix E E ℂ) (e₀ : Fin N → E → ℂ) (ρS : Matrix S S ℂ)
    (i j : S) :
    ptraceE (ctrl (fun k => tensorMat fun n => V n k) *
        (ρS ⊗ₖ Matrix.vecMulVec (prodVec e₀) (star (prodVec e₀))) *
        (ctrl (fun k => tensorMat fun n => V n k))ᴴ) i j =
      ρS i j * ∏ n, star (V n j *ᵥ e₀ n) ⬝ᵥ (V n i *ᵥ e₀ n) := by
  rw [reduced_after_interaction_pure, tensorMat_mulVec, tensorMat_mulVec, prodVec_dot]

/-- **Exponential suppression of interference.** For complex numbers `ρij` and `η` with
`‖η‖ < 1`: `‖ρij * η ^ N‖ = ‖ρij‖ * ‖η‖ ^ N`, which tends to `0` as `N → ∞` (apply with
`ρij = ρS i j` and the single-event overlap `η = η i j`). -/
theorem coherence_decay (ρij η : ℂ) (hη : ‖η‖ < 1) :
    (∀ N : ℕ, ‖ρij * η ^ N‖ = ‖ρij‖ * ‖η‖ ^ N) ∧
    Filter.Tendsto (fun N : ℕ => ‖ρij * η ^ N‖) Filter.atTop (nhds 0) := by
  have h1 : ∀ N : ℕ, ‖ρij * η ^ N‖ = ‖ρij‖ * ‖η‖ ^ N := fun N => by rw [norm_mul, norm_pow]
  refine ⟨h1, ?_⟩
  simp_rw [h1]
  have := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg η) hη
  simpa using this.const_mul ‖ρij‖

/-- Diagonal overlaps of isometric records are `1`: if `Wᴴ * W = 1` and `star e₀ ⬝ᵥ e₀ = 1`
then `star (W e₀) ⬝ᵥ (W e₀) = 1`; with `reduced_after_N_scatterings` this keeps every
population fixed. -/
theorem diag_overlap_one [Fintype E] [DecidableEq E] {W : Matrix E E ℂ} (hW : Wᴴ * W = 1) (e₀ : E → ℂ)
    (he : star e₀ ⬝ᵥ e₀ = 1) : star (W *ᵥ e₀) ⬝ᵥ (W *ᵥ e₀) = 1 := by
  rw [isometry_dot hW, he]

end

section

open Matrix Kronecker
open scoped ComplexOrder InnerProductSpace

/-- **Q-0095 flagship: decoherence suppresses interference, quantitatively.** For arbitrary
finite index types `S` (system) and `E` (environment) and the pointer-basis interaction
`ctrl V = ∑ i, |i⟩⟨i| ⊗ V i`:
1. for every system matrix `ρS` and environment matrix `ρE`,
   `(ptraceE (U (ρS ⊗ ρE) Uᴴ)) i j = ρS i j * trace ((V j)ᴴ * V i * ρE)`;
2. for a pure environment `ρE = |e₀⟩⟨e₀|` the factor is the record overlap
   `⟨V j e₀ | V i e₀⟩`;
3. if every `V i` is unitary then `ctrl V` is unitary, and `ctrl V` maps `|i⟩ ⊗ e₀` to
   `|i⟩ ⊗ V i e₀`;
4. if every `V i` is unitary and `ρE` is positive semidefinite with trace `1`, populations are
   unchanged and every coherence satisfies `‖ρS' i j‖ ≤ ‖ρS i j‖`;
5. for an environment in any complex inner product space, with joint pure state
   `∑ i c i |i⟩ ⊗ Ψ i` and reduced matrix `redS Ψ i j = ⟪Ψ j, Ψ i⟫`: starting from
   `Ψ = c • E₀` with `‖E₀‖ = 1` and writing records `Ψ = c • Ei`, the coherence is multiplied
   by `⟪Ei j, Ei i⟫`; for unit records `‖⟪Ej, Ei⟫‖ ≤ 1` with equality iff `Ei = r • Ej`
   (`r ≠ 0`), and orthogonal records destroy the coherence;
6. `N` independent scattering particles (product initial state, product interaction) multiply
   the coherence by the product of the single-particle overlaps; iterating one event `N` times
   multiplies it by `η i j ^ N`, whose norm `‖ρ i j‖ ‖η i j‖ ^ N` tends to `0` when
   `‖η i j‖ < 1`; diagonal overlaps of isometric records from a unit `e₀` equal `1`. -/
theorem Q0095_decoherence_suppresses_interference_complete :
    (∀ (S E : Type) [Fintype S] [Fintype E] [DecidableEq S] (V : S → Matrix E E ℂ)
        (ρS : Matrix S S ℂ) (ρE : Matrix E E ℂ) (i j : S),
        ptraceE (ctrl V * (ρS ⊗ₖ ρE) * (ctrl V)ᴴ) i j = ρS i j * ((V j)ᴴ * V i * ρE).trace) ∧
    (∀ (S E : Type) [Fintype S] [Fintype E] [DecidableEq S] (V : S → Matrix E E ℂ)
        (ρS : Matrix S S ℂ) (e₀ : E → ℂ) (i j : S),
        ptraceE (ctrl V * (ρS ⊗ₖ Matrix.vecMulVec e₀ (star e₀)) * (ctrl V)ᴴ) i j =
          ρS i j * (star (V j *ᵥ e₀) ⬝ᵥ (V i *ᵥ e₀))) ∧
    (∀ (S E : Type) [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]
        (V : S → Matrix E E ℂ), (∀ i, (V i)ᴴ * V i = 1) → (ctrl V)ᴴ * ctrl V = 1) ∧
    (∀ (S E : Type) [Fintype S] [Fintype E] [DecidableEq S] (V : S → Matrix E E ℂ) (i : S)
        (e₀ : E → ℂ),
        ctrl V *ᵥ tensorVec (Pi.single i 1) e₀ = tensorVec (Pi.single i 1) (V i *ᵥ e₀)) ∧
    (∀ (S E : Type) [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]
        (V : S → Matrix E E ℂ), (∀ i, (V i)ᴴ * V i = 1) →
        ∀ (ρS : Matrix S S ℂ) (ρE : Matrix E E ℂ), ρE.PosSemidef → ρE.trace = 1 → ∀ i j,
        ptraceE (ctrl V * (ρS ⊗ₖ ρE) * (ctrl V)ᴴ) i i = ρS i i ∧
        ‖ptraceE (ctrl V * (ρS ⊗ₖ ρE) * (ctrl V)ᴴ) i j‖ ≤ ‖ρS i j‖) ∧
    (∀ (S H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (c : S → ℂ) (E₀ : H),
        ‖E₀‖ = 1 → ∀ (Ei : S → H) (i j : S),
        redS (fun k => c k • E₀) i j = c i * star (c j) ∧
        redS (fun k => c k • Ei k) i j = redS (fun k => c k • E₀) i j * ⟪Ei j, Ei i⟫_ℂ) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Ei Ej : H),
        ‖Ei‖ = 1 → ‖Ej‖ = 1 →
        ‖⟪Ej, Ei⟫_ℂ‖ ≤ 1 ∧ (‖⟪Ej, Ei⟫_ℂ‖ = 1 ↔ ∃ r : ℂ, r ≠ 0 ∧ Ei = r • Ej)) ∧
    (∀ (S H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (c : S → ℂ) (Ei : S → H)
        (i j : S), ⟪Ei j, Ei i⟫_ℂ = 0 → redS (fun k => c k • Ei k) i j = 0) ∧
    (∀ (S E : Type) [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E] (N : ℕ)
        (V : Fin N → S → Matrix E E ℂ) (e₀ : Fin N → E → ℂ) (ρS : Matrix S S ℂ) (i j : S),
        ptraceE (ctrl (fun k => tensorMat fun n => V n k) *
            (ρS ⊗ₖ Matrix.vecMulVec (prodVec e₀) (star (prodVec e₀))) *
            (ctrl (fun k => tensorMat fun n => V n k))ᴴ) i j =
          ρS i j * ∏ n, star (V n j *ᵥ e₀ n) ⬝ᵥ (V n i *ᵥ e₀ n)) ∧
    (∀ (S : Type) (η ρ : Matrix S S ℂ) (N : ℕ) (i j : S),
        ((dephase η)^[N] ρ) i j = ρ i j * η i j ^ N) ∧
    (∀ ρij η : ℂ, ‖η‖ < 1 → (∀ N : ℕ, ‖ρij * η ^ N‖ = ‖ρij‖ * ‖η‖ ^ N) ∧
        Filter.Tendsto (fun N : ℕ => ‖ρij * η ^ N‖) Filter.atTop (nhds 0)) ∧
    (∀ (E : Type) [Fintype E] [DecidableEq E] (W : Matrix E E ℂ), Wᴴ * W = 1 →
        ∀ e₀ : E → ℂ, star e₀ ⬝ᵥ e₀ = 1 → star (W *ᵥ e₀) ⬝ᵥ (W *ᵥ e₀) = 1) :=
  ⟨fun _ _ _ _ _ V ρS ρE i j => reduced_after_interaction V ρS ρE i j,
    fun _ _ _ _ _ V ρS e₀ i j => reduced_after_interaction_pure V ρS e₀ i j,
    fun _ _ _ _ _ _ V hV => ctrl_unitary V hV,
    fun _ _ _ _ _ V i e₀ => ctrl_mulVec_basis V i e₀,
    fun _ _ _ _ _ _ V hV ρS ρE hρ htr i j =>
      ⟨population_invariant V hV ρS ρE htr i, visibility_le V hV ρS hρ htr i j⟩,
    fun _ _ _ _ c E₀ hE₀ Ei i j => redS_after_interaction c E₀ hE₀ Ei i j,
    fun _ _ _ _ _ hi hj => overlap_le_one_and_eq_iff hi hj,
    fun _ _ _ _ c Ei i j h => redS_zero_of_orthogonal c Ei i j h,
    fun _ _ _ _ _ _ _ V e₀ ρS i j => reduced_after_N_scatterings V e₀ ρS i j,
    fun _ η ρ N i j => dephase_iterate η ρ N i j,
    fun ρij η hη => coherence_decay ρij η hη,
    fun _ _ _ _ hW e₀ he => diag_overlap_one hW e₀ he⟩

end

end W21Q0095

namespace W21Q0169

section

open Matrix Complex
open scoped ComplexOrder

/-- Qubit operators: `2 × 2` complex matrices. Index `0` is the `σz = +1` level (the upper level
of `H = (ω/2) σz` for `ω > 0`), index `1` the `σz = -1` level (lower). -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- Pauli `x`. -/
def σx : M2 := !![0, 1; 1, 0]
/-- Pauli `y`. -/
def σy : M2 := !![0, -I; I, 0]
/-- Pauli `z`. -/
def σz : M2 := !![1, 0; 0, -1]
/-- Lowering operator `|1⟩⟨0|` (upper level `0` to lower level `1`). -/
def σm : M2 := !![0, 0; 1, 0]
/-- Raising operator `|0⟩⟨1|`. -/
def σp : M2 := !![0, 1; 0, 0]

/-- GKSL dissipator `D[L] ρ = L ρ Lᴴ - (1/2) (Lᴴ L ρ + ρ Lᴴ L)`. -/
noncomputable def dissip (L ρ : M2) : M2 :=
  L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L))

theorem dissip_σm (ρ : M2) : dissip σm ρ = !![-ρ 0 0, -(ρ 0 1) / 2; -(ρ 1 0) / 2, ρ 0 0] := by
  ext i j
  simp only [dissip, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [σm] <;> ring

theorem dissip_σp (ρ : M2) : dissip σp ρ = !![ρ 1 1, -(ρ 0 1) / 2; -(ρ 1 0) / 2, -ρ 1 1] := by
  ext i j
  simp only [dissip, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [σp] <;> ring

theorem dissip_σz (ρ : M2) : dissip σz ρ = !![0, -2 * ρ 0 1; -2 * ρ 1 0, 0] := by
  ext i j
  simp only [dissip, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [σz] <;> ring

theorem comm_σz (ρ : M2) : σz * ρ - ρ * σz = !![0, 2 * ρ 0 1; -2 * ρ 1 0, 0] := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [σz] <;> ring

/-- Phase-covariant qubit GKSL generator: Hamiltonian `(ω/2) σz`, downward jumps `σm` at rate
`γd`, upward jumps `σp` at rate `γu`, pure dephasing `σz` at rate `γφ / 2`:
`L ρ = -i (ω/2) (σz ρ - ρ σz) + γd D[σm] ρ + γu D[σp] ρ + (γφ/2) D[σz] ρ`. -/
noncomputable def Lpc (ω γd γu γφ : ℝ) (ρ : M2) : M2 :=
  (-I * ((ω / 2 : ℝ) : ℂ)) • (σz * ρ - ρ * σz) + (γd : ℂ) • dissip σm ρ +
    (γu : ℂ) • dissip σp ρ + ((γφ / 2 : ℝ) : ℂ) • dissip σz ρ

/-- Entries of the phase-covariant generator. -/
theorem Lpc_apply (ω γd γu γφ : ℝ) (ρ : M2) :
    Lpc ω γd γu γφ ρ 0 0 = -(γd : ℂ) * ρ 0 0 + γu * ρ 1 1 ∧
    Lpc ω γd γu γφ ρ 1 1 = (γd : ℂ) * ρ 0 0 - γu * ρ 1 1 ∧
    Lpc ω γd γu γφ ρ 0 1 = (-I * ω - ((γd + γu) / 2 + γφ : ℝ)) * ρ 0 1 ∧
    Lpc ω γd γu γφ ρ 1 0 = (I * ω - ((γd + γu) / 2 + γφ : ℝ)) * ρ 1 0 := by
  simp only [Lpc, comm_σz, dissip_σm, dissip_σp, dissip_σz, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- A complex linear equation `f' = c f` on the real line has only the exponential solutions. -/
theorem ode_exp {f : ℝ → ℂ} {c : ℂ} (hf : ∀ t, HasDerivAt f (c * f t) t) (t : ℝ) :
    f t = f 0 * Complex.exp (c * t) := by
  have he : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (-c * s)) (Complex.exp (-c * t) * -c) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -c * (s : ℂ)) (-c) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-c)
    exact h1.cexp
  have hg : ∀ t : ℝ, HasDerivAt (fun s => f s * Complex.exp (-c * s)) 0 t := by
    intro t
    have := (hf t).mul (he t)
    convert this using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) t 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add]
  simp

/-- **Exact closed-form relaxation and dephasing (uniqueness).** Let `ρ : ℝ → M2` solve the
phase-covariant master equation entrywise, `∀ t i j, HasDerivAt (fun s => ρ s i j)
(Lpc ω γd γu γφ (ρ t) i j) t`, for arbitrary real `ω, γd, γu, γφ`. With `Γ₁ = γd + γu`,
`Γ₂ = Γ₁ / 2 + γφ`, `s₀ = ρ 0 0 0 + ρ 0 1 1` and `z t = ρ t 0 0 - ρ t 1 1`:
the trace is constant, `Γ₁ z t - (γu - γd) s₀ = (Γ₁ z 0 - (γu - γd) s₀) exp (-Γ₁ t)`, and the
coherences are `ρ t 0 1 = ρ 0 0 1 exp (-i ω t) exp (-Γ₂ t)`,
`ρ t 1 0 = ρ 0 1 0 exp (i ω t) exp (-Γ₂ t)`. -/
theorem pc_closed_form (ω γd γu γφ : ℝ) (ρ : ℝ → M2)
    (hρ : ∀ t i j, HasDerivAt (fun s => ρ s i j) (Lpc ω γd γu γφ (ρ t) i j) t) (t : ℝ) :
    ρ t 0 0 + ρ t 1 1 = ρ 0 0 0 + ρ 0 1 1 ∧
    ((γd + γu : ℝ) : ℂ) * (ρ t 0 0 - ρ t 1 1) - ((γu - γd : ℝ) : ℂ) * (ρ 0 0 0 + ρ 0 1 1) =
      (((γd + γu : ℝ) : ℂ) * (ρ 0 0 0 - ρ 0 1 1) - ((γu - γd : ℝ) : ℂ) * (ρ 0 0 0 + ρ 0 1 1)) *
        Complex.exp (-((γd + γu : ℝ) : ℂ) * t) ∧
    ρ t 0 1 = ρ 0 0 1 * Complex.exp (-I * ω * t) *
        Complex.exp (-(((γd + γu) / 2 + γφ : ℝ) : ℂ) * t) ∧
    ρ t 1 0 = ρ 0 1 0 * Complex.exp (I * ω * t) *
        Complex.exp (-(((γd + γu) / 2 + γφ : ℝ) : ℂ) * t) := by
  have hs : ∀ t, HasDerivAt (fun s => ρ s 0 0 + ρ s 1 1) (0 * (ρ t 0 0 + ρ t 1 1)) t := by
    intro t
    have := (hρ t 0 0).add (hρ t 1 1)
    rw [(Lpc_apply ω γd γu γφ (ρ t)).1, (Lpc_apply ω γd γu γφ (ρ t)).2.1] at this
    convert this using 1; ring
  have hS : ∀ t, ρ t 0 0 + ρ t 1 1 = ρ 0 0 0 + ρ 0 1 1 := by
    intro t; have := ode_exp hs t; simpa using this
  refine ⟨hS t, ?_, ?_, ?_⟩
  · have hw : ∀ t, HasDerivAt (fun s => ((γd + γu : ℝ) : ℂ) * (ρ s 0 0 - ρ s 1 1) -
        ((γu - γd : ℝ) : ℂ) * (ρ 0 0 0 + ρ 0 1 1))
        (-((γd + γu : ℝ) : ℂ) * (((γd + γu : ℝ) : ℂ) * (ρ t 0 0 - ρ t 1 1) -
          ((γu - γd : ℝ) : ℂ) * (ρ 0 0 0 + ρ 0 1 1))) t := by
      intro t
      have := (((hρ t 0 0).sub (hρ t 1 1)).const_mul ((γd + γu : ℝ) : ℂ)).sub_const
        (((γu - γd : ℝ) : ℂ) * (ρ 0 0 0 + ρ 0 1 1))
      rw [(Lpc_apply ω γd γu γφ (ρ t)).1, (Lpc_apply ω γd γu γφ (ρ t)).2.1] at this
      convert this using 1
      rw [← hS t]; push_cast; ring
    exact ode_exp hw t
  · have hc : ∀ t, HasDerivAt (fun s => ρ s 0 1)
        ((-I * ω - (((γd + γu) / 2 + γφ : ℝ) : ℂ)) * ρ t 0 1) t := by
      intro t; have := hρ t 0 1; rwa [(Lpc_apply ω γd γu γφ (ρ t)).2.2.1] at this
    rw [ode_exp hc t, mul_assoc, ← Complex.exp_add]; congr 2; ring
  · have hc : ∀ t, HasDerivAt (fun s => ρ s 1 0)
        ((I * ω - (((γd + γu) / 2 + γφ : ℝ) : ℂ)) * ρ t 1 0) t := by
      intro t; have := hρ t 1 0; rwa [(Lpc_apply ω γd γu γφ (ρ t)).2.2.2] at this
    rw [ode_exp hc t, mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- Relaxation time `T₁ = 1 / Γ₁` with `Γ₁ = γd + γu`. -/
noncomputable def T1 (γd γu : ℝ) : ℝ := 1 / (γd + γu)
/-- Dephasing time `T₂ = 1 / Γ₂` with `Γ₂ = (γd + γu)/2 + γφ`. -/
noncomputable def T2 (γd γu γφ : ℝ) : ℝ := 1 / ((γd + γu) / 2 + γφ)

/-- `1 / T₂ = 1 / (2 T₁) + γφ` for all real rates (with Lean's convention `1 / 0 = 0` both
sides agree also when a rate sum vanishes). -/
theorem inv_T2_eq (γd γu γφ : ℝ) :
    1 / T2 γd γu γφ = 1 / (2 * T1 γd γu) + γφ := by
  unfold T1 T2; field_simp

/-- **`T₂ ≤ 2 T₁` for phase-covariant dynamics.** If `γd + γu > 0` and `γφ ≥ 0` then
`T₂ ≤ 2 T₁`, with equality iff `γφ = 0`. -/
theorem T2_le_two_T1 (γd γu γφ : ℝ) (h1 : 0 < γd + γu) (hφ : 0 ≤ γφ) :
    T2 γd γu γφ ≤ 2 * T1 γd γu ∧ (T2 γd γu γφ = 2 * T1 γd γu ↔ γφ = 0) := by
  unfold T1 T2
  have h2 : 0 < (γd + γu) / 2 + γφ := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ h2]; field_simp; linarith
  · constructor
    · intro h
      field_simp at h
      linarith
    · intro h; subst h; field_simp; ring

/-- The closed form in terms of `T₁` and `T₂`: for `γd + γu > 0`, with equilibrium
`z_eq = (γu - γd) s₀ / (γd + γu)`, `z t - z_eq = (z 0 - z_eq) exp (-t / T₁)`, and
`ρ t 0 1 = ρ 0 0 1 exp (-i ω t) exp (-t / T₂)` (here `t / T₂ = Γ₂ t` holds for every real
`Γ₂` under Lean's convention `1 / 0 = 0`). -/
theorem pc_closed_form_T1_T2 (ω γd γu γφ : ℝ) (ρ : ℝ → M2)
    (hρ : ∀ t i j, HasDerivAt (fun s => ρ s i j) (Lpc ω γd γu γφ (ρ t) i j) t)
    (h1 : 0 < γd + γu) (t : ℝ) :
    (ρ t 0 0 - ρ t 1 1) - ((γu - γd) / (γd + γu) : ℝ) * (ρ 0 0 0 + ρ 0 1 1) =
      ((ρ 0 0 0 - ρ 0 1 1) - ((γu - γd) / (γd + γu) : ℝ) * (ρ 0 0 0 + ρ 0 1 1)) *
        Complex.exp (-(t / T1 γd γu : ℝ)) ∧
    ρ t 0 1 = ρ 0 0 1 * Complex.exp (-I * ω * t) * Complex.exp (-(t / T2 γd γu γφ : ℝ)) := by
  obtain ⟨-, hz, hc, -⟩ := pc_closed_form ω γd γu γφ ρ hρ t
  have hΓ : ((γd + γu : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  refine ⟨?_, ?_⟩
  · have e1 : (-(t / T1 γd γu : ℝ) : ℂ) = -((γd + γu : ℝ) : ℂ) * t := by
      unfold T1; push_cast; field_simp
    rw [e1]
    apply mul_left_cancel₀ hΓ
    have : ((γu - γd) / (γd + γu) : ℝ) = ((γu - γd : ℝ) : ℂ) / ((γd + γu : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]
    field_simp
    push_cast at hz ⊢
    simp only [neg_mul] at hz ⊢
    linear_combination hz
  · have e2 : (-(t / T2 γd γu γφ : ℝ) : ℂ) = -(((γd + γu) / 2 + γφ : ℝ) : ℂ) * t := by
      unfold T2; push_cast; field_simp
    rw [e2]; exact hc

end

section

open Matrix Complex Filter Topology
open scoped ComplexOrder

/-- Elementary matrix `Eij i j = |i⟩⟨j|`. -/
def Eij (i j : Fin 2) : M2 := Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

/-- Vectorization `vecOf X (a, i) = X a i`, i.e. the vector `(X ⊗ 1) ∑ i |i⟩|i⟩`. -/
def vecOf (X : M2) : Fin 2 × Fin 2 → ℂ := fun p => X p.1 p.2

/-- Unnormalized maximally entangled vector `Ω = ∑ i |i⟩|i⟩ = vecOf 1`. -/
def Ω : Fin 2 × Fin 2 → ℂ := vecOf 1

/-- Choi matrix of a map `Φ` on qubit matrices: `choi Φ (a, i) (b, j) = Φ (Eij i j) a b`,
that is `∑ i j, Φ (|i⟩⟨j|) ⊗ |i⟩⟨j|`. -/
def choi (Φ : M2 → M2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => Φ (Eij p.2 q.2) p.1 q.1

/-- Amplification `Φ ⊗ id` on `Fin 2 × n`: `Φ` acts on every `2 × 2` block
`(a, b) ↦ X (a, k) (b, l)`. -/
def ampl {n : Type*} (Φ : M2 → M2) (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  Matrix.of fun p q => Φ (Matrix.of fun a b => X (a, p.2) (b, q.2)) p.1 q.1

/-- Positive map: positive semidefinite inputs give positive semidefinite outputs. -/
def IsPos (Φ : M2 → M2) : Prop := ∀ X : M2, X.PosSemidef → (Φ X).PosSemidef

/-- `2`-positive map: `Φ ⊗ id₂` is positive. -/
def IsTwoPos (Φ : M2 → M2) : Prop :=
  ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, X.PosSemidef → (ampl Φ X).PosSemidef

/-- Completely positive map: `Φ ⊗ id_n` is positive for every finite `n`. -/
def IsCP (Φ : M2 → M2) : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ),
    X.PosSemidef → (ampl Φ X).PosSemidef

theorem IsCP.isTwoPos {Φ : M2 → M2} (h : IsCP Φ) : IsTwoPos Φ := fun X hX => h (Fin 2) X hX

theorem ampl_Omega (Φ : M2 → M2) : ampl Φ (Matrix.vecMulVec Ω (star Ω)) = choi Φ := by
  ext p q
  simp only [ampl, choi, Matrix.of_apply]
  congr 2
  ext a b
  simp [Matrix.vecMulVec_apply, Ω, vecOf, Matrix.one_apply]
  by_cases ha : a = p.2 <;> by_cases hb : b = q.2 <;> simp [ha, hb]

/-- The Choi matrix of a `2`-positive map is positive semidefinite. -/
theorem choi_psd_of_twoPos {Φ : M2 → M2} (h : IsTwoPos Φ) : (choi Φ).PosSemidef := by
  rw [← ampl_Omega]; exact h _ (Matrix.posSemidef_vecMulVec_self_star Ω)

/-- Right derivative of a function that vanishes at `0` and is nonnegative just to the right
is nonnegative. -/
theorem deriv_nonneg_of_right {f : ℝ → ℝ} {f' ε : ℝ} (hε : 0 < ε)
    (hf : HasDerivWithinAt f f' (Set.Ici 0) 0) (h0 : f 0 = 0)
    (hpos : ∀ t, 0 < t → t < ε → 0 ≤ f t) : 0 ≤ f' := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf
  have hs : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext t; simp [lt_iff_le_and_ne, eq_comm]
  rw [hs] at hf
  refine ge_of_tendsto hf ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact div_nonneg (hpos t ht.1 ht.2) ht.1.le

theorem qform_expand (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (v : Fin 2 × Fin 2 → ℂ) :
    star v ⬝ᵥ (C *ᵥ v) = ∑ p, ∑ q, star (v p) * C p q * v q := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- **Conditional complete positivity of the generator.** Let `Λ t` be maps on qubit matrices
with `Λ 0 (Eij i j) = Eij i j`, whose entries `t ↦ Λ t (Eij i j) a b` have right derivative
`L (Eij i j) a b` at `0` (within `[0, ∞)`), and which are `2`-positive for `0 ≤ t < ε`. Then
`0 ≤ Re ⟨v, choi L v⟩` for every `v` orthogonal to `Ω`. -/
theorem cond_pos_of_twoPos_family (Λ : ℝ → M2 → M2) (L : M2 → M2) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ i j, Λ 0 (Eij i j) = Eij i j)
    (hd : ∀ i j a b, HasDerivWithinAt (fun t => Λ t (Eij i j) a b) (L (Eij i j) a b)
      (Set.Ici 0) 0)
    (hpos : ∀ t, 0 ≤ t → t < ε → IsTwoPos (Λ t))
    (v : Fin 2 × Fin 2 → ℂ) (hv : star Ω ⬝ᵥ v = 0) :
    0 ≤ (star v ⬝ᵥ (choi L *ᵥ v)).re := by
  set f : ℝ → ℝ := fun t => (star v ⬝ᵥ (choi (Λ t) *ᵥ v)).re with hf
  have hderC : HasDerivWithinAt (fun t => star v ⬝ᵥ (choi (Λ t) *ᵥ v))
      (star v ⬝ᵥ (choi L *ᵥ v)) (Set.Ici 0) 0 := by
    simp only [qform_expand]
    refine HasDerivWithinAt.fun_sum fun p _ => HasDerivWithinAt.fun_sum fun q _ => ?_
    exact ((hd p.2 q.2 p.1 q.1).const_mul (star (v p))).mul_const (v q)
  have hder : HasDerivWithinAt f (star v ⬝ᵥ (choi L *ᵥ v)).re (Set.Ici 0) 0 := by
    have := (Complex.reCLM : ℂ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt (x := (0 : ℝ)) hderC
    simpa using this
  have hchoi0 : choi (Λ 0) = Matrix.vecMulVec Ω (star Ω) := by
    ext p q
    simp only [choi, Matrix.of_apply, h0]
    simp [Matrix.vecMulVec_apply, Ω, vecOf, Eij, Matrix.one_apply]
    by_cases ha : p.1 = p.2 <;> by_cases hb : q.1 = q.2 <;> simp [ha, hb]
  have hf0 : f 0 = 0 := by
    simp only [hf, hchoi0]
    have : Matrix.vecMulVec Ω (star Ω) *ᵥ v = 0 := by
      funext p
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply, mul_assoc,
        ← Finset.mul_sum]
      rw [show (∑ x, star Ω x * v x) = star Ω ⬝ᵥ v from rfl, hv, mul_zero]
    rw [this, dotProduct_zero, Complex.zero_re]
  refine deriv_nonneg_of_right hε hder hf0 fun t ht0 htε => ?_
  have hpsd := choi_psd_of_twoPos (hpos t ht0.le htε)
  exact (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg v)).1

/-- Relaxation rate along the Pauli matrix `σ` for a generator `L`:
`rate σ L = -(1/2) Re trace (σ * L σ)`. For the phase-covariant generator these are the decay
rates of the closed-form evolution (`rates_Lpc`, `pc_closed_form`). -/
noncomputable def rate (σ : M2) (L : M2 → M2) : ℝ := -(1 / 2) * (σ * L σ).trace.re

theorem σx_eq : σx = Eij 0 1 + Eij 1 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [σx, Eij]
theorem σy_eq : σy = (-I) • Eij 0 1 + I • Eij 1 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [σy, Eij]
theorem σz_eq : σz = Eij 0 0 - Eij 1 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [σz, Eij]

theorem trace_σx_mul (Y : M2) : (σx * Y).trace = Y 1 0 + Y 0 1 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; simp [σx]
theorem trace_σy_mul (Y : M2) : (σy * Y).trace = -I * Y 1 0 + I * Y 0 1 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; simp [σy]
theorem trace_σz_mul (Y : M2) : (σz * Y).trace = Y 0 0 - Y 1 1 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; simp [σz]; ring

theorem trace_two (Y : M2) : Y.trace = Y 0 0 + Y 1 1 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Quadratic form of the Choi matrix on `vecOf X`. -/
noncomputable def qf (Φ : M2 → M2) (X : M2) : ℂ := star (vecOf X) ⬝ᵥ (choi Φ *ᵥ vecOf X)

theorem qf_σz (Φ : M2 → M2) :
    qf Φ σz = Φ (Eij 0 0) 0 0 - Φ (Eij 0 1) 0 1 - Φ (Eij 1 0) 1 0 + Φ (Eij 1 1) 1 1 := by
  simp only [qf, qform_expand, Fintype.sum_prod_type, Fin.sum_univ_two, vecOf, choi,
    Matrix.of_apply]
  simp [σz]; ring

theorem qf_σx (Φ : M2 → M2) :
    qf Φ σx = Φ (Eij 1 1) 0 0 + Φ (Eij 1 0) 0 1 + Φ (Eij 0 1) 1 0 + Φ (Eij 0 0) 1 1 := by
  simp only [qf, qform_expand, Fintype.sum_prod_type, Fin.sum_univ_two, vecOf, choi,
    Matrix.of_apply]
  simp [σx]; ring

theorem qf_σy (Φ : M2 → M2) :
    qf Φ σy = Φ (Eij 1 1) 0 0 - Φ (Eij 1 0) 0 1 - Φ (Eij 0 1) 1 0 + Φ (Eij 0 0) 1 1 := by
  simp only [qf, qform_expand, Fintype.sum_prod_type, Fin.sum_univ_two, vecOf, choi,
    Matrix.of_apply]
  simp [σy]; ring_nf; rw [Complex.I_sq]; ring

/-- **Rate identities.** For every complex-linear trace-annihilating generator `L`
(`trace (L X) = 0` for all `X`), the three combinations of relaxation rates are Choi quadratic
forms: `rate σx L + rate σy L - rate σz L = Re (qf L σz)`, and cyclically
`rate σy L + rate σz L - rate σx L = Re (qf L σx)`,
`rate σz L + rate σx L - rate σy L = Re (qf L σy)`. -/
theorem rate_identities (L : M2 →ₗ[ℂ] M2) (hTP : ∀ X, (L X).trace = 0) :
    rate σx L + rate σy L - rate σz L = (qf L σz).re ∧
    rate σy L + rate σz L - rate σx L = (qf L σx).re ∧
    rate σz L + rate σx L - rate σy L = (qf L σy).re := by
  have t00 := hTP (Eij 0 0)
  have t11 := hTP (Eij 1 1)
  rw [trace_two] at t00 t11
  have Ex : L σx = L (Eij 0 1) + L (Eij 1 0) := by rw [σx_eq, map_add]
  have Ey : L σy = (-I) • L (Eij 0 1) + I • L (Eij 1 0) := by
    rw [σy_eq, map_add, map_smul, map_smul]
  have Ez : L σz = L (Eij 0 0) - L (Eij 1 1) := by rw [σz_eq, map_sub]
  have hx : (σx * L σx).trace = L (Eij 0 1) 1 0 + L (Eij 0 1) 0 1 + L (Eij 1 0) 1 0 +
      L (Eij 1 0) 0 1 := by
    rw [trace_σx_mul, Ex]; simp; ring
  have hy : (σy * L σy).trace = -L (Eij 0 1) 1 0 + L (Eij 0 1) 0 1 + L (Eij 1 0) 1 0 -
      L (Eij 1 0) 0 1 := by
    rw [trace_σy_mul, Ey]; simp; ring_nf; simp [Complex.I_sq]; ring
  have hz : (σz * L σz).trace = 2 * L (Eij 0 0) 0 0 + 2 * L (Eij 1 1) 1 1 := by
    rw [trace_σz_mul, Ez]; simp
    linear_combination -t00 - t11
  simp only [rate, qf_σz, qf_σx, qf_σy, hx, hy, hz]
  refine ⟨?_, ?_, ?_⟩
  · have e : L (Eij 0 0) 0 0 - L (Eij 0 1) 0 1 - L (Eij 1 0) 1 0 + L (Eij 1 1) 1 1 =
        -(1 / 2) * (L (Eij 0 1) 1 0 + L (Eij 0 1) 0 1 + L (Eij 1 0) 1 0 + L (Eij 1 0) 0 1) +
        -(1 / 2) * (-L (Eij 0 1) 1 0 + L (Eij 0 1) 0 1 + L (Eij 1 0) 1 0 - L (Eij 1 0) 0 1) -
        -(1 / 2) * (2 * L (Eij 0 0) 0 0 + 2 * L (Eij 1 1) 1 1) := by ring
    rw [e]; simp
  · have e : L (Eij 1 1) 0 0 + L (Eij 1 0) 0 1 + L (Eij 0 1) 1 0 + L (Eij 0 0) 1 1 =
        -(1 / 2) * (-L (Eij 0 1) 1 0 + L (Eij 0 1) 0 1 + L (Eij 1 0) 1 0 - L (Eij 1 0) 0 1) +
        -(1 / 2) * (2 * L (Eij 0 0) 0 0 + 2 * L (Eij 1 1) 1 1) -
        -(1 / 2) * (L (Eij 0 1) 1 0 + L (Eij 0 1) 0 1 + L (Eij 1 0) 1 0 + L (Eij 1 0) 0 1) := by
      linear_combination t00 + t11
    rw [e]; simp
  · have e : L (Eij 1 1) 0 0 - L (Eij 1 0) 0 1 - L (Eij 0 1) 1 0 + L (Eij 0 0) 1 1 =
        -(1 / 2) * (2 * L (Eij 0 0) 0 0 + 2 * L (Eij 1 1) 1 1) +
        -(1 / 2) * (L (Eij 0 1) 1 0 + L (Eij 0 1) 0 1 + L (Eij 1 0) 1 0 + L (Eij 1 0) 0 1) -
        -(1 / 2) * (-L (Eij 0 1) 1 0 + L (Eij 0 1) 0 1 + L (Eij 1 0) 1 0 - L (Eij 1 0) 0 1) := by
      linear_combination t00 + t11
    rw [e]; simp

theorem star_Omega_vecOf (X : M2) : star Ω ⬝ᵥ vecOf X = X.trace := by
  simp [dotProduct, Ω, vecOf, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
    Matrix.trace]

theorem trace_σx : σx.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, σx]
theorem trace_σy : σy.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, σy]
theorem trace_σz : σz.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_two, σz]

/-- **Universal relaxation inequalities for 2-positive dynamics (hence `T₂ ≤ 2 T₁`).** Let
`L` be a complex-linear generator with `trace (L X) = 0` for all `X`, and let `Λ t` be maps with
`Λ 0 (Eij i j) = Eij i j`, right derivative `L (Eij i j) a b` at `0` entrywise, and `Λ t`
`2`-positive for `0 ≤ t < ε` (in particular completely positive). Then
`rate σz L ≤ rate σx L + rate σy L`, `rate σx L ≤ rate σy L + rate σz L` and
`rate σy L ≤ rate σz L + rate σx L`. -/
theorem relaxation_triangle_of_twoPos (Λ : ℝ → M2 → M2) (L : M2 →ₗ[ℂ] M2)
    (hTP : ∀ X, (L X).trace = 0) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ i j, Λ 0 (Eij i j) = Eij i j)
    (hd : ∀ i j a b, HasDerivWithinAt (fun t => Λ t (Eij i j) a b) (L (Eij i j) a b)
      (Set.Ici 0) 0)
    (hpos : ∀ t, 0 ≤ t → t < ε → IsTwoPos (Λ t)) :
    rate σz L ≤ rate σx L + rate σy L ∧ rate σx L ≤ rate σy L + rate σz L ∧
      rate σy L ≤ rate σz L + rate σx L := by
  obtain ⟨iz, ix, iy⟩ := rate_identities L hTP
  have cz := cond_pos_of_twoPos_family Λ L hε h0 hd hpos (vecOf σz)
    (by rw [star_Omega_vecOf, trace_σz])
  have cx := cond_pos_of_twoPos_family Λ L hε h0 hd hpos (vecOf σx)
    (by rw [star_Omega_vecOf, trace_σx])
  have cy := cond_pos_of_twoPos_family Λ L hε h0 hd hpos (vecOf σy)
    (by rw [star_Omega_vecOf, trace_σy])
  change 0 ≤ (qf L σz).re at cz
  change 0 ≤ (qf L σx).re at cx
  change 0 ≤ (qf L σy).re at cy
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Longitudinal rate `Γ₁ = rate σz L` and mean transverse rate
`Γ₂ = (rate σx L + rate σy L) / 2`; `T₁ = 1 / Γ₁`, `T₂ = 1 / Γ₂`. Under the hypotheses of
`relaxation_triangle_of_twoPos`, `Γ₂ ≥ Γ₁ / 2`, and if `Γ₁ > 0` then `T₂ ≤ 2 T₁`. -/
theorem T2_le_two_T1_of_twoPos (Λ : ℝ → M2 → M2) (L : M2 →ₗ[ℂ] M2)
    (hTP : ∀ X, (L X).trace = 0) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ i j, Λ 0 (Eij i j) = Eij i j)
    (hd : ∀ i j a b, HasDerivWithinAt (fun t => Λ t (Eij i j) a b) (L (Eij i j) a b)
      (Set.Ici 0) 0)
    (hpos : ∀ t, 0 ≤ t → t < ε → IsTwoPos (Λ t)) :
    rate σz L / 2 ≤ (rate σx L + rate σy L) / 2 ∧
    (0 < rate σz L → 1 / ((rate σx L + rate σy L) / 2) ≤ 2 * (1 / rate σz L)) := by
  have h := (relaxation_triangle_of_twoPos Λ L hTP hε h0 hd hpos).1
  refine ⟨by linarith, fun h1 => ?_⟩
  have h2 : 0 < (rate σx L + rate σy L) / 2 := by linarith
  rw [div_le_iff₀ h2]
  field_simp
  linarith

end

section

open Matrix Complex
open scoped ComplexOrder

/-- Pauli family `σv 0 = σx`, `σv 1 = σy`, `σv 2 = σz`. -/
def σv : Fin 3 → M2 := ![σx, σy, σz]

/-- One Pauli-basis GKSL term `σ_k ρ σ_l - (1/2) (σ_l σ_k ρ + ρ σ_l σ_k)`. -/
noncomputable def gkslTerm (k l : Fin 3) (ρ : M2) : M2 :=
  σv k * ρ * σv l - (1 / 2 : ℂ) • (σv l * σv k * ρ + ρ * (σv l * σv k))

/-- General qubit GKSL generator with Hamiltonian `H` (any `2 × 2` matrix) and coefficient
matrix `K` (any complex `3 × 3` matrix) in the Pauli basis:
`L ρ = -i (H ρ - ρ H) + ∑ k l, K k l • (σ_k ρ σ_l - (1/2) (σ_l σ_k ρ + ρ σ_l σ_k))`. -/
noncomputable def Lg (H : M2) (K : Matrix (Fin 3) (Fin 3) ℂ) (ρ : M2) : M2 :=
  (-I) • (H * ρ - ρ * H) + ∑ k, ∑ l, K k l • gkslTerm k l ρ

theorem gkslTerm_add (k l : Fin 3) (ρ τ : M2) :
    gkslTerm k l (ρ + τ) = gkslTerm k l ρ + gkslTerm k l τ := by
  simp only [gkslTerm, Matrix.mul_add, Matrix.add_mul, smul_add]; abel

theorem gkslTerm_smul (k l : Fin 3) (c : ℂ) (ρ : M2) :
    gkslTerm k l (c • ρ) = c • gkslTerm k l ρ := by
  simp only [gkslTerm, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add, smul_comm c]

theorem trace_gkslTerm (k l : Fin 3) (ρ : M2) : (gkslTerm k l ρ).trace = 0 := by
  simp only [gkslTerm, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  rw [Matrix.trace_mul_comm ρ, Matrix.trace_mul_comm (σv k * ρ), ← Matrix.mul_assoc]
  ring

/-- The GKSL generator as a complex-linear map. -/
noncomputable def LgLin (H : M2) (K : Matrix (Fin 3) (Fin 3) ℂ) : M2 →ₗ[ℂ] M2 where
  toFun := Lg H K
  map_add' ρ τ := by
    have hH : H * (ρ + τ) - (ρ + τ) * H = (H * ρ - ρ * H) + (H * τ - τ * H) := by
      rw [Matrix.mul_add, Matrix.add_mul]; abel
    simp only [Lg, hH, gkslTerm_add, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' c ρ := by
    simp only [Lg, gkslTerm_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply,
      smul_add, Finset.smul_sum, ← smul_sub]
    simp only [smul_comm c]

theorem LgLin_apply (H : M2) (K : Matrix (Fin 3) (Fin 3) ℂ) (ρ : M2) : LgLin H K ρ = Lg H K ρ :=
  rfl

/-- The GKSL generator is trace-annihilating: `trace (Lg H K ρ) = 0`. -/
theorem trace_Lg (H : M2) (K : Matrix (Fin 3) (Fin 3) ℂ) (ρ : M2) : (Lg H K ρ).trace = 0 := by
  simp only [Lg, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sum,
    smul_eq_mul, trace_gkslTerm, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Matrix.trace_mul_comm H]; ring

/-- `(A * Eij i j * B) a b = A a i * B j b`. -/
theorem sandwich_Eij_apply (A B : M2) (i j a b : Fin 2) :
    (A * Eij i j * B) a b = A a i * B j b := by
  simp only [Matrix.mul_apply, Eij, Matrix.of_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- Choi quadratic form of a sandwich map: `qf (ρ ↦ A ρ B) X = trace (Xᴴ A) * trace (B X)`. -/
theorem qf_sandwich (A B X : M2) :
    qf (fun ρ => A * ρ * B) X = (Xᴴ * A).trace * (B * X).trace := by
  simp only [qf, qform_expand, choi, Matrix.of_apply, sandwich_Eij_apply, vecOf]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  ring

/-- Quadratic form of a matrix on `vecOf X`; `qf Φ X = Qf (choi Φ) X`. -/
noncomputable def Qf (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (X : M2) : ℂ :=
  star (vecOf X) ⬝ᵥ (C *ᵥ vecOf X)

theorem qf_eq_Qf (Φ : M2 → M2) (X : M2) : qf Φ X = Qf (choi Φ) X := rfl

theorem Qf_add (C D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (X : M2) :
    Qf (C + D) X = Qf C X + Qf D X := by
  simp only [Qf, Matrix.add_mulVec, dotProduct_add]

theorem Qf_smul (c : ℂ) (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (X : M2) :
    Qf (c • C) X = c * Qf C X := by
  simp only [Qf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem Qf_sum {ι : Type*} (s : Finset ι) (C : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (X : M2) : Qf (∑ t ∈ s, C t) X = ∑ t ∈ s, Qf (C t) X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Qf]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Qf_add, ih]

theorem Qf_sandwich (A B X : M2) :
    Qf (choi fun ρ => A * ρ * B) X = (Xᴴ * A).trace * (B * X).trace := qf_sandwich A B X

/-- The Choi matrix of `Lg H K` as a combination of sandwich Choi matrices. -/
theorem choi_Lg (H : M2) (K : Matrix (Fin 3) (Fin 3) ℂ) :
    choi (Lg H K) = (-I) • choi (fun ρ => H * ρ * 1) + I • choi (fun ρ => 1 * ρ * H) +
      ∑ k, ∑ l, (K k l • choi (fun ρ => σv k * ρ * σv l) +
        (-(1 / 2) * K k l) • choi (fun ρ => σv l * σv k * ρ * 1) +
        (-(1 / 2) * K k l) • choi (fun ρ => 1 * ρ * (σv l * σv k))) := by
  ext p q
  simp only [choi, Matrix.of_apply, Lg, gkslTerm, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring

/-- **Choi quadratic form of a GKSL generator.** For every `H`, every `K` and every traceless
`X`: `qf (Lg H K) X = ∑ k l, K k l * trace (Xᴴ σ_k) * trace (σ_l X)`. -/
theorem qf_Lg_traceless (H : M2) (K : Matrix (Fin 3) (Fin 3) ℂ) (X : M2) (hX : X.trace = 0) :
    qf (Lg H K) X = ∑ k, ∑ l, K k l * (Xᴴ * σv k).trace * (σv l * X).trace := by
  have hXh : (Xᴴ).trace = 0 := by rw [Matrix.trace_conjTranspose, hX, star_zero]
  rw [qf_eq_Qf, choi_Lg]
  simp only [Qf_add, Qf_smul, Qf_sum, Qf_sandwich]
  simp only [Matrix.one_mul, Matrix.mul_one, hX, hXh, mul_zero, zero_mul, add_zero, zero_add]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem trace_σv_mul (k m : Fin 3) : (σv k * σv m).trace = if k = m then 2 else 0 := by
  fin_cases k <;> fin_cases m <;>
    simp [σv, σx, σy, σz, Matrix.trace, Fin.sum_univ_two] <;> ring_nf

theorem σv_conjTranspose (m : Fin 3) : (σv m)ᴴ = σv m := by
  fin_cases m <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [σv, σx, σy, σz, Matrix.conjTranspose_apply]

theorem trace_σv (m : Fin 3) : (σv m).trace = 0 := by
  fin_cases m <;> simp [σv, σx, σy, σz, Matrix.trace, Fin.sum_univ_two]

/-- **The Kossakowski form.** For `X = ∑ m, x m • σ_m`,
`qf (Lg H K) X = 4 * (star x ⬝ᵥ (K *ᵥ x))`, for every `H` and `K`. -/
theorem qf_Lg_pauli (H : M2) (K : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 → ℂ) :
    qf (Lg H K) (∑ m, x m • σv m) = 4 * (star x ⬝ᵥ (K *ᵥ x)) := by
  have hX : (∑ m, x m • σv m).trace = 0 := by
    simp [Matrix.trace_sum, Matrix.trace_smul, trace_σv]
  rw [qf_Lg_traceless H K _ hX]
  have h1 : ∀ l, (σv l * ∑ m, x m • σv m).trace = 2 * x l := by
    intro l
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      trace_σv_mul, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have h2 : ∀ k, ((∑ m, x m • σv m)ᴴ * σv k).trace = 2 * star (x k) := by
    intro k
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, σv_conjTranspose,
      Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, trace_σv_mul,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  simp only [h1, h2]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem σv_eq_sum (m : Fin 3) : σv m = ∑ n, (Pi.single m (1 : ℂ) : Fin 3 → ℂ) n • σv n := by
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem qf_Lg_σv (H : M2) (K : Matrix (Fin 3) (Fin 3) ℂ) (m : Fin 3) :
    qf (Lg H K) (σv m) = 4 * K m m := by
  rw [σv_eq_sum, qf_Lg_pauli]
  congr 1
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- **Relaxation rates of a general GKSL generator.** For every Hamiltonian `H` and every
complex coefficient matrix `K`: `rate σz = 2 Re (K₀₀ + K₁₁)`, `rate σx = 2 Re (K₁₁ + K₂₂)`,
`rate σy = 2 Re (K₀₀ + K₂₂)` (indices `0, 1, 2` for `x, y, z`). Hence
`rate σx + rate σy - rate σz = 4 Re K₂₂`. -/
theorem rates_Lg (H : M2) (K : Matrix (Fin 3) (Fin 3) ℂ) :
    rate σz (Lg H K) = 2 * (K 0 0 + K 1 1).re ∧ rate σx (Lg H K) = 2 * (K 1 1 + K 2 2).re ∧
    rate σy (Lg H K) = 2 * (K 0 0 + K 2 2).re ∧
    rate σx (Lg H K) + rate σy (Lg H K) - rate σz (Lg H K) = 4 * (K 2 2).re := by
  obtain ⟨iz, ix, iy⟩ := rate_identities (LgLin H K) (trace_Lg H K)
  have ez : qf (Lg H K) σz = 4 * K 2 2 := qf_Lg_σv H K 2
  have ex : qf (Lg H K) σx = 4 * K 0 0 := qf_Lg_σv H K 0
  have ey : qf (Lg H K) σy = 4 * K 1 1 := qf_Lg_σv H K 1
  change rate σx (Lg H K) + rate σy (Lg H K) - rate σz (Lg H K) = (qf (Lg H K) σz).re at iz
  change rate σy (Lg H K) + rate σz (Lg H K) - rate σx (Lg H K) = (qf (Lg H K) σx).re at ix
  change rate σz (Lg H K) + rate σx (Lg H K) - rate σy (Lg H K) = (qf (Lg H K) σy).re at iy
  rw [ez] at iz; rw [ex] at ix; rw [ey] at iy
  simp only [Complex.add_re, Complex.mul_re] at iz ix iy ⊢
  norm_num at iz ix iy ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **`T₂ ≤ 2 T₁` for every GKSL generator with positive semidefinite `K`.**
If `K` is positive semidefinite then `rate σz / 2 ≤ (rate σx + rate σy) / 2`, with equality iff
`K₂₂ = 0` (no pure dephasing); if moreover `rate σz > 0` then `T₂ ≤ 2 T₁` for
`T₁ = 1 / rate σz`, `T₂ = 1 / ((rate σx + rate σy) / 2)`. -/
theorem T2_le_two_T1_Lg (H : M2) {K : Matrix (Fin 3) (Fin 3) ℂ} (hK : K.PosSemidef) :
    rate σz (Lg H K) / 2 ≤ (rate σx (Lg H K) + rate σy (Lg H K)) / 2 ∧
    (rate σz (Lg H K) / 2 = (rate σx (Lg H K) + rate σy (Lg H K)) / 2 ↔ K 2 2 = 0) ∧
    (0 < rate σz (Lg H K) →
      1 / ((rate σx (Lg H K) + rate σy (Lg H K)) / 2) ≤ 2 * (1 / rate σz (Lg H K))) := by
  have h4 := (rates_Lg H K).2.2.2
  have hd : 0 ≤ K 2 2 := hK.diag_nonneg
  have hre : 0 ≤ (K 2 2).re := (Complex.le_def.mp hd).1
  have him : (K 2 2).im = 0 := ((Complex.le_def.mp hd).2).symm
  refine ⟨by linarith, ⟨fun h => ?_, fun h => ?_⟩, fun h1 => ?_⟩
  · have : (K 2 2).re = 0 := by linarith
    exact Complex.ext this him
  · rw [h] at h4; simp at h4; linarith
  · have h2 : 0 < (rate σx (Lg H K) + rate σy (Lg H K)) / 2 := by linarith
    rw [div_le_iff₀ h2]; field_simp; linarith

/-- **Complete positivity forces a positive Kossakowski form (GKS necessity).** If the GKSL
generator `Lg H K` is the entrywise right derivative at `0` of maps `Λ t` with
`Λ 0 (Eij i j) = Eij i j` that are `2`-positive for `0 ≤ t < ε`, then
`0 ≤ Re (star x ⬝ᵥ (K *ᵥ x))` for every `x : Fin 3 → ℂ`; if `K` is Hermitian, `K` is positive
semidefinite. -/
theorem Kossakowski_nonneg_of_twoPos (Λ : ℝ → M2 → M2) (H : M2) (K : Matrix (Fin 3) (Fin 3) ℂ)
    {ε : ℝ} (hε : 0 < ε) (h0 : ∀ i j, Λ 0 (Eij i j) = Eij i j)
    (hd : ∀ i j a b, HasDerivWithinAt (fun t => Λ t (Eij i j) a b) (Lg H K (Eij i j) a b)
      (Set.Ici 0) 0)
    (hpos : ∀ t, 0 ≤ t → t < ε → IsTwoPos (Λ t)) :
    (∀ x : Fin 3 → ℂ, 0 ≤ (star x ⬝ᵥ (K *ᵥ x)).re) ∧ (K.IsHermitian → K.PosSemidef) := by
  have key : ∀ x : Fin 3 → ℂ, 0 ≤ (star x ⬝ᵥ (K *ᵥ x)).re := by
    intro x
    have hX : (∑ m, x m • σv m).trace = 0 := by
      simp [Matrix.trace_sum, Matrix.trace_smul, trace_σv]
    have c := cond_pos_of_twoPos_family Λ (Lg H K) hε h0 hd hpos (vecOf (∑ m, x m • σv m))
      (by rw [star_Omega_vecOf, hX])
    change 0 ≤ (qf (Lg H K) (∑ m, x m • σv m)).re at c
    rw [qf_Lg_pauli] at c
    simp only [Complex.mul_re] at c
    norm_num at c
    linarith
  refine ⟨key, fun hH => ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  have hreal : (star x ⬝ᵥ (K *ᵥ x)).im = 0 := hH.im_star_dotProduct_mulVec_self x
  exact Complex.le_def.mpr ⟨by simpa using key x, by simp [hreal]⟩

end

section

open Matrix Complex
open scoped ComplexOrder

/-- Transpose-mixing map `T_e ρ = ((1 + e)/2) ρ + ((1 - e)/2) σx ρᵀ σx`. -/
noncomputable def Tmap (e : ℝ) (ρ : M2) : M2 :=
  (((1 + e) / 2 : ℝ) : ℂ) • ρ + (((1 - e) / 2 : ℝ) : ℂ) • (σx * ρᵀ * σx)

/-- Dephasing map `D_f ρ = ((1 + f)/2) ρ + ((1 - f)/2) σz ρ σz`. -/
noncomputable def Dmap (f : ℝ) (ρ : M2) : M2 :=
  (((1 + f) / 2 : ℝ) : ℂ) • ρ + (((1 - f) / 2 : ℝ) : ℂ) • (σz * ρ * σz)

/-- The family `Λce G g t = D_{exp (-g t)} ∘ T_{exp (-G t)}`. -/
noncomputable def Λce (G g t : ℝ) (ρ : M2) : M2 :=
  Dmap (Real.exp (-(g * t))) (Tmap (Real.exp (-(G * t))) ρ)

theorem σx_conjTranspose : σxᴴ = σx := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [σx, Matrix.conjTranspose_apply]

theorem σz_conjTranspose : σzᴴ = σz := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [σz, Matrix.conjTranspose_apply]

theorem psd_real_smul {X : M2} (hX : X.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • X).PosSemidef :=
  hX.smul (Complex.zero_le_real.mpr hc)

/-- `T_e` is a positive map for `-1 ≤ e ≤ 1`. -/
theorem Tmap_pos {e : ℝ} (h1 : -1 ≤ e) (h2 : e ≤ 1) : IsPos (Tmap e) := by
  intro X hX
  have hT : (σx * Xᵀ * σx).PosSemidef := by
    have := hX.transpose.mul_mul_conjTranspose_same σx
    rwa [σx_conjTranspose] at this
  exact (psd_real_smul hX (by linarith)).add (psd_real_smul hT (by linarith))

/-- `D_f` is a positive map for `-1 ≤ f ≤ 1`. -/
theorem Dmap_pos {f : ℝ} (h1 : -1 ≤ f) (h2 : f ≤ 1) : IsPos (Dmap f) := by
  intro X hX
  have hT : (σz * X * σz).PosSemidef := by
    have := hX.mul_mul_conjTranspose_same σz
    rwa [σz_conjTranspose] at this
  exact (psd_real_smul hX (by linarith)).add (psd_real_smul hT (by linarith))

/-- `Λce G g t` is a positive map for every `G, g ≥ 0` and `t ≥ 0`. -/
theorem Λce_pos {G g t : ℝ} (hG : 0 ≤ G) (hg : 0 ≤ g) (ht : 0 ≤ t) : IsPos (Λce G g t) := by
  intro X hX
  have e1 : Real.exp (-(G * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have e2 : Real.exp (-(g * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have p1 := Real.exp_pos (-(G * t))
  have p2 := Real.exp_pos (-(g * t))
  exact Dmap_pos (by linarith) e2 _ (Tmap_pos (by linarith) e1 _ hX)

/-- Entries of `Λce`. -/
theorem Λce_apply (G g t : ℝ) (ρ : M2) :
    Λce G g t ρ = !![(((1 + Real.exp (-(G * t))) / 2 : ℝ) : ℂ) * ρ 0 0 +
        (((1 - Real.exp (-(G * t))) / 2 : ℝ) : ℂ) * ρ 1 1, (Real.exp (-(g * t)) : ℂ) * ρ 0 1;
      (Real.exp (-(g * t)) : ℂ) * ρ 1 0, (((1 + Real.exp (-(G * t))) / 2 : ℝ) : ℂ) * ρ 1 1 +
        (((1 - Real.exp (-(G * t))) / 2 : ℝ) : ℂ) * ρ 0 0] := by
  ext i j
  simp only [Λce, Dmap, Tmap, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.transpose_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [σx, σz] <;> ring

/-- The generator of `Λce` (its entrywise derivative at `t = 0`, see `Λce_hasDerivAt`):
`Lce ρ = [[-G (ρ₀₀ - ρ₁₁)/2, -g ρ₀₁], [-g ρ₁₀, G (ρ₀₀ - ρ₁₁)/2]]`. -/
noncomputable def LceLin (G g : ℝ) : M2 →ₗ[ℂ] M2 where
  toFun ρ := !![-(G : ℂ) * (ρ 0 0 - ρ 1 1) / 2, -(g : ℂ) * ρ 0 1;
    -(g : ℂ) * ρ 1 0, (G : ℂ) * (ρ 0 0 - ρ 1 1) / 2]
  map_add' ρ τ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c ρ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem LceLin_apply (G g : ℝ) (ρ : M2) (i j : Fin 2) :
    LceLin G g ρ i j = (!![-(G : ℂ) * (ρ 0 0 - ρ 1 1) / 2, -(g : ℂ) * ρ 0 1;
      -(g : ℂ) * ρ 1 0, (G : ℂ) * (ρ 0 0 - ρ 1 1) / 2] : M2) i j := rfl

theorem LceLin_trace (G g : ℝ) (ρ : M2) : (LceLin G g ρ).trace = 0 := by
  rw [trace_two]; simp [LceLin_apply]; ring

theorem Λce_zero (G g : ℝ) (ρ : M2) : Λce G g 0 ρ = ρ := by
  rw [Λce_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Entrywise derivative of `Λce` at every time. -/
theorem Λce_hasDerivAt (G g : ℝ) (ρ : M2) (i j : Fin 2) (t : ℝ) :
    HasDerivAt (fun s => Λce G g s ρ i j)
      ((!![(((-G * Real.exp (-(G * t))) / 2 : ℝ) : ℂ) * (ρ 0 0 - ρ 1 1),
          ((-g * Real.exp (-(g * t)) : ℝ) : ℂ) * ρ 0 1;
        ((-g * Real.exp (-(g * t)) : ℝ) : ℂ) * ρ 1 0,
          (((-G * Real.exp (-(G * t))) / 2 : ℝ) : ℂ) * (ρ 1 1 - ρ 0 0)] : M2) i j) t := by
  have hE : ∀ c : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-(c * s))) (-c * Real.exp (-(c * t))) t := by
    intro c
    have h := ((hasDerivAt_id t).const_mul c).neg.exp
    convert h using 1
    simp; ring
  have hEc : ∀ c : ℝ, HasDerivAt (fun s : ℝ => ((Real.exp (-(c * s)) : ℝ) : ℂ))
      (((-c * Real.exp (-(c * t)) : ℝ) : ℂ)) t := fun c => (hE c).ofReal_comp
  simp only [Λce_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    have h1 := (((hEc G).const_add 1).div_const 2).mul_const (ρ 0 0)
    have h2 := (((hEc G).const_sub 1).div_const 2).mul_const (ρ 1 1)
    convert h1.add h2 using 1
    · funext s; simp only [Pi.add_apply]; push_cast; ring
    · push_cast; ring
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact (hEc g).mul_const (ρ 0 1)
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact (hEc g).mul_const (ρ 1 0)
  · simp only [Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h1 := (((hEc G).const_add 1).div_const 2).mul_const (ρ 1 1)
    have h2 := (((hEc G).const_sub 1).div_const 2).mul_const (ρ 0 0)
    convert h1.add h2 using 1
    · funext s; simp only [Pi.add_apply]; push_cast; ring
    · push_cast; ring

theorem rates_Lce (G g : ℝ) :
    rate σz (LceLin G g) = G ∧ rate σx (LceLin G g) = g ∧ rate σy (LceLin G g) = g := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [rate, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      LceLin_apply]
    simp [σx, σy, σz]
    ring_nf
    try simp [Complex.I_sq]
    try ring_nf

/-- **Positive but not completely positive: complete positivity is sharp for `T₂ ≤ 2 T₁`.**
For `0 ≤ g` and `2 g < G`, the family `Λce G g t` (`t ≥ 0`) consists of positive,
trace-preserving maps starting at the identity (entries in `Λce_apply`: the population
difference is multiplied by `exp (-G t)`, the coherences by `exp (-g t)`), its generator has
rates `rate σz = G` and `rate σx = rate σy = g`, so the mean transverse rate `g` is below
`G / 2`, and for every `ε > 0` some `Λce G g t` with `0 < t < ε` is not `2`-positive (hence not
completely positive). -/
theorem positive_not_CP_counterexample {G g : ℝ} (hg : 0 ≤ g) (hgG : 2 * g < G) :
    (∀ t, 0 ≤ t → IsPos (Λce G g t)) ∧
    (∀ t ρ, (Λce G g t ρ).trace = ρ.trace) ∧
    (∀ ρ, Λce G g 0 ρ = ρ) ∧
    rate σz (LceLin G g) = G ∧ rate σx (LceLin G g) = g ∧ rate σy (LceLin G g) = g ∧
    (rate σx (LceLin G g) + rate σy (LceLin G g)) / 2 < rate σz (LceLin G g) / 2 ∧
    (∀ ε, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ ¬ IsTwoPos (Λce G g t)) := by
  have hG : 0 ≤ G := by linarith
  obtain ⟨rz, rx, ry⟩ := rates_Lce G g
  refine ⟨fun t ht => Λce_pos hG hg ht, ?_, Λce_zero G g, rz, rx, ry, by rw [rz, rx, ry]; linarith,
    ?_⟩
  · intro t ρ
    rw [Λce_apply, trace_two, trace_two]
    simp; ring
  · intro ε hε
    by_contra hcon
    push_neg at hcon
    have hpos : ∀ t, 0 ≤ t → t < ε → IsTwoPos (Λce G g t) := by
      intro t ht0 htε
      rcases ht0.lt_or_eq with h | h
      · exact hcon t h htε
      · subst h
        intro X hX
        have : ampl (Λce G g 0) X = X := by
          ext p q; simp only [ampl, Matrix.of_apply, Λce_zero]
        rw [this]; exact hX
    have h0 : ∀ i j, Λce G g 0 (Eij i j) = Eij i j := fun i j => Λce_zero G g _
    have hd : ∀ i j a b, HasDerivWithinAt (fun t => Λce G g t (Eij i j) a b)
        (LceLin G g (Eij i j) a b) (Set.Ici 0) 0 := by
      intro i j a b
      have := (Λce_hasDerivAt G g (Eij i j) a b 0).hasDerivWithinAt (s := Set.Ici 0)
      convert this using 1
      rw [LceLin_apply]
      fin_cases a <;> fin_cases b <;> simp <;> ring
    have tri := (relaxation_triangle_of_twoPos (Λce G g) (LceLin G g) (LceLin_trace G g) hε h0
      hd hpos).1
    rw [rz, rx, ry] at tri
    linarith

end

section

open Matrix Complex Kronecker
open scoped ComplexOrder MatrixOrder

/-- A `2 × 2` Hermitian matrix with nonnegative diagonal `A, D` and `normSq μ ≤ A D` is
positive semidefinite. -/
theorem psd2 {A D : ℝ} {μ : ℂ} (hA : 0 ≤ A) (hD : 0 ≤ D) (h : Complex.normSq μ ≤ A * D) :
    (!![(A : ℂ), μ; star μ, (D : ℂ)]).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · rw [Complex.normSq_apply] at h
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    refine ⟨?_, by ring⟩
    rcases hA.lt_or_eq with hA' | hA'
    · nlinarith [sq_nonneg (A * (x 0).re + μ.re * (x 1).re - μ.im * (x 1).im),
        sq_nonneg (A * (x 0).im + μ.re * (x 1).im + μ.im * (x 1).re),
        mul_nonneg (sub_nonneg.2 h) (add_nonneg (sq_nonneg (x 1).re) (sq_nonneg (x 1).im)),
        mul_pos hA' hA']
    · subst hA'
      have hm : μ.re = 0 := by nlinarith [sq_nonneg μ.re, sq_nonneg μ.im]
      have hn : μ.im = 0 := by nlinarith [sq_nonneg μ.re, sq_nonneg μ.im]
      rw [hm, hn]
      nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]

/-- Kraus map `ρ ↦ ∑ k, K k ρ (K k)ᴴ`. -/
noncomputable def krausMap {κ : Type*} [Fintype κ] (Kr : κ → M2) (ρ : M2) : M2 :=
  ∑ k, Kr k * ρ * (Kr k)ᴴ

theorem ampl_krausMap {κ : Type*} [Fintype κ] (Kr : κ → M2) {n : Type} [Fintype n]
    [DecidableEq n] (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    ampl (krausMap Kr) X =
      ∑ k, (Kr k ⊗ₖ (1 : Matrix n n ℂ)) * X * (Kr k ⊗ₖ (1 : Matrix n n ℂ))ᴴ := by
  ext p q
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [ampl, krausMap, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Every Kraus map is completely positive. -/
theorem krausMap_isCP {κ : Type*} [Fintype κ] (Kr : κ → M2) : IsCP (krausMap Kr) := by
  intro n _ _ X hX
  rw [ampl_krausMap]
  exact Matrix.posSemidef_sum _ fun k _ => hX.mul_mul_conjTranspose_same _

/-- Phase-covariant qubit map with populations kept with weights `A` (upper level) and `D`
(lower level) and coherence factor `μ`:
`ρ ↦ [[A ρ₀₀ + (1 - D) ρ₁₁, μ ρ₀₁], [conj μ ρ₁₀, (1 - A) ρ₀₀ + D ρ₁₁]]`. -/
noncomputable def pcMap (A D : ℝ) (μ : ℂ) (ρ : M2) : M2 :=
  !![(A : ℂ) * ρ 0 0 + (1 - (D : ℂ)) * ρ 1 1, μ * ρ 0 1;
    star μ * ρ 1 0, (1 - (A : ℂ)) * ρ 0 0 + (D : ℂ) * ρ 1 1]

/-- **Complete positivity of phase-covariant maps.** If `0 ≤ A ≤ 1`, `0 ≤ D ≤ 1` and
`normSq μ ≤ A D`, then `pcMap A D μ` is completely positive (it has four Kraus operators). -/
theorem pcMap_isCP {A D : ℝ} {μ : ℂ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hD0 : 0 ≤ D) (hD1 : D ≤ 1)
    (h : Complex.normSq μ ≤ A * D) : IsCP (pcMap A D μ) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (psd2 hA0 hD0 h).nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  have g00 := congrFun (congrFun hB 0) 0
  have g01 := congrFun (congrFun hB 0) 1
  have g10 := congrFun (congrFun hB 1) 0
  have g11 := congrFun (congrFun hB 1) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at g00 g01 g10 g11
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue] at g00 g01 g10 g11
  simp only [Complex.star_def] at g00 g01 g10 g11
  have sA : ((Real.sqrt (1 - A) : ℝ) : ℂ) * ((Real.sqrt (1 - A) : ℝ) : ℂ) = 1 - (A : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  have sD : ((Real.sqrt (1 - D) : ℝ) : ℂ) * ((Real.sqrt (1 - D) : ℝ) : ℂ) = 1 - (D : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  let Kr : Fin 4 → M2 := ![!![0, 0; ((Real.sqrt (1 - A) : ℝ) : ℂ), 0],
    !![0, ((Real.sqrt (1 - D) : ℝ) : ℂ); 0, 0],
    !![star (B 0 0), 0; 0, star (B 0 1)], !![star (B 1 0), 0; 0, star (B 1 1)]]
  have hK : pcMap A D μ = krausMap Kr := by
    funext ρ
    ext i j
    simp only [krausMap, Matrix.sum_apply, Fin.sum_univ_four, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, pcMap]
    fin_cases i <;> fin_cases j <;> simp [Kr] <;>
      first
      | linear_combination (ρ 0 0) * g00 - (ρ 1 1) * sD
      | linear_combination (ρ 0 1) * g01
      | linear_combination (ρ 1 0) * g10
      | linear_combination (ρ 1 1) * g11 - (ρ 0 0) * sA
  rw [hK]; exact krausMap_isCP Kr

end

section

open Matrix Complex
open scoped ComplexOrder

/-- Upper-level weight `A t = p + (1 - p) exp (-Γ₁ t)`, `p = γu / Γ₁`, `Γ₁ = γd + γu`. -/
noncomputable def pcA (γd γu t : ℝ) : ℝ :=
  γu / (γd + γu) + (1 - γu / (γd + γu)) * Real.exp (-((γd + γu) * t))

/-- Lower-level weight `D t = (1 - p) + p exp (-Γ₁ t)`. -/
noncomputable def pcD (γd γu t : ℝ) : ℝ :=
  (1 - γu / (γd + γu)) + γu / (γd + γu) * Real.exp (-((γd + γu) * t))

/-- Coherence factor `μ t = exp ((-i ω - Γ₂) t)`, `Γ₂ = Γ₁ / 2 + γφ`. -/
noncomputable def pcμ (ω γd γu γφ t : ℝ) : ℂ :=
  Complex.exp ((-I * ω - (((γd + γu) / 2 + γφ : ℝ) : ℂ)) * t)

/-- Explicit phase-covariant evolution map at time `t`. -/
noncomputable def pcEvol (ω γd γu γφ t : ℝ) : M2 → M2 :=
  pcMap (pcA γd γu t) (pcD γd γu t) (pcμ ω γd γu γφ t)

theorem star_pcμ (ω γd γu γφ t : ℝ) :
    star (pcμ ω γd γu γφ t) = Complex.exp ((I * ω - (((γd + γu) / 2 + γφ : ℝ) : ℂ)) * t) := by
  rw [pcμ, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_sub, map_neg, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem pcEvol_zero (ω γd γu γφ : ℝ) (ρ : M2) : pcEvol ω γd γu γφ 0 ρ = ρ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pcEvol, pcMap, pcA, pcD, pcμ]

theorem Lpc_matrix (ω γd γu γφ : ℝ) (ρ : M2) :
    Lpc ω γd γu γφ ρ = !![-(γd : ℂ) * ρ 0 0 + γu * ρ 1 1,
      (-I * ω - ((γd + γu) / 2 + γφ : ℝ)) * ρ 0 1;
      (I * ω - ((γd + γu) / 2 + γφ : ℝ)) * ρ 1 0, (γd : ℂ) * ρ 0 0 - γu * ρ 1 1] := by
  obtain ⟨h00, h11, h01, h10⟩ := Lpc_apply ω γd γu γφ ρ
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, h10]

/-- **The explicit evolution solves the master equation.** If `γd + γu ≠ 0`, then for every
initial matrix `ρ` the entries of `pcEvol ω γd γu γφ t ρ` satisfy
`d/dt (pcEvol t ρ) i j = Lpc (pcEvol t ρ) i j` at every `t` (and `pcEvol 0 ρ = ρ` by
`pcEvol_zero`). -/
theorem pcMap_00 (A D : ℝ) (μ : ℂ) (ρ : M2) :
    pcMap A D μ ρ 0 0 = (A : ℂ) * ρ 0 0 + (1 - (D : ℂ)) * ρ 1 1 := rfl
theorem pcMap_01 (A D : ℝ) (μ : ℂ) (ρ : M2) : pcMap A D μ ρ 0 1 = μ * ρ 0 1 := rfl
theorem pcMap_10 (A D : ℝ) (μ : ℂ) (ρ : M2) : pcMap A D μ ρ 1 0 = star μ * ρ 1 0 := rfl
theorem pcMap_11 (A D : ℝ) (μ : ℂ) (ρ : M2) :
    pcMap A D μ ρ 1 1 = (1 - (A : ℂ)) * ρ 0 0 + (D : ℂ) * ρ 1 1 := rfl

theorem pcEvol_ode (ω γd γu γφ : ℝ) (hΓ : γd + γu ≠ 0) (ρ : M2) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => pcEvol ω γd γu γφ s ρ i j)
      (Lpc ω γd γu γφ (pcEvol ω γd γu γφ t ρ) i j) t := by
  have hE : HasDerivAt (fun s : ℝ => Real.exp (-((γd + γu) * s)))
      (-(γd + γu) * Real.exp (-((γd + γu) * t))) t := by
    have h := ((hasDerivAt_id t).const_mul (γd + γu)).neg.exp
    convert h using 1
    simp; ring
  have hA : HasDerivAt (fun s => ((pcA γd γu s : ℝ) : ℂ))
      ((((1 - γu / (γd + γu)) * (-(γd + γu) * Real.exp (-((γd + γu) * t)))) : ℝ) : ℂ) t := by
    have := ((hE.const_mul (1 - γu / (γd + γu))).const_add (γu / (γd + γu))).ofReal_comp
    simpa [pcA] using this
  have hD : HasDerivAt (fun s => ((pcD γd γu s : ℝ) : ℂ))
      (((γu / (γd + γu) * (-(γd + γu) * Real.exp (-((γd + γu) * t)))) : ℝ) : ℂ) t := by
    have := ((hE.const_mul (γu / (γd + γu))).const_add (1 - γu / (γd + γu))).ofReal_comp
    simpa [pcD] using this
  have hcexp : ∀ c : ℂ, HasDerivAt (fun s : ℝ => Complex.exp (c * s)) (Complex.exp (c * t) * c) t := by
    intro c
    have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul c
    exact h1.cexp
  have iA : (1 - γu / (γd + γu)) * (-(γd + γu) * Real.exp (-((γd + γu) * t))) =
      -γd * pcA γd γu t + γu * (1 - pcA γd γu t) := by
    simp only [pcA]; field_simp; ring
  have iD : -(γu / (γd + γu) * (-(γd + γu) * Real.exp (-((γd + γu) * t)))) =
      -γd * (1 - pcD γd γu t) + γu * pcD γd γu t := by
    simp only [pcD]; field_simp; ring
  have iAc := congrArg (fun r : ℝ => (r : ℂ)) iA
  have iDc := congrArg (fun r : ℝ => (r : ℂ)) iD
  push_cast at iAc iDc
  obtain ⟨L00, L11, L01, L10⟩ := Lpc_apply ω γd γu γφ (pcEvol ω γd γu γφ t ρ)
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [L00]
    simp only [pcEvol, pcMap_00, pcMap_11]
    have h := (hA.mul_const (ρ 0 0)).add ((hD.const_sub 1).mul_const (ρ 1 1))
    convert h using 1
    push_cast
    linear_combination (-(ρ 0 0)) * iAc - (ρ 1 1) * iDc
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    rw [L01]
    simp only [pcEvol, pcMap_01]
    have h := (hcexp ((-I * ω - (((γd + γu) / 2 + γφ : ℝ) : ℂ)))).mul_const (ρ 0 1)
    convert h using 1
    simp only [pcμ]; ring
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    rw [L10]
    simp only [pcEvol, pcMap_10, star_pcμ]
    have h := (hcexp ((I * ω - (((γd + γu) / 2 + γφ : ℝ) : ℂ)))).mul_const (ρ 1 0)
    convert h using 1
    ring
  · simp only [Fin.isValue, Fin.mk_one]
    rw [L11]
    simp only [pcEvol, pcMap_00, pcMap_11]
    have h := ((hA.const_sub 1).mul_const (ρ 0 0)).add (hD.mul_const (ρ 1 1))
    convert h using 1
    push_cast
    linear_combination (ρ 0 0) * iAc + (ρ 1 1) * iDc

/-- The phase-covariant generator as a complex-linear map. -/
noncomputable def LpcLin (ω γd γu γφ : ℝ) : M2 →ₗ[ℂ] M2 where
  toFun := Lpc ω γd γu γφ
  map_add' ρ τ := by
    rw [Lpc_matrix, Lpc_matrix, Lpc_matrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c ρ := by
    rw [Lpc_matrix, Lpc_matrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem LpcLin_apply (ω γd γu γφ : ℝ) (ρ : M2) : LpcLin ω γd γu γφ ρ = Lpc ω γd γu γφ ρ := rfl

theorem trace_Lpc (ω γd γu γφ : ℝ) (ρ : M2) : (Lpc ω γd γu γφ ρ).trace = 0 := by
  rw [trace_two, Lpc_matrix]; simp

/-- Relaxation rates of the phase-covariant generator: `rate σz = Γ₁ = γd + γu`,
`rate σx = rate σy = Γ₂ = Γ₁ / 2 + γφ`. -/
theorem rates_Lpc (ω γd γu γφ : ℝ) :
    rate σz (Lpc ω γd γu γφ) = γd + γu ∧ rate σx (Lpc ω γd γu γφ) = (γd + γu) / 2 + γφ ∧
    rate σy (Lpc ω γd γu γφ) = (γd + γu) / 2 + γφ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [rate, trace_σz_mul, Lpc_matrix]; simp [σz]; ring
  · simp only [rate, trace_σx_mul, Lpc_matrix]; simp [σx]; ring
  · simp only [rate, trace_σy_mul, Lpc_matrix]; simp [σy]; ring_nf

theorem normSq_pcμ (ω γd γu γφ t : ℝ) :
    Complex.normSq (pcμ ω γd γu γφ t) = Real.exp (-(2 * ((γd + γu) / 2 + γφ) * t)) := by
  rw [Complex.normSq_eq_norm_sq, pcμ, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp; ring

/-- **Complete positivity of the phase-covariant semigroup is equivalent to `γφ ≥ 0`.** For
`γd ≥ 0`, `γu ≥ 0` and `γd + γu > 0`: every `pcEvol ω γd γu γφ t` with `t ≥ 0` is completely
positive if and only if `γφ ≥ 0`, equivalently `Γ₂ ≥ Γ₁ / 2` for `Γ₁ = γd + γu` and
`Γ₂ = Γ₁ / 2 + γφ`. -/
theorem pc_CP_iff (ω γd γu γφ : ℝ) (hd : 0 ≤ γd) (hu : 0 ≤ γu) (hΓ : 0 < γd + γu) :
    (∀ t, 0 ≤ t → IsCP (pcEvol ω γd γu γφ t)) ↔ 0 ≤ γφ := by
  constructor
  · intro hcp
    have h0 : ∀ i j, pcEvol ω γd γu γφ 0 (Eij i j) = Eij i j := fun i j => pcEvol_zero _ _ _ _ _
    have hdv : ∀ i j a b, HasDerivWithinAt (fun t => pcEvol ω γd γu γφ t (Eij i j) a b)
        (LpcLin ω γd γu γφ (Eij i j) a b) (Set.Ici 0) 0 := by
      intro i j a b
      have := (pcEvol_ode ω γd γu γφ hΓ.ne' (Eij i j) 0 a b).hasDerivWithinAt (s := Set.Ici 0)
      rwa [pcEvol_zero] at this
    have tri := (relaxation_triangle_of_twoPos (pcEvol ω γd γu γφ) (LpcLin ω γd γu γφ)
      (trace_Lpc ω γd γu γφ) one_pos h0 hdv fun t ht _ => (hcp t ht).isTwoPos).1
    obtain ⟨rz, rx, ry⟩ := rates_Lpc ω γd γu γφ
    change rate σz (Lpc ω γd γu γφ) ≤ rate σx (Lpc ω γd γu γφ) + rate σy (Lpc ω γd γu γφ) at tri
    rw [rz, rx, ry] at tri
    linarith
  · intro hφ t ht
    set Γ := γd + γu with hΓdef
    set p := γu / Γ with hp
    set E := Real.exp (-(Γ * t)) with hEdef
    have hp0 : 0 ≤ p := div_nonneg hu hΓ.le
    have hp1 : p ≤ 1 := by rw [hp, div_le_one hΓ]; linarith
    have hE0 : 0 < E := Real.exp_pos _
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hAe : pcA γd γu t = p + (1 - p) * E := rfl
    have hDe : pcD γd γu t = (1 - p) + p * E := rfl
    refine pcMap_isCP ?_ ?_ ?_ ?_ ?_
    · rw [hAe]; nlinarith
    · rw [hAe]; nlinarith
    · rw [hDe]; nlinarith
    · rw [hDe]; nlinarith
    · rw [normSq_pcμ, hAe, hDe]
      have h1 : Real.exp (-(2 * ((γd + γu) / 2 + γφ) * t)) ≤ E := by
        rw [hEdef]; apply Real.exp_le_exp.mpr; nlinarith
      nlinarith [mul_nonneg (mul_nonneg hp0 (sub_nonneg.2 hp1)) (sq_nonneg (1 - E))]

end

section

open Matrix Complex
open scoped ComplexOrder

/-- **Q-0169 flagship: relaxation time `T₁`, dephasing time `T₂`, and `T₂ ≤ 2 T₁`.**
1. *Closed form (uniqueness).* For arbitrary real `ω, γd, γu, γφ`, every entrywise
   differentiable solution `ρ` of the phase-covariant GKSL equation `ρ' = Lpc ω γd γu γφ ρ`
   keeps its trace, its population difference relaxes as
   `Γ₁ z t - (γu - γd) s₀ = (Γ₁ z 0 - (γu - γd) s₀) exp (-Γ₁ t)` with `Γ₁ = γd + γu`, and its
   coherences evolve as `ρ t 0 1 = ρ 0 0 1 exp (-i ω t) exp (-Γ₂ t)` (and conjugate phase for
   `ρ t 1 0`) with `Γ₂ = Γ₁ / 2 + γφ`.
2. *Existence.* For `γd + γu ≠ 0` the explicit map `pcEvol` solves the equation and starts at
   the identity.
3. *Rates.* The relaxation rates of `Lpc` are `rate σz = Γ₁`, `rate σx = rate σy = Γ₂`.
4. *Times.* `1 / T₂ = 1 / (2 T₁) + γφ`; for `Γ₁ > 0` and `γφ ≥ 0`, `T₂ ≤ 2 T₁`, with equality
   iff `γφ = 0`.
5. *Complete positivity.* For `γd, γu ≥ 0` and `Γ₁ > 0`, every `pcEvol t` with `t ≥ 0` is
   completely positive iff `γφ ≥ 0`.
6. *Universal bound.* For every complex-linear trace-annihilating generator `L` that is the
   entrywise right derivative at `0` of maps `Λ t` with `Λ 0` the identity on matrix units and
   `Λ t` `2`-positive for `0 ≤ t < ε`: `rate σz ≤ rate σx + rate σy` (and cyclically), and if
   `rate σz > 0` then `T₂ ≤ 2 T₁` for `T₁ = 1 / rate σz`, `T₂ = 1 / ((rate σx + rate σy) / 2)`.
7. *General Kossakowski matrix.* For every `H` and every complex `3 × 3` matrix `K`, the GKSL
   generator `Lg H K` is trace-annihilating, its rates are `2 Re (K₀₀ + K₁₁)`,
   `2 Re (K₁₁ + K₂₂)`, `2 Re (K₀₀ + K₂₂)`, and its Choi form on traceless `∑ x m σ_m` is
   `4 (star x ⬝ᵥ K x)`; if `K` is positive semidefinite then `T₂ ≤ 2 T₁` with equality iff
   `K₂₂ = 0`.
8. *Complete positivity forces the Kossakowski form.* If `Lg H K` is the right derivative at
   `0` of a `2`-positive family as in 6, then `Re (star x ⬝ᵥ K x) ≥ 0` for all `x`, and `K` is
   positive semidefinite whenever it is Hermitian.
9. *Positivity is not enough.* For `0 ≤ g`, `2 g < G`, the family `Λce G g t` is positive and
   trace-preserving for `t ≥ 0`, starts at the identity, has rates `G, g, g` (so
   `Γ₂ < Γ₁ / 2`), and for every `ε > 0` some `Λce G g t` with `0 < t < ε` is not
   `2`-positive. -/
theorem Q0169_relaxation_dephasing_t2_le_2t1_complete :
    (∀ (ω γd γu γφ : ℝ) (ρ : ℝ → M2),
      (∀ t i j, HasDerivAt (fun s => ρ s i j) (Lpc ω γd γu γφ (ρ t) i j) t) → ∀ t : ℝ,
      ρ t 0 0 + ρ t 1 1 = ρ 0 0 0 + ρ 0 1 1 ∧
      ((γd + γu : ℝ) : ℂ) * (ρ t 0 0 - ρ t 1 1) - ((γu - γd : ℝ) : ℂ) * (ρ 0 0 0 + ρ 0 1 1) =
        (((γd + γu : ℝ) : ℂ) * (ρ 0 0 0 - ρ 0 1 1) -
          ((γu - γd : ℝ) : ℂ) * (ρ 0 0 0 + ρ 0 1 1)) *
          Complex.exp (-((γd + γu : ℝ) : ℂ) * t) ∧
      ρ t 0 1 = ρ 0 0 1 * Complex.exp (-I * ω * t) *
        Complex.exp (-(((γd + γu) / 2 + γφ : ℝ) : ℂ) * t) ∧
      ρ t 1 0 = ρ 0 1 0 * Complex.exp (I * ω * t) *
        Complex.exp (-(((γd + γu) / 2 + γφ : ℝ) : ℂ) * t)) ∧
    (∀ (ω γd γu γφ : ℝ), γd + γu ≠ 0 → ∀ (ρ : M2) (t : ℝ) (i j : Fin 2),
      HasDerivAt (fun s => pcEvol ω γd γu γφ s ρ i j)
        (Lpc ω γd γu γφ (pcEvol ω γd γu γφ t ρ) i j) t) ∧
    (∀ (ω γd γu γφ : ℝ) (ρ : M2), pcEvol ω γd γu γφ 0 ρ = ρ) ∧
    (∀ ω γd γu γφ : ℝ, rate σz (Lpc ω γd γu γφ) = γd + γu ∧
      rate σx (Lpc ω γd γu γφ) = (γd + γu) / 2 + γφ ∧
      rate σy (Lpc ω γd γu γφ) = (γd + γu) / 2 + γφ) ∧
    (∀ γd γu γφ : ℝ, 1 / T2 γd γu γφ = 1 / (2 * T1 γd γu) + γφ) ∧
    (∀ γd γu γφ : ℝ, 0 < γd + γu → 0 ≤ γφ →
      T2 γd γu γφ ≤ 2 * T1 γd γu ∧ (T2 γd γu γφ = 2 * T1 γd γu ↔ γφ = 0)) ∧
    (∀ ω γd γu γφ : ℝ, 0 ≤ γd → 0 ≤ γu → 0 < γd + γu →
      ((∀ t, 0 ≤ t → IsCP (pcEvol ω γd γu γφ t)) ↔ 0 ≤ γφ)) ∧
    (∀ (Λ : ℝ → M2 → M2) (L : M2 →ₗ[ℂ] M2), (∀ X, (L X).trace = 0) → ∀ ε : ℝ, 0 < ε →
      (∀ i j, Λ 0 (Eij i j) = Eij i j) →
      (∀ i j a b, HasDerivWithinAt (fun t => Λ t (Eij i j) a b) (L (Eij i j) a b)
        (Set.Ici 0) 0) →
      (∀ t, 0 ≤ t → t < ε → IsTwoPos (Λ t)) →
      rate σz L ≤ rate σx L + rate σy L ∧ rate σx L ≤ rate σy L + rate σz L ∧
      rate σy L ≤ rate σz L + rate σx L ∧
      (0 < rate σz L → 1 / ((rate σx L + rate σy L) / 2) ≤ 2 * (1 / rate σz L))) ∧
    (∀ (H : M2) (K : Matrix (Fin 3) (Fin 3) ℂ), (∀ ρ, (Lg H K ρ).trace = 0) ∧
      rate σz (Lg H K) = 2 * (K 0 0 + K 1 1).re ∧ rate σx (Lg H K) = 2 * (K 1 1 + K 2 2).re ∧
      rate σy (Lg H K) = 2 * (K 0 0 + K 2 2).re ∧
      (∀ x : Fin 3 → ℂ, qf (Lg H K) (∑ m, x m • σv m) = 4 * (star x ⬝ᵥ (K *ᵥ x)))) ∧
    (∀ (H : M2) (K : Matrix (Fin 3) (Fin 3) ℂ), K.PosSemidef →
      rate σz (Lg H K) / 2 ≤ (rate σx (Lg H K) + rate σy (Lg H K)) / 2 ∧
      (rate σz (Lg H K) / 2 = (rate σx (Lg H K) + rate σy (Lg H K)) / 2 ↔ K 2 2 = 0) ∧
      (0 < rate σz (Lg H K) →
        1 / ((rate σx (Lg H K) + rate σy (Lg H K)) / 2) ≤ 2 * (1 / rate σz (Lg H K)))) ∧
    (∀ (Λ : ℝ → M2 → M2) (H : M2) (K : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℝ), 0 < ε →
      (∀ i j, Λ 0 (Eij i j) = Eij i j) →
      (∀ i j a b, HasDerivWithinAt (fun t => Λ t (Eij i j) a b) (Lg H K (Eij i j) a b)
        (Set.Ici 0) 0) →
      (∀ t, 0 ≤ t → t < ε → IsTwoPos (Λ t)) →
      (∀ x : Fin 3 → ℂ, 0 ≤ (star x ⬝ᵥ (K *ᵥ x)).re) ∧ (K.IsHermitian → K.PosSemidef)) ∧
    (∀ G g : ℝ, 0 ≤ g → 2 * g < G →
      (∀ t, 0 ≤ t → IsPos (Λce G g t)) ∧ (∀ t ρ, (Λce G g t ρ).trace = ρ.trace) ∧
      (∀ ρ, Λce G g 0 ρ = ρ) ∧
      rate σz (LceLin G g) = G ∧ rate σx (LceLin G g) = g ∧ rate σy (LceLin G g) = g ∧
      (rate σx (LceLin G g) + rate σy (LceLin G g)) / 2 < rate σz (LceLin G g) / 2 ∧
      (∀ ε, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ ¬ IsTwoPos (Λce G g t))) := by
  refine ⟨fun ω γd γu γφ ρ hρ t => pc_closed_form ω γd γu γφ ρ hρ t,
    fun ω γd γu γφ hΓ ρ t i j => pcEvol_ode ω γd γu γφ hΓ ρ t i j,
    fun ω γd γu γφ ρ => pcEvol_zero ω γd γu γφ ρ,
    fun ω γd γu γφ => rates_Lpc ω γd γu γφ,
    fun γd γu γφ => inv_T2_eq γd γu γφ,
    fun γd γu γφ h1 hφ => T2_le_two_T1 γd γu γφ h1 hφ,
    fun ω γd γu γφ hd hu hΓ => pc_CP_iff ω γd γu γφ hd hu hΓ,
    fun Λ L hTP ε hε h0 hd hpos => ?_,
    fun H K => ⟨trace_Lg H K, (rates_Lg H K).1, (rates_Lg H K).2.1, (rates_Lg H K).2.2.1,
      qf_Lg_pauli H K⟩,
    fun H K hK => T2_le_two_T1_Lg H hK,
    fun Λ H K ε hε h0 hd hpos => Kossakowski_nonneg_of_twoPos Λ H K hε h0 hd hpos,
    fun G g hg hgG => positive_not_CP_counterexample hg hgG⟩
  obtain ⟨t1, t2, t3⟩ := relaxation_triangle_of_twoPos Λ L hTP hε h0 hd hpos
  exact ⟨t1, t2, t3, (T2_le_two_T1_of_twoPos Λ L hTP hε h0 hd hpos).2⟩

end

end W21Q0169

namespace W21Q0080

section

open Complex
open scoped InnerProductSpace

/-! ### Abstract Ehrenfest theorem on any complex inner product space -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Ehrenfest identity for an observable.** Let `ψ : ℝ → E` satisfy the Schrödinger
equation `ψ' t = (-(I / ħ)) • H (ψ t)` with `H` symmetric (`⟪H u, v⟫ = ⟪u, H v⟫`), and let
`A` be a linear map with `t ↦ A (ψ t)` differentiable with derivative `A (ψ' t)`. Then
`d/dt ⟪ψ t, A (ψ t)⟫ = (I / ħ) * ⟪ψ t, H (A (ψ t)) - A (H (ψ t))⟫`. -/
theorem ehrenfest_general (H A : E →ₗ[ℂ] E) (ħ : ℝ) (ψ : ℝ → E)
    (hH : ∀ u v, ⟪H u, v⟫_ℂ = ⟪u, H v⟫_ℂ)
    (hψ : ∀ t, HasDerivAt ψ ((-(I / ħ)) • H (ψ t)) t)
    (hA : ∀ t, HasDerivAt (fun s => A (ψ s)) (A ((-(I / ħ)) • H (ψ t))) t) (t : ℝ) :
    HasDerivAt (fun s => ⟪ψ s, A (ψ s)⟫_ℂ)
      ((I / ħ) * ⟪ψ t, H (A (ψ t)) - A (H (ψ t))⟫_ℂ) t := by
  have h := (hψ t).inner ℂ (hA t)
  convert h using 1
  rw [map_smul, inner_smul_right, inner_smul_left, hH, inner_sub_right]
  simp only [map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- **Ehrenfest theorem (abstract form).** Let `H` be symmetric, `ħ ≠ 0`, `ψ` a solution of
`ψ' = (-(I / ħ)) • H ψ`, and `X ψ`, `P ψ` differentiable with derivatives `X ψ'`, `P ψ'`. If
`H (X u) - X (H u) = -(I ħ / m) • P u` and `H (P u) - P (H u) = -(I ħ) • F u` for all `u`, then
`d/dt ⟪ψ, X ψ⟫ = ⟪ψ, P ψ⟫ / m` and `d/dt ⟪ψ, P ψ⟫ = ⟪ψ, F ψ⟫` at every time. -/
theorem ehrenfest_abstract (H X P F : E →ₗ[ℂ] E) (ħ m : ℝ) (hħ : ħ ≠ 0) (ψ : ℝ → E)
    (hH : ∀ u v, ⟪H u, v⟫_ℂ = ⟪u, H v⟫_ℂ)
    (hHX : ∀ u, H (X u) - X (H u) = (-(I * ħ / m)) • P u)
    (hHP : ∀ u, H (P u) - P (H u) = (-(I * ħ)) • F u)
    (hψ : ∀ t, HasDerivAt ψ ((-(I / ħ)) • H (ψ t)) t)
    (hX : ∀ t, HasDerivAt (fun s => X (ψ s)) (X ((-(I / ħ)) • H (ψ t))) t)
    (hP : ∀ t, HasDerivAt (fun s => P (ψ s)) (P ((-(I / ħ)) • H (ψ t))) t) (t : ℝ) :
    HasDerivAt (fun s => ⟪ψ s, X (ψ s)⟫_ℂ) (⟪ψ t, P (ψ t)⟫_ℂ / m) t ∧
    HasDerivAt (fun s => ⟪ψ s, P (ψ s)⟫_ℂ) ⟪ψ t, F (ψ t)⟫_ℂ t := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  refine ⟨?_, ?_⟩
  · convert ehrenfest_general H X ħ ψ hH hψ hX t using 1
    rw [hHX, inner_smul_right]
    by_cases hm : (m : ℂ) = 0
    · simp [hm]
    · field_simp
      ring_nf
      rw [Complex.I_sq]; ring
  · convert ehrenfest_general H P ħ ψ hH hψ hP t using 1
    rw [hHP, inner_smul_right]
    field_simp
    ring_nf
    rw [Complex.I_sq]; ring

/-- **Commutators from the canonical relation.** Assume `m ≠ 0` and, for all `u`,
`X (P u) - P (X u) = (I ħ) • u`, `V (X u) = X (V u)` and `V (P u) - P (V u) = (I ħ) • G u`
(`G` plays the potential gradient). For `H u = (1 / (2 m)) • P (P u) + V u` (written out in the
statement): `H (X u) - X (H u) = -(I ħ / m) • P u` and `H (P u) - P (H u) = -(I ħ) • (-G u)`. -/
theorem commutators_of_ccr (X P V G : E →ₗ[ℂ] E) (ħ m : ℝ) (hm : m ≠ 0)
    (hXP : ∀ u, X (P u) - P (X u) = (I * ħ) • u) (hVX : ∀ u, V (X u) = X (V u))
    (hVP : ∀ u, V (P u) - P (V u) = (I * ħ) • G u) :
    (∀ u, ((1 / (2 * m) : ℂ) • P (P (X u)) + V (X u)) -
        X ((1 / (2 * m) : ℂ) • P (P u) + V u) = (-(I * ħ / m)) • P u) ∧
    (∀ u, ((1 / (2 * m) : ℂ) • P (P (P u)) + V (P u)) -
        P ((1 / (2 * m) : ℂ) • P (P u) + V u) = (-(I * ħ)) • (-G u)) := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have h1 : P (X u) = X (P u) - (I * ħ) • u := by rw [← hXP u]; abel
    have h2 : P (X (P u)) = X (P (P u)) - (I * ħ) • P u := by rw [← hXP (P u)]; abel
    rw [map_add, map_smul, hVX, h1, map_sub, map_smul, h2]
    rw [smul_sub, smul_sub, smul_smul]
    have hc : (-(I * ħ / m) : ℂ) = -(1 / (2 * m) * (I * ħ)) + -(1 / (2 * m) * (I * ħ)) := by
      field_simp; ring
    rw [hc, add_smul, neg_smul]
    abel
  · have : V (P u) = P (V u) + (I * ħ) • G u := by rw [← hVP u]; abel
    rw [map_add, map_smul, this]
    simp only [smul_neg, neg_smul, neg_neg]
    abel

end Abstract

/-! ### Pointwise canonical relations for the concrete operators on functions of `x` -/

/-- Canonical commutator on functions: for `ψ` with derivative `ψ'` at `x`, the product
`x ψ` has derivative `ψ + x ψ'`, so `x (-I ħ ψ') - (-I ħ) (x ψ)' = I ħ ψ`. -/
theorem ccr_pointwise (ħ : ℝ) (ψ : ℝ → ℂ) (ψ' : ℂ) (x : ℝ) (hψ : HasDerivAt ψ ψ' x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) * ψ y) (ψ x + x * ψ') x ∧
    (x : ℂ) * (-(I * ħ) * ψ') - (-(I * ħ)) * (ψ x + x * ψ') = (I * ħ) * ψ x := by
  refine ⟨?_, by ring⟩
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  convert h1.mul hψ using 1; ring

/-- Potential-momentum commutator on functions: `V (-I ħ ψ') - (-I ħ) (V ψ)' = I ħ V' ψ`. -/
theorem potential_momentum_pointwise (ħ : ℝ) (V : ℝ → ℝ) (V' : ℝ) (ψ : ℝ → ℂ) (ψ' : ℂ) (x : ℝ)
    (hV : HasDerivAt V V' x) (hψ : HasDerivAt ψ ψ' x) :
    HasDerivAt (fun y => (V y : ℂ) * ψ y) (V' * ψ x + V x * ψ') x ∧
    (V x : ℂ) * (-(I * ħ) * ψ') - (-(I * ħ)) * (V' * ψ x + V x * ψ') = (I * ħ) * (V' * ψ x) := by
  refine ⟨hV.ofReal_comp.mul hψ, by ring⟩

end

section

open MeasureTheory

/-- **Second-order Taylor bound.** If `F'` is the derivative of `F` and `F''` that of `F'`
everywhere on `ℝ`, and `|F'' y| ≤ M` for all `y`, then
`|F x - F a - F' a * (x - a)| ≤ M / 2 * (x - a) ^ 2` for all `a, x`. -/
theorem taylor2_bound {F F' F'' : ℝ → ℝ} {M : ℝ} (hF : ∀ y, HasDerivAt F (F' y) y)
    (hF' : ∀ y, HasDerivAt F' (F'' y) y) (hM : ∀ y, |F'' y| ≤ M) (a x : ℝ) :
    |F x - F a - F' a * (x - a)| ≤ M / 2 * (x - a) ^ 2 := by
  have hlip : ∀ c, |F' c - F' a| ≤ M * |c - a| := by
    intro c
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F') (f' := F'')
      (s := Set.univ) (C := M) (fun y _ => (hF' y).hasDerivWithinAt)
      (fun y _ => by rw [Real.norm_eq_abs]; exact hM y) convex_univ (Set.mem_univ a)
      (Set.mem_univ c)
    simpa [Real.norm_eq_abs] using this
  set g : ℝ → ℝ := fun y => F y - F a - F' a * (y - a) with hg
  have hgd : ∀ y, HasDerivAt g (F' y - F' a) y := by
    intro y
    have := ((hF y).sub_const (F a)).sub (((hasDerivAt_id y).sub_const a).const_mul (F' a))
    simpa [hg] using this
  have hhd : ∀ y, HasDerivAt (fun y => (y - a) ^ 2) (2 * (y - a)) y := by
    intro y
    have := ((hasDerivAt_id y).sub_const a).pow 2
    simpa using this
  have key : ∀ c, g x * (2 * (c - a)) = (x - a) ^ 2 * (F' c - F' a) →
      |g x| ≤ M / 2 * (x - a) ^ 2 ∨ c = a := by
    intro c hc
    by_cases hca : c = a
    · exact Or.inr hca
    left
    have hpos : 0 < |c - a| := abs_pos.mpr (sub_ne_zero.mpr hca)
    have h1 : |g x| * (2 * |c - a|) = (x - a) ^ 2 * |F' c - F' a| := by
      have := congrArg abs hc
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (x - a))] at this
      simpa [abs_two] using this
    have h2 : (x - a) ^ 2 * |F' c - F' a| ≤ (x - a) ^ 2 * (M * |c - a|) :=
      mul_le_mul_of_nonneg_left (hlip c) (sq_nonneg _)
    nlinarith
  rcases lt_trichotomy a x with hax | hax | hax
  · obtain ⟨c, hc, hceq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun y => (y - a) ^ 2)
      (fun y => 2 * (y - a)) hax (by fun_prop) (fun y _ => hhd y) g (fun y => F' y - F' a)
      (fun y _ => (hgd y).continuousAt.continuousWithinAt) (fun y _ => hgd y)
    have hga : g a = 0 := by simp [hg]
    rw [hga, sub_zero, sub_self] at hceq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hceq
    rcases key c hceq with h | h
    · exact h
    · exact absurd h (ne_of_gt hc.1)
  · subst hax; simp
  · obtain ⟨c, hc, hceq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun y => (y - a) ^ 2)
      (fun y => 2 * (y - a)) hax (by fun_prop) (fun y _ => hhd y) g (fun y => F' y - F' a)
      (fun y _ => (hgd y).continuousAt.continuousWithinAt) (fun y _ => hgd y)
    have hga : g a = 0 := by simp only [hg]; ring
    rw [hga, sub_self] at hceq
    have hc2 : g x * (2 * (c - a)) = (x - a) ^ 2 * (F' c - F' a) := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub] at hceq
      linarith
    rcases key c hc2 with h | h
    · exact h
    · exact absurd h (ne_of_lt hc.2)

/-- **Quantitative slowly-varying-force bound (probability density on `ℝ`).** Let `ρ ≥ 0` be
integrable with `∫ ρ = 1`, with `x ρ`, `x² ρ` and `F ρ` integrable, and let `F` satisfy the
hypotheses of `taylor2_bound` with `|F''| ≤ M`. With mean `x̄ = ∫ x ρ`:
`|∫ F ρ - F x̄| ≤ (M / 2) * ∫ (x - x̄)² ρ`. -/
theorem force_average_bound {ρ F F' F'' : ℝ → ℝ} {M : ℝ} (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρ : Integrable ρ) (hρ1 : ∫ x, ρ x = 1) (hxρ : Integrable fun x => x * ρ x)
    (hx2ρ : Integrable fun x => x ^ 2 * ρ x) (hFρ : Integrable fun x => F x * ρ x)
    (hF : ∀ y, HasDerivAt F (F' y) y) (hF' : ∀ y, HasDerivAt F' (F'' y) y)
    (hM : ∀ y, |F'' y| ≤ M) :
    |(∫ x, F x * ρ x) - F (∫ x, x * ρ x)| ≤
      M / 2 * ∫ x, (x - ∫ y, y * ρ y) ^ 2 * ρ x := by
  set a := ∫ y, y * ρ y with ha
  have hrem : Integrable fun x => (F x - F a - F' a * (x - a)) * ρ x := by
    have e : (fun x => (F x - F a - F' a * (x - a)) * ρ x) =
        fun x => F x * ρ x - (F a - F' a * a) * ρ x - F' a * (x * ρ x) := by
      funext x; ring
    rw [e]
    exact (hFρ.sub (hρ.const_mul _)).sub (hxρ.const_mul _)
  have hsq : Integrable fun x => (x - a) ^ 2 * ρ x := by
    have e : (fun x => (x - a) ^ 2 * ρ x) = fun x => x ^ 2 * ρ x - (2 * a) * (x * ρ x) +
        a ^ 2 * ρ x := by
      funext x; ring
    rw [e]
    exact (hx2ρ.sub (hxρ.const_mul _)).add (hρ.const_mul _)
  have hid : (∫ x, F x * ρ x) - F a = ∫ x, (F x - F a - F' a * (x - a)) * ρ x := by
    have e : (fun x => (F x - F a - F' a * (x - a)) * ρ x) =
        fun x => F x * ρ x - ((F a - F' a * a) * ρ x + F' a * (x * ρ x)) := by
      funext x; ring
    have h2 : Integrable fun x => (F a - F' a * a) * ρ x + F' a * (x * ρ x) :=
      (hρ.const_mul _).add (hxρ.const_mul _)
    rw [e, integral_sub hFρ h2, integral_add (hρ.const_mul _) (hxρ.const_mul _),
      integral_const_mul, integral_const_mul, hρ1, ← ha]
    ring
  rw [hid]
  calc |∫ x, (F x - F a - F' a * (x - a)) * ρ x|
      ≤ ∫ x, |(F x - F a - F' a * (x - a)) * ρ x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, M / 2 * ((x - a) ^ 2 * ρ x) := by
        refine integral_mono hrem.abs (hsq.const_mul _) fun x => ?_
        rw [abs_mul, abs_of_nonneg (hρ0 x), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (taylor2_bound hF hF' hM a x) (hρ0 x)
    _ = M / 2 * ∫ x, (x - a) ^ 2 * ρ x := integral_const_mul _ _

/-- **Exact closure for affine forces.** For `F x = α x + β` (the force of every quadratic
potential `V x = -(α/2) x² - β x + c`), `∫ F ρ = F (∫ x ρ)` whenever `ρ` and `x ρ` are
integrable and `∫ ρ = 1`. -/
theorem affine_force_exact {ρ : ℝ → ℝ} (hρ : Integrable ρ) (hρ1 : ∫ x, ρ x = 1)
    (hxρ : Integrable fun x => x * ρ x) (α β : ℝ) :
    ∫ x, (α * x + β) * ρ x = α * (∫ x, x * ρ x) + β := by
  have e : (fun x => (α * x + β) * ρ x) = fun x => α * (x * ρ x) + β * ρ x := by
    funext x; ring
  rw [e, integral_add (hxρ.const_mul _) (hρ.const_mul _), integral_const_mul,
    integral_const_mul, hρ1, mul_one]

/-- **Slowly-varying-force bound for any probability measure on any real Banach space.**
Let `μ` be a probability measure on a complete real normed space `E` with `y ↦ y` integrable,
mean `ȳ = ∫ y ∂μ`, `F : E → E'` integrable, `y ↦ ‖y - ȳ‖²` integrable, and suppose `F` stays
within `(M/2) ‖y - ȳ‖²` of its tangent `y ↦ F ȳ + L (y - ȳ)` (`L` continuous linear). Then
`‖∫ F ∂μ - F ȳ‖ ≤ (M/2) ∫ ‖y - ȳ‖² ∂μ`. -/
theorem force_average_bound_measure {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] (μ : Measure E) [IsProbabilityMeasure μ] (F : E → E') (L : E →L[ℝ] E')
    (M : ℝ) (hid : Integrable (fun y => y) μ) (hF : Integrable F μ)
    (hsq : Integrable (fun y => ‖y - ∫ z, z ∂μ‖ ^ 2) μ)
    (hT : ∀ y, ‖F y - F (∫ z, z ∂μ) - L (y - ∫ z, z ∂μ)‖ ≤ M / 2 * ‖y - ∫ z, z ∂μ‖ ^ 2) :
    ‖(∫ y, F y ∂μ) - F (∫ z, z ∂μ)‖ ≤ M / 2 * ∫ y, ‖y - ∫ z, z ∂μ‖ ^ 2 ∂μ := by
  set a := ∫ z, z ∂μ with ha
  have hc : Integrable (fun y => y - a) μ := hid.sub (integrable_const a)
  have hL : Integrable (fun y => L (y - a)) μ := L.integrable_comp hc
  have hrem : Integrable (fun y => F y - F a - L (y - a)) μ :=
    (hF.sub (integrable_const (F a))).sub hL
  have hLint : ∫ y, L (y - a) ∂μ = 0 := by
    rw [L.integral_comp_comm hc, integral_sub hid (integrable_const a), integral_const,
      ← ha]
    simp
  have hFa : Integrable (fun y => F y - F a) μ := hF.sub (integrable_const (F a))
  have hid' : (∫ y, F y ∂μ) - F a = ∫ y, (F y - F a - L (y - a)) ∂μ := by
    rw [integral_sub hFa hL, hLint, sub_zero, integral_sub hF (integrable_const (F a)),
      integral_const]
    simp
  rw [hid']
  calc ‖∫ y, (F y - F a - L (y - a)) ∂μ‖ ≤ ∫ y, ‖F y - F a - L (y - a)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, M / 2 * ‖y - a‖ ^ 2 ∂μ := integral_mono hrem.norm (hsq.const_mul _) hT
    _ = M / 2 * ∫ y, ‖y - a‖ ^ 2 ∂μ := integral_const_mul _ _

end

section

open MeasureTheory Complex Filter Topology

/-- Hypotheses on a wave function `ψ t x` on the line solving the Schrödinger equation
`I ħ ∂ₜψ = -(ħ² / (2 m)) ∂ₓ²ψ + V ψ`, written as
`ψt = I (ħ / (2 m)) ψxx - I (1 / ħ) V ψ`, with spatial derivatives `ψx, ψxx, ψxxx`, time
derivatives `ψt, ψxt`, equality of mixed partials (`ψt t` has `x`-derivative `ψxt t`),
potential `V` with derivative `V'`, integrability of the densities used below at every time,
and locally uniform integrable bounds on the time derivatives of the position and current
densities (the hypotheses of differentiation under the integral sign). -/
structure TameSolution (ħ m : ℝ) (V V' : ℝ → ℝ) (ψ ψx ψxx ψxxx ψt ψxt : ℝ → ℝ → ℂ) : Prop where
  hV : ∀ x, HasDerivAt V (V' x) x
  dx : ∀ t x, HasDerivAt (ψ t) (ψx t x) x
  dxx : ∀ t x, HasDerivAt (ψx t) (ψxx t x) x
  dxxx : ∀ t x, HasDerivAt (ψxx t) (ψxxx t x) x
  dt : ∀ t x, HasDerivAt (fun s => ψ s x) (ψt t x) t
  dxt : ∀ t x, HasDerivAt (fun s => ψx s x) (ψxt t x) t
  mixed : ∀ t x, HasDerivAt (ψt t) (ψxt t x) x
  schr : ∀ t x, ψt t x = I * ((ħ / (2 * m) : ℝ) : ℂ) * ψxx t x -
    I * ((1 / ħ : ℝ) : ℂ) * (V x : ℂ) * ψ t x
  int_xρ : ∀ t, Integrable fun x => x * Complex.normSq (ψ t x)
  int_j : ∀ t, Integrable fun x => (star (ψ t x) * ψx t x).im
  int_xj : ∀ t, Integrable fun x => x * (star (ψ t x) * ψx t x).im
  int_G : ∀ t, Integrable fun x => (star (ψ t x) * ψxx t x).re - Complex.normSq (ψx t x)
  int_Vρ : ∀ t, Integrable fun x => V' x * Complex.normSq (ψ t x)
  dom_x : ∀ t, ∃ ε > 0, ∃ b : ℝ → ℝ, Integrable b ∧ ∀ x, ∀ s ∈ Metric.ball t ε,
    |x * (2 * (star (ψ s x) * ψt s x).re)| ≤ b x
  dom_p : ∀ t, ∃ ε > 0, ∃ b : ℝ → ℝ, Integrable b ∧ ∀ x, ∀ s ∈ Metric.ball t ε,
    |(star (ψt s x) * ψx s x + star (ψ s x) * ψxt s x).im| ≤ b x

/-- Position expectation `⟨x⟩ (t) = ∫ x |ψ t x|² dx`. -/
noncomputable def posExp (ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ := ∫ x, x * Complex.normSq (ψ t x)

/-- Momentum expectation `⟨p⟩ (t) = ħ ∫ Im (conj ψ ∂ₓψ) dx`, which is
`∫ Re (conj ψ (-I ħ ∂ₓψ)) dx` (see `momentum_density`). -/
noncomputable def momExp (ħ : ℝ) (ψ ψx : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  ħ * ∫ x, (star (ψ t x) * ψx t x).im

/-- Force expectation `⟨F⟩ (t) = ∫ (-V' x) |ψ t x|² dx`. -/
noncomputable def forceExp (V' : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ x, -V' x * Complex.normSq (ψ t x)

/-- The momentum density: `Re (conj a * (-I ħ b)) = ħ * Im (conj a * b)`. -/
theorem momentum_density (ħ : ℝ) (a b : ℂ) :
    (star a * (-(I * ħ) * b)).re = ħ * (star a * b).im := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem hasDerivAt_re' {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t := by
  simpa using (Complex.reCLM : ℂ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_im' {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t := by
  simpa using (Complex.imCLM : ℂ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem normSq_eq_re (z : ℂ) : Complex.normSq z = (star z * z).re := by
  simp [Complex.normSq_apply, Complex.mul_re]

theorem hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => Complex.normSq (f s)) (2 * (star (f t) * f').re) t := by
  have h2 := hasDerivAt_re' (h.star.mul h)
  convert h2 using 1
  · funext s; exact normSq_eq_re _
  · simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring

theorem hasDerivAt_star_mul {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => star (f s) * g s) (star f' * g t + star (f t) * g') t :=
  hf.star.mul hg

/-- Pointwise algebra for the position rate. -/
theorem pos_rate_alg (κ l v : ℝ) (a c : ℂ) :
    2 * (star a * (I * (κ : ℂ) * c - I * (l : ℂ) * (v : ℂ) * a)).re =
      -(2 * κ) * (star a * c).im := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Pointwise algebra for the momentum rate. -/
theorem mom_rate_alg (κ l v v' : ℝ) (a b c d : ℂ) :
    (star (I * (κ : ℂ) * c - I * (l : ℂ) * (v : ℂ) * a) * b +
        star a * (I * (κ : ℂ) * d - I * (l : ℂ) * ((v' : ℂ) * a + (v : ℂ) * b))).im =
      κ * ((star b * c + star a * d).re - 2 * (star b * c).re) -
        l * (v' * Complex.normSq a) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, map_sub, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.normSq_apply, Complex.neg_re, Complex.neg_im]
  ring

variable {ħ m : ℝ} {V V' : ℝ → ℝ} {ψ ψx ψxx ψxxx ψt ψxt : ℝ → ℝ → ℂ}

theorem TameSolution.cont (S : TameSolution ħ m V V' ψ ψx ψxx ψxxx ψt ψxt) (t : ℝ) :
    Continuous (ψ t) ∧ Continuous (ψx t) ∧ Continuous (ψxx t) ∧ Continuous (ψt t) :=
  ⟨continuous_iff_continuousAt.2 fun x => (S.dx t x).continuousAt,
    continuous_iff_continuousAt.2 fun x => (S.dxx t x).continuousAt,
    continuous_iff_continuousAt.2 fun x => (S.dxxx t x).continuousAt,
    continuous_iff_continuousAt.2 fun x => (S.mixed t x).continuousAt⟩

/-- `ψxt` from the Schrödinger equation and equality of mixed partials. -/
theorem TameSolution.ψxt_eq (S : TameSolution ħ m V V' ψ ψx ψxx ψxxx ψt ψxt) (t x : ℝ) :
    ψxt t x = I * ((ħ / (2 * m) : ℝ) : ℂ) * ψxxx t x -
      I * ((1 / ħ : ℝ) : ℂ) * ((V' x : ℂ) * ψ t x + (V x : ℂ) * ψx t x) := by
  have hfun : ψt t = fun y => I * ((ħ / (2 * m) : ℝ) : ℂ) * ψxx t y -
      I * ((1 / ħ : ℝ) : ℂ) * (V y : ℂ) * ψ t y := funext fun y => S.schr t y
  have h := S.mixed t x
  rw [hfun] at h
  have h2 : HasDerivAt (fun y => I * ((ħ / (2 * m) : ℝ) : ℂ) * ψxx t y -
      I * ((1 / ħ : ℝ) : ℂ) * (V y : ℂ) * ψ t y)
      (I * ((ħ / (2 * m) : ℝ) : ℂ) * ψxxx t x -
        I * ((1 / ħ : ℝ) : ℂ) * ((V' x : ℂ) * ψ t x + (V x : ℂ) * ψx t x)) x := by
    have hV := (S.hV x).ofReal_comp
    have := ((S.dxxx t x).const_mul (I * ((ħ / (2 * m) : ℝ) : ℂ))).sub
      ((hV.mul (S.dx t x)).const_mul (I * ((1 / ħ : ℝ) : ℂ)))
    convert this using 1
    funext y; simp only [Pi.sub_apply, Pi.mul_apply]; ring
  exact h.unique h2

/-- **Ehrenfest identity for the position: `d⟨x⟩/dt = ⟨p⟩ / m`.** -/
theorem ehrenfest_position (S : TameSolution ħ m V V' ψ ψx ψxx ψxxx ψt ψxt) (hħ : ħ ≠ 0)
    (hm : m ≠ 0) (t : ℝ) :
    HasDerivAt (posExp ψ) (momExp ħ ψ ψx t / m) t := by
  obtain ⟨ε, hε, b, hb, hbound⟩ := S.dom_x t
  obtain ⟨cψ, cψx, -, cψt⟩ := S.cont t
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x => x * Complex.normSq (ψ s x)) volume :=
    Eventually.of_forall fun s =>
      (continuous_id.mul (Complex.continuous_normSq.comp (S.cont s).1)).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (fun x => x * (2 * (star (ψ t x) * ψt t x).re)) volume :=
    (continuous_id.mul (continuous_const.mul (Complex.continuous_re.comp
      ((continuous_star.comp cψ).mul cψt)))).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => x * Complex.normSq (ψ s x))
    (F' := fun s x => x * (2 * (star (ψ s x) * ψt s x).re)) (x₀ := t) (bound := b) hε hmeas
    (S.int_xρ t) hmeas' (ae_of_all _ fun x s hs => by
      rw [Real.norm_eq_abs]; exact hbound x s hs) hb
    (ae_of_all _ fun x s _ => (hasDerivAt_normSq (S.dt s x)).const_mul x)
  obtain ⟨hint, hder⟩ := key
  -- the time derivative of the density is minus the derivative of the current
  set κ := ħ / (2 * m) with hκ
  have hpt : ∀ x, x * (2 * (star (ψ t x) * ψt t x).re) =
      -(2 * κ) * (x * (star (ψ t x) * ψxx t x).im) := by
    intro x; rw [S.schr t x, pos_rate_alg]; ring
  have hj : ∀ x, HasDerivAt (fun y => (star (ψ t y) * ψx t y).im)
      ((star (ψ t x) * ψxx t x).im) x := by
    intro x
    have := hasDerivAt_im' (hasDerivAt_star_mul (S.dx t x) (S.dxx t x))
    convert this using 1
    simp only [Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  have hκ0 : κ ≠ 0 := by rw [hκ]; exact div_ne_zero hħ (mul_ne_zero two_ne_zero hm)
  have hxjx : Integrable fun x => x * (star (ψ t x) * ψxx t x).im := by
    have e : (fun x => x * (star (ψ t x) * ψxx t x).im) =
        fun x => (-(2 * κ))⁻¹ * (x * (2 * (star (ψ t x) * ψt t x).re)) := by
      funext x; rw [hpt x]; field_simp
    rw [e]; exact hint.const_mul _
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ => x)
    (u' := fun _ => (1 : ℝ)) (v := fun y => (star (ψ t y) * ψx t y).im)
    (v' := fun y => (star (ψ t y) * ψxx t y).im) (fun x => hasDerivAt_id x) hj hxjx
    ((S.int_j t).congr (ae_of_all _ fun x => by simp)) (S.int_xj t)
  simp only [one_mul] at hibp
  have hval : (∫ x, x * (2 * (star (ψ t x) * ψt t x).re)) = momExp ħ ψ ψx t / m := by
    simp_rw [hpt]
    rw [integral_const_mul, hibp, momExp, hκ]
    field_simp
  rw [← hval]
  exact hder

/-- **Ehrenfest identity for the momentum: `d⟨p⟩/dt = ⟨F⟩ = ⟨-V'⟩`.** -/
theorem ehrenfest_momentum (S : TameSolution ħ m V V' ψ ψx ψxx ψxxx ψt ψxt) (hħ : ħ ≠ 0)
    (hm : m ≠ 0) (t : ℝ) :
    HasDerivAt (momExp ħ ψ ψx) (forceExp V' ψ t) t := by
  obtain ⟨ε, hε, b, hb, hbound⟩ := S.dom_p t
  obtain ⟨cψ, cψx, -, cψt⟩ := S.cont t
  have hxt : Measurable (ψxt t) := by
    have : ψxt t = deriv (ψt t) := funext fun x => ((S.mixed t x).deriv).symm
    rw [this]; exact measurable_deriv _
  have hmeas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun x => (star (ψ s x) * ψx s x).im) volume :=
    Eventually.of_forall fun s => (Complex.continuous_im.comp
      ((continuous_star.comp (S.cont s).1).mul (S.cont s).2.1)).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable
      (fun x => (star (ψt t x) * ψx t x + star (ψ t x) * ψxt t x).im) volume :=
    (Complex.measurable_im.comp ((((continuous_star.comp cψt).measurable).mul
      cψx.measurable).add (((continuous_star.comp cψ).measurable).mul hxt))).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => (star (ψ s x) * ψx s x).im)
    (F' := fun s x => (star (ψt s x) * ψx s x + star (ψ s x) * ψxt s x).im) (x₀ := t)
    (bound := b) hε hmeas (S.int_j t) hmeas' (ae_of_all _ fun x s hs => by
      rw [Real.norm_eq_abs]; exact hbound x s hs) hb
    (ae_of_all _ fun x s _ => hasDerivAt_im' (hasDerivAt_star_mul (S.dt s x) (S.dxt s x)))
  obtain ⟨hint, hder⟩ := key
  set κ := ħ / (2 * m) with hκ
  set l := 1 / ħ with hl
  set Gd : ℝ → ℝ := fun x => (star (ψx t x) * ψxx t x + star (ψ t x) * ψxxx t x).re -
    2 * (star (ψx t x) * ψxx t x).re with hGd
  have hpt : ∀ x, (star (ψt t x) * ψx t x + star (ψ t x) * ψxt t x).im =
      κ * Gd x - l * (V' x * Complex.normSq (ψ t x)) := by
    intro x; rw [S.schr t x, S.ψxt_eq t x, mom_rate_alg]
  have hG : ∀ x, HasDerivAt (fun y => (star (ψ t y) * ψxx t y).re - Complex.normSq (ψx t y))
      (Gd x) x := by
    intro x
    exact (hasDerivAt_re' (hasDerivAt_star_mul (S.dx t x) (S.dxxx t x))).sub
      (hasDerivAt_normSq (S.dxx t x))
  have hκ0 : κ ≠ 0 := by rw [hκ]; exact div_ne_zero hħ (mul_ne_zero two_ne_zero hm)
  have hGdint : Integrable Gd := by
    have e : Gd = fun x => κ⁻¹ * ((star (ψt t x) * ψx t x + star (ψ t x) * ψxt t x).im +
        l * (V' x * Complex.normSq (ψ t x))) := by
      funext x; rw [hpt x]; field_simp; ring
    rw [e]
    exact (hint.add ((S.int_Vρ t).const_mul l)).const_mul _
  have hG0 : ∫ x, Gd x = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hG hGdint (S.int_G t)
  have hval : ħ * (∫ x, (star (ψt t x) * ψx t x + star (ψ t x) * ψxt t x).im) =
      forceExp V' ψ t := by
    simp_rw [hpt]
    rw [integral_sub (hGdint.const_mul κ) ((S.int_Vρ t).const_mul l), integral_const_mul,
      integral_const_mul, hG0, forceExp]
    simp_rw [neg_mul]
    rw [integral_neg, hl]
    field_simp
    ring
  rw [← hval]
  exact hder.const_mul ħ

/-- **Newton's equation for the mean position: `m d²⟨x⟩/dt² = ⟨F⟩`.** Under
`TameSolution` with `ħ ≠ 0`, `m ≠ 0`, the derivative of `⟨x⟩` is `⟨p⟩ / m` and the derivative
of `d⟨x⟩/dt` is `⟨F⟩ / m` at every time. -/
theorem ehrenfest_newton (S : TameSolution ħ m V V' ψ ψx ψxx ψxxx ψt ψxt) (hħ : ħ ≠ 0)
    (hm : m ≠ 0) (t : ℝ) :
    deriv (posExp ψ) t = momExp ħ ψ ψx t / m ∧
    HasDerivAt (deriv (posExp ψ)) (forceExp V' ψ t / m) t := by
  have h : deriv (posExp ψ) = fun s => momExp ħ ψ ψx s / m :=
    funext fun s => (ehrenfest_position S hħ hm s).deriv
  refine ⟨by rw [h], ?_⟩
  rw [h]; exact (ehrenfest_momentum S hħ hm t).div_const m

/-- **Quantitative classical limit for a normalized packet.** If at time `t` the density
`|ψ t x|²` is integrable with total `1`, `x² |ψ t x|²` is integrable, and the force
`F = -V'` has derivatives `F'`, `F''` with `|F''| ≤ M`, then
`|⟨F⟩ (t) - F (⟨x⟩ (t))| ≤ (M / 2) * ∫ (x - ⟨x⟩)² |ψ t x|² dx`. -/
theorem ehrenfest_classical_limit (S : TameSolution ħ m V V' ψ ψx ψxx ψxxx ψt ψxt) (t : ℝ)
    (hρ : Integrable fun x => Complex.normSq (ψ t x)) (hnorm : ∫ x, Complex.normSq (ψ t x) = 1)
    (hx2 : Integrable fun x => x ^ 2 * Complex.normSq (ψ t x))
    {F F' F'' : ℝ → ℝ} {M : ℝ} (hFV : ∀ x, F x = -V' x) (hF : ∀ y, HasDerivAt F (F' y) y)
    (hF' : ∀ y, HasDerivAt F' (F'' y) y) (hM : ∀ y, |F'' y| ≤ M) :
    |forceExp V' ψ t - F (posExp ψ t)| ≤
      M / 2 * ∫ x, (x - posExp ψ t) ^ 2 * Complex.normSq (ψ t x) := by
  have hFρ : Integrable fun x => F x * Complex.normSq (ψ t x) := by
    simp_rw [hFV, neg_mul]; exact (S.int_Vρ t).neg
  have := force_average_bound (ρ := fun x => Complex.normSq (ψ t x)) (fun x => Complex.normSq_nonneg _)
    hρ hnorm (S.int_xρ t) hx2 hFρ hF hF' hM
  have e : forceExp V' ψ t = ∫ x, F x * Complex.normSq (ψ t x) := by
    simp only [forceExp, hFV]
  rw [e, posExp]; exact this

/-- **Exact Newton law for quadratic potentials.** If `V' x = 2 a x + b` (every potential
`V x = a x² + b x + c`) and at time `t` the density is integrable with total `1`, then
`⟨F⟩ (t) = F (⟨x⟩ (t))` with `F x = -(2 a x + b)`, so `d²⟨x⟩/dt² = -(2 a ⟨x⟩ + b) / m` exactly. -/
theorem ehrenfest_quadratic_exact (S : TameSolution ħ m V V' ψ ψx ψxx ψxxx ψt ψxt) (hħ : ħ ≠ 0)
    (hm : m ≠ 0) (a b : ℝ) (hV' : ∀ x, V' x = 2 * a * x + b) (t : ℝ)
    (hρ : Integrable fun x => Complex.normSq (ψ t x)) (hnorm : ∫ x, Complex.normSq (ψ t x) = 1) :
    forceExp V' ψ t = -(2 * a * posExp ψ t + b) ∧
    HasDerivAt (deriv (posExp ψ)) (-(2 * a * posExp ψ t + b) / m) t := by
  have hF : forceExp V' ψ t = -(2 * a * posExp ψ t + b) := by
    have := affine_force_exact hρ hnorm (S.int_xρ t) (-(2 * a)) (-b)
    simp only [forceExp, hV', posExp]
    have e : (fun x => -(2 * a * x + b) * Complex.normSq (ψ t x)) =
        fun x => (-(2 * a) * x + -b) * Complex.normSq (ψ t x) := by
      funext x; ring
    rw [e, this]; ring
  refine ⟨hF, ?_⟩
  rw [← hF]; exact (ehrenfest_newton S hħ hm t).2

end

section

open MeasureTheory Complex

/-! ### Non-vacuity: the stationary Gaussian state of the oscillator satisfies every hypothesis -/

/-- `gs x = exp (-x² / 2)`. -/
noncomputable def gs (x : ℝ) : ℝ := Real.exp (-(x ^ 2 / 2))

/-- Normalization constant `c₀ = π^(-1/4)`, written `1 / √(√π)`. -/
noncomputable def c0 : ℝ := 1 / Real.sqrt (Real.sqrt Real.pi)

/-- Phase `exp (-(I / 2) t)`. -/
noncomputable def ph (t : ℝ) : ℂ := Complex.exp (-(I / 2) * (t : ℂ))

/-- Stationary Gaussian state for `H = p²/2 + x²/2` (`ħ = m = 1`, energy `1/2`):
`ψ t x = c₀ exp (-I t / 2) exp (-x²/2)`, with its derivatives below. -/
noncomputable def gψ (t x : ℝ) : ℂ := (c0 : ℂ) * ph t * (gs x : ℂ)
noncomputable def gψx (t x : ℝ) : ℂ := (c0 : ℂ) * ph t * ((-x * gs x : ℝ) : ℂ)
noncomputable def gψxx (t x : ℝ) : ℂ := (c0 : ℂ) * ph t * (((x ^ 2 - 1) * gs x : ℝ) : ℂ)
noncomputable def gψxxx (t x : ℝ) : ℂ := (c0 : ℂ) * ph t * (((-x ^ 3 + 3 * x) * gs x : ℝ) : ℂ)
noncomputable def gψt (t x : ℝ) : ℂ := (-(I / 2)) * gψ t x
noncomputable def gψxt (t x : ℝ) : ℂ := (-(I / 2)) * gψx t x

theorem gs_deriv (x : ℝ) : HasDerivAt gs (-x * gs x) x := by
  have h := ((hasDerivAt_pow 2 x).div_const 2).neg.exp
  convert h using 1
  simp [gs]; ring

theorem gs1_deriv (x : ℝ) : HasDerivAt (fun y => -y * gs y) ((x ^ 2 - 1) * gs x) x := by
  have h := (hasDerivAt_id x).neg.mul (gs_deriv x)
  convert h using 1
  simp; ring

theorem gs2_deriv (x : ℝ) :
    HasDerivAt (fun y => (y ^ 2 - 1) * gs y) ((-x ^ 3 + 3 * x) * gs x) x := by
  have h := ((hasDerivAt_pow 2 x).sub_const 1).mul (gs_deriv x)
  convert h using 1
  simp; ring

theorem ph_deriv (t : ℝ) : HasDerivAt ph (ph t * (-(I / 2))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(I / 2) * (s : ℂ)) (-(I / 2)) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-(I / 2))
  exact h1.cexp

theorem star_ph_mul (t : ℝ) : star (ph t) * ph t = 1 := by
  have hn : ‖ph t‖ = 1 := by
    rw [ph, Complex.norm_exp]; simp
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
  simp

/-- With a unimodular phase, the overlap of two real profiles is real. -/
theorem star_prof_mul (t : ℝ) (a b : ℝ) :
    star ((c0 : ℂ) * ph t * (a : ℂ)) * ((c0 : ℂ) * ph t * (b : ℂ)) = ((c0 ^ 2 * (a * b) : ℝ) : ℂ) := by
  have h := star_ph_mul t
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal] at h ⊢
  push_cast
  linear_combination ((c0 : ℂ) ^ 2 * a * b) * h

theorem c0_sq : c0 ^ 2 = 1 / Real.sqrt Real.pi := by
  rw [c0, div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]

theorem normSq_gψ (t x : ℝ) : Complex.normSq (gψ t x) = c0 ^ 2 * Real.exp (-1 * x ^ 2) := by
  rw [normSq_eq_re, gψ, star_prof_mul, Complex.ofReal_re, gs, ← Real.exp_add]
  congr 2; ring

/-- The stationary Gaussian state is a `TameSolution` for `ħ = m = 1`, `V x = x² / 2`, `V' x = x`. -/
theorem gaussian_state_tame :
    TameSolution 1 1 (fun x => x ^ 2 / 2) (fun x => x) gψ gψx gψxx gψxxx gψt gψxt where
  hV x := by simpa using (hasDerivAt_pow 2 x).div_const 2
  dx t x := (gs_deriv x).ofReal_comp.const_mul ((c0 : ℂ) * ph t)
  dxx t x := (gs1_deriv x).ofReal_comp.const_mul ((c0 : ℂ) * ph t)
  dxxx t x := (gs2_deriv x).ofReal_comp.const_mul ((c0 : ℂ) * ph t)
  dt t x := by
    have := ((ph_deriv t).const_mul (c0 : ℂ)).mul_const (gs x : ℂ)
    convert this using 1
    simp only [gψt, gψ]; ring
  dxt t x := by
    have := ((ph_deriv t).const_mul (c0 : ℂ)).mul_const ((-x * gs x : ℝ) : ℂ)
    convert this using 1
    simp only [gψxt, gψx]; ring
  mixed t x := ((gs_deriv x).ofReal_comp.const_mul ((c0 : ℂ) * ph t)).const_mul (-(I / 2))
  schr t x := by
    simp only [gψt, gψxx, gψ]; push_cast; ring
  int_xρ t := by
    simp_rw [normSq_gψ]
    have := (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).const_mul (c0 ^ 2)
    convert this using 2 with x; ring
  int_j t := by
    have e : (fun x => (star (gψ t x) * gψx t x).im) = fun _ => (0 : ℝ) := by
      funext x; rw [gψ, gψx, star_prof_mul, Complex.ofReal_im]
    rw [e]; exact integrable_zero _ _ _
  int_xj t := by
    have e : (fun x => x * (star (gψ t x) * gψx t x).im) = fun _ => (0 : ℝ) := by
      funext x; rw [gψ, gψx, star_prof_mul, Complex.ofReal_im, mul_zero]
    rw [e]; exact integrable_zero _ _ _
  int_G t := by
    have e : (fun x => (star (gψ t x) * gψxx t x).re - Complex.normSq (gψx t x)) =
        fun x => -c0 ^ 2 * Real.exp (-1 * x ^ 2) := by
      funext x
      rw [gψ, gψxx, star_prof_mul, Complex.ofReal_re, normSq_eq_re, gψx, star_prof_mul,
        Complex.ofReal_re, gs]
      have hE : Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) = Real.exp (-1 * x ^ 2) := by
        rw [← Real.exp_add]; ring_nf
      linear_combination (-c0 ^ 2) * hE
    rw [e]; exact (integrable_exp_neg_mul_sq one_pos).const_mul _
  int_Vρ t := by
    simp_rw [normSq_gψ]
    have := (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).const_mul (c0 ^ 2)
    convert this using 2 with x; ring
  dom_x t := by
    refine ⟨1, one_pos, fun _ => 0, integrable_zero _ _ _, fun x s _ => ?_⟩
    have : (star (gψ s x) * gψt s x).re = 0 := by
      rw [gψt, mul_left_comm, gψ, star_prof_mul, Complex.re_mul_ofReal]; simp
    rw [this]; simp
  dom_p t := by
    refine ⟨1, one_pos, fun _ => 0, integrable_zero _ _ _, fun x s _ => ?_⟩
    have : (star (gψt s x) * gψx s x + star (gψ s x) * gψxt s x).im = 0 := by
      have h1 : star (gψt s x) * gψx s x + star (gψ s x) * gψxt s x =
          (star (-(I / 2)) + -(I / 2)) * (star (gψ s x) * gψx s x) := by
        simp only [gψt, gψxt, star_mul']; ring
      have h2 : star (-(I / 2) : ℂ) + -(I / 2) = 0 := by
        simp [Complex.conj_I]; ring
      rw [h1, h2, zero_mul, Complex.zero_im]
    rw [this]; simp

/-- The stationary Gaussian state is normalized at every time: `∫ |ψ t x|² dx = 1`. -/
theorem gaussian_state_normalized (t : ℝ) : ∫ x, Complex.normSq (gψ t x) = 1 := by
  simp_rw [normSq_gψ]
  rw [integral_const_mul, integral_gaussian, div_one, c0_sq]
  have : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

end

section

open MeasureTheory Complex
open scoped InnerProductSpace

/-- **Q-0080 flagship: Ehrenfest theorem and the slowly-varying-force classical limit.**
1. *Abstract Ehrenfest theorem* (any complex inner product space `E`, any linear `H, X, P, F`):
   if `H` is symmetric, `[H, X] = -(I ħ / m) P`, `[H, P] = -(I ħ) F`, `ħ ≠ 0`,
   `ψ' = (-(I / ħ)) • H ψ`, and `X ψ`, `P ψ` are differentiable with derivatives `X ψ'`,
   `P ψ'`, then `d/dt ⟪ψ, X ψ⟫ = ⟪ψ, P ψ⟫ / m` and `d/dt ⟪ψ, P ψ⟫ = ⟪ψ, F ψ⟫`.
2. *The commutators follow from the canonical relation*: if `[X, P] = I ħ`, `V` commutes with
   `X`, `[V, P] = I ħ G` and `m ≠ 0`, then `H = P² / (2 m) + V` has `[H, X] = -(I ħ / m) P` and
   `[H, P] = -(I ħ) (-G)`; on functions of `x`, multiplication by `x` and `-I ħ d/dx` satisfy
   `[x, p] = I ħ` and `[V, p] = I ħ V'` pointwise.
3. *Concrete Ehrenfest theorem on the line*: for every `TameSolution` with `ħ ≠ 0`, `m ≠ 0`,
   at every time `d⟨x⟩/dt = ⟨p⟩ / m`, `d⟨p⟩/dt = ⟨-V'⟩`, and `d/dt (d⟨x⟩/dt) = ⟨-V'⟩ / m`;
   the momentum density `ħ Im (conj ψ ψx)` is `Re (conj ψ (-I ħ ψx))`.
4. *Exact Newton law for quadratic potentials* (`V' x = 2 a x + b`) for normalized packets:
   `⟨F⟩ = F (⟨x⟩)` and `d²⟨x⟩/dt² = -(2 a ⟨x⟩ + b) / m`.
5. *Quantitative classical limit*: for a normalized packet with finite second moment and a
   force `F = -V'` with `|F''| ≤ M`: `|⟨F⟩ - F (⟨x⟩)| ≤ (M / 2) ∫ (x - ⟨x⟩)² |ψ|²`.
6. *Dimension-free averaging bound*: for every probability measure on a complete real normed
   space and every `F` within `(M/2) ‖y - ȳ‖²` of its tangent at the mean `ȳ`,
   `‖∫ F - F ȳ‖ ≤ (M / 2) ∫ ‖y - ȳ‖²`; on the line, `|F''| ≤ M` gives the tangent bound.
7. *Non-vacuity*: the stationary Gaussian state of the oscillator (`ħ = m = 1`, `V = x² / 2`) is a
   `TameSolution`, normalized at every time. -/
theorem Q0080_ehrenfest_theorem_and_classical_limit_complete :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (H X P F : E →ₗ[ℂ] E)
      (ħ m : ℝ), ħ ≠ 0 → ∀ ψ : ℝ → E, (∀ u v, ⟪H u, v⟫_ℂ = ⟪u, H v⟫_ℂ) →
      (∀ u, H (X u) - X (H u) = (-(I * ħ / m)) • P u) →
      (∀ u, H (P u) - P (H u) = (-(I * ħ)) • F u) →
      (∀ t, HasDerivAt ψ ((-(I / ħ)) • H (ψ t)) t) →
      (∀ t, HasDerivAt (fun s => X (ψ s)) (X ((-(I / ħ)) • H (ψ t))) t) →
      (∀ t, HasDerivAt (fun s => P (ψ s)) (P ((-(I / ħ)) • H (ψ t))) t) → ∀ t : ℝ,
      HasDerivAt (fun s => ⟪ψ s, X (ψ s)⟫_ℂ) (⟪ψ t, P (ψ t)⟫_ℂ / m) t ∧
      HasDerivAt (fun s => ⟪ψ s, P (ψ s)⟫_ℂ) ⟪ψ t, F (ψ t)⟫_ℂ t) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (X P V G : E →ₗ[ℂ] E)
      (ħ m : ℝ), m ≠ 0 → (∀ u, X (P u) - P (X u) = (I * ħ) • u) → (∀ u, V (X u) = X (V u)) →
      (∀ u, V (P u) - P (V u) = (I * ħ) • G u) →
      (∀ u, ((1 / (2 * m) : ℂ) • P (P (X u)) + V (X u)) -
          X ((1 / (2 * m) : ℂ) • P (P u) + V u) = (-(I * ħ / m)) • P u) ∧
      (∀ u, ((1 / (2 * m) : ℂ) • P (P (P u)) + V (P u)) -
          P ((1 / (2 * m) : ℂ) • P (P u) + V u) = (-(I * ħ)) • (-G u))) ∧
    (∀ (ħ : ℝ) (ψ : ℝ → ℂ) (ψ' : ℂ) (x : ℝ), HasDerivAt ψ ψ' x →
      HasDerivAt (fun y : ℝ => (y : ℂ) * ψ y) (ψ x + x * ψ') x ∧
      (x : ℂ) * (-(I * ħ) * ψ') - (-(I * ħ)) * (ψ x + x * ψ') = (I * ħ) * ψ x) ∧
    (∀ (ħ : ℝ) (V : ℝ → ℝ) (V' : ℝ) (ψ : ℝ → ℂ) (ψ' : ℂ) (x : ℝ), HasDerivAt V V' x →
      HasDerivAt ψ ψ' x →
      HasDerivAt (fun y => (V y : ℂ) * ψ y) (V' * ψ x + V x * ψ') x ∧
      (V x : ℂ) * (-(I * ħ) * ψ') - (-(I * ħ)) * (V' * ψ x + V x * ψ') =
        (I * ħ) * (V' * ψ x)) ∧
    (∀ (ħ m : ℝ) (V V' : ℝ → ℝ) (ψ ψx ψxx ψxxx ψt ψxt : ℝ → ℝ → ℂ),
      TameSolution ħ m V V' ψ ψx ψxx ψxxx ψt ψxt → ħ ≠ 0 → m ≠ 0 → ∀ t : ℝ,
      HasDerivAt (posExp ψ) (momExp ħ ψ ψx t / m) t ∧
      HasDerivAt (momExp ħ ψ ψx) (forceExp V' ψ t) t ∧
      HasDerivAt (deriv (posExp ψ)) (forceExp V' ψ t / m) t) ∧
    (∀ (ħ : ℝ) (a b : ℂ), (star a * (-(I * ħ) * b)).re = ħ * (star a * b).im) ∧
    (∀ (ħ m : ℝ) (V V' : ℝ → ℝ) (ψ ψx ψxx ψxxx ψt ψxt : ℝ → ℝ → ℂ),
      TameSolution ħ m V V' ψ ψx ψxx ψxxx ψt ψxt → ħ ≠ 0 → m ≠ 0 → ∀ a b : ℝ,
      (∀ x, V' x = 2 * a * x + b) → ∀ t : ℝ, Integrable (fun x => Complex.normSq (ψ t x)) →
      ∫ x, Complex.normSq (ψ t x) = 1 →
      forceExp V' ψ t = -(2 * a * posExp ψ t + b) ∧
      HasDerivAt (deriv (posExp ψ)) (-(2 * a * posExp ψ t + b) / m) t) ∧
    (∀ (ħ m : ℝ) (V V' : ℝ → ℝ) (ψ ψx ψxx ψxxx ψt ψxt : ℝ → ℝ → ℂ),
      TameSolution ħ m V V' ψ ψx ψxx ψxxx ψt ψxt → ∀ t : ℝ,
      Integrable (fun x => Complex.normSq (ψ t x)) → ∫ x, Complex.normSq (ψ t x) = 1 →
      Integrable (fun x => x ^ 2 * Complex.normSq (ψ t x)) →
      ∀ (F F' F'' : ℝ → ℝ) (M : ℝ), (∀ x, F x = -V' x) → (∀ y, HasDerivAt F (F' y) y) →
      (∀ y, HasDerivAt F' (F'' y) y) → (∀ y, |F'' y| ≤ M) →
      |forceExp V' ψ t - F (posExp ψ t)| ≤
        M / 2 * ∫ x, (x - posExp ψ t) ^ 2 * Complex.normSq (ψ t x)) ∧
    (∀ (E E' : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
      (μ : Measure E) [IsProbabilityMeasure μ] (F : E → E') (L : E →L[ℝ] E') (M : ℝ),
      Integrable (fun y => y) μ → Integrable F μ →
      Integrable (fun y => ‖y - ∫ z, z ∂μ‖ ^ 2) μ →
      (∀ y, ‖F y - F (∫ z, z ∂μ) - L (y - ∫ z, z ∂μ)‖ ≤ M / 2 * ‖y - ∫ z, z ∂μ‖ ^ 2) →
      ‖(∫ y, F y ∂μ) - F (∫ z, z ∂μ)‖ ≤ M / 2 * ∫ y, ‖y - ∫ z, z ∂μ‖ ^ 2 ∂μ) ∧
    (∀ (F F' F'' : ℝ → ℝ) (M : ℝ), (∀ y, HasDerivAt F (F' y) y) →
      (∀ y, HasDerivAt F' (F'' y) y) → (∀ y, |F'' y| ≤ M) → ∀ a x : ℝ,
      |F x - F a - F' a * (x - a)| ≤ M / 2 * (x - a) ^ 2) ∧
    (TameSolution 1 1 (fun x => x ^ 2 / 2) (fun x => x) gψ gψx gψxx gψxxx gψt gψxt ∧
      ∀ t : ℝ, ∫ x, Complex.normSq (gψ t x) = 1) :=
  ⟨fun _ _ _ H X P F ħ m hħ ψ hH hHX hHP hψ hX hP t =>
      ehrenfest_abstract H X P F ħ m hħ ψ hH hHX hHP hψ hX hP t,
    fun _ _ _ X P V G ħ m hm hXP hVX hVP => commutators_of_ccr X P V G ħ m hm hXP hVX hVP,
    fun ħ ψ ψ' x h => ccr_pointwise ħ ψ ψ' x h,
    fun ħ V V' ψ ψ' x hV hψ => potential_momentum_pointwise ħ V V' ψ ψ' x hV hψ,
    fun _ _ _ _ _ _ _ _ _ _ S hħ hm t => ⟨ehrenfest_position S hħ hm t,
      ehrenfest_momentum S hħ hm t, (ehrenfest_newton S hħ hm t).2⟩,
    fun ħ a b => momentum_density ħ a b,
    fun _ _ _ _ _ _ _ _ _ _ S hħ hm a b hV' t hρ hn =>
      ehrenfest_quadratic_exact S hħ hm a b hV' t hρ hn,
    fun _ _ _ _ _ _ _ _ _ _ S t hρ hn hx2 _ _ _ _ hFV hF hF' hM =>
      ehrenfest_classical_limit S t hρ hn hx2 hFV hF hF' hM,
    fun _ _ _ _ _ _ _ _ _ μ _ F L M hid hF hsq hT =>
      force_average_bound_measure μ F L M hid hF hsq hT,
    fun _ _ _ _ hF hF' hM a x => taylor2_bound hF hF' hM a x,
    gaussian_state_tame, gaussian_state_normalized⟩

end

end W21Q0080

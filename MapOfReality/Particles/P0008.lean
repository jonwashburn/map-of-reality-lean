import Mathlib

/-!
# P-0008: three angles and one phase in the mixing of three generations

Catalog sentence: "Derive that three generations of quark mixing carry exactly three angles and one
CP-violating phase."

This file is pure mathematics and uses the mathematics library only. Its subject is the set of
unitary `n × n` complex matrices taken modulo multiplication of each row and of each column by a
unit complex number (a rephasing): the double quotient of the unitary matrices by the diagonal
unit-phase matrices.

## How the words of the sentence are read

* "Mixing of `n` generations." Two Hermitian `n × n` matrices `Hu`, `Hd`, each with `n` pairwise
  distinct eigenvalues, have unitary eigenframes `A`, `B` (`IsEigenframe`, `exists_eigenframe`).
  The mixing matrix is `Aᴴ * B`. It is unitary (`mixing_unitary`). An eigenframe is fixed only up
  to a unit phase on each column (`eigenframe_freedom`, `eigenframe_rephase`), so the mixing
  matrix is fixed exactly up to a rephasing (`mixing_class`), and every unitary matrix occurs
  (`every_unitary_is_mixing`). Unitarity and the freedom to rephase are therefore proved here, not
  taken as starting points.
* "Carry parameters." The parameters of a mixing are those of its rephasing class. `Rephased` is
  an equivalence relation (`rephased_equivalence`).
* "CP-violating phase." A matrix is said to have removable phases when some rephasing of it is a
  real matrix (`PhaseRemovable`). Equivalent forms proved here: the matrix is a rephasing of its
  own entrywise complex conjugate (`phaseRemovable_iff_conj`); one unitary change of basis makes
  both Hermitian matrices real (`phaseRemovable_iff_real_basis`); and, for three generations, the
  Jarlskog quantity vanishes (`phaseRemovable_iff_jarlskog`). A phase that cannot be removed is
  what the sentence calls a CP-violating phase.

## Results

Three generations (`three_generations`, one statement with ten parts; also
`three_generations_delta` with the phase written as `exp (i δ)`):

* every unitary `3 × 3` matrix is a rephasing of the standard form `standardForm a b c z` with
  three angles in `[0, π/2]` and one unit phase `z` (`exists_standardForm`), and every such
  standard form is unitary (`standardForm_unitary`);
* if the three angles of one standard form of a matrix lie in the open interval `(0, π/2)`, every
  standard form of that matrix has the same three angles and the same phase
  (`standardForm_unique`); so generically none of the four parameters is redundant;
* on the boundary of the angle range the parameters are redundant: on five faces all unit phases
  give the same class (`face_phase_redundant`), on the sixth the matrix depends on two of the
  angles only through their sum (`face_right_angle`) and its phases can be removed (`corner`);
* the phase can be removed exactly when the Jarlskog quantity vanishes, that is, exactly when an
  angle is an end point of `[0, π/2]` or the phase is real (`phaseRemovable_iff_jarlskog`,
  `jarlskog_std_eq_zero_iff`), and a unitary matrix with Jarlskog quantity `sqrt 2 / 16` exists
  (`jarlskog_witness`, `exists_not_removable`); so one phase is needed and one suffices;
* real standard forms with angles in the open interval are rephasings of each other only when
  their angles agree, so three angles are needed.

The Jarlskog quantity (`jarlskog`, defined here as the imaginary part of the quartet of the first
two rows and columns): no rephasing changes it (`jarlskog_rephased`); all quartets of a unitary
`3 × 3` matrix agree with it up to sign (`quartet_im_eq`); on the standard form it equals
`cos a sin a cos c sin c (cos b)^2 sin b Im z` (`jarlskog_standardForm`).

Two generations (`two_generations`): every unitary `2 × 2` matrix is a rephasing of exactly one
real rotation with angle in `[0, π/2]`; its phases can always be removed. One angle, no phase.

Any number `n ≥ 1` of generations (`direction_count`, with `count_three` and `count_two`): to first
order at a unitary matrix with no zero entry there are `n^2` unitary directions, of which the
rephasings fill `2n - 1`, leaving a quotient of dimension `(n - 1)^2`; at a real orthogonal matrix
with no zero entry the real rotations fill `n (n - 1) / 2` further directions (the angles) and
`(n - 1) (n - 2) / 2` remain (the phases). Each of these numbers is the dimension of a space
defined in the file. For `n = 3` they are 9, 5, 4, 3, 1 and for `n = 2` they are 4, 3, 1, 1, 0.

## Scope / Not claimed

* Mathematics only. That the two Hermitian matrices are the squared mass matrices of the up-type
  and down-type quarks, that `Aᴴ * B` is the matrix of their charged-current coupling, and that
  the CP operation acts on that matrix by entrywise complex conjugation are the standard meanings
  of the terms. They are used here as the meaning of the words and are not derived from a field
  theory. No measured number enters.
* That there are three generations is the subject of the sentence, not a result of this file.
* "Exactly" is proved in the generic sense, which is the strongest true statement: uniqueness of
  the four parameters holds for angles in the open interval and fails on the boundary, where the
  file proves the redundancy.
* The standard form for every unitary matrix is proved for two and for three generations. For
  general `n` the file proves the count of first-order directions, at matrices with no zero
  entry.
* In the count of directions, `tangentAt V` is the solution space of the linearized unitarity
  equation (`mem_tangentAt_iff`) and `rephaseDiff V` is proved to be the derivative of the
  rephasing curve (`rephaseCurve_hasDerivAt`). That every solution of the linearized equation is
  the velocity of a curve of unitary matrices, and the corresponding statement for the real
  rotation directions, are standard facts that are not proved here.
* The order of the eigenvalues (which generation is called first) is a convention; the results
  hold for every list of pairwise distinct eigenvalues.
-/

namespace W49_P0008

open Matrix ComplexConjugate

noncomputable section

/-! ## 1. Unitary matrices, unit phases, rephasing -/

/-- A square complex matrix is unitary: `V * Vᴴ = 1`. -/
def IsUnitaryMat {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) : Prop := V * Vᴴ = 1

/-- A family of unit complex numbers, one phase for each index. -/
def UnitPhases {n : ℕ} (d : Fin n → ℂ) : Prop := ∀ i, ‖d i‖ = 1

/-- Rephasing equivalence: `W` is `V` with row `i` multiplied by the unit number `l i` and column `j`
multiplied by the unit number `r j`. -/
def Rephased {n : ℕ} (V W : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ l r : Fin n → ℂ, UnitPhases l ∧ UnitPhases r ∧ diagonal l * V * diagonal r = W

/-- The entrywise complex conjugate of a matrix. -/
def conjMat {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => conj (V i j)

/-- Every entry of the matrix is a real number. -/
def IsRealMat {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, (V i j).im = 0

/-- All phases of `V` can be removed: some rephasing of `V` has only real entries. -/
def PhaseRemovable {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ W : Matrix (Fin n) (Fin n) ℂ, IsRealMat W ∧ Rephased V W

theorem norm_id (z : ℂ) : z * conj z = (↑‖z‖ : ℂ) ^ 2 := by
  rw [mul_comm, Complex.conj_mul']

theorem unit_mul_conj {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [norm_id, h]; norm_num

theorem conj_mul_unit {z : ℂ} (h : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm]; exact unit_mul_conj h

theorem norm_conj_unit {z : ℂ} (h : ‖z‖ = 1) : ‖conj z‖ = 1 := by
  rw [RCLike.norm_conj]; exact h

theorem unit_of_mul_conj {z : ℂ} (h : z * conj z = 1) : ‖z‖ = 1 := by
  rw [norm_id] at h
  have h2 : ‖z‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg z]

theorem isUnitaryMat_mul {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ}
    (h : IsUnitaryMat M) (k : IsUnitaryMat N) : IsUnitaryMat (M * N) := by
  unfold IsUnitaryMat at *
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc N, k, Matrix.one_mul, h]

theorem isUnitaryMat_conjTranspose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (h : IsUnitaryMat M) : IsUnitaryMat Mᴴ := by
  unfold IsUnitaryMat
  rw [conjTranspose_conjTranspose]
  exact Matrix.mul_eq_one_comm.mp h

theorem isUnitaryMat_diagonal {n : ℕ} {d : Fin n → ℂ} (h : UnitPhases d) :
    IsUnitaryMat (diagonal d) := by
  unfold IsUnitaryMat
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact unit_mul_conj (h i)

theorem rephased_refl {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) : Rephased V V :=
  ⟨fun _ => 1, fun _ => 1, fun _ => norm_one, fun _ => norm_one, by simp⟩

theorem rephased_symm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (u : Rephased A B) :
    Rephased B A := by
  obtain ⟨l, r, hl, hr, rfl⟩ := u
  refine ⟨fun i => conj (l i), fun i => conj (r i), ?_, ?_, ?_⟩
  · intro i; exact norm_conj_unit (hl i)
  · intro i; exact norm_conj_unit (hr i)
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  linear_combination A i j * (r j * conj (r j)) * unit_mul_conj (hl i) +
    A i j * unit_mul_conj (hr j)

theorem rephased_trans {n : ℕ} {A B D : Matrix (Fin n) (Fin n) ℂ}
    (u : Rephased A B) (v : Rephased B D) : Rephased A D := by
  obtain ⟨l, r, hl, hr, rfl⟩ := u
  obtain ⟨p, q, hp, hq, rfl⟩ := v
  refine ⟨fun i => p i * l i, fun i => r i * q i, ?_, ?_, ?_⟩
  · intro i; rw [norm_mul, hp i, hl i, one_mul]
  · intro i; rw [norm_mul, hr i, hq i, one_mul]
  rw [← diagonal_mul_diagonal, ← diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]

/-- Rephasing is an equivalence relation, so the rephasing classes form a quotient of the matrices. -/
theorem rephased_equivalence (n : ℕ) :
    Equivalence (fun V W : Matrix (Fin n) (Fin n) ℂ => Rephased V W) :=
  ⟨rephased_refl, rephased_symm, rephased_trans⟩

theorem rephased_entry {n : ℕ} {V W : Matrix (Fin n) (Fin n) ℂ} (h : Rephased V W) :
    ∃ l r : Fin n → ℂ, UnitPhases l ∧ UnitPhases r ∧ ∀ i j, W i j = l i * V i j * r j := by
  obtain ⟨l, r, hl, hr, rfl⟩ := h
  exact ⟨l, r, hl, hr, fun i j => by rw [Matrix.mul_diagonal, Matrix.diagonal_mul]⟩

/-- Rephasing does not change the absolute value of any entry. -/
theorem rephased_norm {n : ℕ} {V W : Matrix (Fin n) (Fin n) ℂ} (h : Rephased V W) (i j : Fin n) :
    ‖V i j‖ = ‖W i j‖ := by
  obtain ⟨l, r, hl, hr, rfl⟩ := h
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, hl i, hr j, mul_one, one_mul]

theorem rephased_unitary {n : ℕ} {V W : Matrix (Fin n) (Fin n) ℂ} (h : Rephased V W)
    (hV : IsUnitaryMat V) : IsUnitaryMat W := by
  obtain ⟨l, r, hl, hr, rfl⟩ := h
  exact isUnitaryMat_mul (isUnitaryMat_mul (isUnitaryMat_diagonal hl) hV) (isUnitaryMat_diagonal hr)

theorem conjMat_rephased {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (u : Rephased A B) :
    Rephased (conjMat A) (conjMat B) := by
  obtain ⟨l, r, hl, hr, rfl⟩ := u
  refine ⟨fun i => conj (l i), fun i => conj (r i), ?_, ?_, ?_⟩
  · intro i; exact norm_conj_unit (hl i)
  · intro i; exact norm_conj_unit (hr i)
  apply Matrix.ext
  intro i j
  simp [conjMat]

theorem conjMat_of_real {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} (h : IsRealMat W) :
    conjMat W = W := by
  apply Matrix.ext
  intro i j
  exact Complex.conj_eq_iff_im.mpr (h i j)

/-- A unit complex number has a unit square root. -/
theorem unit_sqrt (l : ℂ) (hl : ‖l‖ = 1) : ∃ m : ℂ, ‖m‖ = 1 ∧ m * m = l := by
  obtain ⟨m, hm⟩ := IsAlgClosed.exists_pow_nat_eq l (by norm_num : 0 < 2)
  have h2 : ‖m‖ ^ 2 = 1 := by rw [← norm_pow, hm, hl]
  refine ⟨m, ?_, by rw [← hm]; ring⟩
  nlinarith [norm_nonneg m]

/-- The phases of `V` can be removed exactly when `V` is a rephasing of its own entrywise
conjugate. -/
theorem phaseRemovable_iff_conj {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) :
    PhaseRemovable V ↔ Rephased V (conjMat V) := by
  constructor
  · rintro ⟨W, hW, hVW⟩
    have h := conjMat_rephased hVW
    rw [conjMat_of_real hW] at h
    exact rephased_trans hVW (rephased_symm h)
  · intro h
    obtain ⟨l, r, hl, hr, e⟩ := rephased_entry h
    choose p hp ep using fun i => unit_sqrt (l i) (hl i)
    choose q hq eq2 using fun j => unit_sqrt (r j) (hr j)
    refine ⟨diagonal p * V * diagonal q, ?_, p, q, hp, hq, rfl⟩
    intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    apply Complex.conj_eq_iff_im.mp
    have e' : conj (V i j) = l i * V i j * r j := e i j
    rw [map_mul, map_mul, e', ← ep i, ← eq2 j]
    linear_combination (p i * V i j * q j * (conj (q j) * q j)) * conj_mul_unit (hp i) +
      (p i * V i j * q j) * conj_mul_unit (hq j)

theorem phaseRemovable_congr {n : ℕ} {V W : Matrix (Fin n) (Fin n) ℂ} (h : Rephased V W) :
    PhaseRemovable V ↔ PhaseRemovable W := by
  constructor
  · rintro ⟨X, hX, hVX⟩
    exact ⟨X, hX, rephased_trans (rephased_symm h) hVX⟩
  · rintro ⟨X, hX, hWX⟩
    exact ⟨X, hX, rephased_trans h hWX⟩

theorem phaseRemovable_of_real {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (h : IsRealMat V) :
    PhaseRemovable V :=
  ⟨V, h, rephased_refl V⟩

/-! ## 2. Where the unitary matrix and the rephasing freedom come from: eigenframes -/

/-- `A` is an eigenframe of `H` with eigenvalue list `μ`: `A` is unitary and column `j` of `A` is an
eigenvector of `H` with eigenvalue `μ j`. -/
def IsEigenframe {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsUnitaryMat A ∧ H * A = A * diagonal (fun j => (μ j : ℂ))

theorem eigenframe_repr {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsEigenframe H μ A) :
    H = A * diagonal (fun j => (μ j : ℂ)) * Aᴴ := by
  rw [← hA.2, Matrix.mul_assoc, show A * Aᴴ = 1 from hA.1, Matrix.mul_one]

/-- A matrix with an eigenframe for real eigenvalues is Hermitian. -/
theorem eigenframe_hermitian {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsEigenframe H μ A) : Hᴴ = H := by
  have hD : (diagonal (fun j => (μ j : ℂ)))ᴴ = diagonal (fun j => (μ j : ℂ)) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext j
    exact Complex.conj_ofReal _
  rw [eigenframe_repr hA, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD,
    Matrix.mul_assoc]

/-- Every Hermitian matrix has an eigenframe (the spectral theorem of the library). -/
theorem exists_eigenframe {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : Hᴴ = H) :
    ∃ (μ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℂ), IsEigenframe H μ A := by
  have hH' : H.IsHermitian := hH
  refine ⟨hH'.eigenvalues, (hH'.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ), ?_, ?_⟩
  · exact Matrix.mem_unitaryGroup_iff.mp hH'.eigenvectorUnitary.2
  · have e := hH'.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at e
    have e2 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ =>
      M * (hH'.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) e
    simp only [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one] at e2
    exact e2

theorem intertwine {n : ℕ} {H A A' D : Matrix (Fin n) (Fin n) ℂ} (uA : A * Aᴴ = 1)
    (eA : H * A = A * D) (eA' : H * A' = A' * D) : Aᴴ * A' * D = D * (Aᴴ * A') := by
  have t : Aᴴ * A = 1 := Matrix.mul_eq_one_comm.mp uA
  have s : Aᴴ * H = D * Aᴴ := by
    calc Aᴴ * H = Aᴴ * H * (A * Aᴴ) := by rw [uA, Matrix.mul_one]
      _ = Aᴴ * (H * A) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * A * D * Aᴴ := by rw [eA]; simp only [Matrix.mul_assoc]
      _ = D * Aᴴ := by rw [t, Matrix.one_mul]
  calc Aᴴ * A' * D = Aᴴ * (A' * D) := Matrix.mul_assoc _ _ _
    _ = Aᴴ * H * A' := by rw [← eA', Matrix.mul_assoc]
    _ = D * (Aᴴ * A') := by rw [s, Matrix.mul_assoc]

theorem offdiag_zero {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℝ}
    (hμ : Function.Injective μ)
    (h : X * diagonal (fun j => (μ j : ℂ)) = diagonal (fun j => (μ j : ℂ)) * X)
    {i j : Fin n} (hij : i ≠ j) : X i j = 0 := by
  have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) h
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
  have hne : ((μ j : ℂ) - (μ i : ℂ)) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun k => hij (hμ (Complex.ofReal_injective k)).symm
  have hz : X i j * ((μ j : ℂ) - (μ i : ℂ)) = 0 := by linear_combination e
  exact (mul_eq_zero.mp hz).resolve_right hne

/-- **Frame freedom.** Two eigenframes of the same matrix for the same list of pairwise distinct
eigenvalues differ exactly by a unit phase on each column. -/
theorem eigenframe_freedom {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℝ}
    {A A' : Matrix (Fin n) (Fin n) ℂ} (hμ : Function.Injective μ)
    (hA : IsEigenframe H μ A) (hA' : IsEigenframe H μ A') :
    ∃ d : Fin n → ℂ, UnitPhases d ∧ A' = A * diagonal d := by
  have hc := intertwine hA.1 hA.2 hA'.2
  have hC : IsUnitaryMat (Aᴴ * A') := isUnitaryMat_mul (isUnitaryMat_conjTranspose hA.1) hA'.1
  obtain ⟨d, hd⟩ : ∃ d : Fin n → ℂ, Aᴴ * A' = diagonal d := by
    refine ⟨fun i => (Aᴴ * A') i i, ?_⟩
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst hij; rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hij]; exact offdiag_zero hμ hc hij
  refine ⟨d, ?_, ?_⟩
  · intro i
    unfold IsUnitaryMat at hC
    rw [hd, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one] at hC
    exact unit_of_mul_conj (congrFun (diagonal_injective hC) i)
  · rw [← hd, ← Matrix.mul_assoc, show A * Aᴴ = 1 from hA.1, Matrix.one_mul]

/-- Multiplying the columns of an eigenframe by unit phases gives an eigenframe again. -/
theorem eigenframe_rephase {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} (hA : IsEigenframe H μ A) (hd : UnitPhases d) :
    IsEigenframe H μ (A * diagonal d) := by
  refine ⟨isUnitaryMat_mul hA.1 (isUnitaryMat_diagonal hd), ?_⟩
  rw [← Matrix.mul_assoc, hA.2, Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  congr 2
  funext i
  exact mul_comm _ _

/-- The mixing matrix `Aᴴ * B` of two unitary frames is unitary. -/
theorem mixing_unitary {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnitaryMat A)
    (hB : IsUnitaryMat B) : IsUnitaryMat (Aᴴ * B) :=
  isUnitaryMat_mul (isUnitaryMat_conjTranspose hA) hB

/-- Changing the eigenframes changes the mixing matrix only by a rephasing. -/
theorem mixing_rephased_of_frames {n : ℕ} {Hu Hd : Matrix (Fin n) (Fin n) ℂ} {μ ν : Fin n → ℝ}
    {A A' B B' : Matrix (Fin n) (Fin n) ℂ}
    (hμ : Function.Injective μ) (hν : Function.Injective ν)
    (hA : IsEigenframe Hu μ A) (hA' : IsEigenframe Hu μ A')
    (hB : IsEigenframe Hd ν B) (hB' : IsEigenframe Hd ν B') :
    Rephased (Aᴴ * B) (A'ᴴ * B') := by
  obtain ⟨d, hd, eA⟩ := eigenframe_freedom hμ hA hA'
  obtain ⟨e, he, eB⟩ := eigenframe_freedom hν hB hB'
  refine ⟨fun i => conj (d i), e, fun i => norm_conj_unit (hd i), he, ?_⟩
  rw [eA, eB, conjTranspose_mul, diagonal_conjTranspose]
  simp only [Matrix.mul_assoc]
  rfl

/-- Every rephasing of the mixing matrix comes from a change of eigenframes. -/
theorem mixing_frames_of_rephased {n : ℕ} {Hu Hd : Matrix (Fin n) (Fin n) ℂ} {μ ν : Fin n → ℝ}
    {A B W : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsEigenframe Hu μ A) (hB : IsEigenframe Hd ν B) (h : Rephased (Aᴴ * B) W) :
    ∃ A' B' : Matrix (Fin n) (Fin n) ℂ,
      IsEigenframe Hu μ A' ∧ IsEigenframe Hd ν B' ∧ A'ᴴ * B' = W := by
  obtain ⟨l, r, hl, hr, rfl⟩ := h
  refine ⟨A * diagonal (fun i => conj (l i)), B * diagonal r,
    eigenframe_rephase hA (fun i => norm_conj_unit (hl i)), eigenframe_rephase hB hr, ?_⟩
  have e : star (fun i => conj (l i)) = l := by
    funext i
    exact Complex.conj_conj (l i)
  rw [conjTranspose_mul, diagonal_conjTranspose, e]
  simp only [Matrix.mul_assoc]

/-- **The mixing class.** For two matrices with eigenframes `A`, `B` for pairwise distinct
eigenvalue lists, the mixing matrices obtained from all possible eigenframes are exactly the
rephasings of `Aᴴ * B`. -/
theorem mixing_class {n : ℕ} {Hu Hd : Matrix (Fin n) (Fin n) ℂ} {μ ν : Fin n → ℝ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hμ : Function.Injective μ) (hν : Function.Injective ν)
    (hA : IsEigenframe Hu μ A) (hB : IsEigenframe Hd ν B) (W : Matrix (Fin n) (Fin n) ℂ) :
    (∃ A' B' : Matrix (Fin n) (Fin n) ℂ,
      IsEigenframe Hu μ A' ∧ IsEigenframe Hd ν B' ∧ A'ᴴ * B' = W) ↔ Rephased (Aᴴ * B) W := by
  constructor
  · rintro ⟨A', B', hA', hB', rfl⟩
    exact mixing_rephased_of_frames hμ hν hA hA' hB hB'
  · exact mixing_frames_of_rephased hA hB

theorem label_injective (n : ℕ) : Function.Injective (fun j : Fin n => ((j : ℕ) : ℝ)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

theorem eigenframe_diagonal {n : ℕ} (μ : Fin n → ℝ) :
    IsEigenframe (diagonal (fun j => (μ j : ℂ))) μ 1 := by
  refine ⟨?_, by rw [Matrix.mul_one, Matrix.one_mul]⟩
  unfold IsUnitaryMat
  rw [conjTranspose_one, Matrix.mul_one]

theorem eigenframe_conj {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : IsUnitaryMat V)
    (μ : Fin n → ℝ) : IsEigenframe (V * diagonal (fun j => (μ j : ℂ)) * Vᴴ) μ V := by
  refine ⟨hV, ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp hV, Matrix.mul_one]

/-- Every unitary matrix is the mixing matrix of a pair of Hermitian matrices with pairwise
distinct eigenvalues. -/
theorem every_unitary_is_mixing {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : IsUnitaryMat V) :
    ∃ (Hu Hd : Matrix (Fin n) (Fin n) ℂ) (μ ν : Fin n → ℝ) (A B : Matrix (Fin n) (Fin n) ℂ),
      Huᴴ = Hu ∧ Hdᴴ = Hd ∧ Function.Injective μ ∧ Function.Injective ν ∧
      IsEigenframe Hu μ A ∧ IsEigenframe Hd ν B ∧ Aᴴ * B = V :=
  ⟨_, _, _, _, 1, V, eigenframe_hermitian (eigenframe_diagonal _),
    eigenframe_hermitian (eigenframe_conj hV _), label_injective n, label_injective n,
    eigenframe_diagonal _, eigenframe_conj hV _, by rw [conjTranspose_one, Matrix.one_mul]⟩

/-! ## 3. Angles in the closed and in the open quadrant -/

/-- Cosine of a real angle, as a complex number. -/
def C (t : ℝ) : ℂ := Real.cos t

/-- Sine of a real angle, as a complex number. -/
def S (t : ℝ) : ℂ := Real.sin t

/-- The angle lies in the closed quadrant `[0, π/2]`. -/
def InQuadrant (t : ℝ) : Prop := t ∈ Set.Icc 0 (Real.pi / 2)

/-- The angle lies in the open quadrant `(0, π/2)`. -/
def InOpenQuadrant (t : ℝ) : Prop := t ∈ Set.Ioo 0 (Real.pi / 2)

theorem square (x : ℝ) : C x ^ 2 + S x ^ 2 = 1 := by
  unfold C S
  exact_mod_cast Real.cos_sq_add_sin_sq x

theorem realC (x : ℝ) : conj (C x) = C x := Complex.conj_ofReal _

theorem realS (x : ℝ) : conj (S x) = S x := Complex.conj_ofReal _

theorem open_closed {t : ℝ} (h : InOpenQuadrant t) : InQuadrant t := ⟨h.1.le, h.2.le⟩

theorem sin_nonneg_q {t : ℝ} (h : InQuadrant t) : 0 ≤ Real.sin t :=
  Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, Real.pi_pos])

theorem cos_nonneg_q {t : ℝ} (h : InQuadrant t) : 0 ≤ Real.cos t :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1, Real.pi_pos], h.2⟩

theorem sin_pos_o {t : ℝ} (h : InOpenQuadrant t) : 0 < Real.sin t :=
  Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, Real.pi_pos])

theorem cos_pos_o {t : ℝ} (h : InOpenQuadrant t) : 0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩

theorem norm_S {t : ℝ} (h : InQuadrant t) : ‖S t‖ = Real.sin t := by
  rw [S, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sin_nonneg_q h)]

theorem norm_C {t : ℝ} (h : InQuadrant t) : ‖C t‖ = Real.cos t := by
  rw [C, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cos_nonneg_q h)]

/-- Sine is injective on the closed quadrant. -/
theorem sin_inj_q {s t : ℝ} (hs : InQuadrant s) (ht : InQuadrant t)
    (e : Real.sin s = Real.sin t) : s = t :=
  Real.injOn_sin ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩ ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩ e

/-- A point of the closed quadrant is an end point (sine or cosine zero) or lies in the open
quadrant. -/
theorem quadrant_cases {t : ℝ} (h : InQuadrant t) :
    Real.sin t = 0 ∨ Real.cos t = 0 ∨ InOpenQuadrant t := by
  rcases h.1.eq_or_lt with e | e
  · exact Or.inl (by rw [← e, Real.sin_zero])
  rcases h.2.eq_or_lt with k | k
  · exact Or.inr (Or.inl (by rw [k, Real.cos_pi_div_two]))
  exact Or.inr (Or.inr ⟨e, k⟩)

theorem open_of_ne {t : ℝ} (h : InQuadrant t) (hs : Real.sin t ≠ 0) (hc : Real.cos t ≠ 0) :
    InOpenQuadrant t :=
  ((quadrant_cases h).resolve_left hs).resolve_left hc

theorem quadrant {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x ^ 2 + y ^ 2 = 1) :
    ∃ t, InQuadrant t ∧ Real.cos t = x ∧ Real.sin t = y := by
  refine ⟨Real.arccos x, ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hx⟩,
    Real.cos_arccos (by linarith) (by nlinarith), ?_⟩
  rw [Real.sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq hy]

theorem polar {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hs : x ^ 2 + y ^ 2 = r ^ 2) :
    ∃ t, InQuadrant t ∧ x = Real.cos t * r ∧ y = Real.sin t * r := by
  rcases hr.eq_or_lt with he | he
  · rw [← he] at hs ⊢
    clear he hr
    exact ⟨0, ⟨le_rfl, by positivity⟩, by nlinarith, by nlinarith⟩
  obtain ⟨t, h, c, s⟩ := quadrant (div_nonneg hx hr) (div_nonneg hy hr)
    (by rw [div_pow, div_pow, ← add_div, hs, div_self (by positivity)])
  exact ⟨t, h, by rw [c, div_mul_cancel₀ _ he.ne'], by rw [s, div_mul_cancel₀ _ he.ne']⟩

/-- Every complex number is turned into its absolute value by a unit phase. -/
theorem unphase (w : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ w * u = ↑‖w‖ := by
  by_cases e : w = 0
  · exact ⟨1, norm_one, by simp [e]⟩
  refine ⟨↑‖w‖ / w, ?_, mul_div_cancel₀ _ e⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr e)]

theorem entry_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : A = B) (i j : Fin n) :
    A i j = B i j := by rw [h]

/-- Rows of a unitary matrix: distinct rows are orthogonal. -/
theorem unitary_row_ne {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (h : IsUnitaryMat V) {i k : Fin n}
    (hik : i ≠ k) : ∑ j, V i j * conj (V k j) = 0 := by
  have e := entry_eq (show V * Vᴴ = 1 from h) i k
  rw [Matrix.mul_apply, Matrix.one_apply_ne hik] at e
  exact e

/-- Rows of a unitary matrix: every row has length one. -/
theorem unitary_row_eq {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (h : IsUnitaryMat V) (i : Fin n) :
    ∑ j, V i j * conj (V i j) = 1 := by
  have e := entry_eq (show V * Vᴴ = 1 from h) i i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
  exact e

/-- Columns of a unitary matrix: distinct columns are orthogonal. -/
theorem unitary_col_ne {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (h : IsUnitaryMat V) {j l : Fin n}
    (hjl : j ≠ l) : ∑ i, conj (V i j) * V i l = 0 := by
  have e := entry_eq (show Vᴴ * V = 1 from Matrix.mul_eq_one_comm.mp h) j l
  rw [Matrix.mul_apply, Matrix.one_apply_ne hjl] at e
  exact e

theorem fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1

theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem units2 {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : UnitPhases ![u, v] :=
  fin2_forall hu hv

theorem units3 {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    UnitPhases ![u, v, w] :=
  fin3_forall hu hv hw

/-! ## 4. Two generations: one angle and no phase -/

/-- The real rotation by the angle `t`. -/
def rot2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![C t, S t; -S t, C t]

theorem rot2_real (t : ℝ) : IsRealMat (rot2 t) := by
  refine fin2_forall (fin2_forall ?_ ?_) (fin2_forall ?_ ?_)
  · exact Complex.ofReal_im _
  · exact Complex.ofReal_im _
  · show (-S t).im = 0
    rw [Complex.neg_im, S, Complex.ofReal_im, neg_zero]
  · exact Complex.ofReal_im _

theorem rot2_unitary (t : ℝ) : IsUnitaryMat (rot2 t) := by
  unfold IsUnitaryMat
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2, Matrix.mul_apply, Fin.sum_univ_succ, realC, realS] <;>
    first
    | ring1
    | linear_combination square t

theorem two_row_norm {U : Matrix (Fin 2) (Fin 2) ℂ} (h : IsUnitaryMat U) (i : Fin 2) :
    ‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 = 1 := by
  have e := unitary_row_eq h i
  rw [Fin.sum_univ_two, norm_id, norm_id] at e
  exact_mod_cast e

/-- A unitary two by two matrix whose first row is `(cos t, sin t)` has second row
`u * (-sin t, cos t)` for a unit number `u`. -/
theorem two_shape {W : Matrix (Fin 2) (Fin 2) ℂ} (h : IsUnitaryMat W) (t : ℝ)
    (h0 : W 0 0 = C t) (h1 : W 0 1 = S t) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ W 1 0 = -(u * S t) ∧ W 1 1 = u * C t := by
  have ort := unitary_row_ne h (i := 1) (k := 0) one_ne_zero
  rw [Fin.sum_univ_two, h0, h1, realC, realS] at ort
  have len := unitary_row_eq h 1
  rw [Fin.sum_univ_two] at len
  refine ⟨-(W 1 0 * S t) + W 1 1 * C t, ?_, ?_, ?_⟩
  · apply unit_of_mul_conj
    rw [map_add, map_neg, map_mul, map_mul, realC, realS]
    linear_combination len + (W 1 0 * conj (W 1 0) + W 1 1 * conj (W 1 1)) * square t -
      (conj (W 1 0) * C t + conj (W 1 1) * S t) * ort
  · linear_combination C t * ort - W 1 0 * square t
  · linear_combination S t * ort - W 1 1 * square t

/-- Every unitary two by two matrix is a rephasing of a real rotation with angle in the closed
quadrant. -/
theorem two_standard {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : IsUnitaryMat U) :
    ∃ t : ℝ, InQuadrant t ∧ Rephased U (rot2 t) := by
  choose r hr er using fun j => unphase (U 0 j)
  obtain ⟨t, ht, hc, hs⟩ :=
    quadrant (norm_nonneg (U 0 0)) (norm_nonneg (U 0 1)) (two_row_norm hU 0)
  have hW : IsUnitaryMat (U * diagonal r) := isUnitaryMat_mul hU (isUnitaryMat_diagonal hr)
  have h0 : (U * diagonal r) 0 0 = C t := by rw [Matrix.mul_diagonal, er, C, hc]
  have h1 : (U * diagonal r) 0 1 = S t := by rw [Matrix.mul_diagonal, er, S, hs]
  obtain ⟨u, hu, e0, e1⟩ := two_shape hW t h0 h1
  refine ⟨t, ht, ![1, conj u], r, units2 norm_one (norm_conj_unit hu), hr, ?_⟩
  have cu := conj_mul_unit hu
  rw [Matrix.mul_assoc]
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_mul]
  revert i j
  refine fin2_forall (fin2_forall ?_ ?_) (fin2_forall ?_ ?_)
  · show 1 * (U * diagonal r) 0 0 = C t
    rw [one_mul, h0]
  · show 1 * (U * diagonal r) 0 1 = S t
    rw [one_mul, h1]
  · show conj u * (U * diagonal r) 1 0 = -S t
    rw [e0]
    linear_combination (-S t) * cu
  · show conj u * (U * diagonal r) 1 1 = C t
    rw [e1]
    linear_combination C t * cu

/-- The angle of a two by two real rotation is determined by its rephasing class. -/
theorem two_angle_unique {s t : ℝ} (hs : InQuadrant s) (ht : InQuadrant t)
    (h : Rephased (rot2 s) (rot2 t)) : s = t := by
  have e := rephased_norm h 0 1
  rw [show rot2 s 0 1 = S s from rfl, show rot2 t 0 1 = S t from rfl, norm_S hs, norm_S ht] at e
  exact sin_inj_q hs ht e

/-- **Two generations.** Every unitary two by two matrix is a rephasing of exactly one real rotation
with angle in the closed quadrant; in particular all of its phases can be removed, and it is a
rephasing of its own entrywise conjugate. One angle, no phase. -/
theorem two_generations {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : IsUnitaryMat U) :
    (∃! t : ℝ, InQuadrant t ∧ Rephased U (rot2 t)) ∧ PhaseRemovable U ∧
      Rephased U (conjMat U) := by
  obtain ⟨t, ht, h⟩ := two_standard hU
  have hp : PhaseRemovable U := ⟨rot2 t, rot2_real t, h⟩
  refine ⟨⟨t, ⟨ht, h⟩, ?_⟩, hp, (phaseRemovable_iff_conj U).mp hp⟩
  rintro s ⟨hs, k⟩
  exact two_angle_unique hs ht (rephased_trans (rephased_symm k) h)

/-! ## 5. Three generations: existence of the standard form -/

/-- Three by three complex matrices. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

/-- A real orthogonal matrix with first row `(cos a cos b, sin a cos b, sin b)`; a device of the
existence proof. -/
def frame (a b : ℝ) : Mat3 :=
  !![C a * C b, S a * C b, S b;
     -S a, C a, 0;
     -C a * S b, -S a * S b, C b]

/-- A rotation of the last two coordinates carrying one phase `z`; a device of the existence
proof. -/
def block (c : ℝ) (z : ℂ) : Mat3 :=
  !![1, 0, 0; 0, C c * z, S c; 0, -S c * z, C c]

theorem frame_unit (a b : ℝ) : IsUnitaryMat (frame a b) := by
  unfold IsUnitaryMat
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [frame, Matrix.mul_apply, Fin.sum_univ_succ, realC, realS] <;>
    first
    | ring1
    | linear_combination square a
    | linear_combination (C b) ^ 2 * square a + square b
    | linear_combination -(C b * S b) * square a
    | linear_combination (S b) ^ 2 * square a + square b

theorem block_unit (c : ℝ) {z : ℂ} (h : ‖z‖ = 1) : IsUnitaryMat (block c z) := by
  have e := unit_mul_conj h
  unfold IsUnitaryMat
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [block, Matrix.mul_apply, Fin.sum_univ_succ, realC, realS] <;>
    first
    | linear_combination (C c) ^ 2 * e + square c
    | linear_combination -(C c * S c) * e
    | linear_combination (S c) ^ 2 * e + square c

theorem lengths {V : Mat3} (h : IsUnitaryMat V) (i : Fin 3) :
    ‖V i 0‖ ^ 2 + ‖V i 1‖ ^ 2 + ‖V i 2‖ ^ 2 = 1 := by
  have e := unitary_row_eq h i
  rw [Fin.sum_univ_three, norm_id, norm_id, norm_id] at e
  exact_mod_cast e

/-- Step 1: unit phases on the columns make the first row real and non-negative; it is then
`(cos a cos b, sin a cos b, sin b)` for two angles of the closed quadrant. -/
theorem first_row {V : Mat3} (h : IsUnitaryMat V) :
    ∃ (r : Fin 3 → ℂ) (a b : ℝ), UnitPhases r ∧ InQuadrant a ∧ InQuadrant b ∧
      ∀ j, (V * diagonal r) 0 j = frame a b 0 j := by
  choose r hr er using fun j => unphase (V 0 j)
  obtain ⟨d, hd, sq⟩ : ∃ d : ℝ, 0 ≤ d ∧ d ^ 2 = ‖V 0 0‖ ^ 2 + ‖V 0 1‖ ^ 2 :=
    ⟨Real.sqrt (‖V 0 0‖ ^ 2 + ‖V 0 1‖ ^ 2), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  obtain ⟨b, hb, bc, bs⟩ := quadrant hd (norm_nonneg (V 0 2))
    (by rw [sq]; exact lengths h 0)
  obtain ⟨a, ha, ac, asn⟩ := polar (norm_nonneg (V 0 0)) (norm_nonneg (V 0 1)) hd sq.symm
  refine ⟨r, a, b, hr, ha, hb, fin3_forall ?_ ?_ ?_⟩
  · show (V * diagonal r) 0 0 = C a * C b
    rw [Matrix.mul_diagonal, er, ac, C, C, bc, Complex.ofReal_mul]
  · show (V * diagonal r) 0 1 = S a * C b
    rw [Matrix.mul_diagonal, er, asn, S, C, bc, Complex.ofReal_mul]
  · show (V * diagonal r) 0 2 = S b
    rw [Matrix.mul_diagonal, er, S, bs]

/-- Step 2: multiplying by the adjoint of a unitary matrix with the same first row leaves first
row `(1, 0, 0)`. -/
theorem remove_row {V W : Mat3} (hu : IsUnitaryMat W) (h : ∀ j, V 0 j = W 0 j) (j : Fin 3) :
    (V * Wᴴ) 0 j = (1 : Mat3) 0 j := by
  have e := entry_eq (show W * Wᴴ = 1 from hu) 0 j
  rw [Matrix.mul_apply] at e ⊢
  simp only [h]
  exact e

/-- Step 3: a unitary matrix with first row `(1, 0, 0)` has first column `(1, 0, 0)`. -/
theorem fix_column {V : Mat3} (h : IsUnitaryMat V) (row : ∀ j, V 0 j = (1 : Mat3) 0 j)
    (i : Fin 3) : V i 0 = (1 : Mat3) i 0 := by
  have e := entry_eq (show V * Vᴴ = 1 from h) i 0
  simpa [Matrix.mul_apply, row, Matrix.one_apply] using e

/-- Step 4: unit phases on the last two rows make the last column `(0, sin c, cos c)`. -/
theorem prepare {V : Mat3} (h : IsUnitaryMat V) (row : ∀ j, V 0 j = (1 : Mat3) 0 j) :
    ∃ (l : Fin 3 → ℂ) (c : ℝ), UnitPhases l ∧ InQuadrant c ∧
      (∀ j, (diagonal l * V) 0 j = (1 : Mat3) 0 j) ∧
      (diagonal l * V) 1 2 = S c ∧ (diagonal l * V) 2 2 = C c := by
  have len := lengths (isUnitaryMat_conjTranspose h) 2
  simp [row] at len
  obtain ⟨c, hc, ec, es⟩ := quadrant (norm_nonneg (V 2 2)) (norm_nonneg (V 1 2))
    (by linarith)
  obtain ⟨u, hu, eu⟩ := unphase (V 1 2)
  obtain ⟨v, hv, ev⟩ := unphase (V 2 2)
  refine ⟨![1, u, v], c, units3 norm_one hu hv, hc, ?_, ?_, ?_⟩
  · intro j; rw [Matrix.diagonal_mul, row]; simp
  · rw [Matrix.diagonal_mul, mul_comm, S, es]; exact eu
  · rw [Matrix.diagonal_mul, mul_comm, C, ec]; exact ev

/-- Step 5: a unitary matrix with first row `(1, 0, 0)` and last column `(0, sin c, cos c)` is
`block c z` for a unit number `z`. -/
theorem transverse {V : Mat3} (hv : IsUnitaryMat V) (row : ∀ j, V 0 j = (1 : Mat3) 0 j)
    (c : ℝ) (u : V 1 2 = S c) (v : V 2 2 = C c) :
    ∃ z, ‖z‖ = 1 ∧ V = block c z := by
  have col := fix_column hv row
  have ort := entry_eq (show Vᴴ * V = 1 from Matrix.mul_eq_one_comm.mp hv) 2 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, row, u, v, realC, realS] at ort
  obtain ⟨z, hzdef⟩ : ∃ z : ℂ, z = C c * V 1 1 - S c * V 2 1 := ⟨_, rfl⟩
  have e : V 1 1 = C c * z := by
    rw [hzdef]
    linear_combination -(V 1 1) * square c + S c * ort
  have f : V 2 1 = -S c * z := by
    rw [hzdef]
    linear_combination -(V 2 1) * square c + C c * ort
  have len := entry_eq (show Vᴴ * V = 1 from Matrix.mul_eq_one_comm.mp hv) 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, row, e, f, realC, realS] at len
  have nz : z * conj z = 1 := by
    linear_combination len - (z * conj z) * square c
  refine ⟨z, unit_of_mul_conj nz, ?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [block] using row 0
  · simpa [block] using row 1
  · simpa [block] using row 2
  · simpa [block] using col 1
  · exact e
  · exact u
  · simpa [block] using col 2
  · exact f
  · exact v

/-- Existence in the device form: every unitary three by three matrix is a rephasing of
`block c z * frame a b` with angles in the closed quadrant and a unit number `z`. -/
theorem device_form {V : Mat3} (hu : IsUnitaryMat V) :
    ∃ (a b c : ℝ) (z : ℂ), InQuadrant a ∧ InQuadrant b ∧ InQuadrant c ∧ ‖z‖ = 1 ∧
      Rephased V (block c z * frame a b) := by
  obtain ⟨r, a, b, hr, ha, hb, row⟩ := first_row hu
  have hat := frame_unit a b
  have ht := isUnitaryMat_mul (isUnitaryMat_mul hu (isUnitaryMat_diagonal hr))
    (isUnitaryMat_conjTranspose hat)
  obtain ⟨l, c, hl, hc, e, u, v⟩ := prepare ht (remove_row hat row)
  obtain ⟨z, hz, hzv⟩ := transverse (isUnitaryMat_mul (isUnitaryMat_diagonal hl) ht) e c u v
  refine ⟨a, b, c, z, ha, hb, hc, hz, l, r, hl, hr, ?_⟩
  have t : (frame a b)ᴴ * frame a b = 1 := Matrix.mul_eq_one_comm.mp hat
  rw [← hzv, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, t, Matrix.mul_one]

/-- **The standard form** of a three generation mixing matrix: three angles `a`, `b`, `c`
(usually written with the index pairs 12, 13, 23) and one phase `z` (usually written `exp (i δ)`).
The phase sits where the usual convention puts it: on the corner entry `(0, 2)` and on the four
entries of the lower left two by two corner. -/
def standardForm (a b c : ℝ) (z : ℂ) : Mat3 :=
  !![C a * C b, S a * C b, S b * conj z;
     -(S a * C c) - C a * S c * S b * z, C a * C c - S a * S c * S b * z, S c * C b;
     S a * S c - C a * C c * S b * z, -(C a * S c) - S a * C c * S b * z, C c * C b]

theorem std_00 (a b c : ℝ) (z : ℂ) : standardForm a b c z 0 0 = C a * C b := rfl

theorem std_01 (a b c : ℝ) (z : ℂ) : standardForm a b c z 0 1 = S a * C b := rfl

theorem std_02 (a b c : ℝ) (z : ℂ) : standardForm a b c z 0 2 = S b * conj z := rfl

theorem std_10 (a b c : ℝ) (z : ℂ) :
    standardForm a b c z 1 0 = -(S a * C c) - C a * S c * S b * z := rfl

theorem std_11 (a b c : ℝ) (z : ℂ) :
    standardForm a b c z 1 1 = C a * C c - S a * S c * S b * z := rfl

theorem std_12 (a b c : ℝ) (z : ℂ) : standardForm a b c z 1 2 = S c * C b := rfl

theorem std_20 (a b c : ℝ) (z : ℂ) :
    standardForm a b c z 2 0 = S a * S c - C a * C c * S b * z := rfl

theorem std_21 (a b c : ℝ) (z : ℂ) :
    standardForm a b c z 2 1 = -(C a * S c) - S a * C c * S b * z := rfl

theorem std_22 (a b c : ℝ) (z : ℂ) : standardForm a b c z 2 2 = C c * C b := rfl

/-- The standard form is a rephasing of the device form: rows 1 and 2 are multiplied by `z` and
column 2 by the conjugate of `z`. -/
theorem standardForm_eq_device {z : ℂ} (hz : ‖z‖ = 1) (a b c : ℝ) :
    standardForm a b c z =
      diagonal ![1, z, z] * (block c (conj z) * frame a b) * diagonal ![1, 1, conj z] := by
  have e := unit_mul_conj hz
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [standardForm, block, frame, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first
    | ring1
    | linear_combination (C c * S a) * e
    | linear_combination (-(C c * C a)) * e
    | linear_combination (-(S c * C b)) * e
    | linear_combination (-(S c * S a)) * e
    | linear_combination (S c * C a) * e
    | linear_combination (-(C c * C b)) * e

/-- For a unit phase the standard form is a unitary matrix. -/
theorem standardForm_unitary (a b c : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    IsUnitaryMat (standardForm a b c z) := by
  rw [standardForm_eq_device hz]
  exact isUnitaryMat_mul
    (isUnitaryMat_mul (isUnitaryMat_diagonal (units3 norm_one hz hz))
      (isUnitaryMat_mul (block_unit c (norm_conj_unit hz)) (frame_unit a b)))
    (isUnitaryMat_diagonal (units3 norm_one norm_one (norm_conj_unit hz)))

/-- **Existence.** Every unitary three by three matrix is a rephasing of a standard form with
three angles in the closed quadrant and one unit phase. -/
theorem exists_standardForm {V : Mat3} (hV : IsUnitaryMat V) :
    ∃ (a b c : ℝ) (z : ℂ), InQuadrant a ∧ InQuadrant b ∧ InQuadrant c ∧ ‖z‖ = 1 ∧
      Rephased V (standardForm a b c z) := by
  obtain ⟨a, b, c, w, ha, hb, hc, hw, h⟩ := device_form hV
  have hcw := norm_conj_unit hw
  refine ⟨a, b, c, conj w, ha, hb, hc, hcw, rephased_trans h
    ⟨![1, conj w, conj w], ![1, 1, w], units3 norm_one hcw hcw, units3 norm_one norm_one hw, ?_⟩⟩
  rw [standardForm_eq_device hcw, Complex.conj_conj]

/-! ## 6. Quartets and the Jarlskog quantity -/

/-- The quartet of the rows `i`, `k` and the columns `j`, `l`. -/
def quartet {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (i k j l : Fin n) : ℂ :=
  V i j * V k l * conj (V i l) * conj (V k j)

/-- **The Jarlskog quantity** of a three by three matrix: the imaginary part of the quartet of the
first two rows and the first two columns. -/
def jarlskog (V : Mat3) : ℝ := (quartet V 0 1 0 1).im

/-- No rephasing changes a quartet. -/
theorem quartet_rephased {n : ℕ} {V W : Matrix (Fin n) (Fin n) ℂ} (h : Rephased V W)
    (i k j l : Fin n) : quartet W i k j l = quartet V i k j l := by
  obtain ⟨p, q, hp, hq, e⟩ := rephased_entry h
  unfold quartet
  rw [e i j, e k l, e i l, e k j]
  simp only [map_mul]
  linear_combination
    (V i j * V k l * conj (V i l) * conj (V k j) *
        ((p k * conj (p k)) * (q j * conj (q j)) * (q l * conj (q l)))) * unit_mul_conj (hp i) +
      (V i j * V k l * conj (V i l) * conj (V k j) *
        ((q j * conj (q j)) * (q l * conj (q l)))) * unit_mul_conj (hp k) +
      (V i j * V k l * conj (V i l) * conj (V k j) * (q l * conj (q l))) * unit_mul_conj (hq j) +
      (V i j * V k l * conj (V i l) * conj (V k j)) * unit_mul_conj (hq l)

/-- **Rephasing invariance of the Jarlskog quantity.** -/
theorem jarlskog_rephased {V W : Mat3} (h : Rephased V W) : jarlskog W = jarlskog V := by
  unfold jarlskog
  rw [quartet_rephased h]

/-- Every quartet of a real matrix is real. -/
theorem quartet_real {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (h : IsRealMat V) (i k j l : Fin n) :
    (quartet V i k j l).im = 0 := by
  have r : ∀ x y, conj (V x y) = V x y := fun x y => Complex.conj_eq_iff_im.mpr (h x y)
  unfold quartet
  apply Complex.conj_eq_iff_im.mp
  simp only [map_mul, r]

/-- If the phases of a matrix can be removed, every quartet of it is real. -/
theorem quartet_of_phaseRemovable {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (h : PhaseRemovable V)
    (i k j l : Fin n) : (quartet V i k j l).im = 0 := by
  obtain ⟨W, hW, hVW⟩ := h
  rw [← quartet_rephased hVW]
  exact quartet_real hW i k j l

theorem jarlskog_of_phaseRemovable {V : Mat3} (h : PhaseRemovable V) : jarlskog V = 0 :=
  quartet_of_phaseRemovable h 0 1 0 1

theorem quartet_swap_cols {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (i k j l : Fin n) :
    quartet V i k l j = conj (quartet V i k j l) := by
  unfold quartet
  simp only [map_mul, Complex.conj_conj]
  ring

theorem quartet_swap_rows {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (i k j l : Fin n) :
    quartet V k i j l = conj (quartet V i k j l) := by
  unfold quartet
  simp only [map_mul, Complex.conj_conj]
  ring

/-- A quartet with a repeated row is real. -/
theorem quartet_same_row {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (i j l : Fin n) :
    (quartet V i i j l).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold quartet
  simp only [map_mul, Complex.conj_conj]
  ring

/-- A quartet with a repeated column is real. -/
theorem quartet_same_col {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (i k j : Fin n) :
    (quartet V i k j j).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold quartet
  simp only [map_mul, Complex.conj_conj]
  ring

theorem quartet_row_sum {V : Mat3} (h : IsUnitaryMat V) {i k : Fin 3} (hik : i ≠ k) (l : Fin 3) :
    quartet V i k 0 l + quartet V i k 1 l + quartet V i k 2 l = 0 := by
  have e := unitary_row_ne h hik
  rw [Fin.sum_univ_three] at e
  unfold quartet
  linear_combination (V k l * conj (V i l)) * e

theorem quartet_col_sum {V : Mat3} (h : IsUnitaryMat V) {j l : Fin 3} (hjl : j ≠ l) (k : Fin 3) :
    quartet V 0 k j l + quartet V 1 k j l + quartet V 2 k j l = 0 := by
  have e := unitary_col_ne h (Ne.symm hjl)
  rw [Fin.sum_univ_three] at e
  unfold quartet
  linear_combination (V k l * conj (V k j)) * e

/-- A real function of two indices in `Fin 3` that changes sign when the indices are exchanged and
whose three values in each column add up to zero takes only the values `± c 0 1` off the
diagonal. -/
theorem antisym_fin3 (c : Fin 3 → Fin 3 → ℝ) (hswap : ∀ x y, c x y = -c y x)
    (hsum : ∀ y, c 0 y + c 1 y + c 2 y = 0) (x y : Fin 3) (hxy : x ≠ y) :
    c x y = c 0 1 ∨ c x y = -c 0 1 := by
  revert x y
  refine fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)
  · intro h; exact absurd rfl h
  · intro _; exact Or.inl rfl
  · intro _; right
    linear_combination hsum 2 - hswap 1 2 + hsum 1 - (1 / 2) * hswap 1 1 - (1 / 2) * hswap 2 2
  · intro _; right
    linear_combination hswap 0 1
  · intro h; exact absurd rfl h
  · intro _; left
    linear_combination hswap 1 2 - hsum 1 + (1 / 2) * hswap 1 1
  · intro _; left
    linear_combination hswap 0 2 - hsum 2 + hswap 1 2 - hsum 1 + (1 / 2) * hswap 1 1 +
      (1 / 2) * hswap 2 2
  · intro _; right
    linear_combination hsum 1 - (1 / 2) * hswap 1 1
  · intro h; exact absurd rfl h

/-- **All quartets of a unitary three by three matrix agree up to sign.** For distinct rows and
distinct columns the imaginary part of the quartet is plus or minus the Jarlskog quantity. -/
theorem quartet_im_eq {V : Mat3} (h : IsUnitaryMat V) {i k j l : Fin 3} (hik : i ≠ k)
    (hjl : j ≠ l) :
    (quartet V i k j l).im = jarlskog V ∨ (quartet V i k j l).im = -jarlskog V := by
  have hc : (quartet V i k j l).im = (quartet V i k 0 1).im ∨
      (quartet V i k j l).im = -(quartet V i k 0 1).im := by
    refine antisym_fin3 (fun x y => (quartet V i k x y).im) ?_ ?_ j l hjl
    · intro x y
      show (quartet V i k x y).im = -(quartet V i k y x).im
      rw [quartet_swap_cols V i k y x, Complex.conj_im]
    · intro y
      show (quartet V i k 0 y).im + (quartet V i k 1 y).im + (quartet V i k 2 y).im = 0
      have e := congrArg Complex.im (quartet_row_sum h hik y)
      rw [Complex.add_im, Complex.add_im, Complex.zero_im] at e
      exact e
  have hr : (quartet V i k 0 1).im = (quartet V 0 1 0 1).im ∨
      (quartet V i k 0 1).im = -(quartet V 0 1 0 1).im := by
    refine antisym_fin3 (fun x y => (quartet V x y 0 1).im) ?_ ?_ i k hik
    · intro x y
      show (quartet V x y 0 1).im = -(quartet V y x 0 1).im
      rw [quartet_swap_rows V y x 0 1, Complex.conj_im]
    · intro y
      show (quartet V 0 y 0 1).im + (quartet V 1 y 0 1).im + (quartet V 2 y 0 1).im = 0
      have e := congrArg Complex.im (quartet_col_sum h zero_ne_one y)
      rw [Complex.add_im, Complex.add_im, Complex.zero_im] at e
      exact e
  unfold jarlskog
  rcases hc with a | a <;> rcases hr with b | b
  · exact Or.inl (a.trans b)
  · exact Or.inr (a.trans b)
  · exact Or.inr (by rw [a, b])
  · exact Or.inl (by rw [a, b, neg_neg])

/-! ## 7. The standard form: its invariants, uniqueness, and when the phase can be removed -/

/-- **The Jarlskog quantity of the standard form**: the product
`cos a sin a cos c sin c (cos b)^2 sin b` times the imaginary part of the phase. -/
theorem jarlskog_standardForm (a b c : ℝ) (z : ℂ) :
    jarlskog (standardForm a b c z) =
      Real.cos a * Real.sin a * Real.cos c * Real.sin c * Real.cos b ^ 2 * Real.sin b * z.im := by
  unfold jarlskog quartet
  rw [std_00, std_11, std_01, std_10]
  simp only [C, S, map_mul, map_sub, map_neg, Complex.conj_ofReal, Complex.mul_im,
    Complex.mul_re, Complex.sub_im, Complex.sub_re, Complex.neg_im, Complex.neg_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.conj_re, Complex.conj_im]
  linear_combination (Real.cos a * Real.sin a * Real.cos b ^ 2 * Real.cos c * Real.sin c *
    Real.sin b * z.im) * Real.cos_sq_add_sin_sq a

/-- The squared absolute value of the entry `(1, 0)` of the standard form. -/
theorem normSq_std_10 (a b c : ℝ) (z : ℂ) :
    Complex.normSq (standardForm a b c z 1 0) =
      (Real.sin a * Real.cos c) ^ 2 +
        2 * (Real.sin a * Real.cos c * Real.cos a * Real.sin c * Real.sin b) * z.re +
        (Real.cos a * Real.sin c * Real.sin b) ^ 2 * Complex.normSq z := by
  rw [std_10]
  simp only [C, S, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The three angles of a standard form are determined by its rephasing class, as soon as the
middle angle is not a right angle. -/
theorem angles_unique {a b c d e f : ℝ} {z w : ℂ}
    (ha : InQuadrant a) (hb : InQuadrant b) (hcb : Real.cos b ≠ 0) (hc : InQuadrant c)
    (hd : InQuadrant d) (he : InQuadrant e) (hf : InQuadrant f) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : Rephased (standardForm a b c z) (standardForm d e f w)) :
    a = d ∧ b = e ∧ c = f := by
  have n02 := rephased_norm h 0 2
  rw [std_02, std_02, norm_mul, norm_mul, norm_conj_unit hz, norm_conj_unit hw, mul_one, mul_one,
    norm_S hb, norm_S he] at n02
  have hbe : b = e := sin_inj_q hb he n02
  rw [← hbe] at h
  have n01 := rephased_norm h 0 1
  rw [std_01, std_01, norm_mul, norm_mul, norm_S ha, norm_S hd, norm_C hb] at n01
  have n12 := rephased_norm h 1 2
  rw [std_12, std_12, norm_mul, norm_mul, norm_S hc, norm_S hf, norm_C hb] at n12
  exact ⟨sin_inj_q ha hd (mul_right_cancel₀ hcb n01), hbe,
    sin_inj_q hc hf (mul_right_cancel₀ hcb n12)⟩

/-- For angles in the open quadrant the phase of a standard form is determined by its rephasing
class: the absolute value of the entry `(1, 0)` fixes its real part and the Jarlskog quantity
fixes its imaginary part. -/
theorem phase_unique {a b c : ℝ} {z w : ℂ}
    (ha : InOpenQuadrant a) (hb : InOpenQuadrant b) (hc : InOpenQuadrant c)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : Rephased (standardForm a b c z) (standardForm a b c w)) : z = w := by
  have sa := sin_pos_o ha
  have ca := cos_pos_o ha
  have sb := sin_pos_o hb
  have cb := cos_pos_o hb
  have sc := sin_pos_o hc
  have cc := cos_pos_o hc
  apply Complex.ext
  · have hN := rephased_norm h 1 0
    have hN2 : Complex.normSq (standardForm a b c z 1 0) =
        Complex.normSq (standardForm a b c w 1 0) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hN]
    rw [normSq_std_10, normSq_std_10, Complex.normSq_eq_norm_sq z, Complex.normSq_eq_norm_sq w,
      hz, hw] at hN2
    have K : 0 < Real.sin a * Real.cos c * Real.cos a * Real.sin c * Real.sin b :=
      mul_pos (mul_pos (mul_pos (mul_pos sa cc) ca) sc) sb
    have e : Real.sin a * Real.cos c * Real.cos a * Real.sin c * Real.sin b * z.re =
        Real.sin a * Real.cos c * Real.cos a * Real.sin c * Real.sin b * w.re := by
      linear_combination (1 / 2) * hN2
    exact mul_left_cancel₀ K.ne' e
  · have hJ := jarlskog_rephased h
    rw [jarlskog_standardForm, jarlskog_standardForm] at hJ
    have K : 0 < Real.cos a * Real.sin a * Real.cos c * Real.sin c * Real.cos b ^ 2 *
        Real.sin b :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ca sa) cc) sc) (pow_pos cb 2)) sb
    exact (mul_left_cancel₀ K.ne' hJ).symm

/-- **Uniqueness, with the junction.** If a matrix has a standard form whose three angles lie in
the open quadrant, then every standard form of it with angles in the closed quadrant has the same
three angles and the same phase. -/
theorem standardForm_unique {V : Mat3} {a b c d e f : ℝ} {z w : ℂ}
    (ha : InOpenQuadrant a) (hb : InOpenQuadrant b) (hc : InOpenQuadrant c) (hz : ‖z‖ = 1)
    (hd : InQuadrant d) (he : InQuadrant e) (hf : InQuadrant f) (hw : ‖w‖ = 1)
    (h1 : Rephased V (standardForm a b c z)) (h2 : Rephased V (standardForm d e f w)) :
    a = d ∧ b = e ∧ c = f ∧ z = w := by
  have h := rephased_trans (rephased_symm h1) h2
  obtain ⟨e1, e2, e3⟩ := angles_unique (open_closed ha) (open_closed hb) (cos_pos_o hb).ne'
    (open_closed hc) hd he hf hz hw h
  rw [← e1, ← e2, ← e3] at h
  exact ⟨e1, e2, e3, phase_unique ha hb hc hz hw h⟩

theorem C_zero {t : ℝ} (h : Real.cos t = 0) : C t = 0 := by rw [C, h, Complex.ofReal_zero]

theorem S_zero {t : ℝ} (h : Real.sin t = 0) : S t = 0 := by rw [S, h, Complex.ofReal_zero]

theorem conj_one : conj (1 : ℂ) = 1 := map_one _

/-- On the face `sin a = 0` the phase is removed by the unit phases `(z, 1, 1)` on the rows and
`(conj z, 1, 1)` on the columns. -/
theorem face_sin_a {a b c : ℝ} {z : ℂ} (hz : ‖z‖ = 1) (h : S a = 0) :
    diagonal ![z, 1, 1] * standardForm a b c z * diagonal ![conj z, 1, 1] =
      standardForm a b c 1 := by
  have e := unit_mul_conj hz
  have c1 := conj_one
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  revert i j
  refine fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)
  · show z * (C a * C b) * conj z = C a * C b
    linear_combination (C a * C b) * e
  · show z * (S a * C b) * 1 = S a * C b
    linear_combination (C b * (z - 1)) * h
  · show z * (S b * conj z) * 1 = S b * conj 1
    linear_combination S b * e - S b * c1
  · show 1 * (-(S a * C c) - C a * S c * S b * z) * conj z = -(S a * C c) - C a * S c * S b * 1
    linear_combination (-(C c * (conj z - 1))) * h - (C a * S c * S b) * e
  · show 1 * (C a * C c - S a * S c * S b * z) * 1 = C a * C c - S a * S c * S b * 1
    linear_combination (-(S c * S b * (z - 1))) * h
  · show 1 * (S c * C b) * 1 = S c * C b
    ring
  · show 1 * (S a * S c - C a * C c * S b * z) * conj z = S a * S c - C a * C c * S b * 1
    linear_combination (S c * (conj z - 1)) * h - (C a * C c * S b) * e
  · show 1 * (-(C a * S c) - S a * C c * S b * z) * 1 = -(C a * S c) - S a * C c * S b * 1
    linear_combination (-(C c * S b * (z - 1))) * h
  · show 1 * (C c * C b) * 1 = C c * C b
    ring

/-- On the face `cos a = 0` the phase is removed by `(z, 1, 1)` on the rows and `(1, conj z, 1)`
on the columns. -/
theorem face_cos_a {a b c : ℝ} {z : ℂ} (hz : ‖z‖ = 1) (h : C a = 0) :
    diagonal ![z, 1, 1] * standardForm a b c z * diagonal ![1, conj z, 1] =
      standardForm a b c 1 := by
  have e := unit_mul_conj hz
  have c1 := conj_one
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  revert i j
  refine fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)
  · show z * (C a * C b) * 1 = C a * C b
    linear_combination (C b * (z - 1)) * h
  · show z * (S a * C b) * conj z = S a * C b
    linear_combination (S a * C b) * e
  · show z * (S b * conj z) * 1 = S b * conj 1
    linear_combination S b * e - S b * c1
  · show 1 * (-(S a * C c) - C a * S c * S b * z) * 1 = -(S a * C c) - C a * S c * S b * 1
    linear_combination (-(S c * S b * (z - 1))) * h
  · show 1 * (C a * C c - S a * S c * S b * z) * conj z = C a * C c - S a * S c * S b * 1
    linear_combination (C c * (conj z - 1)) * h - (S a * S c * S b) * e
  · show 1 * (S c * C b) * 1 = S c * C b
    ring
  · show 1 * (S a * S c - C a * C c * S b * z) * 1 = S a * S c - C a * C c * S b * 1
    linear_combination (-(C c * S b * (z - 1))) * h
  · show 1 * (-(C a * S c) - S a * C c * S b * z) * conj z = -(C a * S c) - S a * C c * S b * 1
    linear_combination (-(S c * (conj z - 1))) * h - (S a * C c * S b) * e
  · show 1 * (C c * C b) * 1 = C c * C b
    ring

/-- On the face `sin c = 0` the phase is removed by `(1, 1, conj z)` on the rows and `(1, 1, z)`
on the columns. -/
theorem face_sin_c {a b c : ℝ} {z : ℂ} (hz : ‖z‖ = 1) (h : S c = 0) :
    diagonal ![1, 1, conj z] * standardForm a b c z * diagonal ![1, 1, z] =
      standardForm a b c 1 := by
  have e := unit_mul_conj hz
  have c1 := conj_one
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  revert i j
  refine fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)
  · show 1 * (C a * C b) * 1 = C a * C b
    ring
  · show 1 * (S a * C b) * 1 = S a * C b
    ring
  · show 1 * (S b * conj z) * z = S b * conj 1
    linear_combination S b * e - S b * c1
  · show 1 * (-(S a * C c) - C a * S c * S b * z) * 1 = -(S a * C c) - C a * S c * S b * 1
    linear_combination (-(C a * S b * (z - 1))) * h
  · show 1 * (C a * C c - S a * S c * S b * z) * 1 = C a * C c - S a * S c * S b * 1
    linear_combination (-(S a * S b * (z - 1))) * h
  · show 1 * (S c * C b) * z = S c * C b
    linear_combination (C b * (z - 1)) * h
  · show conj z * (S a * S c - C a * C c * S b * z) * 1 = S a * S c - C a * C c * S b * 1
    linear_combination (S a * (conj z - 1)) * h - (C a * C c * S b) * e
  · show conj z * (-(C a * S c) - S a * C c * S b * z) * 1 = -(C a * S c) - S a * C c * S b * 1
    linear_combination (-(C a * (conj z - 1))) * h - (S a * C c * S b) * e
  · show conj z * (C c * C b) * z = C c * C b
    linear_combination (C c * C b) * e

/-- On the face `cos c = 0` the phase is removed by `(1, conj z, 1)` on the rows and `(1, 1, z)`
on the columns. -/
theorem face_cos_c {a b c : ℝ} {z : ℂ} (hz : ‖z‖ = 1) (h : C c = 0) :
    diagonal ![1, conj z, 1] * standardForm a b c z * diagonal ![1, 1, z] =
      standardForm a b c 1 := by
  have e := unit_mul_conj hz
  have c1 := conj_one
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  revert i j
  refine fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)
  · show 1 * (C a * C b) * 1 = C a * C b
    ring
  · show 1 * (S a * C b) * 1 = S a * C b
    ring
  · show 1 * (S b * conj z) * z = S b * conj 1
    linear_combination S b * e - S b * c1
  · show conj z * (-(S a * C c) - C a * S c * S b * z) * 1 = -(S a * C c) - C a * S c * S b * 1
    linear_combination (-(S a * (conj z - 1))) * h - (C a * S c * S b) * e
  · show conj z * (C a * C c - S a * S c * S b * z) * 1 = C a * C c - S a * S c * S b * 1
    linear_combination (C a * (conj z - 1)) * h - (S a * S c * S b) * e
  · show conj z * (S c * C b) * z = S c * C b
    linear_combination (S c * C b) * e
  · show 1 * (S a * S c - C a * C c * S b * z) * 1 = S a * S c - C a * C c * S b * 1
    linear_combination (-(C a * S b * (z - 1))) * h
  · show 1 * (-(C a * S c) - S a * C c * S b * z) * 1 = -(C a * S c) - S a * C c * S b * 1
    linear_combination (-(S a * S b * (z - 1))) * h
  · show 1 * (C c * C b) * z = C c * C b
    linear_combination (C b * (z - 1)) * h

/-- On the face `sin b = 0` the standard form does not contain the phase at all. -/
theorem face_sin_b {a b c : ℝ} (z : ℂ) (h : S b = 0) :
    standardForm a b c z = standardForm a b c 1 := by
  apply Matrix.ext
  refine fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)
  · rfl
  · rfl
  · show S b * conj z = S b * conj 1
    linear_combination (conj z - conj (1 : ℂ)) * h
  · show -(S a * C c) - C a * S c * S b * z = -(S a * C c) - C a * S c * S b * 1
    linear_combination (-(C a * S c * (z - 1))) * h
  · show C a * C c - S a * S c * S b * z = C a * C c - S a * S c * S b * 1
    linear_combination (-(S a * S c * (z - 1))) * h
  · rfl
  · show S a * S c - C a * C c * S b * z = S a * S c - C a * C c * S b * 1
    linear_combination (-(C a * C c * (z - 1))) * h
  · show -(C a * S c) - S a * C c * S b * z = -(C a * S c) - S a * C c * S b * 1
    linear_combination (-(S a * C c * (z - 1))) * h
  · rfl

/-- **Five boundary faces.** If `sin a`, `cos a`, `sin c`, `cos c` or `sin b` vanishes, the standard
form with any unit phase is a rephasing of the standard form with phase `1`. -/
theorem face_removable {a b c : ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (h : S a = 0 ∨ C a = 0 ∨ S c = 0 ∨ C c = 0 ∨ S b = 0) :
    Rephased (standardForm a b c z) (standardForm a b c 1) := by
  have hcz := norm_conj_unit hz
  rcases h with h | h | h | h | h
  · exact ⟨_, _, units3 hz norm_one norm_one, units3 hcz norm_one norm_one, face_sin_a hz h⟩
  · exact ⟨_, _, units3 hz norm_one norm_one, units3 norm_one hcz norm_one, face_cos_a hz h⟩
  · exact ⟨_, _, units3 norm_one norm_one hcz, units3 norm_one norm_one hz, face_sin_c hz h⟩
  · exact ⟨_, _, units3 norm_one hcz norm_one, units3 norm_one norm_one hz, face_cos_c hz h⟩
  · rw [face_sin_b z h]
    exact rephased_refl _

/-- A standard form with a real phase is a real matrix. -/
theorem standardForm_real (a b c : ℝ) {z : ℂ} (h : z.im = 0) :
    IsRealMat (standardForm a b c z) := by
  have hzc : conj z = z := Complex.conj_eq_iff_im.mpr h
  refine fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) <;>
    apply Complex.conj_eq_iff_im.mp <;>
    simp only [std_00, std_01, std_02, std_10, std_11, std_12, std_20, std_21, std_22,
      map_mul, map_sub, map_neg, realC, realS, hzc]

/-- **The sixth boundary face.** A unitary three by three matrix with zeros at the entries
`(0, 0)`, `(0, 1)`, `(1, 2)`, `(2, 2)` consists of one unit entry and a unitary two by two corner;
all of its phases can be removed. -/
theorem corner {V : Mat3} (h : IsUnitaryMat V) (h00 : V 0 0 = 0) (h01 : V 0 1 = 0)
    (h12 : V 1 2 = 0) (h22 : V 2 2 = 0) : PhaseRemovable V := by
  have hB : IsUnitaryMat (!![V 1 0, V 1 1; V 2 0, V 2 1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    have r11 := unitary_row_eq h 1
    have r22 := unitary_row_eq h 2
    have r12 := unitary_row_ne h (i := 1) (k := 2) (by norm_num [Fin.ext_iff])
    have r21 := unitary_row_ne h (i := 2) (k := 1) (by norm_num [Fin.ext_iff])
    rw [Fin.sum_univ_three] at r11 r22 r12 r21
    unfold IsUnitaryMat
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    revert i j
    refine fin2_forall (fin2_forall ?_ ?_) (fin2_forall ?_ ?_)
    · show V 1 0 * conj (V 1 0) + V 1 1 * conj (V 1 1) = 1
      linear_combination r11 - conj (V 1 2) * h12
    · show V 1 0 * conj (V 2 0) + V 1 1 * conj (V 2 1) = 0
      linear_combination r12 - conj (V 2 2) * h12
    · show V 2 0 * conj (V 1 0) + V 2 1 * conj (V 1 1) = 0
      linear_combination r21 - conj (V 1 2) * h22
    · show V 2 0 * conj (V 2 0) + V 2 1 * conj (V 2 1) = 1
      linear_combination r22 - conj (V 2 2) * h22
  obtain ⟨t, -, ht⟩ := two_standard hB
  obtain ⟨p, q, hp, hq, e⟩ := rephased_entry ht
  obtain ⟨u, hu, eu⟩ := unphase (V 0 2)
  refine ⟨diagonal ![u, p 0, p 1] * V * diagonal ![q 0, q 1, 1], ?_, _, _,
    units3 hu (hp 0) (hp 1), units3 (hq 0) (hq 1) norm_one, rfl⟩
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  revert i j
  refine fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)
  · show (u * V 0 0 * q 0).im = 0
    rw [h00, mul_zero, zero_mul, Complex.zero_im]
  · show (u * V 0 1 * q 1).im = 0
    rw [h01, mul_zero, zero_mul, Complex.zero_im]
  · show (u * V 0 2 * 1).im = 0
    rw [mul_one, mul_comm, eu, Complex.ofReal_im]
  · have k := rot2_real t 0 0
    rw [e 0 0] at k
    exact k
  · have k := rot2_real t 0 1
    rw [e 0 1] at k
    exact k
  · show (p 0 * V 1 2 * 1).im = 0
    rw [h12, mul_zero, zero_mul, Complex.zero_im]
  · have k := rot2_real t 1 0
    rw [e 1 0] at k
    exact k
  · have k := rot2_real t 1 1
    rw [e 1 1] at k
    exact k
  · show (p 1 * V 2 2 * 1).im = 0
    rw [h22, mul_zero, zero_mul, Complex.zero_im]

/-- If the Jarlskog quantity of a standard form vanishes, all of its phases can be removed. -/
theorem std_removable_of_jarlskog {a b c : ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (h : jarlskog (standardForm a b c z) = 0) : PhaseRemovable (standardForm a b c z) := by
  rw [jarlskog_standardForm] at h
  have real1 : PhaseRemovable (standardForm a b c 1) :=
    phaseRemovable_of_real (standardForm_real a b c Complex.one_im)
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact (phaseRemovable_congr
                (face_removable hz (Or.inr (Or.inl (C_zero h))))).mpr real1
            · exact (phaseRemovable_congr (face_removable hz (Or.inl (S_zero h)))).mpr real1
          · exact (phaseRemovable_congr
              (face_removable hz (Or.inr (Or.inr (Or.inr (Or.inl (C_zero h))))))).mpr real1
        · exact (phaseRemovable_congr
            (face_removable hz (Or.inr (Or.inr (Or.inl (S_zero h)))))).mpr real1
      · have hb : C b = 0 := C_zero (pow_eq_zero_iff two_ne_zero |>.mp h)
        refine corner (standardForm_unitary a b c hz) ?_ ?_ ?_ ?_
        · rw [std_00, hb, mul_zero]
        · rw [std_01, hb, mul_zero]
        · rw [std_12, hb, mul_zero]
        · rw [std_22, hb, mul_zero]
    · exact (phaseRemovable_congr
        (face_removable hz (Or.inr (Or.inr (Or.inr (Or.inr (S_zero h))))))).mpr real1
  · exact phaseRemovable_of_real (standardForm_real a b c h)

/-- For a standard form: the phases can be removed exactly when the Jarlskog quantity vanishes. -/
theorem std_removable_iff (a b c : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    PhaseRemovable (standardForm a b c z) ↔ jarlskog (standardForm a b c z) = 0 :=
  ⟨jarlskog_of_phaseRemovable, std_removable_of_jarlskog hz⟩

/-- **The vanishing criterion.** The phases of a unitary three by three matrix can be removed
exactly when its Jarlskog quantity vanishes. -/
theorem phaseRemovable_iff_jarlskog {V : Mat3} (hV : IsUnitaryMat V) :
    PhaseRemovable V ↔ jarlskog V = 0 := by
  obtain ⟨a, b, c, z, -, -, -, hz, h⟩ := exists_standardForm hV
  rw [phaseRemovable_congr h, std_removable_iff a b c hz, jarlskog_rephased h]

/-- For angles in the closed quadrant, the Jarlskog quantity of a standard form vanishes exactly
when some angle is an end point of the quadrant or the phase is real. -/
theorem jarlskog_std_eq_zero_iff {a b c : ℝ} (z : ℂ)
    (ha : InQuadrant a) (hb : InQuadrant b) (hc : InQuadrant c) :
    jarlskog (standardForm a b c z) = 0 ↔
      ¬ (InOpenQuadrant a ∧ InOpenQuadrant b ∧ InOpenQuadrant c ∧ z.im ≠ 0) := by
  rw [jarlskog_standardForm]
  constructor
  · rintro h ⟨oa, ob, oc, hz⟩
    have K : 0 < Real.cos a * Real.sin a * Real.cos c * Real.sin c * Real.cos b ^ 2 *
        Real.sin b :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (cos_pos_o oa) (sin_pos_o oa)) (cos_pos_o oc))
        (sin_pos_o oc)) (pow_pos (cos_pos_o ob) 2)) (sin_pos_o ob)
    exact hz ((mul_eq_zero.mp h).resolve_left K.ne')
  · intro h
    by_contra hne
    apply h
    have h1 := left_ne_zero_of_mul hne
    have h2 := left_ne_zero_of_mul h1
    have h3 := left_ne_zero_of_mul h2
    have h4 := left_ne_zero_of_mul h3
    have h5 := left_ne_zero_of_mul h4
    exact ⟨open_of_ne ha (right_ne_zero_of_mul h5) (left_ne_zero_of_mul h5),
      open_of_ne hb (right_ne_zero_of_mul h1) (pow_ne_zero_iff two_ne_zero |>.mp
        (right_ne_zero_of_mul h2)),
      open_of_ne hc (right_ne_zero_of_mul h3) (right_ne_zero_of_mul h4),
      right_ne_zero_of_mul hne⟩

theorem pi4_open : InOpenQuadrant (Real.pi / 4) :=
  ⟨by positivity, by linarith [Real.pi_pos]⟩

/-- The standard form with all three angles `π/4` and phase `i` has Jarlskog quantity
`sqrt 2 / 16`. -/
theorem jarlskog_witness :
    jarlskog (standardForm (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) Complex.I) =
      Real.sqrt 2 / 16 := by
  rw [jarlskog_standardForm, Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.I_im]
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination
    (Real.sqrt 2 / 128 * ((Real.sqrt 2) ^ 4 + 2 * (Real.sqrt 2) ^ 2 + 4)) * h

/-- A unitary three by three matrix whose phases cannot be removed. -/
theorem exists_not_removable :
    ∃ V : Mat3, IsUnitaryMat V ∧ jarlskog V ≠ 0 ∧ ¬ PhaseRemovable V := by
  have hJ : jarlskog (standardForm (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) Complex.I) ≠ 0 := by
    rw [jarlskog_witness]
    positivity
  exact ⟨_, standardForm_unitary _ _ _ Complex.norm_I, hJ,
    fun k => hJ (jarlskog_of_phaseRemovable k)⟩

open Module

/-! ## 8. Any number of generations: the count of first-order directions -/

/-- The skew-Hermitian matrices `Xᴴ = -X`: the solutions of the unitarity equation `U * Uᴴ = 1`
to first order at the identity. -/
def skewHermitian (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | Xᴴ = -X}
  add_mem' := by
    intro X Y hX hY
    simp only [Set.mem_setOf_eq] at hX hY ⊢
    rw [Matrix.conjTranspose_add, hX, hY, neg_add]
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Matrix.conjTranspose_zero, neg_zero]
  smul_mem' := by
    intro r X hX
    simp only [Set.mem_setOf_eq] at hX ⊢
    rw [Matrix.conjTranspose_smul, hX, star_trivial, smul_neg]

/-- The Hermitian matrices `Xᴴ = X`. -/
def hermitianMats (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | Xᴴ = X}
  add_mem' := by
    intro X Y hX hY
    simp only [Set.mem_setOf_eq] at hX hY ⊢
    rw [Matrix.conjTranspose_add, hX, hY]
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Matrix.conjTranspose_zero]
  smul_mem' := by
    intro r X hX
    simp only [Set.mem_setOf_eq] at hX ⊢
    rw [Matrix.conjTranspose_smul, hX, star_trivial]

theorem herm_sup_skew (n : ℕ) : hermitianMats n ⊔ skewHermitian n = ⊤ := by
  refine eq_top_iff.2 fun X _ =>
    Submodule.mem_sup.2 ⟨(1 / 2 : ℝ) • (X + Xᴴ), ?_, (1 / 2 : ℝ) • (X - Xᴴ), ?_, ?_⟩
  · show ((1 / 2 : ℝ) • (X + Xᴴ))ᴴ = (1 / 2 : ℝ) • (X + Xᴴ)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      star_trivial, add_comm]
  · show ((1 / 2 : ℝ) • (X - Xᴴ))ᴴ = -((1 / 2 : ℝ) • (X - Xᴴ))
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      star_trivial, ← smul_neg, neg_sub]
  · rw [← smul_add, show X + Xᴴ + (X - Xᴴ) = (2 : ℝ) • X by rw [two_smul]; abel, smul_smul]
    norm_num

theorem herm_inf_skew (n : ℕ) : hermitianMats n ⊓ skewHermitian n = ⊥ := by
  refine eq_bot_iff.2 fun X hX => ?_
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hX
  have e1 : Xᴴ = X := h1
  have e2 : Xᴴ = -X := h2
  rw [Submodule.mem_bot]
  ext i j
  have f1 := congrFun (congrFun e1 i) j
  have f2 := congrFun (congrFun e2 i) j
  rw [Matrix.neg_apply] at f2
  rw [Matrix.zero_apply]
  linear_combination (f2 - f1) / 2

/-- Multiplication by `i`, a real-linear map. -/
def mulI (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := Complex.I • X
  map_add' X Y := smul_add _ _ _
  map_smul' r X := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, RingHom.id_apply]
    ring

theorem mulI_injective (n : ℕ) : Function.Injective (mulI n) := by
  intro X Y h
  have h2 : (-Complex.I) • mulI n X = (-Complex.I) • mulI n Y := by rw [h]
  simp only [mulI, LinearMap.coe_mk, AddHom.coe_mk, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
    one_smul] at h2
  exact h2

/-- Multiplication by `i` carries the Hermitian matrices onto the skew-Hermitian ones. -/
theorem herm_map (n : ℕ) : (hermitianMats n).map (mulI n) = skewHermitian n := by
  ext X
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    have hY' : Yᴴ = Y := hY
    show (Complex.I • Y)ᴴ = -(Complex.I • Y)
    rw [Matrix.conjTranspose_smul, hY', Complex.star_def, Complex.conj_I, neg_smul]
  · intro hX
    have hX' : Xᴴ = -X := hX
    refine ⟨(-Complex.I) • X, ?_, ?_⟩
    · show ((-Complex.I) • X)ᴴ = (-Complex.I) • X
      rw [Matrix.conjTranspose_smul, hX', star_neg, Complex.star_def, Complex.conj_I, neg_neg,
        smul_neg, neg_smul]
    · show Complex.I • ((-Complex.I) • X) = X
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

theorem finrank_matC (n : ℕ) : finrank ℝ (Matrix (Fin n) (Fin n) ℂ) = 2 * n ^ 2 := by
  rw [Module.finrank_matrix, Fintype.card_fin, Complex.finrank_real_complex]
  ring

/-- **The skew-Hermitian matrices form a real space of dimension `n ^ 2`.** -/
theorem finrank_skewHermitian (n : ℕ) : finrank ℝ (skewHermitian n) = n ^ 2 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (hermitianMats n) (skewHermitian n)
  rw [herm_sup_skew, herm_inf_skew, finrank_top, finrank_bot, add_zero, finrank_matC] at h1
  have h2 : finrank ℝ (hermitianMats n) = finrank ℝ (skewHermitian n) := by
    rw [← herm_map]
    exact (Submodule.equivMapOfInjective (mulI n) (mulI_injective n) (hermitianMats n)).finrank_eq
  omega

/-- The real skew-symmetric matrices `Aᵀ = -A`: the first-order directions of the real
rotations. -/
def skewSymmetric (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | Aᵀ = -A}
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_setOf_eq] at hA hB ⊢
    rw [Matrix.transpose_add, hA, hB, neg_add]
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Matrix.transpose_zero, neg_zero]
  smul_mem' := by
    intro r A hA
    simp only [Set.mem_setOf_eq] at hA ⊢
    rw [Matrix.transpose_smul, hA, smul_neg]

/-- The real symmetric matrices `Aᵀ = A`. -/
def symmetricMats (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | Aᵀ = A}
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_setOf_eq] at hA hB ⊢
    rw [Matrix.transpose_add, hA, hB]
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Matrix.transpose_zero]
  smul_mem' := by
    intro r A hA
    simp only [Set.mem_setOf_eq] at hA ⊢
    rw [Matrix.transpose_smul, hA]

theorem sym_sup_skew (n : ℕ) : symmetricMats n ⊔ skewSymmetric n = ⊤ := by
  refine eq_top_iff.2 fun A _ =>
    Submodule.mem_sup.2 ⟨(1 / 2 : ℝ) • (A + Aᵀ), ?_, (1 / 2 : ℝ) • (A - Aᵀ), ?_, ?_⟩
  · show ((1 / 2 : ℝ) • (A + Aᵀ))ᵀ = (1 / 2 : ℝ) • (A + Aᵀ)
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  · show ((1 / 2 : ℝ) • (A - Aᵀ))ᵀ = -((1 / 2 : ℝ) • (A - Aᵀ))
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg,
      neg_sub]
  · rw [← smul_add, show A + Aᵀ + (A - Aᵀ) = (2 : ℝ) • A by rw [two_smul]; abel, smul_smul]
    norm_num

theorem sym_inf_skew (n : ℕ) : symmetricMats n ⊓ skewSymmetric n = ⊥ := by
  refine eq_bot_iff.2 fun A hA => ?_
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hA
  have e1 : Aᵀ = A := h1
  have e2 : Aᵀ = -A := h2
  rw [Submodule.mem_bot]
  ext i j
  have f1 := congrFun (congrFun e1 i) j
  have f2 := congrFun (congrFun e2 i) j
  rw [Matrix.neg_apply] at f2
  rw [Matrix.zero_apply]
  linarith

theorem finrank_matR (n : ℕ) : finrank ℝ (Matrix (Fin n) (Fin n) ℝ) = n ^ 2 := by
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  ring

/-- The symmetric matrices with zero diagonal. -/
def zeroDiag (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | Aᵀ = A ∧ ∀ i, A i i = 0}
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_setOf_eq] at hA hB ⊢
    obtain ⟨hA, hA0⟩ := hA
    obtain ⟨hB, hB0⟩ := hB
    exact ⟨by rw [Matrix.transpose_add, hA, hB],
      fun i => by rw [Matrix.add_apply, hA0, hB0, add_zero]⟩
  zero_mem' := by
    simp only [Set.mem_setOf_eq]
    exact ⟨Matrix.transpose_zero, fun i => rfl⟩
  smul_mem' := by
    intro r A hA
    simp only [Set.mem_setOf_eq] at hA ⊢
    obtain ⟨hA, hA0⟩ := hA
    exact ⟨by rw [Matrix.transpose_smul, hA],
      fun i => by rw [Matrix.smul_apply, hA0, smul_zero]⟩

/-- The diagonal matrices, as a linear map from their diagonals. -/
def diagL (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun v := Matrix.diagonal v
  map_add' v w := (Matrix.diagonal_add v w).symm
  map_smul' r v := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.diagonal_apply_ne _ h]

theorem diagL_injective (n : ℕ) : Function.Injective (diagL n) :=
  fun _ _ h => Matrix.diagonal_injective h

theorem finrank_diag (n : ℕ) : finrank ℝ (LinearMap.range (diagL n)) = n := by
  rw [LinearMap.finrank_range_of_inj (diagL_injective n), Module.finrank_fin_fun]

theorem zeroDiag_sup_diag (n : ℕ) :
    zeroDiag n ⊔ LinearMap.range (diagL n) = symmetricMats n := by
  apply le_antisymm
  · apply sup_le
    · intro A hA
      exact (show Aᵀ = A ∧ ∀ i, A i i = 0 from hA).1
    · intro A hA
      obtain ⟨v, e⟩ := LinearMap.mem_range.1 hA
      have e' : Matrix.diagonal v = A := e
      show Aᵀ = A
      rw [← e']
      exact Matrix.diagonal_transpose v
  · intro A hA
    have hA' : Aᵀ = A := hA
    refine Submodule.mem_sup.2 ⟨A - Matrix.diagonal (fun i => A i i), ?_,
      Matrix.diagonal (fun i => A i i), LinearMap.mem_range.2 ⟨fun i => A i i, rfl⟩,
      sub_add_cancel _ _⟩
    show (A - Matrix.diagonal fun i => A i i)ᵀ = A - Matrix.diagonal (fun i => A i i) ∧
      ∀ i, (A - Matrix.diagonal fun i => A i i) i i = 0
    refine ⟨by rw [Matrix.transpose_sub, hA', Matrix.diagonal_transpose], fun i => ?_⟩
    rw [Matrix.sub_apply, Matrix.diagonal_apply_eq, sub_self]

theorem zeroDiag_inf_diag (n : ℕ) : zeroDiag n ⊓ LinearMap.range (diagL n) = ⊥ := by
  refine eq_bot_iff.2 fun A hA => ?_
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hA
  obtain ⟨v, e⟩ := LinearMap.mem_range.1 h2
  have e' : Matrix.diagonal v = A := e
  have h0 : ∀ i, A i i = 0 := (show Aᵀ = A ∧ ∀ i, A i i = 0 from h1).2
  have hv : v = 0 := by
    funext i
    have k := h0 i
    rwa [← e', Matrix.diagonal_apply_eq] at k
  rw [Submodule.mem_bot, ← e', hv]
  exact Matrix.diagonal_zero

/-- The sign flip on and below the diagonal. -/
def flipLower (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun A := Matrix.of fun i j => if i < j then A i j else -A i j
  map_add' A B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' r A := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem flipLower_flipLower (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    flipLower n (flipLower n A) = A := by
  ext i j
  simp only [flipLower, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  split_ifs <;> simp

theorem flipLower_injective (n : ℕ) : Function.Injective (flipLower n) := fun A B h => by
  rw [← flipLower_flipLower n A, ← flipLower_flipLower n B, h]

/-- The sign flip carries the zero-diagonal symmetric matrices onto the skew-symmetric ones. -/
theorem zeroDiag_map (n : ℕ) : (zeroDiag n).map (flipLower n) = skewSymmetric n := by
  ext B
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨hs, h0⟩ := (show Aᵀ = A ∧ ∀ i, A i i = 0 from hA)
    show (flipLower n A)ᵀ = -(flipLower n A)
    ext i j
    have e : A j i = A i j := by
      have k := congrFun (congrFun hs i) j
      rwa [Matrix.transpose_apply] at k
    simp only [flipLower, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.neg_apply]
    rcases lt_trichotomy i j with h | h | h
    · rw [if_neg (not_lt.2 h.le), if_pos h, e]
    · rw [← h]
      simp [h0]
    · rw [if_pos h, if_neg (not_lt.2 h.le), e, neg_neg]
  · intro hB
    have hs : Bᵀ = -B := hB
    have e : ∀ i j, B j i = -B i j := fun i j => by
      have k := congrFun (congrFun hs i) j
      rwa [Matrix.transpose_apply, Matrix.neg_apply] at k
    refine ⟨flipLower n B, ?_, flipLower_flipLower n B⟩
    show (flipLower n B)ᵀ = flipLower n B ∧ ∀ i, (flipLower n B) i i = 0
    refine ⟨?_, fun i => ?_⟩
    · ext i j
      simp only [flipLower, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply,
        Matrix.of_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · rw [if_neg (not_lt.2 h.le), if_pos h, e i j, neg_neg]
      · rfl
      · rw [if_pos h, if_neg (not_lt.2 h.le), e i j]
    · have k := e i i
      simp only [flipLower, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, lt_irrefl,
        if_false]
      linarith

theorem finrank_skew_aux (n : ℕ) : 2 * finrank ℝ (skewSymmetric n) + n = n ^ 2 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (symmetricMats n) (skewSymmetric n)
  rw [sym_sup_skew, sym_inf_skew, finrank_top, finrank_bot, add_zero, finrank_matR] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (zeroDiag n) (LinearMap.range (diagL n))
  rw [zeroDiag_sup_diag, zeroDiag_inf_diag, finrank_bot, add_zero, finrank_diag] at h2
  have h3 : finrank ℝ (zeroDiag n) = finrank ℝ (skewSymmetric n) := by
    rw [← zeroDiag_map]
    exact (Submodule.equivMapOfInjective (flipLower n) (flipLower_injective n)
      (zeroDiag n)).finrank_eq
  omega

theorem mul_pred_add (n : ℕ) : n * (n - 1) + n = n ^ 2 := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [Nat.add_sub_cancel]
    ring

/-- **The real skew-symmetric matrices form a space of dimension `n (n - 1) / 2`.** -/
theorem finrank_skewSymmetric (n : ℕ) : finrank ℝ (skewSymmetric n) = n * (n - 1) / 2 := by
  have h := finrank_skew_aux n
  have h2 := mul_pred_add n
  omega

/-- The first-order unitary directions at `V`: the matrices `V * X` with `X` skew-Hermitian. -/
def tangentAt {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  (skewHermitian n).map (LinearMap.mulLeft ℝ V)

theorem mulLeft_injective {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : IsUnitaryMat V) :
    Function.Injective (LinearMap.mulLeft ℝ V) := by
  intro X Y h
  have h' : V * X = V * Y := h
  have t : Vᴴ * V = 1 := Matrix.mul_eq_one_comm.mp hV
  calc X = Vᴴ * (V * X) := by rw [← Matrix.mul_assoc, t, Matrix.one_mul]
    _ = Vᴴ * (V * Y) := by rw [h']
    _ = Y := by rw [← Matrix.mul_assoc, t, Matrix.one_mul]

/-- **At every unitary matrix the first-order unitary directions have dimension `n ^ 2`.** -/
theorem finrank_tangentAt {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : IsUnitaryMat V) :
    finrank ℝ (tangentAt V) = n ^ 2 := by
  rw [← finrank_skewHermitian n]
  exact (Submodule.equivMapOfInjective (LinearMap.mulLeft ℝ V) (mulLeft_injective hV)
    (skewHermitian n)).finrank_eq.symm

/-- The first-order unitary directions at a unitary `V` are exactly the solutions `Y` of the
linearized unitarity equation `Y * Vᴴ + V * Yᴴ = 0`. -/
theorem mem_tangentAt_iff {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : IsUnitaryMat V)
    (Y : Matrix (Fin n) (Fin n) ℂ) : Y ∈ tangentAt V ↔ Y * Vᴴ + V * Yᴴ = 0 := by
  have t : Vᴴ * V = 1 := Matrix.mul_eq_one_comm.mp hV
  constructor
  · rintro ⟨X, hX, rfl⟩
    have hX' : Xᴴ = -X := hX
    show V * X * Vᴴ + V * (V * X)ᴴ = 0
    rw [conjTranspose_mul, hX', Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    exact add_neg_cancel _
  · intro h
    refine ⟨Vᴴ * Y, ?_, ?_⟩
    · show (Vᴴ * Y)ᴴ = -(Vᴴ * Y)
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      have e : Vᴴ * (Y * Vᴴ + V * Yᴴ) * V = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
      rw [Matrix.mul_add, Matrix.add_mul] at e
      have e1 : Vᴴ * (Y * Vᴴ) * V = Vᴴ * Y := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, t, Matrix.mul_one]
      have e2 : Vᴴ * (V * Yᴴ) * V = Yᴴ * V := by
        rw [← Matrix.mul_assoc, t, Matrix.one_mul]
      rw [e1, e2] at e
      exact eq_neg_of_add_eq_zero_right e
    · show V * (Vᴴ * Y) = Y
      rw [← Matrix.mul_assoc, show V * Vᴴ = 1 from hV, Matrix.one_mul]

/-- **The rephasing differential at `V`**: row `j` turned at the rate `p.1 j` and column `k` at the
rate `p.2 k` move the entry `(j, k)` by `i (p.1 j + p.2 k) V j k`. -/
def rephaseDiff {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun p := Matrix.of fun j k => Complex.I * ((p.1 j + p.2 k : ℝ) : ℂ) * V j k
  map_add' p q := by
    ext j k
    simp only [Matrix.of_apply, Matrix.add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    ring
  map_smul' r p := by
    ext j k
    simp only [Matrix.of_apply, Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Complex.real_smul]
    push_cast
    ring

theorem rephaseDiff_apply {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) (j k : Fin n) :
    rephaseDiff V p j k = Complex.I * ((p.1 j + p.2 k : ℝ) : ℂ) * V j k := rfl

/-- The rephasing curve through `V` with the rates `p`. -/
def rephaseCurve {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (p : (Fin n → ℝ) × (Fin n → ℝ))
    (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun j => Complex.exp (((t * p.1 j : ℝ) : ℂ) * Complex.I)) * V *
    diagonal (fun k => Complex.exp (((t * p.2 k : ℝ) : ℂ) * Complex.I))

/-- Every point of the rephasing curve is a rephasing of `V`. -/
theorem rephaseCurve_rephased {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) (t : ℝ) : Rephased V (rephaseCurve V p t) :=
  ⟨_, _, fun _ => Complex.norm_exp_ofReal_mul_I _, fun _ => Complex.norm_exp_ofReal_mul_I _, rfl⟩

theorem rephaseCurve_entry {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) (t : ℝ) (j k : Fin n) :
    rephaseCurve V p t j k =
      Complex.exp (((t * p.1 j : ℝ) : ℂ) * Complex.I) * V j k *
        Complex.exp (((t * p.2 k : ℝ) : ℂ) * Complex.I) := by
  unfold rephaseCurve
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem exp_rate_hasDerivAt (a : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (((t * a : ℝ) : ℂ) * Complex.I)) ((a : ℂ) * Complex.I)
      0 := by
  have h0 : HasDerivAt (fun t : ℝ => ((t * a : ℝ) : ℂ) * Complex.I) ((a : ℂ) * Complex.I) 0 := by
    have k := (((hasDerivAt_id (0 : ℝ)).mul_const a).ofReal_comp).mul_const Complex.I
    simpa using k
  have k := h0.cexp
  simpa using k

/-- **`rephaseDiff V p` is the derivative of the rephasing curve**, entry by entry, at `t = 0`,
where the curve passes through `V`. -/
theorem rephaseCurve_hasDerivAt {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) (j k : Fin n) :
    rephaseCurve V p 0 j k = V j k ∧
      HasDerivAt (fun t : ℝ => rephaseCurve V p t j k) (rephaseDiff V p j k) 0 := by
  refine ⟨by rw [rephaseCurve_entry]; simp, ?_⟩
  have e : (fun t : ℝ => rephaseCurve V p t j k) = fun t : ℝ =>
      Complex.exp (((t * p.1 j : ℝ) : ℂ) * Complex.I) * V j k *
        Complex.exp (((t * p.2 k : ℝ) : ℂ) * Complex.I) :=
    funext fun t => rephaseCurve_entry V p t j k
  rw [e, rephaseDiff_apply]
  have k2 := ((exp_rate_hasDerivAt (p.1 j)).mul_const (V j k)).mul (exp_rate_hasDerivAt (p.2 k))
  refine k2.congr_deriv (Eq.symm ?_)
  simp
  ring

/-- The rephasing directions at `V`: the range of the rephasing differential. -/
def rephaseDirs {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.range (rephaseDiff V)

/-- The common turn: all rows at the rate `1` and all columns at the rate `-1`. -/
def commonTurn (n : ℕ) : (Fin n → ℝ) × (Fin n → ℝ) := (fun _ => 1, fun _ => -1)

theorem commonTurn_ne_zero {n : ℕ} (hn : 0 < n) : commonTurn n ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg Prod.fst h) ⟨0, hn⟩
  simp [commonTurn] at h1

/-- At a matrix with no zero entry, the only rates that move nothing are the multiples of the
common turn. -/
theorem rephaseDiff_ker {n : ℕ} (hn : 0 < n) {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : ∀ j k, V j k ≠ 0) :
    LinearMap.ker (rephaseDiff V) = Submodule.span ℝ {commonTurn n} := by
  ext p
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h' : ∀ j k, p.1 j + p.2 k = 0 := by
      intro j k
      have e := congrFun (congrFun h j) k
      rw [rephaseDiff_apply, Matrix.zero_apply, mul_assoc] at e
      have e2 := (mul_eq_zero.mp e).resolve_left Complex.I_ne_zero
      have e3 := (mul_eq_zero.mp e2).resolve_right (hV j k)
      exact_mod_cast e3
    refine ⟨p.1 ⟨0, hn⟩, ?_⟩
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · show p.1 ⟨0, hn⟩ * 1 = p.1 j
      linarith [h' j ⟨0, hn⟩, h' ⟨0, hn⟩ ⟨0, hn⟩]
    · show p.1 ⟨0, hn⟩ * -1 = p.2 j
      linarith [h' ⟨0, hn⟩ j]
  · rintro ⟨c, rfl⟩
    ext j k
    rw [rephaseDiff_apply]
    simp [commonTurn]

/-- **The rephasings act in exactly `2 n - 1` independent directions** at a matrix with no zero
entry: the rank of the rephasing differential. -/
theorem finrank_rephaseDirs {n : ℕ} (hn : 0 < n) {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : ∀ j k, V j k ≠ 0) : finrank ℝ (rephaseDirs V) = 2 * n - 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (rephaseDiff V)
  rw [rephaseDiff_ker hn hV, finrank_span_singleton (commonTurn_ne_zero hn), Module.finrank_prod,
    Module.finrank_fin_fun] at h1
  unfold rephaseDirs
  omega

theorem rephaseDiff_eq_diag {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    rephaseDiff V p = diagonal (fun j => Complex.I * (p.1 j : ℂ)) * V +
      V * diagonal (fun k => Complex.I * (p.2 k : ℂ)) := by
  ext j k
  rw [rephaseDiff_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  push_cast
  ring

theorem skew_diag {n : ℕ} (a : Fin n → ℝ) :
    (diagonal (fun j => Complex.I * (a j : ℂ)))ᴴ = -diagonal (fun j => Complex.I * (a j : ℂ)) := by
  rw [diagonal_conjTranspose, diagonal_neg]
  congr 1
  funext j
  show star (Complex.I * (a j : ℂ)) = -(Complex.I * (a j : ℂ))
  rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem skew_pair_mem {n : ℕ} {V D E : Matrix (Fin n) (Fin n) ℂ} (hV : IsUnitaryMat V)
    (hD : Dᴴ = -D) (hE : Eᴴ = -E) : D * V + V * E ∈ tangentAt V := by
  have hV' : V * Vᴴ = 1 := hV
  rw [mem_tangentAt_iff hV, Matrix.add_mul, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul, hD, hE, Matrix.mul_add]
  have e1 : D * V * Vᴴ = D := by rw [Matrix.mul_assoc, hV', Matrix.mul_one]
  have e2 : V * (Vᴴ * -D) = -D := by rw [← Matrix.mul_assoc, hV', Matrix.one_mul]
  rw [e1, e2, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

/-- The rephasing directions at a unitary matrix are first-order unitary directions. -/
theorem rephaseDirs_le_tangentAt {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : IsUnitaryMat V) :
    rephaseDirs V ≤ tangentAt V := by
  rintro Y ⟨p, rfl⟩
  rw [rephaseDiff_eq_diag]
  exact skew_pair_mem hV (skew_diag _) (skew_diag _)

/-- A real matrix read as a complex matrix. -/
def toC {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => ((O j k : ℝ) : ℂ)

theorem toC_apply {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    toC O j k = ((O j k : ℝ) : ℂ) := rfl

theorem toC_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : toC (A * B) = toC A * toC B := by
  ext j k
  simp only [toC_apply, Matrix.mul_apply]
  push_cast
  rfl

theorem toC_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (toC A)ᴴ = toC Aᵀ := by
  ext j k
  simp only [toC_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def,
    Complex.conj_ofReal]

theorem toC_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : toC (-A) = -toC A := by
  ext j k
  simp only [toC_apply, Matrix.neg_apply, Complex.ofReal_neg]

theorem toC_injective {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : toC A = toC B) : A = B := by
  ext j k
  exact Complex.ofReal_injective (entry_eq h j k)

theorem toC_real {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) : IsRealMat (toC O) :=
  fun _ _ => Complex.ofReal_im _

/-- A real orthogonal matrix is unitary. -/
theorem toC_unitary {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1) :
    IsUnitaryMat (toC O) := by
  unfold IsUnitaryMat
  rw [toC_conjTranspose, ← toC_mul, Matrix.mul_eq_one_comm.mp hO]
  ext j k
  by_cases h : j = k <;> simp [toC_apply, Matrix.one_apply, h]

/-- The first-order change of a real matrix `O` under a real direction `A`, read as a complex
matrix: `O * A`. -/
def rotationDiff {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun A := toC (O * A)
  map_add' A B := by
    rw [Matrix.mul_add]
    ext j k
    simp only [toC_apply, Matrix.add_apply, Complex.ofReal_add]
  map_smul' r A := by
    ext j k
    simp only [toC_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Complex.real_smul, Complex.ofReal_mul]

/-- The real rotation directions at a real matrix `O`: the matrices `O * A` with `A` real
skew-symmetric (the angles). -/
def rotationDirs {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  (skewSymmetric n).map (rotationDiff O)

theorem rotationDiff_injective {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1) :
    Function.Injective (rotationDiff O) := by
  intro A B h
  have h' : O * A = O * B := toC_injective h
  calc A = Oᵀ * (O * A) := by rw [← Matrix.mul_assoc, hO, Matrix.one_mul]
    _ = Oᵀ * (O * B) := by rw [h']
    _ = B := by rw [← Matrix.mul_assoc, hO, Matrix.one_mul]

/-- **At a real orthogonal matrix the real rotation directions have dimension `n (n - 1) / 2`.** -/
theorem finrank_rotationDirs {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1) :
    finrank ℝ (rotationDirs O) = n * (n - 1) / 2 := by
  rw [← finrank_skewSymmetric n]
  exact (Submodule.equivMapOfInjective (rotationDiff O) (rotationDiff_injective hO)
    (skewSymmetric n)).finrank_eq.symm

/-- The real rotation directions are first-order unitary directions. -/
theorem rotationDirs_le_tangentAt {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) :
    rotationDirs O ≤ tangentAt (toC O) := by
  rintro Y ⟨A, hA, rfl⟩
  have hA' : Aᵀ = -A := hA
  refine ⟨toC A, ?_, ?_⟩
  · show (toC A)ᴴ = -toC A
    rw [toC_conjTranspose, hA', toC_neg]
  · show toC O * toC A = toC (O * A)
    rw [toC_mul]

/-- At a real matrix, a rephasing direction that is also a real rotation direction is zero: the
first has imaginary entries, the second real ones. -/
theorem rephase_inf_rotation {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) :
    rephaseDirs (toC O) ⊓ rotationDirs O = ⊥ := by
  refine eq_bot_iff.2 fun Y hY => ?_
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hY
  clear hY
  obtain ⟨p, rfl⟩ := h1
  obtain ⟨A, -, hA⟩ := h2
  rw [Submodule.mem_bot]
  ext j k
  have e : (((O * A) j k : ℝ) : ℂ) =
      Complex.I * ((p.1 j + p.2 k : ℝ) : ℂ) * ((O j k : ℝ) : ℂ) := entry_eq hA j k
  have hre : (O * A) j k = 0 := by
    have h := congrArg Complex.re e
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, one_mul, zero_add, sub_self] at h
    exact h
  rw [Matrix.zero_apply, rephaseDiff_apply, toC_apply, ← e, hre, Complex.ofReal_zero]

theorem toC_ne_zero {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ} (hz : ∀ j k, O j k ≠ 0)
    (j k : Fin n) : toC O j k ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (hz j k)

theorem finrank_rephase_sup_rotation {n : ℕ} (hn : 0 < n) {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : Oᵀ * O = 1) (hz : ∀ j k, O j k ≠ 0) :
    finrank ℝ ↥(rephaseDirs (toC O) ⊔ rotationDirs O) = (2 * n - 1) + n * (n - 1) / 2 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (rephaseDirs (toC O)) (rotationDirs O)
  rw [rephase_inf_rotation, finrank_bot, add_zero, finrank_rephaseDirs hn (toC_ne_zero hz),
    finrank_rotationDirs hO] at h
  exact h

/-- The dimension of the quotient of the directions `T` by those of them that lie in `R`. -/
def quotRank {n : ℕ} (T R : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) : ℕ :=
  finrank ℝ (↥T ⧸ Submodule.comap T.subtype R)

theorem quotRank_add {n : ℕ} {T R : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (h : R ≤ T) :
    quotRank T R + finrank ℝ R = finrank ℝ T := by
  unfold quotRank
  rw [← Submodule.finrank_quotient_add_finrank (Submodule.comap T.subtype R),
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq]

theorem sq_pred {n : ℕ} (hn : 0 < n) : (n - 1) ^ 2 + (2 * n - 1) = n ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [Nat.add_sub_cancel, e]
  ring

theorem pred_mul_add_succ_mul (m : ℕ) : m * (m - 1) + (m + 1) * m = 2 * m ^ 2 := by
  cases m with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel]
    ring

theorem tri_sum {n : ℕ} (hn : 0 < n) :
    (n - 1) * (n - 2) / 2 + ((2 * n - 1) + n * (n - 1) / 2) = n ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e0 : m + 1 - 1 = m := by omega
  have e00 : m + 1 - 2 = m - 1 := by omega
  have e : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [e0, e00, e]
  have e1 : m * (m - 1) / 2 * 2 = m * (m - 1) :=
    Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self m)
  have e2 : (m + 1) * m / 2 * 2 = (m + 1) * m :=
    Nat.div_two_mul_two_of_even (by rw [mul_comm]; exact Nat.even_mul_succ_self m)
  have e3 := pred_mul_add_succ_mul m
  have e4 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
  omega

/-- **The quotient by the rephasings has dimension `(n - 1) ^ 2`** at a unitary matrix with no
zero entry. -/
theorem quotient_count {n : ℕ} (hn : 0 < n) {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : IsUnitaryMat V) (hz : ∀ j k, V j k ≠ 0) :
    quotRank (tangentAt V) (rephaseDirs V) = (n - 1) ^ 2 := by
  have h := quotRank_add (rephaseDirs_le_tangentAt hV)
  rw [finrank_tangentAt hV, finrank_rephaseDirs hn hz] at h
  have k := sq_pred hn
  omega

/-- **The phase directions number `(n - 1) (n - 2) / 2`**: at a real orthogonal matrix with no
zero entry, the first-order unitary directions modulo the rephasings and the real rotations. -/
theorem phase_count {n : ℕ} (hn : 0 < n) {O : Matrix (Fin n) (Fin n) ℝ} (hO : Oᵀ * O = 1)
    (hz : ∀ j k, O j k ≠ 0) :
    quotRank (tangentAt (toC O)) (rephaseDirs (toC O) ⊔ rotationDirs O) =
      (n - 1) * (n - 2) / 2 := by
  have hle : rephaseDirs (toC O) ⊔ rotationDirs O ≤ tangentAt (toC O) :=
    sup_le (rephaseDirs_le_tangentAt (toC_unitary hO)) (rotationDirs_le_tangentAt O)
  have h := quotRank_add hle
  rw [finrank_tangentAt (toC_unitary hO), finrank_rephase_sup_rotation hn hO hz] at h
  have k := tri_sum hn
  omega

/-- **The count of directions for any number `n ≥ 1` of generations.** Every number is the
dimension of a defined space:

* the skew-Hermitian matrices have dimension `n ^ 2` and the real skew-symmetric ones
  `n (n - 1) / 2`;
* at a unitary matrix with no zero entry the first-order unitary directions have dimension
  `n ^ 2`, the rephasing directions lie among them and have dimension `2 n - 1`, and the quotient
  has dimension `(n - 1) ^ 2`;
* at a real orthogonal matrix with no zero entry the real rotation directions lie among the
  first-order unitary directions, have dimension `n (n - 1) / 2` (the angles), meet the rephasing
  directions only in zero, and the quotient by both has dimension `(n - 1) (n - 2) / 2` (the
  phases that no rephasing removes). -/
theorem direction_count {n : ℕ} (hn : 0 < n) :
    finrank ℝ (skewHermitian n) = n ^ 2 ∧
    finrank ℝ (skewSymmetric n) = n * (n - 1) / 2 ∧
    (∀ V : Matrix (Fin n) (Fin n) ℂ, IsUnitaryMat V → (∀ j k, V j k ≠ 0) →
      finrank ℝ (tangentAt V) = n ^ 2 ∧ rephaseDirs V ≤ tangentAt V ∧
      finrank ℝ (rephaseDirs V) = 2 * n - 1 ∧
      quotRank (tangentAt V) (rephaseDirs V) = (n - 1) ^ 2) ∧
    (∀ O : Matrix (Fin n) (Fin n) ℝ, Oᵀ * O = 1 → (∀ j k, O j k ≠ 0) →
      rotationDirs O ≤ tangentAt (toC O) ∧
      finrank ℝ (rotationDirs O) = n * (n - 1) / 2 ∧
      rephaseDirs (toC O) ⊓ rotationDirs O = ⊥ ∧
      quotRank (tangentAt (toC O)) (rephaseDirs (toC O) ⊔ rotationDirs O) =
        (n - 1) * (n - 2) / 2) :=
  ⟨finrank_skewHermitian n, finrank_skewSymmetric n,
    fun _ hV hz => ⟨finrank_tangentAt hV, rephaseDirs_le_tangentAt hV, finrank_rephaseDirs hn hz,
      quotient_count hn hV hz⟩,
    fun O hO hz => ⟨rotationDirs_le_tangentAt O, finrank_rotationDirs hO, rephase_inf_rotation O,
      phase_count hn hO hz⟩⟩

/-! ## 13. Phase removal in terms of the two Hermitian matrices -/

theorem conjMat_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    conjMat (X * Y) = conjMat X * conjMat Y := by
  ext i j
  simp only [conjMat, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul]

theorem conjMat_conjTranspose {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    conjMat Xᴴ = (conjMat X)ᴴ := by
  ext i j
  simp only [conjMat, Matrix.of_apply, Matrix.conjTranspose_apply]
  rfl

theorem isRealMat_of_conjMat {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (h : conjMat X = X) :
    IsRealMat X :=
  fun i j => Complex.conj_eq_iff_im.mp (entry_eq h i j)

theorem isRealMat_diagonal {n : ℕ} (μ : Fin n → ℝ) :
    IsRealMat (diagonal (fun j => (μ j : ℂ))) := by
  intro i j
  rw [Matrix.diagonal_apply]
  split_ifs
  · exact Complex.ofReal_im _
  · exact Complex.zero_im

theorem isRealMat_one (n : ℕ) : IsRealMat (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs
  · exact Complex.one_im
  · exact Complex.zero_im

theorem conjMat_unitary {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (h : IsUnitaryMat X) :
    IsUnitaryMat (conjMat X) := by
  unfold IsUnitaryMat
  rw [← conjMat_conjTranspose, ← conjMat_mul, show X * Xᴴ = 1 from h,
    conjMat_of_real (isRealMat_one n)]

/-- The entrywise conjugate of an eigenframe of a real matrix is an eigenframe again. -/
theorem conjMat_eigenframe {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hR : IsRealMat R) (hA : IsEigenframe R μ A) :
    IsEigenframe R μ (conjMat A) := by
  refine ⟨conjMat_unitary hA.1, ?_⟩
  have e := congrArg conjMat hA.2
  rw [conjMat_mul, conjMat_mul, conjMat_of_real hR, conjMat_of_real (isRealMat_diagonal μ)] at e
  exact e

/-- A unitary change of basis carries eigenframes to eigenframes. -/
theorem eigenframe_change_basis {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℝ}
    {A W : Matrix (Fin n) (Fin n) ℂ} (hW : IsUnitaryMat W) (hA : IsEigenframe H μ A) :
    IsEigenframe (Wᴴ * H * W) μ (Wᴴ * A) := by
  have hW' : W * Wᴴ = 1 := hW
  refine ⟨isUnitaryMat_mul (isUnitaryMat_conjTranspose hW) hA.1, ?_⟩
  calc Wᴴ * H * W * (Wᴴ * A) = Wᴴ * H * (W * Wᴴ) * A := by simp only [Matrix.mul_assoc]
    _ = Wᴴ * (H * A) := by rw [hW', Matrix.mul_one, Matrix.mul_assoc]
    _ = Wᴴ * A * diagonal (fun j => (μ j : ℂ)) := by rw [hA.2, Matrix.mul_assoc]

/-- If one unitary change of basis makes both matrices real, the phases of the mixing matrix can
be removed. -/
theorem phaseRemovable_of_real_basis {n : ℕ} {Hu Hd : Matrix (Fin n) (Fin n) ℂ} {μ ν : Fin n → ℝ}
    {A B W : Matrix (Fin n) (Fin n) ℂ}
    (hμ : Function.Injective μ) (hν : Function.Injective ν)
    (hA : IsEigenframe Hu μ A) (hB : IsEigenframe Hd ν B)
    (hW : IsUnitaryMat W) (hu : IsRealMat (Wᴴ * Hu * W)) (hd : IsRealMat (Wᴴ * Hd * W)) :
    PhaseRemovable (Aᴴ * B) := by
  have hW' : W * Wᴴ = 1 := hW
  have fA := eigenframe_change_basis hW hA
  have fB := eigenframe_change_basis hW hB
  obtain ⟨d, hd', ed⟩ := eigenframe_freedom hμ fA (conjMat_eigenframe hu fA)
  obtain ⟨e, he', ee⟩ := eigenframe_freedom hν fB (conjMat_eigenframe hd fB)
  have key : Aᴴ * B = (Wᴴ * A)ᴴ * (Wᴴ * B) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc W,
      hW', Matrix.one_mul]
  have r : conjMat ((Wᴴ * A)ᴴ * (Wᴴ * B)) =
      diagonal (fun i => conj (d i)) * ((Wᴴ * A)ᴴ * (Wᴴ * B)) * diagonal e := by
    calc conjMat ((Wᴴ * A)ᴴ * (Wᴴ * B))
        = (conjMat (Wᴴ * A))ᴴ * conjMat (Wᴴ * B) := by
          rw [conjMat_mul ((Wᴴ * A)ᴴ) (Wᴴ * B), conjMat_conjTranspose]
      _ = (Wᴴ * A * diagonal d)ᴴ * (Wᴴ * B * diagonal e) := by rw [ed, ee]
      _ = (diagonal d)ᴴ * (Wᴴ * A)ᴴ * (Wᴴ * B * diagonal e) := by
          rw [conjTranspose_mul (Wᴴ * A) (diagonal d)]
      _ = diagonal (fun i => conj (d i)) * ((Wᴴ * A)ᴴ * (Wᴴ * B)) * diagonal e := by
          rw [diagonal_conjTranspose]
          simp only [Matrix.mul_assoc]
          rfl
  rw [phaseRemovable_iff_conj, key]
  exact ⟨fun i => conj (d i), e, fun i => norm_conj_unit (hd' i), he', r.symm⟩

/-- If the phases of the mixing matrix can be removed, one unitary change of basis makes both
matrices real. -/
theorem real_basis_of_phaseRemovable {n : ℕ} {Hu Hd : Matrix (Fin n) (Fin n) ℂ} {μ ν : Fin n → ℝ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsEigenframe Hu μ A) (hB : IsEigenframe Hd ν B) (h : PhaseRemovable (Aᴴ * B)) :
    ∃ W : Matrix (Fin n) (Fin n) ℂ,
      IsUnitaryMat W ∧ IsRealMat (Wᴴ * Hu * W) ∧ IsRealMat (Wᴴ * Hd * W) := by
  obtain ⟨X, hX, l, r, hl, hr, e⟩ := h
  have hWf : IsEigenframe Hu μ (A * diagonal (fun i => conj (l i))) :=
    eigenframe_rephase hA (fun i => norm_conj_unit (hl i))
  have hBf : IsEigenframe Hd ν (B * diagonal r) := eigenframe_rephase hB hr
  have t : (A * diagonal (fun i => conj (l i)))ᴴ * (A * diagonal (fun i => conj (l i))) = 1 :=
    Matrix.mul_eq_one_comm.mp hWf.1
  have e' : star (fun i => conj (l i)) = l := by
    funext i
    exact Complex.conj_conj (l i)
  have eX : (A * diagonal (fun i => conj (l i)))ᴴ * (B * diagonal r) = X := by
    rw [conjTranspose_mul A, diagonal_conjTranspose, e', ← e]
    simp only [Matrix.mul_assoc]
  refine ⟨A * diagonal (fun i => conj (l i)), hWf.1, ?_, ?_⟩
  · have k : (A * diagonal (fun i => conj (l i)))ᴴ * Hu * (A * diagonal (fun i => conj (l i))) =
        diagonal (fun j => (μ j : ℂ)) := by
      rw [Matrix.mul_assoc, hWf.2, ← Matrix.mul_assoc, t, Matrix.one_mul]
    rw [k]
    exact isRealMat_diagonal μ
  · have k : (A * diagonal (fun i => conj (l i)))ᴴ * Hd * (A * diagonal (fun i => conj (l i))) =
        X * diagonal (fun j => (ν j : ℂ)) * Xᴴ := by
      rw [← eX, conjTranspose_mul ((A * diagonal (fun i => conj (l i)))ᴴ) (B * diagonal r),
        conjTranspose_conjTranspose]
      nth_rewrite 1 [eigenframe_repr hBf]
      simp only [Matrix.mul_assoc]
    rw [k]
    apply isRealMat_of_conjMat
    rw [conjMat_mul, conjMat_mul, conjMat_conjTranspose, conjMat_of_real hX,
      conjMat_of_real (isRealMat_diagonal ν)]

/-- **Phase removal in terms of the two matrices.** For two matrices with eigenframes `A`, `B` for
pairwise distinct real eigenvalue lists, the phases of the mixing matrix `Aᴴ * B` can be removed
exactly when one unitary change of basis makes both matrices real. -/
theorem phaseRemovable_iff_real_basis {n : ℕ} {Hu Hd : Matrix (Fin n) (Fin n) ℂ}
    {μ ν : Fin n → ℝ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hμ : Function.Injective μ) (hν : Function.Injective ν)
    (hA : IsEigenframe Hu μ A) (hB : IsEigenframe Hd ν B) :
    PhaseRemovable (Aᴴ * B) ↔
      ∃ W : Matrix (Fin n) (Fin n) ℂ,
        IsUnitaryMat W ∧ IsRealMat (Wᴴ * Hu * W) ∧ IsRealMat (Wᴴ * Hd * W) := by
  constructor
  · exact real_basis_of_phaseRemovable hA hB
  · rintro ⟨W, hW, hu, hd⟩
    exact phaseRemovable_of_real_basis hμ hν hA hB hW hu hd

/-! ## 9. The boundary of the angle range: there the parameters are redundant -/

/-- **Five boundary faces: the phase is redundant.** If `a` or `c` is an end point of the closed
quadrant, or `b = 0` (stated through the vanishing sine or cosine), the standard forms with any
two unit phases are rephasings of each other. -/
theorem face_phase_redundant {a b c : ℝ} {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : Real.sin a = 0 ∨ Real.cos a = 0 ∨ Real.sin c = 0 ∨ Real.cos c = 0 ∨ Real.sin b = 0) :
    Rephased (standardForm a b c z) (standardForm a b c w) := by
  have h' : S a = 0 ∨ C a = 0 ∨ S c = 0 ∨ C c = 0 ∨ S b = 0 := by
    rcases h with h | h | h | h | h
    · exact Or.inl (S_zero h)
    · exact Or.inr (Or.inl (C_zero h))
    · exact Or.inr (Or.inr (Or.inl (S_zero h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (C_zero h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (S_zero h))))
  exact rephased_trans (face_removable hz h') (rephased_symm (face_removable hw h'))

theorem S_add (x y : ℝ) : S (x + y) = S x * C y + C x * S y := by
  unfold S C
  rw [Real.sin_add]
  push_cast
  ring

theorem C_add (x y : ℝ) : C (x + y) = C x * C y - S x * S y := by
  unfold S C
  rw [Real.cos_add]
  push_cast
  ring

theorem C_pi2 : C (Real.pi / 2) = 0 := C_zero Real.cos_pi_div_two

theorem S_pi2 : S (Real.pi / 2) = 1 := by rw [S, Real.sin_pi_div_two, Complex.ofReal_one]

/-- **The sixth boundary face: two of the angles are redundant.** If the middle angle is a right
angle and the phase is `1`, the standard form depends on the other two angles only through their
sum. -/
theorem face_right_angle {a c a' c' : ℝ} (h : a + c = a' + c') :
    standardForm a (Real.pi / 2) c 1 = standardForm a' (Real.pi / 2) c' 1 := by
  have hs : S a * C c + C a * S c = S a' * C c' + C a' * S c' := by rw [← S_add, ← S_add, h]
  have hc : C a * C c - S a * S c = C a' * C c' - S a' * S c' := by rw [← C_add, ← C_add, h]
  apply Matrix.ext
  refine fin3_forall (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_) (fin3_forall ?_ ?_ ?_)
  · show C a * C (Real.pi / 2) = C a' * C (Real.pi / 2)
    rw [C_pi2, mul_zero, mul_zero]
  · show S a * C (Real.pi / 2) = S a' * C (Real.pi / 2)
    rw [C_pi2, mul_zero, mul_zero]
  · rfl
  · show -(S a * C c) - C a * S c * S (Real.pi / 2) * 1 =
      -(S a' * C c') - C a' * S c' * S (Real.pi / 2) * 1
    rw [S_pi2]
    linear_combination -hs
  · show C a * C c - S a * S c * S (Real.pi / 2) * 1 =
      C a' * C c' - S a' * S c' * S (Real.pi / 2) * 1
    rw [S_pi2]
    linear_combination hc
  · show S c * C (Real.pi / 2) = S c' * C (Real.pi / 2)
    rw [C_pi2, mul_zero, mul_zero]
  · show S a * S c - C a * C c * S (Real.pi / 2) * 1 =
      S a' * S c' - C a' * C c' * S (Real.pi / 2) * 1
    rw [S_pi2]
    linear_combination -hc
  · show -(C a * S c) - S a * C c * S (Real.pi / 2) * 1 =
      -(C a' * S c') - S a' * C c' * S (Real.pi / 2) * 1
    rw [S_pi2]
    linear_combination -hs
  · show C c * C (Real.pi / 2) = C c' * C (Real.pi / 2)
    rw [C_pi2, mul_zero, mul_zero]

/-! ## 10. The phase as an angle, and the Jarlskog quantity of a matrix through its standard form -/

/-- Every unit complex number is `exp (i δ)` for an angle `δ` in `(-π, π]`. -/
theorem unit_eq_exp {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ δ : ℝ, δ ∈ Set.Ioc (-Real.pi) Real.pi ∧ z = Complex.exp (δ * Complex.I) := by
  refine ⟨z.arg, Complex.arg_mem_Ioc z, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  exact h.symm

/-- The angle `δ` in `(-π, π]` is determined by `exp (i δ)`. -/
theorem exp_phase_inj {δ ε : ℝ} (hδ : δ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hε : ε ∈ Set.Ioc (-Real.pi) Real.pi)
    (h : Complex.exp (δ * Complex.I) = Complex.exp (ε * Complex.I)) : δ = ε := by
  have h1 := congrArg Complex.arg h
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hδ,
    Complex.arg_cos_add_sin_mul_I hε] at h1
  exact h1

/-- The Jarlskog quantity of any matrix with a standard form, in terms of the four parameters. -/
theorem jarlskog_eq_of_standardForm {V : Mat3} {a b c : ℝ} {z : ℂ}
    (h : Rephased V (standardForm a b c z)) :
    jarlskog V =
      Real.cos a * Real.sin a * Real.cos c * Real.sin c * Real.cos b ^ 2 * Real.sin b * z.im := by
  rw [← jarlskog_rephased h, jarlskog_standardForm]

/-! ## 11. The counts at two and at three generations -/

/-- A real orthogonal two by two matrix with no zero entry. -/
def orth2 : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, 4 / 5; -(4 / 5), 3 / 5]

/-- A real orthogonal three by three matrix with no zero entry. -/
def orth3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 3, -(2 / 3), -(2 / 3); -(2 / 3), 1 / 3, -(2 / 3); -(2 / 3), -(2 / 3), 1 / 3]

theorem orth2_orthogonal : orth2ᵀ * orth2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [orth2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem orth2_ne_zero : ∀ j k, orth2 j k ≠ 0 := by
  intro j k
  fin_cases j <;> fin_cases k <;> simp [orth2]

theorem orth3_orthogonal : orth3ᵀ * orth3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [orth3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem orth3_ne_zero : ∀ j k, orth3 j k ≠ 0 := by
  intro j k
  fin_cases j <;> fin_cases k <;> simp [orth3]

/-- **Two generations, the count of directions**: at a real orthogonal two by two matrix with no
zero entry there are `4` first-order unitary directions, `3` rephasing directions, a quotient of
dimension `1`, `1` real rotation direction (one angle) and `0` phase directions. -/
theorem count_two {O : Matrix (Fin 2) (Fin 2) ℝ} (hO : Oᵀ * O = 1) (hz : ∀ j k, O j k ≠ 0) :
    finrank ℝ (tangentAt (toC O)) = 4 ∧ finrank ℝ (rephaseDirs (toC O)) = 3 ∧
    quotRank (tangentAt (toC O)) (rephaseDirs (toC O)) = 1 ∧
    finrank ℝ (rotationDirs O) = 1 ∧
    quotRank (tangentAt (toC O)) (rephaseDirs (toC O) ⊔ rotationDirs O) = 0 := by
  have h2 : 0 < 2 := by norm_num
  exact ⟨(finrank_tangentAt (toC_unitary hO)).trans (by norm_num),
    (finrank_rephaseDirs h2 (toC_ne_zero hz)).trans (by norm_num),
    (quotient_count h2 (toC_unitary hO) (toC_ne_zero hz)).trans (by norm_num),
    (finrank_rotationDirs hO).trans (by norm_num),
    (phase_count h2 hO hz).trans (by norm_num)⟩

/-- **Three generations, the count of directions**: at a real orthogonal three by three matrix
with no zero entry there are `9` first-order unitary directions, `5` rephasing directions, a
quotient of dimension `4`, `3` real rotation directions (three angles) and `1` phase direction. -/
theorem count_three {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) (hz : ∀ j k, O j k ≠ 0) :
    finrank ℝ (tangentAt (toC O)) = 9 ∧ finrank ℝ (rephaseDirs (toC O)) = 5 ∧
    quotRank (tangentAt (toC O)) (rephaseDirs (toC O)) = 4 ∧
    finrank ℝ (rotationDirs O) = 3 ∧
    quotRank (tangentAt (toC O)) (rephaseDirs (toC O) ⊔ rotationDirs O) = 1 := by
  have h3 : 0 < 3 := by norm_num
  exact ⟨(finrank_tangentAt (toC_unitary hO)).trans (by norm_num),
    (finrank_rephaseDirs h3 (toC_ne_zero hz)).trans (by norm_num),
    (quotient_count h3 (toC_unitary hO) (toC_ne_zero hz)).trans (by norm_num),
    (finrank_rotationDirs hO).trans (by norm_num),
    (phase_count h3 hO hz).trans (by norm_num)⟩

/-! ## 12. The consolidated statement for three generations -/

/-- **Three generations of mixing carry exactly three angles and one phase, and that phase is the
one no rephasing removes.** All matrices are three by three.

1. (What a mixing matrix is.) For two matrices `Hu`, `Hd` with unitary eigenframes `A`, `B` for
   pairwise distinct real eigenvalue lists, the mixing matrix `Aᴴ * B` is unitary, the mixing
   matrices obtained from all eigenframes are exactly the rephasings of `Aᴴ * B`, and the phases
   of `Aᴴ * B` can be removed exactly when one unitary change of basis makes `Hu` and `Hd` real.
2. Every unitary matrix is the mixing matrix of such a pair of Hermitian matrices.
3. For every value of the three angles and every unit phase the standard form is unitary.
4. Every unitary matrix is a rephasing of a standard form with three angles in the closed quadrant
   and one unit phase: three angles and one phase suffice.
5. If a matrix has a standard form with all three angles in the open quadrant, every standard form
   of it has the same three angles and the same phase: generically none of the four is redundant.
6. The phases of a unitary matrix can be removed exactly when its Jarlskog quantity vanishes.
7. In terms of a standard form of the matrix: exactly when an angle is an end point of the quadrant
   or the phase is real.
8. A unitary matrix with nonzero Jarlskog quantity exists: no phase at all does not suffice.
9. Two real standard forms (phase `1`), the first with angles in the open quadrant, are rephasings
   of each other only if their angles agree: all three angles are needed.
10. To first order at a real orthogonal matrix with no zero entry there are three real rotation
    directions and one phase direction left after the rephasings and the rotations. -/
theorem three_generations :
    (∀ (Hu Hd : Mat3) (μ ν : Fin 3 → ℝ) (A B : Mat3),
      Function.Injective μ → Function.Injective ν →
      IsEigenframe Hu μ A → IsEigenframe Hd ν B →
      IsUnitaryMat (Aᴴ * B) ∧
        (∀ W : Mat3, (∃ A' B' : Mat3, IsEigenframe Hu μ A' ∧ IsEigenframe Hd ν B' ∧
          A'ᴴ * B' = W) ↔ Rephased (Aᴴ * B) W) ∧
        (PhaseRemovable (Aᴴ * B) ↔
          ∃ W : Mat3, IsUnitaryMat W ∧ IsRealMat (Wᴴ * Hu * W) ∧ IsRealMat (Wᴴ * Hd * W))) ∧
    (∀ V : Mat3, IsUnitaryMat V →
      ∃ (Hu Hd : Mat3) (μ ν : Fin 3 → ℝ) (A B : Mat3),
        Huᴴ = Hu ∧ Hdᴴ = Hd ∧ Function.Injective μ ∧ Function.Injective ν ∧
        IsEigenframe Hu μ A ∧ IsEigenframe Hd ν B ∧ Aᴴ * B = V) ∧
    (∀ (a b c : ℝ) (z : ℂ), ‖z‖ = 1 → IsUnitaryMat (standardForm a b c z)) ∧
    (∀ V : Mat3, IsUnitaryMat V →
      ∃ (a b c : ℝ) (z : ℂ), InQuadrant a ∧ InQuadrant b ∧ InQuadrant c ∧ ‖z‖ = 1 ∧
        Rephased V (standardForm a b c z)) ∧
    (∀ (V : Mat3) (a b c d e f : ℝ) (z w : ℂ),
      InOpenQuadrant a → InOpenQuadrant b → InOpenQuadrant c → ‖z‖ = 1 →
      InQuadrant d → InQuadrant e → InQuadrant f → ‖w‖ = 1 →
      Rephased V (standardForm a b c z) → Rephased V (standardForm d e f w) →
      a = d ∧ b = e ∧ c = f ∧ z = w) ∧
    (∀ V : Mat3, IsUnitaryMat V → (PhaseRemovable V ↔ jarlskog V = 0)) ∧
    (∀ (V : Mat3) (a b c : ℝ) (z : ℂ),
      InQuadrant a → InQuadrant b → InQuadrant c → ‖z‖ = 1 →
      Rephased V (standardForm a b c z) →
      (PhaseRemovable V ↔
        ¬ (InOpenQuadrant a ∧ InOpenQuadrant b ∧ InOpenQuadrant c ∧ z.im ≠ 0))) ∧
    (∃ V : Mat3, IsUnitaryMat V ∧ jarlskog V ≠ 0 ∧ ¬ PhaseRemovable V) ∧
    (∀ a b c d e f : ℝ, InOpenQuadrant a → InOpenQuadrant b → InOpenQuadrant c →
      InQuadrant d → InQuadrant e → InQuadrant f →
      Rephased (standardForm a b c 1) (standardForm d e f 1) → a = d ∧ b = e ∧ c = f) ∧
    (∀ O : Matrix (Fin 3) (Fin 3) ℝ, Oᵀ * O = 1 → (∀ j k, O j k ≠ 0) →
      finrank ℝ (rotationDirs O) = 3 ∧
        quotRank (tangentAt (toC O)) (rephaseDirs (toC O) ⊔ rotationDirs O) = 1) := by
  refine ⟨fun Hu Hd μ ν A B hμ hν hA hB =>
      ⟨mixing_unitary hA.1 hB.1, fun W => mixing_class hμ hν hA hB W,
        phaseRemovable_iff_real_basis hμ hν hA hB⟩,
    fun V hV => every_unitary_is_mixing hV,
    fun a b c z hz => standardForm_unitary a b c hz, fun V hV => exists_standardForm hV,
    fun V a b c d e f z w ha hb hc hz hd he hf hw h1 h2 =>
      standardForm_unique ha hb hc hz hd he hf hw h1 h2,
    fun V hV => phaseRemovable_iff_jarlskog hV, ?_, exists_not_removable, ?_,
    fun O hO hz => ⟨(count_three hO hz).2.2.2.1, (count_three hO hz).2.2.2.2⟩⟩
  · intro V a b c z ha hb hc hz h
    rw [phaseRemovable_congr h, std_removable_iff a b c hz, jarlskog_std_eq_zero_iff z ha hb hc]
  · intro a b c d e f ha hb hc hd he hf h
    obtain ⟨h1, h2, h3, -⟩ := standardForm_unique ha hb hc norm_one hd he hf norm_one
      (rephased_refl _) h
    exact ⟨h1, h2, h3⟩

/-- **The same with the phase written as `exp (i δ)`.** Every unitary three by three matrix is a
rephasing of a standard form with three angles in the closed quadrant and phase `exp (i δ)`,
`δ` in `(-π, π]`; for angles in the open quadrant the three angles and `δ` are determined by the
matrix; and the Jarlskog quantity of the standard form is
`cos a sin a cos c sin c (cos b)^2 sin b sin δ`. -/
theorem three_generations_delta :
    (∀ V : Mat3, IsUnitaryMat V →
      ∃ a b c δ : ℝ, InQuadrant a ∧ InQuadrant b ∧ InQuadrant c ∧
        δ ∈ Set.Ioc (-Real.pi) Real.pi ∧
        Rephased V (standardForm a b c (Complex.exp (δ * Complex.I)))) ∧
    (∀ (V : Mat3) (a b c δ d e f ε : ℝ),
      InOpenQuadrant a → InOpenQuadrant b → InOpenQuadrant c →
      δ ∈ Set.Ioc (-Real.pi) Real.pi →
      InQuadrant d → InQuadrant e → InQuadrant f → ε ∈ Set.Ioc (-Real.pi) Real.pi →
      Rephased V (standardForm a b c (Complex.exp (δ * Complex.I))) →
      Rephased V (standardForm d e f (Complex.exp (ε * Complex.I))) →
      a = d ∧ b = e ∧ c = f ∧ δ = ε) ∧
    (∀ a b c δ : ℝ, jarlskog (standardForm a b c (Complex.exp (δ * Complex.I))) =
      Real.cos a * Real.sin a * Real.cos c * Real.sin c * Real.cos b ^ 2 * Real.sin b *
        Real.sin δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨a, b, c, z, ha, hb, hc, hz, h⟩ := exists_standardForm hV
    obtain ⟨δ, hδ, e⟩ := unit_eq_exp hz
    rw [e] at h
    exact ⟨a, b, c, δ, ha, hb, hc, hδ, h⟩
  · intro V a b c δ d e f ε ha hb hc hδ hd he hf hε h1 h2
    obtain ⟨h3, h4, h5, h6⟩ := standardForm_unique ha hb hc (Complex.norm_exp_ofReal_mul_I δ)
      hd he hf (Complex.norm_exp_ofReal_mul_I ε) h1 h2
    exact ⟨h3, h4, h5, exp_phase_inj hδ hε h6⟩
  · intro a b c δ
    rw [jarlskog_standardForm, Complex.exp_ofReal_mul_I_im]

end

end W49_P0008

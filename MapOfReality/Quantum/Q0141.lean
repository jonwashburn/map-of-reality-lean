import Mathlib

/-!
# Q-0141: creation and annihilation operator algebras

Catalog statement: "Derive the commutation relations of boson operators and the anticommutation
relations of fermion operators."

This file is self-contained over Mathlib. It builds the boson and the fermion Fock space over an
ARBITRARY index set `ι` of modes (any type: finite, countable or larger) and proves the relations
as theorems about operators that are defined before any relation is mentioned. No relation, no
ladder formula and no sign rule is put in by hand.

## The objects

* One-particle space: `Modes ι = ι →₀ ℂ`, the finitely supported amplitudes, with the mode vectors
  `mode i`, the coordinate functionals `coord i`, and the functional `bra v = ⟨v, ·⟩` of the
  Hermitian form in which the mode vectors are orthonormal.
* Bosons: `BosonFock ι = SymmetricAlgebra ℂ (Modes ι)`, Mathlib's symmetric algebra (all symmetric
  tensor powers of the one-particle space). Creation `bCreate v` is the symmetric product with the
  one-particle state `v`. Annihilation `bAnnih d` is the derivation that extends the functional
  `d`: it removes one particle in every possible way and pairs it with `d`.
* Fermions: `FermionFock ι = ExteriorAlgebra ℂ (Modes ι)`, Mathlib's exterior algebra (all
  antisymmetric tensor powers). Creation `fCreate v` is the exterior product with `v`.
  Annihilation `fAnnih d` is the interior product with `d`.
* Mode operators: `bCr i`, `bAn i`, `fCr i`, `fAn i` are the operators of the mode vector
  `mode i` and of its coordinate functional `coord i`.

## Headline theorems

Bosons, for all functionals `d`, `d'` and all one-particle states `v`, `w`:

* `boson_ccr`: `a(d) a†(v) - a†(v) a(d) = d(v)`; `bCreate_comm` and `bAnnih_comm`: creation
  operators commute with each other, and so do annihilation operators;
* `boson_ccr_modes`: `a_i a†_j - a†_j a_i = δ_ij`; `boson_ccr_inner`:
  `a(v) a†(w) - a†(w) a(v) = ⟨v, w⟩`;
* consequences, proved and not assumed: the occupation number states `bOcc n`, one for every
  finitely supported family `n` of occupation numbers, form a basis (`bOccBasis`), with
  `a†_i |n⟩ = √(n_i + 1) |n + e_i⟩` (`bCr_bOcc`), `a_i |n⟩ = √(n_i) |n - e_i⟩` (`bAn_bOcc`),
  `a†_i a_i |n⟩ = n_i |n⟩` (`bNum_bOcc`), and the vacuum is annihilated (`bAn_vacuum`);
* `bInner_adjoint`, `bInner_adjoint_gen`, `bAn_unique_adjoint`: for the Fock form `bInner`
  (positive definite, the occupation number states orthonormal, equal to the one-particle form on
  one-particle states by `bInner_one_particle`) the annihilation operator is the adjoint, and the
  only adjoint, of the creation operator.

Fermions:

* `fermion_car`: `c(d) c†(v) + c†(v) c(d) = d(v)`; `fCreate_anticomm` and `fAnnih_anticomm`:
  creation operators anticommute with each other, and so do annihilation operators; `fCreate_sq`
  and `fAnnih_sq`: no double filling;
* `fermion_car_modes`: `c_i c†_j + c†_j c_i = δ_ij`; `fermion_car_inner`:
  `c(v) c†(w) + c†(w) c(v) = ⟨v, w⟩`; `fermion_car_two_species`: the relations within and across
  two spin species;
* count 0 or 1: `fNum_idem`, `fNum_eigenvalue`, `fNum_fSt`;
* the sign rule for ANY number of modes: `fOcc_perm` (filling `k` modes in an order changed by a
  permutation multiplies the state by the sign of the permutation), `fOcc_swap`,
  `fCr_fOcc_append` and `fAn_fOcc_append` (the sign is `-1` to the number of filled modes standing
  before), and, for a linear order of the modes, the Jordan-Wigner rules `fCr_fSt` and `fAn_fSt`
  on the ordered occupation basis `fBasis`;
* `fInner_adjoint`, `fInner_adjoint_gen`, `fAn_unique_adjoint`: adjointness for the fermion Fock
  form `fInner`, and `fermion_fock_form_exists` for an index set with no order given.

## The legacy premises of this square

* "accepted-law-of-motion": not used. No definition and no hypothesis in this file refers to
  time, energy or a rule of evolution; the relations are identities of the Fock spaces themselves.
* "mode-is-counter": not used as an assumption. That a mode holds a whole number of units, raised
  and lowered one unit at a time, is here the content of the theorems `bCr_bOcc`, `bAn_bOcc`,
  `bNum_bOcc` (bosons) and `fNum_eigenvalue`, `fNum_fSt` (fermions, count 0 or 1), which are
  proved from the definitions above.
* "fermion-signs-beyond-two": the sign rule is proved for every finite number of modes out of an
  arbitrary index set (`fOcc_perm`, `fCr_fOcc_append`, `fAn_fOcc_append`, `fCr_fSt`, `fAn_fSt`).

## Scope / Not claimed

* These are the algebraic Fock spaces: finite combinations of states with finitely many quanta.
  No Hilbert space completion and no topology is used, and no domain question for the operators
  on a completion is treated.
* The symmetric and the exterior algebra are taken in Mathlib's form, as quotients of the tensor
  algebra. Their identification with the symmetric and antisymmetric tensors inside the tensor
  powers is not constructed here.
* The one-particle space is the space of finitely supported amplitudes over the modes, with the
  modes orthonormal. Fields with a continuous index are not treated.
* The ordered fermion basis, the Jordan-Wigner signs and the fermion Fock form are written down
  with a linear order of the modes; `fermion_fock_form_exists` chooses one. That the form does not
  depend on the chosen order is not proved here.
* Nothing is said about which physical system realizes these spaces. Reading a given field or
  crystal mode as one of the modes `i`, and any law of motion for it, lie outside this file. The
  catalog statement concerns the operator relations, and these are proved without such input.
-/

namespace W50_Q0141

universe u v

open MvPolynomial

/-! ## 0. The Hermitian form in which a given basis is orthonormal -/

section Form

variable {κ : Type v} {M : Type u} [AddCommGroup M] [Module ℂ M]

/-- The Hermitian form in which the basis `b` is orthonormal: `∑ k, conj (x_k) * y_k` over the
coordinates of `x` and `y` in the basis `b` (a finite sum). -/
noncomputable def formOf (b : Module.Basis κ ℂ M) (x y : M) : ℂ :=
  (b.repr y).sum fun k c => starRingEnd ℂ (b.repr x k) * c

theorem formOf_add_right (b : Module.Basis κ ℂ M) (x y z : M) :
    formOf b x (y + z) = formOf b x y + formOf b x z := by
  unfold formOf
  rw [map_add]
  exact Finsupp.sum_add_index' (fun k => mul_zero _) (fun k c₁ c₂ => mul_add _ c₁ c₂)

theorem formOf_smul_right (b : Module.Basis κ ℂ M) (c : ℂ) (x y : M) :
    formOf b x (c • y) = c • formOf b x y := by
  unfold formOf
  rw [map_smul, Finsupp.sum_smul_index' (fun k => mul_zero _), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun k _ => ?_
  rw [smul_eq_mul, smul_eq_mul]
  ring

theorem formOf_add_left (b : Module.Basis κ ℂ M) (x y z : M) :
    formOf b (x + y) z = formOf b x z + formOf b y z := by
  unfold formOf
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun k _ => ?_
  rw [map_add, Finsupp.add_apply, map_add, add_mul]

theorem formOf_smul_left (b : Module.Basis κ ℂ M) (c : ℂ) (x y : M) :
    formOf b (c • x) y = starRingEnd ℂ c • formOf b x y := by
  unfold formOf
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun k _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, smul_eq_mul, mul_assoc]

/-- `y ↦ ⟨x, y⟩` as a linear map. -/
noncomputable def formR (b : Module.Basis κ ℂ M) (x : M) : M →ₗ[ℂ] ℂ where
  toFun y := formOf b x y
  map_add' y z := formOf_add_right b x y z
  map_smul' c y := formOf_smul_right b c x y

/-- `x ↦ ⟨x, y⟩` as a conjugate linear map. -/
noncomputable def formL (b : Module.Basis κ ℂ M) (y : M) : M →ₛₗ[starRingEnd ℂ] ℂ where
  toFun x := formOf b x y
  map_add' x z := formOf_add_left b x z y
  map_smul' c x := formOf_smul_left b c x y

theorem formOf_sub_right (b : Module.Basis κ ℂ M) (x y z : M) :
    formOf b x (y - z) = formOf b x y - formOf b x z :=
  map_sub (formR b x) y z

theorem formOf_zero_left (b : Module.Basis κ ℂ M) (y : M) : formOf b 0 y = 0 :=
  map_zero (formL b y)

theorem formOf_zero_right (b : Module.Basis κ ℂ M) (x : M) : formOf b x 0 = 0 :=
  map_zero (formR b x)

theorem formOf_basis_right (b : Module.Basis κ ℂ M) (x : M) (l : κ) :
    formOf b x (b l) = starRingEnd ℂ (b.repr x l) := by
  unfold formOf
  rw [Module.Basis.repr_self, Finsupp.sum_single_index (mul_zero _), mul_one]

theorem formOf_basis_self (b : Module.Basis κ ℂ M) (k : κ) : formOf b (b k) (b k) = 1 := by
  rw [formOf_basis_right, Module.Basis.repr_self, Finsupp.single_eq_same, map_one]

/-- The basis is orthonormal for its form. -/
theorem formOf_basis [DecidableEq κ] (b : Module.Basis κ ℂ M) (k l : κ) :
    formOf b (b k) (b l) = if k = l then 1 else 0 := by
  rw [formOf_basis_right, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

theorem formOf_self (b : Module.Basis κ ℂ M) (x : M) :
    formOf b x x = ((∑ k ∈ (b.repr x).support, Complex.normSq (b.repr x k) : ℝ) : ℂ) := by
  unfold formOf Finsupp.sum
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]

/-- The form is positive: `⟨x, x⟩` is a nonnegative real number. -/
theorem formOf_self_nonneg (b : Module.Basis κ ℂ M) (x : M) :
    0 ≤ (formOf b x x).re ∧ (formOf b x x).im = 0 := by
  rw [formOf_self, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _, rfl⟩

/-- The form is definite: `⟨x, x⟩ = 0` only for `x = 0`. -/
theorem formOf_self_eq_zero (b : Module.Basis κ ℂ M) (x : M) : formOf b x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [formOf_self, Complex.ofReal_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _] at h
    have h0 : b.repr x = 0 := by
      ext k
      by_cases hk : k ∈ (b.repr x).support
      · exact Complex.normSq_eq_zero.mp (h k hk)
      · exact Finsupp.notMem_support_iff.mp hk
    exact b.repr.map_eq_zero_iff.mp h0
  · intro h
    rw [h]
    unfold formOf
    rw [map_zero]
    exact Finsupp.sum_zero_index

/-- The form is conjugate symmetric. -/
theorem formOf_conj_symm (b : Module.Basis κ ℂ M) (x y : M) :
    formOf b y x = starRingEnd ℂ (formOf b x y) := by
  classical
  unfold formOf
  rw [Finsupp.sum_of_support_subset (b.repr x) (Finset.subset_union_left
      (s₂ := (b.repr y).support)) _ (fun k _ => mul_zero _),
    Finsupp.sum_of_support_subset (b.repr y) (Finset.subset_union_right
      (s₁ := (b.repr x).support)) _ (fun k _ => mul_zero _), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

/-- Two operators that are adjoint on the basis vectors are adjoint. -/
theorem formOf_adjoint_of_basis (b : Module.Basis κ ℂ M) (A B : Module.End ℂ M)
    (h : ∀ k l, formOf b (A (b k)) (b l) = formOf b (b k) (B (b l))) (x y : M) :
    formOf b (A x) y = formOf b x (B y) := by
  have h1 : ∀ k, formR b (A (b k)) = formR b (b k) ∘ₗ B := fun k => b.ext fun l => h k l
  have h2 : (formL b y).comp A = formL b (B y) :=
    b.ext fun k => LinearMap.congr_fun (h1 k) y
  exact LinearMap.congr_fun h2 x

/-- Adjoint pairs add up: if `B i` is adjoint to `A i` for every `i`, then
`∑ i, conj (c i) • B i` is adjoint to `∑ i, c i • A i`. -/
theorem formOf_adjoint_sum {α : Type*} (b : Module.Basis κ ℂ M) (s : Finset α) (c : α → ℂ)
    (A B : α → Module.End ℂ M)
    (h : ∀ i ∈ s, ∀ x y, formOf b (A i x) y = formOf b x (B i y)) (x y : M) :
    formOf b ((∑ i ∈ s, c i • A i) x) y =
      formOf b x ((∑ i ∈ s, starRingEnd ℂ (c i) • B i) y) := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine (map_sum (formL b y) (fun i => (c i • A i) x) s).trans
    (Eq.trans ?_ (map_sum (formR b x) (fun i => (starRingEnd ℂ (c i) • B i) y) s).symm)
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (formOf_smul_left b (c i) (A i x) y).trans
    ((congrArg (fun z => starRingEnd ℂ (c i) • z) (h i hi x y)).trans
      (formOf_smul_right b (starRingEnd ℂ (c i)) x (B i y)).symm)

/-- An operator has at most one adjoint. -/
theorem formOf_adjoint_unique (b : Module.Basis κ ℂ M) (A T T' : Module.End ℂ M)
    (h : ∀ x y, formOf b (A x) y = formOf b x (T y))
    (h' : ∀ x y, formOf b (A x) y = formOf b x (T' y)) : T = T' := by
  refine LinearMap.ext fun y => sub_eq_zero.mp ((formOf_self_eq_zero b _).mp ?_)
  rw [formOf_sub_right, ← h, ← h', sub_self]

end Form

/-! ## 1. The one-particle space -/

section OneParticle

variable {ι : Type u}

/-- The one-particle space over the mode index set `ι`: finitely supported complex amplitudes.
The index set is an arbitrary type (finite, countable or larger); no order is assumed. -/
abbrev Modes (ι : Type u) : Type u := ι →₀ ℂ

/-- The basis vector of the mode `i`. -/
noncomputable def mode (i : ι) : Modes ι := Finsupp.single i 1

/-- The coordinate functional of the mode `i`. -/
noncomputable def coord (i : ι) : Module.Dual ℂ (Modes ι) := Finsupp.lapply i

theorem coord_mode [DecidableEq ι] (i j : ι) : coord i (mode j) = if i = j then 1 else 0 := by
  unfold coord mode
  rw [Finsupp.lapply_apply, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem coord_mode_self (i : ι) : coord i (mode i) = 1 := by
  unfold coord mode
  rw [Finsupp.lapply_apply, Finsupp.single_eq_same]

theorem coord_mode_of_ne {i j : ι} (h : i ≠ j) : coord i (mode j) = 0 := by
  unfold coord mode
  rw [Finsupp.lapply_apply, Finsupp.single_eq_of_ne h]

/-- Every one-particle state is a finite combination of mode vectors. -/
theorem modes_eq_sum (v : Modes ι) : v = ∑ i ∈ v.support, v i • mode i := by
  conv_lhs => rw [← Finsupp.sum_single v]
  unfold Finsupp.sum mode
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The functional `⟨v, ·⟩` of the standard Hermitian form of the one-particle space, in which
the mode vectors are orthonormal: `w ↦ ∑ i, conj (v i) * w i`. -/
noncomputable def bra (v : Modes ι) : Module.Dual ℂ (Modes ι) :=
  ∑ i ∈ v.support, starRingEnd ℂ (v i) • coord i

theorem bra_apply (v w : Modes ι) :
    bra v w = ∑ i ∈ v.support, starRingEnd ℂ (v i) * w i := by
  unfold bra coord
  rw [LinearMap.sum_apply]
  rfl

theorem bra_mode (i : ι) : bra (mode i) = coord i := by
  unfold bra mode
  rw [Finsupp.support_single_ne_zero i one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same, map_one, one_smul]

end OneParticle

/-! ## 2. Bosons: the symmetric Fock space -/

section Boson

variable {ι : Type u}

/-- The boson Fock space over the modes `ι`: the symmetric algebra of the one-particle space,
that is the direct sum of all its symmetric tensor powers (algebraic Fock space). -/
abbrev BosonFock (ι : Type u) : Type u := SymmetricAlgebra ℂ (Modes ι)

/-- Polynomial coordinates on the boson Fock space: the algebra isomorphism with the polynomials
in one variable per mode that sends the one-particle state `mode i` to the variable `X i`. -/
noncomputable def toPoly (ι : Type u) : BosonFock ι ≃ₐ[ℂ] MvPolynomial ι ℂ :=
  SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne

theorem toPoly_mode (i : ι) :
    toPoly ι (SymmetricAlgebra.ι ℂ (Modes ι) (mode i)) = X i := by
  have h := SymmetricAlgebra.equivMvPolynomial_ι_apply
    (Finsupp.basisSingleOne (R := ℂ) (ι := ι)) i
  rw [Finsupp.coe_basisSingleOne] at h
  exact h

/-- Creation of a boson in the one-particle state `v`: the symmetric product with `v`. -/
noncomputable def bCreate (v : Modes ι) : Module.End ℂ (BosonFock ι) :=
  LinearMap.mulLeft ℂ (SymmetricAlgebra.ι ℂ (Modes ι) v)

/-- The derivation of the polynomial ring that sends the variable `X i` to the number
`d (mode i)`. -/
noncomputable def polyD (d : Module.Dual ℂ (Modes ι)) :
    Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ) :=
  mkDerivation ℂ fun i => C (d (mode i))

/-- Annihilation of a boson by the functional `d` on the one-particle space: the derivation of
the symmetric algebra that extends `d` (it removes one particle in all possible ways, pairing
the removed particle with `d`). -/
noncomputable def bAnnih (d : Module.Dual ℂ (Modes ι)) : Module.End ℂ (BosonFock ι) :=
  (toPoly ι).symm.toLinearMap ∘ₗ (polyD d).toLinearMap ∘ₗ (toPoly ι).toLinearMap

theorem toPoly_bCreate (v : Modes ι) (x : BosonFock ι) :
    toPoly ι (bCreate v x) = toPoly ι (SymmetricAlgebra.ι ℂ (Modes ι) v) * toPoly ι x := by
  unfold bCreate
  rw [LinearMap.mulLeft_apply, map_mul]

theorem toPoly_bAnnih (d : Module.Dual ℂ (Modes ι)) (x : BosonFock ι) :
    toPoly ι (bAnnih d x) = polyD d (toPoly ι x) := by
  unfold bAnnih
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply]
  rfl

theorem polyD_gen (d : Module.Dual ℂ (Modes ι)) (v : Modes ι) :
    polyD d (toPoly ι (SymmetricAlgebra.ι ℂ (Modes ι) v)) = C (d v) := by
  have h : (polyD d).toLinearMap ∘ₗ (toPoly ι).toLinearMap ∘ₗ SymmetricAlgebra.ι ℂ (Modes ι) =
      Algebra.linearMap ℂ (MvPolynomial ι ℂ) ∘ₗ d := by
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    have hm := toPoly_mode i
    unfold mode at hm
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, AlgEquiv.toLinearMap_apply,
      Algebra.linearMap_apply, hm]
    exact mkDerivation_X ℂ _ i
  exact LinearMap.congr_fun h v

/-- On a one-particle state the annihilation operator is the pairing with `d`. -/
theorem bAnnih_gen (d : Module.Dual ℂ (Modes ι)) (v : Modes ι) :
    bAnnih d (SymmetricAlgebra.ι ℂ (Modes ι) v) = algebraMap ℂ (BosonFock ι) (d v) := by
  apply (toPoly ι).injective
  rw [toPoly_bAnnih, polyD_gen, AlgEquiv.commutes]
  rfl

/-- The annihilation operator obeys the product rule. -/
theorem bAnnih_mul (d : Module.Dual ℂ (Modes ι)) (x y : BosonFock ι) :
    bAnnih d (x * y) = bAnnih d x * y + x * bAnnih d y := by
  apply (toPoly ι).injective
  rw [toPoly_bAnnih, map_mul, Derivation.leibniz, map_add, map_mul, map_mul, toPoly_bAnnih,
    toPoly_bAnnih, smul_eq_mul, smul_eq_mul]
  ring

/-- The vacuum is annihilated. -/
theorem bAnnih_one (d : Module.Dual ℂ (Modes ι)) : bAnnih d (1 : BosonFock ι) = 0 := by
  apply (toPoly ι).injective
  rw [toPoly_bAnnih, map_one, map_zero]
  exact (polyD d).map_one_eq_zero

/-- **Boson commutation relation (general form).** For every functional `d` and every
one-particle state `v`: `a(d) a†(v) - a†(v) a(d) = d(v)`. -/
theorem boson_ccr_apply (d : Module.Dual ℂ (Modes ι)) (v : Modes ι) (x : BosonFock ι) :
    bAnnih d (bCreate v x) - bCreate v (bAnnih d x) = d v • x := by
  unfold bCreate
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, bAnnih_mul, bAnnih_gen,
    add_sub_cancel_right, Algebra.smul_def]

theorem boson_ccr (d : Module.Dual ℂ (Modes ι)) (v : Modes ι) :
    bAnnih d * bCreate v - bCreate v * bAnnih d = d v • (1 : Module.End ℂ (BosonFock ι)) :=
  LinearMap.ext fun x => boson_ccr_apply d v x

/-- Creation operators commute. -/
theorem bCreate_comm (v w : Modes ι) : bCreate v * bCreate w = bCreate w * bCreate v := by
  refine LinearMap.ext fun x => ?_
  unfold bCreate
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_left_comm]

theorem polyD_comm (d d' : Module.Dual ℂ (Modes ι)) (p : MvPolynomial ι ℂ) :
    polyD d (polyD d' p) = polyD d' (polyD d p) := by
  have h : ⁅polyD d, polyD d'⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun i => ?_
    rw [Derivation.commutator_apply]
    unfold polyD
    rw [mkDerivation_X, mkDerivation_X, MvPolynomial.derivation_C, MvPolynomial.derivation_C,
      sub_zero]
    rfl
  have h2 := DFunLike.congr_fun h p
  rw [Derivation.commutator_apply] at h2
  exact sub_eq_zero.mp h2

/-- Annihilation operators commute. -/
theorem bAnnih_comm (d d' : Module.Dual ℂ (Modes ι)) :
    bAnnih d * bAnnih d' = bAnnih d' * bAnnih d := by
  refine LinearMap.ext fun x => (toPoly ι).injective ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, toPoly_bAnnih, toPoly_bAnnih, toPoly_bAnnih,
    toPoly_bAnnih, polyD_comm]

end Boson

/-! ## 3. Bosons: mode operators, occupation number states, the Fock form -/

section BosonOccupation

variable {ι : Type u}

/-- Creation operator of the mode `i`. -/
noncomputable def bCr (i : ι) : Module.End ℂ (BosonFock ι) := bCreate (mode i)

/-- Annihilation operator of the mode `i`. -/
noncomputable def bAn (i : ι) : Module.End ℂ (BosonFock ι) := bAnnih (coord i)

/-- Number operator of the mode `i`. -/
noncomputable def bNum (i : ι) : Module.End ℂ (BosonFock ι) := bCr i * bAn i

/-- **Boson commutation relations of the modes.** `a_i a†_j - a†_j a_i = δ_ij`. -/
theorem boson_ccr_modes [DecidableEq ι] (i j : ι) :
    bAn i * bCr j - bCr j * bAn i = if i = j then 1 else 0 := by
  unfold bAn bCr
  rw [boson_ccr, coord_mode]
  split_ifs
  · exact one_smul _ _
  · exact zero_smul _ _

/-- `a†_i a†_j = a†_j a†_i`. -/
theorem bCr_comm (i j : ι) : bCr i * bCr j = bCr j * bCr i := bCreate_comm (mode i) (mode j)

/-- `a_i a_j = a_j a_i`. -/
theorem bAn_comm (i j : ι) : bAn i * bAn j = bAn j * bAn i := bAnnih_comm (coord i) (coord j)

theorem toPoly_bCr (i : ι) (x : BosonFock ι) : toPoly ι (bCr i x) = X i * toPoly ι x := by
  unfold bCr
  rw [toPoly_bCreate, toPoly_mode]

theorem polyD_coord (i : ι) : polyD (coord i) = pderiv i := by
  refine MvPolynomial.derivation_ext fun j => ?_
  unfold polyD
  rw [mkDerivation_X]
  by_cases h : i = j
  · rw [← h, coord_mode_self, pderiv_X_self, map_one]
  · rw [coord_mode_of_ne h, pderiv_X_of_ne (Ne.symm h), map_zero]

theorem toPoly_bAn (i : ι) (x : BosonFock ι) : toPoly ι (bAn i x) = pderiv i (toPoly ι x) := by
  unfold bAn
  rw [toPoly_bAnnih, polyD_coord]

/-- `n! = ∏ i, (n i)!` for a finitely supported family of occupation numbers. -/
def occFact (n : ι →₀ ℕ) : ℕ := ∏ i ∈ n.support, (n i).factorial

theorem occFact_pos (n : ι →₀ ℕ) : 0 < occFact n :=
  Finset.prod_pos fun i _ => Nat.factorial_pos (n i)

theorem occFact_eq_prod (n : ι →₀ ℕ) (s : Finset ι) (hs : n.support ⊆ s) :
    occFact n = ∏ i ∈ s, (n i).factorial :=
  Finset.prod_subset hs fun i _ hi => by
    rw [Finsupp.notMem_support_iff.mp hi, Nat.factorial_zero]

theorem occFact_add_single (n : ι →₀ ℕ) (i : ι) :
    occFact (n + Finsupp.single i 1) = (n i + 1) * occFact n := by
  classical
  have hs1 : (n + Finsupp.single i 1).support ⊆ insert i n.support := by
    refine Finsupp.support_add.trans ?_
    rw [Finset.insert_eq, Finset.union_comm {i} n.support]
    exact Finset.union_subset_union (Finset.Subset.refl _) Finsupp.support_single_subset
  rw [occFact_eq_prod _ _ hs1, occFact_eq_prod n _ (Finset.subset_insert i n.support),
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self i n.support),
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self i n.support),
    Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]

/-- The norm `√(n!)` of the product state `∏ i, (a†_i)^(n i) |0⟩`. -/
noncomputable def occNorm (n : ι →₀ ℕ) : ℝ := Real.sqrt (occFact n)

theorem occNorm_pos (n : ι →₀ ℕ) : 0 < occNorm n :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (occFact_pos n))

theorem occNorm_add_single (n : ι →₀ ℕ) (i : ι) :
    occNorm (n + Finsupp.single i 1) = Real.sqrt ((n i : ℝ) + 1) * occNorm n := by
  unfold occNorm
  rw [occFact_add_single, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_add,
    Nat.cast_one]

theorem inv_sqrt_mul (a N : ℝ) : (Real.sqrt a * N)⁻¹ * a = Real.sqrt a * N⁻¹ := by
  rw [mul_inv, mul_right_comm, ← div_eq_inv_mul, Real.div_sqrt]

theorem sqrt_mul_inv (a N : ℝ) (ha : 0 < a) : Real.sqrt a * (Real.sqrt a * N)⁻¹ = N⁻¹ := by
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr ha).ne', one_mul]

/-- The occupation number state `|n⟩ = (n!)^(-1/2) ∏ i, (a†_i)^(n i) |0⟩` of a finitely supported
family `n` of occupation numbers: `n i` quanta in the mode `i`. -/
noncomputable def bOcc (n : ι →₀ ℕ) : BosonFock ι :=
  ((occNorm n : ℝ) : ℂ)⁻¹ • n.prod fun i k => SymmetricAlgebra.ι ℂ (Modes ι) (mode i) ^ k

theorem toPoly_bOcc (n : ι →₀ ℕ) :
    toPoly ι (bOcc n) = monomial n (((occNorm n : ℝ) : ℂ)⁻¹) := by
  unfold bOcc
  rw [map_smul, Finsupp.prod, map_prod]
  simp only [map_pow, toPoly_mode]
  rw [prod_X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one]

/-- The state with no quanta is the vacuum, the unit of the symmetric algebra. -/
theorem bOcc_zero : bOcc (0 : ι →₀ ℕ) = 1 := by
  apply (toPoly ι).injective
  have h1 : occNorm (0 : ι →₀ ℕ) = 1 := by
    unfold occNorm occFact
    rw [Finsupp.support_zero, Finset.prod_empty, Nat.cast_one, Real.sqrt_one]
  rw [toPoly_bOcc, h1, Complex.ofReal_one, inv_one, map_one (toPoly ι)]
  rfl

/-- The vacuum is annihilated by every mode. -/
theorem bAn_vacuum (i : ι) : bAn i (1 : BosonFock ι) = 0 := bAnnih_one (coord i)

/-- **Raising.** `a†_i |n⟩ = √(n_i + 1) |n + e_i⟩`. -/
theorem bCr_bOcc (i : ι) (n : ι →₀ ℕ) :
    bCr i (bOcc n) = ((Real.sqrt ((n i : ℝ) + 1) : ℝ) : ℂ) • bOcc (n + Finsupp.single i 1) := by
  apply (toPoly ι).injective
  rw [toPoly_bCr, map_smul, toPoly_bOcc, toPoly_bOcc, smul_monomial, occNorm_add_single,
    show (X i : MvPolynomial ι ℂ) = monomial (Finsupp.single i 1) 1 from rfl, monomial_mul,
    one_mul, add_comm (Finsupp.single i 1) n, smul_eq_mul]
  congr 1
  exact_mod_cast (sqrt_mul_inv ((n i : ℝ) + 1) (occNorm n) (by positivity)).symm

/-- **Lowering.** `a_i |n + e_i⟩ = √(n_i + 1) |n⟩`. -/
theorem bAn_bOcc_succ (i : ι) (n : ι →₀ ℕ) :
    bAn i (bOcc (n + Finsupp.single i 1)) = ((Real.sqrt ((n i : ℝ) + 1) : ℝ) : ℂ) • bOcc n := by
  apply (toPoly ι).injective
  rw [toPoly_bAn, map_smul, toPoly_bOcc, toPoly_bOcc, smul_monomial, pderiv_monomial,
    add_tsub_cancel_right, occNorm_add_single, Finsupp.add_apply, Finsupp.single_eq_same,
    smul_eq_mul]
  congr 1
  exact_mod_cast inv_sqrt_mul ((n i : ℝ) + 1) (occNorm n)

/-- A mode with no quanta cannot be lowered: `a_i |n⟩ = 0` when `n_i = 0`. -/
theorem bAn_bOcc_of_eq_zero (i : ι) (n : ι →₀ ℕ) (h : n i = 0) : bAn i (bOcc n) = 0 := by
  apply (toPoly ι).injective
  rw [toPoly_bAn, toPoly_bOcc, pderiv_monomial, h, Nat.cast_zero, mul_zero, map_zero, map_zero]

theorem sub_single_add_single (i : ι) (n : ι →₀ ℕ) (h : n i ≠ 0) :
    n - Finsupp.single i 1 + Finsupp.single i 1 = n := by
  classical
  ext j
  rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases hj : i = j
  · rw [if_pos hj, ← hj]
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)
  · rw [if_neg hj, Nat.sub_zero, Nat.add_zero]

/-- **Lowering, general form.** `a_i |n⟩ = √(n_i) |n - e_i⟩`. -/
theorem bAn_bOcc (i : ι) (n : ι →₀ ℕ) :
    bAn i (bOcc n) = ((Real.sqrt (n i : ℝ) : ℝ) : ℂ) • bOcc (n - Finsupp.single i 1) := by
  by_cases h : n i = 0
  · rw [bAn_bOcc_of_eq_zero i n h, h, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero,
      zero_smul]
  · have hn := sub_single_add_single i n h
    have hi : (((n - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ) : ℝ) + 1 = (n i : ℝ) := by
      have h2 := DFunLike.congr_fun hn i
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at h2
      exact_mod_cast h2
    have h3 := bAn_bOcc_succ i (n - Finsupp.single i 1)
    rw [hn, hi] at h3
    exact h3

/-- **The number operator counts.** `a†_i a_i |n⟩ = n_i |n⟩`: the occupation number states are
eigenvectors of every mode's number operator, with the whole number `n_i` as eigenvalue. -/
theorem bNum_bOcc (i : ι) (n : ι →₀ ℕ) : bNum i (bOcc n) = (n i : ℂ) • bOcc n := by
  apply (toPoly ι).injective
  unfold bNum
  rw [Module.End.mul_apply, toPoly_bCr, toPoly_bAn, map_smul, toPoly_bOcc, X_mul_pderiv_monomial]
  exact (Nat.cast_smul_eq_nsmul ℂ (n i) _).symm

/-- The occupation number states form a basis of the boson Fock space. -/
noncomputable def bOccBasis (ι : Type u) : Module.Basis (ι →₀ ℕ) ℂ (BosonFock ι) :=
  (Finsupp.basisSingleOne (R := ℂ) (ι := ι)).symmetricAlgebra.isUnitSMul
    (w := fun n => ((occNorm n : ℝ) : ℂ)⁻¹)
    (fun n => isUnit_iff_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr (occNorm_pos n).ne')))

theorem bOccBasis_apply (n : ι →₀ ℕ) : bOccBasis ι n = bOcc n := by
  have hb : (Finsupp.basisSingleOne (R := ℂ) (ι := ι)).symmetricAlgebra n =
      (toPoly ι).symm (monomial n 1) := by
    unfold Module.Basis.symmetricAlgebra toPoly
    rw [Module.Basis.map_apply, MvPolynomial.coe_basisMonomials]
    rfl
  unfold bOccBasis
  rw [Module.Basis.isUnitSMul_apply, hb]
  apply (toPoly ι).injective
  rw [map_smul, AlgEquiv.apply_symm_apply, toPoly_bOcc, smul_monomial, smul_eq_mul, mul_one]

/-- The Fock Hermitian form of the boson Fock space: the form in which the occupation number
states are orthonormal. -/
noncomputable def bInner (x y : BosonFock ι) : ℂ := formOf (bOccBasis ι) x y

/-- The occupation number states are orthonormal. -/
theorem bInner_bOcc [DecidableEq ι] (m n : ι →₀ ℕ) :
    bInner (bOcc m) (bOcc n) = if m = n then 1 else 0 := by
  unfold bInner
  rw [← bOccBasis_apply, ← bOccBasis_apply, formOf_basis]

/-- **Adjointness.** `⟨a†_i x, y⟩ = ⟨x, a_i y⟩` for the Fock form: the annihilation operator of
a mode is the adjoint of its creation operator. -/
theorem bInner_adjoint (i : ι) (x y : BosonFock ι) :
    bInner (bCr i x) y = bInner x (bAn i y) := by
  classical
  unfold bInner
  refine formOf_adjoint_of_basis (bOccBasis ι) (bCr i) (bAn i) (fun m n => ?_) x y
  rw [bOccBasis_apply, bOccBasis_apply, bCr_bOcc, bAn_bOcc, formOf_smul_left, formOf_smul_right,
    ← bOccBasis_apply, ← bOccBasis_apply, ← bOccBasis_apply, ← bOccBasis_apply, formOf_basis,
    formOf_basis, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
  by_cases h : m + Finsupp.single i 1 = n
  · have h1 : m = n - Finsupp.single i 1 := by rw [← h, add_tsub_cancel_right]
    have h2 : (n i : ℝ) = (m i : ℝ) + 1 := by
      rw [← h, Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
    rw [if_pos h, if_pos h1, h2]
  · rw [if_neg h, mul_zero]
    by_cases h1 : m = n - Finsupp.single i 1
    · have h2 : n i = 0 := by
        by_contra hne
        exact h (by rw [h1, sub_single_add_single i n hne])
      rw [h2, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    · rw [if_neg h1, mul_zero]

/-- The adjoint is unique: an operator `T` with `⟨a†_i x, y⟩ = ⟨x, T y⟩` for all `x`, `y` is the
annihilation operator `a_i`. -/
theorem bAn_unique_adjoint (i : ι) (T : Module.End ℂ (BosonFock ι))
    (h : ∀ x y, bInner (bCr i x) y = bInner x (T y)) : T = bAn i :=
  formOf_adjoint_unique (bOccBasis ι) (bCr i) T (bAn i) h (bInner_adjoint i)

/-- The Fock form is positive. -/
theorem bInner_self_nonneg (x : BosonFock ι) : 0 ≤ (bInner x x).re ∧ (bInner x x).im = 0 :=
  formOf_self_nonneg (bOccBasis ι) x

/-- The Fock form is definite. -/
theorem bInner_self_eq_zero (x : BosonFock ι) : bInner x x = 0 ↔ x = 0 :=
  formOf_self_eq_zero (bOccBasis ι) x

/-- The Fock form is conjugate symmetric. -/
theorem bInner_conj_symm (x y : BosonFock ι) : bInner y x = starRingEnd ℂ (bInner x y) :=
  formOf_conj_symm (bOccBasis ι) x y

end BosonOccupation

/-! ## 4. Bosons: general one-particle states -/

section BosonSmeared

variable {ι : Type u}

theorem polyD_add (d d' : Module.Dual ℂ (Modes ι)) : polyD (d + d') = polyD d + polyD d' := by
  refine MvPolynomial.derivation_ext fun i => ?_
  unfold polyD
  rw [Derivation.add_apply, mkDerivation_X, mkDerivation_X, mkDerivation_X, LinearMap.add_apply,
    map_add]

theorem polyD_smul (c : ℂ) (d : Module.Dual ℂ (Modes ι)) : polyD (c • d) = c • polyD d := by
  refine MvPolynomial.derivation_ext fun i => ?_
  unfold polyD
  rw [Derivation.smul_apply, mkDerivation_X, mkDerivation_X, LinearMap.smul_apply, smul_eq_mul,
    map_mul, MvPolynomial.smul_eq_C_mul]

theorem polyD_sum_apply (s : Finset ι) (f : ι → Module.Dual ℂ (Modes ι))
    (p : MvPolynomial ι ℂ) : polyD (∑ i ∈ s, f i) p = ∑ i ∈ s, polyD (f i) p :=
  map_sum (AddMonoidHom.mk' (fun d => polyD d p) fun d d' => by
    show polyD (d + d') p = polyD d p + polyD d' p
    rw [polyD_add, Derivation.add_apply]) f s

/-- The annihilation operator of the functional `⟨v, ·⟩` in terms of the mode operators. -/
theorem bAnnih_bra (v : Modes ι) :
    bAnnih (bra v) = ∑ i ∈ v.support, starRingEnd ℂ (v i) • bAn i := by
  refine LinearMap.ext fun x => (toPoly ι).injective ?_
  unfold bra
  rw [toPoly_bAnnih, polyD_sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polyD_smul, Derivation.smul_apply, polyD_coord, LinearMap.smul_apply, map_smul, toPoly_bAn]

/-- The creation operator of a one-particle state in terms of the mode operators. -/
theorem bCreate_eq_sum (v : Modes ι) : bCreate v = ∑ i ∈ v.support, v i • bCr i := by
  refine LinearMap.ext fun x => ?_
  have h := congrArg (SymmetricAlgebra.ι ℂ (Modes ι)) (modes_eq_sum v)
  rw [map_sum] at h
  unfold bCreate
  rw [LinearMap.mulLeft_apply, h, Finset.sum_mul, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_mul_assoc, LinearMap.smul_apply]
  rfl

/-- **Boson commutation relation in terms of the one-particle Hermitian form.**
`a(v) a†(w) - a†(w) a(v) = ⟨v, w⟩`, where `a(v)` annihilates with the functional `⟨v, ·⟩`. -/
theorem boson_ccr_inner (v w : Modes ι) :
    bAnnih (bra v) * bCreate w - bCreate w * bAnnih (bra v) =
      (∑ i ∈ v.support, starRingEnd ℂ (v i) * w i) • (1 : Module.End ℂ (BosonFock ι)) := by
  rw [boson_ccr, bra_apply]

/-- **Adjointness, general form.** `⟨a†(v) x, y⟩ = ⟨x, a(v) y⟩` for every one-particle state
`v`. -/
theorem bInner_adjoint_gen (v : Modes ι) (x y : BosonFock ι) :
    bInner (bCreate v x) y = bInner x (bAnnih (bra v) y) := by
  rw [bCreate_eq_sum, bAnnih_bra]
  exact formOf_adjoint_sum (bOccBasis ι) v.support (fun i => v i) bCr bAn
    (fun i _ => bInner_adjoint i) x y

/-- The vacuum has norm one. -/
theorem bInner_vacuum : bInner (1 : BosonFock ι) 1 = 1 := by
  unfold bInner
  rw [← bOcc_zero, ← bOccBasis_apply, formOf_basis_self]

/-- On one-particle states the Fock form is the Hermitian form of the one-particle space. -/
theorem bInner_one_particle (v w : Modes ι) :
    bInner (SymmetricAlgebra.ι ℂ (Modes ι) v) (SymmetricAlgebra.ι ℂ (Modes ι) w) = bra v w := by
  have hv : SymmetricAlgebra.ι ℂ (Modes ι) v = bCreate v 1 := by
    unfold bCreate
    rw [LinearMap.mulLeft_apply, mul_one]
  have hw : SymmetricAlgebra.ι ℂ (Modes ι) w = bCreate w 1 := by
    unfold bCreate
    rw [LinearMap.mulLeft_apply, mul_one]
  have hccr := boson_ccr_apply (bra v) w 1
  rw [bAnnih_one, map_zero, sub_zero] at hccr
  rw [hv, hw, bInner_adjoint_gen, hccr]
  unfold bInner
  rw [formOf_smul_right, ← bOcc_zero, ← bOccBasis_apply, formOf_basis_self, smul_eq_mul, mul_one]

end BosonSmeared

/-! ## 5. Fermions: the exterior (antisymmetric) Fock space -/

section Fermion

variable {ι : Type u}

/-- The fermion Fock space over the modes `ι`: the exterior algebra of the one-particle space,
that is the direct sum of all its antisymmetric tensor powers (algebraic Fock space). -/
abbrev FermionFock (ι : Type u) : Type u := ExteriorAlgebra ℂ (Modes ι)

/-- Creation of a fermion in the one-particle state `v`: the exterior product with `v`. -/
noncomputable def fCreate (v : Modes ι) : Module.End ℂ (FermionFock ι) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v)

/-- Annihilation of a fermion by the functional `d` on the one-particle space: the interior
product with `d`. -/
noncomputable def fAnnih (d : Module.Dual ℂ (Modes ι)) : Module.End ℂ (FermionFock ι) :=
  CliffordAlgebra.contractLeft d

theorem fCreate_apply (v : Modes ι) (x : FermionFock ι) :
    fCreate v x = ExteriorAlgebra.ι ℂ v * x := rfl

/-- The interior product is the antiderivation that extends `d`. -/
theorem fAnnih_gen_mul (d : Module.Dual ℂ (Modes ι)) (v : Modes ι) (x : FermionFock ι) :
    fAnnih d (ExteriorAlgebra.ι ℂ v * x) = d v • x - ExteriorAlgebra.ι ℂ v * fAnnih d x :=
  CliffordAlgebra.contractLeft_ι_mul d v x

/-- The vacuum is annihilated. -/
theorem fAnnih_one (d : Module.Dual ℂ (Modes ι)) : fAnnih d (1 : FermionFock ι) = 0 :=
  CliffordAlgebra.contractLeft_one _ d

/-- **Fermion anticommutation relation (general form).** For every functional `d` and every
one-particle state `v`: `c(d) c†(v) + c†(v) c(d) = d(v)`. -/
theorem fermion_car_apply (d : Module.Dual ℂ (Modes ι)) (v : Modes ι) (x : FermionFock ι) :
    fAnnih d (fCreate v x) + fCreate v (fAnnih d x) = d v • x := by
  rw [fCreate_apply, fCreate_apply, fAnnih_gen_mul, sub_add_cancel]

theorem fermion_car (d : Module.Dual ℂ (Modes ι)) (v : Modes ι) :
    fAnnih d * fCreate v + fCreate v * fAnnih d = d v • (1 : Module.End ℂ (FermionFock ι)) :=
  LinearMap.ext fun x => fermion_car_apply d v x

theorem fCreate_swap_apply (v w : Modes ι) (x : FermionFock ι) :
    fCreate v (fCreate w x) = -fCreate w (fCreate v x) := by
  rw [fCreate_apply, fCreate_apply, fCreate_apply, fCreate_apply, ← mul_assoc, ← mul_assoc,
    eq_neg_iff_add_eq_zero, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]

/-- Creation operators anticommute. -/
theorem fCreate_anticomm (v w : Modes ι) : fCreate v * fCreate w + fCreate w * fCreate v = 0 :=
  LinearMap.ext fun x => eq_neg_iff_add_eq_zero.mp (fCreate_swap_apply v w x)

theorem fAnnih_swap_apply (d d' : Module.Dual ℂ (Modes ι)) (x : FermionFock ι) :
    fAnnih d (fAnnih d' x) = -fAnnih d' (fAnnih d x) :=
  CliffordAlgebra.contractLeft_comm d d' x

/-- Annihilation operators anticommute. -/
theorem fAnnih_anticomm (d d' : Module.Dual ℂ (Modes ι)) :
    fAnnih d * fAnnih d' + fAnnih d' * fAnnih d = 0 :=
  LinearMap.ext fun x => eq_neg_iff_add_eq_zero.mp (fAnnih_swap_apply d d' x)

/-- No double filling: creating twice in the same state gives zero. -/
theorem fCreate_sq (v : Modes ι) : fCreate v * fCreate v = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, fCreate_apply, fCreate_apply, ← mul_assoc,
    ExteriorAlgebra.ι_sq_zero, zero_mul]
  rfl

/-- Annihilating twice by the same functional gives zero. -/
theorem fAnnih_sq (d : Module.Dual ℂ (Modes ι)) : fAnnih d * fAnnih d = 0 :=
  LinearMap.ext fun x => CliffordAlgebra.contractLeft_contractLeft d x

/-- The annihilation operator is fixed by its two rules: an operator that kills the vacuum and
obeys the antiderivation rule for `d` is the interior product with `d`. -/
theorem fAnnih_unique (d : Module.Dual ℂ (Modes ι)) (T : Module.End ℂ (FermionFock ι))
    (h1 : T 1 = 0)
    (h2 : ∀ v x, T (ExteriorAlgebra.ι ℂ v * x) = d v • x - ExteriorAlgebra.ι ℂ v * T x) :
    T = fAnnih d := by
  refine LinearMap.ext fun x => ?_
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1, fAnnih_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | ι_mul x v hx => exact (h2 v x).trans (by rw [hx]; exact (fAnnih_gen_mul d v x).symm)

/-- Creation operator of the mode `i`. -/
noncomputable def fCr (i : ι) : Module.End ℂ (FermionFock ι) := fCreate (mode i)

/-- Annihilation operator of the mode `i`. -/
noncomputable def fAn (i : ι) : Module.End ℂ (FermionFock ι) := fAnnih (coord i)

/-- Number operator of the mode `i`. -/
noncomputable def fNum (i : ι) : Module.End ℂ (FermionFock ι) := fCr i * fAn i

/-- **Fermion anticommutation relations of the modes.** `c_i c†_j + c†_j c_i = δ_ij`. -/
theorem fermion_car_modes [DecidableEq ι] (i j : ι) :
    fAn i * fCr j + fCr j * fAn i = if i = j then 1 else 0 := by
  unfold fAn fCr
  rw [fermion_car, coord_mode]
  split_ifs
  · exact one_smul _ _
  · exact zero_smul _ _

/-- `c†_i c†_j + c†_j c†_i = 0`: filling two modes in the other order changes the sign. -/
theorem fCr_anticomm (i j : ι) : fCr i * fCr j + fCr j * fCr i = 0 :=
  fCreate_anticomm (mode i) (mode j)

/-- `c_i c_j + c_j c_i = 0`. -/
theorem fAn_anticomm (i j : ι) : fAn i * fAn j + fAn j * fAn i = 0 :=
  fAnnih_anticomm (coord i) (coord j)

/-- No double filling of a mode: `(c†_i)^2 = 0`. -/
theorem fCr_sq (i : ι) : fCr i * fCr i = 0 := fCreate_sq (mode i)

/-- `(c_i)^2 = 0`. -/
theorem fAn_sq (i : ι) : fAn i * fAn i = 0 := fAnnih_sq (coord i)

theorem fAn_fCr_self (i : ι) (x : FermionFock ι) : fAn i (fCr i x) = x - fCr i (fAn i x) := by
  have h := fermion_car_apply (coord i) (mode i) x
  rw [coord_mode_self, one_smul] at h
  exact eq_sub_of_add_eq h

theorem fAn_fCr_of_ne {i j : ι} (hij : i ≠ j) (x : FermionFock ι) :
    fAn i (fCr j x) = -fCr j (fAn i x) := by
  have h := fermion_car_apply (coord i) (mode j) x
  rw [coord_mode_of_ne hij, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

theorem fCr_fCr_swap (i j : ι) (x : FermionFock ι) : fCr i (fCr j x) = -fCr j (fCr i x) :=
  fCreate_swap_apply (mode i) (mode j) x

theorem fCr_fCr_self (i : ι) (x : FermionFock ι) : fCr i (fCr i x) = 0 :=
  LinearMap.congr_fun (fCr_sq i) x

theorem fAn_fAn_swap (i j : ι) (x : FermionFock ι) : fAn i (fAn j x) = -fAn j (fAn i x) :=
  fAnnih_swap_apply (coord i) (coord j) x

/-- The number operator of a fermion mode is a projection: `n_i^2 = n_i`. -/
theorem fNum_idem (i : ι) : fNum i * fNum i = fNum i := by
  refine LinearMap.ext fun x => ?_
  unfold fNum
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, fAn_fCr_self, map_sub,
    fCr_fCr_self, sub_zero]

/-- **Count 0 or 1.** The only possible eigenvalues of the number operator of a fermion mode
are `0` and `1`. -/
theorem fNum_eigenvalue (i : ι) (x : FermionFock ι) (c : ℂ) (hx : x ≠ 0)
    (h : fNum i x = c • x) : c = 0 ∨ c = 1 := by
  have h2 : fNum i (fNum i x) = fNum i x := LinearMap.congr_fun (fNum_idem i) x
  rw [h, map_smul, h, smul_smul] at h2
  have h3 : (c * c - c) • x = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · have h5 : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact h4
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact Or.inl h6
    · exact Or.inr (sub_eq_zero.mp h6)
  · exact absurd h4 hx

/-- The occupation state of a list of modes: `c†_{i₁} c†_{i₂} ⋯ c†_{i_k} |0⟩`, the exterior
product of the mode vectors in the order of the list. -/
noncomputable def fOcc (l : List ι) : FermionFock ι :=
  (l.map fun i => ExteriorAlgebra.ι ℂ (mode i)).prod

/-- The empty list gives the vacuum, the unit of the exterior algebra. -/
theorem fOcc_nil : fOcc ([] : List ι) = 1 := rfl

theorem fOcc_cons (i : ι) (l : List ι) : fOcc (i :: l) = fCr i (fOcc l) := by
  unfold fOcc
  rw [List.map_cons, List.prod_cons]
  rfl

theorem fOcc_append (l₁ l₂ : List ι) : fOcc (l₁ ++ l₂) = fOcc l₁ * fOcc l₂ := by
  unfold fOcc
  rw [List.map_append, List.prod_append]

/-- The vacuum is annihilated by every mode. -/
theorem fAn_vacuum (i : ι) : fAn i (1 : FermionFock ι) = 0 := fAnnih_one (coord i)

/-- An empty mode cannot be emptied: `c_i` kills every occupation state that does not contain
the mode `i`. -/
theorem fAn_fOcc_of_notMem (i : ι) (l : List ι) (h : i ∉ l) : fAn i (fOcc l) = 0 := by
  induction l with
  | nil => exact fAn_vacuum i
  | cons j l ih =>
    rw [fOcc_cons, fAn_fCr_of_ne (fun (hij : i = j) => h (by rw [hij]; exact List.mem_cons_self)),
      ih (fun hl => h (List.mem_cons_of_mem j hl)), map_zero, neg_zero]

/-- **Sign rule for any number of modes (filling).** Creating the mode `i` on a state in which
`l₁.length` modes stand before the place of `i` gives the sign `(-1)^(l₁.length)`. -/
theorem fCr_fOcc_append (i : ι) (l₁ l₂ : List ι) :
    fCr i (fOcc (l₁ ++ l₂)) = (-1 : ℂ) ^ l₁.length • fOcc (l₁ ++ i :: l₂) := by
  induction l₁ with
  | nil => rw [List.nil_append, List.nil_append, List.length_nil, pow_zero, one_smul, fOcc_cons]
  | cons j l ih =>
    rw [List.cons_append, List.cons_append, fOcc_cons, fOcc_cons, fCr_fCr_swap, ih, map_smul,
      List.length_cons, pow_succ, mul_neg_one, neg_smul]

/-- **Sign rule for any number of modes (emptying).** -/
theorem fAn_fOcc_append (i : ι) (l₁ l₂ : List ι) (h₁ : i ∉ l₁) (h₂ : i ∉ l₂) :
    fAn i (fOcc (l₁ ++ i :: l₂)) = (-1 : ℂ) ^ l₁.length • fOcc (l₁ ++ l₂) := by
  induction l₁ with
  | nil =>
    rw [List.nil_append, List.nil_append, List.length_nil, pow_zero, one_smul, fOcc_cons,
      fAn_fCr_self, fAn_fOcc_of_notMem i l₂ h₂, map_zero, sub_zero]
  | cons j l ih =>
    rw [List.cons_append, List.cons_append, fOcc_cons, fOcc_cons,
      fAn_fCr_of_ne (fun (hij : i = j) => h₁ (by rw [hij]; exact List.mem_cons_self)),
      ih (fun hl => h₁ (List.mem_cons_of_mem j hl)), map_smul, List.length_cons, pow_succ,
      mul_neg_one, neg_smul]

/-- Filling two neighbouring modes in the other order changes the sign of the state, wherever
they stand among any number of other modes. -/
theorem fOcc_swap (l₁ l₂ : List ι) (i j : ι) :
    fOcc (l₁ ++ i :: j :: l₂) = -fOcc (l₁ ++ j :: i :: l₂) := by
  rw [fOcc_append, fOcc_append, fOcc_cons, fOcc_cons, fOcc_cons, fOcc_cons, fCr_fCr_swap,
    mul_neg]

/-- **Sign rule for any number of modes (reordering).** Filling `k` modes in an order changed by
a permutation `σ` multiplies the state by the sign of `σ`. -/
theorem fOcc_perm {k : ℕ} (m : Fin k → ι) (σ : Equiv.Perm (Fin k)) :
    fOcc (List.ofFn (m ∘ σ)) = Equiv.Perm.sign σ • fOcc (List.ofFn m) := by
  have h : ∀ f : Fin k → ι, fOcc (List.ofFn f) =
      ExteriorAlgebra.ιMulti ℂ k (fun a => mode (f a)) := by
    intro f
    unfold fOcc
    rw [ExteriorAlgebra.ιMulti_apply, List.map_ofFn]
    rfl
  rw [h, h]
  exact AlternatingMap.map_perm (ExteriorAlgebra.ιMulti ℂ k) (fun a => mode (m a)) σ

/-- **No double filling, any number of modes.** Creating a mode that is already occupied gives
zero. -/
theorem fCr_fOcc_of_mem (i : ι) (l : List ι) (h : i ∈ l) : fCr i (fOcc l) = 0 := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem h
  rw [hl, fCr_fOcc_append, fOcc_append, fOcc_cons, fOcc_cons, fCr_fCr_self, mul_zero, smul_zero]

/-- The number operator gives `0` on a state in which the mode is empty. -/
theorem fNum_fOcc_of_notMem (i : ι) (l : List ι) (h : i ∉ l) : fNum i (fOcc l) = 0 := by
  unfold fNum
  rw [Module.End.mul_apply, fAn_fOcc_of_notMem i l h, map_zero]

/-- The number operator gives `1` on a state in which the mode is filled. -/
theorem fNum_fOcc_of_mem (i : ι) (l : List ι) (hl : l.Nodup) (h : i ∈ l) :
    fNum i (fOcc l) = fOcc l := by
  obtain ⟨l₁, l₂, hl'⟩ := List.append_of_mem h
  rw [hl'] at hl ⊢
  have hni : i ∉ l₁ ++ l₂ := (List.nodup_cons.mp (List.nodup_middle.mp hl)).1
  unfold fNum
  rw [Module.End.mul_apply,
    fAn_fOcc_append i l₁ l₂ (fun h₁ => hni (List.mem_append_left l₂ h₁))
      (fun h₂ => hni (List.mem_append_right l₁ h₂)),
    map_smul, fCr_fOcc_append, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- Emptying the modes of a list one after the other, the first of the list first. -/
noncomputable def fAnAlong (l : List ι) : Module.End ℂ (FermionFock ι) :=
  (l.reverse.map fAn).prod

theorem fAnAlong_nil (x : FermionFock ι) : fAnAlong ([] : List ι) x = x := rfl

theorem fAnAlong_cons (i : ι) (l : List ι) (x : FermionFock ι) :
    fAnAlong (i :: l) x = fAnAlong l (fAn i x) := by
  unfold fAnAlong
  rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, Module.End.mul_apply]

/-- Emptying a filled state mode by mode gives back the vacuum. -/
theorem fAnAlong_fOcc (l : List ι) (hl : l.Nodup) : fAnAlong l (fOcc l) = 1 := by
  induction l with
  | nil => exact fAnAlong_nil _
  | cons i l ih =>
    rw [fAnAlong_cons, fOcc_cons, fAn_fCr_self,
      fAn_fOcc_of_notMem i l (List.nodup_cons.mp hl).1, map_zero, sub_zero,
      ih (List.nodup_cons.mp hl).2]

/-- A state in which distinct modes are filled is not zero. -/
theorem fOcc_ne_zero (l : List ι) (hl : l.Nodup) : fOcc l ≠ 0 := by
  intro h
  have h1 := fAnAlong_fOcc l hl
  rw [h, map_zero] at h1
  exact zero_ne_one h1

end Fermion

/-! ## 6. Fermions: emptying a list of modes, general one-particle states -/

section FermionAux

variable {ι : Type u}

theorem fAnAlong_append_cons (l₁ l₂ : List ι) (s : ι) (x : FermionFock ι) :
    fAnAlong (l₁ ++ s :: l₂) x = (-1 : ℂ) ^ l₁.length • fAnAlong (l₁ ++ l₂) (fAn s x) := by
  induction l₁ generalizing x with
  | nil =>
    rw [List.nil_append, List.nil_append, List.length_nil, pow_zero, one_smul, fAnAlong_cons]
  | cons j l ih =>
    rw [List.cons_append, List.cons_append, fAnAlong_cons, fAnAlong_cons, ih,
      fAn_fAn_swap s j x, map_neg, smul_neg, List.length_cons, pow_succ, mul_neg_one, neg_smul]

theorem fAnAlong_fCr_of_notMem (t : ι) (l : List ι) (h : t ∉ l) (y : FermionFock ι) :
    fAnAlong l (fCr t y) = (-1 : ℂ) ^ l.length • fCr t (fAnAlong l y) := by
  induction l generalizing y with
  | nil => rw [fAnAlong_nil, fAnAlong_nil, List.length_nil, pow_zero, one_smul]
  | cons j l ih =>
    rw [fAnAlong_cons, fAnAlong_cons,
      fAn_fCr_of_ne (fun (hjt : j = t) => h (by rw [hjt]; exact List.mem_cons_self)), map_neg,
      ih (fun hl => h (List.mem_cons_of_mem j hl)), List.length_cons, pow_succ, mul_neg_one,
      neg_smul]

/-- A state with a filled mode has no vacuum component. -/
theorem vac_fCr (i : ι) (x : FermionFock ι) :
    ExteriorAlgebra.algebraMapInv (fCr i x) = 0 := by
  have h : ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℂ (mode i)) = 0 := by
    unfold ExteriorAlgebra.algebraMapInv
    rw [ExteriorAlgebra.lift_ι_apply]
    rfl
  unfold fCr
  rw [fCreate_apply, map_mul, h, zero_mul]

end FermionAux

section FermionSmeared

variable {ι : Type u}

/-- The annihilation operator of the functional `⟨v, ·⟩` in terms of the mode operators. -/
theorem fAnnih_bra (v : Modes ι) :
    fAnnih (bra v) = ∑ i ∈ v.support, starRingEnd ℂ (v i) • fAn i := by
  unfold bra fAn fAnnih
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]

/-- The creation operator of a one-particle state in terms of the mode operators. -/
theorem fCreate_eq_sum (v : Modes ι) : fCreate v = ∑ i ∈ v.support, v i • fCr i := by
  refine LinearMap.ext fun x => ?_
  have h := congrArg (ExteriorAlgebra.ι ℂ) (modes_eq_sum v)
  rw [map_sum] at h
  rw [fCreate_apply, h, Finset.sum_mul, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_mul_assoc, LinearMap.smul_apply]
  rfl

/-- **Fermion anticommutation relation in terms of the one-particle Hermitian form.**
`c(v) c†(w) + c†(w) c(v) = ⟨v, w⟩`, where `c(v)` annihilates with the functional `⟨v, ·⟩`. -/
theorem fermion_car_inner (v w : Modes ι) :
    fAnnih (bra v) * fCreate w + fCreate w * fAnnih (bra v) =
      (∑ i ∈ v.support, starRingEnd ℂ (v i) * w i) • (1 : Module.End ℂ (FermionFock ι)) := by
  rw [fermion_car, bra_apply]

/-- **Two spin species.** For modes given by an orbital `k` and a spin `s` (the index set
`κ × Bool`), the anticommutation relations hold within and across the species. -/
theorem fermion_car_two_species {κ : Type u} [DecidableEq κ] (k k' : κ) (s s' : Bool) :
    fAn (k, s) * fCr (k', s') + fCr (k', s') * fAn (k, s) =
      if k = k' ∧ s = s' then 1 else 0 := by
  rw [fermion_car_modes]
  simp only [Prod.mk.injEq]

end FermionSmeared

/-! ## 7. Fermions: the ordered occupation basis, Jordan-Wigner signs, the Fock form -/

section FermionOrdered

variable {ι : Type u} [LinearOrder ι]

/-- The occupation state `|S⟩` of a finite set `S` of modes, filled in increasing order. -/
noncomputable def fSt (S : Finset ι) : FermionFock ι := fOcc (S.sort (· ≤ ·))

theorem fSt_empty : fSt (∅ : Finset ι) = 1 := by
  unfold fSt
  rw [Finset.sort_empty, fOcc_nil]

theorem fSt_insert_min (a : ι) (S : Finset ι) (h : ∀ x ∈ S, a < x) :
    fSt (insert a S) = fCr a (fSt S) := by
  unfold fSt
  rw [Finset.sort_insert (· ≤ ·) (fun b hb => (h b hb).le) (fun ha => lt_irrefl a (h a ha)),
    fOcc_cons]

/-- The Jordan-Wigner sign of the mode `i` on the set `S` of filled modes: `-1` to the number of
filled modes that come before `i`. -/
noncomputable def jwSign (i : ι) (S : Finset ι) : ℂ := (-1) ^ (S.filter (· < i)).card

theorem jwSign_mul_self (i : ι) (S : Finset ι) : jwSign i S * jwSign i S = 1 := by
  unfold jwSign
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem jwSign_conj (i : ι) (S : Finset ι) : starRingEnd ℂ (jwSign i S) = jwSign i S := by
  unfold jwSign
  rw [map_pow, map_neg, map_one]

theorem jwSign_insert_lt (i a : ι) (s : Finset ι) (h : a < i) (has : a ∉ s) :
    jwSign i (insert a s) = -jwSign i s := by
  unfold jwSign
  rw [Finset.filter_insert, if_pos h,
    Finset.card_insert_of_notMem (fun hm => has (Finset.mem_of_mem_filter a hm)), pow_succ,
    mul_neg_one]

theorem jwSign_of_forall_lt (i : ι) (S : Finset ι) (h : ∀ x ∈ S, i < x) : jwSign i S = 1 := by
  unfold jwSign
  rw [Finset.filter_eq_empty_iff.mpr (fun x hx => not_lt.mpr (h x hx).le), Finset.card_empty,
    pow_zero]

theorem jwSign_erase (i : ι) (S : Finset ι) : jwSign i (S.erase i) = jwSign i S := by
  have h : (S.erase i).filter (· < i) = S.filter (· < i) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨ne_of_lt h.2, h.1⟩, h.2⟩⟩
  unfold jwSign
  rw [h]

theorem jwSign_insert_self (i : ι) (S : Finset ι) : jwSign i (insert i S) = jwSign i S := by
  unfold jwSign
  rw [Finset.filter_insert, if_neg (lt_irrefl i)]

/-- **Jordan-Wigner rule for filling, any number of modes.** `c†_i |S⟩ = 0` when `i` is filled,
and otherwise `(-1)^(number of filled modes before i) |S ∪ {i}⟩`. -/
theorem fCr_fSt (i : ι) (S : Finset ι) :
    fCr i (fSt S) = if i ∈ S then 0 else jwSign i S • fSt (insert i S) := by
  induction S using Finset.induction_on_min with
  | h0 =>
    rw [if_neg (Finset.notMem_empty i),
      jwSign_of_forall_lt i ∅ (fun x hx => absurd hx (Finset.notMem_empty x)), one_smul,
      fSt_insert_min i ∅ (fun x hx => absurd hx (Finset.notMem_empty x))]
  | step a s ha ih =>
    rw [fSt_insert_min a s ha]
    rcases lt_trichotomy i a with h | h | h
    · have hall : ∀ x ∈ insert a s, i < x := fun x hx =>
        (Finset.mem_insert.mp hx).elim (fun hxa => by rw [hxa]; exact h)
          (fun hxs => h.trans (ha x hxs))
      rw [if_neg (fun hi => lt_irrefl i (hall i hi)), jwSign_of_forall_lt i _ hall, one_smul,
        fSt_insert_min i (insert a s) hall, fSt_insert_min a s ha]
    · rw [h, fCr_fCr_self, if_pos (Finset.mem_insert_self a s)]
    · rw [fCr_fCr_swap, ih]
      by_cases hi : i ∈ s
      · rw [if_pos hi, map_zero, neg_zero, if_pos (Finset.mem_insert_of_mem hi)]
      · have hall : ∀ x ∈ insert i s, a < x := fun x hx =>
          (Finset.mem_insert.mp hx).elim (fun hxi => by rw [hxi]; exact h) (fun hxs => ha x hxs)
        rw [if_neg hi,
          if_neg (fun hm => (Finset.mem_insert.mp hm).elim (fun (hia : i = a) => ne_of_gt h hia)
            hi),
          map_smul, ← fSt_insert_min a (insert i s) hall, Finset.insert_comm i a s,
          jwSign_insert_lt i a s h (fun has => lt_irrefl a (ha a has)), neg_smul]

theorem fSt_eq_fCr_erase (i : ι) (S : Finset ι) (hi : i ∈ S) :
    fSt S = jwSign i S • fCr i (fSt (S.erase i)) := by
  have h1 := fCr_fSt i (S.erase i)
  rw [if_neg (Finset.notMem_erase i S), Finset.insert_erase hi, jwSign_erase] at h1
  rw [h1, smul_smul, jwSign_mul_self, one_smul]

theorem fAn_fSt_of_notMem (i : ι) (S : Finset ι) (hi : i ∉ S) : fAn i (fSt S) = 0 :=
  fAn_fOcc_of_notMem i _ (fun hm => hi ((Finset.mem_sort (· ≤ ·)).mp hm))

/-- **Jordan-Wigner rule for emptying, any number of modes.** `c_i |S⟩ = 0` when `i` is empty,
and otherwise `(-1)^(number of filled modes before i) |S \ {i}⟩`. -/
theorem fAn_fSt (i : ι) (S : Finset ι) :
    fAn i (fSt S) = if i ∈ S then jwSign i S • fSt (S.erase i) else 0 := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    conv_lhs => rw [fSt_eq_fCr_erase i S hi]
    rw [map_smul, fAn_fCr_self, fAn_fSt_of_notMem i _ (Finset.notMem_erase i S), map_zero,
      sub_zero]
  · rw [if_neg hi, fAn_fSt_of_notMem i S hi]

/-- **Count 0 or 1.** The number operator of the mode `i` gives `1` on the states in which `i` is
filled and `0` on the others. -/
theorem fNum_fSt (i : ι) (S : Finset ι) : fNum i (fSt S) = if i ∈ S then fSt S else 0 := by
  unfold fNum
  rw [Module.End.mul_apply, fAn_fSt]
  by_cases hi : i ∈ S
  · rw [if_pos hi, if_pos hi, map_smul]
    exact (fSt_eq_fCr_erase i S hi).symm
  · rw [if_neg hi, if_neg hi, map_zero]

/-- The amplitude of the state `|S⟩` in a vector: empty the modes of `S` in increasing order and
read off the vacuum component. -/
noncomputable def fCoord (S : Finset ι) : FermionFock ι →ₗ[ℂ] ℂ :=
  ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ fAnAlong (S.sort (· ≤ ·))

theorem fCoord_fSt_self (S : Finset ι) : fCoord S (fSt S) = 1 := by
  unfold fCoord fSt
  rw [LinearMap.comp_apply, fAnAlong_fOcc _ (Finset.sort_nodup S (· ≤ ·))]
  exact map_one ExteriorAlgebra.algebraMapInv

theorem fCoord_fSt_of_ne (S T : Finset ι) (h : S ≠ T) : fCoord S (fSt T) = 0 := by
  have hex : (∃ s, s ∈ S ∧ s ∉ T) ∨ (∃ t, t ∈ T ∧ t ∉ S) := by
    by_contra hcon
    rw [not_or, not_exists, not_exists] at hcon
    exact h (Finset.ext fun x => ⟨fun hx => by_contra fun hx' => hcon.1 x ⟨hx, hx'⟩,
      fun hx => by_contra fun hx' => hcon.2 x ⟨hx, hx'⟩⟩)
  unfold fCoord
  rw [LinearMap.comp_apply]
  rcases hex with ⟨s, hsS, hsT⟩ | ⟨t, htT, htS⟩
  · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hsS)
    rw [hl, fAnAlong_append_cons, fAn_fSt_of_notMem s T hsT, map_zero, smul_zero, map_zero]
  · rw [fSt_eq_fCr_erase t T htT, map_smul,
      fAnAlong_fCr_of_notMem t _ (fun hm => htS ((Finset.mem_sort (· ≤ ·)).mp hm)), map_smul,
      map_smul, AlgHom.toLinearMap_apply, vac_fCr, smul_zero, smul_zero]

/-- The ordered occupation states are linearly independent. -/
theorem fSt_linearIndependent : LinearIndependent ℂ (fSt : Finset ι → FermionFock ι) := by
  rw [linearIndependent_iff']
  intro s g hg T hT
  have h := congrArg (fCoord T) hg
  rw [map_sum, map_zero,
    Finset.sum_eq_single T
      (fun S _ hne => by rw [map_smul, fCoord_fSt_of_ne T S (Ne.symm hne), smul_zero])
      (fun hn => absurd hT hn),
    map_smul, fCoord_fSt_self, smul_eq_mul, mul_one] at h
  exact h

/-- The ordered occupation states span the fermion Fock space. -/
theorem fSt_span :
    ⊤ ≤ Submodule.span ℂ (Set.range (fSt : Finset ι → FermionFock ι)) := by
  have hcr : ∀ (i : ι) (x : FermionFock ι),
      x ∈ Submodule.span ℂ (Set.range (fSt : Finset ι → FermionFock ι)) →
      fCr i x ∈ Submodule.span ℂ (Set.range (fSt : Finset ι → FermionFock ι)) := by
    intro i x hx
    have hmap : (Submodule.span ℂ (Set.range (fSt : Finset ι → FermionFock ι))).map (fCr i) ≤
        Submodule.span ℂ (Set.range (fSt : Finset ι → FermionFock ι)) := by
      rw [Submodule.map_span_le]
      intro m hm
      obtain ⟨S, hS⟩ := hm
      rw [← hS, fCr_fSt]
      split_ifs
      · exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    exact hmap (Submodule.mem_map_of_mem hx)
  have hgen : ∀ (v : Modes ι) (x : FermionFock ι),
      x ∈ Submodule.span ℂ (Set.range (fSt : Finset ι → FermionFock ι)) →
      ExteriorAlgebra.ι ℂ v * x ∈ Submodule.span ℂ (Set.range (fSt : Finset ι → FermionFock ι)) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero =>
      intro x hx
      rw [map_zero, zero_mul]
      exact Submodule.zero_mem _
    | add v w hv hw =>
      intro x hx
      rw [map_add, add_mul]
      exact Submodule.add_mem _ (hv x hx) (hw x hx)
    | single i c =>
      intro x hx
      have hc : (Finsupp.single i c : Modes ι) = c • mode i := by
        unfold mode
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hc, map_smul, smul_mul_assoc]
      exact Submodule.smul_mem _ c (hcr i x hx)
  have hall : ∀ x : FermionFock ι,
      x ∈ Submodule.span ℂ (Set.range (fSt : Finset ι → FermionFock ι)) := by
    intro x
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, ← fSt_empty]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨∅, rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | ι_mul x v hx => exact hgen v x hx
  exact fun x _ => hall x

/-- The ordered occupation states `|S⟩`, `S` a finite set of modes, form a basis of the fermion
Fock space. -/
noncomputable def fBasis (ι : Type u) [LinearOrder ι] :
    Module.Basis (Finset ι) ℂ (FermionFock ι) :=
  Module.Basis.mk fSt_linearIndependent fSt_span

theorem fBasis_apply (S : Finset ι) : fBasis ι S = fSt S :=
  Module.Basis.mk_apply fSt_linearIndependent fSt_span S

/-- The Fock Hermitian form of the fermion Fock space: the form in which the ordered occupation
states are orthonormal. -/
noncomputable def fInner (x y : FermionFock ι) : ℂ := formOf (fBasis ι) x y

/-- The ordered occupation states are orthonormal. -/
theorem fInner_fSt (S T : Finset ι) : fInner (fSt S) (fSt T) = if S = T then 1 else 0 := by
  unfold fInner
  rw [← fBasis_apply, ← fBasis_apply, formOf_basis]

/-- **Adjointness.** `⟨c†_i x, y⟩ = ⟨x, c_i y⟩` for the Fock form: the annihilation operator of
a mode is the adjoint of its creation operator. -/
theorem fInner_adjoint (i : ι) (x y : FermionFock ι) :
    fInner (fCr i x) y = fInner x (fAn i y) := by
  unfold fInner
  refine formOf_adjoint_of_basis (fBasis ι) (fCr i) (fAn i) (fun S T => ?_) x y
  rw [fBasis_apply, fBasis_apply, fCr_fSt, fAn_fSt]
  by_cases hS : i ∈ S
  · rw [if_pos hS, formOf_zero_left]
    by_cases hT : i ∈ T
    · rw [if_pos hT, formOf_smul_right, ← fBasis_apply, ← fBasis_apply, formOf_basis,
        if_neg (fun (hST : S = T.erase i) => Finset.notMem_erase i T (by rw [← hST]; exact hS)),
        smul_zero]
    · rw [if_neg hT, formOf_zero_right]
  · rw [if_neg hS, formOf_smul_left, jwSign_conj]
    by_cases hT : i ∈ T
    · rw [if_pos hT, formOf_smul_right, ← fBasis_apply, ← fBasis_apply, ← fBasis_apply,
        ← fBasis_apply, formOf_basis, formOf_basis]
      by_cases hST : insert i S = T
      · have h1 : S = T.erase i := by rw [← hST, Finset.erase_insert hS]
        have h2 : jwSign i T = jwSign i S := by rw [← hST, jwSign_insert_self]
        rw [if_pos hST, if_pos h1, h2]
      · have h1 : ¬S = T.erase i := fun h1 => hST (by rw [h1, Finset.insert_erase hT])
        rw [if_neg hST, if_neg h1, smul_zero, smul_zero]
    · rw [if_neg hT, formOf_zero_right, ← fBasis_apply, ← fBasis_apply, formOf_basis,
        if_neg (fun (hST : insert i S = T) => hT (by rw [← hST]; exact Finset.mem_insert_self i S)),
        smul_zero]

/-- The adjoint is unique: an operator `T` with `⟨c†_i x, y⟩ = ⟨x, T y⟩` for all `x`, `y` is the
annihilation operator `c_i`. -/
theorem fAn_unique_adjoint (i : ι) (T : Module.End ℂ (FermionFock ι))
    (h : ∀ x y, fInner (fCr i x) y = fInner x (T y)) : T = fAn i :=
  formOf_adjoint_unique (fBasis ι) (fCr i) T (fAn i) h (fInner_adjoint i)

/-- The Fock form is positive. -/
theorem fInner_self_nonneg (x : FermionFock ι) : 0 ≤ (fInner x x).re ∧ (fInner x x).im = 0 :=
  formOf_self_nonneg (fBasis ι) x

/-- The Fock form is definite. -/
theorem fInner_self_eq_zero (x : FermionFock ι) : fInner x x = 0 ↔ x = 0 :=
  formOf_self_eq_zero (fBasis ι) x

/-- The Fock form is conjugate symmetric. -/
theorem fInner_conj_symm (x y : FermionFock ι) : fInner y x = starRingEnd ℂ (fInner x y) :=
  formOf_conj_symm (fBasis ι) x y

end FermionOrdered

section FermionOrderedSmeared

variable {ι : Type u} [LinearOrder ι]

/-- **Adjointness, general form.** `⟨c†(v) x, y⟩ = ⟨x, c(v) y⟩` for every one-particle state
`v`. -/
theorem fInner_adjoint_gen (v : Modes ι) (x y : FermionFock ι) :
    fInner (fCreate v x) y = fInner x (fAnnih (bra v) y) := by
  rw [fCreate_eq_sum, fAnnih_bra]
  exact formOf_adjoint_sum (fBasis ι) v.support (fun i => v i) fCr fAn
    (fun i _ => fInner_adjoint i) x y

/-- The vacuum has norm one. -/
theorem fInner_vacuum : fInner (1 : FermionFock ι) 1 = 1 := by
  unfold fInner
  rw [← fSt_empty, ← fBasis_apply, formOf_basis_self]

/-- On one-particle states the Fock form is the Hermitian form of the one-particle space. -/
theorem fInner_one_particle (v w : Modes ι) :
    fInner (ExteriorAlgebra.ι ℂ v) (ExteriorAlgebra.ι ℂ w) = bra v w := by
  have hv : ExteriorAlgebra.ι ℂ v = fCreate v 1 := by rw [fCreate_apply, mul_one]
  have hw : ExteriorAlgebra.ι ℂ w = fCreate w 1 := by rw [fCreate_apply, mul_one]
  have hcar := fermion_car_apply (bra v) w 1
  rw [fAnnih_one, map_zero, add_zero] at hcar
  rw [hv, hw, fInner_adjoint_gen, hcar]
  unfold fInner
  rw [formOf_smul_right, ← fSt_empty, ← fBasis_apply, formOf_basis_self, smul_eq_mul, mul_one]

end FermionOrderedSmeared

/-! ## 8. Fermions: an index set with no order given -/

/-- **Any index set.** For an arbitrary set of modes, with no order given, the fermion Fock
space carries a positive definite, conjugate symmetric form, linear in its second argument and
normalized on the vacuum, for which `c(v)` is the adjoint of `c†(v)` for every one-particle
state `v`. (A linear order of the modes is chosen to write the form down.) -/
theorem fermion_fock_form_exists (ι : Type u) :
    ∃ F : FermionFock ι → FermionFock ι → ℂ,
      F 1 1 = 1 ∧ (∀ x, 0 ≤ (F x x).re ∧ (F x x).im = 0) ∧ (∀ x, F x x = 0 ↔ x = 0) ∧
      (∀ x y, F y x = starRingEnd ℂ (F x y)) ∧
      (∀ x y z, F x (y + z) = F x y + F x z) ∧ (∀ (c : ℂ) x y, F x (c • y) = c * F x y) ∧
      ∀ v x y, F (fCreate v x) y = F x (fAnnih (bra v) y) := by
  obtain ⟨inst, _⟩ := exists_wellOrder ι
  exact ⟨@fInner ι inst, @fInner_vacuum ι inst, @fInner_self_nonneg ι inst,
    @fInner_self_eq_zero ι inst, @fInner_conj_symm ι inst,
    fun x y z => formOf_add_right (@fBasis ι inst) x y z,
    fun c x y => formOf_smul_right (@fBasis ι inst) c x y, @fInner_adjoint_gen ι inst⟩

end W50_Q0141

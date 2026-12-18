import Mathlib

/-!
# W44 Q-0049: orbital angular momentum is whole, with spherical-harmonic eigenfunctions

Catalog statement: "Derive that orbital angular momentum takes only integer values of l, with
spherical-harmonic eigenfunctions."

## The setting, from its own definitions (units with `ħ = 1`; `LsqH` shows `ħ`)

* Space is `R3 = Fin 3 → ℝ`, a point is `(x, y, z) = (x 0, x 1, x 2)`, and `nsq x = x² + y² + z²`.
  A wavefunction is any function `f : R3 → ℂ`.
* `rotVec i x = e_i × x` is the velocity field of the rotation about the axis `i`, and
  `rotD i f x` is the derivative of `f` at `x` along it: `rotD 0 = y ∂z - z ∂y`,
  `rotD 1 = z ∂x - x ∂z`, `rotD 2 = x ∂y - y ∂x` (`rotD_eq`). `hasDerivAt_comp_rotation` shows that
  `rotD i f x` is the rate of change of `f` along the rotation of `x` about the axis `i`.
* `angMom i f = -i (r × ∇)_i f` is the orbital angular momentum `L = r × p` with `p = -i ∇`, and
  `Lsq f = L_x (L_x f) + L_y (L_y f) + L_z (L_z f)`. The components obey `[L_x, L_y] = i L_z` and
  its cyclic versions (`rotD_comm` for twice continuously differentiable functions, `rotP_comm` for
  polynomials, both written for `r × ∇`).
* `IsSolidHarmonic l h`: `h` is a polynomial in `x, y, z` with complex coefficients, homogeneous of
  degree `l`, with zero Laplacian `lapP h` (`lapF_evalP`: `lapP` is the Laplacian of the polynomial
  function). A spherical harmonic of degree `l` is the function on the unit sphere given by such
  an `h`; this is the standard definition.

## Main theorems

* `orbital_eigenfunction_on_sphere`: if `f` is twice continuously differentiable near the unit
  sphere, `L² f = lam f` at every point of the unit sphere for a complex number `lam`, and `f` is
  not identically zero there, then `lam = l (l + 1)` for a whole number `l` and on the unit
  sphere `f` takes the values of a solid harmonic of degree `l`. No assumption that `f` is a
  polynomial, or that `lam` is real, is made.
* `eigenvalue_iff`: the eigenvalues of `L²` on the unit sphere are exactly the numbers
  `l (l + 1)`, `l = 0, 1, 2, ...` (each occurs: `exists_eigenfunction`, with `(x + i y)^l`).
* `eigenfunction_iff`: the eigenfunctions for `l (l + 1)` are exactly the functions that take on
  the unit sphere the values of a solid harmonic of degree `l`; that solid harmonic is unique
  (`IsSolidHarmonic.eq_of_eqOn_sphere`).
* `orbital_number_is_whole`: if the eigenvalue is written `j (j + 1)` with a real `j ≥ 0`, then
  `j` is a whole number; values such as `j = 1/2` do not occur.
* `orbital_eigenfunction_all_spheres`: a wavefunction that is an eigenfunction of `L²` away from
  the origin is on every sphere about the origin a spherical harmonic of one whole degree `l`.
* `orbital_eigenfunction_hbar`: with Planck's constant shown the eigenvalues are `ħ² l (l + 1)`.
* `angMom_two_topHarmonic`: `(x + i y)^l` has `L_z = l`. `pair_eq_zero_of_degree_ne`,
  `pair_conj_eq_zero_of_degree_ne`: spherical harmonics of different degrees are orthogonal.

## How it is proved

1. Polynomials (Part 1): `L² = E (E + 1) - r² Δ` with `E` the Euler operator (`LsqP_eq`), so a
   solid harmonic of degree `l` has `L² = l (l + 1)`; Fischer's decomposition (`fischer_full`):
   every form of degree `d` is `Σ_k r^(2k) h_k` with `h_k` a solid harmonic of degree `d - 2k`, so
   on the unit sphere every polynomial is a finite sum of solid harmonics.
2. `L²` at a point of a sphere only sees the values of the function on that sphere
   (`Lsq_comp_dir`, `Lsq_congr_of_eqOn_sphere`). A function on the unit sphere is carried to all of
   space as `shell b x = cut x • b (x / |x|)` with a fixed smooth radial cutoff, and
   `pair a b = ∫ shell a * shell b` over space.
3. Integration by parts in space (Mathlib's
   `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) gives Green's identity
   `pair_Lsq_left` and the symmetry `pair_Lsq_symm` of `L²`; hence an eigenfunction pairs to zero
   with every solid harmonic whose `l (l + 1)` is not its eigenvalue (`pair_eq_zero_of_eigen`).
4. Stone-Weierstrass on the unit sphere (`exists_poly_near`): a function that pairs to zero with
   every polynomial vanishes on the unit sphere (`eq_zero_on_sphere_of_pair_evalP`). With 1 and 3
   this forces `lam = l (l + 1)`.
5. The solid harmonics of degree `l` form a finite-dimensional space
   (`finiteDimensional_solidHarmonics`) on which the pairing is nondegenerate, so there is a solid
   harmonic `h` with the same pairings as `f`; then `f - h` pairs to zero with every polynomial and
   vanishes on the unit sphere.

## Scope

* Eigenfunctions are classical: twice continuously differentiable near the unit sphere, with the
  eigen-equation at every point of it. Weak eigenfunctions (square-integrable functions on the
  sphere with the equation in the weak sense) are not treated; reducing them to classical ones is
  elliptic regularity, which is not proved here.
* "Spherical harmonic of degree `l`" means: the values on the unit sphere of a harmonic form of
  degree `l`. The formulas in the angles with Legendre functions, the count `2l + 1` of independent
  harmonics, and the full list `m = -l, ..., l` of `L_z` values are not in this file; only the top
  state `(x + i y)^l` with `L_z = l` is shown.
* `pair` is an integral over a shell around the unit sphere, a positive multiple of the integral
  over the sphere; that relation is used nowhere and is not proved here. The only statements
  above that mention `pair` are the two orthogonality statements.
* That a given physical system has `L = r × p` as its orbital angular momentum is the setting of
  the catalog statement, not something derived here.
-/

noncomputable section

namespace W44_Q0049

open MvPolynomial MeasureTheory

/-- Points of space: `(x, y, z) = (x 0, x 1, x 2)`. -/
abbrev R3 : Type := Fin 3 → ℝ

/-- Polynomials in `x, y, z` with complex coefficients. -/
abbrev Poly : Type := MvPolynomial (Fin 3) ℂ

/-! ## Part 1. Polynomials: harmonic forms and Fischer's decomposition -/

/-- `x² + y² + z²` as a polynomial. -/
def r2P : Poly := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

/-- The Laplacian `∂x² + ∂y² + ∂z²` on polynomials. -/
def lapP (p : Poly) : Poly := pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p) + pderiv 2 (pderiv 2 p)

/-- The Euler operator `x ∂x + y ∂y + z ∂z` on polynomials. -/
def eulerP (p : Poly) : Poly := X 0 * pderiv 0 p + X 1 * pderiv 1 p + X 2 * pderiv 2 p

/-- The derivative of a polynomial along the rotation about the axis `i`:
`y ∂z - z ∂y`, `z ∂x - x ∂z`, `x ∂y - y ∂x`. -/
def rotP (i : Fin 3) (p : Poly) : Poly :=
  X (i + 1) * pderiv (i + 2) p - X (i + 2) * pderiv (i + 1) p

/-- `L²` on polynomials: minus the sum of the three squared rotation derivatives. -/
def LsqP (p : Poly) : Poly := -(rotP 0 (rotP 0 p) + rotP 1 (rotP 1 p) + rotP 2 (rotP 2 p))

/-- A solid harmonic of degree `l`: a polynomial that is homogeneous of degree `l` and harmonic.
Its values on the unit sphere are a spherical harmonic of degree `l`. -/
def IsSolidHarmonic (l : ℕ) (h : Poly) : Prop := h.IsHomogeneous l ∧ lapP h = 0

theorem pderiv_comm (i j : Fin 3) (f : Poly) : pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add]
    simp only [Pi.single_apply]
    split_ifs <;> simp [hp] <;> ring

theorem rotP_zero (p : Poly) : rotP 0 p = X 1 * pderiv 2 p - X 2 * pderiv 1 p := rfl

theorem rotP_one (p : Poly) : rotP 1 p = X 2 * pderiv 0 p - X 0 * pderiv 2 p := rfl

theorem rotP_two (p : Poly) : rotP 2 p = X 0 * pderiv 1 p - X 1 * pderiv 0 p := rfl

/-- `L² = E (E + 1) - r² Δ` on polynomials, `E` the Euler operator. -/
theorem LsqP_eq (f : Poly) : LsqP f = eulerP (eulerP f) + eulerP f - r2P * lapP f := by
  have c10 := pderiv_comm 1 0 f
  have c20 := pderiv_comm 2 0 f
  have c21 := pderiv_comm 2 1 f
  simp only [LsqP, rotP_zero, rotP_one, rotP_two, eulerP, r2P, lapP, map_add, map_sub,
    Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_apply]
  simp only [c10, c20, c21]
  simp
  ring

theorem lapP_r2P_mul (g : Poly) : lapP (r2P * g) = r2P * lapP g + 4 * eulerP g + 6 * g := by
  simp only [r2P, lapP, eulerP, pow_two, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul,
    Pi.single_apply]
  simp
  ring

theorem lapP_add (f g : Poly) : lapP (f + g) = lapP f + lapP g := by
  simp only [lapP, map_add]; ring

theorem lapP_sub (f g : Poly) : lapP (f - g) = lapP f - lapP g := by
  simp only [lapP, map_sub]; ring

theorem lapP_C_mul (a : ℂ) (f : Poly) : lapP (C a * f) = C a * lapP f := by
  simp only [lapP, Derivation.leibniz, smul_eq_mul, pderiv_C, map_add]
  simp
  ring

theorem eulerP_C_mul (a : ℂ) (f : Poly) : eulerP (C a * f) = C a * eulerP f := by
  simp only [eulerP, Derivation.leibniz, smul_eq_mul, pderiv_C]
  simp
  ring

/-- Euler's identity: on a form of degree `n` the Euler operator is multiplication by `n`. -/
theorem eulerP_of_isHomogeneous {n : ℕ} {g : Poly} (hg : g.IsHomogeneous n) :
    eulerP g = C (n : ℂ) * g := by
  have h := hg.sum_X_mul_pderiv
  rw [Fin.sum_univ_three] at h
  rw [eulerP, h, nsmul_eq_mul, map_natCast]

theorem isHomogeneous_r2P : r2P.IsHomogeneous 2 := by
  unfold r2P
  exact (((isHomogeneous_X ℂ (0 : Fin 3)).pow 2).add ((isHomogeneous_X ℂ (1 : Fin 3)).pow 2)).add
    ((isHomogeneous_X ℂ (2 : Fin 3)).pow 2)

theorem isHomogeneous_r2P_mul {n : ℕ} {g : Poly} (hg : g.IsHomogeneous n) :
    (r2P * g).IsHomogeneous (n + 2) := by
  have h := isHomogeneous_r2P.mul hg
  rwa [add_comm] at h

theorem isHomogeneous_lapP {n : ℕ} {f : Poly} (hf : f.IsHomogeneous (n + 2)) :
    (lapP f).IsHomogeneous n := by
  have h : ∀ i : Fin 3, (pderiv i (pderiv i f)).IsHomogeneous n := by
    intro i
    have h1 := (hf.pderiv (i := i)).pderiv (i := i)
    have e : n + 2 - 1 - 1 = n := by omega
    rwa [e] at h1
  exact ((h 0).add (h 1)).add (h 2)

/-- Forms of degree `0` and `1` are harmonic. -/
theorem lapP_eq_zero_of_lt_two {d : ℕ} (hd : d < 2) {f : Poly} (hf : f.IsHomogeneous d) :
    lapP f = 0 := by
  have h : ∀ i : Fin 3, pderiv i (pderiv i f) = 0 := by
    intro i
    have h1 := hf.pderiv (i := i)
    have e : d - 1 = 0 := by omega
    rw [e, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h1
    rw [h1, pderiv_C]
  simp only [lapP, h, add_zero]

theorem lapP_r2P_mul_of_isHomogeneous {n : ℕ} {g : Poly} (hg : g.IsHomogeneous n) :
    lapP (r2P * g) = r2P * lapP g + ((4 * n + 6 : ℕ) : Poly) * g := by
  rw [lapP_r2P_mul, eulerP_of_isHomogeneous hg]
  push_cast
  simp only [map_natCast]
  ring

theorem natCast_mul_C_inv (c : ℕ) (hc : 1 ≤ c) : (c : Poly) * C (1 / (c : ℂ)) = 1 := by
  have h : ((c : ℕ) : Poly) = C (c : ℂ) := (map_natCast C c).symm
  rw [h, ← C_mul, mul_one_div_cancel (by exact_mod_cast (show c ≠ 0 by omega)), C_1]

/-- Fischer's step, by strong induction on the degree: (P) for every whole `c ≥ 1` the map
`g ↦ r² Δ g + c g` is onto the forms of degree `d`; (D) every form of degree `d` is a solid
harmonic of degree `d` plus `r²` times a form of degree `d - 2`. -/
theorem fischer_aux (d : ℕ) :
    (∀ c : ℕ, 1 ≤ c → ∀ t : Poly, t.IsHomogeneous d →
        ∃ g : Poly, g.IsHomogeneous d ∧ r2P * lapP g + (c : Poly) * g = t) ∧
    (∀ f : Poly, f.IsHomogeneous d →
        ∃ h g : Poly, IsSolidHarmonic d h ∧ f = h + r2P * g ∧
          ∀ n, d = n + 2 → g.IsHomogeneous n) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  by_cases hd : d < 2
  · refine ⟨fun c hc t ht => ?_, fun f hf => ?_⟩
    · refine ⟨C (1 / (c : ℂ)) * t, ht.C_mul _, ?_⟩
      rw [lapP_C_mul, lapP_eq_zero_of_lt_two hd ht, mul_zero, mul_zero, zero_add, ← mul_assoc,
        natCast_mul_C_inv c hc, one_mul]
    · exact ⟨f, 0, ⟨hf, lapP_eq_zero_of_lt_two hd hf⟩, by ring, fun n hn => by omega⟩
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
    have ihn := ih n (by omega)
    have hD : ∀ f : Poly, f.IsHomogeneous (n + 2) →
        ∃ h g : Poly, IsSolidHarmonic (n + 2) h ∧ f = h + r2P * g ∧
          ∀ m, n + 2 = m + 2 → g.IsHomogeneous m := by
      intro f hf
      obtain ⟨g, hg, hgt⟩ := ihn.1 (4 * n + 6) (by omega) (lapP f) (isHomogeneous_lapP hf)
      refine ⟨f - r2P * g, g, ⟨hf.sub (isHomogeneous_r2P_mul hg), ?_⟩, by ring, fun m hm => by
        obtain rfl : n = m := by omega
        exact hg⟩
      rw [lapP_sub, lapP_r2P_mul_of_isHomogeneous hg, hgt, sub_self]
    refine ⟨fun c hc t ht => ?_, hD⟩
    obtain ⟨h, g1, ⟨hh, hlh⟩, rfl, hg1⟩ := hD t ht
    have hg1n := hg1 n rfl
    obtain ⟨g2, hg2, hg2t⟩ := ihn.1 (c + (4 * n + 6)) (by omega) g1 hg1n
    refine ⟨C (1 / (c : ℂ)) * h + r2P * g2, (hh.C_mul _).add (isHomogeneous_r2P_mul hg2), ?_⟩
    rw [lapP_add, lapP_C_mul, hlh, mul_zero, zero_add, lapP_r2P_mul_of_isHomogeneous hg2, ← hg2t]
    have hci := natCast_mul_C_inv c hc
    push_cast at hci ⊢
    linear_combination h * hci

/-- Fischer's decomposition: every form of degree `d` is `Σ_k r^(2k) h_k` with `h_k` a solid
harmonic of degree `d - 2k`. -/
theorem fischer_full (d : ℕ) (f : Poly) (hf : f.IsHomogeneous d) :
    ∃ h : ℕ → Poly, (∀ k, 2 * k ≤ d → IsSolidHarmonic (d - 2 * k) (h k)) ∧
      f = ∑ k ∈ Finset.range (d / 2 + 1), r2P ^ k * h k := by
  induction d using Nat.strong_induction_on generalizing f with
  | _ d ih =>
  by_cases hd : d < 2
  · refine ⟨fun k => if k = 0 then f else 0, fun k hk => ?_, ?_⟩
    · obtain rfl : k = 0 := by omega
      simp only [if_true, Nat.mul_zero, Nat.sub_zero]
      exact ⟨hf, lapP_eq_zero_of_lt_two hd hf⟩
    · have : d / 2 = 0 := by omega
      rw [this]; simp
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
    obtain ⟨h0, g, hh0, rfl, hg⟩ := (fischer_aux (n + 2)).2 f hf
    obtain ⟨h', hh', hsum⟩ := ih n (by omega) g (hg n rfl)
    refine ⟨fun k => if k = 0 then h0 else h' (k - 1), fun k hk => ?_, ?_⟩
    · by_cases hk0 : k = 0
      · subst hk0; simpa using hh0
      · simp only [hk0, if_false]
        have e : n + 2 - 2 * k = n - 2 * (k - 1) := by omega
        rw [e]
        exact hh' (k - 1) (by omega)
    · have e : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
      rw [e, Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, pow_zero, one_mul, if_true]
      rw [add_comm]
      congr 1
      conv_lhs => rw [hsum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring

/-- A linear functional on polynomials that does not see the factor `r²` and vanishes on every
solid harmonic vanishes on every polynomial. -/
theorem functional_zero_of_harmonics (T : Poly →ₗ[ℂ] ℂ) (hr : ∀ g : Poly, T (r2P * g) = T g)
    (hh : ∀ (l : ℕ) (h : Poly), IsSolidHarmonic l h → T h = 0) (q : Poly) : T q = 0 := by
  have hpow : ∀ (k : ℕ) (g : Poly), T (r2P ^ k * g) = T g := by
    intro k g
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih => rw [pow_succ', mul_assoc, hr, ih]
  have hhom : ∀ (d : ℕ) (f : Poly), f.IsHomogeneous d → T f = 0 := by
    intro d f hf
    obtain ⟨h, hh', rfl⟩ := fischer_full d f hf
    rw [map_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hpow]
    exact hh _ _ (hh' k (by have := Finset.mem_range.mp hk; omega))
  have hq := sum_homogeneousComponent q
  rw [← hq, map_sum]
  exact Finset.sum_eq_zero fun d _ => hhom d _ (homogeneousComponent_isHomogeneous d q)

/-- A solid harmonic of degree `l` has `L² = l (l + 1)`. -/
theorem LsqP_of_isSolidHarmonic {l : ℕ} {h : Poly} (hh : IsSolidHarmonic l h) :
    LsqP h = C ((l : ℂ) * ((l : ℂ) + 1)) * h := by
  rw [LsqP_eq, hh.2, mul_zero, sub_zero, eulerP_of_isHomogeneous hh.1, eulerP_C_mul,
    eulerP_of_isHomogeneous hh.1, C_mul, C_add, C_1]
  ring

/-! ## Part 2. Wavefunctions on space: the definitions -/

/-- The squared distance from the origin, `x² + y² + z²`. -/
def nsq (x : R3) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- The value of a polynomial at a point of space. -/
def evalP (p : Poly) (x : R3) : ℂ := eval (fun i => (x i : ℂ)) p

/-- The polynomial with conjugated coefficients. -/
def conjP (p : Poly) : Poly := map (starRingEnd ℂ) p

/-- The unit vector along the axis `i`. -/
def unitVec (i : Fin 3) : R3 := Pi.single i 1

/-- The velocity field of the rotation about the axis `i`, the vector `e_i × x`. -/
def rotVec (i : Fin 3) : R3 →L[ℝ] R3 :=
  (ContinuousLinearMap.proj (i + 1) : R3 →L[ℝ] ℝ).smulRight (unitVec (i + 2)) -
    (ContinuousLinearMap.proj (i + 2) : R3 →L[ℝ] ℝ).smulRight (unitVec (i + 1))

/-- `(r × ∇)_i f`: the derivative of `f` along the rotation about the axis `i`. -/
def rotD (i : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ f x (rotVec i x)

/-- The orbital angular momentum `L_i = -i (r × ∇)_i`, in units with `ħ = 1`. -/
def angMom (i : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := -(Complex.I * rotD i f x)

/-- `L² = L_x² + L_y² + L_z²`. -/
def Lsq (f : R3 → ℂ) (x : R3) : ℂ :=
  angMom 0 (angMom 0 f) x + angMom 1 (angMom 1 f) x + angMom 2 (angMom 2 f) x

/-- The direction of a point, `x / |x|`. -/
def dir (x : R3) : R3 := (Real.sqrt (nsq x))⁻¹ • x

/-! ## Part 3. Polynomial functions on space -/

/-! ### Values of polynomials -/

theorem evalP_zero (x : R3) : evalP 0 x = 0 := by simp only [evalP, map_zero]
theorem evalP_one (x : R3) : evalP 1 x = 1 := by simp only [evalP, map_one]
theorem evalP_add (p q : Poly) (x : R3) : evalP (p + q) x = evalP p x + evalP q x := by
  simp only [evalP, map_add]
theorem evalP_sub (p q : Poly) (x : R3) : evalP (p - q) x = evalP p x - evalP q x := by
  simp only [evalP, map_sub]
theorem evalP_neg (p : Poly) (x : R3) : evalP (-p) x = -evalP p x := by
  simp only [evalP, map_neg]
theorem evalP_mul (p q : Poly) (x : R3) : evalP (p * q) x = evalP p x * evalP q x := by
  simp only [evalP, map_mul]
theorem evalP_pow (p : Poly) (n : ℕ) (x : R3) : evalP (p ^ n) x = evalP p x ^ n := by
  simp only [evalP, map_pow]
theorem evalP_C (a : ℂ) (x : R3) : evalP (C a) x = a := by simp only [evalP, eval_C]
theorem evalP_X (i : Fin 3) (x : R3) : evalP (X i) x = (x i : ℂ) := by simp only [evalP, eval_X]
theorem evalP_smul (a : ℂ) (p : Poly) (x : R3) : evalP (a • p) x = a * evalP p x := by
  simp only [evalP, smul_eval]
theorem evalP_sum {ι : Type*} (s : Finset ι) (f : ι → Poly) (x : R3) :
    evalP (∑ k ∈ s, f k) x = ∑ k ∈ s, evalP (f k) x := by
  simp only [evalP, map_sum]
theorem evalP_r2P (x : R3) : evalP r2P x = (nsq x : ℂ) := by
  simp only [r2P, nsq, evalP_add, evalP_pow, evalP_X]
  push_cast
  ring

/-! ### Scaling, vanishing, compactness -/

/-- A form of degree `n` scales by `c ^ n`. -/
theorem evalP_smul_of_isHomogeneous {n : ℕ} {p : Poly} (hp : p.IsHomogeneous n) (c : ℝ) (x : R3) :
    evalP p (c • x) = (c : ℂ) ^ n * evalP p x := by
  unfold evalP
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d 0 + d 1 + d 2 = n := by
    have h2 : d.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp hd)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h2
    exact h2
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow]
  rw [← hdeg, pow_add, pow_add]
  ring

/-- A polynomial that vanishes at every point of space other than the origin is zero. -/
theorem eq_zero_of_forall_evalP (p : Poly) (h : ∀ x : R3, 0 < nsq x → evalP p x = 0) : p = 0 := by
  refine funext_set (fun _ : Fin 3 => (fun t : ℝ => (t : ℂ)) '' Set.Ioi (0 : ℝ))
    (fun _ => (Set.Ioi_infinite (0 : ℝ)).image Complex.ofReal_injective.injOn) fun z hz => ?_
  choose t ht using fun i => hz i (Set.mem_univ i)
  have hz' : z = fun i => ((t i : ℝ) : ℂ) := funext fun i => (ht i).2.symm
  have h0 : 0 < t 0 := (ht 0).1
  have hpos : 0 < nsq t := by
    unfold nsq
    nlinarith [sq_nonneg (t 1), sq_nonneg (t 2), mul_pos h0 h0]
  rw [map_zero, hz']
  exact h t hpos

theorem continuous_nsq : Continuous nsq := by
  unfold nsq
  fun_prop

theorem sq_apply_le_nsq (x : R3) (i : Fin 3) : (x i) ^ 2 ≤ nsq x := by
  unfold nsq
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem isCompact_nsq_le (c : ℝ) : IsCompact {x : R3 | nsq x ≤ c} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_nsq continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : R3)) (r := |c| + 1)).subset fun x hx => ?_
  have hx' : nsq x ≤ c := hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  by_contra hlt
  have h1 : (|c| + 1) ^ 2 < |x i| ^ 2 := by nlinarith [abs_nonneg c, not_le.mp hlt]
  rw [sq_abs] at h1
  nlinarith [abs_nonneg c, le_abs_self c, sq_apply_le_nsq x i]

theorem isCompact_unitSphere : IsCompact {x : R3 | nsq x = 1} :=
  (isCompact_nsq_le 1).of_isClosed_subset (isClosed_eq continuous_nsq continuous_const)
    fun _ hx => le_of_eq hx

/-! ### The Stone-Weierstrass step -/

/-- The three coordinate functions as continuous functions on space. -/
def coordCM (i : Fin 3) : C(R3, ℝ) := ⟨fun x => x i, continuous_apply i⟩

/-- Real polynomials as continuous functions on space. -/
def polyCM : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] C(R3, ℝ) := aeval coordCM

theorem polyCM_apply (p : MvPolynomial (Fin 3) ℝ) (x : R3) : polyCM p x = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [polyCM]
  | add p q hp hq => simp only [map_add, ContinuousMap.add_apply, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, ContinuousMap.mul_apply, hp, eval_X]
    simp [polyCM, coordCM]

theorem separatesPoints_polyCM : (polyCM.range).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  refine ⟨coordCM i, ⟨coordCM i, ⟨X i, ?_⟩, rfl⟩, hi⟩
  simp [polyCM]

/-- Every continuous real function is uniformly approximated on the unit sphere by real
polynomials in `x, y, z`. -/
theorem exists_real_poly_near (g : R3 → ℝ) (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin 3) ℝ, ∀ x : R3, nsq x = 1 → |eval x p - g x| < ε := by
  obtain ⟨G, hG, hnear⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      separatesPoints_polyCM ⟨g, hg⟩ isCompact_unitSphere hε
  obtain ⟨p, rfl⟩ := hG
  refine ⟨p, fun x hx => ?_⟩
  have h := hnear x hx
  rw [Real.norm_eq_abs] at h
  rw [← polyCM_apply]
  exact h

/-- The value of a real polynomial, read as a complex one, at a point of space. -/
theorem evalP_map_ofReal (p : MvPolynomial (Fin 3) ℝ) (x : R3) :
    evalP (map (algebraMap ℝ ℂ) p) x = ((eval x p : ℝ) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalP]
  | add p q hp hq => simp only [map_add, evalP_add, hp, hq, Complex.ofReal_add]
  | mul_X p i hp => simp only [map_mul, evalP_mul, hp, map_X, evalP_X, eval_X, Complex.ofReal_mul]

/-- Stone-Weierstrass on the unit sphere: every continuous function is uniformly approximated on
the unit sphere by polynomials in `x, y, z`. -/
theorem exists_poly_near (f : R3 → ℂ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Poly, ∀ x : R3, nsq x = 1 → ‖evalP q x - f x‖ < ε := by
  obtain ⟨pr, hpr⟩ := exists_real_poly_near (fun x => (f x).re) (Complex.continuous_re.comp hf)
    (half_pos hε)
  obtain ⟨pi, hpi⟩ := exists_real_poly_near (fun x => (f x).im) (Complex.continuous_im.comp hf)
    (half_pos hε)
  refine ⟨map (algebraMap ℝ ℂ) pr + C Complex.I * map (algebraMap ℝ ℂ) pi, fun x hx => ?_⟩
  have hre : (evalP (map (algebraMap ℝ ℂ) pr + C Complex.I * map (algebraMap ℝ ℂ) pi) x - f x).re =
      eval x pr - (f x).re := by
    simp [evalP_add, evalP_mul, evalP_C, evalP_map_ofReal]
  have him : (evalP (map (algebraMap ℝ ℂ) pr + C Complex.I * map (algebraMap ℝ ℂ) pi) x - f x).im =
      eval x pi - (f x).im := by
    simp [evalP_add, evalP_mul, evalP_C, evalP_map_ofReal]
  calc ‖evalP (map (algebraMap ℝ ℂ) pr + C Complex.I * map (algebraMap ℝ ℂ) pi) x - f x‖
      ≤ |(evalP (map (algebraMap ℝ ℂ) pr + C Complex.I * map (algebraMap ℝ ℂ) pi) x - f x).re| +
        |(evalP (map (algebraMap ℝ ℂ) pr + C Complex.I * map (algebraMap ℝ ℂ) pi) x - f x).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ < ε / 2 + ε / 2 := by
        rw [hre, him]
        exact add_lt_add (hpr x hx) (hpi x hx)
    _ = ε := add_halves ε

/-! ### An explicit solid harmonic of every degree, and the commutators -/

/-- `(x + i y) ^ l`. -/
def topHarmonic (l : ℕ) : Poly := (X 0 + C Complex.I * X 1) ^ l

theorem pderiv_C_mul (i : Fin 3) (a : ℂ) (p : Poly) : pderiv i (C a * p) = C a * pderiv i p := by
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]

theorem topHarmonic_succ (n : ℕ) :
    topHarmonic (n + 1) = topHarmonic n * (X 0 + C Complex.I * X 1) := pow_succ _ n

theorem pderiv_zero_base : pderiv 0 (X 0 + C Complex.I * X 1 : Poly) = 1 := by
  simp [pderiv_X]

theorem pderiv_one_base : pderiv 1 (X 0 + C Complex.I * X 1 : Poly) = C Complex.I := by
  simp [pderiv_X]

theorem pderiv_two_base : pderiv 2 (X 0 + C Complex.I * X 1 : Poly) = 0 := by
  simp [pderiv_X]

theorem pderiv_one_topHarmonic (l : ℕ) :
    pderiv 1 (topHarmonic l) = C Complex.I * pderiv 0 (topHarmonic l) := by
  induction l with
  | zero => simp [topHarmonic]
  | succ n ih =>
    rw [topHarmonic_succ, Derivation.leibniz, Derivation.leibniz, ih, pderiv_one_base,
      pderiv_zero_base]
    simp only [smul_eq_mul]
    ring

theorem pderiv_two_topHarmonic (l : ℕ) : pderiv 2 (topHarmonic l) = 0 := by
  induction l with
  | zero => simp [topHarmonic]
  | succ n ih =>
    rw [topHarmonic_succ, Derivation.leibniz, ih, pderiv_two_base]
    simp

theorem base_mul_pderiv_zero_topHarmonic (l : ℕ) :
    (X 0 + C Complex.I * X 1) * pderiv 0 (topHarmonic l) = C (l : ℂ) * topHarmonic l := by
  induction l with
  | zero => simp [topHarmonic]
  | succ n ih =>
    rw [topHarmonic_succ, Derivation.leibniz, pderiv_zero_base]
    simp only [smul_eq_mul]
    have e : (X 0 + C Complex.I * X 1 : Poly) *
        (topHarmonic n * 1 + (X 0 + C Complex.I * X 1) * pderiv 0 (topHarmonic n)) =
        topHarmonic n * (X 0 + C Complex.I * X 1) +
          (X 0 + C Complex.I * X 1) * ((X 0 + C Complex.I * X 1) * pderiv 0 (topHarmonic n)) := by
      ring
    rw [e, ih]
    push_cast
    simp only [C_add, C_1]
    ring

theorem isSolidHarmonic_topHarmonic (l : ℕ) : IsSolidHarmonic l (topHarmonic l) := by
  refine ⟨?_, ?_⟩
  · have h1 : (X 0 + C Complex.I * X 1 : Poly).IsHomogeneous 1 :=
      (isHomogeneous_X ℂ (0 : Fin 3)).add ((isHomogeneous_X ℂ (1 : Fin 3)).C_mul Complex.I)
    have h2 := h1.pow l
    rwa [one_mul] at h2
  · have h1 := pderiv_one_topHarmonic l
    have e1 : pderiv 1 (pderiv 1 (topHarmonic l)) =
        C Complex.I * (C Complex.I * pderiv 0 (pderiv 0 (topHarmonic l))) := by
      rw [h1, pderiv_C_mul, pderiv_comm 1 0, h1, pderiv_C_mul]
    have e2 : pderiv 2 (pderiv 2 (topHarmonic l)) = 0 := by
      rw [pderiv_two_topHarmonic, map_zero]
    have hI : (C Complex.I : Poly) * C Complex.I = -1 := by
      rw [← C_mul, Complex.I_mul_I, C_neg, C_1]
    rw [lapP, e1, e2, add_zero]
    linear_combination (pderiv 0 (pderiv 0 (topHarmonic l))) * hI

/-- Its value at the point `(1, 0, 0)` of the unit sphere is `1`. -/
theorem evalP_topHarmonic (l : ℕ) : evalP (topHarmonic l) (unitVec 0) = 1 := by
  simp [topHarmonic, evalP_pow, evalP_add, evalP_mul, evalP_X, evalP_C, unitVec]

/-- `(r × ∇)_z (x + i y)^l = i l (x + i y)^l`, so `L_z = l` on it. -/
theorem rotP_two_topHarmonic (l : ℕ) :
    rotP 2 (topHarmonic l) = C (Complex.I * (l : ℂ)) * topHarmonic l := by
  have hI : (C Complex.I : Poly) * C Complex.I = -1 := by
    rw [← C_mul, Complex.I_mul_I, C_neg, C_1]
  rw [rotP_two, pderiv_one_topHarmonic, C_mul, mul_assoc, ← base_mul_pderiv_zero_topHarmonic]
  linear_combination (-(X 1 : Poly) * pderiv 0 (topHarmonic l)) * hI

/-- `[(r × ∇)_{i+1}, (r × ∇)_{i+2}] = -(r × ∇)_i` on polynomials, that is `[L_x, L_y] = i L_z` and
its cyclic versions for `L = -i r × ∇`. -/
theorem rotP_comm (i : Fin 3) (p : Poly) :
    rotP (i + 1) (rotP (i + 2) p) - rotP (i + 2) (rotP (i + 1) p) = -rotP i p := by
  have c10 := pderiv_comm 1 0 p
  have c20 := pderiv_comm 2 0 p
  have c21 := pderiv_comm 2 1 p
  fin_cases i
  · show rotP 1 (rotP 2 p) - rotP 2 (rotP 1 p) = -rotP 0 p
    simp only [rotP_zero, rotP_one, rotP_two, map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul,
      Pi.single_apply]
    simp only [c10, c20, c21]
    simp
    ring
  · show rotP 2 (rotP 0 p) - rotP 0 (rotP 2 p) = -rotP 1 p
    simp only [rotP_zero, rotP_one, rotP_two, map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul,
      Pi.single_apply]
    simp only [c10, c20, c21]
    simp
    ring
  · show rotP 0 (rotP 1 p) - rotP 1 (rotP 0 p) = -rotP 2 p
    simp only [rotP_zero, rotP_one, rotP_two, map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul,
      Pi.single_apply]
    simp only [c10, c20, c21]
    simp
    ring

/-! ### Conjugate polynomials -/

/-- Conjugating the coefficients conjugates the value at a (real) point of space. -/
theorem evalP_conjP (p : Poly) (x : R3) : evalP (conjP p) x = (starRingEnd ℂ) (evalP p x) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [conjP, evalP]
  | add p q hp hq =>
    have e : conjP (p + q) = conjP p + conjP q := map_add (map (starRingEnd ℂ)) p q
    rw [e, evalP_add, hp, hq, evalP_add, map_add]
  | mul_X p i hp =>
    have e : conjP (p * X i) = conjP p * X i := by simp [conjP]
    rw [e, evalP_mul, hp, evalP_mul, map_mul, evalP_X, Complex.conj_ofReal]

theorem isSolidHarmonic_conjP {l : ℕ} {h : Poly} (hh : IsSolidHarmonic l h) :
    IsSolidHarmonic l (conjP h) := by
  refine ⟨hh.1.map (starRingEnd ℂ), ?_⟩
  have e : lapP (conjP h) = conjP (lapP h) := by
    simp only [lapP, conjP, pderiv_map, map_add]
  rw [e, hh.2]
  simp [conjP]

/-! ### Calculus of polynomial functions -/

/-- The derivative of a polynomial function, as a continuous linear map. -/
def dEvalP (p : Poly) (x : R3) : R3 →L[ℝ] ℂ :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i : R3 →L[ℝ] ℝ).smulRight (evalP (pderiv i p) x)

theorem dEvalP_apply (p : Poly) (x v : R3) :
    dEvalP p x v = ∑ i : Fin 3, (v i : ℂ) * evalP (pderiv i p) x := by
  simp [dEvalP, ContinuousLinearMap.sum_apply]

theorem hasFDerivAt_evalP (p : Poly) (x : R3) : HasFDerivAt (evalP p) (dEvalP p x) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : evalP (C a) = fun _ => a := funext fun y => evalP_C a y
    have hd : dEvalP (C a) x = 0 := by
      ext v
      simp [dEvalP_apply, evalP_zero]
    rw [e, hd]
    exact hasFDerivAt_const a x
  | add p q hp hq =>
    have e : evalP (p + q) = evalP p + evalP q := funext fun y => evalP_add p q y
    have hd : dEvalP (p + q) x = dEvalP p x + dEvalP q x := by
      ext v
      simp [dEvalP_apply, evalP_add, mul_add, Finset.sum_add_distrib]
    rw [e, hd]
    exact hp.add hq
  | mul_X p i hp =>
    have e : evalP (p * X i) = evalP p * fun y : R3 => ((y i : ℝ) : ℂ) :=
      funext fun y => by rw [Pi.mul_apply, evalP_mul, evalP_X]
    have hc : HasFDerivAt (fun y : R3 => ((y i : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : R3 →L[ℝ] ℝ)) x :=
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : R3 →L[ℝ] ℝ)).hasFDerivAt
    have hd : dEvalP (p * X i) x =
        evalP p x • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : R3 →L[ℝ] ℝ)) +
          ((x i : ℝ) : ℂ) • dEvalP p x := by
      ext v
      simp only [dEvalP_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
        smul_eq_mul, Derivation.leibniz, pderiv_X, evalP_add, evalP_mul, evalP_X,
        Fin.sum_univ_three]
      fin_cases i <;> simp [evalP_zero, evalP_one] <;> ring
    rw [e, hd]
    exact hp.mul hc

/-- The derivative of a polynomial function in the direction `v`. -/
theorem fderiv_evalP (p : Poly) (x v : R3) :
    fderiv ℝ (evalP p) x v = ∑ i : Fin 3, (v i : ℂ) * evalP (pderiv i p) x := by
  rw [(hasFDerivAt_evalP p x).fderiv, dEvalP_apply]

theorem contDiff_evalP (p : Poly) {n : WithTop ℕ∞} : ContDiff ℝ n (evalP p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : evalP (C a) = fun _ => a := funext fun y => evalP_C a y
    rw [e]
    exact contDiff_const
  | add p q hp hq =>
    have e : evalP (p + q) = fun y => evalP p y + evalP q y := funext fun y => evalP_add p q y
    rw [e]
    exact hp.add hq
  | mul_X p i hp =>
    have e : evalP (p * X i) = fun y => evalP p y * ((y i : ℝ) : ℂ) :=
      funext fun y => by rw [evalP_mul, evalP_X]
    rw [e]
    exact hp.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))

theorem rotD_evalP (i : Fin 3) (p : Poly) : rotD i (evalP p) = evalP (rotP i p) := by
  funext x
  fin_cases i
  · show rotD 0 (evalP p) x = evalP (rotP 0 p) x
    rw [rotD, fderiv_evalP, Fin.sum_univ_three, rotP_zero, evalP_sub, evalP_mul, evalP_mul,
      evalP_X, evalP_X]
    simp [rotVec, unitVec]
    ring
  · show rotD 1 (evalP p) x = evalP (rotP 1 p) x
    rw [rotD, fderiv_evalP, Fin.sum_univ_three, rotP_one, evalP_sub, evalP_mul, evalP_mul,
      evalP_X, evalP_X]
    simp [rotVec, unitVec]
    ring
  · show rotD 2 (evalP p) x = evalP (rotP 2 p) x
    rw [rotD, fderiv_evalP, Fin.sum_univ_three, rotP_two, evalP_sub, evalP_mul, evalP_mul,
      evalP_X, evalP_X]
    simp [rotVec, unitVec]
    ring

theorem rotP_C_mul (i : Fin 3) (a : ℂ) (q : Poly) : rotP i (C a * q) = C a * rotP i q := by
  simp only [rotP, pderiv_C_mul]
  ring

theorem angMom_evalP (i : Fin 3) (q : Poly) :
    angMom i (evalP q) = evalP (C (-Complex.I) * rotP i q) := by
  funext x
  rw [angMom, rotD_evalP, evalP_mul, evalP_C]
  ring

theorem Lsq_evalP (p : Poly) : Lsq (evalP p) = evalP (LsqP p) := by
  funext x
  rw [Lsq, angMom_evalP 0 p, angMom_evalP 1 p, angMom_evalP 2 p, angMom_evalP, angMom_evalP,
    angMom_evalP, rotP_C_mul, rotP_C_mul, rotP_C_mul, LsqP]
  simp only [evalP_mul, evalP_C, evalP_neg, evalP_add]
  linear_combination (evalP (rotP 0 (rotP 0 p)) x + evalP (rotP 1 (rotP 1 p)) x +
    evalP (rotP 2 (rotP 2 p)) x) * Complex.I_mul_I

/-- A solid harmonic of degree `l` is an eigenfunction of `L²` with eigenvalue `l (l + 1)`, at
every point of space. -/
theorem Lsq_evalP_of_isSolidHarmonic {l : ℕ} {h : Poly} (hh : IsSolidHarmonic l h) (x : R3) :
    Lsq (evalP h) x = ((l : ℂ) * ((l : ℂ) + 1)) * evalP h x := by
  rw [Lsq_evalP, LsqP_of_isSolidHarmonic hh, evalP_mul, evalP_C]

/-- The analytic Laplacian `∂x² + ∂y² + ∂z²` of a function on space. -/
def lapF (f : R3 → ℂ) (x : R3) : ℂ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ f y (unitVec i)) x (unitVec i)

theorem fderiv_evalP_unitVec (i : Fin 3) (q : Poly) (y : R3) :
    fderiv ℝ (evalP q) y (unitVec i) = evalP (pderiv i q) y := by
  rw [fderiv_evalP, Fin.sum_univ_three]
  fin_cases i <;> simp [unitVec]

/-- The polynomial Laplacian is the analytic Laplacian of the polynomial function. -/
theorem lapF_evalP (p : Poly) : lapF (evalP p) = evalP (lapP p) := by
  funext x
  simp only [lapF, fderiv_evalP_unitVec, Fin.sum_univ_three, lapP, evalP_add]

/-! ## Part 4. Rotations, the direction map, and what `L²` sees -/

/-! ### The squared distance -/

theorem nsq_nonneg (x : R3) : 0 ≤ nsq x := by
  unfold nsq
  positivity

theorem eq_zero_of_nsq_eq_zero {x : R3} (h : nsq x = 0) : x = 0 := by
  unfold nsq at h
  have h0 : x 0 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : x 1 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : x 2 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  funext j
  fin_cases j
  · exact (pow_eq_zero_iff two_ne_zero).mp h0
  · exact (pow_eq_zero_iff two_ne_zero).mp h1
  · exact (pow_eq_zero_iff two_ne_zero).mp h2

theorem nsq_pos_iff {x : R3} : 0 < nsq x ↔ x ≠ 0 := by
  constructor
  · intro h hx
    rw [hx] at h
    simp [nsq] at h
  · intro hx
    exact lt_of_le_of_ne (nsq_nonneg x) fun h => hx (eq_zero_of_nsq_eq_zero h.symm)

theorem nsq_smul (c : ℝ) (x : R3) : nsq (c • x) = c ^ 2 * nsq x := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul]
  ring

theorem contDiff_nsq {n : WithTop ℕ∞} : ContDiff ℝ n nsq := by
  unfold nsq
  fun_prop

/-! ### The rotation fields -/

theorem rotVec_apply (i : Fin 3) (x : R3) :
    rotVec i x = x (i + 1) • unitVec (i + 2) - x (i + 2) • unitVec (i + 1) := rfl

/-- The rotation derivative in coordinates: `x_{i+1} ∂_{i+2} f - x_{i+2} ∂_{i+1} f`. -/
theorem rotD_eq (i : Fin 3) (f : R3 → ℂ) (x : R3) :
    rotD i f x = x (i + 1) • fderiv ℝ f x (unitVec (i + 2)) -
      x (i + 2) • fderiv ℝ f x (unitVec (i + 1)) := by
  unfold rotD
  rw [rotVec_apply, map_sub, map_smul, map_smul]

/-- At the origin every rotation derivative vanishes. -/
theorem rotD_of_nsq_eq_zero (i : Fin 3) (f : R3 → ℂ) {x : R3} (hx : nsq x = 0) : rotD i f x = 0 := by
  unfold rotD
  rw [eq_zero_of_nsq_eq_zero hx, map_zero, map_zero]

/-- The derivative of the squared distance. -/
theorem hasFDerivAt_nsq (x : R3) :
    HasFDerivAt nsq
      ((2 * x 0) • (ContinuousLinearMap.proj 0 : R3 →L[ℝ] ℝ) +
        (2 * x 1) • (ContinuousLinearMap.proj 1 : R3 →L[ℝ] ℝ) +
        (2 * x 2) • (ContinuousLinearMap.proj 2 : R3 →L[ℝ] ℝ)) x := by
  have h : ∀ j : Fin 3, HasFDerivAt (fun y : R3 => y j ^ 2)
      ((2 * x j) • (ContinuousLinearMap.proj j : R3 →L[ℝ] ℝ)) x := by
    intro j
    simpa using (hasFDerivAt_apply (𝕜 := ℝ) j x).pow 2
  exact ((h 0).add (h 1)).add (h 2)

/-- The derivative of the squared distance, in coordinates. -/
theorem fderiv_nsq_apply (x v : R3) :
    fderiv ℝ nsq x v = 2 * x 0 * v 0 + 2 * x 1 * v 1 + 2 * x 2 * v 2 := by
  rw [(hasFDerivAt_nsq x).fderiv]
  rfl

/-- The rotation fields are tangent to the spheres about the origin. -/
theorem fderiv_nsq_rotVec (i : Fin 3) (x : R3) : fderiv ℝ nsq x (rotVec i x) = 0 := by
  rw [fderiv_nsq_apply, rotVec_apply]
  fin_cases i <;> simp [unitVec] <;> ring

/-- A function of the squared distance alone has zero derivative along every rotation field. -/
theorem fderiv_comp_nsq_rotVec (φ : ℝ → ℝ) (i : Fin 3) (x : R3)
    (hφ : DifferentiableAt ℝ φ (nsq x)) :
    fderiv ℝ (fun y => φ (nsq y)) x (rotVec i x) = 0 := by
  have h : fderiv ℝ (fun y => φ (nsq y)) x = (fderiv ℝ φ (nsq x)).comp (fderiv ℝ nsq x) :=
    fderiv_comp x hφ (hasFDerivAt_nsq x).differentiableAt
  rw [h, ContinuousLinearMap.comp_apply, fderiv_nsq_rotVec, map_zero]

/-- A function of the distance alone passes through every rotation derivative. -/
theorem rotD_radial_smul (φ : ℝ → ℝ) (u : R3 → ℂ) (i : Fin 3) (x : R3)
    (hφ : DifferentiableAt ℝ φ (nsq x)) (hu : DifferentiableAt ℝ u x) :
    rotD i (fun y => φ (nsq y) • u y) x = φ (nsq x) • rotD i u x := by
  have hc : DifferentiableAt ℝ (fun y => φ (nsq y)) x :=
    hφ.comp x (hasFDerivAt_nsq x).differentiableAt
  have h : fderiv ℝ (fun y => φ (nsq y) • u y) x =
      φ (nsq x) • fderiv ℝ u x + (fderiv ℝ (fun y => φ (nsq y)) x).smulRight (u x) :=
    (hc.hasFDerivAt.smul hu.hasFDerivAt).fderiv
  unfold rotD
  rw [h, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, fderiv_comp_nsq_rotVec φ i x hφ, zero_smul, add_zero]

/-- A constant factor passes through every rotation derivative (no differentiability needed). -/
theorem rotD_const_mul (c : ℂ) (i : Fin 3) (g : R3 → ℂ) (x : R3) :
    rotD i (fun y => c * g y) x = c * rotD i g x := by
  unfold rotD
  by_cases hg : DifferentiableAt ℝ g x
  · rw [fderiv_const_mul hg c, ContinuousLinearMap.smul_apply, smul_eq_mul]
  · by_cases hc : c = 0
    · subst hc
      simp
    · have hcg : ¬DifferentiableAt ℝ (fun y => c * g y) x := by
        intro h
        apply hg
        have h2 := h.const_mul c⁻¹
        have e : (fun y => c⁻¹ * (c * g y)) = g := by
          funext y
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        rw [e] at h2
        exact h2
      rw [fderiv_zero_of_not_differentiableAt hcg, fderiv_zero_of_not_differentiableAt hg]
      simp

/-- The angular momentum is a constant multiple of the rotation derivative. -/
theorem angMom_eq (i : Fin 3) (f : R3 → ℂ) :
    angMom i f = fun y => -Complex.I * rotD i f y := by
  funext y
  rw [angMom, neg_mul]

/-- Applying one angular momentum component twice. -/
theorem angMom_angMom (i : Fin 3) (f : R3 → ℂ) (x : R3) :
    angMom i (angMom i f) x = -rotD i (rotD i f) x := by
  rw [angMom_eq i f, angMom, rotD_const_mul]
  linear_combination rotD i (rotD i f) x * Complex.I_mul_I

/-- `L² = -((r × ∇)_x² + (r × ∇)_y² + (r × ∇)_z²)`. -/
theorem Lsq_apply (f : R3 → ℂ) (x : R3) :
    Lsq f x = -(rotD 0 (rotD 0 f) x + rotD 1 (rotD 1 f) x + rotD 2 (rotD 2 f) x) := by
  rw [Lsq, angMom_angMom, angMom_angMom, angMom_angMom]
  ring

theorem contDiffAt_rotD (i : Fin 3) {f : R3 → ℂ} {x : R3} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (rotD i f) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  exact h1.clm_apply (rotVec i).contDiff.contDiffAt

theorem continuousAt_rotD (i : Fin 3) {f : R3 → ℂ} {x : R3} (hf : ContDiffAt ℝ 1 f x) :
    ContinuousAt (rotD i f) x := by
  have h1 : ContDiffAt ℝ 0 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 0 (rotD i f) x := h1.clm_apply (rotVec i).contDiff.contDiffAt
  exact h2.continuousAt

/-! ### The direction map `x ↦ x / |x|` -/

theorem nsq_dir {x : R3} (hx : 0 < nsq x) : nsq (dir x) = 1 := by
  unfold dir
  rw [nsq_smul, inv_pow, Real.sq_sqrt hx.le]
  exact inv_mul_cancel₀ hx.ne'

theorem dir_of_nsq_eq_one {x : R3} (hx : nsq x = 1) : dir x = x := by
  unfold dir
  rw [hx, Real.sqrt_one, inv_one, one_smul]

theorem dir_dir {x : R3} (hx : 0 < nsq x) : dir (dir x) = dir x :=
  dir_of_nsq_eq_one (nsq_dir hx)

theorem sqrt_nsq_smul_dir {x : R3} (hx : 0 < nsq x) : Real.sqrt (nsq x) • dir x = x := by
  unfold dir
  rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hx).ne', one_smul]

/-- The reciprocal square root is smooth away from zero. -/
theorem contDiffAt_inv_sqrt {t : ℝ} (ht : 0 < t) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun s : ℝ => (Real.sqrt s)⁻¹) t :=
  (Real.contDiffAt_sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne'

theorem contDiffAt_dir {x : R3} (hx : 0 < nsq x) {n : WithTop ℕ∞} : ContDiffAt ℝ n dir x := by
  have h : ContDiffAt ℝ n (fun y : R3 => (Real.sqrt (nsq y))⁻¹) x :=
    (contDiffAt_inv_sqrt hx).comp x contDiff_nsq.contDiffAt
  exact h.smul contDiffAt_id

/-- The direction map commutes with the rotations. -/
theorem fderiv_dir_rotVec (i : Fin 3) {x : R3} (hx : 0 < nsq x) :
    fderiv ℝ dir x (rotVec i x) = rotVec i (dir x) := by
  have hψ : DifferentiableAt ℝ (fun s : ℝ => (Real.sqrt s)⁻¹) (nsq x) :=
    (contDiffAt_inv_sqrt hx (n := 1)).differentiableAt one_ne_zero
  have hs : DifferentiableAt ℝ (fun y : R3 => (Real.sqrt (nsq y))⁻¹) x :=
    hψ.comp x (hasFDerivAt_nsq x).differentiableAt
  have h : fderiv ℝ dir x = (Real.sqrt (nsq x))⁻¹ • ContinuousLinearMap.id ℝ R3 +
      (fderiv ℝ (fun y : R3 => (Real.sqrt (nsq y))⁻¹) x).smulRight x :=
    (hs.hasFDerivAt.smul (hasFDerivAt_id x)).fderiv
  rw [h, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    fderiv_comp_nsq_rotVec (fun s : ℝ => (Real.sqrt s)⁻¹) i x hψ, zero_smul, add_zero]
  exact (map_smul (rotVec i) (Real.sqrt (nsq x))⁻¹ x).symm

/-- The chain rule for a rotation derivative through a map that commutes with the rotation field. -/
theorem rotD_comp_of_commute (i : Fin 3) (f : R3 → ℂ) (ψ : R3 → R3) (x : R3)
    (hψ : DifferentiableAt ℝ ψ x) (hf : DifferentiableAt ℝ f (ψ x))
    (hc : fderiv ℝ ψ x (rotVec i x) = rotVec i (ψ x)) :
    rotD i (fun y => f (ψ y)) x = rotD i f (ψ x) := by
  have h : fderiv ℝ (fun y => f (ψ y)) x = (fderiv ℝ f (ψ x)).comp (fderiv ℝ ψ x) :=
    fderiv_comp x hf hψ
  unfold rotD
  rw [h, ContinuousLinearMap.comp_apply, hc]

theorem rotD_comp_dir (i : Fin 3) (f : R3 → ℂ) {x : R3} (hx : 0 < nsq x)
    (hf : DifferentiableAt ℝ f (dir x)) :
    rotD i (fun y => f (dir y)) x = rotD i f (dir x) :=
  rotD_comp_of_commute i f dir x ((contDiffAt_dir hx (n := 1)).differentiableAt one_ne_zero) hf
    (fderiv_dir_rotVec i hx)

/-- A rotation derivative only sees the function near the point. -/
theorem rotD_congr (i : Fin 3) {f g : R3 → ℂ} {x : R3} (h : f =ᶠ[nhds x] g) :
    rotD i f x = rotD i g x := by
  unfold rotD
  rw [h.fderiv_eq (𝕜 := ℝ)]

/-- Functions that agree near a point have rotation derivatives that agree near that point. -/
theorem rotD_eventuallyEq (i : Fin 3) {f g : R3 → ℂ} {x : R3} (h : f =ᶠ[nhds x] g) :
    rotD i f =ᶠ[nhds x] rotD i g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  unfold rotD
  rw [hy]

/-- `L²` at a point only sees the function near the point. -/
theorem Lsq_congr_of_eventuallyEq {f g : R3 → ℂ} {x : R3} (h : f =ᶠ[nhds x] g) :
    Lsq f x = Lsq g x := by
  rw [Lsq_apply, Lsq_apply, rotD_congr 0 (rotD_eventuallyEq 0 h),
    rotD_congr 1 (rotD_eventuallyEq 1 h), rotD_congr 2 (rotD_eventuallyEq 2 h)]

/-- `L²` commutes with every map that commutes with the three rotation fields near the point. -/
theorem Lsq_comp_of_commute (f : R3 → ℂ) (ψ : R3 → R3) (x : R3)
    (hψ : ∀ᶠ y in nhds x, DifferentiableAt ℝ ψ y ∧
      ∀ i : Fin 3, fderiv ℝ ψ y (rotVec i y) = rotVec i (ψ y))
    (hf : ContDiffAt ℝ 2 f (ψ x)) : Lsq (fun y => f (ψ y)) x = Lsq f (ψ x) := by
  have hx := hψ.self_of_nhds
  have hfe : ∀ᶠ y in nhds x, DifferentiableAt ℝ f (ψ y) :=
    Filter.Tendsto.eventually hx.1.continuousAt
      ((hf.eventually (by simp)).mono fun z hz => hz.differentiableAt two_ne_zero)
  have key : ∀ i : Fin 3, rotD i (rotD i (fun y => f (ψ y))) x = rotD i (rotD i f) (ψ x) := by
    intro i
    have he : rotD i (fun y => f (ψ y)) =ᶠ[nhds x] fun y => rotD i f (ψ y) := by
      filter_upwards [hψ, hfe] with y hy hfy
      exact rotD_comp_of_commute i f ψ y hy.1 hfy (hy.2 i)
    rw [rotD_congr i he]
    exact rotD_comp_of_commute i (rotD i f) ψ x hx.1
      ((contDiffAt_rotD i hf).differentiableAt one_ne_zero) (hx.2 i)
  rw [Lsq_apply, Lsq_apply, key 0, key 1, key 2]

/-- Near a point other than the origin the squared distance stays positive. -/
theorem eventually_nsq_pos {x : R3} (hx : 0 < nsq x) : ∀ᶠ y in nhds x, 0 < nsq y :=
  continuousAt_const.eventually_lt (contDiff_nsq (n := 0)).continuous.continuousAt hx

/-- `L²` commutes with the direction map: it only sees the values of a function on one sphere. -/
theorem Lsq_comp_dir (f : R3 → ℂ) {x : R3} (hx : 0 < nsq x) (hf : ContDiffAt ℝ 2 f (dir x)) :
    Lsq (fun y => f (dir y)) x = Lsq f (dir x) := by
  refine Lsq_comp_of_commute f dir x ?_ hf
  filter_upwards [eventually_nsq_pos hx] with y hy
  exact ⟨(contDiffAt_dir hy (n := 1)).differentiableAt one_ne_zero, fun i => fderiv_dir_rotVec i hy⟩

/-- `L²` commutes with dilations. -/
theorem Lsq_comp_smul (c : ℝ) (f : R3 → ℂ) (x : R3) (hf : ContDiffAt ℝ 2 f (c • x)) :
    Lsq (fun y => f (c • y)) x = Lsq f (c • x) := by
  refine Lsq_comp_of_commute f (fun y => c • y) x (Filter.Eventually.of_forall fun y => ?_) hf
  have h : HasFDerivAt (fun z : R3 => c • z) (c • ContinuousLinearMap.id ℝ R3) y :=
    (hasFDerivAt_id y).const_smul c
  refine ⟨h.differentiableAt, fun i => ?_⟩
  rw [h.fderiv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_smul]

/-- `L²` at a point of the unit sphere depends only on the values on the unit sphere. -/
theorem Lsq_congr_of_eqOn_sphere {f g : R3 → ℂ} (hfg : ∀ y, nsq y = 1 → f y = g y) {x : R3}
    (hx : nsq x = 1) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) : Lsq f x = Lsq g x := by
  have hpos : 0 < nsq x := by
    rw [hx]
    exact one_pos
  have hd : dir x = x := dir_of_nsq_eq_one hx
  have h1 : Lsq (fun y => f (dir y)) x = Lsq f (dir x) := by
    refine Lsq_comp_dir f hpos ?_
    rw [hd]
    exact hf
  have h2 : Lsq (fun y => g (dir y)) x = Lsq g (dir x) := by
    refine Lsq_comp_dir g hpos ?_
    rw [hd]
    exact hg
  have h3 : (fun y => f (dir y)) =ᶠ[nhds x] fun y => g (dir y) := by
    filter_upwards [eventually_nsq_pos hpos] with y hy
    exact hfg (dir y) (nsq_dir hy)
  rw [hd] at h1 h2
  rw [← h1, ← h2]
  exact Lsq_congr_of_eventuallyEq h3

/-! ### `(r × ∇)_i` is the generator of the rotations about the axis `i` -/

/-- The rotation by the angle `θ` about the axis `i` (Rodrigues' formula). -/
def rotation (i : Fin 3) (θ : ℝ) (x : R3) : R3 :=
  Real.cos θ • x + Real.sin θ • rotVec i x + ((1 - Real.cos θ) * x i) • unitVec i

theorem rotation_zero (i : Fin 3) (x : R3) : rotation i 0 x = x := by
  simp [rotation]

/-- A rotation keeps the distance from the origin. -/
theorem nsq_rotation (i : Fin 3) (θ : ℝ) (x : R3) : nsq (rotation i θ x) = nsq x := by
  have h := Real.sin_sq_add_cos_sq θ
  fin_cases i
  · simp [rotation, nsq, rotVec_apply, unitVec]
    linear_combination (x 1 ^ 2 + x 2 ^ 2) * h
  · simp [rotation, nsq, rotVec_apply, unitVec]
    linear_combination (x 0 ^ 2 + x 2 ^ 2) * h
  · simp [rotation, nsq, rotVec_apply, unitVec]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * h

/-- The rotation of a point about the axis `i` starts with the velocity `rotVec i x`. -/
theorem hasDerivAt_rotation (i : Fin 3) (x : R3) :
    HasDerivAt (fun θ : ℝ => rotation i θ x) (rotVec i x) 0 := by
  have h1 : HasDerivAt (fun θ : ℝ => Real.cos θ • x) ((-Real.sin 0) • x) 0 :=
    (Real.hasDerivAt_cos 0).smul_const x
  have h2 : HasDerivAt (fun θ : ℝ => Real.sin θ • rotVec i x) (Real.cos 0 • rotVec i x) 0 :=
    (Real.hasDerivAt_sin 0).smul_const (rotVec i x)
  have h3 : HasDerivAt (fun θ : ℝ => ((1 - Real.cos θ) * x i) • unitVec i)
      (((0 - -Real.sin 0) * x i) • unitVec i) 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (Real.hasDerivAt_cos 0)).mul_const (x i)).smul_const
      (unitVec i)
  have h := (h1.add h2).add h3
  have e : (-Real.sin 0) • x + Real.cos 0 • rotVec i x + ((0 - -Real.sin 0) * x i) • unitVec i =
      rotVec i x := by
    simp
  rw [e] at h
  exact h

/-- `(r × ∇)_i f (x)` is the rate of change of `f` along the rotation of `x` about the axis `i`. -/
theorem hasDerivAt_comp_rotation (i : Fin 3) (f : R3 → ℂ) (x : R3) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun θ : ℝ => f (rotation i θ x)) (rotD i f x) 0 := by
  have hf' : HasFDerivAt f (fderiv ℝ f x) (rotation i 0 x) := by
    rw [rotation_zero]
    exact hf.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (f := fun θ : ℝ => rotation i θ x) 0 hf'
    (hasDerivAt_rotation i x)

/-- The derivative of a rotation derivative, by the product rule. -/
theorem fderiv_rotD_apply (j : Fin 3) {f : R3 → ℂ} {x : R3} (hf : ContDiffAt ℝ 2 f x) (v : R3) :
    fderiv ℝ (rotD j f) x v =
      fderiv ℝ f x (rotVec j v) + fderiv ℝ (fderiv ℝ f) x v (rotVec j x) := by
  have h1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h : fderiv ℝ (rotD j f) x =
      (fderiv ℝ f x).comp (rotVec j) + (fderiv ℝ (fderiv ℝ f) x).flip (rotVec j x) :=
    (h1.clm_apply (rotVec j).hasFDerivAt).fderiv
  rw [h]
  rfl

/-- The rotation fields satisfy the commutation relations of the rotation group. -/
theorem rotVec_comm (i : Fin 3) (x : R3) :
    rotVec (i + 2) (rotVec (i + 1) x) - rotVec (i + 1) (rotVec (i + 2) x) = -rotVec i x := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [rotVec_apply, unitVec]

/-- `[L_x, L_y] = i L_z` and its cyclic versions, on twice continuously differentiable functions,
written for `(r × ∇)`. -/
theorem rotD_comm (i : Fin 3) {f : R3 → ℂ} {x : R3} (hf : ContDiffAt ℝ 2 f x) :
    rotD (i + 1) (rotD (i + 2) f) x - rotD (i + 2) (rotD (i + 1) f) x = -rotD i f x := by
  have hs := (hf.isSymmSndFDerivAt (by simp)).eq (rotVec (i + 1) x) (rotVec (i + 2) x)
  have e1 : rotD (i + 1) (rotD (i + 2) f) x = fderiv ℝ f x (rotVec (i + 2) (rotVec (i + 1) x)) +
      fderiv ℝ (fderiv ℝ f) x (rotVec (i + 1) x) (rotVec (i + 2) x) :=
    fderiv_rotD_apply (i + 2) hf (rotVec (i + 1) x)
  have e2 : rotD (i + 2) (rotD (i + 1) f) x = fderiv ℝ f x (rotVec (i + 1) (rotVec (i + 2) x)) +
      fderiv ℝ (fderiv ℝ f) x (rotVec (i + 2) x) (rotVec (i + 1) x) :=
    fderiv_rotD_apply (i + 1) hf (rotVec (i + 2) x)
  have e3 : fderiv ℝ f x (rotVec (i + 2) (rotVec (i + 1) x)) -
      fderiv ℝ f x (rotVec (i + 1) (rotVec (i + 2) x)) = -rotD i f x := by
    rw [← map_sub, rotVec_comm, map_neg]
    rfl
  rw [e1, e2, hs]
  linear_combination e3

/-! ## Part 5. The shell extension of a function on the unit sphere -/

/-- A smooth bump on the line: `1` on `[3/4, 5/4]` and `0` outside `(1/2, 3/2)`. -/
def bump : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The cutoff: a smooth function of the distance alone, `1` on the unit sphere and `0` outside
the shell `1/2 < x² + y² + z² < 3/2`. -/
def cut (x : R3) : ℝ := bump (nsq x)

/-- The shell extension of `b`: the value of `b` at the direction of `x`, times the cutoff. It
uses only the values of `b` on the unit sphere. -/
def shell (b : R3 → ℂ) (x : R3) : ℂ := cut x • b (dir x)

theorem cut_of_nsq_eq_one {x : R3} (hx : nsq x = 1) : cut x = 1 := by
  refine bump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, hx, dist_self]
  exact (bump.rIn_pos).le

theorem cut_eq_zero_of_le {x : R3} (hx : nsq x ≤ 1 / 2) : cut x = 0 := by
  refine bump.zero_of_le_dist ?_
  have h : bump.rOut = 1 / 2 := rfl
  rw [Real.dist_eq, h, abs_of_nonpos (by linarith)]
  linarith

theorem cut_eq_zero_of_ge {x : R3} (hx : 3 / 2 ≤ nsq x) : cut x = 0 := by
  refine bump.zero_of_le_dist ?_
  have h : bump.rOut = 1 / 2 := rfl
  rw [Real.dist_eq, h, abs_of_nonneg (by linarith)]
  linarith

theorem cut_nonneg (x : R3) : 0 ≤ cut x := bump.nonneg

theorem cut_le_one (x : R3) : cut x ≤ 1 := bump.le_one

theorem contDiff_bump_two : ContDiff ℝ 2 (bump : ℝ → ℝ) := mod_cast bump.contDiff (n := 2)

theorem contDiff_cut : ContDiff ℝ 2 cut := contDiff_bump_two.comp contDiff_nsq

theorem nsq_pos_of_cut_ne_zero {x : R3} (hx : cut x ≠ 0) : 0 < nsq x := by
  by_contra h
  exact hx (cut_eq_zero_of_le (by linarith))

/-- On the unit sphere the shell extension is the function itself. -/
theorem shell_of_nsq_eq_one (b : R3 → ℂ) {x : R3} (hx : nsq x = 1) : shell b x = b x := by
  rw [shell, cut_of_nsq_eq_one hx, dir_of_nsq_eq_one hx, one_smul]

theorem shell_eq_zero_of_le (b : R3 → ℂ) {x : R3} (hx : nsq x ≤ 1 / 2) : shell b x = 0 := by
  rw [shell, cut_eq_zero_of_le hx, zero_smul]

/-- Functions that agree on the unit sphere have the same shell extension. -/
theorem shell_congr {a b : R3 → ℂ} (h : ∀ y, nsq y = 1 → a y = b y) (x : R3) :
    shell a x = shell b x := by
  by_cases hx : cut x = 0
  · rw [shell, shell, hx, zero_smul, zero_smul]
  · rw [shell, shell, h (dir x) (nsq_dir (nsq_pos_of_cut_ne_zero hx))]

theorem shell_add (a b : R3 → ℂ) (x : R3) :
    shell (fun y => a y + b y) x = shell a x + shell b x := by
  simp only [shell, smul_add]

theorem shell_sub (a b : R3 → ℂ) (x : R3) :
    shell (fun y => a y - b y) x = shell a x - shell b x := by
  simp only [shell, smul_sub]

theorem shell_const_mul (c : ℂ) (a : R3 → ℂ) (x : R3) :
    shell (fun y => c * a y) x = c * shell a x := by
  simp only [shell, Complex.real_smul]
  ring

theorem hasCompactSupport_shell (b : R3 → ℂ) : HasCompactSupport (shell b) := by
  refine HasCompactSupport.intro (isCompact_nsq_le (3 / 2)) fun x hx => ?_
  have h : 3 / 2 ≤ nsq x := le_of_lt (not_le.mp hx)
  rw [shell, cut_eq_zero_of_ge h, zero_smul]

theorem shell_eventuallyEq_zero (b : R3 → ℂ) {x : R3} (hx : nsq x < 1 / 2) :
    shell b =ᶠ[nhds x] fun _ => 0 := by
  have hopen : IsOpen {y : R3 | nsq y < 1 / 2} := isOpen_lt continuous_nsq continuous_const
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact shell_eq_zero_of_le b (le_of_lt hy)

/-- The shell extension is as smooth on all of space as the function is near the unit sphere. -/
theorem contDiff_shell {n : WithTop ℕ∞} (hn : n ≤ 2) {b : R3 → ℂ}
    (hb : ∀ y, nsq y = 1 → ContDiffAt ℝ n b y) : ContDiff ℝ n (shell b) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : nsq x < 1 / 2
  · exact contDiffAt_const.congr_of_eventuallyEq (shell_eventuallyEq_zero b hx)
  · have hpos : 0 < nsq x := by linarith
    have h1 : ContDiffAt ℝ n cut x := (contDiff_cut.of_le hn).contDiffAt
    have h2 : ContDiffAt ℝ n (fun y => b (dir y)) x :=
      (hb (dir x) (nsq_dir hpos)).comp x (contDiffAt_dir hpos)
    exact h1.smul h2

theorem continuous_shell {b : R3 → ℂ} (hb : ∀ y, nsq y = 1 → ContinuousAt b y) :
    Continuous (shell b) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : nsq x < 1 / 2
  · exact continuousAt_const.congr (shell_eventuallyEq_zero b hx).symm
  · have hpos : 0 < nsq x := by linarith
    have h1 : ContinuousAt cut x := contDiff_cut.continuous.continuousAt
    have h2 : ContinuousAt (fun y => b (dir y)) x :=
      ContinuousAt.comp (hb (dir x) (nsq_dir hpos)) (contDiffAt_dir (n := 0) hpos).continuousAt
    exact h1.smul h2

/-- The rotation derivatives commute with the shell extension. -/
theorem rotD_shell (i : Fin 3) {b : R3 → ℂ} (hb : ∀ y, nsq y = 1 → DifferentiableAt ℝ b y)
    (x : R3) : rotD i (shell b) x = shell (rotD i b) x := by
  by_cases hx : nsq x < 1 / 2
  · rw [rotD, (shell_eventuallyEq_zero b hx).fderiv_eq, shell_eq_zero_of_le _ (le_of_lt hx)]
    simp
  · have hpos : 0 < nsq x := by linarith
    have hd : DifferentiableAt ℝ (fun y => b (dir y)) x :=
      (hb (dir x) (nsq_dir hpos)).comp x ((contDiffAt_dir (n := 1) hpos).differentiableAt one_ne_zero)
    have h := rotD_radial_smul (bump : ℝ → ℝ) (fun y => b (dir y)) i x
      (contDiff_bump_two.differentiable two_ne_zero).differentiableAt hd
    rw [rotD_comp_dir i b hpos (hb (dir x) (nsq_dir hpos))] at h
    exact h

/-! ## Part 6. Integration by parts along the rotations -/

theorem integrable_mul_of_left {u w : R3 → ℂ} (hu : Continuous u) (hw : Continuous w)
    (hc : HasCompactSupport u) : Integrable fun x => u x * w x :=
  (hu.mul hw).integrable_of_hasCompactSupport (hc.mul_right (f' := w))

theorem integrable_mul_of_right {u w : R3 → ℂ} (hu : Continuous u) (hw : Continuous w)
    (hc : HasCompactSupport w) : Integrable fun x => u x * w x :=
  (hu.mul hw).integrable_of_hasCompactSupport (hc.mul_left (f := u))

theorem fderiv_coord_mul (k : Fin 3) {G : R3 → ℂ} {x : R3} (hG : DifferentiableAt ℝ G x) (v : R3) :
    fderiv ℝ (fun y => (y k : ℂ) * G y) x v = (x k : ℂ) * fderiv ℝ G x v + (v k : ℂ) * G x := by
  have hc : HasFDerivAt (fun y : R3 => ((y k : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj k : R3 →L[ℝ] ℝ)) x :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj k : R3 →L[ℝ] ℝ)).hasFDerivAt
  rw [fderiv_fun_mul hc.differentiableAt hG, hc.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  ring

theorem succ_two_ne_succ_one (i : Fin 3) : i + 2 ≠ i + 1 := by
  fin_cases i <;> simp

/-- Integration by parts along the coordinate `j`, with the coordinate `k ≠ j` as a weight. -/
theorem integral_mul_coord_fderiv (j k : Fin 3) (hjk : j ≠ k) {F G : R3 → ℂ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hFc : HasCompactSupport F) :
    ∫ x, F x * ((x k : ℂ) * fderiv ℝ G x (unitVec j)) =
      -∫ x, fderiv ℝ F x (unitVec j) * ((x k : ℂ) * G x) := by
  have hcoord : Continuous fun x : R3 => ((x k : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_apply k)
  have hdF : Continuous fun x => fderiv ℝ F x (unitVec j) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdG : Continuous fun x => fderiv ℝ G x (unitVec j) :=
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcd : Differentiable ℝ fun y : R3 => ((y k : ℝ) : ℂ) :=
    Complex.ofRealCLM.differentiable.comp (differentiable_apply k)
  have hg : Differentiable ℝ fun y : R3 => (y k : ℂ) * G y := hcd.mul (hG.differentiable one_ne_zero)
  have hjk0 : unitVec j k = 0 := by
    simp [unitVec, hjk.symm]
  have key : ∀ x, fderiv ℝ (fun y : R3 => (y k : ℂ) * G y) x (unitVec j) =
      (x k : ℂ) * fderiv ℝ G x (unitVec j) := by
    intro x
    rw [fderiv_coord_mul k (hG.differentiable one_ne_zero x) (unitVec j), hjk0]
    simp
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure R3))
    (f := F) (g := fun y : R3 => (y k : ℂ) * G y) (v := unitVec j)
    (integrable_mul_of_left hdF (hcoord.mul hG.continuous) (hFc.fderiv_apply (𝕜 := ℝ) (unitVec j)))
    (by
      simp only [key]
      exact integrable_mul_of_left hF.continuous (hcoord.mul hdG) hFc)
    (integrable_mul_of_left hF.continuous (hcoord.mul hG.continuous) hFc)
    (hF.differentiable one_ne_zero) hg
  simpa only [key] using h

/-- Integration by parts along a rotation: `(r × ∇)_i` is skew for the integral over space. -/
theorem integral_rotD_mul (i : Fin 3) {F G : R3 → ℂ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hFc : HasCompactSupport F) : ∫ x, rotD i F x * G x = -∫ x, F x * rotD i G x := by
  have h1 := integral_mul_coord_fderiv (i + 2) (i + 1) (succ_two_ne_succ_one i) hF hG hFc
  have h2 := integral_mul_coord_fderiv (i + 1) (i + 2) (succ_two_ne_succ_one i).symm hF hG hFc
  have hc : ∀ k : Fin 3, Continuous fun x : R3 => ((x k : ℝ) : ℂ) := fun k =>
    Complex.continuous_ofReal.comp (continuous_apply k)
  have hdF : ∀ j : Fin 3, Continuous fun x => fderiv ℝ F x (unitVec j) := fun j =>
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdG : ∀ j : Fin 3, Continuous fun x => fderiv ℝ G x (unitVec j) := fun j =>
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have e1 : ∀ x, rotD i F x * G x =
      fderiv ℝ F x (unitVec (i + 2)) * ((x (i + 1) : ℂ) * G x) -
        fderiv ℝ F x (unitVec (i + 1)) * ((x (i + 2) : ℂ) * G x) := by
    intro x
    rw [rotD_eq]
    simp only [Complex.real_smul]
    ring
  have e2 : ∀ x, F x * rotD i G x =
      F x * ((x (i + 1) : ℂ) * fderiv ℝ G x (unitVec (i + 2))) -
        F x * ((x (i + 2) : ℂ) * fderiv ℝ G x (unitVec (i + 1))) := by
    intro x
    rw [rotD_eq]
    simp only [Complex.real_smul]
    ring
  simp only [e1, e2]
  rw [integral_sub
      (integrable_mul_of_left (hdF (i + 2)) ((hc (i + 1)).mul hG.continuous)
        (hFc.fderiv_apply (𝕜 := ℝ) (unitVec (i + 2))))
      (integrable_mul_of_left (hdF (i + 1)) ((hc (i + 2)).mul hG.continuous)
        (hFc.fderiv_apply (𝕜 := ℝ) (unitVec (i + 1)))),
    integral_sub
      (integrable_mul_of_left hF.continuous ((hc (i + 1)).mul (hdG (i + 2))) hFc)
      (integrable_mul_of_left hF.continuous ((hc (i + 2)).mul (hdG (i + 1))) hFc),
    h1, h2]
  ring

/-! ## Part 7. The pairing and the symmetry of `L²` -/

/-- The pairing of two functions on the unit sphere: the integral over space of the product of
their shell extensions. -/
def pair (a b : R3 → ℂ) : ℂ := ∫ x, shell a x * shell b x

theorem pair_comm (a b : R3 → ℂ) : pair a b = pair b a :=
  congrArg (fun F : R3 → ℂ => ∫ x, F x) (funext fun x => mul_comm (shell a x) (shell b x))

theorem integrable_shell_mul {a b : R3 → ℂ} (ha : Continuous (shell a)) (hb : Continuous (shell b)) :
    Integrable fun x => shell a x * shell b x :=
  integrable_mul_of_left ha hb (hasCompactSupport_shell a)

/-- Green's identity on the sphere: the pairing of `L² a` with `b` is the sum over the three axes
of the pairings of the rotation derivatives. -/
theorem pair_Lsq_left {a b : R3 → ℂ} (ha : ∀ y, nsq y = 1 → ContDiffAt ℝ 2 a y)
    (hb : ∀ y, nsq y = 1 → ContDiffAt ℝ 1 b y) :
    pair (Lsq a) b = ∑ i : Fin 3, ∫ x, shell (rotD i a) x * shell (rotD i b) x := by
  have hS : ∀ i : Fin 3, ContDiff ℝ 1 (shell (rotD i a)) := fun i =>
    contDiff_shell one_le_two fun y hy => contDiffAt_rotD i (ha y hy)
  have hB : ContDiff ℝ 1 (shell b) := contDiff_shell one_le_two hb
  have hd : ∀ i : Fin 3, ∀ y, nsq y = 1 → DifferentiableAt ℝ (rotD i a) y := fun i y hy =>
    (contDiffAt_rotD i (ha y hy)).differentiableAt one_ne_zero
  have hterm : ∀ i : Fin 3, ∫ x, rotD i (shell (rotD i a)) x * shell b x =
      -∫ x, shell (rotD i a) x * shell (rotD i b) x := by
    intro i
    rw [integral_rotD_mul i (hS i) hB (hasCompactSupport_shell _)]
    refine congrArg (fun F : R3 → ℂ => -∫ x, F x) (funext fun x => ?_)
    rw [rotD_shell i (fun y hy => (hb y hy).differentiableAt one_ne_zero) x]
  have hT : ∀ i : Fin 3, Integrable fun x => rotD i (shell (rotD i a)) x * shell b x := fun i =>
    integrable_mul_of_right
      (((hS i).continuous_fderiv one_ne_zero).clm_apply (rotVec i).continuous) hB.continuous
      (hasCompactSupport_shell b)
  have hpt : ∀ x, shell (Lsq a) x * shell b x =
      -∑ i : Fin 3, rotD i (shell (rotD i a)) x * shell b x := by
    intro x
    rw [Fin.sum_univ_three, rotD_shell 0 (hd 0) x, rotD_shell 1 (hd 1) x, rotD_shell 2 (hd 2) x]
    simp only [shell, Lsq_apply, Complex.real_smul]
    ring
  unfold pair
  simp only [hpt]
  rw [integral_neg, integral_finset_sum _ (fun i _ => hT i), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hterm i, neg_neg]

/-- `L²` is symmetric for the pairing (it is Hermitian on the sphere). -/
theorem pair_Lsq_symm {a b : R3 → ℂ} (ha : ∀ y, nsq y = 1 → ContDiffAt ℝ 2 a y)
    (hb : ∀ y, nsq y = 1 → ContDiffAt ℝ 2 b y) : pair (Lsq a) b = pair a (Lsq b) := by
  rw [pair_Lsq_left ha (fun y hy => (hb y hy).of_le one_le_two), pair_comm a (Lsq b),
    pair_Lsq_left hb (fun y hy => (ha y hy).of_le one_le_two)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun F : R3 → ℂ => ∫ x, F x)
    (funext fun x => mul_comm (shell (rotD i a) x) (shell (rotD i b) x))

theorem pair_const_mul_left_of_sphere {a c : R3 → ℂ} {μ : ℂ} (h : ∀ y, nsq y = 1 → c y = μ * a y)
    (b : R3 → ℂ) : pair c b = μ * pair a b := by
  unfold pair
  rw [← integral_const_mul]
  refine congrArg (fun F : R3 → ℂ => ∫ x, F x) (funext fun x => ?_)
  rw [shell_congr h x, shell_const_mul]
  ring

/-- An eigenfunction of `L²` on the unit sphere pairs to zero with every solid harmonic whose
`l (l + 1)` is not its eigenvalue. -/
theorem pair_eq_zero_of_eigen {a : R3 → ℂ} {μ : ℂ} (ha : ∀ y, nsq y = 1 → ContDiffAt ℝ 2 a y)
    (hμ : ∀ y, nsq y = 1 → Lsq a y = μ * a y) {l : ℕ} {h : Poly} (hh : IsSolidHarmonic l h)
    (hne : μ ≠ (l : ℂ) * ((l : ℂ) + 1)) : pair a (evalP h) = 0 := by
  have h1 : pair (Lsq a) (evalP h) = μ * pair a (evalP h) :=
    pair_const_mul_left_of_sphere hμ (evalP h)
  have h2 : pair (Lsq (evalP h)) a = ((l : ℂ) * ((l : ℂ) + 1)) * pair (evalP h) a :=
    pair_const_mul_left_of_sphere (fun y _ => Lsq_evalP_of_isSolidHarmonic hh y) a
  have h3 := pair_Lsq_symm ha (fun _ _ => (contDiff_evalP h).contDiffAt)
  rw [h1, pair_comm a (Lsq (evalP h)), h2, pair_comm (evalP h) a] at h3
  have h4 : (μ - (l : ℂ) * ((l : ℂ) + 1)) * pair a (evalP h) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact absurd (sub_eq_zero.mp h5) hne
  · exact h5

theorem continuous_shell_evalP (q : Poly) : Continuous (shell (evalP q)) :=
  continuous_shell fun _ _ => (contDiff_evalP q (n := 0)).continuous.continuousAt

/-- The pairing with polynomials as a linear functional. -/
def pairLin (a : R3 → ℂ) (ha : Continuous (shell a)) : Poly →ₗ[ℂ] ℂ where
  toFun q := pair a (evalP q)
  map_add' p q := by
    unfold pair
    rw [← integral_add (integrable_shell_mul ha (continuous_shell_evalP p))
      (integrable_shell_mul ha (continuous_shell_evalP q))]
    refine congrArg (fun F : R3 → ℂ => ∫ x, F x) (funext fun x => ?_)
    rw [shell_congr (fun y _ => evalP_add p q y) x, shell_add]
    ring
  map_smul' c p := by
    unfold pair
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine congrArg (fun F : R3 → ℂ => ∫ x, F x) (funext fun x => ?_)
    rw [shell_congr (fun y _ => evalP_smul c p y) x, shell_const_mul]
    ring

theorem pairLin_apply (a : R3 → ℂ) (ha : Continuous (shell a)) (q : Poly) :
    pairLin a ha q = pair a (evalP q) := rfl

/-- The pairing does not see the factor `r²`. -/
theorem pair_evalP_r2P_mul (a : R3 → ℂ) (g : Poly) :
    pair a (evalP (r2P * g)) = pair a (evalP g) := by
  refine congrArg (fun F : R3 → ℂ => ∫ x, shell a x * F x) (funext fun x => ?_)
  refine shell_congr (fun y hy => ?_) x
  rw [evalP_mul, evalP_r2P, hy, Complex.ofReal_one, one_mul]

/-- If a function pairs to zero with every solid harmonic, it pairs to zero with every
polynomial. -/
theorem pair_evalP_eq_zero (a : R3 → ℂ) (ha : Continuous (shell a))
    (hh : ∀ (l : ℕ) (h : Poly), IsSolidHarmonic l h → pair a (evalP h) = 0) (q : Poly) :
    pair a (evalP q) = 0 :=
  functional_zero_of_harmonics (pairLin a ha) (pair_evalP_r2P_mul a) hh q

/-- The polynomials see every continuous function on the sphere: a function whose shell extension
is continuous and which pairs to zero with every polynomial vanishes on the unit sphere. -/
theorem eq_zero_on_sphere_of_pair_evalP (a : R3 → ℂ) (ha : Continuous (shell a))
    (h0 : ∀ q : Poly, pair a (evalP q) = 0) : ∀ x, nsq x = 1 → a x = 0 := by
  have hconj : Continuous fun x => (starRingEnd ℂ) (shell a x) := Complex.continuous_conj.comp ha
  have hnorm : Continuous fun x => ‖shell a x‖ := ha.norm
  have hcs : HasCompactSupport fun x => ‖shell a x‖ := (hasCompactSupport_shell a).norm
  have hM : Integrable fun x => ‖shell a x‖ := hnorm.integrable_of_hasCompactSupport hcs
  have hsq : Continuous fun x => ‖shell a x‖ ^ 2 := hnorm.pow 2
  have hsqc : HasCompactSupport fun x => ‖shell a x‖ ^ 2 := by
    refine HasCompactSupport.intro (isCompact_nsq_le (3 / 2)) fun x hx => ?_
    have h : 3 / 2 ≤ nsq x := le_of_lt (not_le.mp hx)
    simp [shell, cut_eq_zero_of_ge h]
  have hI0 : 0 ≤ ∫ x, ‖shell a x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hM0 : 0 ≤ ∫ x, ‖shell a x‖ := integral_nonneg fun x => norm_nonneg _
  have hbound : ∀ ε : ℝ, 0 < ε → ∫ x, ‖shell a x‖ ^ 2 ≤ ε * ∫ x, ‖shell a x‖ := by
    intro ε hε
    obtain ⟨q, hq⟩ := exists_poly_near (fun x => (starRingEnd ℂ) (shell a x)) hconj hε
    have hint1 : Integrable fun x => shell a x * (starRingEnd ℂ) (shell a x) :=
      integrable_mul_of_left ha hconj (hasCompactSupport_shell a)
    have hint2 := integrable_shell_mul ha (continuous_shell_evalP q)
    have e1 : ((∫ x, ‖shell a x‖ ^ 2 : ℝ) : ℂ) =
        ∫ x, shell a x * (starRingEnd ℂ) (shell a x) - shell a x * shell (evalP q) x := by
      rw [integral_sub hint1 hint2]
      have hz : ∫ x, shell a x * shell (evalP q) x = 0 := h0 q
      rw [hz, sub_zero, ← integral_complex_ofReal]
      refine congrArg (fun F : R3 → ℂ => ∫ x, F x) (funext fun x => ?_)
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have e2 : ‖∫ x, shell a x * (starRingEnd ℂ) (shell a x) - shell a x * shell (evalP q) x‖ ≤
        ∫ x, ε * ‖shell a x‖ := by
      refine norm_integral_le_of_norm_le (hM.const_mul ε) (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : cut x = 0
      · simp [shell, hx]
      · have hs : nsq (dir x) = 1 := nsq_dir (nsq_pos_of_cut_ne_zero hx)
        have hq' := hq (dir x) hs
        rw [shell_of_nsq_eq_one a hs] at hq'
        have e3 : shell a x * (starRingEnd ℂ) (shell a x) - shell a x * shell (evalP q) x =
            shell a x * ((cut x : ℂ) * ((starRingEnd ℂ) (a (dir x)) - evalP q (dir x))) := by
          simp only [shell, Complex.real_smul, map_mul, Complex.conj_ofReal]
          ring
        rw [e3, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cut_nonneg x),
          norm_sub_rev]
        have h1 : cut x * ‖evalP q (dir x) - (starRingEnd ℂ) (a (dir x))‖ ≤ 1 * ε :=
          mul_le_mul (cut_le_one x) hq'.le (norm_nonneg _) zero_le_one
        calc ‖shell a x‖ * (cut x * ‖evalP q (dir x) - (starRingEnd ℂ) (a (dir x))‖)
            ≤ ‖shell a x‖ * (1 * ε) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ = ε * ‖shell a x‖ := by ring
    have e4 : ‖((∫ x, ‖shell a x‖ ^ 2 : ℝ) : ℂ)‖ = ∫ x, ‖shell a x‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hI0]
    rw [← e4, e1, ← integral_const_mul]
    exact e2
  have hI : ∫ x, ‖shell a x‖ ^ 2 = 0 := by
    refine le_antisymm ?_ hI0
    by_contra hpos
    have hpos' : 0 < ∫ x, ‖shell a x‖ ^ 2 := not_le.mp hpos
    have hden : 0 < 2 * ((∫ x, ‖shell a x‖) + 1) := by linarith
    have hb := hbound ((∫ x, ‖shell a x‖ ^ 2) / (2 * ((∫ x, ‖shell a x‖) + 1)))
      (div_pos hpos' hden)
    have hle : (∫ x, ‖shell a x‖ ^ 2) / (2 * ((∫ x, ‖shell a x‖) + 1)) * ∫ x, ‖shell a x‖ ≤
        (∫ x, ‖shell a x‖ ^ 2) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
      nlinarith
    linarith
  intro x hx
  by_contra hax
  have hne : (fun y => ‖shell a y‖ ^ 2) x ≠ 0 := by
    simp only [shell_of_nsq_eq_one a hx]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hax)
  have hpos := hsq.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := (volume : Measure R3))
    hsqc (fun y => by positivity) hne
  linarith

/-! ## Part 8. The solid harmonics of one degree form a finite-dimensional space -/

theorem isSolidHarmonic_zero (l : ℕ) : IsSolidHarmonic l 0 :=
  ⟨isHomogeneous_zero _ _ l, by simp [lapP]⟩

theorem IsSolidHarmonic.add {l : ℕ} {h k : Poly} (hh : IsSolidHarmonic l h)
    (hk : IsSolidHarmonic l k) : IsSolidHarmonic l (h + k) :=
  ⟨hh.1.add hk.1, by rw [lapP_add, hh.2, hk.2, add_zero]⟩

theorem IsSolidHarmonic.C_mul {l : ℕ} {h : Poly} (hh : IsSolidHarmonic l h) (c : ℂ) :
    IsSolidHarmonic l (C c * h) :=
  ⟨hh.1.C_mul c, by rw [lapP_C_mul, hh.2, mul_zero]⟩

/-- The solid harmonics of degree `l`, as a subspace of the polynomials. -/
def solidHarmonics (l : ℕ) : Submodule ℂ Poly where
  carrier := {h | IsSolidHarmonic l h}
  add_mem' := fun hh hk => hh.add hk
  zero_mem' := isSolidHarmonic_zero l
  smul_mem' := fun c h hh => by
    rw [Set.mem_setOf_eq, smul_eq_C_mul]
    exact hh.C_mul c

theorem mem_solidHarmonics {l : ℕ} {h : Poly} : h ∈ solidHarmonics l ↔ IsSolidHarmonic l h :=
  Iff.rfl

theorem finiteDimensional_solidHarmonics (l : ℕ) : FiniteDimensional ℂ (solidHarmonics l) := by
  have hle : solidHarmonics l ≤ restrictTotalDegree (Fin 3) ℂ l := by
    intro h hh
    rw [mem_restrictTotalDegree]
    exact (mem_solidHarmonics.mp hh).1.totalDegree_le
  exact Submodule.finiteDimensional_of_le hle

/-- `l ↦ l (l + 1)` is one-to-one on the whole numbers. -/
theorem natCast_mul_succ_injective {a b : ℕ}
    (h : (a : ℂ) * ((a : ℂ) + 1) = (b : ℂ) * ((b : ℂ) + 1)) : a = b := by
  have h' : a * (a + 1) = b * (b + 1) := by exact_mod_cast h
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    have := Nat.mul_lt_mul'' hab (Nat.add_lt_add_right hab 1)
    omega
  · exact hab
  · exfalso
    have := Nat.mul_lt_mul'' hab (Nat.add_lt_add_right hab 1)
    omega

/-- A form that vanishes on the unit sphere is zero. -/
theorem eq_zero_of_isHomogeneous_of_sphere {n : ℕ} {p : Poly} (hp : p.IsHomogeneous n)
    (h0 : ∀ x, nsq x = 1 → evalP p x = 0) : p = 0 := by
  refine eq_zero_of_forall_evalP p fun x hx => ?_
  have hx' := sqrt_nsq_smul_dir hx
  rw [← hx', evalP_smul_of_isHomogeneous hp, h0 (dir x) (nsq_dir hx), mul_zero]

/-- Two solid harmonics of one degree with the same values on the unit sphere are equal. -/
theorem IsSolidHarmonic.eq_of_eqOn_sphere {l : ℕ} {h k : Poly} (hh : IsSolidHarmonic l h)
    (hk : IsSolidHarmonic l k) (he : ∀ x, nsq x = 1 → evalP h x = evalP k x) : h = k := by
  refine sub_eq_zero.mp (eq_zero_of_isHomogeneous_of_sphere (hh.1.sub hk.1) fun x hx => ?_)
  rw [evalP_sub, he x hx, sub_self]

theorem pair_evalP_add_left (p q : Poly) (b : R3 → ℂ) (hb : Continuous (shell b)) :
    pair (evalP (p + q)) b = pair (evalP p) b + pair (evalP q) b := by
  rw [pair_comm, pair_comm (evalP p), pair_comm (evalP q)]
  exact (pairLin b hb).map_add p q

theorem pair_evalP_smul_left (c : ℂ) (p : Poly) (b : R3 → ℂ) (hb : Continuous (shell b)) :
    pair (evalP (c • p)) b = c • pair (evalP p) b := by
  rw [pair_comm, pair_comm (evalP p)]
  exact (pairLin b hb).map_smul c p

/-- The pairing of two polynomials, as a bilinear form. -/
def pairPoly : Poly →ₗ[ℂ] Poly →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun p q => pair (evalP p) (evalP q))
    (fun p p' q => pair_evalP_add_left p p' (evalP q) (continuous_shell_evalP q))
    (fun c p q => pair_evalP_smul_left c p (evalP q) (continuous_shell_evalP q))
    (fun p q q' => (pairLin (evalP p) (continuous_shell_evalP p)).map_add q q')
    (fun c p q => (pairLin (evalP p) (continuous_shell_evalP p)).map_smul c q)

/-- The pairing restricted to the solid harmonics of degree `l`, as a map into the dual space. -/
def pairHarm (l : ℕ) : solidHarmonics l →ₗ[ℂ] Module.Dual ℂ (solidHarmonics l) :=
  pairPoly.domRestrict₁₂ (solidHarmonics l) (solidHarmonics l)

theorem pairHarm_apply (l : ℕ) (h k : solidHarmonics l) :
    pairHarm l h k = pair (evalP (h : Poly)) (evalP (k : Poly)) := rfl

/-- A solid harmonic that pairs to zero with every solid harmonic of its own degree is zero. -/
theorem eq_zero_of_pair_solidHarmonics {l : ℕ} {h : Poly} (hh : IsSolidHarmonic l h)
    (h0 : ∀ k : Poly, IsSolidHarmonic l k → pair (evalP h) (evalP k) = 0) : h = 0 := by
  have hall : ∀ (l' : ℕ) (k : Poly), IsSolidHarmonic l' k → pair (evalP h) (evalP k) = 0 := by
    intro l' k hk
    by_cases hl : l' = l
    · subst hl
      exact h0 k hk
    · refine pair_eq_zero_of_eigen (fun _ _ => (contDiff_evalP h).contDiffAt)
        (fun y _ => Lsq_evalP_of_isSolidHarmonic hh y) hk ?_
      intro heq
      exact hl (natCast_mul_succ_injective heq).symm
  exact eq_zero_of_isHomogeneous_of_sphere hh.1
    (eq_zero_on_sphere_of_pair_evalP (evalP h) (continuous_shell_evalP h)
      (pair_evalP_eq_zero (evalP h) (continuous_shell_evalP h) hall))

/-- For every function on the sphere there is a solid harmonic of degree `l` with the same
pairings against all solid harmonics of degree `l` (finite-dimensional linear algebra). -/
theorem exists_solidHarmonic_pair_eq (l : ℕ) (f : R3 → ℂ) (hf : Continuous (shell f)) :
    ∃ h0 : Poly, IsSolidHarmonic l h0 ∧
      ∀ k : Poly, IsSolidHarmonic l k → pair (evalP h0) (evalP k) = pair f (evalP k) := by
  haveI := finiteDimensional_solidHarmonics l
  haveI : FiniteDimensional ℂ (Module.Dual ℂ (solidHarmonics l)) :=
    Subspace.instModuleDualFiniteDimensional
  have hinj : Function.Injective (pairHarm l) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hΦ
    refine Subtype.ext (eq_zero_of_pair_solidHarmonics h.2 fun k hk => ?_)
    have h1 := LinearMap.congr_fun hΦ ⟨k, hk⟩
    rw [pairHarm_apply] at h1
    exact h1
  have hsurj : Function.Surjective (pairHarm l) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj
  obtain ⟨h0, hh0⟩ := hsurj ((pairLin f hf).comp (solidHarmonics l).subtype)
  refine ⟨h0, h0.2, fun k hk => ?_⟩
  have h1 := LinearMap.congr_fun hh0 ⟨k, hk⟩
  rw [pairHarm_apply] at h1
  exact h1

/-! ## Part 9. The main theorems -/

/-- **Orbital angular momentum is whole, with spherical-harmonic eigenfunctions.**
Let `f` be twice continuously differentiable near the unit sphere, an eigenfunction of
`L² = L_x² + L_y² + L_z²` on the unit sphere with eigenvalue `lam` (any complex number), and not
identically zero there. Then `lam = l (l + 1)` for a whole number `l`, and on the unit sphere `f` is
a spherical harmonic of degree `l`: it takes the values of a harmonic form of degree `l`. -/
theorem orbital_eigenfunction_on_sphere {f : R3 → ℂ} {lam : ℂ}
    (hf : ∀ x, nsq x = 1 → ContDiffAt ℝ 2 f x)
    (heig : ∀ x, nsq x = 1 → Lsq f x = lam * f x)
    (hne : ∃ x, nsq x = 1 ∧ f x ≠ 0) :
    ∃ l : ℕ, lam = (l : ℂ) * ((l : ℂ) + 1) ∧
      ∃ h : Poly, IsSolidHarmonic l h ∧ ∀ x, nsq x = 1 → f x = evalP h x := by
  have hfc : Continuous (shell f) := continuous_shell fun y hy => (hf y hy).continuousAt
  have hl : ∃ l : ℕ, lam = (l : ℂ) * ((l : ℂ) + 1) := by
    by_contra hcon
    have hcon' : ∀ l : ℕ, lam ≠ (l : ℂ) * ((l : ℂ) + 1) := fun l hl => hcon ⟨l, hl⟩
    obtain ⟨x, hx, hfx⟩ := hne
    exact hfx (eq_zero_on_sphere_of_pair_evalP f hfc
      (pair_evalP_eq_zero f hfc fun l h hh => pair_eq_zero_of_eigen hf heig hh (hcon' l)) x hx)
  obtain ⟨l, hlam⟩ := hl
  refine ⟨l, hlam, ?_⟩
  obtain ⟨h0, hh0, hpair⟩ := exists_solidHarmonic_pair_eq l f hfc
  refine ⟨h0, hh0, fun x hx => ?_⟩
  have hgc : Continuous (shell fun y => f y - evalP h0 y) := by
    have e : shell (fun y => f y - evalP h0 y) = fun x => shell f x - shell (evalP h0) x :=
      funext fun x => shell_sub f (evalP h0) x
    rw [e]
    exact hfc.sub (continuous_shell_evalP h0)
  have hT : ∀ q : Poly, pair f (evalP q) = pair (evalP h0) (evalP q) := by
    intro q
    have hz := functional_zero_of_harmonics
      (pairLin f hfc - pairLin (evalP h0) (continuous_shell_evalP h0))
      (fun g => by
        simp only [LinearMap.sub_apply, pairLin_apply, pair_evalP_r2P_mul])
      (fun l' k hk => by
        simp only [LinearMap.sub_apply, pairLin_apply]
        by_cases hl' : l' = l
        · subst hl'
          rw [hpair k hk, sub_self]
        · have hne' : (l : ℂ) * ((l : ℂ) + 1) ≠ (l' : ℂ) * ((l' : ℂ) + 1) := fun heq =>
            hl' (natCast_mul_succ_injective heq).symm
          rw [pair_eq_zero_of_eigen hf heig hk (by rw [hlam]; exact hne'),
            pair_eq_zero_of_eigen (fun _ _ => (contDiff_evalP h0).contDiffAt)
              (fun y _ => Lsq_evalP_of_isSolidHarmonic hh0 y) hk hne', sub_zero]) q
    simp only [LinearMap.sub_apply, pairLin_apply] at hz
    exact sub_eq_zero.mp hz
  have hg0 : ∀ q : Poly, pair (fun y => f y - evalP h0 y) (evalP q) = 0 := by
    intro q
    unfold pair
    have e : (fun x => shell (fun y => f y - evalP h0 y) x * shell (evalP q) x) =
        fun x => shell f x * shell (evalP q) x - shell (evalP h0) x * shell (evalP q) x :=
      funext fun x => by rw [shell_sub]; ring
    rw [e, integral_sub (integrable_shell_mul hfc (continuous_shell_evalP q))
      (integrable_shell_mul (continuous_shell_evalP h0) (continuous_shell_evalP q))]
    exact sub_eq_zero.mpr (hT q)
  exact sub_eq_zero.mp (eq_zero_on_sphere_of_pair_evalP _ hgc hg0 x hx)

theorem nsq_unitVec (i : Fin 3) : nsq (unitVec i) = 1 := by
  fin_cases i <;> simp [nsq, unitVec]

/-- Every whole `l` occurs: `(x + i y)^l` is an eigenfunction of `L²` for `l (l + 1)` at every
point of space, and it is not zero on the unit sphere. -/
theorem exists_eigenfunction (l : ℕ) :
    ∃ f : R3 → ℂ, (∀ x, nsq x = 1 → ContDiffAt ℝ 2 f x) ∧
      (∀ x, nsq x = 1 → Lsq f x = ((l : ℂ) * ((l : ℂ) + 1)) * f x) ∧
      ∃ x, nsq x = 1 ∧ f x ≠ 0 :=
  ⟨evalP (topHarmonic l), fun _ _ => (contDiff_evalP _).contDiffAt,
    fun x _ => Lsq_evalP_of_isSolidHarmonic (isSolidHarmonic_topHarmonic l) x,
    unitVec 0, nsq_unitVec 0, by rw [evalP_topHarmonic]; exact one_ne_zero⟩

/-- **The spectrum.** The eigenvalues of `L²` on the unit sphere are exactly the numbers
`l (l + 1)` with `l` a whole number. -/
theorem eigenvalue_iff (lam : ℂ) :
    (∃ f : R3 → ℂ, (∀ x, nsq x = 1 → ContDiffAt ℝ 2 f x) ∧
      (∀ x, nsq x = 1 → Lsq f x = lam * f x) ∧ ∃ x, nsq x = 1 ∧ f x ≠ 0) ↔
    ∃ l : ℕ, lam = (l : ℂ) * ((l : ℂ) + 1) := by
  constructor
  · rintro ⟨f, hf, heig, hne⟩
    obtain ⟨l, hl, -⟩ := orbital_eigenfunction_on_sphere hf heig hne
    exact ⟨l, hl⟩
  · rintro ⟨l, rfl⟩
    exact exists_eigenfunction l

/-- **The eigenfunctions.** A function that is twice continuously differentiable near the unit
sphere is an eigenfunction of `L²` there for `l (l + 1)` exactly when on the unit sphere it takes
the values of a solid harmonic of degree `l`: the eigenfunctions are the spherical harmonics. -/
theorem eigenfunction_iff {f : R3 → ℂ} (hf : ∀ x, nsq x = 1 → ContDiffAt ℝ 2 f x) (l : ℕ) :
    (∀ x, nsq x = 1 → Lsq f x = ((l : ℂ) * ((l : ℂ) + 1)) * f x) ↔
      ∃ h : Poly, IsSolidHarmonic l h ∧ ∀ x, nsq x = 1 → f x = evalP h x := by
  constructor
  · intro heig
    by_cases hne : ∃ x, nsq x = 1 ∧ f x ≠ 0
    · obtain ⟨l', hl', h, hh, hfh⟩ := orbital_eigenfunction_on_sphere hf heig hne
      obtain rfl := natCast_mul_succ_injective hl'
      exact ⟨h, hh, hfh⟩
    · refine ⟨0, isSolidHarmonic_zero l, fun x hx => ?_⟩
      rw [evalP_zero]
      by_contra hfx
      exact hne ⟨x, hx, hfx⟩
  · rintro ⟨h, hh, hfh⟩ x hx
    rw [Lsq_congr_of_eqOn_sphere hfh hx (hf x hx) (contDiff_evalP h).contDiffAt,
      Lsq_evalP_of_isSolidHarmonic hh x, hfh x hx]

/-- **No half-whole orbital angular momentum.** If the eigenvalue is written `j (j + 1)` with a
real `j ≥ 0`, then `j` is a whole number. -/
theorem orbital_number_is_whole {f : R3 → ℂ} {j : ℝ} (hj : 0 ≤ j)
    (hf : ∀ x, nsq x = 1 → ContDiffAt ℝ 2 f x)
    (heig : ∀ x, nsq x = 1 → Lsq f x = ((j : ℂ) * ((j : ℂ) + 1)) * f x)
    (hne : ∃ x, nsq x = 1 ∧ f x ≠ 0) : ∃ l : ℕ, j = l := by
  obtain ⟨l, hl, -⟩ := orbital_eigenfunction_on_sphere hf heig hne
  refine ⟨l, ?_⟩
  have h : j * (j + 1) = (l : ℝ) * ((l : ℝ) + 1) := by exact_mod_cast hl
  have hprod : (j - l) * (j + l + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hprod with h1 | h1
  · exact sub_eq_zero.mp h1
  · exfalso
    linarith [Nat.cast_nonneg (α := ℝ) l]

/-- **Every sphere.** A wavefunction that is an eigenfunction of `L²` away from the origin is, on
every sphere about the origin, a spherical harmonic of one and the same whole degree `l`. -/
theorem orbital_eigenfunction_all_spheres {f : R3 → ℂ} {lam : ℂ}
    (hf : ∀ x, 0 < nsq x → ContDiffAt ℝ 2 f x)
    (heig : ∀ x, 0 < nsq x → Lsq f x = lam * f x)
    (hne : ∃ x, 0 < nsq x ∧ f x ≠ 0) :
    ∃ l : ℕ, lam = (l : ℂ) * ((l : ℂ) + 1) ∧
      ∀ r : ℝ, 0 < r → ∃ h : Poly, IsSolidHarmonic l h ∧
        ∀ x, nsq x = r ^ 2 → f x = evalP h x := by
  have hpos : ∀ (r : ℝ), 0 < r → ∀ y, nsq y = 1 → 0 < nsq (r • y) := by
    intro r hr y hy
    rw [nsq_smul, hy, mul_one]
    positivity
  have hfr : ∀ (r : ℝ), 0 < r → ∀ y, nsq y = 1 → ContDiffAt ℝ 2 (fun z => f (r • z)) y :=
    fun r hr y hy => (hf (r • y) (hpos r hr y hy)).comp y (contDiff_const_smul r).contDiffAt
  have heigr : ∀ (r : ℝ), 0 < r → ∀ y, nsq y = 1 →
      Lsq (fun z => f (r • z)) y = lam * (fun z => f (r • z)) y := by
    intro r hr y hy
    rw [Lsq_comp_smul r f y (hf (r • y) (hpos r hr y hy))]
    exact heig (r • y) (hpos r hr y hy)
  obtain ⟨x0, hx0, hfx0⟩ := hne
  have hr0 : 0 < Real.sqrt (nsq x0) := Real.sqrt_pos.mpr hx0
  obtain ⟨l, hlam, -⟩ := orbital_eigenfunction_on_sphere (hfr _ hr0) (heigr _ hr0)
    ⟨dir x0, nsq_dir hx0, by
      show f (Real.sqrt (nsq x0) • dir x0) ≠ 0
      rw [sqrt_nsq_smul_dir hx0]
      exact hfx0⟩
  refine ⟨l, hlam, fun r hr => ?_⟩
  have hback : ∀ x, nsq x = r ^ 2 → nsq (r⁻¹ • x) = 1 ∧ r • (r⁻¹ • x) = x := by
    intro x hx
    constructor
    · rw [nsq_smul, hx]
      field_simp
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  by_cases hz : ∃ y, nsq y = 1 ∧ (fun z => f (r • z)) y ≠ 0
  · obtain ⟨l', hl', h, hh, hfh⟩ := orbital_eigenfunction_on_sphere (hfr r hr) (heigr r hr) hz
    obtain rfl := natCast_mul_succ_injective (hlam.symm.trans hl')
    refine ⟨C (((r⁻¹ : ℝ) : ℂ) ^ l) * h, hh.C_mul _, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := hback x hx
    have h3 := hfh (r⁻¹ • x) h1
    simp only [h2] at h3
    rw [h3, evalP_smul_of_isHomogeneous hh.1, evalP_mul, evalP_C]
  · refine ⟨0, isSolidHarmonic_zero l, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := hback x hx
    rw [evalP_zero]
    by_contra hfx
    exact hz ⟨r⁻¹ • x, h1, by
      show f (r • (r⁻¹ • x)) ≠ 0
      rw [h2]
      exact hfx⟩

/-! ## Part 10. Planck's constant, the `z` component, and orthogonality -/

/-- The orbital angular momentum with Planck's constant shown: `L_i = -i ħ (r × ∇)_i`. -/
def angMomH (ħ : ℝ) (i : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ :=
  -(Complex.I * (ħ : ℂ) * rotD i f x)

/-- `L²` with Planck's constant shown. -/
def LsqH (ħ : ℝ) (f : R3 → ℂ) (x : R3) : ℂ :=
  angMomH ħ 0 (angMomH ħ 0 f) x + angMomH ħ 1 (angMomH ħ 1 f) x + angMomH ħ 2 (angMomH ħ 2 f) x

theorem angMomH_angMomH (ħ : ℝ) (i : Fin 3) (f : R3 → ℂ) (x : R3) :
    angMomH ħ i (angMomH ħ i f) x = -((ħ : ℂ) ^ 2 * rotD i (rotD i f) x) := by
  have e : angMomH ħ i f = fun y => (-(Complex.I * (ħ : ℂ))) * rotD i f y :=
    funext fun y => by simp only [angMomH]; ring
  rw [angMomH, e, rotD_const_mul]
  linear_combination ((ħ : ℂ) ^ 2 * rotD i (rotD i f) x) * Complex.I_sq

theorem LsqH_eq (ħ : ℝ) (f : R3 → ℂ) (x : R3) : LsqH ħ f x = (ħ : ℂ) ^ 2 * Lsq f x := by
  rw [LsqH, angMomH_angMomH, angMomH_angMomH, angMomH_angMomH, Lsq_apply]
  ring

/-- With Planck's constant shown: the eigenvalues of `L²` are `ħ² l (l + 1)`, `l` whole. -/
theorem orbital_eigenfunction_hbar {ħ : ℝ} (hħ : ħ ≠ 0) {f : R3 → ℂ} {lam : ℂ}
    (hf : ∀ x, nsq x = 1 → ContDiffAt ℝ 2 f x)
    (heig : ∀ x, nsq x = 1 → LsqH ħ f x = lam * f x)
    (hne : ∃ x, nsq x = 1 ∧ f x ≠ 0) :
    ∃ l : ℕ, lam = (ħ : ℂ) ^ 2 * ((l : ℂ) * ((l : ℂ) + 1)) ∧
      ∃ h : Poly, IsSolidHarmonic l h ∧ ∀ x, nsq x = 1 → f x = evalP h x := by
  have hħc : ((ħ : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hħ)
  have heig' : ∀ x, nsq x = 1 → Lsq f x = (lam / (ħ : ℂ) ^ 2) * f x := by
    intro x hx
    have h := heig x hx
    rw [LsqH_eq] at h
    rw [div_mul_eq_mul_div, eq_div_iff hħc]
    linear_combination h
  obtain ⟨l, hl, hrest⟩ := orbital_eigenfunction_on_sphere hf heig' hne
  refine ⟨l, ?_, hrest⟩
  rw [div_eq_iff hħc] at hl
  rw [hl]
  ring

/-- The top harmonic `(x + i y)^l` has `L_z = l`. -/
theorem angMom_two_topHarmonic (l : ℕ) (x : R3) :
    angMom 2 (evalP (topHarmonic l)) x = (l : ℂ) * evalP (topHarmonic l) x := by
  rw [angMom, rotD_evalP, rotP_two_topHarmonic, evalP_mul, evalP_C]
  linear_combination (-(l : ℂ) * evalP (topHarmonic l) x) * Complex.I_mul_I

/-- Spherical harmonics of different degrees are orthogonal for the pairing. -/
theorem pair_eq_zero_of_degree_ne {l l' : ℕ} {h k : Poly} (hh : IsSolidHarmonic l h)
    (hk : IsSolidHarmonic l' k) (hll : l ≠ l') : pair (evalP h) (evalP k) = 0 :=
  pair_eq_zero_of_eigen (fun _ _ => (contDiff_evalP h).contDiffAt)
    (fun y _ => Lsq_evalP_of_isSolidHarmonic hh y) hk
    fun heq => hll (natCast_mul_succ_injective heq)

/-- The same with the complex conjugate of the second harmonic: the Hermitian form of the
orthogonality of spherical harmonics of different degrees. -/
theorem pair_conj_eq_zero_of_degree_ne {l l' : ℕ} {h k : Poly} (hh : IsSolidHarmonic l h)
    (hk : IsSolidHarmonic l' k) (hll : l ≠ l') :
    pair (evalP h) (fun x => (starRingEnd ℂ) (evalP k x)) = 0 := by
  have e : (fun x => (starRingEnd ℂ) (evalP k x)) = evalP (conjP k) :=
    funext fun x => (evalP_conjP k x).symm
  rw [e]
  exact pair_eq_zero_of_degree_ne hh (isSolidHarmonic_conjP hk) hll

end W44_Q0049

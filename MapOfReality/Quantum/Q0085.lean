import Mathlib

/-!
# W51_Q0085: symmetries act on states up to phase, the two-valued lifts of the turns of space,
and half-integer spin

Catalog statement Q-0085: "Derive that symmetries act on states up to phase, allowing the
double-valued representations that give half-integer spin."

Everything below is proved from the definitions written in this file and from Mathlib. No
headline theorem carries a hypothesis about nature.

## Setting (what the words mean here)

* The space of a system is a complex inner product space `E` (any dimension, complete or not).
  The transition probability of two nonzero vectors is
  `tprob x y = |<x, y>|^2 / (|x|^2 |y|^2)`.
* A STATE is not taken as a primitive. `same_state_iff` proves that two nonzero vectors give the
  same transition probability against every vector exactly when one is a nonzero complex multiple
  of the other, and `mk_eq_mk_iff_same_state` says that this is exactly equality of rays in
  Mathlib's `Projectivization ℂ E`. So "a state is a ray, a nonzero vector up to a nonzero complex
  factor" is a theorem about what the probabilities can tell apart.
* A SYMMETRY is any map of states that keeps every transition probability (`tp`). It is not
  assumed linear, additive, continuous, one-to-one or onto, and no map of vectors comes with it.

## What is proved

1. Symmetries act on states up to phase.
   * `wigner_vector`, `wigner`, `wigner_iff` (Wigner's theorem, proved here in full): every
     symmetry is carried out on the vectors by a map that keeps every inner product or by a map
     that conjugates every inner product; conversely such maps induce symmetries. `isLin_iff`
     and `isAnti_iff`: these maps are exactly the linear isometries and the conjugate-linear
     isometries. `implements_surjective`, `wigner_unitary_or_antiunitary`: a symmetry that is
     onto the states is carried out by a unitary or by an antiunitary operator in Mathlib's
     sense.
   * `phase_unique`, `implements_smul`: the map is fixed up to one constant phase, and only up
     to it. `not_lin_and_anti`: in dimension at least two a symmetry is never of both kinds.
   * `multiplier`, `multiplier_lin`, `multiplier_cocycle`: for symmetries that compose like a
     group the maps multiply up to phases, `T g (T h x) = w(g, h) T (g h) x`, and the phases obey
     the multiplier identity, with `w(h, k)` conjugated when `T g` is of the conjugating kind.
2. This allows the two-valued lifts of the turns of space.
   * `cover : SU2 →* SO3`, `cover_spec`, `cover_eq_iff`, `cover_surjective`, `two_lifts`: every
     turn of space (every element of the matrix group SO(3), not only turns about chosen axes)
     has exactly two lifts to SU(2), `U` and `-U`. `turn_two_pi`: a full turn about any unit axis
     lifts to `-1`. `sI_mul_sK`, `cover_sI_sK_comm`: two commuting half turns have anticommuting
     lifts.
   * `spin_states`, `no_single_valued_lift`, `single_valued_lift`: on the spin multiplet of `n`
     sites the turns of space act on the STATES (single-valued, composing like the turns, keeping
     probabilities), while one multiplicative map on VECTORS for each turn exists exactly when
     `n` is even.
3. These give half-integer spin, for every half-integer.
   * `exists_site_basis`, `kronLin_inner`, `finrank_Wsym`, `spin_weight`, `total_spin`,
     `spin_irreducible`, `spin_full_turn`, `weight_half_integer`, `half_integer_spin`: for every
     `n` a unitary action of SU(2) on a space of dimension `n + 1` with spin components
     `n/2, ..., -n/2`, total spin `(n/2)(n/2 + 1)`, irreducible, with a full turn acting as
     `(-1)^n`; for odd `n` every spin component is a half-odd integer. The spin operators are the
     generators of the turns (`hasDerivAt_turn`).

## The three earlier grants

* "A state is a ray": derived (`same_state_iff`, `mk_eq_mk_iff_same_state`) from the transition
  probabilities. What is taken as the meaning of the words is only that a system has a complex
  inner product space and that its tests are the transition probabilities.
* "A symmetry acts on the vectors by a linear one-to-one norm-keeping map; Wigner's theorem not
  proved; conjugate-linear symmetries not treated": Wigner's theorem is proved here from the
  probabilities alone, both kinds are treated, and the kinds are shown to exclude each other in
  dimension at least two.
* "Two-valuedness shown for turns about axes and two half turns; half-integer spin for spin one
  half only": the cover is onto all of SO(3) with exactly two lifts everywhere, and the
  construction covers every spin `n/2`.

## Not claimed

* That the systems of nature are described by complex inner product spaces with these
  probabilities. That is the content of other catalog squares; here it is the meaning given to
  "states".
* Representations on spaces of infinite dimension, a classification of all actions up to phase,
  or the connection between spin and statistics.
* That the spin `n/2` multiplet built here is the only one. Its dimension, spin components, total
  spin and irreducibility are proved; uniqueness up to equivalence is not.
-/

namespace W51_Q0085

open scoped ComplexConjugate InnerProductSpace
open Complex

/-! ### Part A: states, symmetries and Wigner's theorem -/

/-- For a complex number `z`: `|1 + z|^2 = 1 + 2 Re z + |z|^2`. -/
theorem norm_one_add_sq (z : ℂ) : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  ring

section Wigner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The size of the inner product of a vector with itself is its squared length. -/
theorem norm_inner_self_eq (x : E) : ‖⟪x, x⟫_ℂ‖ = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

/-- The real part of the inner product of a vector with itself is its squared length. -/
theorem re_inner_self_eq (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [← RCLike.re_to_complex]
  exact inner_self_eq_norm_sq x

/-- The transition probability between two vectors: `|<x, y>|^2 / (|x|^2 |y|^2)`. It is what a
yes-or-no test "is the system prepared along `x` found along `y`?" answers. -/
noncomputable def tprob (x y : E) : ℝ := ‖⟪x, y⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2)

/-- The transition probability does not depend on the order of the two vectors. -/
theorem tprob_comm (x y : E) : tprob x y = tprob y x := by
  rw [tprob, tprob, norm_inner_symm, mul_comm]

/-- Multiplying the first vector by a nonzero complex number changes no transition probability. -/
theorem tprob_smul_left (c : ℂ) (hc : c ≠ 0) (x y : E) : tprob (c • x) y = tprob x y := by
  have hc' : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [tprob, tprob, inner_smul_left, norm_mul, RCLike.norm_conj, norm_smul, mul_pow, mul_pow,
    mul_assoc, mul_div_mul_left _ _ hc']

/-- Multiplying the second vector by a nonzero complex number changes no transition
probability. -/
theorem tprob_smul_right (c : ℂ) (hc : c ≠ 0) (x y : E) : tprob x (c • y) = tprob x y := by
  rw [tprob_comm, tprob_smul_left c hc, tprob_comm]

/-- A nonzero vector is found along itself with certainty. -/
theorem tprob_self (x : E) (hx : x ≠ 0) : tprob x x = 1 := by
  have hx' : ‖x‖ ^ 2 * ‖x‖ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  rw [tprob, norm_inner_self_eq, div_eq_one_iff_eq hx']
  ring

/-- Certainty singles out the ray: `y` is found along `x` with probability one exactly when `y` is
a nonzero complex multiple of `x` (equality in the Cauchy-Schwarz inequality). -/
theorem tprob_eq_one_iff (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    tprob x y = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ y = c • x := by
  have hxy : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  rw [← norm_inner_eq_norm_iff hx hy, tprob, div_eq_one_iff_eq hxy, ← mul_pow]
  exact sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- **A state is a ray, derived.** Two nonzero vectors give the same transition probability
against every vector exactly when one is a nonzero complex multiple of the other. So the class
of vectors that no test can tell apart is the ray, and the overall factor (in particular the
phase) carries no content. -/
theorem same_state_iff (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    (∀ z : E, tprob x z = tprob y z) ↔ ∃ c : ℂ, c ≠ 0 ∧ y = c • x := by
  constructor
  · intro h
    exact (tprob_eq_one_iff x y hx hy).mp (by rw [h y]; exact tprob_self y hy)
  · intro h z
    rw [h.choose_spec.2, tprob_smul_left _ h.choose_spec.1]

/-! ### Wigner's theorem, vector form

`f` is ANY map of vectors (not assumed linear, additive, continuous, one-to-one or onto) that
keeps the size of every inner product. -/

/-- Such a map keeps lengths. -/
theorem wig_norm (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (x : E) :
    ‖f x‖ = ‖x‖ := by
  have h := hf x x
  rw [norm_inner_self_eq, norm_inner_self_eq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Such a map sends a multiple of a vector to a multiple of its image, with a factor of the
same size. -/
theorem wig_smul (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (c : ℂ) (x : E) :
    ∃ r : ℂ, ‖r‖ = ‖c‖ ∧ f (c • x) = r • f x := by
  by_cases h0 : c • x = 0
  · refine ⟨c, rfl, ?_⟩
    have h1 : f (c • x) = 0 := norm_eq_zero.mp (by rw [wig_norm f hf, h0, norm_zero])
    have h2 : c • f x = 0 :=
      norm_eq_zero.mp (by rw [norm_smul, wig_norm f hf, ← norm_smul, h0, norm_zero])
    rw [h1, h2]
  · have hx : x ≠ 0 := fun h => h0 (by rw [h, smul_zero])
    have hfx : f x ≠ 0 := fun h => hx (norm_eq_zero.mp (by rw [← wig_norm f hf, h, norm_zero]))
    have hfcx : f (c • x) ≠ 0 :=
      fun h => h0 (norm_eq_zero.mp (by rw [← wig_norm f hf, h, norm_zero]))
    have key : ‖⟪f x, f (c • x)⟫_ℂ‖ = ‖f x‖ * ‖f (c • x)‖ := by
      rw [hf, inner_smul_right, norm_mul, norm_inner_self_eq, wig_norm f hf, wig_norm f hf,
        norm_smul]
      ring
    obtain ⟨r, hr⟩ := (norm_inner_eq_norm_iff hfx hfcx).mp key
    refine ⟨r, ?_, hr.2⟩
    have hn : ‖f (c • x)‖ = ‖r‖ * ‖f x‖ := by rw [hr.2, norm_smul]
    rw [wig_norm f hf, wig_norm f hf, norm_smul] at hn
    exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) hn).symm

/-- The image of `e + w`, rescaled so that its part along `f e` is exactly `f e`, with that part
removed. For `w` perpendicular to the unit vector `e` this is the candidate image of `w`. -/
noncomputable def wigV (f : E → E) (e w : E) : E :=
  (⟪f e, f (e + w)⟫_ℂ)⁻¹ • f (e + w) - f e

/-- Unfolding of the definition. -/
theorem wigV_add_eq (f : E → E) (e w : E) :
    f e + wigV f e w = (⟪f e, f (e + w)⟫_ℂ)⁻¹ • f (e + w) := by
  rw [wigV, add_sub_cancel]

/-- The rescaling factor has size one. -/
theorem wig_lam (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E) (he : ‖e‖ = 1)
    (w : E) (hw : ⟪e, w⟫_ℂ = 0) : ‖⟪f e, f (e + w)⟫_ℂ‖ = 1 := by
  rw [hf, inner_add_right, hw, add_zero, norm_inner_self_eq, he, one_pow]

/-- The candidate image of `w` is perpendicular to `f e`. -/
theorem wigV_orth (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E) (he : ‖e‖ = 1)
    (w : E) (hw : ⟪e, w⟫_ℂ = 0) : ⟪f e, wigV f e w⟫_ℂ = 0 := by
  have hne : ⟪f e, f (e + w)⟫_ℂ ≠ 0 := by
    intro h0
    have h1 := wig_lam f hf e he w hw
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  rw [wigV, inner_sub_right, inner_smul_right, inv_mul_cancel₀ hne, inner_self_eq_norm_sq_to_K,
    wig_norm f hf, he]
  simp

/-- The key relation: `|1 + <V w1, V w2>| = |1 + <w1, w2>|`. -/
theorem wigV_one_add (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E)
    (he : ‖e‖ = 1) (w₁ w₂ : E) (h₁ : ⟪e, w₁⟫_ℂ = 0) (h₂ : ⟪e, w₂⟫_ℂ = 0) :
    ‖1 + ⟪wigV f e w₁, wigV f e w₂⟫_ℂ‖ = ‖1 + ⟪w₁, w₂⟫_ℂ‖ := by
  have hL : ⟪f e + wigV f e w₁, f e + wigV f e w₂⟫_ℂ = 1 + ⟪wigV f e w₁, wigV f e w₂⟫_ℂ := by
    rw [inner_add_left, inner_add_right, inner_add_right, wigV_orth f hf e he w₂ h₂,
      inner_eq_zero_symm.mp (wigV_orth f hf e he w₁ h₁), inner_self_eq_norm_sq_to_K,
      wig_norm f hf, he]
    simp
  have hR : ⟪e + w₁, e + w₂⟫_ℂ = 1 + ⟪w₁, w₂⟫_ℂ := by
    rw [inner_add_left, inner_add_right, inner_add_right, h₂, inner_eq_zero_symm.mp h₁,
      inner_self_eq_norm_sq_to_K, he]
    simp
  rw [← hL, ← hR, wigV_add_eq, wigV_add_eq, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
    RCLike.norm_conj, norm_inv, norm_inv, wig_lam f hf e he w₁ h₁, wig_lam f hf e he w₂ h₂, hf]
  simp

/-- The candidate image keeps lengths. -/
theorem wigV_norm (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E) (he : ‖e‖ = 1)
    (w : E) (hw : ⟪e, w⟫_ℂ = 0) : ‖wigV f e w‖ = ‖w‖ := by
  have h3 := norm_one_add_sq ⟪wigV f e w, wigV f e w⟫_ℂ
  rw [wigV_one_add f hf e he w w hw hw, norm_one_add_sq, re_inner_self_eq, re_inner_self_eq,
    norm_inner_self_eq, norm_inner_self_eq] at h3
  have h4 : (1 + ‖wigV f e w‖ ^ 2) ^ 2 = (1 + ‖w‖ ^ 2) ^ 2 := by linarith
  have h5 := (sq_eq_sq₀ (by positivity) (by positivity)).mp h4
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (add_left_cancel h5)

/-- The candidate image of `w` is the image of `w` up to a phase. -/
theorem wigV_parallel (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E)
    (he : ‖e‖ = 1) (w : E) (hw : ⟪e, w⟫_ℂ = 0) : ∃ r : ℂ, ‖r‖ = 1 ∧ wigV f e w = r • f w := by
  by_cases hw0 : w = 0
  · refine ⟨1, norm_one, ?_⟩
    have h1 : wigV f e w = 0 :=
      norm_eq_zero.mp (by rw [wigV_norm f hf e he w hw, hw0, norm_zero])
    have h2 : f w = 0 := norm_eq_zero.mp (by rw [wig_norm f hf, hw0, norm_zero])
    rw [h1, h2, smul_zero]
  · have hfw : f w ≠ 0 := fun h => hw0 (norm_eq_zero.mp (by rw [← wig_norm f hf, h, norm_zero]))
    have hVw : wigV f e w ≠ 0 :=
      fun h => hw0 (norm_eq_zero.mp (by rw [← wigV_norm f hf e he w hw, h, norm_zero]))
    have h0 : ⟪f w, f e⟫_ℂ = 0 :=
      norm_eq_zero.mp (by rw [hf, inner_eq_zero_symm.mp hw, norm_zero])
    have key : ‖⟪f w, wigV f e w⟫_ℂ‖ = ‖f w‖ * ‖wigV f e w‖ := by
      have h1 : ⟪f w, wigV f e w⟫_ℂ = ⟪f w, f e + wigV f e w⟫_ℂ := by
        rw [inner_add_right, h0, zero_add]
      rw [h1, wigV_add_eq, inner_smul_right, norm_mul, norm_inv, wig_lam f hf e he w hw, inv_one,
        one_mul, hf, inner_add_right, inner_eq_zero_symm.mp hw, zero_add, norm_inner_self_eq,
        wig_norm f hf, wigV_norm f hf e he w hw]
      ring
    obtain ⟨r, hr⟩ := (norm_inner_eq_norm_iff hfw hVw).mp key
    refine ⟨r, ?_, hr.2⟩
    have hn : ‖wigV f e w‖ = ‖r‖ * ‖f w‖ := by rw [hr.2, norm_smul]
    rw [wigV_norm f hf e he w hw, wig_norm f hf] at hn
    have hn' : 1 * ‖w‖ = ‖r‖ * ‖w‖ := by rw [one_mul]; exact hn
    exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hw0) hn').symm

/-- The candidate image keeps the size of inner products. -/
theorem wigV_norm_inner (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E)
    (he : ‖e‖ = 1) (w₁ w₂ : E) (h₁ : ⟪e, w₁⟫_ℂ = 0) (h₂ : ⟪e, w₂⟫_ℂ = 0) :
    ‖⟪wigV f e w₁, wigV f e w₂⟫_ℂ‖ = ‖⟪w₁, w₂⟫_ℂ‖ := by
  obtain ⟨r₁, hr₁, e₁⟩ := wigV_parallel f hf e he w₁ h₁
  obtain ⟨r₂, hr₂, e₂⟩ := wigV_parallel f hf e he w₂ h₂
  rw [e₁, e₂, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hr₁, hr₂,
    one_mul, one_mul, hf]

/-- The candidate image keeps the real part of inner products. -/
theorem wigV_re (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E) (he : ‖e‖ = 1)
    (w₁ w₂ : E) (h₁ : ⟪e, w₁⟫_ℂ = 0) (h₂ : ⟪e, w₂⟫_ℂ = 0) :
    (⟪wigV f e w₁, wigV f e w₂⟫_ℂ).re = (⟪w₁, w₂⟫_ℂ).re := by
  have h3 := norm_one_add_sq ⟪wigV f e w₁, wigV f e w₂⟫_ℂ
  rw [wigV_one_add f hf e he w₁ w₂ h₁ h₂, wigV_norm_inner f hf e he w₁ w₂ h₁ h₂,
    norm_one_add_sq ⟪w₁, w₂⟫_ℂ] at h3
  linarith

/-- Three vectors and three images with matching lengths and matching real parts of inner
products: the defect of additivity has the same length on both sides. -/
theorem norm_sub_add_eq (X Y Z x y z : E) (hX : ‖X‖ = ‖x‖) (hY : ‖Y‖ = ‖y‖) (hZ : ‖Z‖ = ‖z‖)
    (hXY : (⟪X, Y⟫_ℂ).re = (⟪x, y⟫_ℂ).re) (hXZ : (⟪X, Z⟫_ℂ).re = (⟪x, z⟫_ℂ).re)
    (hYZ : (⟪Y, Z⟫_ℂ).re = (⟪y, z⟫_ℂ).re) : ‖X - (Y + Z)‖ = ‖x - (y + z)‖ := by
  have e1 : ∀ a b c : E, ‖a - (b + c)‖ ^ 2 = ‖a‖ ^ 2 - 2 * ((⟪a, b⟫_ℂ).re + (⟪a, c⟫_ℂ).re)
      + (‖b‖ ^ 2 + 2 * (⟪b, c⟫_ℂ).re + ‖c‖ ^ 2) := by
    intro a b c
    rw [@norm_sub_sq ℂ, @norm_add_sq ℂ, inner_add_right]
    simp only [RCLike.re_to_complex, Complex.add_re]
  have h := e1 X Y Z
  rw [hX, hY, hZ, hXY, hXZ, hYZ, ← e1 x y z] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The candidate image is additive on the vectors perpendicular to `e`. -/
theorem wigV_map_add (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E)
    (he : ‖e‖ = 1) (w₁ w₂ : E) (h₁ : ⟪e, w₁⟫_ℂ = 0) (h₂ : ⟪e, w₂⟫_ℂ = 0) :
    wigV f e (w₁ + w₂) = wigV f e w₁ + wigV f e w₂ := by
  have h₁₂ : ⟪e, w₁ + w₂⟫_ℂ = 0 := by rw [inner_add_right, h₁, h₂, add_zero]
  have key := norm_sub_add_eq (wigV f e (w₁ + w₂)) (wigV f e w₁) (wigV f e w₂) (w₁ + w₂) w₁ w₂
    (wigV_norm f hf e he _ h₁₂) (wigV_norm f hf e he _ h₁) (wigV_norm f hf e he _ h₂)
    (wigV_re f hf e he _ _ h₁₂ h₁) (wigV_re f hf e he _ _ h₁₂ h₂) (wigV_re f hf e he _ _ h₁ h₂)
  rw [sub_self, norm_zero, norm_eq_zero] at key
  exact sub_eq_zero.mp key

/-- The inner product of a vector with itself is its squared length, as a real number. -/
theorem inner_self_ofReal (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [re_inner_self_eq, Complex.ofReal_re]
  · rw [Complex.ofReal_im, ← RCLike.im_to_complex]
    exact inner_self_im x

/-- The candidate image of `i w` is `i` or `-i` times the candidate image of `w`. -/
theorem wigV_I (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E) (he : ‖e‖ = 1)
    (w : E) (hw : ⟪e, w⟫_ℂ = 0) :
    wigV f e (I • w) = I • wigV f e w ∨ wigV f e (I • w) = -(I • wigV f e w) := by
  have hIw : ⟪e, I • w⟫_ℂ = 0 := by rw [inner_smul_right, hw, mul_zero]
  by_cases hw0 : w = 0
  · left
    have h1 : wigV f e (I • w) = 0 :=
      norm_eq_zero.mp (by rw [wigV_norm f hf e he _ hIw, hw0, smul_zero, norm_zero])
    have h2 : wigV f e w = 0 :=
      norm_eq_zero.mp (by rw [wigV_norm f hf e he w hw, hw0, norm_zero])
    rw [h1, h2, smul_zero]
  · have hpos : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have hV : wigV f e w ≠ 0 :=
      fun h => hw0 (norm_eq_zero.mp (by rw [← wigV_norm f hf e he w hw, h, norm_zero]))
    have hVI : wigV f e (I • w) ≠ 0 := by
      intro h
      have h1 := wigV_norm f hf e he _ hIw
      rw [h, norm_zero, norm_smul, Complex.norm_I, one_mul] at h1
      exact hpos h1.symm
    have key : ‖⟪wigV f e w, wigV f e (I • w)⟫_ℂ‖ = ‖wigV f e w‖ * ‖wigV f e (I • w)‖ := by
      rw [wigV_norm_inner f hf e he _ _ hw hIw, inner_smul_right, norm_mul, Complex.norm_I,
        one_mul, norm_inner_self_eq, wigV_norm f hf e he _ hw, wigV_norm f hf e he _ hIw,
        norm_smul, Complex.norm_I, one_mul]
      ring
    obtain ⟨c, hc⟩ := (norm_inner_eq_norm_iff hV hVI).mp key
    have hre : c.re = 0 := by
      have h := wigV_re f hf e he w (I • w) hw hIw
      rw [hc.2, inner_smul_right, inner_smul_right, inner_self_ofReal, inner_self_ofReal,
        Complex.re_mul_ofReal, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
        wigV_norm f hf e he w hw] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hpos)
    have hnorm : ‖c‖ = 1 := by
      have hn : ‖wigV f e (I • w)‖ = ‖c‖ * ‖wigV f e w‖ := by rw [hc.2, norm_smul]
      rw [wigV_norm f hf e he _ hIw, wigV_norm f hf e he w hw, norm_smul, Complex.norm_I,
        one_mul] at hn
      have hn' : 1 * ‖w‖ = ‖c‖ * ‖w‖ := by rw [one_mul]; exact hn
      exact (mul_right_cancel₀ hpos hn').symm
    have him : c.im * c.im = 1 := by
      have h := Complex.sq_norm c
      rw [hnorm, Complex.normSq_apply, hre] at h
      linarith
    rcases mul_self_eq_one_iff.mp him with h1 | h1
    · left
      rw [hc.2]
      congr 1
      exact Complex.ext (by rw [hre, Complex.I_re]) (by rw [h1, Complex.I_im])
    · right
      rw [hc.2, ← neg_smul]
      congr 1
      exact Complex.ext (by rw [hre, Complex.neg_re, Complex.I_re, neg_zero])
        (by rw [h1, Complex.neg_im, Complex.I_im])

/-- The sign is the same for every vector: either the candidate image commutes with `i`
everywhere, or it anticommutes with `i` everywhere (a space is not the union of two proper
subspaces). -/
theorem wigV_dichotomy (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E)
    (he : ‖e‖ = 1) :
    (∀ w : E, ⟪e, w⟫_ℂ = 0 → wigV f e (I • w) = I • wigV f e w) ∨
    (∀ w : E, ⟪e, w⟫_ℂ = 0 → wigV f e (I • w) = -(I • wigV f e w)) := by
  by_contra hcon
  rw [not_or, not_forall, not_forall] at hcon
  obtain ⟨⟨w₁, h1'⟩, ⟨w₂, h2'⟩⟩ := hcon
  have h1 := Classical.not_imp.mp h1'
  have h2 := Classical.not_imp.mp h2'
  have a1 : wigV f e (I • w₁) = -(I • wigV f e w₁) :=
    (wigV_I f hf e he w₁ h1.1).resolve_left h1.2
  have a2 : wigV f e (I • w₂) = I • wigV f e w₂ :=
    (wigV_I f hf e he w₂ h2.1).resolve_right h2.2
  have h12 : ⟪e, w₁ + w₂⟫_ℂ = 0 := by rw [inner_add_right, h1.1, h2.1, add_zero]
  have hI1 : ⟪e, I • w₁⟫_ℂ = 0 := by rw [inner_smul_right, h1.1, mul_zero]
  have hI2 : ⟪e, I • w₂⟫_ℂ = 0 := by rw [inner_smul_right, h2.1, mul_zero]
  have hsum : wigV f e (I • (w₁ + w₂)) = -(I • wigV f e w₁) + I • wigV f e w₂ := by
    rw [smul_add, wigV_map_add f hf e he _ _ hI1 hI2, a1, a2]
  have hadd := wigV_map_add f hf e he w₁ w₂ h1.1 h2.1
  rcases wigV_I f hf e he (w₁ + w₂) h12 with h | h
  · rw [hsum, hadd, smul_add] at h
    have h3 : -(I • wigV f e w₁) = I • wigV f e w₁ := add_right_cancel h
    have h3' : (2 : ℂ) • (I • wigV f e w₁) = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp h3
    have h4 : wigV f e w₁ = 0 :=
      (smul_eq_zero.mp ((smul_eq_zero.mp h3').resolve_left two_ne_zero)).resolve_left
        Complex.I_ne_zero
    exact h1.2 (by rw [a1, h4, smul_zero, neg_zero])
  · rw [hsum, hadd, smul_add, neg_add] at h
    have h3 : I • wigV f e w₂ = -(I • wigV f e w₂) := add_left_cancel h
    have h3' : (2 : ℂ) • (I • wigV f e w₂) = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp h3.symm
    have h4 : wigV f e w₂ = 0 :=
      (smul_eq_zero.mp ((smul_eq_zero.mp h3').resolve_left two_ne_zero)).resolve_left
        Complex.I_ne_zero
    exact h2.2 (by rw [a2, h4, smul_zero, neg_zero])

/-- In the first case the candidate image keeps inner products. -/
theorem wigV_inner_lin (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E)
    (he : ‖e‖ = 1) (hlin : ∀ w : E, ⟪e, w⟫_ℂ = 0 → wigV f e (I • w) = I • wigV f e w)
    (w₁ w₂ : E) (h₁ : ⟪e, w₁⟫_ℂ = 0) (h₂ : ⟪e, w₂⟫_ℂ = 0) :
    ⟪wigV f e w₁, wigV f e w₂⟫_ℂ = ⟪w₁, w₂⟫_ℂ := by
  have hI2 : ⟪e, I • w₂⟫_ℂ = 0 := by rw [inner_smul_right, h₂, mul_zero]
  have h := wigV_re f hf e he w₁ (I • w₂) h₁ hI2
  rw [hlin w₂ h₂, inner_smul_right, inner_smul_right, Complex.I_mul_re, Complex.I_mul_re] at h
  exact Complex.ext (wigV_re f hf e he w₁ w₂ h₁ h₂) (neg_injective h)

/-- In the second case the candidate image conjugates inner products. -/
theorem wigV_inner_anti (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E)
    (he : ‖e‖ = 1) (hanti : ∀ w : E, ⟪e, w⟫_ℂ = 0 → wigV f e (I • w) = -(I • wigV f e w))
    (w₁ w₂ : E) (h₁ : ⟪e, w₁⟫_ℂ = 0) (h₂ : ⟪e, w₂⟫_ℂ = 0) :
    ⟪wigV f e w₁, wigV f e w₂⟫_ℂ = ⟪w₂, w₁⟫_ℂ := by
  have hI2 : ⟪e, I • w₂⟫_ℂ = 0 := by rw [inner_smul_right, h₂, mul_zero]
  have h := wigV_re f hf e he w₁ (I • w₂) h₁ hI2
  rw [hanti w₂ h₂, inner_neg_right, inner_smul_right, inner_smul_right, Complex.neg_re,
    Complex.I_mul_re, Complex.I_mul_re, neg_neg] at h
  rw [← inner_conj_symm w₂ w₁]
  exact Complex.ext (by rw [Complex.conj_re]; exact wigV_re f hf e he w₁ w₂ h₁ h₂)
    (by rw [Complex.conj_im]; exact h)

/-- A map of vectors that keeps every inner product. Such a map is a linear isometry
(`isLin_iff`); when it is onto it is a unitary operator. -/
def IsLin (T : E → E) : Prop := ∀ x y : E, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ

/-- A map of vectors that conjugates every inner product. Such a map is a conjugate-linear
isometry (`isAnti_iff`); when it is onto it is an antiunitary operator. -/
def IsAnti (T : E → E) : Prop := ∀ x y : E, ⟪T x, T y⟫_ℂ = ⟪y, x⟫_ℂ

/-- A map that keeps inner products keeps the size of inner products. -/
theorem isLin_wig (T : E → E) (h : IsLin T) (x y : E) : ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ := by
  rw [h x y]

/-- A map that conjugates inner products keeps the size of inner products. -/
theorem isAnti_wig (T : E → E) (h : IsAnti T) (x y : E) : ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ := by
  rw [h x y, norm_inner_symm]

/-- A map of either kind keeps the size of inner products. -/
theorem type_wig (T : E → E) (h : IsLin T ∨ IsAnti T) (x y : E) :
    ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ :=
  h.elim (fun h1 => isLin_wig T h1 x y) (fun h2 => isAnti_wig T h2 x y)

/-- A map that keeps inner products is additive. -/
theorem isLin_add (T : E → E) (h : IsLin T) (x y : E) : T (x + y) = T x + T y := by
  have h' : ∀ a b : E, ⟪T a, T b⟫_ℂ = ⟪a, b⟫_ℂ := h
  have h0 : ⟪T (x + y) - (T x + T y), T (x + y) - (T x + T y)⟫_ℂ = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, h']
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- A map that keeps inner products commutes with complex multiples. -/
theorem isLin_smul (T : E → E) (h : IsLin T) (c : ℂ) (x : E) : T (c • x) = c • T x := by
  have h' : ∀ a b : E, ⟪T a, T b⟫_ℂ = ⟪a, b⟫_ℂ := h
  have h0 : ⟪T (c • x) - c • T x, T (c • x) - c • T x⟫_ℂ = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h']
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- A map that conjugates inner products is additive. -/
theorem isAnti_add (T : E → E) (h : IsAnti T) (x y : E) : T (x + y) = T x + T y := by
  have h' : ∀ a b : E, ⟪T a, T b⟫_ℂ = ⟪b, a⟫_ℂ := h
  have h0 : ⟪T (x + y) - (T x + T y), T (x + y) - (T x + T y)⟫_ℂ = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, h']
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- A map that conjugates inner products turns a complex multiple into the conjugate multiple. -/
theorem isAnti_smul (T : E → E) (h : IsAnti T) (c : ℂ) (x : E) : T (c • x) = conj c • T x := by
  have h' : ∀ a b : E, ⟪T a, T b⟫_ℂ = ⟪b, a⟫_ℂ := h
  have h0 : ⟪T (c • x) - conj c • T x, T (c • x) - conj c • T x⟫_ℂ = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h']
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- The part of `x` perpendicular to the unit vector `e`. -/
theorem proj_orth (e : E) (he : ‖e‖ = 1) (x : E) : ⟪e, x - ⟪e, x⟫_ℂ • e⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_smul_right, inner_self_ofReal, he, one_pow, Complex.ofReal_one,
    mul_one, sub_self]

/-- The inner product splits into the parts along and across the unit vector `e`. -/
theorem inner_decomp (e : E) (he : ‖e‖ = 1) (x y : E) :
    conj ⟪e, x⟫_ℂ * ⟪e, y⟫_ℂ + ⟪x - ⟪e, x⟫_ℂ • e, y - ⟪e, y⟫_ℂ • e⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hxe : ⟪x, e⟫_ℂ = conj ⟪e, x⟫_ℂ := (inner_conj_symm x e).symm
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_self_ofReal, he, hxe, one_pow, Complex.ofReal_one, mul_one]
  ring

/-- The candidate image of the zero vector is zero. -/
theorem wigV_zero (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E)
    (he : ‖e‖ = 1) : wigV f e 0 = 0 :=
  norm_eq_zero.mp (by rw [wigV_norm f hf e he 0 (inner_zero_right e), norm_zero])

/-- The linear candidate on the whole space. -/
noncomputable def wigU (f : E → E) (e x : E) : E :=
  ⟪e, x⟫_ℂ • f e + wigV f e (x - ⟪e, x⟫_ℂ • e)

/-- The conjugate-linear candidate on the whole space. -/
noncomputable def wigUc (f : E → E) (e x : E) : E :=
  ⟪x, e⟫_ℂ • f e + wigV f e (x - ⟪e, x⟫_ℂ • e)

/-- In the first case the linear candidate keeps inner products. -/
theorem wigU_inner (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E)
    (he : ‖e‖ = 1) (hlin : ∀ w : E, ⟪e, w⟫_ℂ = 0 → wigV f e (I • w) = I • wigV f e w) :
    IsLin (wigU f e) := by
  intro x y
  have hx := proj_orth e he x
  have hy := proj_orth e he y
  simp only [wigU, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_self_ofReal, wig_norm f hf, he, wigV_orth f hf e he _ hy,
    inner_eq_zero_symm.mp (wigV_orth f hf e he _ hx), wigV_inner_lin f hf e he hlin _ _ hx hy,
    one_pow, Complex.ofReal_one, mul_one, mul_zero, add_zero, zero_add]
  linear_combination inner_decomp e he x y

/-- In the second case the conjugate-linear candidate conjugates inner products. -/
theorem wigUc_inner (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E)
    (he : ‖e‖ = 1) (hanti : ∀ w : E, ⟪e, w⟫_ℂ = 0 → wigV f e (I • w) = -(I • wigV f e w)) :
    IsAnti (wigUc f e) := by
  intro x y
  have hx := proj_orth e he x
  have hy := proj_orth e he y
  simp only [wigUc, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_self_ofReal, wig_norm f hf, he, wigV_orth f hf e he _ hy,
    inner_eq_zero_symm.mp (wigV_orth f hf e he _ hx), wigV_inner_anti f hf e he hanti _ _ hx hy,
    one_pow, Complex.ofReal_one, mul_one, mul_zero, add_zero, zero_add, inner_conj_symm]
  rw [← inner_decomp e he y x, ← inner_conj_symm y e, mul_comm]

/-- The linear candidate sends `e` to `f e`. -/
theorem wigU_e (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E) (he : ‖e‖ = 1) :
    wigU f e e = f e := by
  rw [wigU, inner_self_ofReal, he, one_pow, Complex.ofReal_one, one_smul, one_smul, sub_self,
    wigV_zero f hf e he, add_zero]

/-- The conjugate-linear candidate sends `e` to `f e`. -/
theorem wigUc_e (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E)
    (he : ‖e‖ = 1) : wigUc f e e = f e := by
  rw [wigUc, inner_self_ofReal, he, one_pow, Complex.ofReal_one, one_smul, one_smul, sub_self,
    wigV_zero f hf e he, add_zero]

/-- The linear candidate agrees with the candidate image on the vectors perpendicular to `e`. -/
theorem wigU_w (f : E → E) (e w : E) (hw : ⟪e, w⟫_ℂ = 0) : wigU f e w = wigV f e w := by
  rw [wigU, hw, zero_smul, zero_smul, sub_zero, zero_add]

/-- The conjugate-linear candidate agrees with the candidate image on the vectors perpendicular
to `e`. -/
theorem wigUc_w (f : E → E) (e w : E) (hw : ⟪e, w⟫_ℂ = 0) : wigUc f e w = wigV f e w := by
  rw [wigUc, hw, inner_eq_zero_symm.mp hw, zero_smul, zero_smul, sub_zero, zero_add]

/-- The given map agrees with the candidate up to a phase at every vector. -/
theorem wig_phase (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E) (he : ‖e‖ = 1)
    (T : E → E) (hTe : T e = f e) (hTw : ∀ w : E, ⟪e, w⟫_ℂ = 0 → T w = wigV f e w)
    (hadd : ∀ x y : E, T (x + y) = T x + T y)
    (hsm : ∀ (c : ℂ) (x : E), ∃ d : ℂ, ‖d‖ = ‖c‖ ∧ T (c • x) = d • T x) (x : E) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ f x = c • T x := by
  by_cases hα : ⟪e, x⟫_ℂ = 0
  · obtain ⟨r, hr, hrx⟩ := wigV_parallel f hf e he x hα
    have hr0 : r ≠ 0 := by
      intro h
      rw [h, norm_zero] at hr
      exact zero_ne_one hr
    refine ⟨r⁻¹, by rw [norm_inv, hr, inv_one], ?_⟩
    rw [hTw x hα, hrx, smul_smul, inv_mul_cancel₀ hr0, one_smul]
  · have hw : ⟪e, (⟪e, x⟫_ℂ)⁻¹ • (x - ⟪e, x⟫_ℂ • e)⟫_ℂ = 0 := by
      rw [inner_smul_right, proj_orth e he x, mul_zero]
    have hsplit : e + (⟪e, x⟫_ℂ)⁻¹ • (x - ⟪e, x⟫_ℂ • e) = (⟪e, x⟫_ℂ)⁻¹ • x := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hα, one_smul, add_sub_cancel]
    obtain ⟨d, hd, hdx⟩ := hsm (⟪e, x⟫_ℂ)⁻¹ x
    obtain ⟨r, hr, hrx⟩ := wig_smul f hf (⟪e, x⟫_ℂ)⁻¹ x
    obtain ⟨L, hL⟩ : ∃ L : ℂ, L = ⟪f e, f (e + (⟪e, x⟫_ℂ)⁻¹ • (x - ⟪e, x⟫_ℂ • e))⟫_ℂ := ⟨_, rfl⟩
    have hlam : ‖L‖ = 1 := by rw [hL]; exact wig_lam f hf e he _ hw
    have h1 : f e + wigV f e ((⟪e, x⟫_ℂ)⁻¹ • (x - ⟪e, x⟫_ℂ • e))
        = L⁻¹ • f (e + (⟪e, x⟫_ℂ)⁻¹ • (x - ⟪e, x⟫_ℂ • e)) := by
      rw [hL]
      exact wigV_add_eq f e _
    rw [← hTe, ← hTw _ hw, ← hadd, hsplit, hdx, hrx] at h1
    have hα' : ‖(⟪e, x⟫_ℂ)⁻¹‖ ≠ 0 := norm_ne_zero_iff.mpr (inv_ne_zero hα)
    have hr0 : r ≠ 0 := by
      intro h
      rw [h, norm_zero] at hr
      exact hα' hr.symm
    have hL0 : L ≠ 0 := by
      intro h
      rw [h, norm_zero] at hlam
      exact zero_ne_one hlam
    refine ⟨r⁻¹ * L * d, ?_, ?_⟩
    · rw [norm_mul, norm_mul, norm_inv, hr, hlam, hd, mul_one, inv_mul_cancel₀ hα']
    · rw [mul_smul, mul_smul, h1, smul_smul L, mul_inv_cancel₀ hL0, one_smul, smul_smul,
        inv_mul_cancel₀ hr0, one_smul]

/-- Wigner's theorem for a map of vectors, given a unit vector. -/
theorem wigner_vector_unit (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (e : E)
    (he : ‖e‖ = 1) :
    ∃ T : E → E, (IsLin T ∨ IsAnti T) ∧ ∀ x : E, ∃ c : ℂ, ‖c‖ = 1 ∧ f x = c • T x := by
  rcases wigV_dichotomy f hf e he with hlin | hanti
  · have hT := wigU_inner f hf e he hlin
    exact ⟨wigU f e, Or.inl hT, wig_phase f hf e he (wigU f e) (wigU_e f hf e he) (wigU_w f e)
      (isLin_add _ hT) (fun c x => ⟨c, rfl, isLin_smul _ hT c x⟩)⟩
  · have hT := wigUc_inner f hf e he hanti
    exact ⟨wigUc f e, Or.inr hT, wig_phase f hf e he (wigUc f e) (wigUc_e f hf e he)
      (wigUc_w f e) (isAnti_add _ hT)
      (fun c x => ⟨conj c, RCLike.norm_conj c, isAnti_smul _ hT c x⟩)⟩

/-- **Wigner's theorem, vector form.** Let `f` be ANY map of the vectors of a complex inner
product space (of any dimension, complete or not) that keeps the size of every inner product;
nothing else is assumed of `f`. Then there is a map `T` that either keeps every inner product (a
linear isometry) or conjugates every inner product (a conjugate-linear isometry), and `f` agrees
with `T` up to a phase at every vector. -/
theorem wigner_vector (f : E → E) (hf : ∀ x y : E, ‖⟪f x, f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) :
    ∃ T : E → E, (IsLin T ∨ IsAnti T) ∧ ∀ x : E, ∃ c : ℂ, ‖c‖ = 1 ∧ f x = c • T x := by
  by_cases hE : ∃ e₀ : E, e₀ ≠ 0
  · exact wigner_vector_unit f hf _ (norm_smul_inv_norm (𝕜 := ℂ) hE.choose_spec)
  · refine ⟨fun x => x, Or.inl (fun x y => rfl), fun x => ⟨1, norm_one, ?_⟩⟩
    have hx : x = 0 := by
      by_contra h
      exact hE ⟨x, h⟩
    have hfx : f x = 0 := norm_eq_zero.mp (by rw [wig_norm f hf, hx, norm_zero])
    rw [hfx, hx, smul_zero]

/-! ### Wigner's theorem on rays

States are the rays: `Projectivization ℂ E` is the set of nonzero vectors up to a nonzero complex
factor, and by `mk_eq_mk_iff_same_state` two nonzero vectors lie on one ray exactly when no
transition probability tells them apart. -/

/-- The transition probability between two rays (computed on vectors of the rays; by
`tp_mk` the choice of vectors does not matter). -/
noncomputable def tp (p q : Projectivization ℂ E) : ℝ := tprob p.rep q.rep

/-- The transition probability between the rays of two nonzero vectors. -/
theorem tp_mk (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    tp (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ y hy) = tprob x y := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ y hy
  rw [tp, ← ha, ← hb, Units.smul_def, Units.smul_def, tprob_smul_left _ a.ne_zero,
    tprob_smul_right _ b.ne_zero]

/-- Two nonzero vectors lie on the same ray exactly when every transition probability agrees on
them: the ray is the class of vectors that no test tells apart. -/
theorem mk_eq_mk_iff_same_state (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    Projectivization.mk ℂ x hx = Projectivization.mk ℂ y hy ↔ ∀ z : E, tprob x z = tprob y z := by
  rw [same_state_iff x y hx hy, Projectivization.mk_eq_mk_iff']
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at ha
      exact hx ha.symm
    exact ⟨a⁻¹, inv_ne_zero ha0, by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩
  · intro h
    obtain ⟨c, hc0, hc⟩ := h
    exact ⟨c⁻¹, by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩

open Classical in
/-- A map of vectors that moves each ray as `S` does and keeps lengths: it picks one vector on
each image ray. Any other pick differs by phases, which the vector form of the theorem allows. -/
noncomputable def rayLift (S : Projectivization ℂ E → Projectivization ℂ E) (x : E) : E :=
  if hx : x = 0 then 0
  else ((‖x‖ / ‖(S (Projectivization.mk ℂ x hx)).rep‖ : ℝ) : ℂ) •
    (S (Projectivization.mk ℂ x hx)).rep

/-- The picked map sends zero to zero. -/
theorem rayLift_zero (S : Projectivization ℂ E → Projectivization ℂ E) : rayLift S 0 = 0 := by
  rw [rayLift, dif_pos rfl]

/-- The picked map on a nonzero vector. -/
theorem rayLift_of_ne (S : Projectivization ℂ E → Projectivization ℂ E) (x : E) (hx : x ≠ 0) :
    rayLift S x = ((‖x‖ / ‖(S (Projectivization.mk ℂ x hx)).rep‖ : ℝ) : ℂ) •
      (S (Projectivization.mk ℂ x hx)).rep := by
  rw [rayLift, dif_neg hx]

/-- The picked map sends nonzero vectors to nonzero vectors. -/
theorem rayLift_ne (S : Projectivization ℂ E → Projectivization ℂ E) (x : E) (hx : x ≠ 0) :
    rayLift S x ≠ 0 := by
  rw [rayLift_of_ne S x hx]
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (norm_ne_zero_iff.mpr hx)
    (norm_ne_zero_iff.mpr (Projectivization.rep_nonzero _)))) (Projectivization.rep_nonzero _)

/-- The picked map moves each ray as `S` does. -/
theorem rayLift_mk (S : Projectivization ℂ E → Projectivization ℂ E) (x : E) (hx : x ≠ 0) :
    Projectivization.mk ℂ (rayLift S x) (rayLift_ne S x hx) = S (Projectivization.mk ℂ x hx) :=
  ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ (Projectivization.rep_nonzero _)).mpr
    ⟨_, (rayLift_of_ne S x hx).symm⟩).trans (Projectivization.mk_rep _)

/-- If `S` keeps transition probabilities, the picked map keeps the size of inner products. -/
theorem rayLift_inner (S : Projectivization ℂ E → Projectivization ℂ E)
    (hS : ∀ p q : Projectivization ℂ E, tp (S p) (S q) = tp p q) (x y : E) :
    ‖⟪rayLift S x, rayLift S y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ := by
  by_cases hx : x = 0
  · rw [hx, rayLift_zero, inner_zero_left, inner_zero_left]
  · by_cases hy : y = 0
    · rw [hy, rayLift_zero, inner_zero_right, inner_zero_right]
    · have h := hS (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ y hy)
      rw [tp_mk x y hx hy, tp, tprob, tprob] at h
      have hrx : ‖(S (Projectivization.mk ℂ x hx)).rep‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (Projectivization.rep_nonzero _)
      have hry : ‖(S (Projectivization.mk ℂ y hy)).rep‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (Projectivization.rep_nonzero _)
      have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hrx) (pow_ne_zero 2 hry))
        (mul_ne_zero (pow_ne_zero 2 hx') (pow_ne_zero 2 hy'))] at h
      rw [rayLift_of_ne S x hx, rayLift_of_ne S y hy, inner_smul_left, inner_smul_right, norm_mul,
        norm_mul, RCLike.norm_conj, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
      apply (sq_eq_sq₀ (mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)))
        (norm_nonneg _)).mp
      field_simp
      linear_combination h

/-- `T` moves every ray as `S` does: for every nonzero vector `x`, the vector `T x` is nonzero
and lies on the ray that `S` assigns to the ray of `x`. -/
def Implements (T : E → E) (S : Projectivization ℂ E → Projectivization ℂ E) : Prop :=
  ∀ (x : E) (hx : x ≠ 0), ∃ hT : T x ≠ 0,
    S (Projectivization.mk ℂ x hx) = Projectivization.mk ℂ (T x) hT

/-- A map of either kind keeps transition probabilities between vectors. -/
theorem tprob_type (T : E → E) (hT : IsLin T ∨ IsAnti T) (x y : E) :
    tprob (T x) (T y) = tprob x y := by
  rw [tprob, tprob, type_wig T hT x y, wig_norm T (type_wig T hT) x,
    wig_norm T (type_wig T hT) y]

/-- **Wigner's theorem.** Let `S` be ANY map of the states (rays) of a complex inner product
space that keeps every transition probability (a symmetry; it is not assumed one-to-one or onto).
Then `S` is carried out on the vectors by a map that either keeps every inner product (a linear
isometry) or conjugates every inner product (a conjugate-linear isometry). -/
theorem wigner (S : Projectivization ℂ E → Projectivization ℂ E)
    (hS : ∀ p q : Projectivization ℂ E, tp (S p) (S q) = tp p q) :
    ∃ T : E → E, (IsLin T ∨ IsAnti T) ∧ Implements T S := by
  obtain ⟨T, hT, hph⟩ := wigner_vector (rayLift S) (rayLift_inner S hS)
  refine ⟨T, hT, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := hph x
  have hne : T x ≠ 0 := by
    intro h0
    have h1 := hc.2
    rw [h0, smul_zero] at h1
    exact rayLift_ne S x hx h1
  refine ⟨hne, ?_⟩
  rw [← rayLift_mk S x hx]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, hc.2.symm⟩

/-- The converse: whatever is carried out by a map of either kind keeps every transition
probability. -/
theorem implements_tp (T : E → E) (hT : IsLin T ∨ IsAnti T)
    (S : Projectivization ℂ E → Projectivization ℂ E) (h : Implements T S)
    (p q : Projectivization ℂ E) : tp (S p) (S q) = tp p q := by
  obtain ⟨hx, hSx⟩ := h p.rep p.rep_nonzero
  obtain ⟨hy, hSy⟩ := h q.rep q.rep_nonzero
  rw [Projectivization.mk_rep] at hSx hSy
  rw [hSx, hSy, tp_mk _ _ hx hy, tprob_type T hT]
  rfl

/-- A map of states is a symmetry (keeps every transition probability) exactly when it is carried
out on the vectors by a map that keeps or conjugates every inner product. -/
theorem wigner_iff (S : Projectivization ℂ E → Projectivization ℂ E) :
    (∀ p q : Projectivization ℂ E, tp (S p) (S q) = tp p q) ↔
      ∃ T : E → E, (IsLin T ∨ IsAnti T) ∧ Implements T S :=
  ⟨wigner S, fun h => implements_tp h.choose h.choose_spec.1 S h.choose_spec.2⟩

/-- If the symmetry is onto the states, the map that carries it out is onto the vectors (so it is
unitary or antiunitary). -/
theorem implements_surjective (T : E → E) (hT : IsLin T ∨ IsAnti T)
    (S : Projectivization ℂ E → Projectivization ℂ E) (h : Implements T S)
    (hS : Function.Surjective S) : Function.Surjective T := by
  intro y
  by_cases hy : y = 0
  · refine ⟨0, ?_⟩
    rw [hy]
    exact norm_eq_zero.mp (by rw [wig_norm T (type_wig T hT), norm_zero])
  · obtain ⟨p, hp⟩ := hS (Projectivization.mk ℂ y hy)
    obtain ⟨hx, hSx⟩ := h p.rep p.rep_nonzero
    rw [Projectivization.mk_rep, hp] at hSx
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hSx
    exact hT.elim (fun h1 => ⟨a • p.rep, by rw [isLin_smul T h1, ha]⟩)
      (fun h2 => ⟨conj a • p.rep, by rw [isAnti_smul T h2, Complex.conj_conj, ha]⟩)

/-- The maps that keep every inner product are exactly the linear isometries. -/
theorem isLin_iff (T : E → E) : IsLin T ↔ ∃ U : E →ₗᵢ[ℂ] E, ⇑U = T := by
  constructor
  · intro h
    exact ⟨LinearMap.isometryOfInner
      { toFun := T, map_add' := isLin_add T h, map_smul' := isLin_smul T h } h, rfl⟩
  · intro h x y
    rw [← h.choose_spec, LinearIsometry.inner_map_map]

/-- A conjugate-linear isometry keeps the real part of inner products. -/
theorem conjIso_re (U : E →ₗᵢ⋆[ℂ] E) (x y : E) : (⟪U x, U y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
  have h1 := @norm_add_sq ℂ E _ _ _ (U x) (U y)
  rw [← map_add, U.norm_map, U.norm_map, U.norm_map, @norm_add_sq ℂ E _ _ _ x y] at h1
  simp only [RCLike.re_to_complex] at h1
  linarith

/-- A conjugate-linear isometry conjugates every inner product. -/
theorem conjIso_inner (U : E →ₗᵢ⋆[ℂ] E) (x y : E) : ⟪U x, U y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have h := conjIso_re U x (I • y)
  rw [U.map_smulₛₗ, inner_smul_right, inner_smul_right, Complex.conj_I, neg_mul, Complex.neg_re,
    Complex.I_mul_re, Complex.I_mul_re, neg_neg] at h
  rw [← inner_conj_symm y x]
  exact Complex.ext (by rw [Complex.conj_re]; exact conjIso_re U x y)
    (by rw [Complex.conj_im]; exact h)

/-- The maps that conjugate every inner product are exactly the conjugate-linear isometries. -/
theorem isAnti_iff (T : E → E) : IsAnti T ↔ ∃ U : E →ₗᵢ⋆[ℂ] E, ⇑U = T := by
  constructor
  · intro h
    exact ⟨{ toLinearMap :=
               { toFun := T, map_add' := isAnti_add T h, map_smul' := isAnti_smul T h },
             norm_map' := wig_norm T (isAnti_wig T h) }, rfl⟩
  · intro h x y
    rw [← h.choose_spec]
    exact conjIso_inner h.choose x y

/-- **Wigner's theorem in Mathlib's terms.** A symmetry of states that is onto is carried out by a
unitary operator (a linear isometric equivalence) or by an antiunitary operator (a
conjugate-linear isometric equivalence). -/
theorem wigner_unitary_or_antiunitary (S : Projectivization ℂ E → Projectivization ℂ E)
    (hS : ∀ p q : Projectivization ℂ E, tp (S p) (S q) = tp p q) (hsurj : Function.Surjective S) :
    (∃ U : E ≃ₗᵢ[ℂ] E, Implements (⇑U) S) ∨ (∃ U : E ≃ₗᵢ⋆[ℂ] E, Implements (⇑U) S) := by
  obtain ⟨T, hT, hI⟩ := wigner S hS
  have hsT := implements_surjective T hT S hI hsurj
  exact hT.elim
    (fun h1 => Or.inl (by
      obtain ⟨U, hU⟩ := (isLin_iff T).mp h1
      refine ⟨LinearIsometryEquiv.ofSurjective U (by rw [hU]; exact hsT), ?_⟩
      rw [LinearIsometryEquiv.coe_ofSurjective, hU]
      exact hI))
    (fun h2 => Or.inr (by
      obtain ⟨U, hU⟩ := (isAnti_iff T).mp h2
      refine ⟨LinearIsometryEquiv.ofSurjective U (by rw [hU]; exact hsT), ?_⟩
      rw [LinearIsometryEquiv.coe_ofSurjective, hU]
      exact hI))

/-! ### The operator is fixed exactly up to a phase -/

/-- Two additive maps with the same inner products of images, the second a pointwise multiple of
the first, differ by one constant phase. -/
theorem phase_const (T T' : E → E) (hT : ∀ x y : E, ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖)
    (hTT : ∀ x y : E, ⟪T' x, T' y⟫_ℂ = ⟪T x, T y⟫_ℂ)
    (hadd : ∀ x y : E, T (x + y) = T x + T y) (hadd' : ∀ x y : E, T' (x + y) = T' x + T' y)
    (hpt : ∀ x : E, ∃ c : ℂ, T' x = c • T x) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : E, T' x = c • T x := by
  by_cases hE : ∃ x₀ : E, x₀ ≠ 0
  · obtain ⟨x₀, hx₀⟩ := hE
    obtain ⟨c₀, hc₀⟩ := hpt x₀
    have hTx₀ : T x₀ ≠ 0 :=
      fun h => hx₀ (norm_eq_zero.mp (by rw [← wig_norm T hT, h, norm_zero]))
    have hcc : conj c₀ * c₀ = 1 := by
      have h := hTT x₀ x₀
      rw [hc₀, inner_smul_left, inner_smul_right, ← mul_assoc] at h
      exact mul_right_cancel₀ (inner_self_ne_zero.mpr hTx₀) (by rw [h, one_mul])
    have hnorm : ‖c₀‖ = 1 := by
      have h2 : ‖conj c₀ * c₀‖ = 1 := by rw [hcc, norm_one]
      rw [norm_mul, RCLike.norm_conj] at h2
      exact (mul_self_eq_one_iff.mp h2).resolve_right
        (fun h3 => by linarith [norm_nonneg c₀])
    have main : ∀ y : E, ⟪x₀, y⟫_ℂ ≠ 0 → T' y = c₀ • T y := by
      intro y hy
      obtain ⟨c, hc⟩ := hpt y
      have hne : ⟪T x₀, T y⟫_ℂ ≠ 0 :=
        fun h0 => hy (norm_eq_zero.mp (by rw [← hT, h0, norm_zero]))
      have h := hTT x₀ y
      rw [hc₀, hc, inner_smul_left, inner_smul_right, ← mul_assoc] at h
      have h3 : conj c₀ * c = 1 := mul_right_cancel₀ hne (by rw [h, one_mul])
      have h4 : c = c₀ := by
        calc c = (conj c₀ * c₀) * c := by rw [hcc, one_mul]
          _ = c₀ * (conj c₀ * c) := by ring
          _ = c₀ := by rw [h3, mul_one]
      rw [hc, h4]
    refine ⟨c₀, hnorm, fun y => ?_⟩
    by_cases hy : ⟪x₀, y⟫_ℂ = 0
    · have h1 : ⟪x₀, x₀ + y⟫_ℂ ≠ 0 := by
        rw [inner_add_right, hy, add_zero]
        exact inner_self_ne_zero.mpr hx₀
      have h2 := main (x₀ + y) h1
      rw [hadd, hadd', smul_add, hc₀] at h2
      exact add_left_cancel h2
    · exact main y hy
  · refine ⟨1, norm_one, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra h
      exact hE ⟨x, h⟩
    obtain ⟨c, hc⟩ := hpt x
    have hT0 : T x = 0 := norm_eq_zero.mp (by rw [wig_norm T hT, hx, norm_zero])
    rw [hc, hT0, smul_zero, smul_zero]

/-- Two maps that carry out the same map of states are pointwise multiples of each other. -/
theorem implements_pt (T T' : E → E) (hT0 : T 0 = 0) (hT0' : T' 0 = 0)
    (S : Projectivization ℂ E → Projectivization ℂ E) (h : Implements T S)
    (h' : Implements T' S) (x : E) : ∃ c : ℂ, T' x = c • T x := by
  by_cases hx : x = 0
  · exact ⟨1, by rw [hx, hT0, hT0', smul_zero]⟩
  · obtain ⟨hTx, hSx⟩ := h x hx
    obtain ⟨hTx', hSx'⟩ := h' x hx
    rw [hSx] at hSx'
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ hTx' hTx).mp hSx'.symm
    exact ⟨a, ha.symm⟩

/-- **Up to phase, and only up to phase.** Two maps of the same kind (both keeping, or both
conjugating, inner products) that carry out the same symmetry of states differ by one constant
phase. -/
theorem phase_unique (T T' : E → E) (hk : (IsLin T ∧ IsLin T') ∨ (IsAnti T ∧ IsAnti T'))
    (S : Projectivization ℂ E → Projectivization ℂ E) (h : Implements T S)
    (h' : Implements T' S) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : E, T' x = c • T x := by
  have hw : ∀ x y : E, ‖⟪T x, T y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ :=
    hk.elim (fun k => isLin_wig T k.1) (fun k => isAnti_wig T k.1)
  have hw' : ∀ x y : E, ‖⟪T' x, T' y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ :=
    hk.elim (fun k => isLin_wig T' k.2) (fun k => isAnti_wig T' k.2)
  have hT0 : T 0 = 0 := norm_eq_zero.mp (by rw [wig_norm T hw, norm_zero])
  have hT0' : T' 0 = 0 := norm_eq_zero.mp (by rw [wig_norm T' hw', norm_zero])
  exact phase_const T T' hw
    (hk.elim (fun k x y => (k.2 x y).trans (k.1 x y).symm)
      (fun k x y => (k.2 x y).trans (k.1 x y).symm))
    (hk.elim (fun k => isLin_add T k.1) (fun k => isAnti_add T k.1))
    (hk.elim (fun k => isLin_add T' k.2) (fun k => isAnti_add T' k.2))
    (implements_pt T T' hT0 hT0' S h h')

/-- Conversely every nonzero multiple of a map that carries out a map of states carries out the
same map of states: the phase is free. -/
theorem implements_smul (T : E → E) (S : Projectivization ℂ E → Projectivization ℂ E)
    (h : Implements T S) (c : ℂ) (hc : c ≠ 0) : Implements (fun x => c • T x) S := by
  intro x hx
  obtain ⟨hT, hSx⟩ := h x hx
  refine ⟨smul_ne_zero hc hT, ?_⟩
  rw [hSx]
  exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, rfl⟩).symm

/-- A phase multiple of a map that keeps inner products keeps inner products. -/
theorem isLin_phase (T : E → E) (h : IsLin T) (c : ℂ) (hc : ‖c‖ = 1) :
    IsLin (fun x => c • T x) := by
  intro x y
  have hcc : conj c * c = 1 := by
    rw [Complex.conj_mul', hc]
    simp
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, hcc, one_mul]
  exact h x y

/-- A phase multiple of a map that conjugates inner products conjugates inner products. -/
theorem isAnti_phase (T : E → E) (h : IsAnti T) (c : ℂ) (hc : ‖c‖ = 1) :
    IsAnti (fun x => c • T x) := by
  intro x y
  have hcc : conj c * c = 1 := by
    rw [Complex.conj_mul', hc]
    simp
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, hcc, one_mul]
  exact h x y

/-- **A symmetry is never both.** When the space has two perpendicular nonzero vectors (dimension
at least two), no map of states is carried out both by a map that keeps inner products and by a
map that conjugates them. -/
theorem not_lin_and_anti (T T' : E → E) (hT : IsLin T) (hT' : IsAnti T')
    (S : Projectivization ℂ E → Projectivization ℂ E) (h : Implements T S)
    (h' : Implements T' S) (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ⟪x, y⟫_ℂ = 0) : False := by
  have hT0 : T 0 = 0 := norm_eq_zero.mp (by rw [wig_norm T (isLin_wig T hT), norm_zero])
  have hT0' : T' 0 = 0 := norm_eq_zero.mp (by rw [wig_norm T' (isAnti_wig T' hT'), norm_zero])
  have hpt := implements_pt T T' hT0 hT0' S h h'
  have orth : ∀ u v : E, u ≠ 0 → v ≠ 0 → ⟪u, v⟫_ℂ = 0 → ∀ cu cv : ℂ, T' u = cu • T u →
      T' v = cv • T v → cu = cv := by
    intro u v hu hv huv cu cv hcu hcv
    obtain ⟨cs, hcs⟩ := hpt (u + v)
    have hvu : ⟪v, u⟫_ℂ = 0 := inner_eq_zero_symm.mp huv
    have k1 : conj cu * cs = 1 := by
      have k := hT' u (u + v)
      rw [hcu, hcs, inner_smul_left, inner_smul_right, hT u (u + v), inner_add_right,
        inner_add_left, huv, hvu, add_zero, ← mul_assoc] at k
      exact mul_right_cancel₀ (inner_self_ne_zero.mpr hu) (by rw [k, one_mul])
    have k2 : conj cv * cs = 1 := by
      have k := hT' v (u + v)
      rw [hcv, hcs, inner_smul_left, inner_smul_right, hT v (u + v), inner_add_right,
        inner_add_left, hvu, huv, zero_add, ← mul_assoc] at k
      exact mul_right_cancel₀ (inner_self_ne_zero.mpr hv) (by rw [k, one_mul])
    have hcs0 : cs ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at k1
      exact zero_ne_one k1
    exact (starRingEnd ℂ).injective (mul_right_cancel₀ hcs0 (k1.trans k2.symm))
  obtain ⟨cx, hcx⟩ := hpt x
  obtain ⟨cy, hcy⟩ := hpt y
  obtain ⟨ci, hci⟩ := hpt (I • x)
  have hIx : I • x ≠ 0 := smul_ne_zero Complex.I_ne_zero hx
  have hIxy : ⟪I • x, y⟫_ℂ = 0 := by rw [inner_smul_left, hxy, mul_zero]
  have e1 : cx = cy := orth x y hx hy hxy cx cy hcx hcy
  have e2 : ci = cy := orth (I • x) y hIx hy hIxy ci cy hci hcy
  have hTx : T x ≠ 0 :=
    fun h0 => hx (norm_eq_zero.mp (by rw [← wig_norm T (isLin_wig T hT), h0, norm_zero]))
  rw [isAnti_smul T' hT', isLin_smul T hT, hcx, smul_smul, smul_smul, Complex.conj_I, e2, ← e1]
    at hci
  have e3 : -I * cx = cx * I := smul_left_injective ℂ hTx hci
  have e4 : cx = 0 := by
    have e5 : (2 * I) * cx = 0 := by linear_combination -e3
    exact (mul_eq_zero.mp e5).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  exact (h' x hx).choose (by rw [hcx, e4, zero_smul])

/-- Composing two maps, each keeping or conjugating inner products, gives a map that keeps them
(same kinds) or conjugates them (different kinds). -/
theorem comp_type (T₁ T₂ : E → E) (h₁ : IsLin T₁ ∨ IsAnti T₁) (h₂ : IsLin T₂ ∨ IsAnti T₂) :
    IsLin (fun x => T₁ (T₂ x)) ∨ IsAnti (fun x => T₁ (T₂ x)) :=
  h₁.elim
    (fun a => h₂.elim (fun b => Or.inl fun x y => (a (T₂ x) (T₂ y)).trans (b x y))
      (fun b => Or.inr fun x y => (a (T₂ x) (T₂ y)).trans (b x y)))
    (fun a => h₂.elim (fun b => Or.inr fun x y => (a (T₂ x) (T₂ y)).trans (b y x))
      (fun b => Or.inl fun x y => (a (T₂ x) (T₂ y)).trans (b y x)))

/-- Carrying out two maps of states one after the other. -/
theorem implements_comp (T₁ T₂ : E → E) (S₁ S₂ : Projectivization ℂ E → Projectivization ℂ E)
    (h₁ : Implements T₁ S₁) (h₂ : Implements T₂ S₂) :
    Implements (fun x => T₁ (T₂ x)) (fun p => S₁ (S₂ p)) := by
  intro x hx
  obtain ⟨hT₂, hS₂⟩ := h₂ x hx
  obtain ⟨hT₁, hS₁⟩ := h₁ (T₂ x) hT₂
  exact ⟨hT₁, (congrArg S₁ hS₂).trans hS₁⟩

/-- In dimension at least two, any two maps (each keeping or conjugating inner products) that
carry out the same symmetry differ by one constant phase; in particular they are of the same
kind. -/
theorem implementers_phase (A C : E → E) (hA : IsLin A ∨ IsAnti A) (hC : IsLin C ∨ IsAnti C)
    (S : Projectivization ℂ E → Projectivization ℂ E) (h : Implements A S) (h' : Implements C S)
    (x₀ y₀ : E) (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0) (h₀ : ⟪x₀, y₀⟫_ℂ = 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : E, A x = c • C x :=
  hA.elim
    (fun a => hC.elim (fun b => phase_unique C A (Or.inl ⟨b, a⟩) S h' h)
      (fun b => (not_lin_and_anti A C a b S h h' x₀ y₀ hx₀ hy₀ h₀).elim))
    (fun a => hC.elim (fun b => (not_lin_and_anti C A b a S h' h x₀ y₀ hx₀ hy₀ h₀).elim)
      (fun b => phase_unique C A (Or.inr ⟨b, a⟩) S h' h))

/-- **The group law holds up to a phase.** Let a family of symmetries of states compose like a
group (`S (g h) = S g` after `S h`), each carried out by a map `T g` that keeps or conjugates
inner products, in dimension at least two. Then the maps multiply up to phases:
`T g (T h x) = w(g, h) T (g h) x` with `|w(g, h)| = 1`. -/
theorem multiplier {G : Type*} [Mul G] (S : G → Projectivization ℂ E → Projectivization ℂ E)
    (hmul : ∀ (g h : G) (p : Projectivization ℂ E), S (g * h) p = S g (S h p))
    (T : G → E → E) (hT : ∀ g : G, IsLin (T g) ∨ IsAnti (T g))
    (hS : ∀ g : G, Implements (T g) (S g))
    (x₀ y₀ : E) (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0) (h₀ : ⟪x₀, y₀⟫_ℂ = 0) :
    ∃ ω : G → G → ℂ, (∀ g h : G, ‖ω g h‖ = 1) ∧
      ∀ (g h : G) (x : E), T g (T h x) = ω g h • T (g * h) x := by
  have key : ∀ g h : G, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : E, T g (T h x) = c • T (g * h) x := by
    intro g h
    have hi : Implements (fun x => T g (T h x)) (S (g * h)) := by
      intro x hx
      obtain ⟨hne, hx'⟩ := implements_comp (T g) (T h) (S g) (S h) (hS g) (hS h) x hx
      exact ⟨hne, (hmul g h _).trans hx'⟩
    exact implementers_phase (fun x => T g (T h x)) (T (g * h)) (comp_type _ _ (hT g) (hT h))
      (hT (g * h)) (S (g * h)) hi (hS (g * h)) x₀ y₀ hx₀ hy₀ h₀
  exact ⟨fun g h => (key g h).choose, fun g h => (key g h).choose_spec.1,
    fun g h => (key g h).choose_spec.2⟩

/-- The same for maps that all keep inner products (unitary case), in any dimension. -/
theorem multiplier_lin {G : Type*} [Mul G]
    (S : G → Projectivization ℂ E → Projectivization ℂ E)
    (hmul : ∀ (g h : G) (p : Projectivization ℂ E), S (g * h) p = S g (S h p))
    (T : G → E → E) (hT : ∀ g : G, IsLin (T g)) (hS : ∀ g : G, Implements (T g) (S g)) :
    ∃ ω : G → G → ℂ, (∀ g h : G, ‖ω g h‖ = 1) ∧
      ∀ (g h : G) (x : E), T g (T h x) = ω g h • T (g * h) x := by
  have key : ∀ g h : G, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : E, T g (T h x) = c • T (g * h) x := by
    intro g h
    have hi : Implements (fun x => T g (T h x)) (S (g * h)) := by
      intro x hx
      obtain ⟨hne, hx'⟩ := implements_comp (T g) (T h) (S g) (S h) (hS g) (hS h) x hx
      exact ⟨hne, (hmul g h _).trans hx'⟩
    exact phase_unique (T (g * h)) (fun x => T g (T h x))
      (Or.inl ⟨hT (g * h), fun x y => ((hT g) (T h x) (T h y)).trans ((hT h) x y)⟩)
      (S (g * h)) (hS (g * h)) hi
  exact ⟨fun g h => (key g h).choose, fun g h => (key g h).choose_spec.1,
    fun g h => (key g h).choose_spec.2⟩

/-- **The phases form a multiplier.** Whenever maps `T g`, each keeping or conjugating inner
products, multiply up to phases `w`, associativity forces
`w(g, h) w(g h, k) = w(h, k) w(g, h k)` when `T g` keeps inner products, and the same with
`w(h, k)` conjugated when `T g` conjugates them. -/
theorem multiplier_cocycle {G : Type*} [Semigroup G] (T : G → E → E)
    (hT : ∀ g : G, IsLin (T g) ∨ IsAnti (T g)) (ω : G → G → ℂ)
    (hω : ∀ (g h : G) (x : E), T g (T h x) = ω g h • T (g * h) x) (x₀ : E) (hx₀ : x₀ ≠ 0)
    (g h k : G) :
    (IsLin (T g) → ω g h * ω (g * h) k = ω h k * ω g (h * k)) ∧
    (IsAnti (T g) → ω g h * ω (g * h) k = conj (ω h k) * ω g (h * k)) := by
  have hne : T (g * h * k) x₀ ≠ 0 := fun h0 => hx₀ (norm_eq_zero.mp
    (by rw [← wig_norm _ (type_wig _ (hT (g * h * k))), h0, norm_zero]))
  have e1 : T g (T h (T k x₀)) = (ω g h * ω (g * h) k) • T (g * h * k) x₀ := by
    rw [hω g h, hω (g * h) k, smul_smul]
  constructor
  · intro hg
    have e2 : T g (T h (T k x₀)) = (ω h k * ω g (h * k)) • T (g * h * k) x₀ := by
      rw [hω h k, isLin_smul _ hg, hω g (h * k), smul_smul, mul_assoc g h k]
    exact smul_left_injective ℂ hne (e1.symm.trans e2)
  · intro hg
    have e2 : T g (T h (T k x₀)) = (conj (ω h k) * ω g (h * k)) • T (g * h * k) x₀ := by
      rw [hω h k, isAnti_smul _ hg, hω g (h * k), smul_smul, mul_assoc g h k]
    exact smul_left_injective ℂ hne (e1.symm.trans e2)

end Wigner

/-! ### Shared definitions: spin matrices, turns, sites, the product action -/

/-- The first of the three standard two-amplitude spin matrices. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The second of the three standard two-amplitude spin matrices. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- The third of the three standard two-amplitude spin matrices. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The spin matrix along the direction `v`. -/
def pauliVec (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (v 0 : ℂ) • pauliX + (v 1 : ℂ) • pauliY + (v 2 : ℂ) • pauliZ

/-- The two-amplitude matrix of the turn by the angle `t` about the axis `a`:
`cos (t/2) - i sin (t/2) (a . sigma)`. -/
noncomputable def turnMat (a : Fin 3 → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (t / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (I * (Real.sin (t / 2) : ℂ)) • pauliVec a

/-- Configurations of `n` two-valued sites. -/
abbrev Cfg (n : ℕ) : Type := Fin n → Fin 2

/-- The `n`-fold product action of a 2 by 2 matrix, as a matrix on configurations. -/
def kron (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Cfg n) (Cfg n) ℂ :=
  Matrix.of fun s t => ∏ i, M (s i) (t i)

/-- For every `n` there is a complex inner product space with an orthonormal basis labelled by
the configurations of `n` two-valued sites (built by doubling: one more site doubles the space). -/
theorem exists_site_basis (n : ℕ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (B : Module.Basis (Cfg n) ℂ H), Orthonormal ℂ B := by
  induction n with
  | zero =>
    refine ⟨ℂ, inferInstance, inferInstance, Module.Basis.singleton (Cfg 0) ℂ, ?_, ?_⟩
    · intro s
      simp
    · intro s t hst
      exact absurd (Subsingleton.elim s t) hst
  | succ n ih =>
    obtain ⟨H, i1, i2, B, hB⟩ := ih
    exact ⟨WithLp 2 (H × H), inferInstance, inferInstance,
      (((B.toOrthonormalBasis hB).prod (B.toOrthonormalBasis hB)).reindex
        (((Fin.consEquiv (fun _ => Fin 2)).symm.trans
          ((Equiv.prodCongr finTwoEquiv (Equiv.refl (Cfg n))).trans
            (Equiv.boolProdEquivSum (Cfg n)))).symm)).toBasis,
      (((B.toOrthonormalBasis hB).prod (B.toOrthonormalBasis hB)).reindex
        (((Fin.consEquiv (fun _ => Fin 2)).symm.trans
          ((Equiv.prodCongr finTwoEquiv (Equiv.refl (Cfg n))).trans
            (Equiv.boolProdEquivSum (Cfg n)))).symm)).orthonormal⟩

/-- The `n`-fold product action of a 2 by 2 matrix on a space with a basis labelled by
configurations. -/
noncomputable def kronLin {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (M : Matrix (Fin 2) (Fin 2) ℂ) : H →ₗ[ℂ] H :=
  Matrix.toLin B B (kron n M)

/-- The amplitude of a vector at a basis label is its coordinate. -/
theorem amp_eq_repr {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (hB : Orthonormal ℂ B) (x : H) (s : Cfg n) :
    ⟪B s, x⟫_ℂ = B.repr x s := by
  conv_lhs => rw [← B.sum_repr x]
  exact hB.inner_right_fintype (fun t => B.repr x t) s

/-- The amplitudes of the image under the product action. -/
theorem kronLin_amp {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (hB : Orthonormal ℂ B) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : H)
    (s : Cfg n) :
    ⟪B s, kronLin B M x⟫_ℂ = ∑ t, (∏ i, M (s i) (t i)) * ⟪B t, x⟫_ℂ := by
  rw [kronLin, Matrix.toLin_apply, hB.inner_right_fintype]
  simp only [Matrix.mulVec, dotProduct, kron, Matrix.of_apply, amp_eq_repr B hB]

/-- The number of sites that hold the value 1. -/
def cnt {n : ℕ} (s : Cfg n) : ℕ := (Finset.univ.filter fun i => s i = 1).card

/-- The configuration whose first `k` sites hold the value 1. -/
def canon (n k : ℕ) : Cfg n := fun i => if (i : ℕ) < k then 1 else 0

/-- The vector whose amplitude at each configuration is `F` of the configuration's count. -/
noncomputable def symOf {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (F : ℕ → ℂ) : H :=
  ∑ s, F (cnt s) • B s

/-- The count-only subspace: the span of the vectors whose amplitudes depend on the
configuration only through its count (the vectors unchanged by every reordering of the sites). -/
noncomputable def Wsym {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range (symOf B))

/-- The vector with amplitude 1 on the configurations of count `k` and 0 elsewhere. -/
noncomputable def dicke {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (k : ℕ) : H :=
  symOf B (fun j => if j = k then 1 else 0)

/-! ### Part B: the two-to-one map from SU(2) onto SO(3)

What is proved here, for the matrix groups `SU2` (2 by 2 complex unitary, determinant one) and `SO3`
(3 by 3 real orthogonal, determinant one):

* `cover : SU2 →* SO3` is a homomorphism of groups, and `cover_spec` says what it means: conjugating
  the spin matrix along `v` by `U` gives the spin matrix along `cover U` applied to `v`;
* `cover_eq_iff`: `cover U = cover V` exactly when `V = U` or `V = -U`;
* `cover_surjective`: every turn of space is `cover U` for some `U`; so (`two_lifts`) every turn
  of space has exactly two lifts, `U` and `-U`, and they differ;
* `sI_mul_sK`, `cover_sI_sK_comm`: two half turns that commute in `SO3` have lifts that anticommute;
* `turn_two_pi`: the lift of a full turn about any unit axis is minus the unit matrix;
  `cover_turn`: the lift `turn a ha t` covers the turn by the angle `t` about the axis `a`.

Nothing here is about states or probabilities; this part is matrix algebra only. -/

/-- The 2 by 2 complex unitary matrices of determinant one. -/
abbrev SU2 : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The 3 by 3 real orthogonal matrices of determinant one: the turns of space. -/
abbrev SO3 : Submonoid (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- For a matrix of SU(2) the conjugate transpose is the adjugate. -/
theorem su2_star_eq_adjugate (U : SU2) : star U.1 = U.1.adjugate := by
  have h := Matrix.mem_specialUnitaryGroup_iff.1 U.2
  have h1 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 h.1
  calc star U.1 = star U.1 * (U.1 * U.1.adjugate) := by
        rw [Matrix.mul_adjugate, h.2, one_smul, mul_one]
    _ = U.1.adjugate := by rw [← mul_assoc, h1, one_mul]

/-- The shape of a matrix of SU(2): the second row is fixed by the first, and the first row has
unit length. -/
theorem su2_form (U : SU2) :
    U.1 1 0 = -conj (U.1 0 1) ∧ U.1 1 1 = conj (U.1 0 0) ∧
      normSq (U.1 0 0) + normSq (U.1 0 1) = 1 := by
  have h := su2_star_eq_adjugate U
  have h00 : conj (U.1 0 0) = U.1 1 1 := by
    have e := congrFun (congrFun h 0) 0
    simpa [Matrix.adjugate_fin_two, Matrix.star_apply] using e
  have h01 : conj (U.1 1 0) = -U.1 0 1 := by
    have e := congrFun (congrFun h 0) 1
    simpa [Matrix.adjugate_fin_two, Matrix.star_apply] using e
  have h10 : U.1 1 0 = -conj (U.1 0 1) := by
    have e := congrArg conj h01
    simpa using e
  refine ⟨h10, h00.symm, ?_⟩
  have hd := (Matrix.mem_specialUnitaryGroup_iff.1 U.2).2
  rw [Matrix.det_fin_two, h10, ← h00] at hd
  have hc : ((normSq (U.1 0 0) + normSq (U.1 0 1) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
    linear_combination hd
  exact_mod_cast hc

/-- Two 2 by 2 complex matrices with the same four entries are equal. -/
theorem mat2_ext (M N : Matrix (Fin 2) (Fin 2) ℂ) (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N :=
  Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨h00, h01⟩,
    Fin.forall_fin_two.2 ⟨h10, h11⟩⟩)

/-- A statement about the three indices holds for all of them once it holds for each. -/
theorem fin3_forall (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i :=
  Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2 ⟨h1, h2⟩⟩

/-- Two 3 by 3 real matrices with the same nine entries are equal. -/
theorem mat3_ext (M N : Matrix (Fin 3) (Fin 3) ℝ) (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h02 : M 0 2 = N 0 2) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N :=
  Matrix.ext (fin3_forall _ (fin3_forall _ h00 h01 h02) (fin3_forall _ h10 h11 h12)
    (fin3_forall _ h20 h21 h22))

/-- The 2 by 2 matrix with first row `a + i b`, `c + i d` and second row `-c + i d`, `a - i b`. -/
def quatMat (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(⟨a, b⟩ : ℂ), ⟨c, d⟩; ⟨-c, d⟩, ⟨a, -b⟩]

/-- The 3 by 3 real matrix read off from the four real numbers of a first row. -/
def rotQ (a b c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a ^ 2 + d ^ 2 - c ^ 2 - b ^ 2, 2 * (d * c + a * b), 2 * (d * b - a * c);
     2 * (d * c - a * b), a ^ 2 - d ^ 2 + c ^ 2 - b ^ 2, 2 * (c * b + a * d);
     2 * (d * b + a * c), 2 * (c * b - a * d), a ^ 2 - d ^ 2 - c ^ 2 + b ^ 2]

/-- The 3 by 3 real matrix read off from the first row of a 2 by 2 complex matrix. On SU(2) this
is the turn of space that the matrix induces on spin directions (see `cover_spec`). -/
def rotOf (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotQ (M 0 0).re (M 0 0).im (M 0 1).re (M 0 1).im

/-- `rotOf` of a four-number matrix is `rotQ` of the four numbers. -/
theorem rotOf_quatMat (a b c d : ℝ) : rotOf (quatMat a b c d) = rotQ a b c d := rfl

/-- Every matrix of SU(2) has the four-number shape. -/
theorem su2_eq_quatMat (U : SU2) :
    U.1 = quatMat (U.1 0 0).re (U.1 0 0).im (U.1 0 1).re (U.1 0 1).im := by
  have h := su2_form U
  refine mat2_ext _ _ ?_ ?_ ?_ ?_
  · simp [quatMat]
  · simp [quatMat]
  · simp [quatMat, h.1, Complex.ext_iff]
  · simp [quatMat, h.2.1, Complex.ext_iff]

/-- The four numbers of a matrix of SU(2) have unit square sum. -/
theorem su2_norm (U : SU2) :
    (U.1 0 0).re ^ 2 + (U.1 0 0).im ^ 2 + (U.1 0 1).re ^ 2 + (U.1 0 1).im ^ 2 = 1 := by
  have h := (su2_form U).2.2
  rw [Complex.normSq_apply, Complex.normSq_apply] at h
  linear_combination h

/-- A four-number matrix with unit square sum lies in SU(2). -/
theorem quatMat_mem (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    quatMat a b c d ∈ SU2 := by
  refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
  · refine mat2_ext _ _ ?_ ?_ ?_ ?_ <;> apply Complex.ext <;>
      simp [quatMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
      first | ring1 | linear_combination h
  · rw [Matrix.det_fin_two]
    apply Complex.ext <;> simp [quatMat] <;> first | ring1 | linear_combination h

/-- The product of two four-number matrices is the four-number matrix of the product row. -/
theorem quatMat_mul (a b c d a' b' c' d' : ℝ) :
    quatMat a b c d * quatMat a' b' c' d' =
      quatMat (a * a' - b * b' - c * c' - d * d') (a * b' + b * a' + c * d' - d * c')
        (a * c' - b * d' + c * a' + d * b') (a * d' + b * c' - c * b' + d * a') := by
  refine mat2_ext _ _ ?_ ?_ ?_ ?_ <;> apply Complex.ext <;>
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Changing the sign of all four numbers changes the sign of the matrix. -/
theorem quatMat_neg (a b c d : ℝ) : quatMat (-a) (-b) (-c) (-d) = -quatMat a b c d := by
  refine mat2_ext _ _ ?_ ?_ ?_ ?_ <;> apply Complex.ext <;> simp [quatMat]

/-- `rotQ` turns the product of rows into the product of matrices. -/
theorem rotQ_mul (a b c d a' b' c' d' : ℝ) :
    rotQ (a * a' - b * b' - c * c' - d * d') (a * b' + b * a' + c * d' - d * c')
        (a * c' - b * d' + c * a' + d * b') (a * d' + b * c' - c * b' + d * a') =
      rotQ a b c d * rotQ a' b' c' d' := by
  refine mat3_ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [rotQ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- `rotQ` does not see the common sign of the four numbers. -/
theorem rotQ_neg (a b c d : ℝ) : rotQ (-a) (-b) (-c) (-d) = rotQ a b c d := by
  refine mat3_ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [rotQ]

/-- For four numbers of unit square sum, `rotQ` is a turn of space. -/
theorem rotQ_mem (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : rotQ a b c d ∈ SO3 := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).2 ?_, ?_⟩
  · refine mat3_ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [rotQ, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linear_combination (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 1) * h
  · rw [Matrix.det_fin_three]
    simp [rotQ]
    linear_combination
      ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 1) * h

/-- `rotOf` of a matrix of SU(2) is a turn of space. -/
theorem rotOf_mem (U : SU2) : rotOf U.1 ∈ SO3 := rotQ_mem _ _ _ _ (su2_norm U)

/-- `rotOf` of the unit matrix is the unit matrix. -/
theorem rotOf_one : rotOf (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  refine mat3_ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [rotOf, rotQ]

/-- `rotOf` turns products in SU(2) into products. -/
theorem rotOf_mul (U V : SU2) : rotOf (U.1 * V.1) = rotOf U.1 * rotOf V.1 := by
  calc rotOf (U.1 * V.1)
      = rotOf (quatMat (U.1 0 0).re (U.1 0 0).im (U.1 0 1).re (U.1 0 1).im *
          quatMat (V.1 0 0).re (V.1 0 0).im (V.1 0 1).re (V.1 0 1).im) := by
        rw [← su2_eq_quatMat U, ← su2_eq_quatMat V]
    _ = rotOf U.1 * rotOf V.1 := by
        rw [quatMat_mul, rotOf_quatMat, rotQ_mul]
        rfl

/-- `rotOf` does not see the sign of the matrix. -/
theorem rotOf_neg (M : Matrix (Fin 2) (Fin 2) ℂ) : rotOf (-M) = rotOf M := by
  refine mat3_ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [rotOf, rotQ]

/-- The map from SU(2) to the turns of space, as a homomorphism of groups. -/
noncomputable def cover : SU2 →* SO3 where
  toFun U := ⟨rotOf U.1, rotOf_mem U⟩
  map_one' := Subtype.ext rotOf_one
  map_mul' U V := Subtype.ext (rotOf_mul U V)

/-- The matrix of `cover U` is `rotOf` of the matrix of `U`. -/
theorem cover_coe (U : SU2) : (cover U).1 = rotOf U.1 := rfl

/-- The entries of a product `A B A^*` of 2 by 2 complex matrices. -/
theorem conj_apply2 (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (A * B * A.conjTranspose) i j =
      (A i 0 * B 0 0 + A i 1 * B 1 0) * conj (A j 0) +
        (A i 0 * B 0 1 + A i 1 * B 1 1) * conj (A j 1) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- Entry (0, 0) of the spin matrix along `v`. -/
theorem pauliVec_00 (v : Fin 3 → ℝ) : pauliVec v 0 0 = ⟨v 2, 0⟩ := by
  apply Complex.ext <;> simp [pauliVec, pauliX, pauliY, pauliZ]

/-- Entry (0, 1) of the spin matrix along `v`. -/
theorem pauliVec_01 (v : Fin 3 → ℝ) : pauliVec v 0 1 = ⟨v 0, -v 1⟩ := by
  apply Complex.ext <;> simp [pauliVec, pauliX, pauliY, pauliZ]

/-- Entry (1, 0) of the spin matrix along `v`. -/
theorem pauliVec_10 (v : Fin 3 → ℝ) : pauliVec v 1 0 = ⟨v 0, v 1⟩ := by
  apply Complex.ext <;> simp [pauliVec, pauliX, pauliY, pauliZ]

/-- Entry (1, 1) of the spin matrix along `v`. -/
theorem pauliVec_11 (v : Fin 3 → ℝ) : pauliVec v 1 1 = ⟨-v 2, 0⟩ := by
  apply Complex.ext <;> simp [pauliVec, pauliX, pauliY, pauliZ]

/-- Conjugating the spin matrix along `v` by a four-number matrix gives the spin matrix along
`rotQ` applied to `v` (an identity of polynomials; no unit condition is needed). -/
theorem quatMat_conj_pauliVec (a b c d : ℝ) (v : Fin 3 → ℝ) :
    quatMat a b c d * pauliVec v * (quatMat a b c d).conjTranspose =
      pauliVec (Matrix.mulVec (rotQ a b c d) v) := by
  refine mat2_ext _ _ ?_ ?_ ?_ ?_ <;> rw [conj_apply2] <;> apply Complex.ext <;>
    simp [quatMat, rotQ, pauliVec_00, pauliVec_01, pauliVec_10, pauliVec_11, dotProduct,
      Fin.sum_univ_three] <;> ring

/-- The meaning of the map: turning the two amplitudes by `U` turns every spin direction `v` by the
turn of space `cover U`. -/
theorem cover_spec (U : SU2) (v : Fin 3 → ℝ) :
    U.1 * pauliVec v * U.1.conjTranspose = pauliVec (Matrix.mulVec (cover U).1 v) := by
  calc U.1 * pauliVec v * U.1.conjTranspose
      = quatMat (U.1 0 0).re (U.1 0 0).im (U.1 0 1).re (U.1 0 1).im * pauliVec v *
          (quatMat (U.1 0 0).re (U.1 0 0).im (U.1 0 1).re (U.1 0 1).im).conjTranspose := by
        rw [← su2_eq_quatMat U]
    _ = pauliVec (Matrix.mulVec (cover U).1 v) := by
        rw [quatMat_conj_pauliVec]
        rfl

/-- Two four-number rows of unit square sum with the same `rotQ` agree up to a common sign. -/
theorem rotQ_inj (a b c d a' b' c' d' : ℝ) (hU : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (hV : a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 = 1) (hR : rotQ a b c d = rotQ a' b' c' d') :
    (a' = a ∧ b' = b ∧ c' = c ∧ d' = d) ∨ (a' = -a ∧ b' = -b ∧ c' = -c ∧ d' = -d) := by
  have e00 : a ^ 2 + d ^ 2 - c ^ 2 - b ^ 2 = a' ^ 2 + d' ^ 2 - c' ^ 2 - b' ^ 2 :=
    congrFun (congrFun hR 0) 0
  have e01 : 2 * (d * c + a * b) = 2 * (d' * c' + a' * b') := congrFun (congrFun hR 0) 1
  have e02 : 2 * (d * b - a * c) = 2 * (d' * b' - a' * c') := congrFun (congrFun hR 0) 2
  have e10 : 2 * (d * c - a * b) = 2 * (d' * c' - a' * b') := congrFun (congrFun hR 1) 0
  have e11 : a ^ 2 - d ^ 2 + c ^ 2 - b ^ 2 = a' ^ 2 - d' ^ 2 + c' ^ 2 - b' ^ 2 :=
    congrFun (congrFun hR 1) 1
  have e12 : 2 * (c * b + a * d) = 2 * (c' * b' + a' * d') := congrFun (congrFun hR 1) 2
  have e20 : 2 * (d * b + a * c) = 2 * (d' * b' + a' * c') := congrFun (congrFun hR 2) 0
  have e21 : 2 * (c * b - a * d) = 2 * (c' * b' - a' * d') := congrFun (congrFun hR 2) 1
  have e22 : a ^ 2 - d ^ 2 - c ^ 2 + b ^ 2 = a' ^ 2 - d' ^ 2 - c' ^ 2 + b' ^ 2 :=
    congrFun (congrFun hR 2) 2
  have haa : a * a = a' * a' := by linear_combination (e00 + e11 + e22) / 4 + (hU - hV) / 4
  have hbb : b * b = b' * b' := by linear_combination (-e00 - e11 + e22) / 4 + (hU - hV) / 4
  have hcc : c * c = c' * c' := by linear_combination (-e00 + e11 - e22) / 4 + (hU - hV) / 4
  have hdd : d * d = d' * d' := by linear_combination (e00 - e11 - e22) / 4 + (hU - hV) / 4
  have hab : a * b = a' * b' := by linear_combination (e01 - e10) / 4
  have hac : a * c = a' * c' := by linear_combination (e20 - e02) / 4
  have had : a * d = a' * d' := by linear_combination (e12 - e21) / 4
  have hbc : b * c = b' * c' := by linear_combination (e12 + e21) / 4
  have hbd : b * d = b' * d' := by linear_combination (e02 + e20) / 4
  have hcd : c * d = c' * d' := by linear_combination (e01 + e10) / 4
  have ha : a' = (a * a' + b * b' + c * c' + d * d') * a := by
    linear_combination (-a') * haa - b' * hab - c' * hac - d' * had - a' * hV
  have hb : b' = (a * a' + b * b' + c * c' + d * d') * b := by
    linear_combination (-a') * hab - b' * hbb - c' * hbc - d' * hbd - b' * hV
  have hc : c' = (a * a' + b * b' + c * c' + d * d') * c := by
    linear_combination (-a') * hac - b' * hbc - c' * hcc - d' * hcd - c' * hV
  have hd : d' = (a * a' + b * b' + c * c' + d * d') * d := by
    linear_combination (-a') * had - b' * hbd - c' * hcd - d' * hdd - d' * hV
  have hs : (a * a' + b * b' + c * c' + d * d') * (a * a' + b * b' + c * c' + d * d') = 1 := by
    linear_combination (-a') * ha - b' * hb - c' * hc - d' * hd + hV
  rcases mul_self_eq_one_iff.1 hs with h1 | h1
  · left
    rw [h1, one_mul] at ha hb hc hd
    exact ⟨ha, hb, hc, hd⟩
  · right
    rw [h1, neg_one_mul] at ha hb hc hd
    exact ⟨ha, hb, hc, hd⟩

/-- Two matrices of SU(2) give the same turn of space exactly when they agree up to sign: every
turn in the image has exactly the two lifts `U` and `-U`. -/
theorem cover_eq_iff (U V : SU2) : cover U = cover V ↔ V.1 = U.1 ∨ V.1 = -U.1 := by
  constructor
  · intro h
    have hR : rotQ (U.1 0 0).re (U.1 0 0).im (U.1 0 1).re (U.1 0 1).im =
        rotQ (V.1 0 0).re (V.1 0 0).im (V.1 0 1).re (V.1 0 1).im := congrArg Subtype.val h
    rcases rotQ_inj _ _ _ _ _ _ _ _ (su2_norm U) (su2_norm V) hR with h1 | h1
    · left
      rw [su2_eq_quatMat V, su2_eq_quatMat U, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
    · right
      rw [su2_eq_quatMat V, su2_eq_quatMat U, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, quatMat_neg]
  · intro h
    apply Subtype.ext
    rw [cover_coe, cover_coe]
    rcases h with h | h
    · rw [h]
    · rw [h, rotOf_neg]

/-- The matrix `-1` of SU(2). -/
def negOne : SU2 := ⟨quatMat (-1) 0 0 0, quatMat_mem (-1) 0 0 0 (by norm_num)⟩

/-- The matrix of `negOne` is minus the unit matrix. -/
theorem negOne_coe : negOne.1 = -1 := by
  refine mat2_ext _ _ ?_ ?_ ?_ ?_ <;> apply Complex.ext <;> simp [negOne, quatMat]

/-- Minus the unit matrix induces no turn of space at all. -/
theorem cover_negOne : cover negOne = 1 := by
  apply Subtype.ext
  refine mat3_ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [cover, negOne, rotOf, rotQ, quatMat]

/-- The matrix `i` times the first spin matrix, in SU(2): a lift of the half turn about the first
axis. -/
def sI : SU2 := ⟨quatMat 0 0 0 1, quatMat_mem 0 0 0 1 (by norm_num)⟩

/-- The matrix `i` times the third spin matrix, in SU(2): a lift of the half turn about the third
axis. -/
def sK : SU2 := ⟨quatMat 0 1 0 0, quatMat_mem 0 1 0 0 (by norm_num)⟩

/-- The two lifts of half turns anticommute: their product in one order is minus the product in
the other order. -/
theorem sI_mul_sK : sI * sK = negOne * (sK * sI) := by
  apply Subtype.ext
  change quatMat 0 0 0 1 * quatMat 0 1 0 0 =
    quatMat (-1) 0 0 0 * (quatMat 0 1 0 0 * quatMat 0 0 0 1)
  rw [quatMat_mul, quatMat_mul, quatMat_mul]
  norm_num

/-- The half turn about the first axis: the turn of space of `sI`. -/
theorem cover_sI : (cover sI).1 = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
  refine mat3_ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [cover, sI, rotOf, rotQ, quatMat]

/-- The half turn about the third axis: the turn of space of `sK`. -/
theorem cover_sK : (cover sK).1 = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
  refine mat3_ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [cover, sK, rotOf, rotQ, quatMat]

/-! #### Every turn of space is reached

For a turn of space `R` form the symmetric 4 by 4 array `K` with diagonal entries
`1 + R00 + R11 + R22`, `1 - R00 - R11 + R22`, `1 - R00 + R11 - R22`, `1 + R00 - R11 - R22`
and entries `R01 - R10`, `R20 - R02`, `R12 - R21`, `R12 + R21`, `R02 + R20`, `R01 + R10` off the
diagonal. When `R = rotQ a b c d` with unit square sum, `K` is four times the table of pairwise
products of `a b c d`. The orthogonality and determinant conditions on `R` make every 2 by 2 minor of
`K` vanish (each such identity is a combination, with constant coefficients, of the conditions on
rows, on columns and on cofactors, and is checked by `linear_combination`). The diagonal of `K`
sums to 4, so one diagonal entry is positive, and the row of `K` through that entry, rescaled, gives
the four numbers. The lemmas `exists_quat_chartA` to `exists_quat_chartD` do this for the four
possible positive diagonal entries. -/

/-- For a turn of space the transpose is the adjugate. -/
theorem so3_transpose_eq_adjugate (R : SO3) : R.1.transpose = R.1.adjugate := by
  have h := Matrix.mem_specialOrthogonalGroup_iff.1 R.2
  have h1 : R.1.transpose * R.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 h.1
  calc R.1.transpose = R.1.transpose * (R.1 * R.1.adjugate) := by
        rw [Matrix.mul_adjugate, h.2, one_smul, mul_one]
    _ = R.1.adjugate := by rw [← mul_assoc, h1, one_mul]

/-- Each row of a turn of space has unit length. -/
theorem so3_row_diag (R : SO3) (i : Fin 3) :
    R.1 i 0 * R.1 i 0 + R.1 i 1 * R.1 i 1 + R.1 i 2 * R.1 i 2 = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 R.2).1
  have e := congrFun (congrFun h i) i
  simpa [Matrix.mul_apply, Fin.sum_univ_three] using e

/-- Two different rows of a turn of space are at right angles. -/
theorem so3_row_off (R : SO3) (i j : Fin 3) (hij : i ≠ j) :
    R.1 i 0 * R.1 j 0 + R.1 i 1 * R.1 j 1 + R.1 i 2 * R.1 j 2 = 0 := by
  have h := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 R.2).1
  have e := congrFun (congrFun h i) j
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_ne hij] using e

/-- Each column of a turn of space has unit length. -/
theorem so3_col_diag (R : SO3) (j : Fin 3) :
    R.1 0 j * R.1 0 j + R.1 1 j * R.1 1 j + R.1 2 j * R.1 2 j = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 R.2).1
  have e := congrFun (congrFun h j) j
  simpa [Matrix.mul_apply, Fin.sum_univ_three] using e

/-- Two different columns of a turn of space are at right angles. -/
theorem so3_col_off (R : SO3) (i j : Fin 3) (hij : i ≠ j) :
    R.1 0 i * R.1 0 j + R.1 1 i * R.1 1 j + R.1 2 i * R.1 2 j = 0 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 R.2).1
  have e := congrFun (congrFun h i) j
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_ne hij] using e

/-- Entry (0, 0) of a turn of space equals its own cofactor. -/
theorem so3_cof_00 (R : SO3) : R.1 0 0 = R.1 1 1 * R.1 2 2 - R.1 1 2 * R.1 2 1 := by
  have e := congrFun (congrFun (so3_transpose_eq_adjugate R) 0) 0
  rw [Matrix.adjugate_fin_three] at e
  exact e

/-- Entry (1, 0) of a turn of space equals its own cofactor. -/
theorem so3_cof_01 (R : SO3) : R.1 1 0 = -(R.1 0 1 * R.1 2 2) + R.1 0 2 * R.1 2 1 := by
  have e := congrFun (congrFun (so3_transpose_eq_adjugate R) 0) 1
  rw [Matrix.adjugate_fin_three] at e
  exact e

/-- Entry (2, 0) of a turn of space equals its own cofactor. -/
theorem so3_cof_02 (R : SO3) : R.1 2 0 = R.1 0 1 * R.1 1 2 - R.1 0 2 * R.1 1 1 := by
  have e := congrFun (congrFun (so3_transpose_eq_adjugate R) 0) 2
  rw [Matrix.adjugate_fin_three] at e
  exact e

/-- Entry (0, 1) of a turn of space equals its own cofactor. -/
theorem so3_cof_10 (R : SO3) : R.1 0 1 = -(R.1 1 0 * R.1 2 2) + R.1 1 2 * R.1 2 0 := by
  have e := congrFun (congrFun (so3_transpose_eq_adjugate R) 1) 0
  rw [Matrix.adjugate_fin_three] at e
  exact e

/-- Entry (1, 1) of a turn of space equals its own cofactor. -/
theorem so3_cof_11 (R : SO3) : R.1 1 1 = R.1 0 0 * R.1 2 2 - R.1 0 2 * R.1 2 0 := by
  have e := congrFun (congrFun (so3_transpose_eq_adjugate R) 1) 1
  rw [Matrix.adjugate_fin_three] at e
  exact e

/-- Entry (2, 1) of a turn of space equals its own cofactor. -/
theorem so3_cof_12 (R : SO3) : R.1 2 1 = -(R.1 0 0 * R.1 1 2) + R.1 0 2 * R.1 1 0 := by
  have e := congrFun (congrFun (so3_transpose_eq_adjugate R) 1) 2
  rw [Matrix.adjugate_fin_three] at e
  exact e

/-- Entry (0, 2) of a turn of space equals its own cofactor. -/
theorem so3_cof_20 (R : SO3) : R.1 0 2 = R.1 1 0 * R.1 2 1 - R.1 1 1 * R.1 2 0 := by
  have e := congrFun (congrFun (so3_transpose_eq_adjugate R) 2) 0
  rw [Matrix.adjugate_fin_three] at e
  exact e

/-- Entry (1, 2) of a turn of space equals its own cofactor. -/
theorem so3_cof_21 (R : SO3) : R.1 1 2 = -(R.1 0 0 * R.1 2 1) + R.1 0 1 * R.1 2 0 := by
  have e := congrFun (congrFun (so3_transpose_eq_adjugate R) 2) 1
  rw [Matrix.adjugate_fin_three] at e
  exact e

/-- Entry (2, 2) of a turn of space equals its own cofactor. -/
theorem so3_cof_22 (R : SO3) : R.1 2 2 = R.1 0 0 * R.1 1 1 - R.1 0 1 * R.1 1 0 := by
  have e := congrFun (congrFun (so3_transpose_eq_adjugate R) 2) 2
  rw [Matrix.adjugate_fin_three] at e
  exact e

/-- A positive number has a real `t` with `4 t t p = 1`. -/
theorem exists_scale (p : ℝ) (hp : 0 < p) : ∃ t : ℝ, 4 * (t * t) * p = 1 := by
  have hs : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp.le
  have h2 : 2 * Real.sqrt p * (2 * Real.sqrt p)⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 hp).ne')
  refine ⟨(2 * Real.sqrt p)⁻¹, ?_⟩
  linear_combination (-(4 * ((2 * Real.sqrt p)⁻¹ * (2 * Real.sqrt p)⁻¹))) * hs +
    (2 * Real.sqrt p * (2 * Real.sqrt p)⁻¹ + 1) * h2

/-- Four numbers whose ten pairwise products are the right combinations of the entries of `R`
have `rotQ` equal to `R` and unit square sum. -/
theorem rotQ_of_products (R : Matrix (Fin 3) (Fin 3) ℝ) (a b c d : ℝ)
    (haa : 4 * (a * a) = 1 + R 0 0 + R 1 1 + R 2 2)
    (hbb : 4 * (b * b) = 1 - R 0 0 - R 1 1 + R 2 2)
    (hcc : 4 * (c * c) = 1 - R 0 0 + R 1 1 - R 2 2)
    (hdd : 4 * (d * d) = 1 + R 0 0 - R 1 1 - R 2 2)
    (hab : 4 * (a * b) = R 0 1 - R 1 0) (hac : 4 * (a * c) = R 2 0 - R 0 2)
    (had : 4 * (a * d) = R 1 2 - R 2 1) (hbc : 4 * (b * c) = R 1 2 + R 2 1)
    (hbd : 4 * (b * d) = R 0 2 + R 2 0) (hcd : 4 * (c * d) = R 0 1 + R 1 0) :
    rotQ a b c d = R ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by
  refine ⟨mat3_ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · change a ^ 2 + d ^ 2 - c ^ 2 - b ^ 2 = R 0 0
    linear_combination (haa + hdd - hcc - hbb) / 4
  · change 2 * (d * c + a * b) = R 0 1
    linear_combination (hcd + hab) / 2
  · change 2 * (d * b - a * c) = R 0 2
    linear_combination (hbd - hac) / 2
  · change 2 * (d * c - a * b) = R 1 0
    linear_combination (hcd - hab) / 2
  · change a ^ 2 - d ^ 2 + c ^ 2 - b ^ 2 = R 1 1
    linear_combination (haa - hdd + hcc - hbb) / 4
  · change 2 * (c * b + a * d) = R 1 2
    linear_combination (hbc + had) / 2
  · change 2 * (d * b + a * c) = R 2 0
    linear_combination (hbd + hac) / 2
  · change 2 * (c * b - a * d) = R 2 1
    linear_combination (hbc - had) / 2
  · change a ^ 2 - d ^ 2 - c ^ 2 + b ^ 2 = R 2 2
    linear_combination (haa - hdd - hcc + hbb) / 4
  · linear_combination (haa + hbb + hcc + hdd) / 4

/-- The same with a pivot: four numbers `pa pb pc pd` whose pairwise products are `p0` times the
right combinations, scaled by `t` with `4 t t p0 = 1`. -/
theorem quat_of_pivot (R : Matrix (Fin 3) (Fin 3) ℝ) (p0 t pa pb pc pd : ℝ)
    (ht : 4 * (t * t) * p0 = 1)
    (haa : pa * pa = p0 * (1 + R 0 0 + R 1 1 + R 2 2))
    (hbb : pb * pb = p0 * (1 - R 0 0 - R 1 1 + R 2 2))
    (hcc : pc * pc = p0 * (1 - R 0 0 + R 1 1 - R 2 2))
    (hdd : pd * pd = p0 * (1 + R 0 0 - R 1 1 - R 2 2))
    (hab : pa * pb = p0 * (R 0 1 - R 1 0)) (hac : pa * pc = p0 * (R 2 0 - R 0 2))
    (had : pa * pd = p0 * (R 1 2 - R 2 1)) (hbc : pb * pc = p0 * (R 1 2 + R 2 1))
    (hbd : pb * pd = p0 * (R 0 2 + R 2 0)) (hcd : pc * pd = p0 * (R 0 1 + R 1 0)) :
    rotQ (t * pa) (t * pb) (t * pc) (t * pd) = R ∧
      (t * pa) ^ 2 + (t * pb) ^ 2 + (t * pc) ^ 2 + (t * pd) ^ 2 = 1 := by
  apply rotQ_of_products
  · linear_combination (4 * (t * t)) * haa + (1 + R 0 0 + R 1 1 + R 2 2) * ht
  · linear_combination (4 * (t * t)) * hbb + (1 - R 0 0 - R 1 1 + R 2 2) * ht
  · linear_combination (4 * (t * t)) * hcc + (1 - R 0 0 + R 1 1 - R 2 2) * ht
  · linear_combination (4 * (t * t)) * hdd + (1 + R 0 0 - R 1 1 - R 2 2) * ht
  · linear_combination (4 * (t * t)) * hab + (R 0 1 - R 1 0) * ht
  · linear_combination (4 * (t * t)) * hac + (R 2 0 - R 0 2) * ht
  · linear_combination (4 * (t * t)) * had + (R 1 2 - R 2 1) * ht
  · linear_combination (4 * (t * t)) * hbc + (R 1 2 + R 2 1) * ht
  · linear_combination (4 * (t * t)) * hbd + (R 0 2 + R 2 0) * ht
  · linear_combination (4 * (t * t)) * hcd + (R 0 1 + R 1 0) * ht

/-- If the diagonal entry `1 + R00 + R11 + R22` of the array `K` is positive, the turn of space `R` is
`rotQ` of four numbers of unit square sum, read off from the row of `K` through that entry. -/
theorem exists_quat_chartA (R : SO3) (hp : 0 < 1 + R.1 0 0 + R.1 1 1 + R.1 2 2) :
    ∃ a b c d : ℝ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 ∧ rotQ a b c d = R.1 := by
  obtain ⟨t, ht⟩ := exists_scale _ hp
  have h := quat_of_pivot R.1 (1 + R.1 0 0 + R.1 1 1 + R.1 2 2) t (1 + R.1 0 0 + R.1 1 1 + R.1 2 2) (R.1 0 1 - R.1 1 0)
    (R.1 2 0 - R.1 0 2) (R.1 1 2 - R.1 2 1) ht
    (by ring)
    (by linear_combination (-1 : ℝ) * so3_row_diag R 2 + (1 : ℝ) * so3_col_diag R 0 + (1 : ℝ) * so3_col_diag R 1 + (-2 : ℝ) * so3_cof_22 R)
    (by linear_combination (1 : ℝ) * so3_row_diag R 0 + (1 : ℝ) * so3_row_diag R 2 + (-1 : ℝ) * so3_col_diag R 1 + (-2 : ℝ) * so3_cof_11 R)
    (by linear_combination (1 : ℝ) * so3_row_diag R 1 + (1 : ℝ) * so3_row_diag R 2 + (-1 : ℝ) * so3_col_diag R 0 + (-2 : ℝ) * so3_cof_00 R)
    (by ring)
    (by ring)
    (by ring)
    (by linear_combination (-1 : ℝ) * so3_row_off R 1 2 (by decide) + (-1 : ℝ) * so3_col_off R 1 2 (by decide) + (-1 : ℝ) * so3_cof_12 R + (-1 : ℝ) * so3_cof_21 R)
    (by linear_combination (-1 : ℝ) * so3_row_off R 0 2 (by decide) + (-1 : ℝ) * so3_col_off R 0 2 (by decide) + (-1 : ℝ) * so3_cof_02 R + (-1 : ℝ) * so3_cof_20 R)
    (by linear_combination (-1 : ℝ) * so3_row_off R 0 1 (by decide) + (-1 : ℝ) * so3_col_off R 0 1 (by decide) + (-1 : ℝ) * so3_cof_01 R + (-1 : ℝ) * so3_cof_10 R)
  exact ⟨_, _, _, _, h.2, h.1⟩

/-- If the diagonal entry `1 - R00 - R11 + R22` of the array `K` is positive, the turn of space `R` is
`rotQ` of four numbers of unit square sum, read off from the row of `K` through that entry. -/
theorem exists_quat_chartB (R : SO3) (hp : 0 < 1 - R.1 0 0 - R.1 1 1 + R.1 2 2) :
    ∃ a b c d : ℝ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 ∧ rotQ a b c d = R.1 := by
  obtain ⟨t, ht⟩ := exists_scale _ hp
  have h := quat_of_pivot R.1 (1 - R.1 0 0 - R.1 1 1 + R.1 2 2) t (R.1 0 1 - R.1 1 0) (1 - R.1 0 0 - R.1 1 1 + R.1 2 2)
    (R.1 1 2 + R.1 2 1) (R.1 0 2 + R.1 2 0) ht
    (by linear_combination (-1 : ℝ) * so3_row_diag R 2 + (1 : ℝ) * so3_col_diag R 0 + (1 : ℝ) * so3_col_diag R 1 + (-2 : ℝ) * so3_cof_22 R)
    (by ring)
    (by linear_combination (1 : ℝ) * so3_row_diag R 1 + (1 : ℝ) * so3_row_diag R 2 + (-1 : ℝ) * so3_col_diag R 0 + (2 : ℝ) * so3_cof_00 R)
    (by linear_combination (1 : ℝ) * so3_row_diag R 0 + (1 : ℝ) * so3_row_diag R 2 + (-1 : ℝ) * so3_col_diag R 1 + (2 : ℝ) * so3_cof_11 R)
    (by ring)
    (by linear_combination (1 : ℝ) * so3_row_off R 0 2 (by decide) + (-1 : ℝ) * so3_col_off R 0 2 (by decide) + (-1 : ℝ) * so3_cof_02 R + (1 : ℝ) * so3_cof_20 R)
    (by linear_combination (-1 : ℝ) * so3_row_off R 1 2 (by decide) + (1 : ℝ) * so3_col_off R 1 2 (by decide) + (1 : ℝ) * so3_cof_12 R + (-1 : ℝ) * so3_cof_21 R)
    (by ring)
    (by ring)
    (by linear_combination (1 : ℝ) * so3_row_off R 0 1 (by decide) + (1 : ℝ) * so3_col_off R 0 1 (by decide) + (-1 : ℝ) * so3_cof_01 R + (-1 : ℝ) * so3_cof_10 R)
  exact ⟨_, _, _, _, h.2, h.1⟩

/-- If the diagonal entry `1 - R00 + R11 - R22` of the array `K` is positive, the turn of space `R` is
`rotQ` of four numbers of unit square sum, read off from the row of `K` through that entry. -/
theorem exists_quat_chartC (R : SO3) (hp : 0 < 1 - R.1 0 0 + R.1 1 1 - R.1 2 2) :
    ∃ a b c d : ℝ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 ∧ rotQ a b c d = R.1 := by
  obtain ⟨t, ht⟩ := exists_scale _ hp
  have h := quat_of_pivot R.1 (1 - R.1 0 0 + R.1 1 1 - R.1 2 2) t (R.1 2 0 - R.1 0 2) (R.1 1 2 + R.1 2 1)
    (1 - R.1 0 0 + R.1 1 1 - R.1 2 2) (R.1 0 1 + R.1 1 0) ht
    (by linear_combination (1 : ℝ) * so3_row_diag R 0 + (1 : ℝ) * so3_row_diag R 2 + (-1 : ℝ) * so3_col_diag R 1 + (-2 : ℝ) * so3_cof_11 R)
    (by linear_combination (1 : ℝ) * so3_row_diag R 1 + (1 : ℝ) * so3_row_diag R 2 + (-1 : ℝ) * so3_col_diag R 0 + (2 : ℝ) * so3_cof_00 R)
    (by ring)
    (by linear_combination (-1 : ℝ) * so3_row_diag R 2 + (1 : ℝ) * so3_col_diag R 0 + (1 : ℝ) * so3_col_diag R 1 + (2 : ℝ) * so3_cof_22 R)
    (by linear_combination (-1 : ℝ) * so3_row_off R 0 1 (by decide) + (1 : ℝ) * so3_col_off R 0 1 (by decide) + (1 : ℝ) * so3_cof_01 R + (-1 : ℝ) * so3_cof_10 R)
    (by ring)
    (by linear_combination (1 : ℝ) * so3_row_off R 1 2 (by decide) + (-1 : ℝ) * so3_col_off R 1 2 (by decide) + (1 : ℝ) * so3_cof_12 R + (-1 : ℝ) * so3_cof_21 R)
    (by ring)
    (by linear_combination (1 : ℝ) * so3_row_off R 0 2 (by decide) + (1 : ℝ) * so3_col_off R 0 2 (by decide) + (-1 : ℝ) * so3_cof_02 R + (-1 : ℝ) * so3_cof_20 R)
    (by ring)
  exact ⟨_, _, _, _, h.2, h.1⟩

/-- If the diagonal entry `1 + R00 - R11 - R22` of the array `K` is positive, the turn of space `R` is
`rotQ` of four numbers of unit square sum, read off from the row of `K` through that entry. -/
theorem exists_quat_chartD (R : SO3) (hp : 0 < 1 + R.1 0 0 - R.1 1 1 - R.1 2 2) :
    ∃ a b c d : ℝ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 ∧ rotQ a b c d = R.1 := by
  obtain ⟨t, ht⟩ := exists_scale _ hp
  have h := quat_of_pivot R.1 (1 + R.1 0 0 - R.1 1 1 - R.1 2 2) t (R.1 1 2 - R.1 2 1) (R.1 0 2 + R.1 2 0)
    (R.1 0 1 + R.1 1 0) (1 + R.1 0 0 - R.1 1 1 - R.1 2 2) ht
    (by linear_combination (1 : ℝ) * so3_row_diag R 1 + (1 : ℝ) * so3_row_diag R 2 + (-1 : ℝ) * so3_col_diag R 0 + (-2 : ℝ) * so3_cof_00 R)
    (by linear_combination (1 : ℝ) * so3_row_diag R 0 + (1 : ℝ) * so3_row_diag R 2 + (-1 : ℝ) * so3_col_diag R 1 + (2 : ℝ) * so3_cof_11 R)
    (by linear_combination (-1 : ℝ) * so3_row_diag R 2 + (1 : ℝ) * so3_col_diag R 0 + (1 : ℝ) * so3_col_diag R 1 + (2 : ℝ) * so3_cof_22 R)
    (by ring)
    (by linear_combination (1 : ℝ) * so3_row_off R 0 1 (by decide) + (-1 : ℝ) * so3_col_off R 0 1 (by decide) + (1 : ℝ) * so3_cof_01 R + (-1 : ℝ) * so3_cof_10 R)
    (by linear_combination (-1 : ℝ) * so3_row_off R 0 2 (by decide) + (1 : ℝ) * so3_col_off R 0 2 (by decide) + (-1 : ℝ) * so3_cof_02 R + (1 : ℝ) * so3_cof_20 R)
    (by ring)
    (by linear_combination (1 : ℝ) * so3_row_off R 1 2 (by decide) + (1 : ℝ) * so3_col_off R 1 2 (by decide) + (-1 : ℝ) * so3_cof_12 R + (-1 : ℝ) * so3_cof_21 R)
    (by ring)
    (by ring)
  exact ⟨_, _, _, _, h.2, h.1⟩

/-- Every turn of space is `rotQ` of four numbers of unit square sum. -/
theorem exists_quat (R : SO3) :
    ∃ a b c d : ℝ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 ∧ rotQ a b c d = R.1 := by
  by_cases hA : 0 < 1 + R.1 0 0 + R.1 1 1 + R.1 2 2
  · exact exists_quat_chartA R hA
  · by_cases hB : 0 < 1 - R.1 0 0 - R.1 1 1 + R.1 2 2
    · exact exists_quat_chartB R hB
    · by_cases hC : 0 < 1 - R.1 0 0 + R.1 1 1 - R.1 2 2
      · exact exists_quat_chartC R hC
      · exact exists_quat_chartD R (by linarith)

/-- Every turn of space is the turn of some matrix of SU(2): the map is onto. Together with
`cover_eq_iff`, every turn of space has exactly two lifts, `U` and `-U`. -/
theorem cover_surjective : Function.Surjective cover := by
  intro R
  obtain ⟨a, b, c, d, hn, hR⟩ := exists_quat R
  exact ⟨⟨quatMat a b c d, quatMat_mem a b c d hn⟩, Subtype.ext hR⟩

/-- A matrix of SU(2) is never equal to its own negative: the two lifts of a turn are different. -/
theorem su2_ne_neg (U : SU2) : U.1 ≠ -U.1 := by
  intro h
  have h00 : U.1 0 0 = 0 := self_eq_neg.1 (congrFun (congrFun h 0) 0)
  have h01 : U.1 0 1 = 0 := self_eq_neg.1 (congrFun (congrFun h 0) 1)
  have hn := su2_norm U
  rw [h00, h01] at hn
  norm_num at hn

/-- Every turn of space has exactly two lifts to SU(2): some `U` and `-U`, and these two differ. -/
theorem two_lifts (R : SO3) :
    ∃ U : SU2, cover U = R ∧ U.1 ≠ -U.1 ∧
      ∀ V : SU2, cover V = R ↔ V.1 = U.1 ∨ V.1 = -U.1 := by
  obtain ⟨U, hU⟩ := cover_surjective R
  refine ⟨U, hU, su2_ne_neg U, fun V => ?_⟩
  rw [← hU]
  exact ⟨fun h => (cover_eq_iff U V).1 h.symm, fun h => ((cover_eq_iff U V).2 h).symm⟩

/-- The two half turns of space commute, although their lifts anticommute. -/
theorem cover_sI_sK_comm : cover sI * cover sK = cover sK * cover sI := by
  rw [← map_mul, ← map_mul, sI_mul_sK, map_mul, cover_negOne, one_mul]

/-! #### Turns about an axis -/

/-- The two-amplitude matrix of a turn about an axis, in four-number form. -/
theorem turnMat_eq_quatMat (a : Fin 3 → ℝ) (t : ℝ) :
    turnMat a t = quatMat (Real.cos (t / 2)) (-(Real.sin (t / 2) * a 2))
      (-(Real.sin (t / 2) * a 1)) (-(Real.sin (t / 2) * a 0)) := by
  refine mat2_ext _ _ ?_ ?_ ?_ ?_ <;> apply Complex.ext <;>
    simp [turnMat, pauliVec, pauliX, pauliY, pauliZ, quatMat, -Complex.ofReal_cos,
      -Complex.ofReal_sin]

/-- The two-amplitude matrix of a turn about a unit axis lies in SU(2). -/
theorem turnMat_mem (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (t : ℝ) :
    turnMat a t ∈ SU2 := by
  rw [turnMat_eq_quatMat]
  apply quatMat_mem
  linear_combination Real.cos_sq_add_sin_sq (t / 2) + (Real.sin (t / 2)) ^ 2 * ha

/-- The lift to SU(2) of the turn by the angle `t` about the unit axis `a`. -/
noncomputable def turn (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (t : ℝ) : SU2 :=
  ⟨turnMat a t, turnMat_mem a ha t⟩

/-- A full turn about ANY unit axis is lifted to minus the unit matrix, not to the unit matrix. -/
theorem turn_two_pi (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    turn a ha (2 * Real.pi) = negOne := by
  apply Subtype.ext
  change turnMat a (2 * Real.pi) = quatMat (-1) 0 0 0
  have h : 2 * Real.pi / 2 = Real.pi := by ring
  rw [turnMat_eq_quatMat, h, Real.cos_pi, Real.sin_pi]
  norm_num

/-- The exponential of `i x` for a real `x` has real part `cos x` and imaginary part `sin x`. -/
theorem cexp_ofReal_mul_I (x : ℝ) : cexp ((x : ℂ) * I) = ⟨Real.cos x, Real.sin x⟩ :=
  Complex.ext (Complex.exp_ofReal_mul_I_re x) (Complex.exp_ofReal_mul_I_im x)

/-- The lift of the turn by `t` about the third axis is diagonal, with the two phases
`exp (-i t/2)` and `exp (i t/2)`. -/
theorem turnMat_z (t : ℝ) :
    turnMat ![0, 0, 1] t =
      Matrix.diagonal ![cexp (-((t : ℂ) / 2) * I), cexp ((t : ℂ) / 2 * I)] := by
  have h1 : -((t : ℂ) / 2) * I = ((-(t / 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  have h2 : (t : ℂ) / 2 * I = ((t / 2 : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h1, h2, cexp_ofReal_mul_I, cexp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  refine mat2_ext _ _ ?_ ?_ ?_ ?_ <;> apply Complex.ext <;>
    simp [turnMat, pauliVec, pauliX, pauliY, pauliZ, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Turns about one axis compose by adding their angles, already at the level of the lifts. -/
theorem turn_add (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (s t : ℝ) :
    turn a ha (s + t) = turn a ha s * turn a ha t := by
  apply Subtype.ext
  change turnMat a (s + t) = turnMat a s * turnMat a t
  have h : (s + t) / 2 = s / 2 + t / 2 := by ring
  rw [turnMat_eq_quatMat, turnMat_eq_quatMat, turnMat_eq_quatMat, quatMat_mul, h, Real.cos_add,
    Real.sin_add]
  congr 1 <;>
    first | ring1 | linear_combination (Real.sin (s / 2) * Real.sin (t / 2)) * ha

/-- The turn of space of the lift `turn a ha t` is the turn by the angle `t` about the unit axis
`a`, in its usual closed form (cosine times the unit matrix, plus sine times the cross product
with `a`, plus one minus cosine times the projection on `a`). -/
theorem cover_turn (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (t : ℝ) :
    (cover (turn a ha t)).1 =
      !![Real.cos t + (1 - Real.cos t) * a 0 ^ 2,
          (1 - Real.cos t) * (a 0 * a 1) - Real.sin t * a 2,
          (1 - Real.cos t) * (a 0 * a 2) + Real.sin t * a 1;
        (1 - Real.cos t) * (a 1 * a 0) + Real.sin t * a 2,
          Real.cos t + (1 - Real.cos t) * a 1 ^ 2,
          (1 - Real.cos t) * (a 1 * a 2) - Real.sin t * a 0;
        (1 - Real.cos t) * (a 2 * a 0) - Real.sin t * a 1,
          (1 - Real.cos t) * (a 2 * a 1) + Real.sin t * a 0,
          Real.cos t + (1 - Real.cos t) * a 2 ^ 2] := by
  have hc : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    congr 1
    ring
  have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have hP := Real.cos_sq_add_sin_sq (t / 2)
  rw [hc, hs]
  change rotOf (turnMat a t) = _
  rw [turnMat_eq_quatMat, rotOf_quatMat]
  refine mat3_ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [rotQ]
    linear_combination (2 * a 0 ^ 2 - 1) * hP - Real.sin (t / 2) ^ 2 * ha
  · simp [rotQ]
    linear_combination (2 * a 0 * a 1) * hP
  · simp [rotQ]
    linear_combination (2 * a 0 * a 2) * hP
  · simp [rotQ]
    linear_combination (2 * a 1 * a 0) * hP
  · simp [rotQ]
    linear_combination (2 * a 1 ^ 2 - 1) * hP - Real.sin (t / 2) ^ 2 * ha
  · simp [rotQ]
    linear_combination (2 * a 1 * a 2) * hP
  · simp [rotQ]
    linear_combination (2 * a 2 * a 0) * hP
  · simp [rotQ]
    linear_combination (2 * a 2 * a 1) * hP
  · simp [rotQ]
    linear_combination (2 * a 2 ^ 2 - 1) * hP - Real.sin (t / 2) ^ 2 * ha

/-- The third coordinate axis has unit length. -/
theorem axisZ_unit : (![0, 0, 1] : Fin 3 → ℝ) 0 ^ 2 + (![0, 0, 1] : Fin 3 → ℝ) 1 ^ 2 +
    (![0, 0, 1] : Fin 3 → ℝ) 2 ^ 2 = 1 := by
  simp

/-- The turn of space of the lift of the turn by `t` about the third axis: the plane of the first
two axes is turned by `t`, the third axis is kept. -/
theorem cover_turn_z (t : ℝ) :
    (cover (turn ![0, 0, 1] axisZ_unit t)).1 =
      !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1] := by
  rw [cover_turn]
  refine mat3_ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-! ### Part C1: the product action, its unitarity, and the count-only subspace -/

open scoped Matrix

/-- An entry of the product matrix is the product over the sites of the entries of `M`. -/
theorem kron_apply (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (s t : Cfg n) :
    kron n M s t = ∏ i, M (s i) (t i) := rfl

/-- The product action is multiplicative: the product matrix of `M * N` is the product of the
product matrices. -/
theorem kron_mul (n : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    kron n (M * N) = kron n M * kron n N := by
  ext s t
  simp only [kron_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Fintype.sum_congr _ _ (fun u => Finset.prod_mul_distrib)

/-- The product matrix of the identity is the identity. -/
theorem kron_one (n : ℕ) : kron n 1 = 1 := by
  ext s t
  rw [kron_apply]
  simp only [Matrix.one_apply]
  rw [Fintype.prod_ite_zero]
  simp only [Finset.prod_const_one, funext_iff]

/-- The product matrix of the conjugate transpose is the conjugate transpose of the product
matrix. -/
theorem kron_conjTranspose (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron n M)ᴴ = kron n Mᴴ := by
  ext s t
  rw [Matrix.conjTranspose_apply, kron_apply, kron_apply, star_prod]
  rfl

/-- Scaling the 2 by 2 matrix by `c` scales its `n`-fold product matrix by `c ^ n`. -/
theorem kron_smul (n : ℕ) (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    kron n (c • M) = c ^ n • kron n M := by
  ext s t
  rw [Matrix.smul_apply, kron_apply, kron_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The product matrix of a diagonal matrix is diagonal, with the product of the diagonal
entries picked by the configuration. -/
theorem kron_diagonal (n : ℕ) (d : Fin 2 → ℂ) :
    kron n (Matrix.diagonal d) = Matrix.diagonal (fun s : Cfg n => ∏ i, d (s i)) := by
  ext s t
  rw [kron_apply, Matrix.diagonal_apply]
  simp only [Matrix.diagonal_apply]
  rw [Fintype.prod_ite_zero]
  by_cases h : s = t
  · rw [if_pos h, if_pos (fun i => congrFun h i)]
  · rw [if_neg h, if_neg (fun h' => h (funext h'))]

/-- The coordinates of the image under the product action are the product matrix applied to the
coordinates. -/
theorem kronLin_repr_fun {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : H) :
    (⇑(B.repr (kronLin B M x)) : Cfg n → ℂ) = kron n M *ᵥ ⇑(B.repr x) := by
  rw [kronLin, Matrix.toLin_apply, B.repr_sum_self]

/-- The coordinate of the image under the product action at the configuration `s`. -/
theorem kronLin_repr {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : H) (s : Cfg n) :
    B.repr (kronLin B M x) s = ∑ t, (∏ i, M (s i) (t i)) * B.repr x t := by
  rw [kronLin_repr_fun]
  rfl

/-- The product action is multiplicative. -/
theorem kronLin_mul {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (M N : Matrix (Fin 2) (Fin 2) ℂ) (x : H) :
    kronLin B (M * N) x = kronLin B M (kronLin B N x) := by
  rw [kronLin, kron_mul, Matrix.toLin_mul_apply B B B]
  rfl

/-- The product action of the identity matrix is the identity. -/
theorem kronLin_one {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (x : H) : kronLin B 1 x = x := by
  rw [kronLin, kron_one, Matrix.toLin_one]
  rfl

/-- Scaling the 2 by 2 matrix by `c` scales its `n`-fold product action by `c ^ n`. -/
theorem kronLin_smul {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : H) :
    kronLin B (c • M) x = c ^ n • kronLin B M x := by
  rw [kronLin, kron_smul, map_smul]
  rfl

/-- The product action of `-M` is `(-1) ^ n` times the product action of `M`: for odd `n` the
two matrices `M` and `-M` act with opposite signs, for even `n` they act alike. -/
theorem kronLin_neg {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : H) :
    kronLin B (-M) x = (-1 : ℂ) ^ n • kronLin B M x := by
  rw [← kronLin_smul B (-1 : ℂ) M x, neg_one_smul]

/-- The inner product in coordinates along an orthonormal basis. -/
theorem inner_eq_sum_repr {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (hB : Orthonormal ℂ B) (x y : H) :
    ⟪x, y⟫_ℂ = ∑ s, conj (B.repr x s) * B.repr y s := by
  conv_lhs => rw [← B.sum_repr x, ← B.sum_repr y]
  exact hB.inner_sum (fun s => B.repr x s) (fun s => B.repr y s) Finset.univ

/-- Unitarity of the product action: when the basis is orthonormal and `M` is unitary
(`Mᴴ * M = 1`), the `n`-fold product action of `M` keeps every inner product. -/
theorem kronLin_inner {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (hB : Orthonormal ℂ B) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : Mᴴ * M = 1) (x y : H) :
    ⟪kronLin B M x, kronLin B M y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hK : (kron n M)ᴴ * kron n M = 1 := by
    rw [kron_conjTranspose, ← kron_mul, hM, kron_one]
  rw [inner_eq_sum_repr B hB, inner_eq_sum_repr B hB]
  change star (⇑(B.repr (kronLin B M x)) : Cfg n → ℂ) ⬝ᵥ ⇑(B.repr (kronLin B M y))
    = star (⇑(B.repr x) : Cfg n → ℂ) ⬝ᵥ ⇑(B.repr y)
  rw [kronLin_repr_fun, kronLin_repr_fun, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, hK, Matrix.vecMul_one]

/-- The coordinate of `symOf B F` at a configuration is `F` of its count. -/
theorem symOf_repr {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (F : ℕ → ℂ) (s : Cfg n) :
    B.repr (symOf B F) s = F (cnt s) := by
  rw [symOf, B.repr_sum_self]

/-- Every `symOf B F` lies in the count-only subspace. -/
theorem symOf_mem {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (F : ℕ → ℂ) : symOf B F ∈ Wsym B :=
  Submodule.subset_span ⟨F, rfl⟩

/-- The count of a configuration of `n` sites is at most `n`. -/
theorem cnt_le {n : ℕ} (s : Cfg n) : cnt s ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- The configuration whose first `k` sites hold 1 has count `k`, for `k ≤ n`. -/
theorem cnt_canon (n k : ℕ) (hk : k ≤ n) : cnt (canon n k) = k := by
  have h1 : (Finset.univ.filter fun i : Fin n => canon n k i = 1)
      = Finset.univ.filter fun i : Fin n => (i : ℕ) < k := by
    refine Finset.filter_congr (fun i _ => ?_)
    by_cases h : (i : ℕ) < k
    · simp [canon, h]
    · simp [canon, h]
  rw [cnt, h1, ← Fintype.card_subtype, Fintype.card_fin_lt_of_le hk]

/-- In the count-only subspace the coordinates at two configurations of equal count agree. -/
theorem repr_eq_of_mem_Wsym {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (x : H) (hx : x ∈ Wsym B) (s t : Cfg n)
    (h : cnt s = cnt t) : B.repr x s = B.repr x t := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨F, hF⟩ := hy
    rw [← hF, symOf_repr, symOf_repr, h]
  | zero => simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  | add y z _ _ ihy ihz => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ihy, ihz]
  | smul c y _ ih => rw [map_smul, Finsupp.smul_apply, Finsupp.smul_apply, ih]

/-- A vector whose coordinates depend on the configuration only through its count is the
`symOf` of its coordinates at the configurations `canon n k`. -/
theorem eq_symOf_of_repr {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (x : H)
    (h : ∀ s t : Cfg n, cnt s = cnt t → B.repr x s = B.repr x t) :
    x = symOf B (fun k => B.repr x (canon n k)) := by
  apply B.ext_elem
  intro s
  rw [symOf_repr]
  exact h s (canon n (cnt s)) (cnt_canon n (cnt s) (cnt_le s)).symm

/-- Membership in the count-only subspace by coordinates: the coordinates at two configurations
of equal count agree. -/
theorem mem_Wsym_iff_repr {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (x : H) :
    x ∈ Wsym B ↔ ∀ s t : Cfg n, cnt s = cnt t → B.repr x s = B.repr x t := by
  constructor
  · intro hx s t h
    exact repr_eq_of_mem_Wsym B x hx s t h
  · intro h
    rw [eq_symOf_of_repr B x h]
    exact symOf_mem B _

/-- The count-only subspace is exactly the set of the vectors `symOf B F`. -/
theorem mem_Wsym_iff {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (x : H) :
    x ∈ Wsym B ↔ ∃ F : ℕ → ℂ, x = symOf B F := by
  constructor
  · intro hx
    exact ⟨_, eq_symOf_of_repr B x (repr_eq_of_mem_Wsym B x hx)⟩
  · intro h
    obtain ⟨F, hF⟩ := h
    rw [hF]
    exact symOf_mem B F

/-- Two values in `Fin 2` that are 1 together are equal. -/
theorem fin2_eq_of_one_iff (a b : Fin 2) (h : a = 1 ↔ b = 1) : a = b := by
  revert a b
  decide

/-- Two configurations of equal count differ by a reordering of the sites. -/
theorem exists_perm_of_cnt_eq {n : ℕ} (s s' : Cfg n) (h : cnt s = cnt s') :
    ∃ π : Equiv.Perm (Fin n), ∀ i, s' i = s (π i) := by
  have hcard : Fintype.card {i : Fin n // s' i = 1} = Fintype.card {i : Fin n // s i = 1} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h.symm
  refine ⟨(Fintype.equivOfCardEq hcard).extendSubtype, fun i => ?_⟩
  apply fin2_eq_of_one_iff
  constructor
  · intro hi
    exact (Fintype.equivOfCardEq hcard).extendSubtype_mem i hi
  · intro hi
    by_contra hni
    exact (Fintype.equivOfCardEq hcard).extendSubtype_not_mem i hni hi

/-- Reordering the sites does not change the count. -/
theorem cnt_comp_perm {n : ℕ} (u : Cfg n) (π : Equiv.Perm (Fin n)) :
    cnt (fun i => u (π i)) = cnt u := by
  unfold cnt
  exact Finset.card_equiv π (fun i => by simp)

/-- The count-only subspace is stable under the product action of every 2 by 2 matrix. -/
theorem kronLin_mem_Wsym {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : H) (hx : x ∈ Wsym B) :
    kronLin B M x ∈ Wsym B := by
  rw [mem_Wsym_iff_repr]
  intro s s' h
  obtain ⟨π, hπ⟩ := exists_perm_of_cnt_eq s s' h
  rw [kronLin_repr, kronLin_repr]
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))) _ _ (fun u => ?_)
  change (∏ i, M (s i) (u i)) * B.repr x u
    = (∏ i, M (s' i) (u (π i))) * B.repr x (fun i => u (π i))
  rw [repr_eq_of_mem_Wsym B x hx (fun i => u (π i)) u (cnt_comp_perm u π)]
  congr 1
  rw [← Equiv.prod_comp π (fun j => M (s j) (u j))]
  exact Fintype.prod_congr _ _ (fun i => by rw [hπ i])

/-- The coordinate of the `k`-th count vector at a configuration: 1 when its count is `k`,
else 0. -/
theorem dicke_repr {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (k : ℕ) (s : Cfg n) :
    B.repr (dicke B k) s = if cnt s = k then 1 else 0 := by
  rw [dicke, symOf_repr]

/-- The count vectors lie in the count-only subspace. -/
theorem dicke_mem {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (k : ℕ) : dicke B k ∈ Wsym B :=
  symOf_mem B _

/-- The `k`-th count vector is not zero, for `k ≤ n`. -/
theorem dicke_ne_zero {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (k : ℕ) (hk : k ≤ n) : dicke B k ≠ 0 := by
  intro h
  have h1 : B.repr (dicke B k) (canon n k) = 1 := by
    rw [dicke_repr, cnt_canon n k hk, if_pos rfl]
  rw [h, map_zero, Finsupp.zero_apply] at h1
  exact zero_ne_one h1

/-- Count vectors of different counts are orthogonal, when the basis is orthonormal. -/
theorem dicke_inner_eq_zero {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (hB : Orthonormal ℂ B) (k l : ℕ) (h : k ≠ l) :
    ⟪dicke B k, dicke B l⟫_ℂ = 0 := by
  rw [inner_eq_sum_repr B hB]
  refine Fintype.sum_eq_zero _ (fun s => ?_)
  rw [dicke_repr, dicke_repr]
  by_cases hs : cnt s = k
  · rw [if_neg (fun hl => h (hs.symm.trans hl)), mul_zero]
  · rw [if_neg hs, map_zero, zero_mul]

/-- Every `symOf B F` is the combination of the count vectors `0, ..., n` with the
coefficients `F k`. -/
theorem symOf_eq_sum_dicke {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (F : ℕ → ℂ) :
    symOf B F = ∑ k ∈ Finset.range (n + 1), F k • dicke B k := by
  apply B.ext_elem
  intro s
  rw [symOf_repr, map_sum, Finsupp.finset_sum_apply]
  simp only [map_smul, Finsupp.smul_apply, dicke_repr, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (cnt_le s)))]

/-- The count-only subspace is the span of the `n + 1` count vectors `0, ..., n`. -/
theorem Wsym_eq_span_dicke {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) :
    Wsym B = Submodule.span ℂ (Set.range fun k : Fin (n + 1) => dicke B (k : ℕ)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨F, hF⟩ := (mem_Wsym_iff B x).1 hx
    rw [hF, symOf_eq_sum_dicke]
    refine Submodule.sum_mem _ (fun k hk => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, Finset.mem_range.1 hk⟩, rfl⟩)
  · rw [Submodule.span_le]
    intro y hy
    obtain ⟨k, hk⟩ := hy
    rw [← hk]
    exact dicke_mem B k

/-- The `n + 1` count vectors `0, ..., n` are linearly independent. -/
theorem dicke_linearIndependent {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) :
    LinearIndependent ℂ (fun k : Fin (n + 1) => dicke B (k : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h1 : B.repr (∑ i : Fin (n + 1), g i • dicke B (i : ℕ)) (canon n (k : ℕ)) = 0 := by
    rw [hg, map_zero, Finsupp.zero_apply]
  rw [map_sum, Finsupp.finset_sum_apply] at h1
  simp only [map_smul, Finsupp.smul_apply, dicke_repr, cnt_canon n (k : ℕ) (Nat.lt_succ_iff.1 k.2),
    smul_eq_mul, mul_ite, mul_one, mul_zero, Fin.val_inj] at h1
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ k)] at h1
  exact h1

/-- The count-only subspace of `n` sites has dimension `n + 1`. -/
theorem finrank_Wsym {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) : Module.finrank ℂ (Wsym B) = n + 1 := by
  rw [Wsym_eq_span_dicke, finrank_span_eq_card (dicke_linearIndependent B), Fintype.card_fin]

/-- The product over the sites of the entries of `![a, b]` picked by a configuration:
`a` for each site holding 0 and `b` for each site holding 1. -/
theorem prod_vec_eq {n : ℕ} (a b : ℂ) (s : Cfg n) :
    ∏ i, (![a, b] : Fin 2 → ℂ) (s i) = a ^ (n - cnt s) * b ^ cnt s := by
  unfold cnt
  have h1 : ∀ j : Fin 2, (![a, b] : Fin 2 → ℂ) j = if j = 1 then b else a :=
    Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  have h2 : (Finset.univ.filter fun i : Fin n => ¬ s i = 1).card
      = n - (Finset.univ.filter fun i : Fin n => s i = 1).card := by
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => s i = 1)
    rw [Finset.card_univ, Fintype.card_fin] at h3
    omega
  simp only [h1]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, h2, mul_comm]

/-- The product action of a diagonal matrix on coordinates: the coordinate at a configuration
of count `k` is multiplied by `a ^ (n - k) * b ^ k`. So the whole space splits by count under
diagonal matrices. -/
theorem kronLin_diagonal_repr {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (a b : ℂ) (x : H) (s : Cfg n) :
    B.repr (kronLin B (Matrix.diagonal ![a, b]) x) s
      = (a ^ (n - cnt s) * b ^ cnt s) * B.repr x s := by
  rw [kronLin_repr_fun, kron_diagonal, Matrix.mulVec_diagonal, prod_vec_eq]

/-- The weight of the `k`-th count vector under a diagonal matrix: it is an eigenvector of the
product action of `diagonal ![a, b]` with eigenvalue `a ^ (n - k) * b ^ k`. -/
theorem kronLin_diagonal_dicke {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (a b : ℂ) (k : ℕ) :
    kronLin B (Matrix.diagonal ![a, b]) (dicke B k) = (a ^ (n - k) * b ^ k) • dicke B k := by
  apply B.ext_elem
  intro s
  rw [kronLin_diagonal_repr, map_smul, Finsupp.smul_apply, dicke_repr, smul_eq_mul]
  by_cases hs : cnt s = k
  · rw [if_pos hs, hs]
  · rw [if_neg hs, mul_zero, mul_zero]

/-! ### Part C2: generators of the product action, total spin, irreducibility -/

/-- The matrix, on configurations, of the sum over the sites of the 2 by 2 matrix `X` acting on
one site: the entry from `t` to `s` adds, over the sites `i` off which `s` and `t` agree, the
entry of `X` between the values at `i`. -/
noncomputable def genMat (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Cfg n) (Cfg n) ℂ :=
  Matrix.of fun s t => ∑ i, if ∀ j, j ≠ i → s j = t j then X (s i) (t i) else 0

/-- The sum over the sites of the 2 by 2 matrix `X` acting on one site, as a linear map of a
space with a basis labelled by configurations. -/
noncomputable def gen {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (X : Matrix (Fin 2) (Fin 2) ℂ) : H →ₗ[ℂ] H :=
  Matrix.toLin B B (genMat n X)

/-- A sum over the configurations that agree with `s` off the site `i` is a sum over the value
put at the site `i`. -/
theorem agreeOff_sum {n : ℕ} (s : Cfg n) (i : Fin n) (g : Cfg n → ℂ) :
    ∑ t : Cfg n, (if ∀ j, j ≠ i → s j = t j then g t else 0) =
      ∑ c : Fin 2, g (Function.update s i c) := by
  have himg : (Finset.univ.filter fun t : Cfg n => ∀ j, j ≠ i → s j = t j) =
      Finset.univ.image (Function.update s i) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨t i, funext fun j => ?_⟩
      by_cases hj : j = i
      · rw [hj, Function.update_self]
      · rw [Function.update_of_ne hj]
        exact h j hj
    · intro h j hj
      obtain ⟨c, hc⟩ := h
      rw [← hc, Function.update_of_ne hj]
  rw [← Finset.sum_filter, himg, Finset.sum_image (Function.update_injective s i).injOn]

/-- The coordinates of the image under `gen`, read off its matrix. -/
theorem gen_repr_mat {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (X : Matrix (Fin 2) (Fin 2) ℂ) (x : H) (s : Cfg n) :
    B.repr (gen B X x) s =
      ∑ u, (∑ i, if ∀ j, j ≠ i → s j = u j then X (s i) (u i) else 0) * B.repr x u := by
  rw [gen, Matrix.toLin_apply, B.repr_sum_self]
  simp only [Matrix.mulVec, dotProduct, genMat, Matrix.of_apply]

/-- The coordinates of the image under `gen`: at the configuration `s`, add over the sites `i`
and over the values `c` the entry `X (s i) c` times the coordinate at `s` with the value at `i`
replaced by `c`. -/
theorem gen_repr {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (X : Matrix (Fin 2) (Fin 2) ℂ) (x : H) (s : Cfg n) :
    B.repr (gen B X x) s = ∑ i, ∑ c, X (s i) c * B.repr x (Function.update s i c) := by
  have h1 : ∀ i : Fin n, ∑ c, X (s i) c * B.repr x (Function.update s i c) =
      ∑ t : Cfg n, (if ∀ j, j ≠ i → s j = t j then X (s i) (t i) * B.repr x t else 0) :=
    fun i => by
      rw [agreeOff_sum s i (fun t => X (s i) (t i) * B.repr x t)]
      simp only [Function.update_self]
  rw [gen_repr_mat]
  simp only [h1, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]

/-- `gen` is additive in the 2 by 2 matrix. -/
theorem gen_add {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (X Y : Matrix (Fin 2) (Fin 2) ℂ) (x : H) :
    gen B (X + Y) x = gen B X x + gen B Y x := by
  refine B.ext_elem fun s => ?_
  rw [map_add, Finsupp.add_apply, gen_repr, gen_repr, gen_repr, ← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun c => ?_
  rw [Matrix.add_apply, add_mul]

/-- `gen` is homogeneous in the 2 by 2 matrix. -/
theorem gen_smul {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) (x : H) :
    gen B (c • X) x = c • gen B X x := by
  refine B.ext_elem fun s => ?_
  rw [map_smul, Finsupp.smul_apply, gen_repr, gen_repr, smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun d => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- The product, over the sites other than `i`, of the entries of the identity matrix between
the values of `s` and `u` is 1 when `s` and `u` agree off `i` and 0 otherwise. -/
theorem oneProd_erase {n : ℕ} (s u : Cfg n) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (s j) (u j)) =
      if ∀ j, j ≠ i → s j = u j then 1 else 0 := by
  by_cases h : ∀ j, j ≠ i → s j = u j
  · rw [if_pos h]
    exact Finset.prod_eq_one fun j hj => by
      rw [Matrix.one_apply, if_pos (h j (Finset.ne_of_mem_erase hj))]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j, hj, hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      (by rw [Matrix.one_apply, if_neg hne])

/-- `gen` is the derivative of the product action at the identity: if `M t` is a curve of 2 by 2
matrices through the identity at `t = 0` whose entries have the derivatives `X p q` there, then
every coordinate of `kronLin B (M t) x` has, at `t = 0`, the derivative given by the same
coordinate of `gen B X x`. -/
theorem hasDerivAt_kronLin {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (M : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (h0 : M 0 = 1)
    (hM : ∀ p q, HasDerivAt (fun t => M t p q) (X p q) 0) (x : H) (s : Cfg n) :
    HasDerivAt (fun t => B.repr (kronLin B (M t) x) s) (B.repr (gen B X x) s) 0 := by
  have hfun : (fun t => B.repr (kronLin B (M t) x) s) =
      fun t => ∑ u, (∏ i, M t (s i) (u i)) * B.repr x u :=
    funext fun t => kronLin_repr B (M t) x s
  rw [hfun, gen_repr_mat]
  refine HasDerivAt.fun_sum fun u _ => ?_
  refine HasDerivAt.mul_const ?_ (B.repr x u)
  have hp := HasDerivAt.fun_finset_prod (u := Finset.univ) (f := fun i t => M t (s i) (u i))
    (f' := fun i => X (s i) (u i)) (x := (0 : ℝ)) fun i _ => hM (s i) (u i)
  refine hp.congr_deriv ?_
  refine Fintype.sum_congr _ _ fun i => ?_
  simp only [h0, oneProd_erase, ite_smul, one_smul, zero_smul]

/-- An entry of the turn matrix. -/
theorem turnMat_entry (a : Fin 3 → ℝ) (t : ℝ) (p q : Fin 2) :
    turnMat a t p q = (Real.cos (t / 2) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) p q
      - I * (Real.sin (t / 2) : ℂ) * pauliVec a p q := by
  simp only [turnMat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

/-- The turn by the angle 0 is the identity matrix. -/
theorem turnMat_zero (a : Fin 3 → ℝ) : turnMat a 0 = 1 := by
  simp [turnMat]

/-- Every entry of the turn matrix about `a` has, at the angle 0, the derivative given by the
same entry of `-(i/2)` times the spin matrix along `a`. -/
theorem hasDerivAt_turnMat (a : Fin 3 → ℝ) (p q : Fin 2) :
    HasDerivAt (fun t => turnMat a t p q) (((-(I / 2)) • pauliVec a) p q) 0 := by
  have hc : HasDerivAt (fun t : ℝ => ((Real.cos (t / 2) : ℝ) : ℂ))
      ((-Real.sin ((0 : ℝ) / 2) * (1 / 2) : ℝ) : ℂ) 0 :=
    (((hasDerivAt_id (0 : ℝ)).div_const 2).cos).ofReal_comp
  have hs : HasDerivAt (fun t : ℝ => ((Real.sin (t / 2) : ℝ) : ℂ))
      ((Real.cos ((0 : ℝ) / 2) * (1 / 2) : ℝ) : ℂ) 0 :=
    (((hasDerivAt_id (0 : ℝ)).div_const 2).sin).ofReal_comp
  have hfun : (fun t => turnMat a t p q) = fun t : ℝ =>
      (Real.cos (t / 2) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) p q
        - I * (Real.sin (t / 2) : ℂ) * pauliVec a p q :=
    funext fun t => turnMat_entry a t p q
  rw [hfun]
  refine ((hc.mul_const _).sub ((hs.const_mul I).mul_const _)).congr_deriv ?_
  simp only [Matrix.smul_apply, smul_eq_mul, zero_div, Real.sin_zero, Real.cos_zero, neg_zero,
    zero_mul, Complex.ofReal_zero, one_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, zero_sub]
  ring

/-- The spin component along `a`: half the sum over the sites of the spin matrix along `a`. -/
noncomputable def spinJ {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (a : Fin 3 → ℝ) : H →ₗ[ℂ] H :=
  gen B ((1 / 2 : ℂ) • pauliVec a)

/-- The spin component along `a` generates the turns about `a`: every coordinate of the turned
vector has, at the angle 0, the derivative `-i` times the same coordinate of the spin component
applied to the vector. -/
theorem hasDerivAt_turn {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (a : Fin 3 → ℝ) (x : H) (s : Cfg n) :
    HasDerivAt (fun t => B.repr (kronLin B (turnMat a t) x) s)
      (-(I * B.repr (spinJ B a x) s)) 0 := by
  have h := hasDerivAt_kronLin B (turnMat a) ((-(I / 2)) • pauliVec a) (turnMat_zero a)
    (fun p q => hasDerivAt_turnMat a p q) x s
  refine h.congr_deriv ?_
  have e : ((-(I / 2)) • pauliVec a : Matrix (Fin 2) (Fin 2) ℂ) =
      (-I) • ((1 / 2 : ℂ) • pauliVec a) := by
    rw [smul_smul]
    congr 1
    ring
  rw [e, gen_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, spinJ]
  ring

/-- A value of a two-valued site that is not 1 is 0. -/
theorem fin2_zero_of_ne_one : ∀ a : Fin 2, a ≠ 1 → a = 0 := by decide

/-- Putting back the value a site already holds does not change the count. -/
theorem cnt_update_keep {n : ℕ} (s : Cfg n) (i : Fin n) (c : Fin 2) (h : s i = c) :
    cnt (Function.update s i c) = cnt s := by
  rw [← h, Function.update_eq_self]

/-- Turning a site from 0 to 1 raises the count by one. -/
theorem cnt_update_raise {n : ℕ} (s : Cfg n) (i : Fin n) (h : s i = 0) :
    cnt (Function.update s i 1) = cnt s + 1 := by
  have hset : (Finset.univ.filter fun j => Function.update s i 1 j = 1) =
      insert i (Finset.univ.filter fun j => s j = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = i
    · rw [hj, Function.update_self]
      exact iff_of_true rfl (Or.inl rfl)
    · rw [Function.update_of_ne hj]
      exact ⟨Or.inr, fun h' => h'.resolve_left hj⟩
  have hi : i ∉ Finset.univ.filter fun j => s j = 1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h]
    decide
  unfold cnt
  rw [hset, Finset.card_insert_of_notMem hi]

/-- Turning a site from 1 to 0 lowers the count by one. -/
theorem cnt_update_lower {n : ℕ} (s : Cfg n) (i : Fin n) (h : s i = 1) :
    cnt (Function.update s i 0) + 1 = cnt s := by
  have hset : (Finset.univ.filter fun j => Function.update s i 0 j = 1) =
      (Finset.univ.filter fun j => s j = 1).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hj : j = i
    · rw [hj, Function.update_self]
      exact iff_of_false (by decide) (fun h' => h'.1 rfl)
    · rw [Function.update_of_ne hj]
      exact ⟨fun h' => ⟨hj, h'⟩, fun h' => h'.2⟩
  have hi : i ∈ Finset.univ.filter fun j => s j = 1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h
  unfold cnt
  rw [hset, Finset.card_erase_add_one hi]

/-- Raising on functions of the count: the value at `k` is `(n - k)` times the value at
`k + 1`. -/
def upF (n : ℕ) (F : ℕ → ℂ) (k : ℕ) : ℂ := ((n : ℂ) - k) * F (k + 1)

/-- Lowering on functions of the count: the value at `k` is `k` times the value at `k - 1`. -/
def dnF (F : ℕ → ℂ) (k : ℕ) : ℂ := (k : ℂ) * F (k - 1)

/-- For a count-only vector, the contribution of one site to `gen`: a site that holds 1 gives
the lowered and the kept value, a site that holds 0 the kept and the raised value. -/
theorem siteSum_count {n : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ) (F : ℕ → ℂ) (s : Cfg n)
    (i : Fin n) :
    ∑ c, X (s i) c * F (cnt (Function.update s i c)) =
      if s i = 1 then X 1 0 * F (cnt s - 1) + X 1 1 * F (cnt s)
      else X 0 0 * F (cnt s) + X 0 1 * F (cnt s + 1) := by
  rw [Fin.sum_univ_two]
  by_cases h : s i = 1
  · rw [if_pos h, cnt_update_keep s i 1 h, ← cnt_update_lower s i h, Nat.add_sub_cancel, h]
  · have h0 : s i = 0 := fin2_zero_of_ne_one (s i) h
    rw [if_neg h, cnt_update_keep s i 0 h0, cnt_update_raise s i h0, h0]

/-- `gen` on a count-only vector is again count-only, with an explicit function of the count:
the diagonal entries of `X` weigh the kept value by the numbers of sites that hold 0 and 1,
the entry `X 0 1` multiplies the raised function and the entry `X 1 0` the lowered one. -/
theorem gen_symOf {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (X : Matrix (Fin 2) (Fin 2) ℂ) (F : ℕ → ℂ) :
    gen B X (symOf B F) = symOf B (fun k =>
      (((n : ℂ) - k) * X 0 0 + (k : ℂ) * X 1 1) * F k + X 0 1 * upF n F k + X 1 0 * dnF F k) := by
  refine B.ext_elem fun s => ?_
  rw [gen_repr, symOf_repr]
  simp only [symOf_repr, siteSum_count]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hk : ((Finset.univ.filter fun i => s i = 1).card : ℂ) = (cnt s : ℂ) := rfl
  have hc : ((Finset.univ.filter fun i => ¬ s i = 1).card : ℂ) = (n : ℂ) - (cnt s : ℂ) := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => s i = 1)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [eq_sub_iff_add_eq', ← Nat.cast_add]
    exact congrArg Nat.cast h
  rw [hk, hc, upF, dnF]
  ring

/-- `gen` keeps the count-only subspace. -/
theorem gen_mem_Wsym {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (X : Matrix (Fin 2) (Fin 2) ℂ) (x : H) (hx : x ∈ Wsym B) :
    gen B X x ∈ Wsym B := by
  obtain ⟨F, hF⟩ := (mem_Wsym_iff B x).1 hx
  rw [hF, gen_symOf]
  exact (mem_Wsym_iff B _).2 ⟨_, rfl⟩

/-- `symOf` of a pointwise sum is the sum. -/
theorem symOf_fun_add {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (F G : ℕ → ℂ) :
    symOf B (fun k => F k + G k) = symOf B F + symOf B G := by
  simp only [symOf, add_smul, Finset.sum_add_distrib]

/-- `symOf` of a pointwise multiple is the multiple. -/
theorem symOf_fun_mul {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (c : ℂ) (F : ℕ → ℂ) :
    symOf B (fun k => c * F k) = c • symOf B F := by
  simp only [symOf, Finset.smul_sum, smul_smul]

/-- The entries of the spin matrix along `v`. -/
theorem pauliVec_entries (v : Fin 3 → ℝ) :
    pauliVec v 0 0 = (v 2 : ℂ) ∧ pauliVec v 0 1 = (v 0 : ℂ) - (v 1 : ℂ) * I ∧
      pauliVec v 1 0 = (v 0 : ℂ) + (v 1 : ℂ) * I ∧ pauliVec v 1 1 = -(v 2 : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pauliVec, pauliX, pauliY, pauliZ]
  · simp only [pauliVec, pauliX, pauliY, pauliZ, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    ring
  · simp [pauliVec, pauliX, pauliY, pauliZ]
  · simp [pauliVec, pauliX, pauliY, pauliZ]

/-- The spin component along `a` on a count-only vector, as a function of the count. -/
theorem spinJ_symOf {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (a : Fin 3 → ℝ) (F : ℕ → ℂ) :
    spinJ B a (symOf B F) = symOf B (fun k =>
      (((n : ℂ) / 2 - k) * (a 2 : ℂ)) * F k + (((a 0 : ℂ) - (a 1 : ℂ) * I) / 2) * upF n F k
        + (((a 0 : ℂ) + (a 1 : ℂ) * I) / 2) * dnF F k) := by
  rw [spinJ, gen_symOf]
  refine congrArg (symOf B) (funext fun k => ?_)
  simp only [Matrix.smul_apply, smul_eq_mul, (pauliVec_entries a).1, (pauliVec_entries a).2.1,
    (pauliVec_entries a).2.2.1, (pauliVec_entries a).2.2.2]
  ring

/-- The spin component along the first axis on a count-only vector. -/
theorem spinJ_x_symOf {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (F : ℕ → ℂ) :
    spinJ B ![1, 0, 0] (symOf B F) =
      symOf B (fun k => (1 / 2) * upF n F k + (1 / 2) * dnF F k) := by
  rw [spinJ_symOf]
  refine congrArg (symOf B) (funext fun k => ?_)
  simp

/-- The spin component along the second axis on a count-only vector. -/
theorem spinJ_y_symOf {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (F : ℕ → ℂ) :
    spinJ B ![0, 1, 0] (symOf B F) =
      symOf B (fun k => (-(I / 2)) * upF n F k + (I / 2) * dnF F k) := by
  rw [spinJ_symOf]
  refine congrArg (symOf B) (funext fun k => ?_)
  simp
  ring

/-- The spin component along the third axis on a count-only vector: the count `k` has the
value `n/2 - k`. -/
theorem spinJ_z_symOf {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (F : ℕ → ℂ) :
    spinJ B ![0, 0, 1] (symOf B F) = symOf B (fun k => ((n : ℂ) / 2 - k) * F k) := by
  rw [spinJ_symOf]
  refine congrArg (symOf B) (funext fun k => ?_)
  simp

/-- The vector of count `k` is an eigenvector of the spin component along the third axis with
the value `n/2 - k`. -/
theorem spinJ_z_dicke {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (k : ℕ) :
    spinJ B ![0, 0, 1] (dicke B k) = ((n : ℂ) / 2 - k) • dicke B k := by
  rw [dicke, spinJ_z_symOf, ← symOf_fun_mul]
  refine congrArg (symOf B) (funext fun j => ?_)
  by_cases h : j = k
  · rw [h]
  · rw [if_neg h, mul_zero, mul_zero]

/-- Raising is linear on functions of the count. -/
theorem upF_comb (n : ℕ) (a b : ℂ) (F G : ℕ → ℂ) (k : ℕ) :
    upF n (fun j => a * F j + b * G j) k = a * upF n F k + b * upF n G k := by
  simp only [upF]
  ring

/-- Lowering is linear on functions of the count. -/
theorem dnF_comb (a b : ℂ) (F G : ℕ → ℂ) (k : ℕ) :
    dnF (fun j => a * F j + b * G j) k = a * dnF F k + b * dnF G k := by
  simp only [dnF]
  ring

/-- Raising after lowering multiplies the value at `k` by `(n - k) (k + 1)`. -/
theorem upF_dnF (n : ℕ) (F : ℕ → ℂ) (k : ℕ) :
    upF n (dnF F) k = ((n : ℂ) - k) * ((k : ℂ) + 1) * F k := by
  simp only [upF, dnF, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

/-- Lowering after raising multiplies the value at `k` by `k (n - k + 1)`. -/
theorem dnF_upF (n : ℕ) (F : ℕ → ℂ) (k : ℕ) :
    dnF (upF n F) k = (k : ℂ) * ((n : ℂ) - k + 1) * F k := by
  cases k with
  | zero => simp only [dnF, Nat.cast_zero, zero_mul]
  | succ m =>
    simp only [dnF, upF, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

/-- The total spin on the count-only subspace: the sum of the squares of the spin components
along the three coordinate axes multiplies every vector of the count-only subspace of `n` sites
by `j (j + 1)` with `j = n / 2`. -/
theorem total_spin {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (x : H) (hx : x ∈ Wsym B) :
    spinJ B ![1, 0, 0] (spinJ B ![1, 0, 0] x) + spinJ B ![0, 1, 0] (spinJ B ![0, 1, 0] x)
      + spinJ B ![0, 0, 1] (spinJ B ![0, 0, 1] x) = (((n : ℂ) / 2) * ((n : ℂ) / 2 + 1)) • x := by
  obtain ⟨F, hF⟩ := (mem_Wsym_iff B x).1 hx
  rw [hF, spinJ_x_symOf, spinJ_x_symOf, spinJ_y_symOf, spinJ_y_symOf, spinJ_z_symOf,
    spinJ_z_symOf, ← symOf_fun_add, ← symOf_fun_add, ← symOf_fun_mul]
  refine congrArg (symOf B) (funext fun k => ?_)
  simp only [upF_comb, dnF_comb, upF_dnF, dnF_upF]
  linear_combination ((upF n (upF n F) k + dnF (dnF F) k) / 4
    - (((n : ℂ) - k) * ((k : ℂ) + 1) * F k + (k : ℂ) * ((n : ℂ) - k + 1) * F k) / 4) * I_mul_I

/-- A subspace that the product action of a curve of 2 by 2 matrices keeps (for every value of
the curve's variable) is kept by the generator of that curve: if the curve passes through the
identity at 0 with entry derivatives `X p q` there, then `gen B X` maps the subspace into
itself. (Any linear function that vanishes on the subspace vanishes on the curve's images, so
its derivative at 0, which is its value at `gen B X x`, is 0.) -/
theorem gen_mem_of_invariant {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (V : Submodule ℂ H) (M : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (h0 : M 0 = 1)
    (hM : ∀ p q, HasDerivAt (fun t => M t p q) (X p q) 0)
    (hinv : ∀ t : ℝ, ∀ x ∈ V, kronLin B (M t) x ∈ V) (x : H) (hx : x ∈ V) :
    gen B X x ∈ V := by
  by_contra hnot
  obtain ⟨f, hf, hfV⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hvan : ∀ y ∈ V, f y = 0 := fun y hy => by
    have hmem : f y ∈ V.map f := Submodule.mem_map_of_mem hy
    rw [hfV] at hmem
    exact (Submodule.mem_bot ℂ).1 hmem
  have hexp : ∀ y : H, f y = ∑ s, B.repr y s * f (B s) := fun y => by
    conv_lhs => rw [← B.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hder : HasDerivAt (fun t : ℝ => f (kronLin B (M t) x)) (f (gen B X x)) 0 := by
    have hfun : (fun t : ℝ => f (kronLin B (M t) x)) =
        fun t => ∑ s, B.repr (kronLin B (M t) x) s * f (B s) := funext fun t => hexp _
    rw [hfun, hexp (gen B X x)]
    exact HasDerivAt.fun_sum fun s _ =>
      (hasDerivAt_kronLin B M X h0 hM x s).mul_const (f (B s))
  have hzero : (fun t : ℝ => f (kronLin B (M t) x)) = fun _ => (0 : ℂ) :=
    funext fun t => hvan _ (hinv t x hx)
  rw [hzero] at hder
  exact hf (hder.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ)))

/-- The spin component along `a` is `i` times the generator of the turns about `a`. -/
theorem spinJ_eq_smul_gen {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (a : Fin 3 → ℝ) (x : H) :
    spinJ B a x = I • gen B ((-(I / 2)) • pauliVec a) x := by
  have h : I * (-(I / 2)) = (1 / 2 : ℂ) := by linear_combination (-1 / 2 : ℂ) * I_mul_I
  rw [← gen_smul, smul_smul, h, spinJ]

/-- A subspace kept by the turns about `a` is kept by the spin component along `a`. -/
theorem spinJ_mem_of_invariant {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (V : Submodule ℂ H) (a : Fin 3 → ℝ)
    (hinv : ∀ t : ℝ, ∀ x ∈ V, kronLin B (turnMat a t) x ∈ V) (x : H) (hx : x ∈ V) :
    spinJ B a x ∈ V := by
  rw [spinJ_eq_smul_gen]
  exact V.smul_mem I (gen_mem_of_invariant B V (turnMat a) ((-(I / 2)) • pauliVec a)
    (turnMat_zero a) (fun p q => hasDerivAt_turnMat a p q) hinv x hx)

/-- The raised count-only vector, from the spin components along the first two axes. -/
theorem symOf_upF_eq {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (F : ℕ → ℂ) :
    symOf B (upF n F) =
      spinJ B ![1, 0, 0] (symOf B F) + I • spinJ B ![0, 1, 0] (symOf B F) := by
  rw [spinJ_x_symOf, spinJ_y_symOf, ← symOf_fun_mul, ← symOf_fun_add]
  refine congrArg (symOf B) (funext fun k => ?_)
  linear_combination ((upF n F k - dnF F k) / 2) * I_mul_I

/-- The lowered count-only vector, from the spin components along the first two axes. -/
theorem symOf_dnF_eq {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (F : ℕ → ℂ) :
    symOf B (dnF F) =
      spinJ B ![1, 0, 0] (symOf B F) + (-I) • spinJ B ![0, 1, 0] (symOf B F) := by
  rw [spinJ_x_symOf, spinJ_y_symOf, ← symOf_fun_mul, ← symOf_fun_add]
  refine congrArg (symOf B) (funext fun k => ?_)
  linear_combination ((dnF F k - upF n F k) / 2) * I_mul_I

/-- In a subspace kept by lowering, a nonzero count-only vector yields the vector of the top
count `n`. The number `d` bounds how far below `n` the function may be nonzero. -/
theorem dicke_top_mem {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (V : Submodule ℂ H)
    (hdn : ∀ F : ℕ → ℂ, symOf B F ∈ V → symOf B (dnF F) ∈ V) :
    ∀ (d : ℕ) (F : ℕ → ℂ), symOf B F ∈ V → (∀ k, k + d < n → F k = 0) →
      (∃ k, k ≤ n ∧ F k ≠ 0) → dicke B n ∈ V := by
  intro d
  induction d with
  | zero =>
    intro F hF hz hex
    have hsum : symOf B F = F n • dicke B n := by
      rw [symOf_eq_sum_dicke, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      intro k hk
      rw [hz k (Finset.mem_range.1 hk), zero_smul]
    have hFn : F n ≠ 0 := by
      obtain ⟨k, hk, hk0⟩ := hex
      intro h0
      refine hk0 ?_
      rcases Nat.lt_or_eq_of_le hk with hlt | heq
      · exact hz k hlt
      · rw [heq]
        exact h0
    have hd : dicke B n = (F n)⁻¹ • symOf B F := by
      rw [hsum, smul_smul, inv_mul_cancel₀ hFn, one_smul]
    rw [hd]
    exact V.smul_mem _ hF
  | succ d ih =>
    intro F hF hz hex
    by_cases hall : ∀ k, k + d < n → F k = 0
    · exact ih F hF hall hex
    · push_neg at hall
      obtain ⟨k₁, hk₁, hne₁⟩ := hall
      refine ih (dnF F) (hdn F hF) ?_ ⟨k₁ + 1, by omega, ?_⟩
      · intro k hk
        rw [dnF]
        by_cases hk0 : k = 0
        · rw [hk0, Nat.cast_zero, zero_mul]
        · rw [hz (k - 1) (by omega), mul_zero]
      · rw [dnF, Nat.add_sub_cancel]
        exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k₁)) hne₁

/-- In a subspace kept by raising that holds the vector of the top count, every count vector
lies: `j` steps below the top by `j` raisings. -/
theorem dicke_mem_of_top {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (V : Submodule ℂ H)
    (hup : ∀ F : ℕ → ℂ, symOf B F ∈ V → symOf B (upF n F) ∈ V) (htop : dicke B n ∈ V) :
    ∀ (j k : ℕ), j + k = n → dicke B k ∈ V := by
  intro j
  induction j with
  | zero =>
    intro k hk
    rw [Nat.zero_add] at hk
    rw [hk]
    exact htop
  | succ j ih =>
    intro k hk
    have h1 : symOf B (upF n (fun i => if i = k + 1 then 1 else 0)) ∈ V :=
      hup _ (ih (k + 1) (by omega))
    have hcoef : ((n : ℂ) - k) ≠ 0 := by
      rw [← hk]
      push_cast
      rw [show ((j : ℂ) + 1 + k - k) = (j : ℂ) + 1 by ring]
      exact Nat.cast_add_one_ne_zero j
    have heq : symOf B (upF n (fun i => if i = k + 1 then 1 else 0)) =
        ((n : ℂ) - k) • dicke B k := by
      rw [dicke, ← symOf_fun_mul]
      refine congrArg (symOf B) (funext fun i => ?_)
      rw [upF]
      by_cases hi : i = k
      · rw [hi, if_pos rfl, if_pos rfl]
      · rw [if_neg hi, if_neg (by omega), mul_zero, mul_zero]
    have hd : dicke B k = ((n : ℂ) - k)⁻¹ • symOf B (upF n (fun i => if i = k + 1 then 1 else 0)) := by
      rw [heq, smul_smul, inv_mul_cancel₀ hcoef, one_smul]
    rw [hd]
    exact V.smul_mem _ h1

/-- The count-only subspace has no proper nonzero subspace kept by the turns about the first
two coordinate axes: a nonzero subspace of it that the product action of every turn about the
first axis and of every turn about the second axis maps into itself is the whole count-only
subspace. -/
theorem Wsym_irreducible_of_two_axes {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (V : Submodule ℂ H) (hV : V ≤ Wsym B) (hne : V ≠ ⊥)
    (hX : ∀ t : ℝ, ∀ x ∈ V, kronLin B (turnMat ![1, 0, 0] t) x ∈ V)
    (hY : ∀ t : ℝ, ∀ x ∈ V, kronLin B (turnMat ![0, 1, 0] t) x ∈ V) : V = Wsym B := by
  have hup : ∀ F : ℕ → ℂ, symOf B F ∈ V → symOf B (upF n F) ∈ V := fun F hF => by
    rw [symOf_upF_eq]
    exact V.add_mem (spinJ_mem_of_invariant B V _ hX _ hF)
      (V.smul_mem I (spinJ_mem_of_invariant B V _ hY _ hF))
  have hdn : ∀ F : ℕ → ℂ, symOf B F ∈ V → symOf B (dnF F) ∈ V := fun F hF => by
    rw [symOf_dnF_eq]
    exact V.add_mem (spinJ_mem_of_invariant B V _ hX _ hF)
      (V.smul_mem (-I) (spinJ_mem_of_invariant B V _ hY _ hF))
  obtain ⟨x, hxV, hx0⟩ := (Submodule.ne_bot_iff V).1 hne
  obtain ⟨F, hF⟩ := (mem_Wsym_iff B x).1 (hV hxV)
  have hFV : symOf B F ∈ V := by
    rw [← hF]
    exact hxV
  have hex : ∃ k, k ≤ n ∧ F k ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    refine hx0 ?_
    rw [hF, symOf_eq_sum_dicke]
    exact Finset.sum_eq_zero fun k hk => by
      rw [hcon k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), zero_smul]
  have htop : dicke B n ∈ V :=
    dicke_top_mem B V hdn n F hFV (fun k hk => absurd hk (Nat.not_lt.2 (Nat.le_add_left n k))) hex
  refine le_antisymm hV fun y hy => ?_
  obtain ⟨G, hG⟩ := (mem_Wsym_iff B y).1 hy
  rw [hG, symOf_eq_sum_dicke]
  exact V.sum_mem fun k hk => V.smul_mem _
    (dicke_mem_of_top B V hup htop (n - k) k
      (Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))))

/-- Irreducibility of the count-only subspace under the turns: a nonzero subspace of it that
the product action of every turn about each of the three coordinate axes maps into itself is
the whole count-only subspace. (Only the turns about the first two axes are used.) -/
theorem Wsym_irreducible {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (V : Submodule ℂ H) (hV : V ≤ Wsym B) (hne : V ≠ ⊥)
    (hinv : ∀ a : Fin 3 → ℝ, (a = ![1, 0, 0] ∨ a = ![0, 1, 0] ∨ a = ![0, 0, 1]) →
      ∀ t : ℝ, ∀ x ∈ V, kronLin B (turnMat a t) x ∈ V) : V = Wsym B :=
  Wsym_irreducible_of_two_axes B V hV hne (hinv _ (Or.inl rfl)) (hinv _ (Or.inr (Or.inl rfl)))

/-! ### Part D: the spin multiplets, the turns of space on their states, and the two-valued lifts -/

/-- A matrix of SU(2) is unitary: its conjugate transpose times itself is the unit matrix. -/
theorem su2_conjTranspose_mul (U : SU2) : U.1ᴴ * U.1 = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1

/-- The product of `negOne` and a matrix of SU(2) is minus that matrix. -/
theorem negOne_mul_coe (U : SU2) : (negOne * U).1 = -U.1 := by
  change negOne.1 * U.1 = -U.1
  rw [negOne_coe, neg_mul, one_mul]

/-- Two matrices of SU(2) over the same turn of space are equal or differ by `negOne`. -/
theorem su2_eq_or_neg (U V : SU2) (h : cover U = cover V) : V = U ∨ V = negOne * U :=
  ((cover_eq_iff U V).mp h).elim (fun h1 => Or.inl (Subtype.ext h1))
    (fun h1 => Or.inr (Subtype.ext (h1.trans (negOne_mul_coe U).symm)))

/-- The first coordinate axis has unit length. -/
theorem axisX_unit : (![1, 0, 0] : Fin 3 → ℝ) 0 ^ 2 + (![1, 0, 0] : Fin 3 → ℝ) 1 ^ 2 +
    (![1, 0, 0] : Fin 3 → ℝ) 2 ^ 2 = 1 := by
  simp

/-- The second coordinate axis has unit length. -/
theorem axisY_unit : (![0, 1, 0] : Fin 3 → ℝ) 0 ^ 2 + (![0, 1, 0] : Fin 3 → ℝ) 1 ^ 2 +
    (![0, 1, 0] : Fin 3 → ℝ) 2 ^ 2 = 1 := by
  simp

/-- **Spin components.** Under the turn by the angle `t` about the third axis, the count vector
`dicke B k` of a system of `n` sites is multiplied by the phase `exp (-i m t)` with
`m = n/2 - k`. So `m` is its spin component along that axis, and on the count-only subspace `m`
runs over `n/2, n/2 - 1, ..., -n/2`: half-odd integers exactly when `n` is odd. -/
theorem spin_weight {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (k : ℕ) (hk : k ≤ n) (t : ℝ) :
    kronLin B (turnMat ![0, 0, 1] t) (dicke B k) =
      cexp (-(((n : ℂ) / 2 - k) * t * I)) • dicke B k := by
  rw [turnMat_z, kronLin_diagonal_dicke, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add, Nat.cast_sub hk]
  congr 2
  ring

/-- **A full turn is not the identity.** The lift of a full turn about ANY unit axis multiplies
every vector of a system of `n` two-amplitude sites by `(-1)^n`. -/
theorem spin_full_turn {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (x : H) : kronLin B (turn a ha (2 * Real.pi)).1 x = (-1 : ℂ) ^ n • x := by
  rw [turn_two_pi, negOne_coe, kronLin_neg, kronLin_one]

/-- A phase `exp (-i m 2 pi)` equal to `-1` forces `m` to be a half-odd integer. -/
theorem half_integer_of_exp (m : ℝ) (h : cexp (-((m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * I)) = -1) :
    ∃ z : ℤ, m = z + 1 / 2 := by
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨z, hz⟩ := h
  have hpi : (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have h3 : ((-(2 * m) - 1 - 2 * z : ℝ) : ℂ) * ((Real.pi : ℂ) * I) = 0 := by
    push_cast at hz ⊢
    linear_combination hz
  have h4 : -(2 * m) - 1 - 2 * (z : ℝ) = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hpi)
  exact ⟨-z - 1, by push_cast; linarith⟩

/-- **Two-valued means half-integer spin.** In a system of an odd number of two-amplitude sites
(where a full turn acts as `-1`), every spin component is a half-odd integer: if a nonzero
vector is multiplied by `exp (-i m t)` under every turn by `t` about the third axis, then
`m = z + 1/2` for a whole number `z`. -/
theorem weight_half_integer {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (hn : Odd n) (v : H) (hv : v ≠ 0) (m : ℝ)
    (hw : ∀ t : ℝ, kronLin B (turnMat ![0, 0, 1] t) v = cexp (-((m : ℂ) * (t : ℂ) * I)) • v) :
    ∃ z : ℤ, m = z + 1 / 2 := by
  have h2 := spin_full_turn B ![0, 0, 1] axisZ_unit v
  rw [hn.neg_one_pow] at h2
  exact half_integer_of_exp m (smul_left_injective ℂ hv ((hw (2 * Real.pi)).symm.trans h2))

/-- **The spin multiplet is irreducible under SU(2).** A nonzero subspace of the count-only
subspace that the product action of every matrix of SU(2) maps into itself is the whole
count-only subspace. -/
theorem spin_irreducible {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (V : Submodule ℂ H) (hV : V ≤ Wsym B) (hne : V ≠ ⊥)
    (hinv : ∀ U : SU2, ∀ x ∈ V, kronLin B U.1 x ∈ V) : V = Wsym B :=
  Wsym_irreducible_of_two_axes B V hV hne
    (fun t x hx => hinv (turn ![1, 0, 0] axisX_unit t) x hx)
    (fun t x hx => hinv (turn ![0, 1, 0] axisY_unit t) x hx)

/-- The product action of a 2 by 2 matrix on the count-only subspace: the spin multiplet of
`n` sites as a space of its own. -/
noncomputable def spinMap {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Wsym B) : Wsym B :=
  ⟨kronLin B M x.1, kronLin_mem_Wsym B M x.1 x.2⟩

/-- The action on the multiplet is multiplicative. -/
theorem spinMap_mul {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (M N : Matrix (Fin 2) (Fin 2) ℂ) (x : Wsym B) :
    spinMap B (M * N) x = spinMap B M (spinMap B N x) :=
  Subtype.ext (kronLin_mul B M N x.1)

/-- The unit matrix acts as the identity on the multiplet. -/
theorem spinMap_one {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (x : Wsym B) : spinMap B 1 x = x :=
  Subtype.ext (kronLin_one B x.1)

/-- Minus a matrix acts on the multiplet of `n` sites as `(-1)^n` times the matrix. -/
theorem spinMap_neg {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Wsym B) :
    spinMap B (-M) x = (-1 : ℂ) ^ n • spinMap B M x :=
  Subtype.ext (kronLin_neg B M x.1)

/-- **Unitarity.** A matrix of SU(2) acts on the multiplet by a map that keeps every inner
product. -/
theorem spinMap_isLin {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (hB : Orthonormal ℂ B) (U : SU2) : IsLin (spinMap B U.1) :=
  fun x y => kronLin_inner B hB U.1 (su2_conjTranspose_mul U) x.1 y.1

section DoubleValued

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A map that keeps inner products sends nonzero vectors to nonzero vectors. -/
theorem isLin_ne_zero (T : E → E) (h : IsLin T) (x : E) (hx : x ≠ 0) : T x ≠ 0 :=
  fun h0 => hx (norm_eq_zero.mp (by rw [← wig_norm T (isLin_wig T h), h0, norm_zero]))

/-- In a complex space a vector equal to its own negative is zero. -/
theorem eq_zero_of_eq_neg (v : E) (h : v = -v) : v = 0 := by
  have h2 : (2 : ℂ) • v = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp h.symm
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The map of states that a turn of space `R` induces through an action `D` of SU(2) by maps
that keep inner products: take a lift of `R` and move each ray by it. -/
noncomputable def rotState (D : SU2 → E → E) (hD : ∀ U : SU2, IsLin (D U)) (R : SO3)
    (p : Projectivization ℂ E) : Projectivization ℂ E :=
  Projectivization.mk ℂ (D (cover_surjective R).choose p.rep)
    (isLin_ne_zero _ (hD _) _ p.rep_nonzero)

/-- If `-U` acts as a multiple of `U`, then the map of states of the turn `cover U` is carried
out by the action of `U` itself: the two lifts of a turn move every ray the same way, so the
turns of space act on the STATES with no two-valuedness. -/
theorem rotState_implements (D : SU2 → E → E) (hD : ∀ U : SU2, IsLin (D U))
    (hneg : ∀ (U : SU2) (x : E), ∃ c : ℂ, D (negOne * U) x = c • D U x) (U : SU2) :
    Implements (D U) (rotState D hD (cover U)) := by
  intro x hx
  refine ⟨isLin_ne_zero _ (hD U) x hx, ?_⟩
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  rw [rotState]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  rcases su2_eq_or_neg U _ (cover_surjective (cover U)).choose_spec.symm with h1 | h1
  · exact ⟨(a : ℂ), by rw [h1, ← ha, Units.smul_def, isLin_smul _ (hD U)]⟩
  · obtain ⟨c, hc⟩ := hneg U ((a : ℂ) • x)
    exact ⟨c * (a : ℂ), by rw [h1, ← ha, Units.smul_def, hc, isLin_smul _ (hD U), smul_smul]⟩

/-- Maps of states carried out through the cover compose like the turns of space. -/
theorem states_mul (D : SU2 → E → E)
    (hmul : ∀ (U V : SU2) (x : E), D (U * V) x = D U (D V x))
    (S : SO3 → Projectivization ℂ E → Projectivization ℂ E)
    (hS : ∀ U : SU2, Implements (D U) (S (cover U))) (R R' : SO3)
    (p : Projectivization ℂ E) : S (R * R') p = S R (S R' p) := by
  obtain ⟨U, hU⟩ := cover_surjective R
  obtain ⟨U', hU'⟩ := cover_surjective R'
  obtain ⟨h1, e1⟩ := hS U' p.rep p.rep_nonzero
  obtain ⟨h2, e2⟩ := hS U (D U' p.rep) h1
  obtain ⟨h3, e3⟩ := hS (U * U') p.rep p.rep_nonzero
  rw [Projectivization.mk_rep, hU'] at e1
  rw [hU] at e2
  rw [Projectivization.mk_rep, map_mul, hU, hU'] at e3
  rw [e3, e1, e2]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    ⟨1, by rw [one_smul]; exact (hmul U U' p.rep).symm⟩

/-- **The obstruction.** Let SU(2) act by maps that keep inner products, multiplicatively, with
`-U` acting as minus `U` (a two-valued action), on a space with two perpendicular nonzero
vectors, and let `S` be the induced action of the turns of space on states. Then NO family of
maps `F R`, one for each turn `R`, each keeping or conjugating inner products and carrying out
`S R`, is multiplicative. The two commuting half turns with anticommuting lifts forbid it. -/
theorem no_single_valued_lift (D : SU2 → E → E) (hD : ∀ U : SU2, IsLin (D U))
    (hmul : ∀ (U V : SU2) (x : E), D (U * V) x = D U (D V x))
    (hneg : ∀ (U : SU2) (x : E), D (negOne * U) x = -D U x)
    (S : SO3 → Projectivization ℂ E → Projectivization ℂ E)
    (hS : ∀ U : SU2, Implements (D U) (S (cover U)))
    (x₀ y₀ : E) (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0) (h₀ : ⟪x₀, y₀⟫_ℂ = 0)
    (F : SO3 → E → E) (hF : ∀ R : SO3, IsLin (F R) ∨ IsAnti (F R))
    (hFS : ∀ R : SO3, Implements (F R) (S R))
    (hFmul : ∀ (R R' : SO3) (x : E), F (R * R') x = F R (F R' x)) : False := by
  obtain ⟨c₁, hc₁⟩ := implementers_phase (F (cover sI)) (D sI) (hF _) (Or.inl (hD sI))
    (S (cover sI)) (hFS _) (hS sI) x₀ y₀ hx₀ hy₀ h₀
  obtain ⟨c₂, hc₂⟩ := implementers_phase (F (cover sK)) (D sK) (hF _) (Or.inl (hD sK))
    (S (cover sK)) (hFS _) (hS sK) x₀ y₀ hx₀ hy₀ h₀
  have e1 : F (cover sI * cover sK) x₀ = (c₁ * c₂) • D (sI * sK) x₀ := by
    rw [hFmul, hc₁.2, hc₂.2, isLin_smul _ (hD sI), smul_smul, hmul]
  have e2 : F (cover sK * cover sI) x₀ = (c₁ * c₂) • D (sK * sI) x₀ := by
    rw [hFmul, hc₂.2, hc₁.2, isLin_smul _ (hD sK), smul_smul, hmul, mul_comm c₂ c₁]
  rw [cover_sI_sK_comm, e2, sI_mul_sK, hneg] at e1
  have hc1 : c₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hc₁.1]; exact one_ne_zero)
  have hc2 : c₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hc₂.1]; exact one_ne_zero)
  exact isLin_ne_zero _ (hD (sK * sI)) x₀ hx₀
    (eq_zero_of_eq_neg _ (smul_right_injective E (mul_ne_zero hc1 hc2) e1))

/-- **No obstruction when `-U` acts as `U`.** If the action is single-valued on the turns of
space, a multiplicative family of maps keeping inner products carries out the induced action
on states. -/
theorem single_valued_lift (D : SU2 → E → E) (hD : ∀ U : SU2, IsLin (D U))
    (hmul : ∀ (U V : SU2) (x : E), D (U * V) x = D U (D V x))
    (hneg : ∀ (U : SU2) (x : E), D (negOne * U) x = D U x)
    (S : SO3 → Projectivization ℂ E → Projectivization ℂ E)
    (hS : ∀ U : SU2, Implements (D U) (S (cover U))) :
    ∃ F : SO3 → E → E, (∀ R : SO3, IsLin (F R)) ∧ (∀ R : SO3, Implements (F R) (S R)) ∧
      ∀ (R R' : SO3) (x : E), F (R * R') x = F R (F R' x) := by
  refine ⟨fun R => D (cover_surjective R).choose, fun R => hD _, fun R => ?_, fun R R' x => ?_⟩
  · have h := hS (cover_surjective R).choose
    rw [(cover_surjective R).choose_spec] at h
    exact h
  · have hc : cover ((cover_surjective R).choose * (cover_surjective R').choose) =
        cover (cover_surjective (R * R')).choose := by
      rw [map_mul, (cover_surjective R).choose_spec, (cover_surjective R').choose_spec,
        (cover_surjective (R * R')).choose_spec]
    change D (cover_surjective (R * R')).choose x =
      D (cover_surjective R).choose (D (cover_surjective R').choose x)
    rcases su2_eq_or_neg _ _ hc with h1 | h1
    · rw [h1, hmul]
    · rw [h1, hneg, hmul]

end DoubleValued

/-- **The turns of space act on the states of every spin multiplet, and their lifts to vectors
are two-valued exactly for half-integer spin.** For a system of `n` two-amplitude sites with an
orthonormal basis `B`, on its count-only subspace (dimension `n + 1`, spin `n/2`):

* there is an action `S` of the turns of space on the states, carried out by the action of
  SU(2): for every `U` the map `spinMap B U` moves every ray as `S (cover U)` does, so `U` and
  `-U` give the same map of states;
* `S` composes like the turns of space and keeps every transition probability;
* a multiplicative choice of ONE map on vectors for each turn of space (each keeping or
  conjugating inner products and carrying out `S`) exists exactly when `n` is even. For odd `n`
  (half-integer spin) no such choice exists: the lifts are irreducibly two-valued. -/
theorem spin_states {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Module.Basis (Cfg n) ℂ H) (hB : Orthonormal ℂ B) :
    ∃ S : SO3 → Projectivization ℂ (Wsym B) → Projectivization ℂ (Wsym B),
      (∀ U : SU2, Implements (spinMap B U.1) (S (cover U))) ∧
      (∀ (R R' : SO3) (p : Projectivization ℂ (Wsym B)), S (R * R') p = S R (S R' p)) ∧
      (∀ (R : SO3) (p q : Projectivization ℂ (Wsym B)), tp (S R p) (S R q) = tp p q) ∧
      ((∃ F : SO3 → Wsym B → Wsym B, (∀ R : SO3, IsLin (F R) ∨ IsAnti (F R)) ∧
          (∀ R : SO3, Implements (F R) (S R)) ∧
          ∀ (R R' : SO3) (x : Wsym B), F (R * R') x = F R (F R' x)) ↔ Even n) := by
  have hD : ∀ U : SU2, IsLin (spinMap B U.1) := spinMap_isLin B hB
  have hmul : ∀ (U V : SU2) (x : Wsym B),
      spinMap B (U * V).1 x = spinMap B U.1 (spinMap B V.1 x) :=
    fun U V x => spinMap_mul B U.1 V.1 x
  have hnegc : ∀ (U : SU2) (x : Wsym B),
      spinMap B (negOne * U).1 x = (-1 : ℂ) ^ n • spinMap B U.1 x := fun U x => by
    rw [negOne_mul_coe, spinMap_neg]
  have h1 : ∀ U : SU2, Implements (spinMap B U.1)
      (rotState (fun U : SU2 => spinMap B U.1) hD (cover U)) :=
    rotState_implements (fun U : SU2 => spinMap B U.1) hD (fun U x => ⟨_, hnegc U x⟩)
  refine ⟨rotState (fun U : SU2 => spinMap B U.1) hD, h1,
    states_mul (fun U : SU2 => spinMap B U.1) hmul _ h1, fun R p q => ?_, ?_, ?_⟩
  · obtain ⟨U, hU⟩ := cover_surjective R
    have h := implements_tp (spinMap B U.1) (Or.inl (hD U)) _ (h1 U) p q
    rw [hU] at h
    exact h
  · intro hF
    by_contra hodd
    have hn : Odd n := Nat.not_even_iff_odd.mp hodd
    have hneg' : ∀ (U : SU2) (x : Wsym B),
        spinMap B (negOne * U).1 x = -spinMap B U.1 x := fun U x => by
      rw [hnegc, hn.neg_one_pow, neg_one_smul]
    exact no_single_valued_lift (fun U : SU2 => spinMap B U.1) hD hmul hneg' _ h1
      ⟨dicke B 0, dicke_mem B 0⟩ ⟨dicke B 1, dicke_mem B 1⟩
      (fun h => dicke_ne_zero B 0 (Nat.zero_le n) (congrArg Subtype.val h))
      (fun h => dicke_ne_zero B 1 hn.pos (congrArg Subtype.val h))
      (dicke_inner_eq_zero B hB 0 1 zero_ne_one)
      hF.choose hF.choose_spec.1 hF.choose_spec.2.1 hF.choose_spec.2.2
  · intro hev
    have hneg' : ∀ (U : SU2) (x : Wsym B),
        spinMap B (negOne * U).1 x = spinMap B U.1 x := fun U x => by
      rw [hnegc, hev.neg_one_pow, one_smul]
    obtain ⟨F, hF1, hF2, hF3⟩ :=
      single_valued_lift (fun U : SU2 => spinMap B U.1) hD hmul hneg' _ h1
    exact ⟨F, fun R => Or.inl (hF1 R), hF2, hF3⟩

/-- **Every spin `n/2` exists, and the half-integer ones are two-valued.** For every `n` there is
a complex inner product space `K` of dimension `n + 1` with an action `D` of SU(2) such that:

* every `D U` keeps inner products (the action is unitary) and `D` is multiplicative;
* `-U` acts as `(-1)^n` times `U`;
* `K` has `n + 1` linearly independent vectors on which the turn by `t` about the third axis acts
  by the phases `exp (-i m t)`, `m = n/2, n/2 - 1, ..., -n/2` (spin `n/2`);
* the turns of space act on the states of `K` through `D`, composing like the turns and keeping
  every transition probability;
* one multiplicative map on vectors for each turn of space exists exactly when `n` is even.

No hypothesis is left: the space is built here. For `n` odd this is the two-valued action of the
turns of space with half-integer spin `n/2`. -/
theorem half_integer_spin (n : ℕ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (D : SU2 → K → K)
      (S : SO3 → Projectivization ℂ K → Projectivization ℂ K),
      Module.finrank ℂ K = n + 1 ∧
      (∀ U : SU2, IsLin (D U)) ∧
      (∀ (U V : SU2) (x : K), D (U * V) x = D U (D V x)) ∧
      (∀ (U : SU2) (x : K), D (negOne * U) x = (-1 : ℂ) ^ n • D U x) ∧
      (∃ v : Fin (n + 1) → K, LinearIndependent ℂ v ∧ ∀ (k : Fin (n + 1)) (t : ℝ),
          D (turn ![0, 0, 1] axisZ_unit t) (v k) =
            cexp (-(((n : ℂ) / 2 - (k : ℕ)) * t * I)) • v k) ∧
      (∀ U : SU2, Implements (D U) (S (cover U))) ∧
      (∀ (R R' : SO3) (p : Projectivization ℂ K), S (R * R') p = S R (S R' p)) ∧
      (∀ (R : SO3) (p q : Projectivization ℂ K), tp (S R p) (S R q) = tp p q) ∧
      ((∃ F : SO3 → K → K, (∀ R : SO3, IsLin (F R) ∨ IsAnti (F R)) ∧
          (∀ R : SO3, Implements (F R) (S R)) ∧
          ∀ (R R' : SO3) (x : K), F (R * R') x = F R (F R' x)) ↔ Even n) := by
  obtain ⟨H, i1, i2, B, hB⟩ := exists_site_basis n
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ := spin_states B hB
  refine ⟨Wsym B, inferInstance, inferInstance, fun U => spinMap B U.1, S, finrank_Wsym B,
    spinMap_isLin B hB, fun U V x => spinMap_mul B U.1 V.1 x, fun U x => ?_,
    ⟨fun k => ⟨dicke B (k : ℕ), dicke_mem B (k : ℕ)⟩, ?_, fun k t => ?_⟩, hS1, hS2, hS3, hS4⟩
  · change spinMap B (negOne * U).1 x = (-1 : ℂ) ^ n • spinMap B U.1 x
    rw [negOne_mul_coe, spinMap_neg]
  · exact LinearIndependent.of_comp (Wsym B).subtype (dicke_linearIndependent B)
  · exact Subtype.ext (spin_weight B (k : ℕ) (Nat.lt_succ_iff.mp k.2) t)

end W51_Q0085

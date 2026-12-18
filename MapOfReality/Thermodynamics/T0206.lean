import Mathlib

/-!
# T-0206: the `n → 0` limit of the O(n) model is the statistics of self-avoiding walks

Catalog statement: "Derive the n → 0 limit of the O(n) model as the statistics of self-avoiding walks."

## The model

* Graph: any finite simple graph `G` on a finite type `V` of sites. A simple graph has no loop edge.
* Spins: each site carries a spin in `ℝⁿ`. The spins are independent and each is uniform on the sphere
  `|s|² = n`. The uniform law on the unit sphere is Mathlib's surface measure divided by its total area
  (`unif`), the spin is `√n` times the unit vector (`spin`), and `spinLaw n` is the law of one spin as a
  measure on `ℝⁿ`: a probability law carried by the sphere `|s|² = n` (`spinLaw_prob`, `spinLaw_sphere`).
* Weight: the Boltzmann weight `exp (K * energy)`, the energy being the sum over the edges of the dot
  products of the spins at their two ends (`spinEnergy`, `energy`). `partitionFn` is the average of the
  weight. `twoPointFn` is the average of `(s_x · w0) (s_y · w0)` times the weight, `w0` a unit vector
  (one component of the spins when `w0` is a coordinate vector). `partitionFn_spins` and
  `twoPointFn_spins` write both as integrals over independent spins with the law `spinLaw n`.

## What is proved

The model is a spin integral for whole numbers `n ≥ 1` of components only. Its dependence on `n` is
derived here, it is not a hypothesis.

1. `unif_wick`: the Wick rule of the uniform law on the sphere, from the Gamma form of the monomial
   moments (one Gaussian integral computed in Cartesian and in polar coordinates).
2. `Wm_eq_rho`: at every whole `n ≥ 1`, the average of a product of dot products of spins is the loop
   weight `rho` at `t = n`. The loop weight is defined for every real `t` by integrating out one pair of
   strands at a time: a closed loop carries `t`, a joining at a site where `d` strands meet carries
   `t / (t + d - 2)` (`cfac`, `stepS`, `rho`).
3. `isRat_rho`: the loop weight is a ratio of polynomials in `t` whose denominator does not vanish on
   `[0, ∞)`. `rho_bounds`: it lies in `[0, 1]` for `0 ≤ t ≤ 1`.
4. `rho_leg_zero`: at `t = 0` the two-point loop weight of a list of edges is `1` when the list is, one
   for one, the edge set of a self-avoiding path between the two marked sites, and `0` otherwise.
   `card_enum` counts the lists.
5. `partitionFn_hasSum`, `twoPointFn_hasSum`: at every whole `n ≥ 1` the model is the convergent sum over
   the orders `m` in the coupling of `zc G m n * K ^ m` and `gc G x y m n * K ^ m`.
6. `On_limit_is_saw`: the theorem, in thirteen clauses, stated in its docstring. `On_limit_on_record` is
   the special case of the record's bond graph (places in `ℤ⁴` joined when their difference is one of the
   24 integer vectors of squared length 4).

## What is not proved

* Between the whole numbers the model is not given by a spin integral. What is proved is that each
  order in the coupling is, at the whole numbers, one ratio of polynomials in `n`, that no other ratio of
  polynomials agrees with it there (clauses 6 and 7), and that the sums over the orders converge for
  `0 ≤ t ≤ 1` and have the stated limits as `t → 0+` (clauses 10 to 13). Nothing is claimed about the
  summed series at a `t > 1` that is not a whole number, and uniqueness of the continuation is claimed
  among ratios of polynomials only.
* Finite graphs only. No infinite-volume limit, no critical exponents, and nothing about a long chain as
  a zero-component field beyond this expansion.
-/

namespace W46_T0206

open MeasureTheory Finset

/-! ## Part 1. The uniform law on the sphere and its Wick rule -/

/-- The unit sphere of `ℝⁿ`. -/
abbrev Sph (n : ℕ) : Type := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- Mathlib's surface measure of the unit sphere of `ℝⁿ`. -/
noncomputable def surf (n : ℕ) : Measure (Sph n) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- The uniform probability law on the unit sphere: the surface measure divided by the total area. -/
noncomputable def unif (n : ℕ) : Measure (Sph n) := ((surf n) Set.univ)⁻¹ • surf n

/-! ### Gaussian moments on the line -/

/-- The one-dimensional Gaussian moment: a Gamma value for even `c`, zero for odd `c`. -/
noncomputable def sphA_g1 (c : ℕ) : ℝ := if Even c then Real.Gamma ((c : ℝ) / 2 + 1 / 2) else 0

/-- Even one-dimensional Gaussian moments. -/
theorem sphA_gauss_even (a : ℕ) :
    ∫ t : ℝ, t ^ (2 * a) * Real.exp (-t ^ 2) = Real.Gamma (a + 1 / 2) := by
  have e : (fun t : ℝ => t ^ (2 * a) * Real.exp (-t ^ 2)) =
      fun t => (fun u : ℝ => u ^ (2 * a) * Real.exp (-u ^ 2)) |t| := by
    funext t
    simp [pow_mul, sq_abs]
  rw [e, integral_comp_abs (f := fun u : ℝ => u ^ (2 * a) * Real.exp (-u ^ 2))]
  have H : Set.EqOn (fun x : ℝ => x ^ (2 * a) * Real.exp (-x ^ 2))
      (fun x : ℝ => x ^ ((2 * a : ℕ) : ℝ) * Real.exp (-x ^ (2 : ℝ))) (Set.Ioi 0) := by
    intro x _
    simp only [Real.rpow_natCast, Real.rpow_two]
  have h2 : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * a) * Real.exp (-x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ ((2 * a : ℕ) : ℝ) * Real.exp (-x ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi H
  rw [h2, integral_rpow_mul_exp_neg_rpow (by norm_num : (0 : ℝ) < 2)
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg (2 * a)))]
  rw [show (((2 * a : ℕ) : ℝ) + 1) / 2 = (a : ℝ) + 1 / 2 by push_cast; ring]
  ring

/-- Odd one-dimensional Gaussian moments vanish. -/
theorem sphA_gauss_odd (a : ℕ) : ∫ t : ℝ, t ^ (2 * a + 1) * Real.exp (-t ^ 2) = 0 := by
  have hodd : ∀ t : ℝ, (-t) ^ (2 * a + 1) * Real.exp (-(-t) ^ 2) =
      -(t ^ (2 * a + 1) * Real.exp (-t ^ 2)) := fun t => by
    rw [Odd.neg_pow (odd_two_mul_add_one a), neg_sq, neg_mul]
  have h : ∫ t : ℝ, (-t) ^ (2 * a + 1) * Real.exp (-(-t) ^ 2) =
      ∫ t : ℝ, t ^ (2 * a + 1) * Real.exp (-t ^ 2) :=
    integral_neg_eq_self (fun t : ℝ => t ^ (2 * a + 1) * Real.exp (-t ^ 2)) volume
  simp only [hodd, integral_neg] at h
  linarith

/-- All one-dimensional Gaussian moments. -/
theorem sphA_gauss_all (c : ℕ) : ∫ t : ℝ, t ^ c * Real.exp (-t ^ 2) = sphA_g1 c := by
  rcases Nat.even_or_odd' c with ⟨a, rfl | rfl⟩
  · unfold sphA_g1
    rw [if_pos (even_two_mul a), sphA_gauss_even a]
    congr 1
    push_cast
    ring
  · unfold sphA_g1
    rw [if_neg (Nat.not_even_two_mul_add_one a), sphA_gauss_odd a]

/-- The one-dimensional moment of exponent one vanishes. -/
theorem sphA_g1_one : sphA_g1 1 = 0 := if_neg Nat.not_even_one

/-- The Gamma recursion for the one-dimensional moments. -/
theorem sphA_g1_succ_succ (k : ℕ) : sphA_g1 (k + 1 + 1) = ((k : ℝ) + 1) / 2 * sphA_g1 k := by
  have e : Even (k + 1 + 1) ↔ Even k := by
    rw [Nat.even_iff, Nat.even_iff]
    omega
  unfold sphA_g1
  by_cases h : Even k
  · rw [if_pos h, if_pos (e.mpr h),
      show ((k + 1 + 1 : ℕ) : ℝ) / 2 + 1 / 2 = ((k : ℝ) / 2 + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (s := (k : ℝ) / 2 + 1 / 2) (by positivity)]
    ring
  · rw [if_neg h, if_neg (fun h' => h (e.mp h')), mul_zero]

/-! ### Monomials and their Gaussian moments -/

/-- The monomial with exponent vector `c`. -/
noncomputable def sphA_mono {n : ℕ} (c : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i, x i ^ c i

/-- Monomials are homogeneous. -/
theorem sphA_mono_smul {n : ℕ} (c : Fin n → ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sphA_mono c (r • x) = r ^ (∑ i, c i) * sphA_mono c x := by
  unfold sphA_mono
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- The constant monomial is one. -/
theorem sphA_mono_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : sphA_mono 0 x = 1 := by
  unfold sphA_mono
  simp

/-- Raising one exponent multiplies the monomial by that coordinate. -/
theorem sphA_mono_add_single {n : ℕ} (c : Fin n → ℕ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    sphA_mono (c + Pi.single i 1) x = sphA_mono c x * x i := by
  unfold sphA_mono
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, pow_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, pow_one]

/-- The Gaussian weight splits over the coordinates. -/
theorem sphA_gauss_split {n : ℕ} (c : Fin n → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    sphA_mono c x * Real.exp (-‖x‖ ^ 2) = ∏ i, (x i ^ c i * Real.exp (-(x i) ^ 2)) := by
  unfold sphA_mono
  rw [Finset.prod_mul_distrib, EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
  congr 2
  funext i
  rw [Real.norm_eq_abs, sq_abs]

/-- The Gaussian moment of a monomial is a product of one-dimensional moments. -/
theorem sphA_gaussN (n : ℕ) (c : Fin n → ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n), sphA_mono c x * Real.exp (-‖x‖ ^ 2) =
      ∏ i, sphA_g1 (c i) := by
  simp only [sphA_gauss_split]
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
    (fun y : Fin n → ℝ => ∏ i, (y i ^ c i * Real.exp (-(y i) ^ 2)))
  rw [show (∫ x : EuclideanSpace ℝ (Fin n), ∏ i, (x i ^ c i * Real.exp (-(x i) ^ 2))) =
      ∫ x : EuclideanSpace ℝ (Fin n),
        (fun y : Fin n → ℝ => ∏ i, (y i ^ c i * Real.exp (-(y i) ^ 2)))
          ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm x) from rfl, h]
  rw [volume_pi, integral_fintype_prod_eq_prod (fun i (t : ℝ) => t ^ c i * Real.exp (-t ^ 2))]
  exact Finset.prod_congr rfl fun i _ => sphA_gauss_all (c i)

/-! ### Polar coordinates and the surface moments -/

/-- The radial Gamma integral against the polar weight. -/
theorem sphA_radial (d K : ℕ) :
    ∫ r, (r : ℝ) ^ K * Real.exp (-(r : ℝ) ^ 2) ∂(Measure.volumeIoiPow d) =
      Real.Gamma (((K : ℝ) + d + 1) / 2) / 2 := by
  unfold Measure.volumeIoiPow
  have hm : Measurable fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ d) :=
    (measurable_subtype_coe.pow_const d).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have ht : ∀ r : Set.Ioi (0 : ℝ), (ENNReal.ofReal ((r : ℝ) ^ d)).toReal = (r : ℝ) ^ d :=
    fun r => ENNReal.toReal_ofReal (pow_nonneg (le_of_lt (Set.mem_Ioi.mp r.2)) d)
  simp only [ht, smul_eq_mul]
  rw [integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => r ^ d * (r ^ K * Real.exp (-r ^ 2)))]
  have H : Set.EqOn (fun x : ℝ => x ^ d * (x ^ K * Real.exp (-x ^ 2)))
      (fun x : ℝ => x ^ ((K + d : ℕ) : ℝ) * Real.exp (-x ^ (2 : ℝ))) (Set.Ioi 0) := by
    intro x _
    simp only [Real.rpow_natCast, Real.rpow_two]
    ring
  have h2 : ∫ x in Set.Ioi (0 : ℝ), x ^ d * (x ^ K * Real.exp (-x ^ 2)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ ((K + d : ℕ) : ℝ) * Real.exp (-x ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi H
  rw [h2, integral_rpow_mul_exp_neg_rpow (by norm_num : (0 : ℝ) < 2)
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg (K + d)))]
  rw [show (((K + d : ℕ) : ℝ) + 1) / 2 = ((K : ℝ) + d + 1) / 2 by rw [Nat.cast_add]]
  ring

/-- The cast of `n - 1 + 1` for nonzero `n`. -/
theorem sphA_pred_cast (n : ℕ) [NeZero n] : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
  rw [Nat.cast_sub NeZero.one_le, Nat.cast_one, sub_add_cancel]

/-- The Gaussian moment of a monomial in polar coordinates. -/
theorem sphA_polar_split (n : ℕ) [NeZero n] (c : Fin n → ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n), sphA_mono c x * Real.exp (-‖x‖ ^ 2) =
      (∫ u : Sph n, sphA_mono c u.1 ∂(surf n)) *
        (Real.Gamma ((((∑ i, c i : ℕ) : ℝ) + n) / 2) / 2) := by
  unfold surf
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
  rw [finrank_euclideanSpace_fin] at hmp
  have h1 : ∫ x : EuclideanSpace ℝ (Fin n), sphA_mono c x * Real.exp (-‖x‖ ^ 2) =
      ∫ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), sphA_mono c x.1 *
        Real.exp (-‖x.1‖ ^ 2) ∂(Measure.comap Subtype.val volume) := by
    rw [integral_subtype_comap (measurableSet_singleton 0).compl
      (fun x : EuclideanSpace ℝ (Fin n) => sphA_mono c x * Real.exp (-‖x‖ ^ 2))]
    rw [restrict_compl_singleton]
  have h2 : ∫ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), sphA_mono c x.1 *
        Real.exp (-‖x.1‖ ^ 2) ∂(Measure.comap Subtype.val volume) =
      ∫ p, sphA_mono c ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).symm p).1 *
          Real.exp (-‖((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).symm p).1‖ ^ 2)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
          (Measure.volumeIoiPow (n - 1))) := by
    rw [← hmp.integral_comp
      (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).measurableEmbedding]
    simp only [Homeomorph.symm_apply_apply]
  have h3 : ∀ p : Sph n × Set.Ioi (0 : ℝ),
      sphA_mono c ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).symm p).1 *
          Real.exp (-‖((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).symm p).1‖ ^ 2) =
        sphA_mono c p.1.1 * ((p.2 : ℝ) ^ (∑ i, c i) * Real.exp (-(p.2 : ℝ) ^ 2)) := by
    rintro ⟨u, r⟩
    rw [homeomorphUnitSphereProd_symm_apply_coe, sphA_mono_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Set.mem_Ioi.mp r.2), mem_sphere_zero_iff_norm.mp u.2, mul_one]
    ring
  rw [h1, h2]
  simp only [h3]
  rw [integral_prod_mul (fun u : Sph n => sphA_mono c u.1)
    (fun r : Set.Ioi (0 : ℝ) => (r : ℝ) ^ (∑ i, c i) * Real.exp (-(r : ℝ) ^ 2)), sphA_radial,
    add_assoc, sphA_pred_cast n]

/-- The surface moment of a monomial, in multiplied Gamma form. -/
theorem sphA_moment_mul (n : ℕ) [NeZero n] (c : Fin n → ℕ) :
    (∫ u : Sph n, sphA_mono c u.1 ∂(surf n)) *
        Real.Gamma ((((∑ i, c i : ℕ) : ℝ) + n) / 2) =
      2 * ∏ i, sphA_g1 (c i) := by
  rw [← sphA_gaussN n c, sphA_polar_split n c]
  ring

/-- Half of a natural number plus a nonzero dimension is positive. -/
theorem sphA_half_pos (n : ℕ) [NeZero n] (K : ℕ) : 0 < ((K : ℝ) + n) / 2 :=
  div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg K) (Nat.cast_pos.mpr (NeZero.pos n)))
    two_pos

/-! ### Exponent bookkeeping -/

/-- The exponent sum after raising one exponent. -/
theorem sphA_sum_add_single {n : ℕ} (c : Fin n → ℕ) (a : Fin n) (m : ℕ) :
    ∑ i, (c + Pi.single a m : Fin n → ℕ) i = ∑ i, c i + m := by
  simp [Finset.sum_add_distrib]

/-- Raising then lowering one exponent. -/
theorem sphA_add_sub_single {n : ℕ} (c : Fin n → ℕ) (a : Fin n) :
    c + Pi.single a 1 - Pi.single a 1 = c := by
  funext k
  rw [Pi.sub_apply, Pi.add_apply, Nat.add_sub_cancel]

/-- Lowering then raising a nonzero exponent. -/
theorem sphA_sub_add_single {n : ℕ} (c : Fin n → ℕ) (a : Fin n) (h : c a ≠ 0) :
    c - Pi.single a 1 + Pi.single a 1 = c := by
  funext k
  by_cases hk : k = a
  · subst hk
    rw [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · rw [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hk, Nat.sub_zero, Nat.add_zero]

/-- The exponent bookkeeping behind the product rule for one more coordinate factor. -/
theorem sphA_key {n : ℕ} (f : (Fin n → ℕ) → ℝ) (c : Fin n → ℕ) (i a : Fin n) :
    (((c + Pi.single i 1 : Fin n → ℕ) a : ℕ) : ℝ) * f (c + Pi.single i 1 - Pi.single a 1) =
      (if i = a then f c else 0) + (c a : ℝ) * f (c - Pi.single a 1 + Pi.single i 1) := by
  by_cases h : i = a
  · subst h
    rw [if_pos rfl, sphA_add_sub_single, Pi.add_apply, Pi.single_eq_same]
    by_cases h0 : c i = 0
    · rw [h0]
      simp
    · rw [sphA_sub_add_single c i h0]
      push_cast
      ring
  · have hc : c + Pi.single i 1 - Pi.single a 1 = c - Pi.single a 1 + Pi.single i 1 := by
      funext k
      rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply, Pi.sub_apply]
      by_cases hk : k = a
      · subst hk
        rw [Pi.single_eq_of_ne (Ne.symm h), Nat.add_zero, Nat.add_zero]
      · rw [Pi.single_eq_of_ne hk, Nat.sub_zero, Nat.sub_zero]
    rw [hc, if_neg h, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h), add_zero, zero_add]

/-! ### The monomial recursion -/

/-- Raising one exponent twice in the product of one-dimensional moments. -/
theorem sphA_prod_g1_raise {n : ℕ} (d : Fin n → ℕ) (a : Fin n) :
    ∏ i, sphA_g1 ((d + Pi.single a 1 + Pi.single a 1 : Fin n → ℕ) i) =
      ((d a : ℝ) + 1) / 2 * ∏ i, sphA_g1 (d i) := by
  have h : ∀ i, sphA_g1 ((d + Pi.single a 1 + Pi.single a 1 : Fin n → ℕ) i) =
      (if i = a then ((d a : ℝ) + 1) / 2 else 1) * sphA_g1 (d i) := by
    intro i
    by_cases hi : i = a
    · subst hi
      rw [if_pos rfl, Pi.add_apply, Pi.add_apply, Pi.single_eq_same, sphA_g1_succ_succ]
    · rw [if_neg hi, Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, add_zero,
        one_mul]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- The raising recursion for the surface moments. -/
theorem sphA_moment_raise (n : ℕ) [NeZero n] (d : Fin n → ℕ) (a : Fin n) :
    ((n : ℝ) + (∑ i, d i : ℕ)) *
        ∫ u : Sph n, sphA_mono (d + Pi.single a 1 + Pi.single a 1) u.1 ∂(surf n) =
      ((d a : ℝ) + 1) * ∫ u : Sph n, sphA_mono d u.1 ∂(surf n) := by
  have hx := sphA_half_pos n (∑ i, d i)
  have h2 := sphA_moment_mul n (d + Pi.single a 1 + Pi.single a 1)
  rw [sphA_prod_g1_raise, sphA_sum_add_single, sphA_sum_add_single,
    show (((∑ i, d i + 1 + 1 : ℕ) : ℝ) + n) / 2 = (((∑ i, d i : ℕ) : ℝ) + n) / 2 + 1 by
      push_cast
      ring,
    Real.Gamma_add_one hx.ne'] at h2
  refine mul_right_cancel₀ (Real.Gamma_pos_of_pos hx).ne' ?_
  linear_combination 2 * h2 - ((d a : ℝ) + 1) * sphA_moment_mul n d

/-- A surface moment with one exponent raised from zero to one vanishes. -/
theorem sphA_moment_odd (n : ℕ) [NeZero n] (c : Fin n → ℕ) (a : Fin n) (h : c a = 0) :
    ∫ u : Sph n, sphA_mono (c + Pi.single a 1) u.1 ∂(surf n) = 0 := by
  have hm := sphA_moment_mul n (c + Pi.single a 1)
  rw [Finset.prod_eq_zero (Finset.mem_univ a)
    (by rw [Pi.add_apply, h, Pi.single_eq_same, zero_add]; exact sphA_g1_one), mul_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_right (Real.Gamma_pos_of_pos (sphA_half_pos n _)).ne'

/-- The monomial recursion for the surface moments, in multiplied form. -/
theorem sphA_moment_step (n : ℕ) [NeZero n] (c : Fin n → ℕ) (a : Fin n) :
    ((n : ℝ) + (∑ i, c i : ℕ) - 1) *
        ∫ u : Sph n, sphA_mono (c + Pi.single a 1) u.1 ∂(surf n) =
      (c a : ℝ) * ∫ u : Sph n, sphA_mono (c - Pi.single a 1) u.1 ∂(surf n) := by
  by_cases h : c a = 0
  · rw [sphA_moment_odd n c a h, h, Nat.cast_zero, mul_zero, zero_mul]
  · obtain ⟨d, rfl⟩ : ∃ d : Fin n → ℕ, c = d + Pi.single a 1 :=
      ⟨c - Pi.single a 1, (sphA_sub_add_single c a h).symm⟩
    rw [sphA_add_sub_single, sphA_sum_add_single, Pi.add_apply, Pi.single_eq_same]
    simp only [Nat.cast_add, Nat.cast_one]
    linear_combination sphA_moment_raise n d a

/-! ### Linear forms, continuity and integrability on the sphere -/

/-- Inner products on Euclidean space as coordinate sums. -/
theorem sphA_inner_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = ∑ i, y i * x i := by
  simp [PiLp.inner_apply]

/-- Continuous functions on the sphere are integrable for the surface measure. -/
theorem sphA_integrable {n : ℕ} {f : Sph n → ℝ} (hf : Continuous f) :
    Integrable f (surf n) := by
  unfold surf
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The surface integral of a finite combination of continuous functions. -/
theorem sphA_integral_sum {n : ℕ} (g : Fin n → ℝ) (f : Fin n → Sph n → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    ∫ u : Sph n, ∑ i, g i * f i u ∂(surf n) = ∑ i, g i * ∫ u : Sph n, f i u ∂(surf n) :=
  (integral_finset_sum Finset.univ fun i _ => (sphA_integrable (hf i)).const_mul (g i)).trans
    (Finset.sum_congr rfl fun i _ => integral_const_mul (g i) (f i))

/-- A product of linear forms times a monomial is continuous on the sphere. -/
theorem sphA_continuous_term {n : ℕ} {ι : Type*} (o : ι → EuclideanSpace ℝ (Fin n))
    (K : Finset ι) (c : Fin n → ℕ) :
    Continuous fun u : Sph n => (∏ j ∈ K, inner ℝ u.1 (o j)) * sphA_mono c u.1 := by
  unfold sphA_mono
  fun_prop

/-- A product of linear forms times a coordinate is continuous on the sphere. -/
theorem sphA_continuous_coord {n : ℕ} {ι : Type*} (o : ι → EuclideanSpace ℝ (Fin n))
    (K : Finset ι) (a : Fin n) :
    Continuous fun u : Sph n => (∏ j ∈ K, inner ℝ u.1 (o j)) * u.1 a := by
  fun_prop

/-- Each coordinate is continuous on the sphere. -/
theorem sphA_continuous_apply (n : ℕ) (a : Fin n) : Continuous fun u : Sph n => u.1 a := by
  fun_prop

/-- Peeling one linear form into coordinates inside the surface integral. -/
theorem sphA_int_insert {n : ℕ} {ι : Type*} [DecidableEq ι]
    (o : ι → EuclideanSpace ℝ (Fin n)) (K : Finset ι) (b : ι) (hb : b ∉ K) (c : Fin n → ℕ) :
    ∫ u : Sph n, (∏ j ∈ insert b K, inner ℝ u.1 (o j)) * sphA_mono c u.1 ∂(surf n) =
      ∑ i, o b i *
        ∫ u : Sph n, (∏ j ∈ K, inner ℝ u.1 (o j)) * sphA_mono (c + Pi.single i 1) u.1
          ∂(surf n) := by
  have hpt : ∀ u : Sph n, (∏ j ∈ insert b K, inner ℝ u.1 (o j)) * sphA_mono c u.1 =
      ∑ i, o b i * ((∏ j ∈ K, inner ℝ u.1 (o j)) * sphA_mono (c + Pi.single i 1) u.1) := by
    intro u
    rw [Finset.prod_insert hb, sphA_inner_eq_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sphA_mono_add_single]
    ring
  simp only [hpt]
  exact sphA_integral_sum (fun i => o b i)
    (fun i u => (∏ j ∈ K, inner ℝ u.1 (o j)) * sphA_mono (c + Pi.single i 1) u.1)
    (fun i => sphA_continuous_term o K (c + Pi.single i 1))

/-! ### The Wick recursion -/

/-- The Wick recursion for any family obeying the insertion rule and the monomial recursion. -/
theorem sphA_wick_alg {n : ℕ} {ι : Type*} [DecidableEq ι] (o : ι → Fin n → ℝ)
    (I : Finset ι → (Fin n → ℕ) → ℝ)
    (hins : ∀ (K : Finset ι) (b : ι), b ∉ K → ∀ c : Fin n → ℕ,
      I (insert b K) c = ∑ i, o b i * I K (c + Pi.single i 1))
    (hbase : ∀ (c : Fin n → ℕ) (a : Fin n),
      ((n : ℝ) + (∑ i, c i : ℕ) - 1) * I ∅ (c + Pi.single a 1) =
        (c a : ℝ) * I ∅ (c - Pi.single a 1))
    (J : Finset ι) (c : Fin n → ℕ) (a : Fin n) :
    ((n : ℝ) + J.card + (∑ i, c i : ℕ) - 1) * I J (c + Pi.single a 1) =
      ∑ j ∈ J, o j a * I (J.erase j) c + (c a : ℝ) * I J (c - Pi.single a 1) := by
  induction J using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.card_empty, Finset.sum_empty, Nat.cast_zero, add_zero, zero_add]
    exact hbase c a
  | insert b J hb ih =>
    have h1 : ∑ i, o b i * ∑ j ∈ J, o j a * I (J.erase j) (c + Pi.single i 1) =
        ∑ j ∈ J, o j a * I ((insert b J).erase j) c := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hj hb).symm,
        hins (J.erase j) b (fun hm => hb (Finset.mem_of_mem_erase hm)) c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h2 : ∑ i, o b i * ((c a : ℝ) * I J (c - Pi.single a 1 + Pi.single i 1)) =
        (c a : ℝ) * I (insert b J) (c - Pi.single a 1) := by
      rw [hins J b hb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h3 : ∑ i, o b i * (if i = a then I J c else 0) = o b a * I J c := by
      rw [Finset.sum_eq_single a (fun i _ hi => by rw [if_neg hi, mul_zero])
        (fun h => absurd (Finset.mem_univ a) h), if_pos rfl]
    have hmain : ∀ i, ((n : ℝ) + (insert b J).card + (∑ k, c k : ℕ) - 1) *
        (o b i * I J (c + Pi.single a 1 + Pi.single i 1)) =
        o b i * ∑ j ∈ J, o j a * I (J.erase j) (c + Pi.single i 1) +
          (o b i * (if i = a then I J c else 0) +
            o b i * ((c a : ℝ) * I J (c - Pi.single a 1 + Pi.single i 1))) := by
      intro i
      have hi := ih (c + Pi.single i 1)
      rw [sphA_key (I J) c i a, sphA_sum_add_single] at hi
      rw [Finset.card_insert_of_notMem hb, add_right_comm c]
      push_cast at hi ⊢
      linear_combination o b i * hi
    rw [hins J b hb, Finset.mul_sum, Finset.sum_congr rfl fun i _ => hmain i,
      Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3, Finset.sum_insert hb,
      Finset.erase_insert hb]
    ring

/-- The component Wick rule for the surface measure. -/
theorem sphA_wick_coord (n : ℕ) [NeZero n] {ι : Type*} [DecidableEq ι]
    (o : ι → EuclideanSpace ℝ (Fin n)) (J : Finset ι) (a : Fin n) :
    ((n : ℝ) + J.card - 1) * ∫ u : Sph n, (∏ j ∈ J, inner ℝ u.1 (o j)) * u.1 a ∂(surf n) =
      ∑ j ∈ J, o j a * ∫ u : Sph n, ∏ i ∈ J.erase j, inner ℝ u.1 (o i) ∂(surf n) := by
  have h := sphA_wick_alg (fun j i => o j i)
    (fun K c => ∫ u : Sph n, (∏ j ∈ K, inner ℝ u.1 (o j)) * sphA_mono c u.1 ∂(surf n))
    (fun K b hb c => sphA_int_insert o K b hb c)
    (fun c a => by simpa only [Finset.prod_empty, one_mul] using sphA_moment_step n c a) J 0 a
  simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, add_zero, zero_mul,
    sphA_mono_add_single, sphA_mono_zero, mul_one, one_mul] at h
  exact h

/-- The Wick rule for the surface measure, vector form. -/
theorem sphA_wick_surf (n : ℕ) [NeZero n] {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (w : EuclideanSpace ℝ (Fin n)) (o : ι → EuclideanSpace ℝ (Fin n)) :
    ((n : ℝ) + J.card - 1) *
        ∫ u : Sph n, inner ℝ u.1 w * ∏ j ∈ J, inner ℝ u.1 (o j) ∂(surf n) =
      ∑ j ∈ J, inner ℝ (o j) w * ∫ u : Sph n, ∏ i ∈ J.erase j, inner ℝ u.1 (o i) ∂(surf n) := by
  have hpt : ∀ u : Sph n, inner ℝ u.1 w * ∏ j ∈ J, inner ℝ u.1 (o j) =
      ∑ a, w a * ((∏ j ∈ J, inner ℝ u.1 (o j)) * u.1 a) := by
    intro u
    rw [sphA_inner_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hcoord : ∀ a : Fin n, ((n : ℝ) + J.card - 1) *
      (w a * ∫ u : Sph n, (∏ j ∈ J, inner ℝ u.1 (o j)) * u.1 a ∂(surf n)) =
      ∑ j ∈ J, w a * o j a * ∫ u : Sph n, ∏ i ∈ J.erase j, inner ℝ u.1 (o i) ∂(surf n) := by
    intro a
    rw [mul_left_comm, sphA_wick_coord n o J a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [hpt]
  rw [sphA_integral_sum _ _ (sphA_continuous_coord o J), Finset.mul_sum,
    Finset.sum_congr rfl fun a _ => hcoord a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sphA_inner_eq_sum, Finset.sum_mul]

/-! ### The uniform law -/

/-- The area of the unit sphere is nonzero in nonzero dimension. -/
theorem sphA_area_ne_zero (n : ℕ) [NeZero n] : (surf n) Set.univ ≠ 0 := by
  unfold surf
  exact fun h0 => Measure.toSphere_ne_zero _ (Measure.measure_univ_eq_zero.mp h0)

/-- The area of the unit sphere is finite. -/
theorem sphA_area_ne_top (n : ℕ) : (surf n) Set.univ ≠ ⊤ := by
  unfold surf
  exact measure_ne_top _ _

/-- The surface integral of one coordinate vanishes. -/
theorem sphA_moment_coord (n : ℕ) [NeZero n] (a : Fin n) :
    ∫ u : Sph n, u.1 a ∂(surf n) = 0 := by
  simpa only [sphA_mono_add_single, sphA_mono_zero, one_mul] using sphA_moment_odd n 0 a rfl

/-- The uniform law on the unit sphere is a probability measure. -/
theorem unif_prob (n : ℕ) [NeZero n] : IsProbabilityMeasure (unif n) := by
  constructor
  rw [unif, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (sphA_area_ne_zero n) (sphA_area_ne_top n)

/-- Every linear form has mean zero under the uniform law on the unit sphere. -/
theorem unif_mean (n : ℕ) [NeZero n] (w : EuclideanSpace ℝ (Fin n)) :
    ∫ u : Sph n, inner ℝ (u : EuclideanSpace ℝ (Fin n)) w ∂(unif n) = 0 := by
  rw [unif, integral_smul_measure]
  simp only [sphA_inner_eq_sum]
  rw [sphA_integral_sum _ _ (sphA_continuous_apply n)]
  simp only [sphA_moment_coord n, mul_zero, Finset.sum_const_zero, smul_zero]

/-- The one-pair Wick rule for the uniform law on the unit sphere. -/
theorem unif_wick (n : ℕ) [NeZero n] {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (w : EuclideanSpace ℝ (Fin n)) (o : ι → EuclideanSpace ℝ (Fin n)) :
    ((n : ℝ) + J.card - 1) *
        ∫ u : Sph n, inner ℝ (u : EuclideanSpace ℝ (Fin n)) w *
          ∏ j ∈ J, inner ℝ (u : EuclideanSpace ℝ (Fin n)) (o j) ∂(unif n) =
      ∑ j ∈ J, inner ℝ (o j) w *
        ∫ u : Sph n, ∏ i ∈ J.erase j, inner ℝ (u : EuclideanSpace ℝ (Fin n)) (o i) ∂(unif n) := by
  rw [unif]
  simp only [integral_smul_measure, smul_eq_mul]
  rw [mul_left_comm, sphA_wick_surf n J w o, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## Part 2. Paths in a simple graph -/

/-- In a path that starts with the edge `z z'`, the only edge containing `z` is `s(z, z')`. -/
theorem first_edge_unique {V : Type*} {G : SimpleGraph V} {z z' y : V} (h : G.Adj z z')
    (p : G.Walk z' y) (hp : (SimpleGraph.Walk.cons h p).IsPath) (e : Sym2 V)
    (he : e ∈ (SimpleGraph.Walk.cons h p).edges) (hz : z ∈ e) : e = s(z, z') := by
  rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
  rcases he with he | he
  · exact he
  · obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hz
    exact absurd (SimpleGraph.Walk.fst_mem_support_of_mem_edges p he)
      ((SimpleGraph.Walk.cons_isPath_iff h p).mp hp).2

/-- Every vertex in the support of a walk is its start or lies on one of its edges. -/
theorem mem_support_edge {V : Type*} {G : SimpleGraph V} {z' y : V} (p : G.Walk z' y) (z : V)
    (hz : z ∈ p.support) : z = z' ∨ ∃ e ∈ p.edges, z ∈ e := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact Or.inl hz
  | @cons u v w h q ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · rw [SimpleGraph.Walk.edges_cons]
      rcases ih hz with hzv | ⟨e, he, hze⟩
      · exact Or.inr ⟨s(u, v), List.mem_cons_self, hzv ▸ Sym2.mem_mk_right u v⟩
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hze⟩

/-- A path between fixed ends is determined by its set of edges. -/
theorem path_eq_of_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V} (p q : G.Walk x y)
    (hp : p.IsPath) (hq : q.IsPath) (h : p.edges.toFinset = q.edges.toFinset) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons h' q' =>
      exact absurd (SimpleGraph.Walk.end_mem_support q')
        ((SimpleGraph.Walk.cons_isPath_iff h' q').mp hq).2
  | @cons u v w huv p' ih =>
    cases q with
    | nil =>
      exact absurd (SimpleGraph.Walk.end_mem_support p')
        ((SimpleGraph.Walk.cons_isPath_iff huv p').mp hp).2
    | @cons _ v' _ huv' q' =>
      have hmem : s(u, v) ∈ (SimpleGraph.Walk.cons huv' q').edges := by
        rw [← List.mem_toFinset, ← h, SimpleGraph.Walk.edges_cons, List.toFinset_cons]
        exact Finset.mem_insert_self _ _
      have hv : v = v' :=
        Sym2.congr_right.mp (first_edge_unique huv' q' hq _ hmem (Sym2.mem_mk_left u v))
      subst hv
      have hp' := (SimpleGraph.Walk.cons_isPath_iff huv p').mp hp
      have hq' := (SimpleGraph.Walk.cons_isPath_iff huv' q').mp hq
      have hnp : s(u, v) ∉ p'.edges.toFinset := fun hm =>
        hp'.2 (SimpleGraph.Walk.fst_mem_support_of_mem_edges p' (List.mem_toFinset.mp hm))
      have hnq : s(u, v) ∉ q'.edges.toFinset := fun hm =>
        hq'.2 (SimpleGraph.Walk.fst_mem_support_of_mem_edges q' (List.mem_toFinset.mp hm))
      rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.toFinset_cons,
        List.toFinset_cons] at h
      have htail : p'.edges.toFinset = q'.edges.toFinset := by
        rw [← Finset.erase_insert hnp, h, Finset.erase_insert hnq]
      rw [ih q' hp'.1 hq'.1 htail]

/-- The edge set of a path has as many elements as the path has steps. -/
theorem card_edges_toFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) : p.edges.toFinset.card = p.length := by
  rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, SimpleGraph.Walk.length_edges]

/-- An injective family of `m` elements of a subtype takes `m` distinct values. -/
theorem card_image_val {α : Type*} [DecidableEq α] {E : Set α} {m : ℕ} (ε : Fin m → E)
    (hε : Function.Injective ε) : (Finset.univ.image (fun i => (ε i : α))).card = m := by
  rw [Finset.card_image_of_injective (f := fun i => (ε i : α)) Finset.univ
    (Subtype.val_injective.comp hε), Finset.card_univ, Fintype.card_fin]

/-- The injective `m`-tuples in a subtype whose value set is a given `m`-element set number `m!`. -/
theorem card_injective_image_eq {α : Type*} [DecidableEq α] {E : Set α} [Fintype E] (T : Finset α)
    (hT : ∀ a ∈ T, a ∈ E) (m : ℕ) (hm : T.card = m) :
    (Finset.univ.filter (fun ε : Fin m → E =>
      Function.Injective ε ∧ Finset.univ.image (fun i => (ε i : α)) = T)).card = m.factorial := by
  have hcard : (Finset.univ : Finset (Fin m ↪ T)).card = m.factorial := by
    rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hm,
      Nat.descFactorial_self]
  rw [← hcard]
  refine Finset.card_bij (fun ε hε => ⟨fun k => ⟨(ε k : α), ?_⟩, ?_⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · rw [← (Finset.mem_filter.mp hε).2.2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  · intro a b hab
    exact (Finset.mem_filter.mp hε).2.1 (Subtype.ext (Subtype.mk.inj hab))
  · intro ε₁ _ ε₂ _ h
    funext k
    exact Subtype.ext (Subtype.mk.inj (DFunLike.congr_fun h k))
  · intro f _
    have hinj : Function.Injective (fun k => (⟨(f k : α), hT _ (f k).2⟩ : E)) :=
      fun a b hab => f.injective (Subtype.ext (Subtype.mk.inj hab))
    exact ⟨fun k => ⟨(f k : α), hT _ (f k).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj,
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun k _ => (f k).2)
        (hm.trans (card_image_val _ hinj).symm).le⟩, rfl⟩

open Classical in
/-- The edge listings of the paths of length `m` between two vertices number `m!` per path. -/
theorem card_enum_nat {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (m : ℕ) :
    (Finset.univ.filter (fun ε : Fin m → G.edgeSet => ∃ p : G.Walk x y, p.IsPath ∧
      Function.Injective ε ∧
        Finset.univ.image (fun i => (ε i : Sym2 V)) = p.edges.toFinset)).card =
      m.factorial * (Finset.univ.filter (fun p : G.Path x y => p.1.length = m)).card := by
  have hunion : (Finset.univ.filter (fun ε : Fin m → G.edgeSet => ∃ p : G.Walk x y, p.IsPath ∧
      Function.Injective ε ∧
        Finset.univ.image (fun i => (ε i : Sym2 V)) = p.edges.toFinset)) =
      (Finset.univ.filter (fun p : G.Path x y => p.1.length = m)).biUnion (fun p =>
        Finset.univ.filter (fun ε : Fin m → G.edgeSet => Function.Injective ε ∧
          Finset.univ.image (fun i => (ε i : Sym2 V)) = p.1.edges.toFinset)) := by
    ext ε
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨-, p, hp, hinj, himg⟩
      exact ⟨⟨p, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (card_edges_toFinset p hp).symm.trans
          ((congrArg Finset.card himg).symm.trans (card_image_val ε hinj))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, himg⟩⟩
    · rintro ⟨p, -, hε⟩
      exact ⟨Finset.mem_univ _, p.1, p.2, (Finset.mem_filter.mp hε).2⟩
  rw [hunion]
  refine (Finset.card_biUnion ?_).trans ((Finset.sum_const_nat ?_).trans (mul_comm _ _))
  · intro p _ q _ hpq
    exact Finset.disjoint_left.mpr fun ε hε₁ hε₂ =>
      hpq (Subtype.ext (path_eq_of_edges p.1 q.1 p.2 q.2
        ((Finset.mem_filter.mp hε₁).2.2.symm.trans (Finset.mem_filter.mp hε₂).2.2)))
  · intro p hp
    exact card_injective_image_eq _
      (fun a ha => p.1.edges_subset_edgeSet (List.mem_toFinset.mp ha)) m
      ((card_edges_toFinset p.1 p.2).trans (Finset.mem_filter.mp hp).2)

open Classical in
/-- The repetition-free listings of the edges of the paths of length `m` number `m!` per path. -/
theorem card_enum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (m : ℕ) :
    (∑ ε : Fin m → G.edgeSet,
        if (∃ p : G.Walk x y, p.IsPath ∧ Function.Injective ε ∧
          Finset.univ.image (fun i => (ε i : Sym2 V)) = p.edges.toFinset) then (1 : ℝ) else 0) =
      (m.factorial : ℝ) * ((Finset.univ.filter (fun p : G.Path x y => p.1.length = m)).card : ℝ) := by
  rw [Finset.sum_boole, card_enum_nat G x y m, Nat.cast_mul]

/-! ## Part 3. The model, the loop weight, and the limit -/

/-! ## The model: spins on the sphere, bonds, moments -/

/-- The vector at a point: the spin `√n • u` at a site, the fixed vector `w0` at the mark. -/
noncomputable def vec {V : Type*} {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n)) (ω : V → Sph n) :
    Option V → EuclideanSpace ℝ (Fin n)
  | some v => Real.sqrt n • (ω v : EuclideanSpace ℝ (Fin n))
  | none => w0

/-- The value of a bond: the dot product of the vectors at its two ends. -/
noncomputable def bond {V : Type*} {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n)) (b : Option V × Option V)
    (ω : V → Sph n) : ℝ :=
  inner ℝ (vec w0 ω b.1) (vec w0 ω b.2)

/-- Independent uniform spins: the product law on configurations. -/
noncomputable def conf (V : Type*) [Fintype V] (n : ℕ) : Measure (V → Sph n) :=
  Measure.pi fun _ => unif n

/-- A head bond times the product of the bonds listed in `R`. -/
noncomputable def integrand {V ι : Type*} {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n))
    (β : ι → Option V × Option V) (h : Option V × Option V) (R : Finset ι) (ω : V → Sph n) : ℝ :=
  bond w0 h ω * ∏ j ∈ R, bond w0 (β j) ω

/-- The moment of a head bond and the bonds listed in `R` under independent uniform spins. -/
noncomputable def Wm {V ι : Type*} [Fintype V] {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n))
    (β : ι → Option V × Option V) (h : Option V × Option V) (R : Finset ι) : ℝ :=
  ∫ ω, integrand w0 β h R ω ∂(conf V n)

theorem conf_prob (V : Type*) [Fintype V] (n : ℕ) [NeZero n] : IsProbabilityMeasure (conf V n) := by
  haveI : IsProbabilityMeasure (unif n) := unif_prob n
  unfold conf
  infer_instance

theorem continuous_vec {V : Type*} {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n)) (p : Option V) :
    Continuous fun ω : V → Sph n => vec w0 ω p := by
  cases p with
  | none => exact continuous_const
  | some v => exact continuous_const.smul (continuous_subtype_val.comp (continuous_apply v))

theorem continuous_bond {V : Type*} {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n)) (b : Option V × Option V) :
    Continuous fun ω : V → Sph n => bond w0 b ω :=
  (continuous_vec w0 b.1).inner (continuous_vec w0 b.2)

theorem continuous_integrand {V ι : Type*} {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n))
    (β : ι → Option V × Option V) (h : Option V × Option V) (R : Finset ι) :
    Continuous (integrand (n := n) w0 β h R) :=
  (continuous_bond w0 h).mul (continuous_finset_prod R fun j _ => continuous_bond w0 (β j))

/-- Integrating one spin first: the product law is kept when one coordinate is redrawn. -/
theorem conf_update {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) [NeZero n] (v : V)
    (F : (V → Sph n) → ℝ) (hF : Continuous F) :
    ∫ ω, F ω ∂(conf V n) = ∫ ω, ∫ z, F (Function.update ω v z) ∂(unif n) ∂(conf V n) := by
  haveI : IsProbabilityMeasure (unif n) := unif_prob n
  haveI : IsProbabilityMeasure (conf V n) := conf_prob V n
  have hg : Continuous fun p : (V → Sph n) × Sph n => Function.update p.1 v p.2 :=
    continuous_fst.update v continuous_snd
  have hmap : Measure.map (fun p : (V → Sph n) × Sph n => Function.update p.1 v p.2)
      ((conf V n).prod (unif n)) = conf V n := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hg.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (fun p : (V → Sph n) × Sph n => Function.update p.1 v p.2) ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (Function.update s v Set.univ)) ×ˢ (s v) := by
      ext ⟨ω, z⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun i => ?_, ?_⟩
        · by_cases hi : i = v
          · subst hi
            simp
          · have h3 := h i
            rw [Function.update_of_ne hi] at h3
            rw [Function.update_of_ne hi]
            exact h3
        · have h3 := h v
          rwa [Function.update_self] at h3
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i = v
        · subst hi
          rwa [Function.update_self]
        · have h3 := h1 i
          rw [Function.update_of_ne hi] at h3
          rwa [Function.update_of_ne hi]
    have h1 : ∀ i, (unif n) (Function.update s v Set.univ i) =
        Function.update (fun k => (unif n) (s k)) v 1 i := by
      intro i
      by_cases hi : i = v
      · subst hi
        simp
      · simp [Function.update_of_ne hi]
    rw [hpre, Measure.prod_prod, conf, Measure.pi_pi]
    simp_rw [h1]
    rw [Finset.prod_update_of_mem (Finset.mem_univ v), one_mul, Finset.sdiff_singleton_eq_erase,
      Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
  calc ∫ ω, F ω ∂(conf V n)
      = ∫ ω, F ω ∂(Measure.map (fun p : (V → Sph n) × Sph n => Function.update p.1 v p.2)
          ((conf V n).prod (unif n))) := by rw [hmap]
    _ = ∫ p, F (Function.update p.1 v p.2) ∂((conf V n).prod (unif n)) :=
        integral_map hg.measurable.aemeasurable hF.aestronglyMeasurable
    _ = ∫ ω, ∫ z, F (Function.update ω v z) ∂(unif n) ∂(conf V n) :=
        integral_prod _ ((hF.comp hg).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))

/-- The Wick rule for one spin of length `√n`. -/
theorem site_wick (n : ℕ) [NeZero n] {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (w : EuclideanSpace ℝ (Fin n)) (o : ι → EuclideanSpace ℝ (Fin n)) :
    ((n : ℝ) + J.card - 1) *
        ∫ z : Sph n, inner ℝ (Real.sqrt n • (z : EuclideanSpace ℝ (Fin n))) w *
          ∏ j ∈ J, inner ℝ (Real.sqrt n • (z : EuclideanSpace ℝ (Fin n))) (o j) ∂(unif n) =
      (n : ℝ) * ∑ j ∈ J, inner ℝ (o j) w *
        ∫ z : Sph n, ∏ i ∈ J.erase j,
          inner ℝ (Real.sqrt n • (z : EuclideanSpace ℝ (Fin n))) (o i) ∂(unif n) := by
  have h := unif_wick n J (Real.sqrt n • w) (fun j => Real.sqrt n • o j)
  simp only [real_inner_smul_left, real_inner_smul_right] at h ⊢
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc (Real.sqrt n), Real.mul_self_sqrt (Nat.cast_nonneg n), mul_assoc]

/-! ## Integrating out one pair of strands at a site -/

/-- The bonds listed in `R` that touch the site `v`. -/
def partners {V ι : Type*} [DecidableEq V] (β : ι → Option V × Option V) (v : V) (R : Finset ι) :
    Finset ι :=
  R.filter fun j => (β j).1 = some v ∨ (β j).2 = some v

/-- The end of the bond `j` away from the site `v`. -/
def other {V ι : Type*} [DecidableEq V] (β : ι → Option V × Option V) (v : V) (j : ι) : Option V :=
  if (β j).1 = some v then (β j).2 else (β j).1

theorem vec_update_ne {V : Type*} [DecidableEq V] {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n))
    (ω : V → Sph n) (v : V) (z : Sph n) (p : Option V) (hp : p ≠ some v) :
    vec w0 (Function.update ω v z) p = vec w0 ω p := by
  cases p with
  | none => rfl
  | some u =>
    have hu : u ≠ v := fun h => hp (congrArg some h)
    simp only [vec, Function.update_of_ne hu]

theorem vec_update_self {V : Type*} [DecidableEq V] {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n))
    (ω : V → Sph n) (v : V) (z : Sph n) :
    vec w0 (Function.update ω v z) (some v) = Real.sqrt n • (z : EuclideanSpace ℝ (Fin n)) := by
  simp only [vec, Function.update_self]

theorem other_ne {V ι : Type*} [DecidableEq V] (β : ι → Option V × Option V)
    (hβ : ∀ j, (β j).1 ≠ (β j).2) (v : V) (j : ι) : other β v j ≠ some v := by
  unfold other
  split_ifs with h1
  · exact fun h2 => hβ j (h1.trans h2.symm)
  · exact h1

/-- A bond that touches `v`, after the spin at `v` is redrawn as `z`. -/
theorem bond_update_touch {V ι : Type*} [DecidableEq V] {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n))
    (β : ι → Option V × Option V) (hβ : ∀ j, (β j).1 ≠ (β j).2) (ω : V → Sph n) (v : V) (z : Sph n)
    (j : ι) (hj : (β j).1 = some v ∨ (β j).2 = some v) :
    bond w0 (β j) (Function.update ω v z) =
      inner ℝ (Real.sqrt n • (z : EuclideanSpace ℝ (Fin n))) (vec w0 ω (other β v j)) := by
  unfold bond other
  by_cases h1 : (β j).1 = some v
  · have h2 : (β j).2 ≠ some v := fun h => hβ j (h1.trans h.symm)
    rw [if_pos h1, h1, vec_update_self, vec_update_ne w0 ω v z _ h2]
  · have h2 : (β j).2 = some v := hj.resolve_left h1
    rw [if_neg h1, h2, vec_update_self, vec_update_ne w0 ω v z _ h1, real_inner_comm]

/-- A bond that does not touch `v` is not changed when the spin at `v` is redrawn. -/
theorem bond_update_far {V : Type*} [DecidableEq V] {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n))
    (b : Option V × Option V) (ω : V → Sph n) (v : V) (z : Sph n) (h1 : b.1 ≠ some v)
    (h2 : b.2 ≠ some v) : bond w0 b (Function.update ω v z) = bond w0 b ω := by
  unfold bond
  rw [vec_update_ne w0 ω v z _ h1, vec_update_ne w0 ω v z _ h2]

/-- The product of the listed bonds after the spin at `v` is redrawn as `z`. -/
theorem prod_bond_update {V ι : Type*} [DecidableEq V] {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n))
    (β : ι → Option V × Option V) (hβ : ∀ j, (β j).1 ≠ (β j).2) (ω : V → Sph n) (v : V) (z : Sph n)
    (R : Finset ι) :
    ∏ j ∈ R, bond w0 (β j) (Function.update ω v z) =
      (∏ j ∈ R.filter (fun j => ¬((β j).1 = some v ∨ (β j).2 = some v)), bond w0 (β j) ω) *
        ∏ j ∈ partners β v R,
          inner ℝ (Real.sqrt n • (z : EuclideanSpace ℝ (Fin n))) (vec w0 ω (other β v j)) := by
  rw [mul_comm, ← Finset.prod_filter_mul_prod_filter_not R
    (fun j => (β j).1 = some v ∨ (β j).2 = some v)]
  unfold partners
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    exact bond_update_touch w0 β hβ ω v z j (Finset.mem_filter.mp hj).2
  · refine Finset.prod_congr rfl fun j hj => ?_
    have h := (Finset.mem_filter.mp hj).2
    exact bond_update_far w0 (β j) ω v z (fun h1 => h (Or.inl h1)) (fun h2 => h (Or.inr h2))

theorem bond_mk {V : Type*} {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n)) (p q : Option V) (ω : V → Sph n) :
    bond w0 (p, q) ω = inner ℝ (vec w0 ω p) (vec w0 ω q) :=
  rfl

/-- A strand that is open at a site where no other strand ends has moment zero. -/
theorem Wm_open_zero (n : ℕ) [NeZero n] (w0 : EuclideanSpace ℝ (Fin n)) {V ι : Type*} [Fintype V]
    [DecidableEq V] (β : ι → Option V × Option V) (hβ : ∀ j, (β j).1 ≠ (β j).2) (v : V) (q : Option V)
    (hq : q ≠ some v) (R : Finset ι) (hR : partners β v R = ∅) :
    Wm (n := n) w0 β (some v, q) R = 0 := by
  unfold Wm
  rw [conf_update n v _ (continuous_integrand w0 β (some v, q) R)]
  have hpt : ∀ ω : V → Sph n,
      ∫ z, integrand w0 β (some v, q) R (Function.update ω v z) ∂(unif n) = 0 := by
    intro ω
    have h1 : ∀ z : Sph n, integrand w0 β (some v, q) R (Function.update ω v z) =
        (∏ j ∈ R.filter (fun j => ¬((β j).1 = some v ∨ (β j).2 = some v)), bond w0 (β j) ω) *
          (Real.sqrt n * inner ℝ (z : EuclideanSpace ℝ (Fin n)) (vec w0 ω q)) := by
      intro z
      unfold integrand
      rw [prod_bond_update w0 β hβ ω v z R, hR, Finset.prod_empty, mul_one, bond_mk,
        vec_update_self, vec_update_ne w0 ω v z q hq, real_inner_smul_left, mul_comm]
    simp_rw [h1]
    rw [integral_const_mul, integral_const_mul, unif_mean, mul_zero, mul_zero]
  simp_rw [hpt]
  exact integral_zero _ _

/-- Integrating out one pair of strands at the site `v`, multiplied form. -/
theorem Wm_open (n : ℕ) [NeZero n] (w0 : EuclideanSpace ℝ (Fin n)) {V ι : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq ι] (β : ι → Option V × Option V) (hβ : ∀ j, (β j).1 ≠ (β j).2)
    (v : V) (q : Option V) (hq : q ≠ some v) (R : Finset ι) :
    ((n : ℝ) + (partners β v R).card - 1) * Wm (n := n) w0 β (some v, q) R =
      (n : ℝ) * ∑ j ∈ partners β v R, Wm (n := n) w0 β (other β v j, q) (R.erase j) := by
  haveI : IsProbabilityMeasure (unif n) := unif_prob n
  haveI : IsProbabilityMeasure (conf V n) := conf_prob V n
  have hG : Continuous fun ω : V → Sph n =>
      (n : ℝ) * ∑ j ∈ partners β v R, integrand w0 β (other β v j, q) (R.erase j) ω :=
    continuous_const.mul (continuous_finset_sum _ fun j _ => continuous_integrand w0 β _ _)
  have hR : (n : ℝ) * ∑ j ∈ partners β v R, Wm (n := n) w0 β (other β v j, q) (R.erase j) =
      ∫ ω, (n : ℝ) * ∑ j ∈ partners β v R,
        integrand w0 β (other β v j, q) (R.erase j) ω ∂(conf V n) := by
    unfold Wm
    rw [integral_const_mul, integral_finset_sum]
    intro j _
    exact (continuous_integrand w0 β _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hR, conf_update n v _ hG]
  unfold Wm
  rw [conf_update n v _ (continuous_integrand w0 β (some v, q) R), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  beta_reduce
  have h1 : ∀ z : Sph n, integrand w0 β (some v, q) R (Function.update ω v z) =
      (∏ j ∈ R.filter (fun j => ¬((β j).1 = some v ∨ (β j).2 = some v)), bond w0 (β j) ω) *
        (inner ℝ (Real.sqrt n • (z : EuclideanSpace ℝ (Fin n))) (vec w0 ω q) *
          ∏ j ∈ partners β v R,
            inner ℝ (Real.sqrt n • (z : EuclideanSpace ℝ (Fin n))) (vec w0 ω (other β v j))) := by
    intro z
    unfold integrand
    rw [prod_bond_update w0 β hβ ω v z R, bond_mk, vec_update_self, vec_update_ne w0 ω v z q hq]
    ring
  have h2 : ∀ j ∈ partners β v R, ∀ z : Sph n,
      integrand w0 β (other β v j, q) (R.erase j) (Function.update ω v z) =
        (inner ℝ (vec w0 ω (other β v j)) (vec w0 ω q) *
          ∏ j ∈ R.filter (fun j => ¬((β j).1 = some v ∨ (β j).2 = some v)), bond w0 (β j) ω) *
          ∏ i ∈ (partners β v R).erase j,
            inner ℝ (Real.sqrt n • (z : EuclideanSpace ℝ (Fin n))) (vec w0 ω (other β v i)) := by
    intro j hj z
    have hjt : (β j).1 = some v ∨ (β j).2 = some v := (Finset.mem_filter.mp hj).2
    have hfar : (R.erase j).filter (fun j => ¬((β j).1 = some v ∨ (β j).2 = some v)) =
        R.filter (fun j => ¬((β j).1 = some v ∨ (β j).2 = some v)) := by
      rw [Finset.filter_erase]
      exact Finset.erase_eq_of_notMem fun hmem => (Finset.mem_filter.mp hmem).2 hjt
    have hnear : partners β v (R.erase j) = (partners β v R).erase j := by
      unfold partners
      exact Finset.filter_erase _ _ _
    unfold integrand
    rw [prod_bond_update w0 β hβ ω v z (R.erase j), hfar, hnear, bond_mk,
      vec_update_ne w0 ω v z _ (other_ne β hβ v j), vec_update_ne w0 ω v z q hq]
    ring
  have hL : ∫ z, integrand w0 β (some v, q) R (Function.update ω v z) ∂(unif n) =
      (∏ j ∈ R.filter (fun j => ¬((β j).1 = some v ∨ (β j).2 = some v)), bond w0 (β j) ω) *
        ∫ z : Sph n, inner ℝ (Real.sqrt n • (z : EuclideanSpace ℝ (Fin n))) (vec w0 ω q) *
          ∏ j ∈ partners β v R,
            inner ℝ (Real.sqrt n • (z : EuclideanSpace ℝ (Fin n))) (vec w0 ω (other β v j))
          ∂(unif n) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall h1)
  have hRj : ∀ j ∈ partners β v R,
      ∫ z, integrand w0 β (other β v j, q) (R.erase j) (Function.update ω v z) ∂(unif n) =
        (inner ℝ (vec w0 ω (other β v j)) (vec w0 ω q) *
          ∏ j ∈ R.filter (fun j => ¬((β j).1 = some v ∨ (β j).2 = some v)), bond w0 (β j) ω) *
          ∫ z : Sph n, ∏ i ∈ (partners β v R).erase j,
            inner ℝ (Real.sqrt n • (z : EuclideanSpace ℝ (Fin n))) (vec w0 ω (other β v i))
            ∂(unif n) := by
    intro j hj
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall (h2 j hj))
  have hint : ∀ j ∈ partners β v R, Integrable (fun z : Sph n =>
      integrand w0 β (other β v j, q) (R.erase j) (Function.update ω v z)) (unif n) := fun j _ =>
    ((continuous_integrand w0 β _ _).comp
      (continuous_const.update v continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hL, integral_const_mul, integral_finset_sum _ hint, Finset.sum_congr rfl hRj, mul_left_comm,
    site_wick n (partners β v R) (vec w0 ω q) (fun j => vec w0 ω (other β v j))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## The loop weight -/

/-- The Wick factor of a site where `d` strands meet, as a function of the number of components. -/
noncomputable def cfac (d : ℕ) (t : ℝ) : ℝ :=
  if d = 2 then 1 else if d ≤ 1 then 0 else t / (t + (d : ℝ) - 2)

/-- The next strand: a listed bond becomes the head; nothing left has weight one. -/
noncomputable def nextS {V ι : Type*} [DecidableEq ι] (β : ι → Option V × Option V)
    (f : Option V × Option V → Finset ι → ℝ) (R : Finset ι) : ℝ :=
  if h : R.Nonempty then f (β h.choose) (R.erase h.choose) else 1

/-- A strand open at the site `v` is joined to each other strand ending at `v` in turn. -/
noncomputable def openS {V ι : Type*} [DecidableEq V] [DecidableEq ι] (β : ι → Option V × Option V)
    (f : Option V × Option V → Finset ι → ℝ) (v : V) (q : Option V) (R : Finset ι) (t : ℝ) : ℝ :=
  cfac ((partners β v R).card + 1) t * ∑ j ∈ partners β v R, f (other β v j, q) (R.erase j)

/-- One step of the loop expansion on a head bond and the listed bonds `R`. -/
noncomputable def stepS {V ι : Type*} [DecidableEq V] [DecidableEq ι] (β : ι → Option V × Option V)
    (f : Option V × Option V → Finset ι → ℝ) (h : Option V × Option V) (R : Finset ι) (t : ℝ) : ℝ :=
  match h with
  | (none, none) => nextS β f R
  | (none, some w) => openS β f w none R t
  | (some v, q) => if q = some v then t * nextS β f R else openS β f v q R t

/-- The loop weight of a head bond and the listed bonds `R` at `t` components: every closed loop
carries `t`, every joining at a site where `d` strands meet carries `t / (t + d - 2)`. -/
noncomputable def rho {V ι : Type*} [DecidableEq V] [DecidableEq ι] (β : ι → Option V × Option V) :
    ℕ → Option V × Option V → Finset ι → ℝ → ℝ
  | 0, _, _, _ => 0
  | k + 1, h, R, t => stepS β (fun h' R' => rho β k h' R' t) h R t

theorem cfac_two (t : ℝ) : cfac 2 t = 1 := by
  simp [cfac]

theorem cfac_one (t : ℝ) : cfac 1 t = 0 := by
  simp [cfac]

theorem cfac_ge (d : ℕ) (hd : 3 ≤ d) (t : ℝ) : cfac d t = t / (t + (d : ℝ) - 2) := by
  have h2 : d ≠ 2 := by omega
  have h1 : ¬ d ≤ 1 := by omega
  simp [cfac, h2, h1]

/-- Integrating out one pair of strands at the site `v`. -/
theorem Wm_open_cfac (n : ℕ) [NeZero n] (w0 : EuclideanSpace ℝ (Fin n)) {V ι : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq ι] (β : ι → Option V × Option V) (hβ : ∀ j, (β j).1 ≠ (β j).2)
    (v : V) (q : Option V) (hq : q ≠ some v) (R : Finset ι) :
    Wm (n := n) w0 β (some v, q) R =
      cfac ((partners β v R).card + 1) n *
        ∑ j ∈ partners β v R, Wm (n := n) w0 β (other β v j, q) (R.erase j) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmain := Wm_open n w0 β hβ v q hq R
  rcases Nat.lt_or_ge (partners β v R).card 2 with hlt | hge
  · rcases Nat.eq_zero_or_pos (partners β v R).card with h0 | hpos
    · rw [h0, zero_add, cfac_one, zero_mul]
      exact Wm_open_zero n w0 β hβ v q hq R (Finset.card_eq_zero.mp h0)
    · have h1 : (partners β v R).card = 1 := by omega
      rw [h1, cfac_two, one_mul]
      rw [h1] at hmain
      have h3 : (n : ℝ) + ((1 : ℕ) : ℝ) - 1 = n := by
        push_cast
        ring
      rw [h3] at hmain
      exact mul_left_cancel₀ hn hmain
  · rw [cfac_ge _ (by omega)]
    have hpos : (0 : ℝ) < (n : ℝ) + (((partners β v R).card + 1 : ℕ) : ℝ) - 2 := by
      have h2 : (2 : ℝ) ≤ ((partners β v R).card : ℝ) := by exact_mod_cast hge
      push_cast
      linarith [h2, (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', ← hmain]
    push_cast
    ring

/-- A head bond of constant value `c` factors out, and a listed bond becomes the head. -/
theorem Wm_closed (n : ℕ) [NeZero n] (w0 : EuclideanSpace ℝ (Fin n)) {V ι : Type*} [Fintype V]
    [DecidableEq ι] (β : ι → Option V × Option V) (h : Option V × Option V) (c : ℝ)
    (hc : ∀ ω : V → Sph n, bond w0 h ω = c) (R : Finset ι) :
    Wm (n := n) w0 β h R = c * nextS β (fun h' R' => Wm (n := n) w0 β h' R') R := by
  haveI : IsProbabilityMeasure (conf V n) := conf_prob V n
  unfold Wm nextS
  split_ifs with hne
  · rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    unfold integrand
    rw [hc ω, Finset.mul_prod_erase R (fun j => bond w0 (β j) ω) hne.choose_spec]
  · have hR : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hR
    simp [integrand, hc]

/-- The spin at a site has squared length `n`. -/
theorem bond_self (n : ℕ) (w0 : EuclideanSpace ℝ (Fin n)) {V : Type*} (v : V) (ω : V → Sph n) :
    bond w0 (some v, some v) ω = n := by
  have hu : ‖((ω v : Sph n) : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp (ω v).2
  rw [bond_mk]
  simp only [vec]
  rw [real_inner_self_eq_norm_sq, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg n)]

/-- **The loop expansion is exact at every whole number of components.** The moment of a head bond
and listed bonds under independent uniform spins on the sphere `|s|² = n` is the loop weight at `n`. -/
theorem Wm_eq_rho (n : ℕ) [NeZero n] (w0 : EuclideanSpace ℝ (Fin n)) (hw : inner ℝ w0 w0 = 1)
    {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] (β : ι → Option V × Option V)
    (hβ : ∀ j, (β j).1 ≠ (β j).2) :
    ∀ (k : ℕ) (h : Option V × Option V) (R : Finset ι), R.card < k →
      Wm (n := n) w0 β h R = rho β k h R n := by
  intro k
  induction k with
  | zero =>
    intro h R hR
    exact absurd hR (Nat.not_lt_zero _)
  | succ k ih =>
    intro h R hR
    have hnext : nextS β (fun h' R' => Wm (n := n) w0 β h' R') R =
        nextS β (fun h' R' => rho β k h' R' n) R := by
      unfold nextS
      split_ifs with hne
      · exact ih _ _ (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hne.choose_spec)
          (Nat.lt_succ_iff.mp hR))
      · rfl
    have hopen : ∀ (v : V) (q : Option V), q ≠ some v →
        Wm (n := n) w0 β (some v, q) R = openS β (fun h' R' => rho β k h' R' n) v q R n := by
      intro v q hq
      unfold openS
      rw [Wm_open_cfac n w0 β hβ v q hq R]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      exact ih _ _ (lt_of_lt_of_le
        (Finset.card_erase_lt_of_mem (Finset.mem_filter.mp hj).1) (Nat.lt_succ_iff.mp hR))
    obtain ⟨p, q⟩ := h
    cases p with
    | none =>
      cases q with
      | none =>
        show _ = nextS β (fun h' R' => rho β k h' R' n) R
        rw [← hnext, Wm_closed n w0 β (none, none) 1 (fun _ => hw) R, one_mul]
      | some w =>
        show _ = openS β (fun h' R' => rho β k h' R' n) w none R n
        rw [← hopen w none (Option.some_ne_none w).symm]
        unfold Wm integrand
        simp only [bond_mk, real_inner_comm]
    | some v =>
      show _ = if q = some v then (n : ℝ) * nextS β (fun h' R' => rho β k h' R' n) R
        else openS β (fun h' R' => rho β k h' R' n) v q R n
      split_ifs with hq
      · subst hq
        rw [← hnext, Wm_closed n w0 β (some v, some v) n (bond_self n w0 v) R]
      · exact hopen v q hq

/-! ## The loop weight is a ratio of polynomials -/

/-- A ratio of polynomials whose denominator does not vanish on `[0, ∞)`. -/
def IsRat (f : ℝ → ℝ) : Prop :=
  ∃ P Q : Polynomial ℝ, (∀ t : ℝ, 0 ≤ t → Q.eval t ≠ 0) ∧
    ∀ t : ℝ, 0 ≤ t → f t = P.eval t / Q.eval t

theorem isRat_of_eq (P Q : Polynomial ℝ) (hQ : ∀ t : ℝ, 0 ≤ t → Q.eval t ≠ 0) (f : ℝ → ℝ)
    (hf : ∀ t : ℝ, 0 ≤ t → f t = P.eval t / Q.eval t) : IsRat f :=
  ⟨P, Q, hQ, hf⟩

theorem isRat_const (c : ℝ) : IsRat fun _ => c :=
  isRat_of_eq (Polynomial.C c) 1 (fun t _ => by rw [Polynomial.eval_one]; exact one_ne_zero)
    (fun _ => c) (fun t _ => show c = Polynomial.eval t (Polynomial.C c) / Polynomial.eval t 1 by
      rw [Polynomial.eval_C, Polynomial.eval_one, div_one])

theorem isRat_id : IsRat fun t => t :=
  ⟨Polynomial.X, 1, fun t _ => by simp, fun t _ => by simp⟩

theorem isRat_add {f g : ℝ → ℝ} (hf : IsRat f) (hg : IsRat g) : IsRat fun t => f t + g t := by
  obtain ⟨P1, Q1, hQ1, hf1⟩ := hf
  obtain ⟨P2, Q2, hQ2, hg2⟩ := hg
  refine ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, fun t ht => ?_, fun t ht => ?_⟩
  · rw [Polynomial.eval_mul]
    exact mul_ne_zero (hQ1 t ht) (hQ2 t ht)
  · show f t + g t = _
    rw [hf1 t ht, hg2 t ht, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_mul, div_add_div _ _ (hQ1 t ht) (hQ2 t ht)]
    ring

theorem isRat_mul {f g : ℝ → ℝ} (hf : IsRat f) (hg : IsRat g) : IsRat fun t => f t * g t := by
  obtain ⟨P1, Q1, hQ1, hf1⟩ := hf
  obtain ⟨P2, Q2, hQ2, hg2⟩ := hg
  refine ⟨P1 * P2, Q1 * Q2, fun t ht => ?_, fun t ht => ?_⟩
  · rw [Polynomial.eval_mul]
    exact mul_ne_zero (hQ1 t ht) (hQ2 t ht)
  · show f t * g t = _
    rw [hf1 t ht, hg2 t ht, Polynomial.eval_mul, Polynomial.eval_mul, div_mul_div_comm]

theorem isRat_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i ∈ s, IsRat (f i)) :
    IsRat fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRat_const 0
  | insert a s ha ih =>
    have h3 := isRat_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h3

theorem isRat_cfac (d : ℕ) : IsRat (cfac d) := by
  rcases Nat.lt_or_ge d 3 with hlt | hge
  · rcases Nat.lt_or_ge d 2 with h1 | h2
    · have h : cfac d = fun _ => (0 : ℝ) := by
        funext t
        have h3 : d ≠ 2 := by omega
        have h4 : d ≤ 1 := by omega
        simp [cfac, h3, h4]
      rw [h]
      exact isRat_const 0
    · have h : cfac d = fun _ => (1 : ℝ) := by
        funext t
        have h3 : d = 2 := by omega
        simp [cfac, h3]
      rw [h]
      exact isRat_const 1
  · refine ⟨Polynomial.X, Polynomial.X + Polynomial.C ((d : ℝ) - 2), fun t ht => ?_, fun t _ => ?_⟩
    · have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hge
      have hpos : 0 < t + ((d : ℝ) - 2) := by linarith
      simpa using hpos.ne'
    · rw [cfac_ge d hge]
      simp [add_sub_assoc]

/-- One step of the loop expansion keeps ratios of polynomials. -/
theorem isRat_stepS {V ι : Type*} [DecidableEq V] [DecidableEq ι] (β : ι → Option V × Option V)
    (g : Option V × Option V → Finset ι → ℝ → ℝ) (hg : ∀ h R, IsRat (g h R))
    (h : Option V × Option V) (R : Finset ι) :
    IsRat fun t => stepS β (fun h' R' => g h' R' t) h R t := by
  have hnext : IsRat fun t => nextS β (fun h' R' => g h' R' t) R := by
    unfold nextS
    split_ifs with hne
    · exact hg _ _
    · exact isRat_const 1
  have hopen : ∀ (v : V) (q : Option V),
      IsRat fun t => openS β (fun h' R' => g h' R' t) v q R t := by
    intro v q
    unfold openS
    exact isRat_mul (isRat_cfac _) (isRat_sum _ _ fun j _ => hg _ _)
  obtain ⟨p, q⟩ := h
  cases p with
  | none =>
    cases q with
    | none => exact hnext
    | some w => exact hopen w none
  | some v =>
    show IsRat fun t => if q = some v then t * nextS β (fun h' R' => g h' R' t) R
      else openS β (fun h' R' => g h' R' t) v q R t
    split_ifs with hq
    · exact isRat_mul isRat_id hnext
    · exact hopen v q

/-- **The loop weight is a ratio of polynomials in the number of components**, with a denominator that
does not vanish on `[0, ∞)`. -/
theorem isRat_rho {V ι : Type*} [DecidableEq V] [DecidableEq ι] (β : ι → Option V × Option V) :
    ∀ (k : ℕ) (h : Option V × Option V) (R : Finset ι), IsRat (rho β k h R) := by
  intro k
  induction k with
  | zero =>
    intro h R
    exact isRat_const 0
  | succ k ih =>
    intro h R
    exact isRat_stepS β (fun h' R' => rho β k h' R') ih h R

/-! ## Bounds on `[0, 1]` -/

theorem cfac_nonneg (d : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ cfac d t := by
  rcases Nat.lt_or_ge d 3 with hlt | hge
  · rcases Nat.lt_or_ge d 2 with h1 | h2
    · have h3 : d ≠ 2 := by omega
      have h4 : d ≤ 1 := by omega
      simp [cfac, h3, h4]
    · have h3 : d = 2 := by omega
      simp [cfac, h3]
  · rw [cfac_ge d hge]
    have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hge
    exact div_nonneg ht (by linarith)

theorem cfac_mul_le (m : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : cfac (m + 1) t * m ≤ 1 := by
  rcases Nat.lt_or_ge m 2 with hlt | hge
  · rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp
    · have h1 : m = 1 := by omega
      subst h1
      simp [cfac_two]
  · rw [cfac_ge (m + 1) (by omega)]
    have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
    have hpos : 0 < t + ((m + 1 : ℕ) : ℝ) - 2 := by
      push_cast
      linarith
    rw [div_mul_eq_mul_div, div_le_one hpos]
    push_cast
    nlinarith

/-- One step of the loop expansion keeps the weights in `[0, 1]` when `0 ≤ t ≤ 1`. -/
theorem stepS_bounds {V ι : Type*} [DecidableEq V] [DecidableEq ι] (β : ι → Option V × Option V)
    (f : Option V × Option V → Finset ι → ℝ) (hf0 : ∀ h R, 0 ≤ f h R) (hf1 : ∀ h R, f h R ≤ 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : Option V × Option V) (R : Finset ι) :
    0 ≤ stepS β f h R t ∧ stepS β f h R t ≤ 1 := by
  have hnext0 : 0 ≤ nextS β f R := by
    unfold nextS
    split_ifs with hne
    · exact hf0 _ _
    · exact zero_le_one
  have hnext1 : nextS β f R ≤ 1 := by
    unfold nextS
    split_ifs with hne
    · exact hf1 _ _
    · exact le_refl 1
  have hopen : ∀ (v : V) (q : Option V), 0 ≤ openS β f v q R t ∧ openS β f v q R t ≤ 1 := by
    intro v q
    unfold openS
    have hc := cfac_nonneg ((partners β v R).card + 1) t ht0
    have hs0 : 0 ≤ ∑ j ∈ partners β v R, f (other β v j, q) (R.erase j) :=
      Finset.sum_nonneg fun j _ => hf0 _ _
    have hs1 : ∑ j ∈ partners β v R, f (other β v j, q) (R.erase j) ≤ ((partners β v R).card : ℝ) := by
      have h3 := Finset.sum_le_card_nsmul (partners β v R) (fun j => f (other β v j, q) (R.erase j)) 1
        (fun j _ => hf1 _ _)
      simpa using h3
    refine ⟨mul_nonneg hc hs0, ?_⟩
    exact (mul_le_mul_of_nonneg_left hs1 hc).trans (cfac_mul_le _ t ht0 ht1)
  obtain ⟨p, q⟩ := h
  cases p with
  | none =>
    cases q with
    | none => exact ⟨hnext0, hnext1⟩
    | some w => exact hopen w none
  | some v =>
    show 0 ≤ (if q = some v then t * nextS β f R else openS β f v q R t) ∧
      (if q = some v then t * nextS β f R else openS β f v q R t) ≤ 1
    split_ifs with hq
    · exact ⟨mul_nonneg ht0 hnext0, mul_le_one₀ ht1 hnext0 hnext1⟩
    · exact hopen v q

/-- **The loop weight lies in `[0, 1]` for `0 ≤ t ≤ 1`.** -/
theorem rho_bounds {V ι : Type*} [DecidableEq V] [DecidableEq ι] (β : ι → Option V × Option V)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ (k : ℕ) (h : Option V × Option V) (R : Finset ι), 0 ≤ rho β k h R t ∧ rho β k h R t ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro h R
    exact ⟨le_refl 0, zero_le_one⟩
  | succ k ih =>
    intro h R
    exact stepS_bounds β (fun h' R' => rho β k h' R' t) (fun h' R' => (ih h' R').1)
      (fun h' R' => (ih h' R').2) t ht0 ht1 h R

/-! ## The loop weight at zero components -/

theorem cfac_zero (m : ℕ) : cfac (m + 1) 0 = if m = 1 then 1 else 0 := by
  rcases Nat.lt_or_ge m 2 with hlt | hge
  · rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp [cfac_one]
    · have h1 : m = 1 := by omega
      subst h1
      simp [cfac_two]
  · have h1 : m ≠ 1 := by omega
    rw [cfac_ge (m + 1) (by omega), zero_div, if_neg h1]

theorem rho_succ_open {V ι : Type*} [DecidableEq V] [DecidableEq ι] (β : ι → Option V × Option V)
    (k : ℕ) (v : V) (R : Finset ι) (t : ℝ) :
    rho β (k + 1) (some v, none) R t = openS β (fun h' R' => rho β k h' R' t) v none R t := by
  show (if (none : Option V) = some v then t * nextS β (fun h' R' => rho β k h' R' t) R
    else openS β (fun h' R' => rho β k h' R' t) v none R t) = _
  rw [if_neg (Option.some_ne_none v).symm]

/-- With site-to-site bonds only, a strand between two sites has weight zero at zero components. -/
theorem rho_zero_legless {V ι : Type*} [DecidableEq V] [DecidableEq ι] (β : ι → Option V × Option V) :
    ∀ (k : ℕ) (u w : V) (R : Finset ι), (∀ j ∈ R, ∃ a b : V, β j = (some a, some b)) →
      rho β k (some u, some w) R 0 = 0 := by
  intro k
  induction k with
  | zero =>
    intro u w R _
    rfl
  | succ k ih =>
    intro u w R hR
    show (if some w = some u then (0 : ℝ) * nextS β (fun h' R' => rho β k h' R' 0) R
      else openS β (fun h' R' => rho β k h' R' 0) u (some w) R 0) = 0
    split_ifs with huw
    · exact zero_mul _
    · unfold openS
      rw [Finset.sum_eq_zero, mul_zero]
      intro j hj
      obtain ⟨a, b, hab⟩ := hR j (Finset.mem_filter.mp hj).1
      have hrest : ∀ i ∈ R.erase j, ∃ a b : V, β i = (some a, some b) := fun i hi =>
        hR i (Finset.mem_of_mem_erase hi)
      unfold other
      rw [hab]
      split_ifs with h1
      · exact ih b w _ hrest
      · exact ih a w _ hrest

/-- With site-to-site bonds only, the weight at zero components is one for no bonds and zero otherwise. -/
theorem rho_zero_closed {V ι : Type*} [DecidableEq V] [DecidableEq ι] (β : ι → Option V × Option V)
    (k : ℕ) (R : Finset ι) (hR : ∀ j ∈ R, ∃ a b : V, β j = (some a, some b)) :
    rho β (k + 1) (none, none) R 0 = if R = ∅ then 1 else 0 := by
  show nextS β (fun h' R' => rho β k h' R' 0) R = _
  unfold nextS
  split_ifs with hne hR0 hR0
  · exact absurd hR0 hne.ne_empty
  · obtain ⟨a, b, hab⟩ := hR _ hne.choose_spec
    rw [hab]
    exact rho_zero_legless β k a b _ fun i hi => hR i (Finset.mem_of_mem_erase hi)
  · rfl
  · exact absurd (Finset.not_nonempty_iff_eq_empty.mp hne) hR0

/-! ## Zero components: the two-point weight follows a self-avoiding path -/

/-- The bonds of a family of site pairs. -/
def bondsZ {V I : Type*} (b : I → V × V) (i : I) : Option V × Option V :=
  (some (b i).1, some (b i).2)

/-- The bonds of a family of site pairs, and one more bond from the site `y` to the mark. -/
def bondsN {V I : Type*} (b : I → V × V) (y : V) : Option I → Option V × Option V
  | none => (some y, none)
  | some i => (some (b i).1, some (b i).2)

/-- A path from a site to itself has no edge. -/
theorem path_loop_edges {V : Type*} {G : SimpleGraph V} {y : V} (p : G.Walk y y) (hp : p.IsPath) :
    p.edges = [] := by
  cases p with
  | nil => rfl
  | cons h p' => exact absurd p'.end_mem_support ((SimpleGraph.Walk.cons_isPath_iff h p').mp hp).2

/-- The end of a bond between sites away from `z`, as a site. -/
def otherSite {V : Type*} [DecidableEq V] (c : V × V) (z : V) : V :=
  if c.1 = z then c.2 else c.1

theorem other_bondsN_some {V I : Type*} [DecidableEq V] (b : I → V × V) (y z : V) (i : I) :
    other (bondsN b y) z (some i) = some (otherSite (b i) z) := by
  unfold other otherSite bondsN
  by_cases h : (b i).1 = z
  · simp [h]
  · have h2 : ¬ (some (b i).1 = some z) := fun h3 => h (Option.some.inj h3)
    simp [h, h2]

theorem edge_otherSite {V : Type*} [DecidableEq V] (c : V × V) (z : V) (h : c.1 = z ∨ c.2 = z) :
    s(c.1, c.2) = s(z, otherSite c z) := by
  unfold otherSite
  by_cases h1 : c.1 = z
  · rw [if_pos h1, h1]
  · rw [if_neg h1, h.resolve_left h1]
    exact Sym2.eq_swap

open Classical in
/-- **At zero components the two-point weight is the indicator of a self-avoiding path.** Starting at
`z` with the leg at `y` and the bonds listed in `A`, the weight at `t = 0` is `1` when the listed bonds
are, one for one, the edges of a path from `z` to `y`, and `0` otherwise. -/
theorem rho_leg_zero {V I : Type*} [DecidableEq V] [DecidableEq I] (G : SimpleGraph V) (b : I → V × V)
    (hb : ∀ i, G.Adj (b i).1 (b i).2) (y : V) :
    ∀ (k : ℕ) (z : V) (A : Finset I), A.card < k →
      rho (bondsN b y) (k + 1) (some z, none) (insert none (A.image some)) 0 =
        if (∃ p : G.Walk z y, p.IsPath ∧
              (∀ i ∈ A, ∀ j ∈ A, s((b i).1, (b i).2) = s((b j).1, (b j).2) → i = j) ∧
              A.image (fun i => s((b i).1, (b i).2)) = p.edges.toFinset) then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro z A hA
    exact absurd hA (Nat.not_lt_zero _)
  | succ k ih =>
    intro z A hA
    rw [rho_succ_open, openS]
    have hnone : none ∈ partners (bondsN b y) z (insert none (A.image some)) ↔ y = z := by
      simp [partners, bondsN]
    have hsome : ∀ i, some i ∈ partners (bondsN b y) z (insert none (A.image some)) ↔
        i ∈ A ∧ ((b i).1 = z ∨ (b i).2 = z) := by
      intro i
      simp [partners, bondsN]
    have hlegless : ∀ j ∈ A.image (some : I → Option I),
        ∃ a c : V, bondsN b y j = (some a, some c) := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨(b i).1, (b i).2, rfl⟩
    by_cases hyz : y = z
    · subst hyz
      by_cases hT : ∃ i ∈ A, (b i).1 = y ∨ (b i).2 = y
      · obtain ⟨i, hiA, hiy⟩ := hT
        have hcard : (partners (bondsN b y) y (insert none (A.image some))).card ≠ 1 := by
          intro h1
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
          have h2 : none ∈ ({j} : Finset (Option I)) := hj ▸ hnone.mpr rfl
          have h3 : some i ∈ ({j} : Finset (Option I)) := hj ▸ (hsome i).mpr ⟨hiA, hiy⟩
          rw [Finset.mem_singleton] at h2 h3
          exact Option.some_ne_none i (h3.trans h2.symm)
        rw [cfac_zero, if_neg hcard, zero_mul, if_neg]
        rintro ⟨p, hp, -, himg⟩
        rw [path_loop_edges p hp, List.toFinset_nil, Finset.image_eq_empty] at himg
        exact Finset.notMem_empty i (himg ▸ hiA)
      · have hJ : partners (bondsN b y) y (insert none (A.image some)) = {none} := by
          ext j
          cases j with
          | none => simp [hnone]
          | some i =>
            rw [hsome i, Finset.mem_singleton]
            exact ⟨fun h => absurd ⟨i, h.1, h.2⟩ hT, fun h => absurd h (Option.some_ne_none i)⟩
        have hother : other (bondsN b y) y none = none := by
          simp [other, bondsN]
        have herase : (insert none (A.image some)).erase none = A.image (some : I → Option I) := by
          rw [Finset.erase_insert]
          simp
        rw [hJ, Finset.card_singleton, cfac_zero, if_pos rfl, one_mul, Finset.sum_singleton, hother,
          herase, rho_zero_closed (bondsN b y) k _ hlegless]
        by_cases hA0 : A = ∅
        · subst hA0
          rw [Finset.image_empty, if_pos rfl, if_pos]
          exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil,
            fun i hi => absurd hi (Finset.notMem_empty i), rfl⟩
        · rw [if_neg (fun h => hA0 (Finset.image_eq_empty.mp h)), if_neg]
          rintro ⟨p, hp, -, himg⟩
          rw [path_loop_edges p hp, List.toFinset_nil, Finset.image_eq_empty] at himg
          exact hA0 himg
    · have hnone' : none ∉ partners (bondsN b y) z (insert none (A.image some)) :=
        fun h => hyz (hnone.mp h)
      by_cases hone : ∃ i₀, partners (bondsN b y) z (insert none (A.image some)) = {some i₀}
      · obtain ⟨i₀, hJ⟩ := hone
        have hi₀ : i₀ ∈ A ∧ ((b i₀).1 = z ∨ (b i₀).2 = z) :=
          (hsome i₀).mp (hJ ▸ Finset.mem_singleton_self _)
        have huniq : ∀ i ∈ A, (b i).1 = z ∨ (b i).2 = z → i = i₀ := by
          intro i hiA hiz
          have h3 : some i ∈ ({some i₀} : Finset (Option I)) := hJ ▸ (hsome i).mpr ⟨hiA, hiz⟩
          exact Option.some.inj (Finset.mem_singleton.mp h3)
        have hedge : s((b i₀).1, (b i₀).2) = s(z, otherSite (b i₀) z) :=
          edge_otherSite (b i₀) z hi₀.2
        have hadj : G.Adj z (otherSite (b i₀) z) := by
          have h3 := hb i₀
          rw [← SimpleGraph.mem_edgeSet, hedge, SimpleGraph.mem_edgeSet] at h3
          exact h3
        have herase : (insert none (A.image some)).erase (some i₀) =
            insert none ((A.erase i₀).image (some : I → Option I)) := by
          rw [Finset.erase_insert_of_ne (Option.some_ne_none i₀).symm,
            Finset.image_erase (Option.some_injective I)]
        have hcardA : (A.erase i₀).card < k := by
          have hpos : 0 < A.card := Finset.card_pos.mpr ⟨i₀, hi₀.1⟩
          rw [Finset.card_erase_of_mem hi₀.1]
          omega
        have himgA : A.image (fun i => s((b i).1, (b i).2)) =
            insert s((b i₀).1, (b i₀).2) ((A.erase i₀).image (fun i => s((b i).1, (b i).2))) := by
          conv_lhs => rw [← Finset.insert_erase hi₀.1]
          exact Finset.image_insert _ _ _
        rw [hJ, Finset.card_singleton, cfac_zero, if_pos rfl, one_mul, Finset.sum_singleton,
          other_bondsN_some, herase, ih _ _ hcardA]
        refine if_congr ⟨?_, ?_⟩ rfl rfl
        · -- a path from the next site gives a path from z
          rintro ⟨p', hp', hinj', himg'⟩
          have hzsupp : z ∉ p'.support := by
            intro hz
            rcases mem_support_edge p' z hz with h3 | ⟨e, he, hze⟩
            · exact (G.ne_of_adj hadj) h3
            · rw [← List.mem_toFinset, ← himg'] at he
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
              have hiz : (b i).1 = z ∨ (b i).2 = z := by
                rcases Sym2.mem_iff.mp hze with h4 | h4
                · exact Or.inl h4.symm
                · exact Or.inr h4.symm
              exact (Finset.ne_of_mem_erase hi) (huniq i (Finset.mem_of_mem_erase hi) hiz)
          have hnotin : s((b i₀).1, (b i₀).2) ∉ p'.edges.toFinset := by
            rw [List.mem_toFinset, hedge]
            exact fun h3 => hzsupp (p'.fst_mem_support_of_mem_edges h3)
          refine ⟨SimpleGraph.Walk.cons hadj p', (SimpleGraph.Walk.cons_isPath_iff hadj p').mpr
            ⟨hp', hzsupp⟩, ?_, ?_⟩
          · intro i hi j hj hij
            by_cases hii : i = i₀
            · by_cases hjj : j = i₀
              · rw [hii, hjj]
              · exfalso
                apply hnotin
                have h8 : s((b i₀).1, (b i₀).2) = s((b j).1, (b j).2) := hii ▸ hij
                rw [← himg', h8]
                exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hjj, hj⟩)
            · by_cases hjj : j = i₀
              · exfalso
                apply hnotin
                have h8 : s((b i).1, (b i).2) = s((b i₀).1, (b i₀).2) := hjj ▸ hij
                rw [← himg', ← h8]
                exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hii, hi⟩)
              · exact hinj' i (Finset.mem_erase.mpr ⟨hii, hi⟩) j (Finset.mem_erase.mpr ⟨hjj, hj⟩) hij
          · rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons, ← himg', ← hedge, himgA]
        · -- a path from z starts along the bond i₀
          rintro ⟨p, hp, hinj, himg⟩
          cases p with
          | nil => exact absurd rfl hyz
          | cons h p' =>
            rename_i z''
            have hfirst : s(z, z'') ∈ A.image (fun i => s((b i).1, (b i).2)) := by
              rw [himg, SimpleGraph.Walk.edges_cons, List.toFinset_cons]
              exact Finset.mem_insert_self _ _
            obtain ⟨i, hiA, hie⟩ := Finset.mem_image.mp hfirst
            have hiz : (b i).1 = z ∨ (b i).2 = z := by
              have h3 : z ∈ s((b i).1, (b i).2) := hie ▸ Sym2.mem_mk_left z z''
              rcases Sym2.mem_iff.mp h3 with h4 | h4
              · exact Or.inl h4.symm
              · exact Or.inr h4.symm
            have hii : i = i₀ := huniq i hiA hiz
            subst hii
            have hz'' : otherSite (b i) z = z'' := Sym2.congr_right.mp (hedge.symm.trans hie)
            subst hz''
            have hpath := (SimpleGraph.Walk.cons_isPath_iff h p').mp hp
            have hnotin : s((b i).1, (b i).2) ∉ p'.edges.toFinset := by
              rw [List.mem_toFinset, hedge]
              exact fun h3 => hpath.2 (p'.fst_mem_support_of_mem_edges h3)
            refine ⟨p', hpath.1, fun a ha c hc hac =>
              hinj a (Finset.mem_of_mem_erase ha) c (Finset.mem_of_mem_erase hc) hac, ?_⟩
            rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons, ← hedge] at himg
            ext e
            constructor
            · intro he
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
              have h3 : s((b a).1, (b a).2) ∈ insert s((b i).1, (b i).2) p'.edges.toFinset :=
                himg ▸ Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase ha)
              rcases Finset.mem_insert.mp h3 with h4 | h4
              · exact absurd (hinj a (Finset.mem_of_mem_erase ha) i hiA h4) (Finset.ne_of_mem_erase ha)
              · exact h4
            · intro he
              have h3 : e ∈ A.image (fun i => s((b i).1, (b i).2)) :=
                himg ▸ Finset.mem_insert_of_mem he
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h3
              refine Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨?_, ha⟩)
              intro hai
              exact hnotin (hai ▸ he)
      · -- not exactly one strand at z: weight zero, and no path
        have hcard : (partners (bondsN b y) z (insert none (A.image some))).card ≠ 1 := by
          intro h1
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
          cases j with
          | none => exact hnone' (hj ▸ Finset.mem_singleton_self _)
          | some i => exact hone ⟨i, hj⟩
        rw [cfac_zero, if_neg hcard, zero_mul, if_neg]
        rintro ⟨p, hp, hinj, himg⟩
        cases p with
        | nil => exact hyz rfl
        | cons h p' =>
          rename_i z''
          have hfirst : s(z, z'') ∈ A.image (fun i => s((b i).1, (b i).2)) := by
            rw [himg, SimpleGraph.Walk.edges_cons, List.toFinset_cons]
            exact Finset.mem_insert_self _ _
          obtain ⟨i₁, hi₁A, hi₁e⟩ := Finset.mem_image.mp hfirst
          apply hone
          refine ⟨i₁, ?_⟩
          ext j
          cases j with
          | none =>
            rw [Finset.mem_singleton]
            exact ⟨fun h3 => absurd h3 hnone', fun h3 => absurd h3.symm (Option.some_ne_none i₁)⟩
          | some i =>
            rw [hsome i, Finset.mem_singleton]
            constructor
            · rintro ⟨hiA, hiz⟩
              have hmem : s((b i).1, (b i).2) ∈ (SimpleGraph.Walk.cons h p').edges := by
                rw [← List.mem_toFinset, ← himg]
                exact Finset.mem_image_of_mem _ hiA
              have hzin : z ∈ s((b i).1, (b i).2) := by
                rcases hiz with h4 | h4
                · exact h4 ▸ Sym2.mem_mk_left _ _
                · exact h4 ▸ Sym2.mem_mk_right _ _
              have h5 := first_edge_unique h p' hp _ hmem hzin
              exact congrArg some (hinj i hiA i₁ hi₁A (h5.trans hi₁e.symm))
            · intro h3
              have h4 : i = i₁ := Option.some.inj h3
              subst h4
              refine ⟨hi₁A, ?_⟩
              have h5 : z ∈ s((b i).1, (b i).2) := hi₁e ▸ Sym2.mem_mk_left z z''
              rcases Sym2.mem_iff.mp h5 with h6 | h6
              · exact Or.inl h6.symm
              · exact Or.inr h6.symm

/-! ## The O(n) model on a finite graph -/

/-- The spin at the site `v`: a point of the sphere `|s|² = n` of `ℝⁿ`. -/
noncomputable def spin {V : Type*} {n : ℕ} (ω : V → Sph n) (v : V) : EuclideanSpace ℝ (Fin n) :=
  Real.sqrt n • (ω v : EuclideanSpace ℝ (Fin n))

/-- The energy of a configuration of spins: the sum over the edges of the graph of the dot products of
the spins at their two ends. -/
noncomputable def spinEnergy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (s : V → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => inner ℝ (s u) (s v), fun u v => real_inner_comm (s v) (s u)⟩ e

/-- The energy of the O(n) model on the configuration `ω`: the energy of its spins. -/
noncomputable def energy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (ω : V → Sph n) : ℝ :=
  spinEnergy G (spin ω)

/-- The partition function of the O(n) model on `G` at coupling `K`: independent spins uniform on the
sphere `|s|² = n`, with the Boltzmann weight `exp (K * energy)`. -/
noncomputable def partitionFn {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n : ℕ) (K : ℝ) : ℝ :=
  ∫ ω, Real.exp (K * energy G ω) ∂(conf V n)

/-- The two-point function numerator: the average of `(s_x · w0) (s_y · w0)` with the Boltzmann weight. -/
noncomputable def twoPointFn {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n : ℕ) (w0 : EuclideanSpace ℝ (Fin n)) (x y : V) (K : ℝ) : ℝ :=
  ∫ ω, inner ℝ (spin ω x) w0 * inner ℝ (spin ω y) w0 * Real.exp (K * energy G ω) ∂(conf V n)

/-- The moment of order `m` of the energy. -/
noncomputable def energyMoment {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n : ℕ) (m : ℕ) : ℝ :=
  ∫ ω, energy G ω ^ m ∂(conf V n)

/-- The moment of order `m` of the energy with the two marked spin components. -/
noncomputable def twoPointMoment {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n : ℕ) (w0 : EuclideanSpace ℝ (Fin n)) (x y : V) (m : ℕ) : ℝ :=
  ∫ ω, inner ℝ (spin ω x) w0 * inner ℝ (spin ω y) w0 * energy G ω ^ m ∂(conf V n)

/-- The two ends of an edge, in a chosen order. -/
noncomputable def ends {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) : V × V :=
  Quot.out (e : Sym2 V)

theorem ends_spec {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    s((ends G e).1, (ends G e).2) = (e : Sym2 V) :=
  Quot.out_eq (e : Sym2 V)

theorem ends_adj {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    G.Adj (ends G e).1 (ends G e).2 := by
  have h : s((ends G e).1, (ends G e).2) ∈ G.edgeSet := (ends_spec G e).symm ▸ e.2
  exact (SimpleGraph.mem_edgeSet G).mp h

/-- Order `m` of the partition function, as a function of the number of components `t`. -/
noncomputable def zc {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (t : ℝ) : ℝ :=
  (1 / (m.factorial : ℝ)) *
    ∑ ε : Fin m → G.edgeSet, rho (bondsZ fun i => ends G (ε i)) (m + 1) (none, none) Finset.univ t

/-- Order `m` of the two-point function, as a function of the number of components `t`. -/
noncomputable def gc {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (m : ℕ) (t : ℝ) : ℝ :=
  (1 / (m.factorial : ℝ)) *
    ∑ ε : Fin m → G.edgeSet,
      rho (bondsN (fun i => ends G (ε i)) y) (m + 2) (some x, none) Finset.univ t

/-- The energy as a sum of bonds over the edges. -/
theorem energy_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n)) (ω : V → Sph n) :
    energy G ω = ∑ e : G.edgeSet, bond w0 (bondsZ (ends G) e) ω := by
  unfold energy spinEnergy SimpleGraph.edgeFinset
  rw [← Finset.sum_set_coe]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => rw [← ends_spec G e, Sym2.lift_mk]
  rfl

/-- A power of the energy as a sum over sequences of edges. -/
theorem energy_pow {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (w0 : EuclideanSpace ℝ (Fin n)) (ω : V → Sph n) (m : ℕ) :
    energy G ω ^ m =
      ∑ ε : Fin m → G.edgeSet, ∏ i, bond w0 (bondsZ (fun i => ends G (ε i)) i) ω := by
  rw [energy_eq G w0 ω, Fintype.sum_pow]
  rfl

theorem bondsZ_ne {V : Type*} (G : SimpleGraph V) {I : Type*} (c : I → G.edgeSet) (i : I) :
    (bondsZ (fun i => ends G (c i)) i).1 ≠ (bondsZ (fun i => ends G (c i)) i).2 :=
  fun h => G.ne_of_adj (ends_adj G (c i)) (Option.some.inj h)

theorem bondsN_ne {V : Type*} (G : SimpleGraph V) {I : Type*} (c : I → G.edgeSet) (y : V)
    (j : Option I) :
    (bondsN (fun i => ends G (c i)) y j).1 ≠ (bondsN (fun i => ends G (c i)) y j).2 := by
  cases j with
  | none => exact Option.some_ne_none y
  | some i => exact fun h => G.ne_of_adj (ends_adj G (c i)) (Option.some.inj h)

/-- **Every moment of the energy is a sum of loop weights at `n`.** -/
theorem energyMoment_eq (n : ℕ) [NeZero n] {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) :
    energyMoment G n m = (m.factorial : ℝ) * zc G m n := by
  haveI : IsProbabilityMeasure (conf V n) := conf_prob V n
  have hw : inner ℝ (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = 1 := by
    simp
  have hterm : ∀ ε : Fin m → G.edgeSet,
      ∫ ω, ∏ i, bond (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
        (bondsZ (fun i => ends G (ε i)) i) ω ∂(conf V n) =
      rho (bondsZ fun i => ends G (ε i)) (m + 1) (none, none) Finset.univ n := by
    intro ε
    rw [← Wm_eq_rho n _ hw (bondsZ fun i => ends G (ε i)) (bondsZ_ne G ε) (m + 1) (none, none)
      Finset.univ (by simp)]
    unfold Wm integrand
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [bond_mk]
    simp only [vec]
    rw [hw, one_mul]
  unfold energyMoment zc
  simp_rw [energy_pow G (EuclideanSpace.single (0 : Fin n) (1 : ℝ))]
  rw [integral_finset_sum]
  · rw [Finset.sum_congr rfl fun ε _ => hterm ε]
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  · intro ε _
    exact (continuous_finset_prod _ fun i _ => continuous_bond _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- **Every moment of the energy with two marked spin components is a sum of loop weights at `n`.** -/
theorem twoPointMoment_eq (n : ℕ) [NeZero n] (w0 : EuclideanSpace ℝ (Fin n)) (hw : inner ℝ w0 w0 = 1)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (m : ℕ) :
    twoPointMoment G n w0 x y m = (m.factorial : ℝ) * gc G x y m n := by
  haveI : IsProbabilityMeasure (conf V n) := conf_prob V n
  have hterm : ∀ ε : Fin m → G.edgeSet,
      ∫ ω, inner ℝ (spin ω x) w0 * inner ℝ (spin ω y) w0 *
        ∏ i, bond w0 (bondsZ (fun i => ends G (ε i)) i) ω ∂(conf V n) =
      rho (bondsN (fun i => ends G (ε i)) y) (m + 2) (some x, none) Finset.univ n := by
    intro ε
    rw [← Wm_eq_rho n w0 hw (bondsN (fun i => ends G (ε i)) y) (bondsN_ne G ε y) (m + 2)
      (some x, none) Finset.univ (by simp)]
    unfold Wm integrand
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [Fintype.prod_option, mul_assoc]
    rfl
  unfold twoPointMoment gc
  simp_rw [energy_pow G w0, Finset.mul_sum]
  rw [integral_finset_sum]
  · rw [Finset.sum_congr rfl fun ε _ => hterm ε]
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  · intro ε _
    exact (((continuous_bond w0 (some x, none)).mul (continuous_bond w0 (some y, none))).mul
      (continuous_finset_prod _ fun i _ => continuous_bond _ _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-! ## The series in the coupling -/

/-- The exponential series under the integral: for continuous `g`, `H` on a compact space with a finite
measure, `∫ g exp (K H)` is the sum over `m` of `K^m / m! * ∫ g H^m`. -/
theorem exp_series_integral {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (g H : Ω → ℝ) (hg : Continuous g)
    (hH : Continuous H) (K : ℝ) :
    HasSum (fun m : ℕ => K ^ m / (m.factorial : ℝ) * ∫ ω, g ω * H ω ^ m ∂μ)
      (∫ ω, g ω * Real.exp (K * H ω) ∂μ) := by
  obtain ⟨CH, hCH⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  obtain ⟨Cg, hCg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have h := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun (m : ℕ) (ω : Ω) => g ω * ((K * H ω) ^ m / (m.factorial : ℝ)))
    (f := fun ω => g ω * Real.exp (K * H ω))
    (fun m : ℕ => Function.const Ω (Cg * ((|K| * CH) ^ m / (m.factorial : ℝ))))
    (fun m => (hg.mul (((continuous_const.mul hH).pow m).div_const _)).aestronglyMeasurable)
    (fun m => Filter.Eventually.of_forall fun ω => by
      have h1 : ‖g ω‖ ≤ Cg := hCg ω (Set.mem_univ ω)
      have h2 : ‖H ω‖ ≤ CH := hCH ω (Set.mem_univ ω)
      have h3 : ‖(K * H ω) ^ m / (m.factorial : ℝ)‖ ≤ (|K| * CH) ^ m / (m.factorial : ℝ) := by
        rw [norm_div, norm_pow, norm_mul, Real.norm_eq_abs K, Real.norm_natCast]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (abs_nonneg K) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg K)) m) (Nat.cast_nonneg _)
      rw [norm_mul]
      exact mul_le_mul h1 h3 (norm_nonneg _) ((norm_nonneg _).trans h1))
    (Filter.Eventually.of_forall fun _ =>
      (Real.summable_pow_div_factorial (|K| * CH)).mul_left Cg)
    (show Integrable (fun _ : Ω => ∑' m : ℕ, Cg * ((|K| * CH) ^ m / (m.factorial : ℝ))) μ from
      integrable_const _)
    (Filter.Eventually.of_forall fun ω => by
      have h4 := NormedSpace.expSeries_div_hasSum_exp ℝ (K * H ω)
      rw [← Real.exp_eq_exp_ℝ] at h4
      exact h4.mul_left (g ω))
  have hterm : ∀ m : ℕ, ∫ ω, g ω * ((K * H ω) ^ m / (m.factorial : ℝ)) ∂μ =
      K ^ m / (m.factorial : ℝ) * ∫ ω, g ω * H ω ^ m ∂μ := by
    intro m
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [mul_pow]
    ring
  rw [funext hterm] at h
  exact h

theorem continuous_energy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n : ℕ) : Continuous fun ω : V → Sph n => energy G ω := by
  simp_rw [energy_eq G (0 : EuclideanSpace ℝ (Fin n))]
  exact continuous_finset_sum _ fun e _ => continuous_bond 0 _

/-- **The partition function is the sum of its orders.** For every whole number `n ≥ 1` of components
and every coupling `K`, the O(n) partition function with the Boltzmann weight is the convergent sum
over `m` of `zc G m n * K ^ m`. -/
theorem partitionFn_hasSum (n : ℕ) [NeZero n] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) :
    HasSum (fun m : ℕ => zc G m n * K ^ m) (partitionFn G n K) := by
  haveI : IsProbabilityMeasure (conf V n) := conf_prob V n
  have h := exp_series_integral (conf V n) 1 (fun ω : V → Sph n => energy G ω) continuous_one
    (continuous_energy G n) K
  simp only [Pi.one_apply, one_mul] at h
  have hterm : ∀ m : ℕ, K ^ m / (m.factorial : ℝ) * ∫ ω, energy G ω ^ m ∂(conf V n) =
      zc G m n * K ^ m := by
    intro m
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h5 : ∫ ω, energy G ω ^ m ∂(conf V n) = (m.factorial : ℝ) * zc G m n :=
      energyMoment_eq n G m
    rw [h5]
    field_simp
  rw [funext hterm] at h
  exact h

/-- **The two-point function is the sum of its orders.** For every whole number `n ≥ 1` of components,
every unit vector `w0` and every coupling `K`, the average of `(s_x · w0) (s_y · w0)` with the Boltzmann
weight is the convergent sum over `m` of `gc G x y m n * K ^ m`. -/
theorem twoPointFn_hasSum (n : ℕ) [NeZero n] (w0 : EuclideanSpace ℝ (Fin n))
    (hw : inner ℝ w0 w0 = 1) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (K : ℝ) :
    HasSum (fun m : ℕ => gc G x y m n * K ^ m) (twoPointFn G n w0 x y K) := by
  haveI : IsProbabilityMeasure (conf V n) := conf_prob V n
  have h := exp_series_integral (conf V n)
    (fun ω : V → Sph n => inner ℝ (spin ω x) w0 * inner ℝ (spin ω y) w0)
    (fun ω : V → Sph n => energy G ω)
    ((continuous_bond w0 (some x, none)).mul (continuous_bond w0 (some y, none)))
    (continuous_energy G n) K
  have hterm : ∀ m : ℕ, K ^ m / (m.factorial : ℝ) *
      ∫ ω, inner ℝ (spin ω x) w0 * inner ℝ (spin ω y) w0 * energy G ω ^ m ∂(conf V n) =
      gc G x y m n * K ^ m := by
    intro m
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h5 : ∫ ω, inner ℝ (spin ω x) w0 * inner ℝ (spin ω y) w0 * energy G ω ^ m ∂(conf V n) =
        (m.factorial : ℝ) * gc G x y m n := twoPointMoment_eq n w0 hw G x y m
    rw [h5]
    field_simp
  rw [funext hterm] at h
  exact h

/-! ## Each order is a ratio of polynomials, bounded on `[0, 1]` -/

theorem isRat_zc {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) : IsRat (zc G m) :=
  isRat_mul (isRat_const _) (isRat_sum _ _ fun _ _ => isRat_rho _ _ _ _)

theorem isRat_gc {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (m : ℕ) : IsRat (gc G x y m) :=
  isRat_mul (isRat_const _) (isRat_sum _ _ fun _ _ => isRat_rho _ _ _ _)

theorem zc_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ zc G m t :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun ε _ => (rho_bounds _ t ht0 ht1 _ _ _).1)

theorem gc_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (m : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ gc G x y m t :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun ε _ => (rho_bounds _ t ht0 ht1 _ _ _).1)

theorem zc_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    zc G m t ≤ (Fintype.card G.edgeSet : ℝ) ^ m / (m.factorial : ℝ) := by
  unfold zc
  rw [one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h3 := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m → G.edgeSet))
    (fun ε => rho (bondsZ fun i => ends G (ε i)) (m + 1) (none, none) Finset.univ t) 1
    (fun ε _ => (rho_bounds _ t ht0 ht1 _ _ _).2)
  simpa using h3

theorem gc_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (m : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gc G x y m t ≤ (Fintype.card G.edgeSet : ℝ) ^ m / (m.factorial : ℝ) := by
  unfold gc
  rw [one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h3 := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m → G.edgeSet))
    (fun ε => rho (bondsN (fun i => ends G (ε i)) y) (m + 2) (some x, none) Finset.univ t) 1
    (fun ε _ => (rho_bounds _ t ht0 ht1 _ _ _).2)
  simpa using h3

open Filter Topology

/-! ## Zero components, order by order -/

/-- **At zero components the partition function is one**: its order `0` is `1`, every other order is `0`. -/
theorem zc_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) : zc G m 0 = if m = 0 then 1 else 0 := by
  unfold zc
  have hterm : ∀ ε : Fin m → G.edgeSet,
      rho (bondsZ fun i => ends G (ε i)) (m + 1) (none, none) Finset.univ 0 =
        if (Finset.univ : Finset (Fin m)) = ∅ then 1 else 0 := fun ε =>
    rho_zero_closed _ m Finset.univ fun j _ => ⟨(ends G (ε j)).1, (ends G (ε j)).2, rfl⟩
  rw [Finset.sum_congr rfl fun ε _ => hterm ε]
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    simp
  · haveI : Nonempty (Fin m) := ⟨⟨0, hpos⟩⟩
    have hne : (Finset.univ : Finset (Fin m)) ≠ ∅ := Finset.univ_nonempty.ne_empty
    simp [hne, hpos.ne']

theorem univ_option_eq {I : Type*} [Fintype I] [DecidableEq I] :
    (Finset.univ : Finset (Option I)) = insert none ((Finset.univ : Finset I).image some) := by
  ext j
  cases j with
  | none => simp
  | some i => simp

open Classical in
/-- **At zero components the two-point function counts self-avoiding walks**: its order `m` is the
number of self-avoiding paths of `m` steps from `x` to `y`. -/
theorem gc_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (m : ℕ) :
    gc G x y m 0 = ((Finset.univ.filter (fun p : G.Path x y => p.1.length = m)).card : ℝ) := by
  unfold gc
  have hterm : ∀ ε : Fin m → G.edgeSet,
      rho (bondsN (fun i => ends G (ε i)) y) (m + 2) (some x, none) Finset.univ 0 =
        if (∃ p : G.Walk x y, p.IsPath ∧ Function.Injective ε ∧
          Finset.univ.image (fun i => (ε i : Sym2 V)) = p.edges.toFinset) then (1 : ℝ) else 0 := by
    intro ε
    rw [univ_option_eq, rho_leg_zero G (fun i => ends G (ε i)) (fun i => ends_adj G (ε i)) y (m + 1) x
      Finset.univ (by simp)]
    refine if_congr ?_ rfl rfl
    simp only [ends_spec, Finset.mem_univ, true_implies]
    refine exists_congr fun p => and_congr_right fun _ => and_congr_left fun _ => ?_
    exact ⟨fun h i j hij => h i j (congrArg Subtype.val hij), fun h i j hij => h (Subtype.ext hij)⟩
  rw [Finset.sum_congr rfl fun ε _ => hterm ε, card_enum G x y m]
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

/-! ## Limits as the number of components tends to zero -/

/-- A ratio of polynomials with denominator nonzero on `[0, ∞)` tends to its value at `0`. -/
theorem tendsto_of_isRat {f : ℝ → ℝ} (hf : IsRat f) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  obtain ⟨P, Q, hQ, hfe⟩ := hf
  have hlim : Tendsto (fun t => P.eval t / Q.eval t) (𝓝[>] 0) (𝓝 (P.eval 0 / Q.eval 0)) :=
    ((P.continuous.continuousAt.div Q.continuous.continuousAt (hQ 0 le_rfl)).tendsto).mono_left
      nhdsWithin_le_nhds
  rw [hfe 0 le_rfl]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hfe t (le_of_lt ht)).symm

/-- **The continuation is unique among all ratios of polynomials.** If `p / q` (any polynomials,
`q ≠ 0`) agrees with a function `f` of the class `IsRat` at every whole number `n ≥ 1` where `q` does
not vanish, then `p / q` tends to `f 0` as `t → 0+`. -/
theorem rat_unique {f : ℝ → ℝ} (hf : IsRat f) (p q : Polynomial ℝ) (hq : q ≠ 0)
    (h : ∀ n : ℕ, 1 ≤ n → q.eval (n : ℝ) ≠ 0 → p.eval (n : ℝ) / q.eval (n : ℝ) = f n) :
    Tendsto (fun t => p.eval t / q.eval t) (𝓝[>] 0) (𝓝 (f 0)) := by
  obtain ⟨P, Q, hQ, hfe⟩ := hf
  have hid : p * Q - P * q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hfin : {k : ℕ | q.eval (k : ℝ) = 0}.Finite := by
      have h1 : {k : ℕ | q.eval (k : ℝ) = 0} ⊆
          (Nat.cast : ℕ → ℝ) ⁻¹' (q.roots.toFinset : Set ℝ) := by
        intro k hk
        simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
        exact (Polynomial.mem_roots hq).mpr hk
      exact (Set.Finite.preimage Nat.cast_injective.injOn (Finset.finite_toSet _)).subset h1
    have hinf : ((Set.Ici 1 : Set ℕ) \ {k : ℕ | q.eval (k : ℝ) = 0}).Infinite :=
      (Set.Ici_infinite 1).diff hfin
    refine (hinf.image Nat.cast_injective.injOn).mono ?_
    rintro _ ⟨k, ⟨hk1, hk0⟩, rfl⟩
    have hkk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk := h k hk1 hk0
    rw [hfe _ hkk, div_eq_div_iff hk0 (hQ _ hkk)] at hk
    show Polynomial.IsRoot (p * Q - P * q) (k : ℝ)
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, hk,
      sub_self]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), q.eval t ≠ 0 := by
    have hclosed : IsClosed ((q.roots.toFinset : Set ℝ) \ {0}) :=
      ((Finset.finite_toSet _).subset Set.diff_subset).isClosed
    have h0 : (0 : ℝ) ∈ ((q.roots.toFinset : Set ℝ) \ {0})ᶜ := fun h3 => h3.2 rfl
    filter_upwards [nhdsWithin_le_nhds (hclosed.isOpen_compl.mem_nhds h0), self_mem_nhdsWithin]
      with t ht htpos hroot
    apply ht
    refine ⟨?_, ne_of_gt htpos⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hq).mpr hroot
  have hlim : Tendsto (fun t => P.eval t / Q.eval t) (𝓝[>] 0) (𝓝 (P.eval 0 / Q.eval 0)) :=
    ((P.continuous.continuousAt.div Q.continuous.continuousAt (hQ 0 le_rfl)).tendsto).mono_left
      nhdsWithin_le_nhds
  rw [hfe 0 le_rfl]
  refine hlim.congr' ?_
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  have h4 := congrArg (Polynomial.eval t) hid
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero] at h4
  rw [div_eq_div_iff (hQ t (le_of_lt htpos)) ht]
  linarith

/-- The sum over orders of the walk counts is the generating function of self-avoiding walks. -/
theorem saw_series {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (K : ℝ) :
    ∑' m : ℕ, ((Finset.univ.filter (fun p : G.Path x y => p.1.length = m)).card : ℝ) * K ^ m =
      ∑ p : G.Path x y, K ^ p.1.length := by
  rw [tsum_eq_sum (s := Finset.range (Fintype.card V))]
  · rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (G.Path x y)))
      (t := Finset.range (Fintype.card V)) (g := fun p : G.Path x y => p.1.length)
      (fun p _ => Finset.mem_range.mpr p.2.length_lt)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2], Finset.sum_const,
      nsmul_eq_mul]
  · intro m hm
    have hempty : Finset.univ.filter (fun p : G.Path x y => p.1.length = m) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun p _ hp => ?_
      exact hm (Finset.mem_range.mpr (hp ▸ p.2.length_lt))
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]

/-! ## The limit at fixed coupling -/

theorem zc_term_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (K : ℝ) :
    ‖zc G m t * K ^ m‖ ≤ ((Fintype.card G.edgeSet : ℝ) * |K|) ^ m / (m.factorial : ℝ) := by
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (zc_nonneg G m t ht0 ht1),
    mul_pow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (zc_le G m t ht0 ht1) (pow_nonneg (abs_nonneg K) m)

theorem gc_term_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (m : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (K : ℝ) :
    ‖gc G x y m t * K ^ m‖ ≤ ((Fintype.card G.edgeSet : ℝ) * |K|) ^ m / (m.factorial : ℝ) := by
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (gc_nonneg G x y m t ht0 ht1), mul_pow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (gc_le G x y m t ht0 ht1) (pow_nonneg (abs_nonneg K) m)

/-- **The partition function tends to one as the number of components tends to zero**, at every fixed
coupling, the series in the coupling being summed. -/
theorem zc_series_tendsto {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : ℝ) :
    Tendsto (fun t => ∑' m : ℕ, zc G m t * K ^ m) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
    (f := fun t (m : ℕ) => zc G m t * K ^ m) (g := fun m : ℕ => zc G m 0 * K ^ m)
    (bound := fun m : ℕ => ((Fintype.card G.edgeSet : ℝ) * |K|) ^ m / (m.factorial : ℝ))
    (Real.summable_pow_div_factorial _)
    (fun m => (tendsto_of_isRat (isRat_zc G m)).mul_const (K ^ m))
    (by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht m
      exact zc_term_bound G m t ht.1.le ht.2 K)
  have hval : ∑' m : ℕ, zc G m 0 * K ^ m = 1 := by
    rw [tsum_eq_single 0]
    · rw [zc_zero, if_pos rfl, pow_zero, mul_one]
    · intro m hm
      rw [zc_zero, if_neg hm, zero_mul]
  rwa [hval] at h

/-- **The two-point function tends to the generating function of self-avoiding walks as the number of
components tends to zero**, at every fixed coupling, the series in the coupling being summed. -/
theorem gc_series_tendsto {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (K : ℝ) :
    Tendsto (fun t => ∑' m : ℕ, gc G x y m t * K ^ m) (𝓝[>] 0)
      (𝓝 (∑ p : G.Path x y, K ^ p.1.length)) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
    (f := fun t (m : ℕ) => gc G x y m t * K ^ m) (g := fun m : ℕ => gc G x y m 0 * K ^ m)
    (bound := fun m : ℕ => ((Fintype.card G.edgeSet : ℝ) * |K|) ^ m / (m.factorial : ℝ))
    (Real.summable_pow_div_factorial _)
    (fun m => (tendsto_of_isRat (isRat_gc G x y m)).mul_const (K ^ m))
    (by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht m
      exact gc_term_bound G x y m t ht.1.le ht.2 K)
  have hval : ∑' m : ℕ, gc G x y m 0 * K ^ m = ∑ p : G.Path x y, K ^ p.1.length := by
    simp_rw [gc_zero]
    exact saw_series G x y K
  rwa [hval] at h

/-! ## The theorem -/

/-- **T-0206. The `n → 0` limit of the O(n) model is the statistics of self-avoiding walks.**

The model: on any finite simple graph `G`, each site carries a spin in `ℝⁿ`, the spins are independent and
uniform on the sphere `|s|² = n`, and the weight is the Boltzmann weight `exp (K * energy)`, the energy
being the sum over the edges of the dot products of the spins at their ends (`partitionFn`, `twoPointFn`).
The model exists for whole `n ≥ 1` only, so the limit `n → 0` is taken through its dependence on `n`,
which the first five clauses prove (they do not assume it): each order `m` in the coupling `K` is, at
every whole `n ≥ 1`, the value at `n` of one explicit ratio of polynomials (`zc G m`, `gc G x y m`: the
loop expansion, each closed loop carrying `t` and each joining of strands at a site where `d` strands meet
carrying `t / (t + d - 2)`), and the model is the convergent sum of its orders.

Clauses, in order:
1. each order is a ratio of polynomials in the number of components with denominator nonzero on `[0, ∞)`;
2. at every whole `n ≥ 1` the energy moments of the model are these ratios at `n`;
3. the same for the moments with two marked spin components `(s_x · w0) (s_y · w0)`, `w0` any unit vector;
4. the partition function is the sum of its orders, at every whole `n ≥ 1` and every coupling;
5. the same for the two-point function;
6. uniqueness: any ratio of polynomials `p / q` that gives order `m` of the partition function at the whole
   numbers `n ≥ 1` (where `q` does not vanish) tends, as `t → 0+`, to `1` for `m = 0` and to `0` otherwise;
7. uniqueness for the two-point function: such a ratio tends to the number of self-avoiding paths of `m`
   steps from `x` to `y`;
8. order by order, the partition function tends to `1` (order `0`) and `0` (other orders) as `t → 0+`;
9. order by order, the two-point function tends to the number of self-avoiding paths of `m` steps;
10. for `0 ≤ t ≤ 1` and every coupling the sums over the orders converge;
11. at every fixed coupling the summed partition function tends to `1` as `t → 0+`;
12. at every fixed coupling the summed two-point function tends to the generating function of the
    self-avoiding walks from `x` to `y`, the sum over the paths of `K ^ length`;
13. and so does the two-point function divided by the partition function (the correlation). -/
theorem On_limit_is_saw {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) :
    (∀ m : ℕ, IsRat (zc G m) ∧ IsRat (gc G x y m)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, energyMoment G n m = (m.factorial : ℝ) * zc G m n) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ w0 : EuclideanSpace ℝ (Fin n), inner ℝ w0 w0 = 1 → ∀ m : ℕ,
      twoPointMoment G n w0 x y m = (m.factorial : ℝ) * gc G x y m n) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ K : ℝ, HasSum (fun m : ℕ => zc G m n * K ^ m) (partitionFn G n K)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ w0 : EuclideanSpace ℝ (Fin n), inner ℝ w0 w0 = 1 → ∀ K : ℝ,
      HasSum (fun m : ℕ => gc G x y m n * K ^ m) (twoPointFn G n w0 x y K)) ∧
    (∀ (m : ℕ) (p q : Polynomial ℝ), q ≠ 0 →
      (∀ n : ℕ, 1 ≤ n → q.eval (n : ℝ) ≠ 0 →
        p.eval (n : ℝ) / q.eval (n : ℝ) = energyMoment G n m / (m.factorial : ℝ)) →
      Tendsto (fun t => p.eval t / q.eval t) (𝓝[>] 0) (𝓝 (if m = 0 then 1 else 0))) ∧
    (∀ (m : ℕ) (p q : Polynomial ℝ), q ≠ 0 →
      (∀ n : ℕ, 1 ≤ n → q.eval (n : ℝ) ≠ 0 → ∀ w0 : EuclideanSpace ℝ (Fin n), inner ℝ w0 w0 = 1 →
        p.eval (n : ℝ) / q.eval (n : ℝ) = twoPointMoment G n w0 x y m / (m.factorial : ℝ)) →
      Tendsto (fun t => p.eval t / q.eval t) (𝓝[>] 0)
        (𝓝 ((Finset.univ.filter (fun p : G.Path x y => p.1.length = m)).card : ℝ))) ∧
    (∀ m : ℕ, Tendsto (zc G m) (𝓝[>] 0) (𝓝 (if m = 0 then 1 else 0))) ∧
    (∀ m : ℕ, Tendsto (gc G x y m) (𝓝[>] 0)
      (𝓝 ((Finset.univ.filter (fun p : G.Path x y => p.1.length = m)).card : ℝ))) ∧
    (∀ K t : ℝ, 0 ≤ t → t ≤ 1 →
      Summable (fun m : ℕ => zc G m t * K ^ m) ∧ Summable (fun m : ℕ => gc G x y m t * K ^ m)) ∧
    (∀ K : ℝ, Tendsto (fun t => ∑' m : ℕ, zc G m t * K ^ m) (𝓝[>] 0) (𝓝 1)) ∧
    (∀ K : ℝ, Tendsto (fun t => ∑' m : ℕ, gc G x y m t * K ^ m) (𝓝[>] 0)
      (𝓝 (∑ p : G.Path x y, K ^ p.1.length))) ∧
    (∀ K : ℝ, Tendsto
      (fun t => (∑' m : ℕ, gc G x y m t * K ^ m) / (∑' m : ℕ, zc G m t * K ^ m)) (𝓝[>] 0)
      (𝓝 (∑ p : G.Path x y, K ^ p.1.length))) := by
  have hfac : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  refine ⟨fun m => ⟨isRat_zc G m, isRat_gc G x y m⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn m
    haveI : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
    exact energyMoment_eq n G m
  · intro n hn w0 hw m
    haveI : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
    exact twoPointMoment_eq n w0 hw G x y m
  · intro n hn K
    haveI : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
    exact partitionFn_hasSum n G K
  · intro n hn w0 hw K
    haveI : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
    exact twoPointFn_hasSum n w0 hw G x y K
  · intro m p q hq h
    have h2 := rat_unique (isRat_zc G m) p q hq (fun n hn hqn => by
      haveI : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
      rw [h n hn hqn, energyMoment_eq n G m, mul_div_cancel_left₀ _ (hfac m)])
    rwa [zc_zero] at h2
  · intro m p q hq h
    have h2 := rat_unique (isRat_gc G x y m) p q hq (fun n hn hqn => by
      haveI : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
      have hw : inner ℝ (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
          (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = 1 := by
        simp
      rw [h n hn hqn _ hw, twoPointMoment_eq n _ hw G x y m, mul_div_cancel_left₀ _ (hfac m)])
    rwa [gc_zero] at h2
  · intro m
    have h2 := tendsto_of_isRat (isRat_zc G m)
    rwa [zc_zero] at h2
  · intro m
    have h2 := tendsto_of_isRat (isRat_gc G x y m)
    rwa [gc_zero] at h2
  · intro K t ht0 ht1
    exact ⟨Summable.of_norm_bounded (Real.summable_pow_div_factorial _)
        (fun m => zc_term_bound G m t ht0 ht1 K),
      Summable.of_norm_bounded (Real.summable_pow_div_factorial _)
        (fun m => gc_term_bound G x y m t ht0 ht1 K)⟩
  · exact fun K => zc_series_tendsto G K
  · exact fun K => gc_series_tendsto G x y K
  · intro K
    have h2 := (gc_series_tendsto G x y K).div (zc_series_tendsto G K) one_ne_zero
    rwa [div_one] at h2

/-! ## The model written with spins in `ℝⁿ` -/

/-- The law of one spin: the uniform law of the unit sphere carried to the sphere `|s|² = n` of `ℝⁿ`. -/
noncomputable def spinLaw (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (unif n).map fun u : Sph n => Real.sqrt n • (u : EuclideanSpace ℝ (Fin n))

theorem continuous_scale (n : ℕ) :
    Continuous fun u : Sph n => Real.sqrt n • (u : EuclideanSpace ℝ (Fin n)) :=
  continuous_const.smul continuous_subtype_val

theorem spinLaw_prob (n : ℕ) [NeZero n] : IsProbabilityMeasure (spinLaw n) := by
  haveI : IsProbabilityMeasure (unif n) := unif_prob n
  exact Measure.isProbabilityMeasure_map (continuous_scale n).measurable.aemeasurable

/-- The spin law is carried by the sphere `|s|² = n`. -/
theorem spinLaw_sphere (n : ℕ) : ∀ᵐ s ∂(spinLaw n), ‖s‖ ^ 2 = (n : ℝ) := by
  unfold spinLaw
  refine (ae_map_iff (continuous_scale n).measurable.aemeasurable
    (isClosed_eq (continuous_norm.pow 2) continuous_const).measurableSet).mpr
    (Filter.Eventually.of_forall fun u => ?_)
  have hu : ‖((u : Sph n) : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)]

theorem continuous_spin {V : Type*} (n : ℕ) :
    Continuous fun ω : V → Sph n => spin ω :=
  continuous_pi fun v => continuous_const.smul (continuous_subtype_val.comp (continuous_apply v))

/-- An average over independent spins with the law `spinLaw n` is an average over configurations. -/
theorem integral_spinLaw (n : ℕ) [NeZero n] {V : Type*} [Fintype V]
    (F : (V → EuclideanSpace ℝ (Fin n)) → ℝ) (hF : Continuous F) :
    ∫ s, F s ∂(Measure.pi fun _ : V => spinLaw n) = ∫ ω, F (spin ω) ∂(conf V n) := by
  haveI : IsProbabilityMeasure (unif n) := unif_prob n
  have hmap : (Measure.pi fun _ : V => spinLaw n) =
      (conf V n).map (fun ω : V → Sph n => spin ω) :=
    (Measure.pi_map_pi fun _ => (continuous_scale n).measurable.aemeasurable).symm
  rw [hmap, integral_map (continuous_spin n).measurable.aemeasurable hF.aestronglyMeasurable]

theorem continuous_spinEnergy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) : Continuous fun s : V → EuclideanSpace ℝ (Fin n) => spinEnergy G s := by
  unfold spinEnergy
  refine continuous_finset_sum _ fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.lift_mk]
    exact (continuous_apply u).inner (continuous_apply v)

/-- **The partition function in spins.** It is the average of the Boltzmann weight over independent
spins, each uniform on the sphere `|s|² = n`. -/
theorem partitionFn_spins (n : ℕ) [NeZero n] {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : ℝ) :
    partitionFn G n K =
      ∫ s : V → EuclideanSpace ℝ (Fin n), Real.exp (K * spinEnergy G s)
        ∂(Measure.pi fun _ : V => spinLaw n) := by
  exact (integral_spinLaw n (fun s => Real.exp (K * spinEnergy G s))
    (Real.continuous_exp.comp (continuous_const.mul (continuous_spinEnergy G n)))).symm

/-- **The two-point function in spins.** -/
theorem twoPointFn_spins (n : ℕ) [NeZero n] {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w0 : EuclideanSpace ℝ (Fin n)) (x y : V) (K : ℝ) :
    twoPointFn G n w0 x y K =
      ∫ s : V → EuclideanSpace ℝ (Fin n),
        inner ℝ (s x) w0 * inner ℝ (s y) w0 * Real.exp (K * spinEnergy G s)
        ∂(Measure.pi fun _ : V => spinLaw n) := by
  exact (integral_spinLaw n
    (fun s => inner ℝ (s x) w0 * inner ℝ (s y) w0 * Real.exp (K * spinEnergy G s))
    ((((continuous_apply x).inner continuous_const).mul
      ((continuous_apply y).inner continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_spinEnergy G n))))).symm

/-! ## The record's bond graph -/

/-- The record's bond graph on a family of places in `ℤ⁴`: two places are joined when their difference
is one of the 24 bonds, the integer vectors of squared length 4. -/
def recordGraph {W : Type*} (pos : W → Fin 4 → ℤ) : SimpleGraph W where
  Adj a b := ∑ i, (pos a i - pos b i) ^ 2 = 4
  symm := fun a b h =>
    (Finset.sum_congr rfl fun i _ => by ring :
      ∑ i, (pos b i - pos a i) ^ 2 = ∑ i, (pos a i - pos b i) ^ 2).trans h
  loopless := fun a h => by simp at h

/-- A bond has every coordinate between `-2` and `2`. -/
theorem bond_range (b : Fin 4 → ℤ) (h : ∑ i, b i ^ 2 = 4) (i : Fin 4) : -2 ≤ b i ∧ b i ≤ 2 := by
  have h1 : b i ^ 2 ≤ ∑ j, b j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (b j)) (Finset.mem_univ i)
  rw [h] at h1
  constructor <;> nlinarith

/-- There are 24 bonds. -/
theorem bonds_count :
    ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-2 : ℤ) 2).filter
      fun b => ∑ i, b i ^ 2 = 4).card = 24 := by
  decide +kernel

/-- **On the record's bond graph**, over any finite family of places: as the number of components tends
to zero the partition function tends to one and the two-point function, and the correlation, tend to
the generating function of the self-avoiding walks from `x` to `y`. -/
theorem On_limit_on_record {W : Type*} [Fintype W] [DecidableEq W] (pos : W → Fin 4 → ℤ)
    [DecidableRel (recordGraph pos).Adj] (x y : W) (K : ℝ) :
    Tendsto (fun t => ∑' m : ℕ, zc (recordGraph pos) m t * K ^ m) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => ∑' m : ℕ, gc (recordGraph pos) x y m t * K ^ m) (𝓝[>] 0)
      (𝓝 (∑ p : (recordGraph pos).Path x y, K ^ p.1.length)) ∧
    Tendsto (fun t => (∑' m : ℕ, gc (recordGraph pos) x y m t * K ^ m) /
        (∑' m : ℕ, zc (recordGraph pos) m t * K ^ m)) (𝓝[>] 0)
      (𝓝 (∑ p : (recordGraph pos).Path x y, K ^ p.1.length)) :=
  ⟨(On_limit_is_saw (recordGraph pos) x y).2.2.2.2.2.2.2.2.2.2.1 K,
    (On_limit_is_saw (recordGraph pos) x y).2.2.2.2.2.2.2.2.2.2.2.1 K,
    (On_limit_is_saw (recordGraph pos) x y).2.2.2.2.2.2.2.2.2.2.2.2 K⟩

end W46_T0206

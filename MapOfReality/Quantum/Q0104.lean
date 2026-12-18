import Mathlib

-- Q-0104. Derive the uncertainty trade-off between the number of quanta in an oscillator and its phase.

noncomputable section
open ComplexConjugate
open scoped InnerProductSpace

namespace W35J.Q0104

abbrev Ket := ℓ²(ℕ, ℂ)

def domain (x : Ket) : Prop := Memℓp (fun n : ℕ => (n : ℂ) * x n) 2

def number (x : Ket) (h : domain x) : Ket := ⟨fun n => (n : ℂ) * x n, h⟩

def lower (x : Ket) : Ket :=
  ⟨fun n => x (n + 1), by
    apply memℓp_gen
    exact (summable_nat_add_iff 1).2 ((lp.memℓp x).summable (by norm_num))⟩

def raise (x : Ket) : Ket :=
  ⟨fun n => Nat.casesOn (motive := fun _ => ℂ) n 0 (fun m => x m), by
    apply memℓp_gen
    apply (summable_nat_add_iff 1).1
    exact (lp.memℓp x).summable (by norm_num)⟩

theorem lower_raise (x : Ket) : lower (raise x) = x := rfl

theorem raise_lower (x : Ket) : raise (lower x) = x - lp.single (E := fun _ : ℕ => ℂ) 2 0 (x 0) := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
    change 0 = x 0 - lp.single (E := fun _ : ℕ => ℂ) 2 0 (x 0) 0
    rw [lp.single_apply_self, sub_self]
  | succ n =>
    change x (n + 1) = x (n + 1) - lp.single (E := fun _ : ℕ => ℂ) 2 0 (x 0) (n + 1)
    rw [lp.single_apply_ne _ _ _ (Nat.succ_ne_zero n), sub_zero]

theorem adjoint (x y : Ket) : ⟪lower x, y⟫_ℂ = ⟪x, raise y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, (lp.summable_inner (𝕜 := ℂ) x (raise y)).tsum_eq_zero_add]
  change _ = ⟪x 0, (0 : ℂ)⟫_ℂ + _
  rw [inner_zero_right, zero_add]
  rfl

def rotate (q : ℂ) (hq : ‖q‖ = 1) (x : Ket) : Ket :=
  ⟨fun n => q ^ n * x n, by
    apply memℓp_gen
    simp only [norm_mul, norm_pow, hq, one_pow, one_mul]
    exact (lp.memℓp x).summable (by norm_num)⟩

theorem rotate_inner (q : ℂ) (hq : ‖q‖ = 1) (x y : Ket) :
    ⟪rotate q hq x, rotate q hq y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  change ⟪q ^ n • x n, q ^ n • y n⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
      norm_pow, hq, one_pow]
  norm_num

def phase (x : Ket) : ℂ := ⟪x, lower x⟫_ℂ

theorem phase_covariant (q : ℂ) (hq : ‖q‖ = 1) (x : Ket) :
    phase (rotate q hq x) = q * phase x := by
  have e : lower (rotate q hq x) = q • rotate q hq (lower x) := by
    apply lp.ext
    funext n
    change q ^ (n + 1) * x (n + 1) = q * (q ^ n * x (n + 1))
    rw [pow_succ', mul_assoc]
  rw [phase, e, inner_smul_right, rotate_inner, phase]

theorem scaled_domain (a : ℂ) (x : Ket) : Memℓp (fun n => a * x n) 2 :=
  lp.memℓp (a • x)

def scale (a : ℂ) (x : Ket) : Ket := ⟨fun n => a * x n, scaled_domain a x⟩

theorem scale_eq (a : ℂ) (x : Ket) : scale a x = a • x := rfl

def cosine (x : Ket) : Ket := scale (1 / 2) (lower x + raise x)

def sine (x : Ket) : Ket := scale (-Complex.I / 2) (lower x - raise x)

theorem means (x : Ket) :
    ⟪x, cosine x⟫_ℂ = (phase x).re ∧ ⟪x, sine x⟫_ℂ = (phase x).im := by
  have h : ⟪x, raise x⟫_ℂ = conj (phase x) := by
    rw [phase, inner_conj_symm, adjoint]
  simp only [cosine, sine, scale_eq, inner_smul_right, inner_add_right, inner_sub_right, h]
  change (1 / 2 : ℂ) * (phase x + conj (phase x)) = _ ∧
    -Complex.I / 2 * (phase x - conj (phase x)) = _
  constructor <;> apply Complex.ext <;> norm_num <;> ring

theorem number_real (x : Ket) (h : domain x) : ⟪number x h, x⟫_ℂ = ⟪x, number x h⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  change ⟪(n : ℂ) • x n, x n⟫_ℂ = ⟪x n, (n : ℂ) • x n⟫_ℂ
  rw [inner_smul_left, inner_smul_right, map_natCast]

theorem number_shift (x : Ket) (h : domain x) :
    ⟪x, lower (number x h)⟫_ℂ = ⟪number x h, lower x⟫_ℂ + phase x := by
  rw [phase, lp.inner_eq_tsum, lp.inner_eq_tsum, lp.inner_eq_tsum,
      ← (lp.summable_inner (𝕜 := ℂ) (number x h) (lower x)).tsum_add
        (lp.summable_inner (𝕜 := ℂ) x (lower x))]
  refine tsum_congr fun n => ?_
  change ⟪x n, (↑(n + 1) : ℂ) • x (n + 1)⟫_ℂ =
    ⟪(n : ℂ) • x n, x (n + 1)⟫_ℂ + ⟪x n, x (n + 1)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, map_natCast, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem quadrature_commutators (x : Ket) (h : domain x) :
    (⟪number x h, cosine x⟫_ℂ).im = -(phase x).im / 2 ∧
    (⟪number x h, sine x⟫_ℂ).im = (phase x).re / 2 := by
  have e : ⟪number x h, raise x⟫_ℂ = conj (⟪number x h, lower x⟫_ℂ + phase x) := by
    rw [← number_shift x h, inner_conj_symm, adjoint]
  simp only [cosine, sine, scale_eq, inner_smul_right, inner_add_right, inner_sub_right, e]
  generalize ⟪number x h, lower x⟫_ℂ = w
  constructor <;> norm_num <;> ring

def centered (x y : Ket) : Ket := y - scale ⟪x, y⟫_ℂ x

def variance (x y : Ket) : ℝ := ‖centered x y‖ ^ 2

theorem orthogonal {x : Ket} (hx : ‖x‖ = 1) (y : Ket) :
    ⟪centered x y, x⟫_ℂ = 0 := by
  rw [centered, scale_eq, inner_sub_left, inner_smul_left, inner_conj_symm,
      inner_self_eq_norm_sq_to_K, hx]
  simp

theorem covariance_bound {x : Ket} (hx : ‖x‖ = 1) (y z : Ket)
    (hy : ⟪y, x⟫_ℂ = ⟪x, y⟫_ℂ) (hz : ⟪z, x⟫_ℂ = ⟪x, z⟫_ℂ) :
    (⟪y, z⟫_ℂ).im ^ 2 ≤ variance x y * variance x z := by
  have realProd : (⟪y, x⟫_ℂ * ⟪x, z⟫_ℂ).im = 0 := by
    have e : conj (⟪y, x⟫_ℂ * ⟪x, z⟫_ℂ) = ⟪y, x⟫_ℂ * ⟪x, z⟫_ℂ := by
      rw [map_mul, inner_conj_symm, inner_conj_symm, hy, hz]
    have hi := congrArg Complex.im e
    rw [Complex.conj_im] at hi
    linarith
  have e : (⟪centered x y, centered x z⟫_ℂ).im = (⟪y, z⟫_ℂ).im := by
    rw [show centered x z = z - ⟪x, z⟫_ℂ • x from rfl, inner_sub_right, inner_smul_right, orthogonal hx, mul_zero,
        sub_zero, centered, scale_eq, inner_sub_left, inner_smul_left, inner_conj_symm,
        Complex.sub_im, realProd, sub_zero]
  rw [← e, variance, variance, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans
    (norm_inner_le_norm _ _)) _

theorem quadrature_uncertainty {x : Ket} (hx : ‖x‖ = 1) (h : domain x) :
    (phase x).im ^ 2 / 4 ≤ variance x (number x h) * variance x (cosine x) ∧
    (phase x).re ^ 2 / 4 ≤ variance x (number x h) * variance x (sine x) := by
  have c : ⟪cosine x, x⟫_ℂ = ⟪x, cosine x⟫_ℂ := by
    rw [← inner_conj_symm, (means x).1, Complex.conj_ofReal]
  have s : ⟪sine x, x⟫_ℂ = ⟪x, sine x⟫_ℂ := by
    rw [← inner_conj_symm, (means x).2, Complex.conj_ofReal]
  have hc := covariance_bound hx _ _ (number_real x h) c
  have hs := covariance_bound hx _ _ (number_real x h) s
  rw [(quadrature_commutators x h).1] at hc
  rw [(quadrature_commutators x h).2] at hs
  constructor
  · convert hc using 1
    ring
  · convert hs using 1
    ring

theorem variance_eq {x : Ket} (hx : ‖x‖ = 1) (y : Ket) :
    variance x y = ‖y‖ ^ 2 - ‖⟪x, y⟫_ℂ‖ ^ 2 := by
  have e : ⟪centered x y, centered x y⟫_ℂ =
      ⟪y, y⟫_ℂ - conj ⟪x, y⟫_ℂ * ⟪x, y⟫_ℂ := by
    calc
      _ = ⟪centered x y, y⟫_ℂ - ⟪x, y⟫_ℂ * ⟪centered x y, x⟫_ℂ := by
        simp only [centered, scale_eq]
        rw [inner_sub_right, inner_smul_right]
      _ = _ := by rw [orthogonal hx, mul_zero, sub_zero, centered, scale_eq, inner_sub_left, inner_smul_left]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, Complex.conj_mul'] at e
  unfold variance
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow]
  exact e

theorem shift_norms (x : Ket) :
    ‖lower x‖ ^ 2 = ‖x‖ ^ 2 - ‖x 0‖ ^ 2 ∧ ‖raise x‖ ^ 2 = ‖x‖ ^ 2 := by
  have a : ⟪lower x, lower x⟫_ℂ = ⟪x, x⟫_ℂ - ⟪x 0, x 0⟫_ℂ := by
    rw [adjoint, raise_lower, inner_sub_right, lp.inner_single_right]
  have b : ⟪x, x⟫_ℂ = ⟪raise x, raise x⟫_ℂ := by
    rw [← adjoint, lower_raise]
  simp only [inner_self_eq_norm_sq_to_K] at a b
  constructor
  · exact_mod_cast a
  · exact_mod_cast b.symm

theorem quadrature_sum {x : Ket} (hx : ‖x‖ = 1) :
    variance x (cosine x) + variance x (sine x) =
      1 - ‖x 0‖ ^ 2 / 2 - ‖phase x‖ ^ 2 := by
  rw [variance_eq hx, variance_eq hx, (means x).1, (means x).2,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Complex.sq_norm (phase x), Complex.normSq_apply,
      cosine, sine, scale_eq, scale_eq, norm_smul, norm_smul, norm_div, norm_div, norm_neg,
      Complex.norm_I, norm_one, Complex.norm_ofNat]
  have h := parallelogram_law_with_norm ℂ (lower x) (raise x)
  simp only [← sq, (shift_norms x).1, (shift_norms x).2, hx] at h
  linarith

theorem number_phase {x : Ket} (hx : ‖x‖ = 1) (h : domain x) :
    ‖phase x‖ ^ 2 / 4 ≤
      variance x (number x h) * (1 - ‖x 0‖ ^ 2 / 2 - ‖phase x‖ ^ 2) := by
  rw [← quadrature_sum hx, Complex.sq_norm, Complex.normSq_apply, mul_add]
  obtain ⟨c, s⟩ := quadrature_uncertainty hx h
  linarith

open MeasureTheory AddCircle

abbrev Angle := AddCircle (1 : ℝ)

abbrev μ := @haarAddCircle 1 (by exact ⟨by norm_num⟩)

def pad (x : Ket) (k : ℤ) : ℂ := if k < 0 then 0 else x k.toNat

theorem nonnegative_bins (x : Ket) (n : ℕ) : pad x n = x n := by simp [pad]

theorem cast_injective : Function.Injective (fun n : ℕ => (n : ℤ)) := by
  intro a b h
  change (a : ℤ) = (b : ℤ) at h
  exact_mod_cast h

theorem outside {k : ℤ} (hk : k ∉ Set.range (fun n : ℕ => (n : ℤ))) : k < 0 := by
  by_contra! h
  exact hk ⟨k.toNat, Int.toNat_of_nonneg h⟩

def modes (x : Ket) : ℓ²(ℤ, ℂ) :=
  ⟨pad x, by
    apply memℓp_gen
    refine (cast_injective.summable_iff ?_).mp ?_
    · intro k hk
      simp [pad, outside hk]
    · simp only [Function.comp_def, nonnegative_bins]
      exact (lp.memℓp x).summable (by norm_num)⟩

theorem wave_exists (x : Ket) : ∃ f : Lp ℂ 2 μ, ∀ k : ℤ, fourierCoeff f k = pad x k := by
  refine ⟨fourierBasis.repr.symm (modes x), fun k => ?_⟩
  rw [← fourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]
  rfl

def wave (x : Ket) : Lp ℂ 2 μ := (wave_exists x).choose

theorem wave_coeff (x : Ket) (k : ℤ) : fourierCoeff (wave x) k = pad x k :=
  (wave_exists x).choose_spec k

theorem wave_eq (x : Ket) : wave x = fourierBasis.repr.symm (modes x) := by
  apply (@fourierBasis 1 _).repr.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply lp.ext
  funext k
  rw [fourierBasis_repr, wave_coeff]
  rfl

theorem wave_inner (x y : Ket) : ⟪wave x, wave y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [wave_eq, wave_eq, LinearIsometryEquiv.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine Eq.trans (cast_injective.tsum_eq ?_).symm ?_
  · intro k hk
    by_contra h
    apply hk
    change ⟪pad x k, pad y k⟫_ℂ = 0
    simp [pad, outside h]
  · refine tsum_congr fun n => ?_
    change ⟪pad x n, pad y n⟫_ℂ = _
    rw [nonnegative_bins, nonnegative_bins]

theorem pad_raise (x : Ket) (k : ℤ) : pad (raise x) k = pad x (k - 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [pad, hk, show k - 1 < 0 by omega]
  · norm_num [pad]
    rfl
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ↑(n + 1) := ⟨(k - 1).toNat, by omega⟩
    rw [nonnegative_bins, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, nonnegative_bins]
    rfl

theorem wave_raise (x : Ket) :
    ⇑(wave (raise x)) =ᵐ[μ] (fun t : Angle => fourier 1 t * wave x t) := by
  have hm : MemLp (fun t : Angle => fourier 1 t * wave x t) 2 μ := by
    refine (Lp.memLp (wave x)).congr_norm
      ((@fourier 1 1).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (wave x))) ?_
    exact Filter.Eventually.of_forall fun t => by rw [norm_mul, fourier_one, Circle.norm_coe, one_mul]
  have e : wave (raise x) = hm.toLp _ := by
    apply (@fourierBasis 1 _).repr.injective
    apply lp.ext
    funext k
    rw [fourierBasis_repr, fourierBasis_repr, wave_coeff, pad_raise, ← wave_coeff]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with t ht
    rw [ht, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← fourier_add, neg_sub]
    rw [sub_eq_neg_add]
  rw [e]
  exact hm.coeFn_toLp

def density (x : Ket) (t : Angle) : ℝ := ‖wave x t‖ ^ 2

theorem phase_mass {x : Ket} (hx : ‖x‖ = 1) : ∫ t, density x t ∂μ = 1 := by
  have h := wave_inner x x
  rw [L2.inner_def, inner_self_eq_norm_sq_to_K, hx] at h
  have r := congrArg RCLike.re h
  rw [← integral_re] at r
  · simp only [← norm_sq_eq_re_inner] at r
    simpa [density] using r
  · exact L2.integrable_inner _ _

theorem phase_moment (x : Ket) :
    phase x = ∫ t : Angle, fourier (-1) t * (density x t : ℂ) ∂μ := by
  have h : phase x = ⟪raise x, x⟫_ℂ := by
    have e := congrArg conj (adjoint x x)
    rwa [inner_conj_symm, inner_conj_symm] at e
  rw [h, ← wave_inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wave_raise x] with t ht
  rw [RCLike.inner_apply', ht, map_mul, mul_assoc, fourier_neg,
    Complex.conj_mul', density, Complex.ofReal_pow]

theorem oscillator_phase_tradeoff {x : Ket} (hx : ‖x‖ = 1) (h : domain x) :
    (∀ t, 0 ≤ density x t) ∧ (∫ t, density x t ∂μ) = 1 ∧
    let z := ∫ t : Angle, fourier (-1) t * (density x t : ℂ) ∂μ
    ‖z‖ ^ 2 / 4 ≤ variance x (number x h) * (1 - ‖x 0‖ ^ 2 / 2 - ‖z‖ ^ 2) := by
  refine ⟨fun _ => sq_nonneg _, phase_mass hx, ?_⟩
  exact (phase_moment x) ▸ number_phase hx h

theorem holevo_bound {x : Ket} (hx : ‖x‖ = 1) (h : domain x) (hz : phase x ≠ 0) :
    1 / 4 ≤ variance x (number x h) * (1 / ‖phase x‖ ^ 2 - 1) := by
  have p : 0 < ‖phase x‖ := norm_pos_iff.mpr hz
  have a : 0 ≤ variance x (number x h) := sq_nonneg _
  have b := mul_nonneg a (sq_nonneg ‖x 0‖)
  field_simp
  linarith [number_phase hx h]

theorem adjacent_levels :
    ∃ x : Ket, ‖x‖ = 1 ∧ domain x ∧ phase x = 1 / 2 := by
  let a : ℂ := ↑(Real.sqrt (1 / 2))
  have ha : ⟪a, a⟫_ℂ = 1 / 2 := by
    rw [RCLike.inner_apply', Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (by norm_num)]
    norm_num
  let v : ℕ → Ket := fun n => lp.single 2 n a
  let x := v 0 + v 1
  have x0 : x 0 = a := by simp [x, v]
  have x1 : x 1 = a := by simp [x, v]
  have x2 : ∀ n : ℕ, x (n + 2) = 0 := by
    intro n
    simp [x, v, show n + 2 ≠ 1 by omega]
  refine ⟨x, ?_, ?_, ?_⟩
  · have e : ⟪x, x⟫_ℂ = 1 := by
      change ⟪v 0 + v 1, x⟫_ℂ = 1
      rw [inner_add_left, lp.inner_single_left, lp.inner_single_left, x0, x1, ha]
      norm_num
    have f := congrArg RCLike.re e
    rw [← norm_sq_eq_re_inner] at f
    change ‖x‖ ^ 2 = 1 at f
    nlinarith [norm_nonneg x]
  · have e : (fun n : ℕ => (n : ℂ) * x n) = ⇑(v 1) := by
      funext n
      rcases n with _ | (_ | n)
      · simp [v]
      · simp [x1, v]
      · simp [x2, v]
    unfold domain
    rw [e]
    exact lp.memℓp _
  · change ⟪v 0 + v 1, lower x⟫_ℂ = 1 / 2
    rw [inner_add_left, lp.inner_single_left, lp.inner_single_left]
    change ⟪a, x 1⟫_ℂ + ⟪a, x 2⟫_ℂ = 1 / 2
    rw [x1, x2 0, inner_zero_right, add_zero, ha]

end W35J.Q0104

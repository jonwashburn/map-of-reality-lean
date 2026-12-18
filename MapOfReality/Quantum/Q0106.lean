import Mathlib

-- Derive squeezed states, which reduce the noise of one quadrature below the vacuum level at the cost of the other.
noncomputable section
namespace W35F.Q0106

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate NNReal Real

abbrev Wave := ℝ → ℂ

def X (f : Wave) (x : ℝ) : ℂ := x * f x
def P (f : Wave) (x : ℝ) : ℂ := -Complex.I * deriv f x
def lower (f : Wave) (x : ℝ) : ℂ := (X f x + Complex.I * P f x) / Real.sqrt 2
def raise (f : Wave) (x : ℝ) : ℂ := (X f x - Complex.I * P f x) / Real.sqrt 2

def mass (f : Wave) : ℝ := ∫ x, ‖f x‖ ^ 2
def overlap (f g : Wave) : ℂ := ∫ x, conj (f x) * g x
def noise (A : Wave → Wave) (f : Wave) : ℝ :=
  mass (fun x => A f x - overlap f (A f) * f x)

theorem noise_centered {A : Wave → Wave} {f : Wave} (h : overlap f (A f) = 0) :
    noise A f = mass (A f) := by simp [noise, h]

theorem canonical {f : Wave} {x : ℝ} (h : DifferentiableAt ℝ f x) :
    X (P f) x - P (X f) x = Complex.I * f x := by
  have hX : HasDerivAt (X f) (1 * f x + (x : ℂ) * deriv f x) x := by
    simpa only [Complex.ofReal_one] using
      (hasDerivAt_id' x).ofReal_comp.mul h.hasDerivAt
  unfold X P
  rw [show deriv (fun y : ℝ => (y : ℂ) * f y) x = _ from hX.deriv]
  ring

theorem lower_formula (f : Wave) (x : ℝ) :
    lower f x = (X f x + deriv f x) / Real.sqrt 2 := by
  rw [lower, P, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

theorem raise_formula (f : Wave) (x : ℝ) :
    raise f x = (X f x - deriv f x) / Real.sqrt 2 := by
  rw [raise, P, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

def vacuum (x : ℝ) : ℂ := ↑(√((√π)⁻¹) * Real.exp (-x ^ 2 / 2))

theorem vacuum_deriv (x : ℝ) : HasDerivAt vacuum (-X vacuum x) x := by
  have he : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    convert (hasDerivAt_pow 2 x).neg.div_const (2 : ℝ) using 1
    norm_num
    ring
  convert (he.exp.const_mul (√((√π)⁻¹))).ofReal_comp using 1
  unfold X vacuum
  push_cast
  ring

theorem vacuum_annihilated (x : ℝ) : lower vacuum x = 0 := by
  rw [lower_formula, (vacuum_deriv x).deriv, add_neg_cancel, zero_div]

theorem vacuum_density (x : ℝ) :
    ‖vacuum x‖ ^ 2 = gaussianPDFReal 0 (1 / 2 : ℝ≥0) x := by
  rw [vacuum, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (by positivity), sq, ← Real.exp_add, gaussianPDFReal]
  push_cast
  ring_nf

theorem vacuum_norm : mass vacuum = 1 := by
  simp_rw [mass, vacuum_density]
  exact integral_gaussianPDFReal_eq_one 0 (by norm_num)

theorem vacuum_position_center : overlap vacuum (X vacuum) = 0 := by
  have h : ∫ x : ℝ, gaussianPDFReal 0 (1 / 2 : ℝ≥0) x * x = 0 := by
    simpa only [smul_eq_mul] using
      (integral_gaussianReal_eq_integral_smul (μ := 0) (f := fun x => x)
        (show (1 / 2 : ℝ≥0) ≠ 0 by norm_num)).symm.trans integral_id_gaussianReal
  have hx (x : ℝ) : conj (vacuum x) * X vacuum x =
      ↑(gaussianPDFReal 0 (1 / 2 : ℝ≥0) x * x) := by
    rw [← vacuum_density, X, vacuum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [overlap, hx]
  rw [integral_complex_ofReal, h, Complex.ofReal_zero]

theorem vacuum_position_mass : mass (X vacuum) = 1 / 2 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := (1 / 2 : ℝ≥0))
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simp only [integral_id_gaussianReal, sub_zero] at hv
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)] at hv
  have hx (x : ℝ) : ‖X vacuum x‖ ^ 2 = gaussianPDFReal 0 (1 / 2 : ℝ≥0) x * x ^ 2 := by
    rw [X, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      vacuum_density, mul_comm]
  simp_rw [mass, hx]
  simpa only [smul_eq_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hv

theorem vacuum_momentum (x : ℝ) : P vacuum x = Complex.I * X vacuum x := by
  rw [P, (vacuum_deriv x).deriv, neg_mul_neg]

theorem vacuum_momentum_center : overlap vacuum (P vacuum) = 0 := by
  simp_rw [overlap, vacuum_momentum]
  simp_rw [mul_left_comm (conj _) Complex.I]
  rw [integral_const_mul, ← overlap, vacuum_position_center, mul_zero]

theorem vacuum_momentum_mass : mass (P vacuum) = 1 / 2 := by
  simp_rw [mass, vacuum_momentum, norm_mul, Complex.norm_I, one_mul]
  exact vacuum_position_mass

theorem vacuum_noise :
    noise X vacuum = 1 / 2 ∧ noise P vacuum = 1 / 2 := by
  rw [noise_centered vacuum_position_center, noise_centered vacuum_momentum_center]
  exact ⟨vacuum_position_mass, vacuum_momentum_mass⟩

def D (s : ℝ) (f : Wave) (x : ℝ) : ℂ := (√s : ℂ) * f (s * x)

theorem D_linear (s : ℝ) (a : ℂ) (f g : Wave) :
    D s (a • f + g) = a • D s f + D s g := by
  funext x
  simp only [D, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem D_comp {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (f : Wave) :
    D s (D t f) = D (s*t) f := by
  funext x
  rw [D, D, D, Real.sqrt_mul hs, Complex.ofReal_mul, mul_assoc, mul_comm s t, mul_assoc]

theorem D_inverse {s : ℝ} (hs : 0 < s) (f : Wave) :
    D s⁻¹ (D s f) = f := by
  rw [D_comp (inv_nonneg.mpr hs.le), inv_mul_cancel₀ hs.ne']
  funext x
  simp [D]

theorem D_mass {s : ℝ} (hs : 0 < s) (f : Wave) : mass (D s f) = mass f := by
  simp_rw [mass, D, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt hs.le]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => ‖f x‖ ^ 2),
    abs_of_pos (inv_pos.mpr hs), smul_eq_mul, mul_inv_cancel_left₀ hs.ne']

theorem D_overlap {s : ℝ} (hs : 0 < s) (f g : Wave) :
    overlap (D s f) (D s g) = overlap f g := by
  have h (x : ℝ) : conj (D s f x) * D s g x =
      (s : ℂ) * (conj (f (s*x)) * g (s*x)) := by
    rw [D, D, map_mul, Complex.conj_ofReal, mul_mul_mul_comm,
      ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hs.le]
  simp_rw [overlap, h]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => conj (f x) * g x),
    abs_of_pos (inv_pos.mpr hs), Complex.real_smul, Complex.ofReal_inv,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hs.ne')]

theorem X_D {s : ℝ} (hs : 0 < s) (f : Wave) :
    X (D s f) = ((s⁻¹ : ℝ) : ℂ) • D s (X f) := by
  funext x
  simp only [X, D, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  have h := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp

theorem D_deriv {f : Wave} {s x : ℝ} (hf : DifferentiableAt ℝ f (s*x)) :
    HasDerivAt (D s f) ((√s : ℂ) * ((s : ℂ) * deriv f (s*x))) x := by
  have h : HasDerivAt (fun y : ℝ => s * y) s x := by
    simpa using (hasDerivAt_id' x).const_mul s
  simpa only [Complex.real_smul] using
    (hf.hasDerivAt.scomp x h).const_mul (√s : ℂ)

theorem P_D (s : ℝ) {f : Wave} (hf : Differentiable ℝ f) :
    P (D s f) = (s : ℂ) • D s (P f) := by
  funext x
  simp only [P, Pi.smul_apply, smul_eq_mul, (D_deriv (s := s) (x := x) (hf _)).deriv]
  rw [D, P]
  ring

theorem D_noise {s : ℝ} (hs : 0 < s) (A : Wave → Wave) (f : Wave) (z : ℝ)
    (h : A (D s f) = (z : ℂ) • D s (A f)) :
    noise A (D s f) = z ^ 2 * noise A f := by
  have hover : overlap (D s f) (A (D s f)) = (z : ℂ) * overlap f (A f) := by
    rw [h, ← D_overlap hs f (A f)]
    simp only [overlap, Pi.smul_apply, smul_eq_mul, mul_left_comm (conj _) (z : ℂ),
      integral_const_mul]
  let r := fun x => A f x - overlap f (A f) * f x
  have hcenter : (fun x => A (D s f) x - overlap (D s f) (A (D s f)) * D s f x) =
      (fun x => (z : ℂ) * D s r x) := by
    funext x
    rw [hover, h]
    simp only [D, Pi.smul_apply, smul_eq_mul, r]
    ring
  unfold noise
  rw [hcenter]
  change (∫ x, ‖(z : ℂ) * D s r x‖ ^ 2) = z ^ 2 * mass r
  simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul, ← mass, D_mass hs]

theorem squeezed_noise {s : ℝ} (hs : 0 < s) :
    noise X (D s vacuum) = 1 / (2 * s^2) ∧
    noise P (D s vacuum) = s^2 / 2 := by
  have hd : Differentiable ℝ vacuum := fun x => (vacuum_deriv x).differentiableAt
  rw [D_noise hs X vacuum s⁻¹ (X_D hs vacuum), D_noise hs P vacuum s (P_D s hd),
    vacuum_noise.1, vacuum_noise.2]
  constructor <;> ring

def μ (s : ℝ) : ℝ := (s + s⁻¹) / 2
def ν (s : ℝ) : ℝ := (s - s⁻¹) / 2

theorem squeeze_coefficients {s : ℝ} (hs : 0 < s) :
    μ s ^ 2 - ν s ^ 2 = 1 := by
  unfold μ ν
  field_simp
  ring

theorem transported_lower {s : ℝ} (hs : 0 < s) {f : Wave}
    (hf : Differentiable ℝ f) (x : ℝ) :
    μ s * lower (D s f) x + ν s * raise (D s f) x = D s (lower f) x := by
  rw [lower, raise, X_D hs, P_D s hf, Pi.smul_apply, Pi.smul_apply, D, D, D, lower]
  unfold μ ν
  simp only [smul_eq_mul]
  push_cast
  have hz := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp
  ring

theorem squeezed_annihilated {s : ℝ} (hs : 0 < s) (x : ℝ) :
    μ s * lower (D s vacuum) x + ν s * raise (D s vacuum) x = 0 := by
  rw [transported_lower hs (fun t => (vacuum_deriv t).differentiableAt), D,
    vacuum_annihilated, mul_zero]

theorem minimum_product {s : ℝ} (hs : 0 < s) :
    noise X (D s vacuum) * noise P (D s vacuum) = 1 / 4 := by
  rw [(squeezed_noise hs).1, (squeezed_noise hs).2]
  field_simp
  norm_num

theorem position_squeezed {s : ℝ} (hs : 1 < s) :
    mass (D s vacuum) = 1 ∧
    noise X (D s vacuum) < noise X vacuum ∧
    noise P vacuum < noise P (D s vacuum) ∧
    noise X (D s vacuum) * noise P (D s vacuum) = 1 / 4 := by
  have hp : 0 < s := by linarith
  refine ⟨(D_mass hp vacuum).trans vacuum_norm, ?_, ?_, minimum_product hp⟩
  · rw [(squeezed_noise hp).1, vacuum_noise.1]
    exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
  · rw [(squeezed_noise hp).2, vacuum_noise.2]
    nlinarith

theorem momentum_squeezed {s : ℝ} (hp : 0 < s) (hs : s < 1) :
    mass (D s vacuum) = 1 ∧
    noise P (D s vacuum) < noise P vacuum ∧
    noise X vacuum < noise X (D s vacuum) ∧
    noise X (D s vacuum) * noise P (D s vacuum) = 1 / 4 := by
  refine ⟨(D_mass hp vacuum).trans vacuum_norm, ?_, ?_, minimum_product hp⟩
  · rw [(squeezed_noise hp).2, vacuum_noise.2]
    nlinarith
  · rw [(squeezed_noise hp).1, vacuum_noise.1]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

def shift (A : Wave → Wave) (f : Wave) (a : ℝ) : Wave := fun x => A f x - a * f x

theorem square_integrable {f : Wave} (h : MemLp f 2 (volume : Measure ℝ)) :
    Integrable (fun x => ‖f x‖ ^ 2) := (memLp_two_iff_integrable_sq_norm h.1).mp h

theorem shift_domain {f : Wave} {A : Wave → Wave} (a : ℝ)
    (hf : MemLp f 2 (volume : Measure ℝ)) (h : MemLp (A f) 2 (volume : Measure ℝ)) :
    MemLp (shift A f a) 2 (volume : Measure ℝ) :=
  h.sub (hf.const_smul (a : ℂ))

theorem mean_X_real (f : Wave) : ((overlap f (X f)).re : ℂ) = overlap f (X f) := by
  apply Complex.conj_eq_iff_re.mp
  rw [overlap, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [X, map_mul, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
  ring

theorem mean_P_real {f : Wave} (hd : Differentiable ℝ f)
    (hf : MemLp f 2 (volume : Measure ℝ)) (hp : MemLp (P f) 2 (volume : Measure ℝ)) :
    ((overlap f (P f)).re : ℂ) = overlap f (P f) := by
  have hi : Integrable (fun x => conj (f x) * P f x) := hf.star.integrable_mul hp
  have hd' (x : ℝ) : HasDerivAt (fun t => ‖f t‖ ^ 2)
      ((-2 : ℝ) * RCLike.im (conj (f x) * P f x)) x := by
    convert (hd x).hasDerivAt.norm_sq using 1
    change -2 * (conj (f x) * P f x).im = 2 * inner ℝ (f x) (deriv f x)
    simp [Complex.inner, P, Complex.mul_im, Complex.mul_re]
    ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd'
    (hi.im.const_mul (-2 : ℝ)) (square_integrable hf)
  rw [integral_const_mul, integral_im hi] at h
  exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr
    ((mul_eq_zero.mp h).resolve_left (by norm_num)))

theorem packet_boundary {f : Wave} (a : ℝ)
    (hf : MemLp f 2 (volume : Measure ℝ)) (hx : MemLp (shift X f a) 2 (volume : Measure ℝ)) :
    Integrable (fun x => (x - a) * ‖f x‖ ^ 2) := by
  have hi : Integrable (fun x => conj (f x) * shift X f a x) := hf.star.integrable_mul hx
  apply hi.re.congr
  filter_upwards with x
  change (conj (f x) * shift X f a x).re = _
  simp [shift, X, Complex.mul_re, Complex.mul_im, Complex.sq_norm, Complex.normSq_apply]
  ring

def combination (f : Wave) (a b t : ℝ) : Wave :=
  (t : ℂ) • shift X f a + Complex.I • shift P f b

theorem packet_boundary_deriv {f : Wave} (a b t x : ℝ) (hd : DifferentiableAt ℝ f x) :
    HasDerivAt (fun y => t * ((y - a) * ‖f y‖ ^ 2))
      (‖combination f a b t x‖ ^ 2 -
       (t ^ 2 * ‖shift X f a x‖ ^ 2 + ‖shift P f b x‖ ^ 2 - t * ‖f x‖ ^ 2)) x := by
  convert (((hasDerivAt_id' x).sub_const a).mul hd.hasDerivAt.norm_sq).const_mul t using 1
  simp [combination, shift, X, P, Complex.inner, Complex.mul_re, Complex.mul_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

theorem uncertainty_at {f : Wave} (hd : Differentiable ℝ f) (hn : mass f = 1)
    (hf : MemLp f 2 (volume : Measure ℝ)) (a b : ℝ)
    (hx : MemLp (shift X f a) 2 (volume : Measure ℝ))
    (hp : MemLp (shift P f b) 2 (volume : Measure ℝ)) :
    1 / 4 ≤ mass (shift X f a) * mass (shift P f b) := by
  have hquad (t : ℝ) :
      0 ≤ mass (shift X f a) * (t * t) + (-1) * t + mass (shift P f b) := by
    have hm : MemLp (combination f a b t) 2 (volume : Measure ℝ) :=
      (hx.const_smul (t : ℂ)).add (hp.const_smul Complex.I)
    have hc := square_integrable hm
    have h₁ := (square_integrable hx).const_mul (t ^ 2)
    have h₂ := square_integrable hp
    have h₃ := (square_integrable hf).const_mul t
    have h := integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x => packet_boundary_deriv a b t x (hd x))
      (hc.sub ((h₁.add h₂).sub h₃)) ((packet_boundary a hf hx).const_mul t)
    rw [integral_sub hc ((h₁.add'' h₂).sub' h₃), integral_sub (h₁.add'' h₂) h₃,
      integral_add h₁ h₂, integral_const_mul, integral_const_mul] at h
    have hnz : 0 ≤ mass (combination f a b t) :=
      integral_nonneg fun _ => sq_nonneg _
    unfold mass at hn hnz ⊢
    rw [hn] at h
    linarith
  have h := discrim_le_zero hquad
  unfold discrim at h
  linarith

theorem uncertainty {f : Wave} (hd : Differentiable ℝ f) (hn : mass f = 1)
    (hf : MemLp f 2 (volume : Measure ℝ))
    (hx : MemLp (X f) 2 (volume : Measure ℝ)) (hp : MemLp (P f) 2 (volume : Measure ℝ)) :
    1 / 4 ≤ noise X f * noise P f := by
  have h := uncertainty_at hd hn hf (overlap f (X f)).re (overlap f (P f)).re
    (shift_domain _ hf hx) (shift_domain _ hf hp)
  unfold shift at h
  rw [mean_X_real f, mean_P_real hd hf hp] at h
  exact h

theorem L2_of_mass {f : Wave} (hc : Continuous f) (hn : mass f ≠ 0) :
    MemLp f 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  by_contra hi
  exact hn (integral_undef hi)

theorem vacuum_smooth : Differentiable ℝ vacuum := fun x => (vacuum_deriv x).differentiableAt

theorem squeezed_domain {s : ℝ} (hs : 0 < s) :
    Differentiable ℝ (D s vacuum) ∧ mass (D s vacuum) = 1 ∧
    MemLp (D s vacuum) 2 (volume : Measure ℝ) ∧
    MemLp (X (D s vacuum)) 2 (volume : Measure ℝ) ∧
    MemLp (P (D s vacuum)) 2 (volume : Measure ℝ) := by
  have hd : Differentiable ℝ (D s vacuum) := fun x =>
    (D_deriv (s := s) (x := x) (vacuum_smooth _)).differentiableAt
  have hc : Continuous (X vacuum) :=
    Complex.continuous_ofReal.mul vacuum_smooth.continuous
  have hX : MemLp (D s (X vacuum)) 2 (volume : Measure ℝ) := by
    apply L2_of_mass
    · exact continuous_const.mul (hc.comp (continuous_const.mul continuous_id'))
    · rw [D_mass hs, vacuum_position_mass]
      norm_num
  have hP : MemLp (D s (P vacuum)) 2 (volume : Measure ℝ) := by
    have hp : Continuous (P vacuum) := by
      rw [show P vacuum = fun x => Complex.I * X vacuum x from funext vacuum_momentum]
      exact continuous_const.mul hc
    apply L2_of_mass
    · exact continuous_const.mul (hp.comp (continuous_const.mul continuous_id'))
    · rw [D_mass hs, vacuum_momentum_mass]
      norm_num
  have hn := (D_mass hs vacuum).trans vacuum_norm
  refine ⟨hd, hn, L2_of_mass hd.continuous (by rw [hn]; norm_num), ?_, ?_⟩
  · rw [X_D hs]
    exact hX.const_smul _
  · rw [P_D s vacuum_smooth]
    exact hP.const_smul _

theorem optimal_squeeze {s : ℝ} (hs : 0 < s) {f : Wave}
    (hd : Differentiable ℝ f) (hn : mass f = 1)
    (hx : MemLp (X f) 2 (volume : Measure ℝ)) (hp : MemLp (P f) 2 (volume : Measure ℝ)) :
    noise X (D s vacuum) * noise P (D s vacuum) ≤ noise X f * noise P f := by
  rw [minimum_product hs]
  exact uncertainty hd hn (L2_of_mass hd.continuous (by rw [hn]; norm_num)) hx hp

def energy (f : Wave) : ℝ := (mass (X f) + mass (P f)) / 2

theorem vacuum_energy : energy vacuum = 1 / 2 := by
  rw [energy, vacuum_position_mass, vacuum_momentum_mass]
  norm_num

theorem vacuum_ground {f : Wave} (hd : Differentiable ℝ f) (hn : mass f = 1)
    (hx : MemLp (X f) 2 (volume : Measure ℝ)) (hp : MemLp (P f) 2 (volume : Measure ℝ)) :
    energy vacuum ≤ energy f := by
  have hf := L2_of_mass hd.continuous (show mass f ≠ 0 by rw [hn]; norm_num)
  have hm : 1 / 4 ≤ mass (X f) * mass (P f) := by
    have h := uncertainty_at hd hn hf 0 0 (shift_domain 0 hf hx) (shift_domain 0 hf hp)
    unfold shift at h
    simpa only [Complex.ofReal_zero, zero_mul, sub_zero] using h
  have hnX : 0 ≤ mass (X f) := integral_nonneg fun _ => sq_nonneg _
  have hnP : 0 ≤ mass (P f) := integral_nonneg fun _ => sq_nonneg _
  rw [vacuum_energy, energy]
  by_contra! h
  have hpos : 0 < (1 - (mass (X f) + mass (P f))) * (1 + (mass (X f) + mass (P f))) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [sq_nonneg (mass (X f) - mass (P f))]

theorem mandatory_tradeoff {f : Wave} (hd : Differentiable ℝ f) (hn : mass f = 1)
    (hx : MemLp (X f) 2 (volume : Measure ℝ)) (hp : MemLp (P f) 2 (volume : Measure ℝ)) :
    (noise X f < noise X vacuum → noise P vacuum < noise P f) ∧
    (noise P f < noise P vacuum → noise X vacuum < noise X f) := by
  have hf := L2_of_mass hd.continuous (show mass f ≠ 0 by rw [hn]; norm_num)
  have h := uncertainty hd hn hf hx hp
  have hnX : 0 ≤ noise X f := integral_nonneg fun _ => sq_nonneg _
  have hnP : 0 ≤ noise P f := integral_nonneg fun _ => sq_nonneg _
  rw [vacuum_noise.1, vacuum_noise.2]
  constructor
  · intro hX
    by_contra! hP
    nlinarith [mul_le_mul_of_nonneg_left hP hnX]
  · intro hP
    by_contra! hX
    nlinarith [mul_le_mul_of_nonneg_right hX hnP]

end W35F.Q0106

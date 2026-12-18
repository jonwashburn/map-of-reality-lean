import Mathlib

/- Derive the bound D² + V² ≤ 1 between which-path distinguishability and interference visibility. -/

noncomputable section
namespace W36.Q0097

open scoped InnerProductSpace

section State

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]

def IsState (ω : B →ₗ[ℂ] ℂ) : Prop :=
  ω 1 = 1 ∧ ∀ T, (ω (star T * T)).im = 0 ∧ 0 ≤ (ω (star T * T)).re

theorem IsState.mix {ω₁ ω₂ : B →ₗ[ℂ] ℂ} (h₁ : IsState ω₁) (h₂ : IsState ω₂) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : IsState ((t : ℂ) • ω₁ + ((1 - t : ℝ) : ℂ) • ω₂) := by
  refine ⟨?_, fun T => ⟨?_, ?_⟩⟩
  · simp [h₁.1, h₂.1]
  · simp [(h₁.2 T).1, (h₂.2 T).1]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul]
    exact add_nonneg (mul_nonneg ht0 (h₁.2 T).2) (mul_nonneg (sub_nonneg.mpr ht1) (h₂.2 T).2)

variable [StarModule ℂ B]

theorem IsState.star_apply {ω : B →ₗ[ℂ] ℂ} (h : IsState ω) (T : B) :
    ω (star T) = starRingEnd ℂ (ω T) := by
  have h1 := (h.2 (1 + T)).1
  have h2 := (h.2 (1 + Complex.I • T)).1
  have h3 := (h.2 T).1
  have e1 : star (1 + T) * (1 + T) = 1 + T + star T + star T * T := by
    rw [star_add, star_one]
    noncomm_ring
  have e3 : (Complex.I • star T) * (Complex.I • T) = -(star T * T) := by
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]
  have e2 : star (1 + Complex.I • T) * (1 + Complex.I • T) =
      1 + Complex.I • T - Complex.I • star T + star T * T := by
    rw [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
      ← sub_eq_add_neg]
    simp only [sub_mul, mul_add, one_mul, mul_one, e3]
    abel
  rw [e1, map_add, map_add, map_add, h.1] at h1
  rw [e2, map_add, map_sub, map_add, map_smul, map_smul, h.1] at h2
  simp only [Complex.add_im, Complex.sub_im, Complex.one_im, smul_eq_mul, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, h3, add_zero] at h1 h2
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

theorem IsState.im_eq_zero {ω : B →ₗ[ℂ] ℂ} (h : IsState ω) {T : B} (hT : star T = T) :
    (ω T).im = 0 := by
  have e := congrArg Complex.im (h.star_apply T)
  rw [hT, Complex.conj_im] at e
  linarith

theorem IsState.cauchy_schwarz {ω : B →ₗ[ℂ] ℂ} (h : IsState ω) {T : B} (hT : star T = T) :
    (ω T).re ^ 2 ≤ (ω (T * T)).re := by
  have hp := (h.2 (T - ((ω T).re : ℂ) • (1 : B))).2
  have e : star (T - ((ω T).re : ℂ) • (1 : B)) * (T - ((ω T).re : ℂ) • (1 : B)) =
      T * T - (2 * ((ω T).re : ℂ)) • T + (((ω T).re : ℂ) * ((ω T).re : ℂ)) • (1 : B) := by
    rw [star_sub, star_smul, star_one, hT, Complex.star_def, Complex.conj_ofReal]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have him := h.im_eq_zero hT
  rw [e, map_add, map_sub, map_smul, map_smul, h.1] at hp
  simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.re_ofNat,
    Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, him, mul_one,
    Complex.mul_im, zero_mul, add_zero] at hp
  nlinarith

end State

section Units

variable {A : Type*} [Ring A]

def raise : Matrix (Fin 2) (Fin 2) A := !![0, 1; 0, 0]

def lower : Matrix (Fin 2) (Fin 2) A := !![0, 0; 1, 0]

def diag (X Y : A) : Matrix (Fin 2) (Fin 2) A := !![X, 0; 0, Y]

theorem raise_mul_raise : (raise : Matrix (Fin 2) (Fin 2) A) * raise = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [raise, Matrix.mul_apply, Fin.sum_univ_two]

theorem lower_mul_lower : (lower : Matrix (Fin 2) (Fin 2) A) * lower = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, Matrix.mul_apply, Fin.sum_univ_two]

theorem raise_lower_add : (raise : Matrix (Fin 2) (Fin 2) A) * lower + lower * raise = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [raise, lower]

theorem diag_raise (X : A) : diag X (-X) * raise + raise * diag X (-X) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [raise, diag]

theorem diag_lower (X : A) : diag X (-X) * lower + lower * diag X (-X) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, diag]

theorem diag_mul_diag (X Y Z W : A) : diag X Y * diag Z W = diag (X * Z) (Y * W) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, Matrix.mul_apply, Fin.sum_univ_two]

theorem diag_add (X Y Z W : A) : diag X Y + diag Z W = diag (X + Z) (Y + W) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem diag_sub (X Y Z W : A) : diag X Y - diag Z W = diag (X - Z) (Y - W) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem diag_one : diag (1 : A) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem diag_zero : diag (0 : A) 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem diag_sum {ι : Type*} (T : Finset ι) (f g : ι → A) :
    ∑ k ∈ T, diag (f k) (g k) = diag (∑ k ∈ T, f k) (∑ k ∈ T, g k) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, Matrix.sum_apply]

variable [StarRing A]

theorem star_raise : star (raise : Matrix (Fin 2) (Fin 2) A) = lower := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [raise, lower, Matrix.star_apply]

theorem star_lower : star (lower : Matrix (Fin 2) (Fin 2) A) = raise := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [raise, lower, Matrix.star_apply]

theorem star_diag (X Y : A) : star (diag X Y) = diag (star X) (star Y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, Matrix.star_apply]

end Units

section Phase

theorem phase_aligned (c : ℂ) :
    Complex.exp (((-Complex.arg c : ℝ) : ℂ) * Complex.I) * c = (‖c‖ : ℂ) := by
  have hc := Complex.norm_mul_exp_arg_mul_I c
  calc Complex.exp (((-Complex.arg c : ℝ) : ℂ) * Complex.I) * c
      = Complex.exp (((-Complex.arg c : ℝ) : ℂ) * Complex.I) *
          ((‖c‖ : ℂ) * Complex.exp (Complex.arg c * Complex.I)) := by rw [hc]
    _ = (‖c‖ : ℂ) * (Complex.exp (((-Complex.arg c : ℝ) : ℂ) * Complex.I) *
          Complex.exp (Complex.arg c * Complex.I)) := by ring
    _ = (‖c‖ : ℂ) := by
      rw [← Complex.exp_add]
      simp

theorem phase_opposed (c : ℂ) :
    Complex.exp (((Real.pi - Complex.arg c : ℝ) : ℂ) * Complex.I) * c = -(‖c‖ : ℂ) := by
  have hc := Complex.norm_mul_exp_arg_mul_I c
  have he : ((Real.pi - Complex.arg c : ℝ) : ℂ) * Complex.I + Complex.arg c * Complex.I =
      Real.pi * Complex.I := by
    push_cast
    ring
  calc Complex.exp (((Real.pi - Complex.arg c : ℝ) : ℂ) * Complex.I) * c
      = Complex.exp (((Real.pi - Complex.arg c : ℝ) : ℂ) * Complex.I) *
          ((‖c‖ : ℂ) * Complex.exp (Complex.arg c * Complex.I)) := by rw [hc]
    _ = (‖c‖ : ℂ) * (Complex.exp (((Real.pi - Complex.arg c : ℝ) : ℂ) * Complex.I) *
          Complex.exp (Complex.arg c * Complex.I)) := by ring
    _ = -(‖c‖ : ℂ) := by
      rw [← Complex.exp_add, he, Complex.exp_pi_mul_I]
      ring

theorem sq_combination {B : Type*} [Ring B] [Algebra ℂ B] {M N : B} (hMN : M * N + N * M = 0)
    (hNN : N * N = 1) (k v : ℂ) :
    (k • M + v • N) * (k • M + v • N) = (k * k) • (M * M) + (v * v) • (1 : B) := by
  have hc : (k * v) • (M * N) + (v * k) • (N * M) = 0 := by
    rw [mul_comm v k, ← smul_add, hMN, smul_zero]
  calc (k • M + v • N) * (k • M + v • N)
      = (k * k) • (M * M) + ((k * v) • (M * N) + (v * k) • (N * M)) + (v * v) • (N * N) := by
        simp only [add_mul, mul_add, smul_mul_smul_comm]
        abel
    _ = (k * k) • (M * M) + (v * v) • (1 : B) := by rw [hc, add_zero, hNN]

end Phase

section Swap

variable {A : Type*} [Ring A] [Algebra ℂ A]

abbrev Functional (A : Type*) [Ring A] [Algebra ℂ A] : Type _ := Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ

def swap (z w : ℂ) : Matrix (Fin 2) (Fin 2) A := z • raise + w • lower

theorem swap_mul_swap {z w : ℂ} (h : z * w = 1) :
    (swap z w : Matrix (Fin 2) (Fin 2) A) * swap z w = 1 := by
  unfold swap
  simp only [add_mul, mul_add, smul_mul_smul_comm, raise_mul_raise, lower_mul_lower, smul_zero,
    zero_add, add_zero]
  rw [mul_comm w z, h, one_smul, one_smul, add_comm, raise_lower_add]

theorem diag_swap (X : A) (z w : ℂ) :
    diag X (-X) * swap z w + swap z w * diag X (-X) = 0 := by
  unfold swap
  calc diag X (-X) * (z • raise + w • lower) + (z • raise + w • lower) * diag X (-X)
      = z • (diag X (-X) * raise + raise * diag X (-X)) +
          w • (diag X (-X) * lower + lower * diag X (-X)) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
        abel
    _ = 0 := by rw [diag_raise, diag_lower, smul_zero, smul_zero, add_zero]

variable [StarRing A] [StarModule ℂ A]

theorem star_swap (z : ℂ) :
    star (swap z (starRingEnd ℂ z) : Matrix (Fin 2) (Fin 2) A) = swap z (starRingEnd ℂ z) := by
  unfold swap
  rw [star_add, star_smul, star_smul, star_raise, star_lower, Complex.star_def,
    Complex.conj_conj, add_comm]

def detector (φ : ℝ) : Matrix (Fin 2) (Fin 2) A :=
  (2⁻¹ : ℂ) • (1 + Complex.exp (φ * Complex.I) • raise + Complex.exp (-(φ * Complex.I)) • lower)

def port (ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ) (φ : ℝ) : ℝ := (ω (detector φ)).re

def visibility (ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ) : ℝ :=
  (sSup (Set.range (port ω)) - sInf (Set.range (port ω))) /
    (sSup (Set.range (port ω)) + sInf (Set.range (port ω)))

theorem port_eq {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) (φ : ℝ) :
    port ω φ = 1 / 2 + (Complex.exp (φ * Complex.I) * ω raise).re := by
  have hz : Complex.exp (-(φ * Complex.I)) = starRingEnd ℂ (Complex.exp (φ * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
  unfold port detector
  rw [map_smul, map_add, map_add, map_smul, map_smul, h.1, ← star_raise, h.star_apply, hz,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ← map_mul, h2, Complex.re_ofReal_mul, Complex.add_re,
    Complex.add_re, Complex.conj_re, Complex.one_re]
  ring

theorem port_le {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) (φ : ℝ) :
    port ω φ ≤ 1 / 2 + ‖ω raise‖ := by
  have e := (abs_le.mp (Complex.abs_re_le_norm (Complex.exp (φ * Complex.I) * ω raise))).2
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at e
  rw [port_eq h]
  linarith

theorem port_ge {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) (φ : ℝ) :
    1 / 2 - ‖ω raise‖ ≤ port ω φ := by
  have e := (abs_le.mp (Complex.abs_re_le_norm (Complex.exp (φ * Complex.I) * ω raise))).1
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at e
  rw [port_eq h]
  linarith

theorem port_max {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) :
    port ω (-Complex.arg (ω raise)) = 1 / 2 + ‖ω raise‖ := by
  rw [port_eq h, phase_aligned, Complex.ofReal_re]

theorem port_min {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) :
    port ω (Real.pi - Complex.arg (ω raise)) = 1 / 2 - ‖ω raise‖ := by
  rw [port_eq h, phase_opposed, Complex.neg_re, Complex.ofReal_re]
  ring

theorem sSup_port {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) :
    sSup (Set.range (port ω)) = 1 / 2 + ‖ω raise‖ :=
  IsGreatest.csSup_eq ⟨⟨_, port_max h⟩, by
    rintro _ ⟨φ, rfl⟩
    exact port_le h φ⟩

theorem sInf_port {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) :
    sInf (Set.range (port ω)) = 1 / 2 - ‖ω raise‖ :=
  IsLeast.csInf_eq ⟨⟨_, port_min h⟩, by
    rintro _ ⟨φ, rfl⟩
    exact port_ge h φ⟩

theorem visibility_eq {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) :
    visibility ω = 2 * ‖ω raise‖ := by
  unfold visibility
  rw [sSup_port h, sInf_port h]
  ring

end Swap

section Order

variable {A : Type*} [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A]

theorem one_nonneg : (0 : A) ≤ 1 := by
  have h := star_mul_self_nonneg (1 : A)
  rwa [star_one, one_mul] at h

theorem effect_mul_nonneg {E : A} (h0 : 0 ≤ E) (h1 : E ≤ 1) : 0 ≤ E * (1 - E) := by
  have hs : star E = E := (IsSelfAdjoint.of_nonneg h0).star_eq
  have a := star_left_conjugate_nonneg (sub_nonneg.mpr h1) E
  have b := star_left_conjugate_nonneg h0 (1 - E)
  have e : E * (1 - E) = star E * (1 - E) * E + star (1 - E) * E * (1 - E) := by
    rw [star_sub, star_one, hs]
    noncomm_ring
  rw [e]
  exact add_nonneg a b

theorem measurement_effect {ι : Type*} [Fintype ι] {F : ι → A} (hF : ∀ k, 0 ≤ F k)
    (hsum : ∑ k, F k = 1) (S : Finset ι) : 0 ≤ ∑ k ∈ S, F k ∧ ∑ k ∈ S, F k ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun k _ => hF k, ?_⟩
  rw [← hsum]
  exact Finset.sum_le_univ_sum_of_nonneg hF

variable [Algebra ℂ A]

theorem IsState.diag_nonneg {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) {G : A}
    (hG : 0 ≤ G) : 0 ≤ (ω (diag G G)).re := by
  rw [StarOrderedRing.nonneg_iff] at hG
  induction hG using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    have e : diag (star s * s) (star s * s) = star (diag s s) * diag s s := by
      rw [star_diag, diag_mul_diag]
    rw [e]
    exact (h.2 _).2
  | zero => simp [diag_zero]
  | add x y _ _ hx hy =>
    rw [← diag_add, map_add, Complex.add_re]
    exact add_nonneg hx hy

end Order

section Duality

variable {A : Type*} [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A] [Algebra ℂ A]
  [StarModule ℂ A]

def likelihood (ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ) (E : A) : ℝ := (ω (diag E (1 - E))).re

def knowledge (ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ) (E : A) : ℝ := 2 * likelihood ω E - 1

def distinguishability (ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ) : ℝ :=
  sSup {k | ∃ E : A, 0 ≤ E ∧ E ≤ 1 ∧ knowledge ω E = k}

omit [PartialOrder A] [StarOrderedRing A] [StarModule ℂ A] in
theorem pathSign_apply {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) (E : A) :
    (ω (diag (E - (1 - E)) (-(E - (1 - E))))).re = knowledge ω E := by
  have hsum : diag E (1 - E) + diag (1 - E) E = (1 : Matrix (Fin 2) (Fin 2) A) := by
    rw [diag_add, add_sub_cancel, sub_add_cancel, diag_one]
  have e := congrArg (fun T => (ω T).re) hsum
  simp only [map_add, Complex.add_re, h.1, Complex.one_re] at e
  have hM : diag (E - (1 - E)) (-(E - (1 - E))) = diag E (1 - E) - diag (1 - E) E := by
    rw [diag_sub, neg_sub]
  rw [hM, map_sub, Complex.sub_re]
  unfold knowledge likelihood
  linarith

omit [StarModule ℂ A] in
theorem pathSign_sq_le {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) {E : A}
    (h0 : 0 ≤ E) (h1 : E ≤ 1) :
    (ω (diag ((E - (1 - E)) * (E - (1 - E))) ((E - (1 - E)) * (E - (1 - E))))).re ≤ 1 := by
  have hg := effect_mul_nonneg h0 h1
  have eG : 1 - (E - (1 - E)) * (E - (1 - E)) =
      E * (1 - E) + E * (1 - E) + (E * (1 - E) + E * (1 - E)) := by
    noncomm_ring
  have hG := h.diag_nonneg (add_nonneg (add_nonneg hg hg) (add_nonneg hg hg))
  rw [← eG] at hG
  have hsum : diag ((E - (1 - E)) * (E - (1 - E))) ((E - (1 - E)) * (E - (1 - E))) +
      diag (1 - (E - (1 - E)) * (E - (1 - E))) (1 - (E - (1 - E)) * (E - (1 - E))) =
      (1 : Matrix (Fin 2) (Fin 2) A) := by
    rw [diag_add, add_sub_cancel, diag_one]
  have e := congrArg (fun T => (ω T).re) hsum
  simp only [map_add, Complex.add_re, h.1, Complex.one_re] at e
  linarith

theorem knowledge_sq_add_visibility_sq_le {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω)
    {E : A} (h0 : 0 ≤ E) (h1 : E ≤ 1) : knowledge ω E ^ 2 + visibility ω ^ 2 ≤ 1 := by
  have hs : star E = E := (IsSelfAdjoint.of_nonneg h0).star_eq
  have hMstar : star (diag (E - (1 - E)) (-(E - (1 - E)))) =
      diag (E - (1 - E)) (-(E - (1 - E))) := by
    rw [star_diag, star_neg, star_sub, star_sub, star_one, hs]
  have hzz : Complex.exp (((-Complex.arg (ω raise) : ℝ) : ℂ) * Complex.I) *
      starRingEnd ℂ (Complex.exp (((-Complex.arg (ω raise) : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hV : (ω (swap (Complex.exp (((-Complex.arg (ω raise) : ℝ) : ℂ) * Complex.I))
      (starRingEnd ℂ (Complex.exp (((-Complex.arg (ω raise) : ℝ) : ℂ) * Complex.I))))).re =
      visibility ω := by
    unfold swap
    rw [map_add, map_smul, map_smul, ← star_raise, h.star_apply, smul_eq_mul, smul_eq_mul,
      ← map_mul, phase_aligned, visibility_eq h, Complex.add_re, Complex.conj_re,
      Complex.ofReal_re]
    ring
  have hT : star ((knowledge ω E : ℂ) • diag (E - (1 - E)) (-(E - (1 - E))) +
      (visibility ω : ℂ) • swap (Complex.exp (((-Complex.arg (ω raise) : ℝ) : ℂ) * Complex.I))
        (starRingEnd ℂ (Complex.exp (((-Complex.arg (ω raise) : ℝ) : ℂ) * Complex.I)))) =
      (knowledge ω E : ℂ) • diag (E - (1 - E)) (-(E - (1 - E))) +
      (visibility ω : ℂ) • swap (Complex.exp (((-Complex.arg (ω raise) : ℝ) : ℂ) * Complex.I))
        (starRingEnd ℂ (Complex.exp (((-Complex.arg (ω raise) : ℝ) : ℂ) * Complex.I))) := by
    rw [star_add, star_smul, star_smul, hMstar, star_swap, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal]
  have cs := h.cauchy_schwarz hT
  have hq := pathSign_sq_le h h0 h1
  rw [sq_combination (diag_swap _ _ _) (swap_mul_swap hzz), diag_mul_diag, neg_mul_neg] at cs
  simp only [map_add, map_smul, smul_eq_mul, h.1, Complex.add_re, Complex.re_ofReal_mul,
    ← Complex.ofReal_mul, mul_one, Complex.ofReal_re, pathSign_apply h, hV] at cs
  nlinarith [mul_le_mul_of_nonneg_left hq (mul_self_nonneg (knowledge ω E)),
    sq_nonneg (knowledge ω E), sq_nonneg (visibility ω)]

omit [PartialOrder A] [StarOrderedRing A] [StarModule ℂ A] in
theorem knowledge_antisymm {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) :
    knowledge ω (1 : A) + knowledge ω (0 : A) = 0 := by
  have hsum : diag (1 : A) (1 - 1) + diag (0 : A) (1 - 0) = (1 : Matrix (Fin 2) (Fin 2) A) := by
    rw [diag_add, add_zero, sub_self, sub_zero, zero_add, diag_one]
  have e := congrArg (fun T => (ω T).re) hsum
  simp only [map_add, Complex.add_re, h.1, Complex.one_re] at e
  unfold knowledge likelihood
  linarith

theorem duality {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) :
    distinguishability ω ^ 2 + visibility ω ^ 2 ≤ 1 := by
  have hub : ∀ k ∈ {k | ∃ E : A, 0 ≤ E ∧ E ≤ 1 ∧ knowledge ω E = k},
      k ≤ Real.sqrt (1 - visibility ω ^ 2) := by
    rintro k ⟨E, h0, h1, rfl⟩
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    linarith [knowledge_sq_add_visibility_sq_le h h0 h1]
  have hle : distinguishability ω ≤ Real.sqrt (1 - visibility ω ^ 2) :=
    csSup_le ⟨_, 1, one_nonneg, le_rfl, rfl⟩ hub
  have hge : 0 ≤ distinguishability ω := by
    have m1 : knowledge ω (1 : A) ≤ distinguishability ω :=
      le_csSup ⟨_, hub⟩ ⟨1, one_nonneg, le_rfl, rfl⟩
    have m0 : knowledge ω (0 : A) ≤ distinguishability ω :=
      le_csSup ⟨_, hub⟩ ⟨0, le_rfl, one_nonneg, rfl⟩
    linarith [knowledge_antisymm h]
  have hV1 : 0 ≤ 1 - visibility ω ^ 2 := by
    have e := knowledge_sq_add_visibility_sq_le h (one_nonneg (A := A)) le_rfl
    nlinarith [sq_nonneg (knowledge ω (1 : A))]
  have hsq := Real.sq_sqrt hV1
  nlinarith [mul_le_mul hle hle hge (Real.sqrt_nonneg (1 - visibility ω ^ 2))]

omit [StarRing A] [PartialOrder A] [StarOrderedRing A] [StarModule ℂ A] in
theorem strategy_likelihood (ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {F : ι → A} (hsum : ∑ k, F k = 1) (S : Finset ι) :
    (∑ k, ω (if k ∈ S then diag (F k) 0 else diag 0 (F k))).re =
      likelihood ω (∑ k ∈ S, F k) := by
  have h1 : (1 : A) - ∑ k ∈ S, F k = ∑ k ∈ Finset.univ.filter (fun k => k ∉ S), F k := by
    rw [← hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k ∈ S) F]
    simp
  have e : ∑ k, (if k ∈ S then diag (F k) 0 else diag 0 (F k)) =
      diag (∑ k ∈ S, F k) (1 - ∑ k ∈ S, F k) := by
    rw [Finset.sum_ite, diag_sum, diag_sum, h1, diag_add]
    simp
  unfold likelihood
  rw [← map_sum, e]

theorem predictability_le {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) :
    |knowledge ω (1 : A)| ≤ distinguishability ω := by
  have hub : BddAbove {k | ∃ E : A, 0 ≤ E ∧ E ≤ 1 ∧ knowledge ω E = k} := by
    refine ⟨1, ?_⟩
    rintro k ⟨E, h0, h1, rfl⟩
    have e := knowledge_sq_add_visibility_sq_le h h0 h1
    nlinarith [sq_nonneg (visibility ω), sq_nonneg (knowledge ω E - 1)]
  have m1 : knowledge ω (1 : A) ≤ distinguishability ω :=
    le_csSup hub ⟨1, one_nonneg, le_rfl, rfl⟩
  have m0 : knowledge ω (0 : A) ≤ distinguishability ω :=
    le_csSup hub ⟨0, le_rfl, one_nonneg, rfl⟩
  rw [abs_le]
  constructor <;> linarith [knowledge_antisymm h]

theorem visibility_le_one {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) :
    visibility ω ≤ 1 := by
  have e := knowledge_sq_add_visibility_sq_le h (one_nonneg (A := A)) le_rfl
  nlinarith [sq_nonneg (knowledge ω (1 : A)), sq_nonneg (visibility ω - 1)]

theorem port_mem {ω : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ} (h : IsState ω) (φ : ℝ) :
    0 ≤ port ω φ ∧ port ω φ ≤ 1 := by
  have hv := visibility_le_one h
  rw [visibility_eq h] at hv
  constructor
  · linarith [port_ge h φ]
  · linarith [port_le h φ]

end Duality

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def vectorState (a b : H) : Functional (H →L[ℂ] H) where
  toFun T := ⟪a, T 0 0 a⟫_ℂ + ⟪a, T 0 1 b⟫_ℂ + ⟪b, T 1 0 a⟫_ℂ + ⟪b, T 1 1 b⟫_ℂ
  map_add' S T := by
    simp only [Matrix.add_apply, ContinuousLinearMap.add_apply, inner_add_right]
    ring
  map_smul' c T := by
    simp only [Matrix.smul_apply, ContinuousLinearMap.smul_apply, inner_smul_right,
      RingHom.id_apply, smul_eq_mul]
    ring

theorem vectorState_isState {a b : H} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    IsState (vectorState a b) := by
  have ra : ∀ x : H, (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := fun x => inner_self_eq_norm_sq (𝕜 := ℂ) x
  have ia : ∀ x : H, (⟪x, x⟫_ℂ).im = 0 := fun x => inner_self_im (𝕜 := ℂ) x
  refine ⟨?_, fun T => ?_⟩
  · have e : vectorState a b 1 = ⟪a, a⟫_ℂ + ⟪b, b⟫_ℂ := by
      simp [vectorState]
    rw [e]
    apply Complex.ext
    · rw [Complex.add_re, ra, ra, h, Complex.one_re]
    · rw [Complex.add_im, ia, ia, add_zero, Complex.one_im]
  · have e : vectorState a b (star T * T) =
        ⟪T 0 0 a + T 0 1 b, T 0 0 a + T 0 1 b⟫_ℂ + ⟪T 1 0 a + T 1 1 b, T 1 0 a + T 1 1 b⟫_ℂ := by
      simp only [vectorState, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.star_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_add_left, inner_add_right]
      ring
    rw [e, Complex.add_im, Complex.add_re, ia, ia, ra, ra]
    exact ⟨add_zero 0, by positivity⟩

theorem visibility_vectorState {a b : H} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    visibility (vectorState a b) = 2 * ‖⟪a, b⟫_ℂ‖ := by
  have e : vectorState a b raise = ⟪a, b⟫_ℂ := by
    simp [vectorState, raise]
  rw [visibility_eq (A := H →L[ℂ] H) (vectorState_isState h), e]

theorem duality_vector {a b : H} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    distinguishability (vectorState a b) ^ 2 + (2 * ‖⟪a, b⟫_ℂ‖) ^ 2 ≤ 1 := by
  rw [← visibility_vectorState h]
  exact duality (A := H →L[ℂ] H) (vectorState_isState h)

omit [CompleteSpace H] in
theorem vectorState_diag_one (a b : H) :
    vectorState a b (diag (1 : H →L[ℂ] H) (1 - 1)) = ⟪a, a⟫_ℂ := by
  simp [vectorState, diag]

theorem duality_sharp {e : H} (he : ‖e‖ = 1) (t : ℝ) :
    distinguishability (vectorState ((Real.cos t : ℂ) • e) ((Real.sin t : ℂ) • e)) ^ 2 +
      visibility (vectorState ((Real.cos t : ℂ) • e) ((Real.sin t : ℂ) • e)) ^ 2 = 1 := by
  have hn : ‖(Real.cos t : ℂ) • e‖ ^ 2 + ‖(Real.sin t : ℂ) • e‖ ^ 2 = 1 := by
    rw [norm_smul, norm_smul, he, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  have hs := vectorState_isState hn
  have hk : knowledge (vectorState ((Real.cos t : ℂ) • e) ((Real.sin t : ℂ) • e))
      (1 : H →L[ℂ] H) = 2 * Real.cos t ^ 2 - 1 := by
    have ra : (⟪(Real.cos t : ℂ) • e, (Real.cos t : ℂ) • e⟫_ℂ).re =
        ‖(Real.cos t : ℂ) • e‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    unfold knowledge likelihood
    rw [vectorState_diag_one, ra, norm_smul, he, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have hv : visibility (vectorState ((Real.cos t : ℂ) • e) ((Real.sin t : ℂ) • e)) =
      2 * (|Real.cos t| * |Real.sin t|) := by
    rw [visibility_vectorState hn, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
      Complex.conj_ofReal, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, inner_self_eq_norm_sq_to_K, he]
    simp
  have hp := predictability_le (A := H →L[ℂ] H) hs
  rw [hk] at hp
  have hd := duality (A := H →L[ℂ] H) hs
  have h2 : (2 * Real.cos t ^ 2 - 1) ^ 2 ≤
      distinguishability (vectorState ((Real.cos t : ℂ) • e) ((Real.sin t : ℂ) • e)) ^ 2 := by
    rw [← sq_abs (2 * Real.cos t ^ 2 - 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [hv] at hd ⊢
  have hcs := Real.cos_sq_add_sin_sq t
  have hmul : (2 * (|Real.cos t| * |Real.sin t|)) ^ 2 = 4 * Real.cos t ^ 2 * Real.sin t ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  rw [hmul] at hd ⊢
  nlinarith

theorem exists_state :
    ∃ ω : Functional (ℂ →L[ℂ] ℂ), IsState ω :=
  ⟨vectorState 1 0, vectorState_isState (by norm_num)⟩

end Hilbert

end W36.Q0097

import Mathlib

noncomputable section
open scoped RealInnerProductSpace
namespace W35U_S0049
set_option maxHeartbeats 1000000

def gamma (b : ℝ) := (Real.sqrt (1 - b ^ 2))⁻¹

theorem gamma_law {b : ℝ} (hb : |b| < 1) :
    0 < gamma b ∧ (gamma b) ^ 2 * (1 - b ^ 2) = 1 := by
  have h : 0 < 1 - b ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
  unfold gamma
  rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  exact ⟨by positivity, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mink (p q : ℝ × E) : ℝ := p.1 * q.1 - ⟪p.2, q.2⟫

def observer (e : E) (b : ℝ) : ℝ × E := (gamma b, (gamma b * b) • e)

def rod (e : E) (b : ℝ) (y : E) : ℝ × E :=
  (gamma b * b * ⟪e, y⟫, y + ((gamma b - 1) * ⟪e, y⟫) • e)

theorem unit {e : E} (he : ‖e‖ = 1) : ⟪e, e⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, he, one_pow]

theorem frame {e : E} (he : ‖e‖ = 1) {b : ℝ} (hb : |b| < 1) :
    mink (observer e b) (observer e b) = 1 ∧
    (∀ y, mink (observer e b) (rod e b y) = 0) ∧
    (∀ y z, mink (rod e b y) (rod e b z) = -⟪y, z⟫) := by
  have hg := (gamma_law hb).2
  refine ⟨?_, ?_, ?_⟩
  · simp only [mink, observer, real_inner_smul_left, real_inner_smul_right, unit he]
    linarith
  · intro y
    simp only [mink, observer, rod, real_inner_smul_left, inner_add_right,
      real_inner_smul_right, unit he]
    ring
  · intro y z
    simp only [mink, rod, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, unit he, real_inner_comm e y]
    linear_combination -⟪e, y⟫ * ⟪e, z⟫ * hg

def photon (w : ℝ) (n : E) : ℝ × E := (w, (-w) • n)

theorem null_iff (p : ℝ × E) (hp : 0 < p.1) :
    mink p p = 0 ↔ ∃ n : E, ‖n‖ = 1 ∧ p = photon p.1 n := by
  constructor
  · intro h
    unfold mink at h
    rw [real_inner_self_eq_norm_sq] at h
    have hn : ‖p.2‖ = p.1 := by nlinarith [norm_nonneg p.2]
    refine ⟨(-p.1)⁻¹ • p.2, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_neg, abs_of_pos hp, hn,
        inv_mul_cancel₀ hp.ne']
    · unfold photon
      rw [smul_inv_smul₀ (neg_ne_zero.mpr hp.ne')]
  · rintro ⟨n, hn, h⟩
    have hx : p.2 = -p.1 • n := congrArg Prod.snd h
    rw [mink, hx, real_inner_smul_left, real_inner_smul_right, unit hn]
    ring

theorem velocity (v n : E) (hn : ‖n‖ = 1) (hv : ‖v‖ < 1) :
    ∃ e : E, ‖e‖ = 1 ∧ |‖v‖| < 1 ∧ v = ‖v‖ • e := by
  by_cases h : v = 0
  · subst v
    exact ⟨n, hn, by simp, by simp⟩
  · refine ⟨‖v‖⁻¹ • v, ?_, by rwa [abs_of_nonneg (norm_nonneg v)], ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
    · rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

def across (e n : E) : E := n - ⟪e, n⟫ • e

def factor (e : E) (b : ℝ) (n : E) : ℝ := gamma b * (1 + b * ⟪e, n⟫)

def sky (e : E) (b : ℝ) (n : E) : E :=
  ((⟪e, n⟫ + b) / (1 + b * ⟪e, n⟫)) • e + (factor e b n)⁻¹ • across e n

theorem positive {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) {b : ℝ} (hb : |b| < 1) :
    0 < 1 + b * ⟪e, n⟫ ∧ 0 < factor e b n := by
  have h : |⟪e, n⟫| ≤ 1 := by simpa [he, hn] using abs_real_inner_le_norm e n
  have k : |b * ⟪e, n⟫| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) h) hb
  have z : 0 < 1 + b * ⟪e, n⟫ := by linarith [(abs_lt.mp k).1]
  exact ⟨z, mul_pos (gamma_law hb).1 z⟩

theorem axial {e : E} (he : ‖e‖ = 1) (b : ℝ) (n : E) :
    ⟪e, sky e b n⟫ = (⟪e, n⟫ + b) / (1 + b * ⟪e, n⟫) := by
  simp only [sky, across, inner_add_right, inner_sub_right, real_inner_smul_right, unit he]
  ring

theorem transverse {e : E} (he : ‖e‖ = 1) (b : ℝ) (n : E) :
    across e (sky e b n) = (factor e b n)⁻¹ • across e n := by
  unfold across
  rw [axial he]
  unfold sky across
  abel

theorem sphere {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) {b : ℝ} (hb : |b| < 1) :
    ‖sky e b n‖ = 1 := by
  have hd := (positive he hn hb).1
  have hg := (gamma_law hb).1
  have h : ⟪sky e b n, sky e b n⟫ = 1 := by
    simp only [sky, factor, across, inner_add_right, inner_add_left, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, unit he, unit hn,
      real_inner_comm e n]
    have hf := (positive he hn hb).2
    unfold factor at hf
    generalize ⟪e, n⟫ = a at *
    field_simp [hd.ne', hf.ne']
    rw [div_eq_iff (pow_ne_zero 2 (show 1 + a * b ≠ 0 by linarith))]
    linear_combination (a ^ 2 - 1) * (gamma_law hb).2
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (sky e b n)]

theorem energy (e n : E) (b w : ℝ) :
    mink (photon w n) (observer e b) = w * factor e b n := by
  simp only [mink, photon, observer, factor, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm e n]
  ring

theorem head {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    {b w : ℝ} (hb : |b| < 1) (hw : 0 < w) :
    0 < mink (photon w n) (observer e b) ∧ ‖sky e b n‖ = 1 ∧
    (∀ y, ⟪y, sky e b n⟫ =
      mink (photon w n) (rod e b y) / mink (photon w n) (observer e b)) ∧
    ⟪e, sky e b n⟫ = (⟪e, n⟫ + b) / (1 + b * ⟪e, n⟫) ∧
    across e (sky e b n) = (gamma b * (1 + b * ⟪e, n⟫))⁻¹ • across e n := by
  rw [energy]
  refine ⟨mul_pos hw (positive he hn hb).2, sphere he hn hb, ?_, axial he b n,
    transverse he b n⟩
  intro y
  have hd := (positive he hn hb).1
  have hg := (gamma_law hb).1
  simp only [sky, across, factor, mink, photon, rod, inner_add_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm e y, real_inner_comm e n,
    real_inner_comm n y]
  field_simp
  ring

theorem decompose (e u v : E) (ha : ⟪e, u⟫ = ⟪e, v⟫)
    (ht : across e u = across e v) : u = v := by
  unfold across at ht
  rw [ha] at ht
  exact sub_left_inj.mp ht

theorem inverse {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) {b : ℝ} (hb : |b| < 1) :
    sky e (-b) (sky e b n) = n := by
  have hd := (positive he hn hb).1
  have hz := (positive he (sphere he hn hb) (b := -b) (by rwa [abs_neg])).1
  rw [axial he] at hz
  apply decompose e
  · rw [axial he, axial he, div_eq_iff hz.ne']
    linarith [div_mul_cancel₀ (⟪e, n⟫ + b) hd.ne']
  · rw [transverse he, transverse he, smul_smul]
    have h : factor e (-b) (sky e b n) * factor e b n = 1 := by
      unfold factor
      rw [axial he, show gamma (-b) = gamma b by simp [gamma]]
      field_simp
      linear_combination (gamma_law hb).2
    rw [← mul_inv, h, inv_one, one_smul]

theorem unique (x y : E) (h : ∀ z, ⟪z, x⟫ = ⟪z, y⟫) : x = y := by
  have hu := sub_eq_zero.mpr (h (x - y))
  rw [← inner_sub_right, real_inner_self_eq_norm_sq] at hu
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

end W35U_S0049

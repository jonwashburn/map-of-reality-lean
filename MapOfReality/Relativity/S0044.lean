import Mathlib

noncomputable section
namespace W35V_S0044
open Real

def J (r : ℝ) : ℝ := (r + r⁻¹) / 2 - 1

def gamma (b : ℝ) : ℝ := 1 / √(1 - b ^ 2)

theorem residual {r : ℝ} (hr : 0 < r) : J r = (r - 1)^2 / (2 * r) := by
  unfold J
  field_simp
  ring

theorem cost (η : ℝ) : J (exp η) = cosh η - 1 := by
  rw [J, cosh_eq, exp_neg]

theorem factor (η : ℝ) : gamma (tanh η) = cosh η := by
  have h := cosh_pos η
  have he : 1 - tanh η ^ 2 = (1 / cosh η) ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    nlinarith [cosh_sq_sub_sinh_sq η]
  rw [gamma, he, sqrt_sq (by positivity), one_div_one_div]

theorem allRatios {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, exp η = r ∧ |tanh η| < 1 ∧ J r = gamma (tanh η) - 1 := by
  refine ⟨log r, exp_log hr, abs_tanh_lt_one _, ?_⟩
  rw [factor, ← cost, exp_log hr]

theorem allBoosts {a b : ℝ} (ha : 0 < a) (h : a ^ 2 - b ^ 2 = 1) :
    ∃ η : ℝ, a = cosh η ∧ b = sinh η := by
  have hp : 0 < a + b := by nlinarith
  have hi : (a + b)⁻¹ = a - b := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith
  refine ⟨log (a + b), ?_, ?_⟩
  · rw [cosh_eq, exp_neg, exp_log hp, hi]
    ring
  · rw [sinh_eq, exp_neg, exp_log hp, hi]
    ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def dot (t : ℝ) (x : V) (s : ℝ) (y : V) : ℝ :=
  t * s - inner ℝ x y

theorem unitAxis (η : ℝ) {n : V} (hn : ‖n‖ = 1) :
    dot (cosh η) (sinh η • n) (cosh η) (sinh η • n) = 1 := by
  rw [dot, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  nlinarith [cosh_sq_sub_sinh_sq η]

theorem nullRay (k : ℝ) {n : V} (hn : ‖n‖ = 1) : dot k (k • n) k (k • n) = 0 := by
  rw [dot, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

theorem doppler (η : ℝ) {k : ℝ} (hk : 0 < k) {n : V} (hn : ‖n‖ = 1) :
    dot k (k • n) 1 0 / dot k (k • n) (cosh η) (sinh η • n) = exp η := by
  simp only [dot, inner_zero_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_zero]
  rw [mul_comm (sinh η) k, ← mul_sub, cosh_sub_sinh, exp_neg]
  have := exp_pos η
  field_simp

theorem energy (η : ℝ) {e : ℝ} (he : 0 < e) {n : V} (hn : ‖n‖ = 1) :
    let x := e • (sinh η • n)
    let E := dot (e * cosh η) x 1 0
    let R := dot (e * cosh η) x (cosh η) (sinh η • n)
    R = e ∧ (E - R) / R = cosh η - 1 := by
  dsimp only
  have hr : dot (e * cosh η) (e • (sinh η • n)) (cosh η) (sinh η • n) = e := by
    rw [dot, real_inner_smul_left, mul_assoc, ← mul_sub, ← dot, unitAxis η hn, mul_one]
  rw [hr]
  simp only [dot, mul_one, inner_zero_right, sub_zero, true_and]
  field_simp

theorem head (η : ℝ) {k e : ℝ} (hk : 0 < k) (he : 0 < e) {n : V} (hn : ‖n‖ = 1) :
    let r := dot k (k • n) 1 0 / dot k (k • n) (cosh η) (sinh η • n)
    let p := e • (sinh η • n)
    let E := dot (e * cosh η) p 1 0
    let R := dot (e * cosh η) p (cosh η) (sinh η • n)
    r = exp η ∧ J r = cosh η - 1 ∧ J r = gamma (tanh η) - 1 ∧
      J r = (E - R) / R := by
  dsimp only
  rw [doppler η hk hn, cost, factor, (energy η he hn).2]
  exact ⟨rfl, rfl, rfl, rfl⟩

end W35V_S0044

import Mathlib

/- Derive two-path interference, in which intensities come from summed amplitudes rather than summed probabilities. -/

noncomputable section
namespace W35J.Q0025

open Complex
open scoped ComplexConjugate

section Paths

variable {E F : Type*} [AddCommGroup E] [Module ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem path_sum (D : E × E →ₗ[ℂ] F) (a b : E) :
    D (a, b) = D (a, 0) + D (0, b) := by
  rw [← map_add]
  simp

theorem two_path (D : E × E →ₗ[ℂ] F) (a b : E) :
    ‖D (a, b)‖ ^ 2 = ‖D (a, 0)‖ ^ 2 + ‖D (0, b)‖ ^ 2 +
      2 * (inner ℂ (D (a, 0)) (D (0, b))).re := by
  rw [path_sum D a b, norm_add_sq (𝕜 := ℂ)]
  change _ + 2 * (inner ℂ _ _).re + _ = _
  ring

theorem no_cross_term_iff (D : E × E →ₗ[ℂ] F) (a b : E) :
    ‖D (a, b)‖ ^ 2 = ‖D (a, 0)‖ ^ 2 + ‖D (0, b)‖ ^ 2 ↔
      (inner ℂ (D (a, 0)) (D (0, b))).re = 0 := by
  rw [two_path]
  constructor <;> intro h <;> linarith

theorem marked (D : E × E →ₗ[ℂ] F) (a b : E)
    (h : inner ℂ (D (a, 0)) (D (0, b)) = 0) (θ : ℝ) :
    ‖D (a, exp (θ * I) • b)‖ ^ 2 = ‖D (a, 0)‖ ^ 2 + ‖D (0, b)‖ ^ 2 := by
  have e : D (0, exp (θ * I) • b) = exp (θ * I) • D (0, b) := by
    rw [← map_smul]
    simp
  rw [two_path, e, inner_smul_right, h, norm_smul, norm_exp_ofReal_mul_I]
  simp

end Paths

def k : ℂ := ↑(Real.sqrt (1 / 2))

theorem k_sq : k * k = 1 / 2 := by
  unfold k
  rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem k_power : normSq k = 1 / 2 := by
  rw [k, normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

def split : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ where
  toFun p := (k * (p.1 + p.2), k * (p.1 - p.2))
  map_add' p q := by ext <;> simp [mul_add, mul_sub] <;> ring
  map_smul' t p := by
    apply Prod.ext <;> simp [mul_add, mul_sub] <;> ring

theorem reversible (p : ℂ × ℂ) : split (split p) = p := by
  change (k * (k * (p.1 + p.2) + k * (p.1 - p.2)),
    k * (k * (p.1 + p.2) - k * (p.1 - p.2))) = p
  apply Prod.ext <;> dsimp <;> ring_nf <;> rw [sq, k_sq] <;> ring

theorem ports (a b : ℂ) :
    normSq (split (a, b)).1 = (normSq a + normSq b) / 2 + (a * conj b).re ∧
    normSq (split (a, b)).2 = (normSq a + normSq b) / 2 - (a * conj b).re := by
  change normSq (k * (a + b)) = _ ∧ normSq (k * (a - b)) = _
  rw [normSq_mul, normSq_mul, k_power, normSq_add, normSq_sub]
  constructor <;> ring

theorem lossless (p : ℂ × ℂ) :
    normSq (split p).1 + normSq (split p).2 = normSq p.1 + normSq p.2 := by
  obtain ⟨a, b⟩ := p
  rw [(ports a b).1, (ports a b).2]
  ring

def Conserves (f : ℝ → ℝ) : Prop :=
  ∀ p : ℂ × ℂ, f (normSq (split p).1) + f (normSq (split p).2) =
    f (normSq p.1) + f (normSq p.2)

theorem forced_add (f : ℝ → ℝ) (h0 : f 0 = 0) (hc : Conserves f)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : f (x + y) = f x + f y := by
  have h (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      f ((u + v) / 2) + f ((u + v) / 2) = f u + f v := by
    let a : ℂ := ↑(Real.sqrt u)
    let b : ℂ := ↑(Real.sqrt v) * I
    have ha : normSq a = u := by
      unfold a
      rw [normSq_ofReal, Real.mul_self_sqrt hu]
    have hb : normSq b = v := by
      unfold b
      rw [normSq_mul, normSq_ofReal, Real.mul_self_sqrt hv, normSq_I, mul_one]
    have hor : (a * conj b).re = 0 := by simp [a, b]
    have he := hc (a, b)
    rw [(ports a b).1, (ports a b).2, hor, add_zero, sub_zero] at he
    simpa only [ha, hb] using he
  have hs := h (x + y) 0 (add_nonneg hx hy) le_rfl
  rw [add_zero, h0, add_zero] at hs
  exact hs.symm.trans (h x y hx hy)

theorem calibrated (f : ℝ → ℝ) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hn : ∀ x, 0 ≤ x → 0 ≤ f x) (hc : Conserves f)
    (x : ℝ) (hx : 0 ≤ x) : f x = x := by
  have add := forced_add f h0 hc
  have mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : f a ≤ f b := by
    have H := add a (b-a) ha (sub_nonneg.mpr hab)
    rw [add_sub_cancel] at H
    linarith [hn (b-a) (sub_nonneg.mpr hab)]
  have mul (n : ℕ) (y : ℝ) (hy : 0 ≤ y) : f (n * y) = n * f y := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add _ _ (by positivity) hy, ih]
      ring
  have natural (n : ℕ) : f n = n := by simpa [h1] using mul n 1 zero_le_one
  have squeeze (n : ℕ) : |(f x - x) * n| ≤ 1 := by
    let m := ⌊(n : ℝ) * x⌋₊
    have lo : (m : ℝ) ≤ n * x := Nat.floor_le (by positivity)
    have hi : (n : ℝ) * x ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have l := mono m (n * x) (by positivity) lo
    have u := mono (n * x) (↑(m+1 : ℕ)) (by positivity) (by simpa using hi)
    rw [natural, mul n x hx] at l
    rw [natural, Nat.cast_succ, mul n x hx] at u
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn'⟩ := exists_nat_gt (1 / |f x - x|)
  have h := squeeze n
  rw [abs_mul, Nat.abs_cast] at h
  linarith [(div_lt_iff₀ hp).mp hn']

def phase (θ : ℝ) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ where
  toFun p := (p.1, exp (θ * I) * p.2)
  map_add' p q := by simp [mul_add]
  map_smul' t p := by simp [mul_left_comm]

theorem phase_lossless (θ : ℝ) (p : ℂ × ℂ) :
    normSq (phase θ p).1 + normSq (phase θ p).2 = normSq p.1 + normSq p.2 := by
  change _ + normSq (exp (θ * I) * p.2) = _
  rw [normSq_mul, normSq_eq_norm_sq (exp _), norm_exp_ofReal_mul_I, one_pow, one_mul]
  rfl

def output (θ : ℝ) := split (phase θ (split (1, 0)))

theorem fringe (θ : ℝ) :
    normSq (output θ).1 = (1 + Real.cos θ) / 2 ∧
    normSq (output θ).2 = (1 - Real.cos θ) / 2 := by
  have eq : output θ = split (k, exp (θ * I) * k) := by
    change split (k * (1 + 0), exp (θ * I) * (k * (1 - 0))) = _
    simp
  have h : (k * conj (exp (θ * I) * k)).re = Real.cos θ / 2 := by
    rw [map_mul, mul_left_comm, mul_conj, k_power, mul_re, conj_re,
      exp_ofReal_mul_I_re, ofReal_re, ofReal_im]
    ring
  rw [eq, (ports _ _).1, (ports _ _).2, h, normSq_mul,
    normSq_eq_norm_sq (exp _), norm_exp_ofReal_mul_I, k_power]
  constructor <;> ring

theorem blocked_sum (θ : ℝ) :
    normSq (split (k, 0)).1 + normSq (split (0, exp (θ * I) * k)).1 = 1 / 2 := by
  rw [(ports _ _).1, (ports _ _).1, normSq_mul, normSq_eq_norm_sq (exp _),
    norm_exp_ofReal_mul_I, k_power]
  norm_num

theorem interference :
    normSq (output 0).1 = 1 ∧ normSq (output Real.pi).1 = 0 ∧
    ∀ θ : ℝ, normSq (split (k, 0)).1 + normSq (split (0, exp (θ * I) * k)).1 = 1 / 2 := by
  refine ⟨?_, ?_, blocked_sum⟩
  · rw [(fringe _).1, Real.cos_zero]
    norm_num
  · rw [(fringe _).1, Real.cos_pi]
    norm_num

theorem detector_law :
    Conserves id ∧ ∀ f : ℝ → ℝ, f 0 = 0 → f 1 = 1 → (∀ x, 0 ≤ x → 0 ≤ f x) →
      Conserves f → ∀ θ : ℝ, f (normSq (output θ).1) = (1 + Real.cos θ) / 2 ∧
        f (normSq (output θ).2) = (1 - Real.cos θ) / 2 := by
  refine ⟨lossless, ?_⟩
  intro f h0 h1 hn hc θ
  have h (z : ℂ) := calibrated f h0 h1 hn hc _ (normSq_nonneg z)
  rw [h, h]
  exact fringe θ

end W35J.Q0025

import Mathlib

-- Derive the recovery of interference by erasing which-path information and sorting outcomes by the erasure result.

noncomputable section
namespace W35F.Eraser

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def count (w z : E) : ℝ := normSq ⟪w, z⟫_ℂ

def packet (u v : E) (a b : ℂ) : E := a • u + b • v

structure Tags (u v : E) : Prop where
  left : ⟪u, u⟫_ℂ = 1
  right : ⟪v, v⟫_ℂ = 1
  orth : ⟪u, v⟫_ℂ = 0

variable {u v : E}

theorem Tags.rev (t : Tags u v) : ⟪v, u⟫_ℂ = 0 := by
  rw [← inner_conj_symm, t.orth, map_zero]

theorem Tags.left_read (t : Tags u v) (a b : ℂ) :
    ⟪u, packet u v a b⟫_ℂ = a := by
  rw [packet, inner_add_right, inner_smul_right, inner_smul_right, t.left, t.orth]
  ring

theorem Tags.right_read (t : Tags u v) (a b : ℂ) :
    ⟪v, packet u v a b⟫_ℂ = b := by
  rw [packet, inner_add_right, inner_smul_right, inner_smul_right, t.right, t.rev]
  ring

theorem Tags.isometry (t : Tags u v) (a b c d : ℂ) :
    ⟪packet u v a b, packet u v c d⟫_ℂ = conj a * c + conj b * d := by
  unfold packet
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  rw [← packet, t.left_read, t.right_read]

theorem Tags.incoherent (t : Tags u v) (a b : ℂ) :
    ‖packet u v a b‖ ^ 2 = normSq a + normSq b := by
  have e := t.isometry a b a b
  rw [inner_self_eq_norm_sq_to_K, ← normSq_eq_conj_mul_self,
    ← normSq_eq_conj_mul_self, ← Complex.ofReal_add] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact e

theorem Tags.sorted_by_path (t : Tags u v) (a b : ℂ) :
    count u (packet u v a b) = normSq a ∧ count v (packet u v a b) = normSq b :=
  ⟨by rw [count, t.left_read], by rw [count, t.right_read]⟩

def h : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)

theorem h_real : conj h = h := Complex.conj_ofReal _

theorem h_sq : h * h = 1 / 2 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have he : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    linear_combination hs / 4
  unfold h
  rw [← Complex.ofReal_mul, he]
  norm_num

theorem h_weight : normSq h = 1 / 2 := by
  apply Complex.ofReal_injective
  rw [normSq_eq_conj_mul_self, h_real, h_sq]
  norm_num

def bright (u v : E) : E := packet u v h h
def dark (u v : E) : E := packet u v h (-h)

theorem eraser_basis (t : Tags u v) : Tags (bright u v) (dark u v) := by
  constructor <;> simp only [bright, dark, t.isometry, map_neg, h_real, neg_mul, mul_neg,
    neg_neg, h_sq] <;> norm_num

theorem sum_port (t : Tags u v) (a b : ℂ) :
    ⟪bright u v, packet u v a b⟫_ℂ = h * (a + b) := by
  rw [bright, t.isometry, h_real, mul_add]

theorem difference_port (t : Tags u v) (a b : ℂ) :
    ⟪dark u v, packet u v a b⟫_ℂ = h * (a - b) := by
  rw [dark, t.isometry, map_neg, h_real]
  ring

theorem recombine (u v : E) (a b : ℂ) :
    packet (bright u v) (dark u v) (h * (a + b)) (h * (a - b)) = packet u v a b := by
  have ha : h * (a + b) * h + h * (a - b) * h = a := by
    linear_combination (2 * a) * h_sq
  have hb : h * (a + b) * h + h * (a - b) * (-h) = b := by
    linear_combination (2 * b) * h_sq
  unfold bright dark packet
  simp only [smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul, ha, hb]

theorem complete_on_paths (t : Tags u v) (a b : ℂ) :
    ⟪bright u v, packet u v a b⟫_ℂ • bright u v +
      ⟪dark u v, packet u v a b⟫_ℂ • dark u v = packet u v a b := by
  rw [sum_port t, difference_port t]
  exact recombine u v a b

theorem sorted (t : Tags u v) (a b : ℂ) :
    count (bright u v) (packet u v a b) = normSq (a + b) / 2 ∧
    count (dark u v) (packet u v a b) = normSq (a - b) / 2 := by
  constructor
  · rw [count, sum_port t, normSq_mul, h_weight]
    ring
  · rw [count, difference_port t, normSq_mul, h_weight]
    ring

theorem erased (t : Tags u v) :
    count (bright u v) u = 1 / 2 ∧ count (bright u v) v = 1 / 2 ∧
    count (dark u v) u = 1 / 2 ∧ count (dark u v) v = 1 / 2 := by
  obtain ⟨h₁, h₂⟩ := sorted t 1 0
  obtain ⟨h₃, h₄⟩ := sorted t 0 1
  simpa [packet] using And.intro h₁ (And.intro h₃ (And.intro h₂ h₄))

theorem fringe_pair (t : Tags u v) (a b : ℂ) :
    count (bright u v) (packet u v a b) =
      (normSq a + normSq b) / 2 + (a * conj b).re ∧
    count (dark u v) (packet u v a b) =
      (normSq a + normSq b) / 2 - (a * conj b).re := by
  obtain ⟨hp, hm⟩ := sorted t a b
  rw [hp, hm, normSq_add, normSq_sub]
  constructor <;> ring

theorem cancellation (t : Tags u v) (a b : ℂ) :
    count (bright u v) (packet u v a b) + count (dark u v) (packet u v a b) =
      ‖packet u v a b‖ ^ 2 := by
  obtain ⟨hp, hm⟩ := fringe_pair t a b
  rw [hp, hm, t.incoherent]
  ring

theorem phase_scan (t : Tags u v) (z : ℂ) (θ : ℝ) :
    count (bright u v) (packet u v (cexp (θ * I) * z) z) =
      normSq z * (1 + Real.cos θ) ∧
    count (dark u v) (packet u v (cexp (θ * I) * z) z) =
      normSq z * (1 - Real.cos θ) := by
  have hn : normSq (cexp (θ * I)) = 1 := by
    rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  obtain ⟨hp, hm⟩ := fringe_pair t (cexp (θ * I) * z) z
  rw [hp, hm, normSq_mul, hn, mul_assoc, mul_conj, exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  constructor <;> ring

variable {D : Type*} [Fintype D]

def frequency (w : E) (z : D → E) (x : D) : ℝ :=
  count w (z x) / ∑ y, count w (z y)

theorem conditional_screen (t : Tags u v) (a b : D → ℂ)
    (hn : ∑ x, (normSq (a x) + normSq (b x)) = 1)
    (ho : ∑ x, a x * conj (b x) = 0) (x : D) :
    let z := fun y => packet u v (a y) (b y)
    (∑ y, count (bright u v) (z y)) = 1 / 2 ∧
    (∑ y, count (dark u v) (z y)) = 1 / 2 ∧
    frequency (bright u v) z x = normSq (a x + b x) ∧
    frequency (dark u v) z x = normSq (a x - b x) := by
  intro z
  have hr : ∑ y, (a y * conj (b y)).re = 0 := by
    rw [← Complex.re_sum, ho, Complex.zero_re]
  have hp : ∑ y, count (bright u v) (z y) = 1 / 2 := by
    simp_rw [show ∀ y, count (bright u v) (z y) = _ from fun y => (fringe_pair t (a y) (b y)).1]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, hn, hr, add_zero]
  have hm : ∑ y, count (dark u v) (z y) = 1 / 2 := by
    simp_rw [show ∀ y, count (dark u v) (z y) = _ from fun y => (fringe_pair t (a y) (b y)).2]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hn, hr, sub_zero]
  refine ⟨hp, hm, ?_, ?_⟩
  · rw [frequency, hp]
    unfold z
    rw [(sorted t _ _).1]
    ring
  · rw [frequency, hm]
    unfold z
    rw [(sorted t _ _).2]
    ring


theorem propagate (t : Tags u v) (a b : ℂ) (ha : normSq a + normSq b = 1)
    (l r : D → ℂ) (hl : ∑ y, normSq (l y) = 1) (hr : ∑ y, normSq (r y) = 1)
    (ho : ∑ y, l y * conj (r y) = 0) (x : D) :
    let z := fun y => packet u v (a * l y) (b * r y)
    ‖z x‖ ^ 2 = normSq a * normSq (l x) + normSq b * normSq (r x) ∧
    frequency (bright u v) z x = normSq (a * l x + b * r x) ∧
    frequency (dark u v) z x = normSq (a * l x - b * r x) := by
  have hn : ∑ y, (normSq (a * l y) + normSq (b * r y)) = 1 := by
    simp_rw [normSq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hl, hr,
      mul_one, mul_one, ha]
  have he : ∑ y, a * l y * conj (b * r y) = 0 := by
    calc
      _ = a * conj b * ∑ y, l y * conj (r y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by rw [map_mul]; ring
      _ = 0 := by rw [ho, mul_zero]
  exact ⟨by rw [t.incoherent, normSq_mul, normSq_mul],
    (conditional_screen t (fun y => a * l y) (fun y => b * r y) hn he x).2.2⟩

abbrev Marker := EuclideanSpace ℂ (Fin 2)

def pathL : Marker := !₂[(1 : ℂ), (0 : ℂ)]
def pathR : Marker := !₂[(0 : ℂ), (1 : ℂ)]

theorem path_tags : Tags pathL pathR := by
  constructor <;> rw [EuclideanSpace.inner_eq_star_dotProduct] <;>
    simp [pathL, pathR, dotProduct, Fin.sum_univ_two]

def ports (x : Bool) : ℂ := if x then h else -h

theorem full_contrast (x : Bool) :
    let z := fun y => packet pathL pathR (h * h) (h * ports y)
    ‖z x‖ ^ 2 = 1 / 2 ∧
    frequency (bright pathL pathR) z x = (if x then 1 else 0) ∧
    frequency (dark pathL pathR) z x = (if x then 0 else 1) := by
  intro z
  have htotal : normSq h + normSq h = 1 := by rw [h_weight]; norm_num
  have hx := propagate path_tags h h htotal (fun _ => h) ports
    (by simpa only [Fintype.sum_bool] using htotal)
    (by simp [ports, h_weight]; norm_num)
    (by simp [ports]) x
  obtain ⟨hx₁, hx₂, hx₃⟩ := hx
  rw [show ‖z x‖ ^ 2 = _ from hx₁,
    show frequency (bright pathL pathR) z x = _ from hx₂,
    show frequency (dark pathL pathR) z x = _ from hx₃]
  cases x <;> norm_num [ports, h_weight, h_sq, mul_neg]

section ManyPaths

variable {K : Type*} [Fintype K] [DecidableEq K] {m : K → E}

def Separated (m : K → E) : Prop :=
  ∀ i j, ⟪m i, m j⟫_ℂ = if i = j then 1 else 0

def tagged (m : K → E) (a : K → ℂ) : E := ∑ i, a i • m i

theorem label_amplitude (hm : Separated m) (a : K → ℂ) (i : K) :
    ⟪m i, tagged m a⟫_ℂ = a i := by
  rw [tagged, inner_sum]
  unfold Separated at hm
  simp only [inner_smul_right, hm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem tagged_inner (hm : Separated m) (b a : K → ℂ) :
    ⟪tagged m b, tagged m a⟫_ℂ = ∑ i, conj (b i) * a i := by
  conv_lhs => lhs; unfold tagged
  rw [sum_inner]
  simp only [inner_smul_left, label_amplitude hm]

theorem without_sorting (hm : Separated m) (a : K → ℂ) :
    ‖tagged m a‖ ^ 2 = ∑ i, normSq (a i) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, Complex.ofReal_sum]
  have e := tagged_inner hm a a
  rw [inner_self_eq_norm_sq_to_K] at e
  simp only [normSq_eq_conj_mul_self]
  exact e

variable [Nonempty K]

def uniformPort (m : K → E) : E :=
  tagged m (fun _ => (((Real.sqrt (Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ))

theorem uniform_unit (hm : Separated m) :
    ⟪uniformPort m, uniformPort m⟫_ℂ = 1 := by
  have hn : (Fintype.card K : ℝ) ≠ 0 := by positivity
  have hsq : (Real.sqrt (Fintype.card K : ℝ))⁻¹ * (Real.sqrt (Fintype.card K : ℝ))⁻¹ =
      (Fintype.card K : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [uniformPort, tagged_inner hm]
  simp only [conj_ofReal, ← Complex.ofReal_mul, hsq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by exact_mod_cast hn)

omit [Nonempty K] in
theorem neutral_read (hm : Separated m) (i : K) :
    count (uniformPort m) (m i) = 1 / (Fintype.card K : ℝ) := by
  rw [count, ← inner_conj_symm, uniformPort, label_amplitude hm, conj_ofReal,
    normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by positivity), one_div]

omit [Nonempty K] in
theorem coherent_read (hm : Separated m) (a : K → ℂ) :
    count (uniformPort m) (tagged m a) =
      normSq (∑ i, a i) / (Fintype.card K : ℝ) := by
  rw [count, uniformPort, tagged_inner hm, ← Finset.mul_sum, normSq_mul, conj_ofReal,
    normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by positivity), div_eq_inv_mul]

theorem split_count (p z : E) (hp : ⟪p, p⟫_ℂ = 1) :
    ⟪p, z - ⟪p, z⟫_ℂ • p⟫_ℂ = 0 ∧
    count p z + ‖z - ⟪p, z⟫_ℂ • p‖ ^ 2 = ‖z‖ ^ 2 := by
  constructor
  · rw [inner_sub_right, inner_smul_right, hp, mul_one, sub_self]
  · have h : ⟪z - ⟪p, z⟫_ℂ • p, z - ⟪p, z⟫_ℂ • p⟫_ℂ =
        ⟪z,z⟫_ℂ - (normSq ⟪p,z⟫_ℂ : ℂ) := by
      rw [inner_sub_left, inner_smul_left, inner_sub_right, inner_sub_right,
        inner_smul_right, inner_smul_right, hp, ← inner_conj_symm z p, Complex.mul_conj]
      ring
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    apply Complex.ofReal_injective
    rw [count, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
    exact (eq_sub_iff_add_eq'.mp h)

theorem many_path_eraser (hm : Separated m) (a : K → ℂ) :
    let p := uniformPort m
    let z := tagged m a
    (∀ i, count p (m i) = 1 / (Fintype.card K : ℝ)) ∧
    count p z = normSq (∑ i, a i) / (Fintype.card K : ℝ) ∧
    count p z + ‖z - ⟪p, z⟫_ℂ • p‖ ^ 2 = ∑ i, normSq (a i) := by
  intro p z
  refine ⟨neutral_read hm, coherent_read hm a, ?_⟩
  exact (split_count p z (uniform_unit hm)).2.trans (without_sorting hm a)

end ManyPaths

end W35F.Eraser

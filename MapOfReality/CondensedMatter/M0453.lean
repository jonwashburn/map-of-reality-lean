import Mathlib

open Matrix Polynomial MeasureTheory Set Filter Topology
open scoped MatrixOrder

noncomputable section
namespace W35E.Fibonacci

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def radius (Q : Mat) := Real.sqrt Q.det

def frob (A : Mat) := A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2

def pull (A Q : Mat) := Aᵀ * Q * A

def J : Mat := !![0, 1; -1, 0]

theorem pull_id (A : Mat) : pull A 1 = Aᵀ * A := by simp [pull]

theorem pull_add (A P Q : Mat) : pull A (P + Q) = pull A P + pull A Q := by
  simp [pull, mul_add, add_mul]

theorem pull_mul (A B P : Mat) : pull (A * B) P = pull B (pull A P) := by
  simp [pull, transpose_mul, mul_assoc]

theorem pull_pos (A : Mat) {Q : Mat} (h : Q.PosSemidef) : (pull A Q).PosSemidef := by
  simpa only [pull, conjTranspose_eq_transpose_of_trivial] using h.conjTranspose_mul_mul_same A

theorem pull_det (A Q : Mat) : (pull A Q).det = A.det ^ 2 * Q.det := by
  rw [pull, det_mul, det_mul, det_transpose]
  ring

theorem radius_pull {A : Mat} (h : A.det = 1) (Q : Mat) : radius (pull A Q) = radius Q := by
  simp [radius, pull_det, h]

theorem radius_nn (Q : Mat) : 0 ≤ radius Q := Real.sqrt_nonneg _

theorem gram {Q : Mat} (h : Q.PosSemidef) : ∃ U : Mat, Q = pull U 1 := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨U, by simpa [pull, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hU⟩

theorem frob_excess (A : Mat) :
    frob A - 2 * A.det = (A 0 0 - A 1 1) ^ 2 + (A 0 1 + A 1 0) ^ 2 := by
  rw [frob, det_fin_two]
  ring

theorem frob_ge (A : Mat) : 2 * |A.det| ≤ frob A := by
  rcases le_total 0 A.det with h|h
  · rw [abs_of_nonneg h]
    exact sub_nonneg.mp ((frob_excess A).symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _))
  · rw [abs_of_nonpos h, frob, det_fin_two]
    nlinarith only [sq_nonneg (A 0 0 + A 1 1), sq_nonneg (A 0 1 - A 1 0)]

theorem det_gram_add (U V : Mat) :
    (pull U 1 + pull V 1).det = U.det ^ 2 + V.det ^ 2 + frob (V * U.adjugate) := by
  simp [pull_id, det_fin_two, frob, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem superadd {P Q : Mat} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    radius P + radius Q ≤ radius (P + Q) := by
  obtain ⟨U,rfl⟩ := gram hP
  obtain ⟨V,rfl⟩ := gram hQ
  have hf := frob_ge (V * U.adjugate)
  simp only [det_mul, det_adjugate, Fintype.card_fin, Nat.reduceSub, pow_one, abs_mul] at hf
  refine (Real.le_sqrt (add_nonneg (radius_nn _) (radius_nn _)) (hP.add hQ).det_nonneg).mpr ?_
  simp only [radius, pull_det, det_one, mul_one, Real.sqrt_sq_eq_abs, det_gram_add]
  nlinarith only [hf, sq_abs U.det, sq_abs V.det]

theorem trace_tangent (A Q : Mat) (ha : A.det = 1) (hq : Q.PosSemidef) :
    (4 - A.trace ^ 2) * Q.det ≤ (A * J * Q).trace ^ 2 := by
  obtain ⟨U,rfl⟩ := gram hq
  let F := U * A * U.adjugate
  have hd : F.det = U.det ^ 2 := by
    simp [F, det_mul, det_adjugate, ha, sq]
  have ht : F.trace = U.det * A.trace := by
    rw [show F = U * A * U.adjugate from rfl, trace_mul_cycle, adjugate_mul]
    simp
  have hj : U.adjugate * J = J * Uᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, J, Matrix.mul_apply, Fin.sum_univ_two]
  have hjt : (F * J).trace = (A * J * pull U 1).trace := by
    rw [show F = U * A * U.adjugate from rfl, mul_assoc, hj, pull_id]
    rw [mul_assoc U A, trace_mul_comm U]
    simp only [mul_assoc]
  have he : 4 * F.det ≤ (F * J).trace ^ 2 + F.trace ^ 2 := by
    simp [det_fin_two, trace_fin_two, J, Matrix.mul_apply, Fin.sum_univ_two]
    nlinarith only [sq_nonneg (F 0 0 - F 1 1), sq_nonneg (F 0 1 + F 1 0)]
  rw [hd, hjt, ht] at he
  rw [pull_det, det_one]
  nlinarith only [he]


theorem frob_rotation {A : Mat} (ha : A.det = 1) (h : frob A ≤ 2) :
    A 1 1 = A 0 0 ∧ A 1 0 = -A 0 1 := by
  have he := frob_excess A
  rw [ha] at he
  have hx : (A 0 0 - A 1 1) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (A 0 1 + A 1 0)]
  have hy : (A 0 1 + A 1 0) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (A 0 0 - A 1 1)]
  constructor <;> nlinarith

theorem strict_excess {A B : Mat} (ha : A.det = 1) (hb : B.det = 1)
    (h : (A * B - B * A).det ≠ 0) : 2 < max (frob A) (frob B) := by
  by_contra! hc
  obtain ⟨hA,hB⟩ := max_le_iff.mp hc
  obtain ⟨a,b⟩ := frob_rotation ha hA
  obtain ⟨c,d⟩ := frob_rotation hb hB
  have he : A * B = B * A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, a, b, c, d] <;>
      ring
  exact h (by simp [he])

theorem frob_cont : Continuous frob := by
  unfold frob
  fun_prop

def box : Set Mat := {A | ∀ i j, A i j ∈ Icc (-2 : ℝ) 2}

theorem compact_box : IsCompact box := by
  exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc

theorem frob_mem {A : Mat} (h : frob A ≤ 3) : A ∈ box := by
  have h1 := sq_nonneg (A 0 0)
  have h2 := sq_nonneg (A 0 1)
  have h3 := sq_nonneg (A 1 0)
  have h4 := sq_nonneg (A 1 1)
  unfold frob at h
  intro i j
  have hx : A i j ^ 2 ≤ 3 := by
    fin_cases i <;> fin_cases j <;> norm_num <;> linarith
  constructor <;> nlinarith only [hx]

theorem uniform_excess {d : ℝ} (hd : d ≠ 0) :
    ∃ e : ℝ, 2 < e ∧ ∀ A B : Mat, A.det = 1 → B.det = 1 →
      (A * B - B * A).det = d → e ≤ max (frob A) (frob B) := by
  let S := {x : Mat × Mat | x.1.det = 1 ∧ x.2.det = 1 ∧
      (x.1 * x.2 - x.2 * x.1).det = d}
  let F := fun x : Mat × Mat => max (frob x.1) (frob x.2)
  have hc : IsClosed S := by
    refine (isClosed_eq continuous_fst.matrix_det continuous_const).inter ?_
    refine (isClosed_eq continuous_snd.matrix_det continuous_const).inter ?_
    exact isClosed_eq (Continuous.matrix_det (by fun_prop)) continuous_const
  have hf : Continuous F := (frob_cont.comp continuous_fst).max (frob_cont.comp continuous_snd)
  let T := (box ×ˢ box) ∩ S
  have ht : IsCompact T := (compact_box.prod compact_box).inter_right hc
  have hm : ∃ e, 2 < e ∧ ∀ x ∈ T, e ≤ F x := by
    by_cases hn : T.Nonempty
    · obtain ⟨x,hx,hmin⟩ := ht.exists_isMinOn hn hf.continuousOn
      exact ⟨F x, strict_excess hx.2.1 hx.2.2.1 (hx.2.2.2.trans_ne hd), fun _ hy => hmin hy⟩
    · exact ⟨3, by norm_num, fun x hx => (hn ⟨x,hx⟩).elim⟩
  obtain ⟨e,he,hmn⟩ := hm
  refine ⟨min 3 e, lt_min (by norm_num) he, ?_⟩
  intro A B ha hb h
  by_cases h3 : max (frob A) (frob B) ≤ 3
  · obtain ⟨ka,kb⟩ := max_le_iff.mp h3
    exact (min_le_right _ _).trans (hmn (A,B) ⟨⟨frob_mem ka, frob_mem kb⟩,ha,hb,h⟩)
  · exact (min_le_left _ _).trans (not_le.mp h3).le


def change (U A : Mat) := U * A * U⁻¹

theorem change_det {U : Mat} (hu : IsUnit U.det) (A : Mat) : (change U A).det = A.det := by
  have h : U.det * U⁻¹.det = 1 := by rw [← det_mul, mul_nonsing_inv U hu, det_one]
  rw [change, det_mul, det_mul, mul_comm U.det, mul_assoc, h, mul_one]

theorem change_mul {U : Mat} (hu : IsUnit U.det) (A B : Mat) :
    change U A * change U B = change U (A * B) := by
  unfold change
  simp only [mul_assoc]
  rw [← mul_assoc U⁻¹ U, nonsing_inv_mul U hu, one_mul]

theorem change_comm {U : Mat} (hu : IsUnit U.det) (A B : Mat) :
    (change U A * change U B - change U B * change U A).det = (A * B - B * A).det := by
  rw [change_mul hu, change_mul hu, ← change_det hu (A * B - B * A)]
  simp only [change, Matrix.mul_sub, Matrix.sub_mul]

theorem det_identity {A : Mat} (h : A.det = 1) : (1 + pull A 1).det = 2 + frob A := by
  have hh := det_gram_add 1 A
  simpa [pull_id, h, show (1 : ℝ) + 1 = 2 by norm_num] using hh

theorem strict_pair {U A : Mat} (hu : IsUnit U.det) (ha : A.det = 1) {e : ℝ}
    (he : e ≤ frob (change U A)) :
    Real.sqrt (2 + e) * radius (pull U 1) ≤ radius (pull U 1 + pull A (pull U 1)) := by
  have heq : pull A (pull U 1) = pull U (pull (change U A) 1) := by
    rw [← pull_mul, ← pull_mul, change, mul_assoc _ U⁻¹ U, nonsing_inv_mul U hu, mul_one]
  have hc := det_identity ((change_det hu A).trans ha)
  rw [heq, ← pull_add, radius, radius, pull_det, pull_det, det_one, mul_one, hc,
    Real.sqrt_mul (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)

theorem uniform_pair {d : ℝ} (hd : d ≠ 0) :
    ∃ k : ℝ, 2 < k ∧ ∀ A B Q : Mat, A.det = 1 → B.det = 1 →
      (A * B - B * A).det = d → Q.PosSemidef → 0 < Q.det →
      k * radius Q ≤ radius (Q + pull A Q) ∨ k * radius Q ≤ radius (Q + pull B Q) := by
  obtain ⟨e,he,hgain⟩ := uniform_excess hd
  refine ⟨Real.sqrt (2 + e), ?_, ?_⟩
  · exact (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  intro A B Q ha hb hdab hq hqdet
  obtain ⟨U,rfl⟩ := gram hq
  have hu : IsUnit U.det := by
    rw [pull_det, det_one, mul_one] at hqdet
    exact isUnit_iff_ne_zero.mpr (fun hx => by simp [hx] at hqdet)
  have hp := hgain _ _ ((change_det hu A).trans ha) ((change_det hu B).trans hb)
    ((change_comm hu A B).trans hdab)
  exact (le_max_iff.mp hp).imp (strict_pair hu ha) (strict_pair hu hb)


def site (x : ℝ) : Mat := !![x, -1; 1, 0]

def block (x y : ℝ) : ℕ → Mat
  | 0 => site x
  | 1 => site y
  | n + 2 => block x y (n + 1) * block x y n

def unitForm : Mat := !![1, 0; 0, 0]

def energyForm (x y : ℝ) : ℕ → Mat
  | 0 => unitForm
  | 1 => unitForm
  | n + 2 => pull (block x y n) (energyForm x y (n+1)) + energyForm x y n

theorem block_det (x y : ℝ) : ∀ n : ℕ, (block x y n).det = 1
  | 0 => by simp [block, site, det_fin_two]
  | 1 => by simp [block, site, det_fin_two]
  | n + 2 => by
    rw [block, det_mul, block_det x y (n + 1), block_det x y n, one_mul]

theorem comm_invariant (x y : ℝ) (n : ℕ) :
    (block x y (n+1) * block x y n - block x y n * block x y (n+1)).det = -(x-y)^2 := by
  induction n with
  | zero =>
    simp [block, site, det_fin_two]
    ring
  | succ n ih =>
    have he : block x y (n+2) * block x y (n+1) - block x y (n+1) * block x y (n+2) =
        -(block x y (n+1) * (block x y (n+1) * block x y n - block x y n * block x y (n+1))) := by
      rw [show block x y (n+2) = block x y (n+1) * block x y n from rfl,
        Matrix.mul_sub, neg_sub, mul_assoc]
    rw [he, det_neg, det_mul, block_det, ih]
    simp

theorem unit_pos : unitForm.PosSemidef := by
  have he : unitForm = pull unitForm 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pull_id, unitForm, Matrix.mul_apply, Fin.sum_univ_two]
  rw [he]
  exact pull_pos _ PosSemidef.one

theorem form_pos (x y : ℝ) : ∀ n : ℕ, (energyForm x y n).PosSemidef
  | 0 => unit_pos
  | 1 => unit_pos
  | n + 2 => (pull_pos _ (form_pos x y (n+1))).add (form_pos x y n)

def size (x y : ℝ) (n : ℕ) := radius (energyForm x y n)

theorem size_add (x y : ℝ) (n : ℕ) :
    size x y (n+1) + size x y n ≤ size x y (n+2) := by
  have hh := superadd (pull_pos (block x y n) (form_pos x y (n+1))) (form_pos x y n)
  rw [radius_pull (block_det x y n)] at hh
  exact hh

theorem size_lower (x y : ℝ) : ∀ n : ℕ, 1 ≤ size x y (n+2)
  | 0 => by
    simp [size, radius, energyForm, unitForm, block, site, pull, det_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]

  | n + 1 => by
    have h := size_add x y (n+1)
    exact (size_lower x y n).trans ((le_add_of_nonneg_right (radius_nn _)).trans h)

theorem two_gains {A B P Q : Mat} (ha : A.det = 1) (hb : B.det = 1)
    (hp : P.PosSemidef) (hq : Q.PosSemidef) {k : ℝ}
    (hk : k * radius Q ≤ radius (Q + pull B Q) ∨
      k * radius Q ≤ radius (Q + pull (A * B) Q)) :
    radius P + (k+1) * radius Q ≤
      radius (pull B (pull B (pull A Q + P) + Q) + Q) := by
  have hr := pull_pos (A * B) hq
  have hs := pull_pos B hp
  have ht : (A * B).det = 1 := by rw [det_mul,ha,hb,one_mul]
  rw [pull_add B (pull A Q) P, ← pull_mul]
  rcases hk with h|h
  · rw [pull_add B (_ + _) Q, add_assoc, add_comm (pull B Q)]
    have h1 := superadd (pull_pos B (hr.add hs)) (hq.add (pull_pos B hq))
    have h2 := superadd hr hs
    rw [radius_pull hb] at h1
    rw [radius_pull ht, radius_pull hb] at h2
    linarith only [h,h1,h2]
  · rw [add_right_comm _ (pull B P), add_comm (pull (A*B) Q) Q]
    have h1 := superadd (pull_pos B ((hq.add hr).add hs)) hq
    have h2 := superadd (hq.add hr) hs
    rw [radius_pull hb] at h1 h2
    linarith only [h,h1,h2]


theorem four_step {d : ℝ} (hd : d ≠ 0) :
    ∃ k : ℝ, 2 < k ∧ ∀ x y : ℝ, -(x - y)^2 = d → ∀ n : ℕ, 1 ≤ n →
      2 * size x y n + (k+1) * size x y (n+1) ≤ size x y (n+4) := by
  obtain ⟨k,hk,hpair⟩ := uniform_pair hd
  refine ⟨k,hk,?_⟩
  intro x y hxy n hn
  let A := block x y n
  let B := block x y (n+1)
  let P := energyForm x y n
  let Q := energyForm x y (n+1)
  have ha : A.det = 1 := block_det x y n
  have hb : B.det = 1 := block_det x y (n+1)
  have hp : P.PosSemidef := form_pos x y n
  have hq : Q.PosSemidef := form_pos x y (n+1)
  have hdet : 0 < Q.det := by
    have h1 : 1 ≤ radius Q := by
      have h := size_lower x y (n-1)
      rwa [show n-1+2=n+1 by omega] at h
    exact Real.sqrt_pos.mp (lt_of_lt_of_le zero_lt_one h1)
  have hcomm : (B * (A * B) - A * B * B).det = d := by
    rw [← mul_assoc B A, ← Matrix.sub_mul, det_mul, hb, mul_one]
    exact (comm_invariant x y n).trans hxy
  have hab : (A * B).det = 1 := by rw [det_mul,ha,hb,one_mul]
  have hg := two_gains ha hb hp hq (hpair _ _ _ hb hab hcomm hq hdet)
  let S := pull B (pull B (pull A Q + P) + Q) + Q
  have hs : S.PosSemidef :=
    (pull_pos B ((pull_pos B ((pull_pos A hq).add hp)).add hq)).add hq
  have he : energyForm x y (n+4) = pull A S + P := by
    change pull (B * A) (pull B (pull A Q + P) + Q) + (pull A Q + P) = _
    rw [pull_mul, ← add_assoc, ← pull_add]
  have hl := superadd (pull_pos A hs) hp
  rw [radius_pull ha] at hl
  change 2 * radius P + (k+1) * radius Q ≤ radius (energyForm x y (n+4))
  rw [he]
  change radius P + (k+1) * radius Q ≤ radius S at hg
  linarith only [hl,hg]

def count (n : ℕ) : ℝ := Nat.fib (n+1)

theorem count_pos (n : ℕ) : 0 < count n := by
  unfold count
  exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < n+1)

theorem count_add (n : ℕ) : count (n+2) = count (n+1) + count n := by
  unfold count
  rw [Nat.fib_add_two (n := n+1), Nat.cast_add, add_comm]

theorem count_four (n : ℕ) : count (n+4) = 2 * count n + 3 * count (n+1) := by
  rw [count_add (n+2), count_add (n+1), count_add n]
  ring

theorem count_mono (n : ℕ) : count n ≤ count (n+1) := by
  unfold count
  exact_mod_cast Nat.fib_mono (by omega : n+1 ≤ n+1+1)

theorem norm_step {x y k c : ℝ} {n : ℕ} (hk : 2 < k) (hc : 0 ≤ c)
    (hn : c * count n ≤ size x y n) (hm : c * count (n+1) ≤ size x y (n+1))
    (hg : 2 * size x y n + (k+1) * size x y (n+1) ≤ size x y (n+4)) :
    c * ((k+3)/5) * count (n+4) ≤ size x y (n+4) := by
  rw [count_four]
  have he := mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hk.le)) (sub_nonneg.mpr (count_mono n))
  have hf := mul_le_mul_of_nonneg_left hm (show 0 ≤ k+1 by linarith)
  linarith only [hn, hg, he, hf]

theorem growth {d : ℝ} (hd : d ≠ 0) :
    ∃ r : ℝ, 1 < r ∧ ∀ x y : ℝ, -(x-y)^2 = d → ∀ j : ℕ,
      r^j / 3 * count (4*j+2) ≤ size x y (4*j+2) ∧
      r^j / 3 * count (4*j+3) ≤ size x y (4*j+3) := by
  obtain ⟨k,hk,h⟩ := four_step hd
  let r := (k+3)/5
  have hr : 1 < r := by unfold r; linarith
  refine ⟨r,hr,?_⟩
  intro x y hxy j
  induction j with
  | zero =>
    have h2 := size_lower x y 0
    have h3 := size_lower x y 1
    norm_num [count, Nat.fib_add_two] at *
    constructor <;> linarith
  | succ j ih =>
    let n := 4*j+2
    let c := r^j/3
    have hc : 0 ≤ c := by
      have : 0 < r := by linarith
      unfold c
      positivity
    have h2 : c * count n ≤ size x y n := ih.1
    have h3 : c * count (n+1) ≤ size x y (n+1) := ih.2
    have h4 : c * count (n+2) ≤ size x y (n+2) := by
      rw [count_add, mul_add]
      exact (add_le_add h3 h2).trans (size_add x y n)
    rw [show 4*(j+1)+2=n+4 by unfold n; omega, show 4*(j+1)+3=n+1+4 by unfold n; omega,
      show r^(j+1)/3=c*r by unfold c; ring]
    exact ⟨norm_step hk hc h2 h3 (h x y hxy n (by unfold n; omega)),
      norm_step hk hc h3 h4 (h x y hxy (n+1) (by omega))⟩


def transfer (VA VB t E : ℝ) (n : ℕ) := block ((E-VB)/t) ((E-VA)/t) n

def form (VA VB t E : ℝ) (n : ℕ) := energyForm ((E-VB)/t) ((E-VA)/t) n

def traceLevel (VA VB t E : ℝ) (n : ℕ) := (transfer VA VB t E n).trace

def tangent (M Q : Mat) (t : ℝ) := (1/t) • (M * J * Q)

def DAt (f : ℝ → Mat) (x : ℝ) (L : Mat) : Prop :=
  ∀ i j, HasDerivAt (fun z => f z i j) (L i j) x

theorem DAt.product {f g : ℝ → Mat} {x : ℝ} {A B : Mat} (hf : DAt f x A) (hg : DAt g x B) :
    DAt (fun z => f z * g z) x (A * g x + f x * B) := by
  intro i j
  have hd := ((hf i 0).mul (hg 0 j)).add ((hf i 1).mul (hg 1 j))
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
  rw [add_add_add_comm]
  exact hd

theorem DAt.tr {f : ℝ → Mat} {x : ℝ} {A : Mat} (hf : DAt f x A) :
    HasDerivAt (fun z => (f z).trace) A.trace x := by
  simp only [trace_fin_two]
  exact (hf 0 0).add (hf 1 1)

theorem site_tangent (V t E : ℝ) :
    DAt (fun z => site ((z-V)/t)) E (tangent (site ((E-V)/t)) unitForm t) := by
  intro i j
  have h : HasDerivAt (fun z => (z-V)/t) (1/t) E :=
    ((hasDerivAt_id E).sub_const V).div_const t
  fin_cases i <;> fin_cases j <;>
    simp [site, tangent, J, unitForm, hasDerivAt_const]
  simpa using h

theorem symplectic {B : Mat} (h : B.det = 1) : B * J * Bᵀ = J := by
  rw [det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith only [h]

theorem tangent_product (A B P Q : Mat) (t : ℝ) (h : B.det = 1) :
    tangent (A * B) (pull B P + Q) t = tangent A P t * B + A * tangent B Q t := by
  simp only [tangent, pull, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, mul_assoc]
  rw [← mul_assoc B, ← mul_assoc (B*J), symplectic h]

theorem transfer_tangent (VA VB t E : ℝ) : ∀ n : ℕ,
    DAt (fun z => transfer VA VB t z n) E
      (tangent (transfer VA VB t E n) (form VA VB t E n) t)
  | 0 => site_tangent VB t E
  | 1 => site_tangent VA t E
  | n+2 => by
    change DAt (fun z => transfer VA VB t z (n+1) * transfer VA VB t z n) E
      (tangent (transfer VA VB t E (n+1) * transfer VA VB t E n)
        (pull (transfer VA VB t E n) (form VA VB t E (n+1)) + form VA VB t E n) t)
    rw [tangent_product _ (transfer VA VB t E n) _ _ _ (block_det _ _ n)]
    exact (transfer_tangent VA VB t E (n+1)).product (transfer_tangent VA VB t E n)

theorem trace_formula (A B : Mat) (h : B.det = 1) :
    (B * A * B).trace = (B * A).trace * B.trace - A.trace := by
  have h1 : (B * A * B).trace + (B * A * B.adjugate).trace = (B * A).trace * B.trace := by
    simp [trace_fin_two, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [trace_mul_cycle B A B.adjugate, adjugate_mul, h, one_smul, one_mul] at h1
  exact eq_sub_of_add_eq h1

theorem trace_rec (VA VB t E : ℝ) (n : ℕ) :
    traceLevel VA VB t E (n+3) =
      traceLevel VA VB t E (n+2) * traceLevel VA VB t E (n+1) - traceLevel VA VB t E n :=
  trace_formula (transfer VA VB t E n) (transfer VA VB t E (n+1)) (block_det _ _ _)

def line (V t : ℝ) : ℝ[X] := C (1/t) * (X - C V)

def tracePoly (VA VB t : ℝ) : ℕ → ℝ[X]
  | 0 => line VB t
  | 1 => line VA t
  | 2 => line VA t * line VB t - C 2
  | n+3 => tracePoly VA VB t (n+2) * tracePoly VA VB t (n+1) - tracePoly VA VB t n

theorem trace_eval (VA VB t E : ℝ) : ∀ n : ℕ,
    (tracePoly VA VB t n).eval E = traceLevel VA VB t E n
  | 0 => by simp [tracePoly, line, traceLevel, transfer, block, trace_fin_two, site]; ring
  | 1 => by simp [tracePoly, line, traceLevel, transfer, block, trace_fin_two, site]; ring
  | 2 => by simp [tracePoly, line, traceLevel, transfer, block, trace_fin_two, site]; ring
  | n+3 => by
    rw [tracePoly, eval_sub, eval_mul, trace_eval VA VB t E (n+2),
      trace_eval VA VB t E (n+1), trace_eval VA VB t E n, trace_rec]

theorem degree_line (V t : ℝ) (ht : t ≠ 0) : (line V t).natDegree = 1 := by
  rw [line, natDegree_C_mul (one_div_ne_zero ht), natDegree_X_sub_C]

theorem degree_step {P Q R : ℝ[X]} (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree)
    (hr : R.natDegree < P.natDegree + Q.natDegree) :
    (P*Q-R).natDegree = P.natDegree + Q.natDegree := by
  have he := natDegree_mul (ne_of_apply_ne natDegree (by simpa using hp.ne.symm : P.natDegree ≠ (0 : ℝ[X]).natDegree))
    (ne_of_apply_ne natDegree (by simpa using hq.ne.symm : Q.natDegree ≠ (0 : ℝ[X]).natDegree))
  rw [natDegree_sub_eq_left_of_natDegree_lt (hr.trans_eq he.symm),he]

theorem trace_degree (VA VB t : ℝ) (ht : t ≠ 0) : ∀ n : ℕ,
    (tracePoly VA VB t n).natDegree = Nat.fib (n+1)
  | 0 => by rw [tracePoly, degree_line _ _ ht]; rfl
  | 1 => by rw [tracePoly, degree_line _ _ ht]; rfl
  | 2 => by
    rw [tracePoly, degree_step]
    all_goals norm_num [degree_line _ _ ht, Nat.fib_add_two]
  | n+3 => by
    have h2 := trace_degree VA VB t ht (n+2)
    have h1 := trace_degree VA VB t ht (n+1)
    have h0 := trace_degree VA VB t ht n
    have hp := Nat.fib_pos.mpr (by omega : 0 < n+2+1)
    have hq := Nat.fib_pos.mpr (by omega : 0 < n+1+1)
    have hm := Nat.fib_mono (show n+1 ≤ n+2+1 by omega)
    rw [tracePoly, degree_step, h2,h1, Nat.fib_add_two (n := n+1+1), add_comm]
    all_goals omega


def phase (P : ℝ[X]) (x : ℝ) := Real.arcsin (P.eval x / 2)

theorem phase_deriv {P : ℝ[X]} {E L : ℝ} (h : HasDerivAt (fun z => P.eval z) L E)
    (he : |P.eval E| < 2) :
    HasDerivAt (phase P) (L / Real.sqrt (4 - P.eval E ^ 2)) E := by
  obtain ⟨hl,hr⟩ := abs_lt.mp he
  have hc := (Real.hasDerivAt_arcsin (x := P.eval E / 2)
    (by linarith) (by linarith)).comp E (h.div_const 2)
  have heq : Real.sqrt (4 - P.eval E ^ 2) = 2 * Real.sqrt (1 - (P.eval E / 2)^2) := by
    rw [show 4 - P.eval E ^ 2 = 2 ^ 2 * (1 - (P.eval E / 2)^2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [heq, show L / (2 * Real.sqrt (1 - (P.eval E / 2)^2)) =
    1 / Real.sqrt (1 - (P.eval E / 2)^2) * (L / 2) by ring]
  exact hc

theorem phase_rate (VA VB t E : ℝ) (n : ℕ) (he : |(tracePoly VA VB t n).eval E| < 2) :
    HasDerivAt (phase (tracePoly VA VB t n)) (deriv (phase (tracePoly VA VB t n)) E) E ∧
    radius (form VA VB t E n) / |t| ≤ |deriv (phase (tracePoly VA VB t n)) E| := by
  let A := transfer VA VB t E n
  let Q := form VA VB t E n
  have ht : HasDerivAt (fun z => (tracePoly VA VB t n).eval z) (tangent A Q t).trace E := by
    simp only [trace_eval]
    exact (transfer_tangent VA VB t E n).tr
  have hs := phase_deriv ht he
  rw [hs.deriv]
  refine ⟨hs,?_⟩
  have heq : (tracePoly VA VB t n).eval E = A.trace := trace_eval _ _ _ _ _
  rw [heq] at he ⊢
  have hp : 0 < 4 - A.trace ^ 2 := by nlinarith only [he, abs_nonneg A.trace, sq_abs A.trace]
  have hq : Q.PosSemidef := form_pos _ _ _
  have hu := Real.sqrt_le_sqrt (trace_tangent A Q (block_det _ _ _) hq)
  rw [Real.sqrt_mul hp.le, Real.sqrt_sq_eq_abs] at hu
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hp), le_div_iff₀ (Real.sqrt_pos.mpr hp),
    tangent, trace_smul, smul_eq_mul, abs_mul, abs_div, abs_one]
  calc radius Q / |t| * Real.sqrt (4 - A.trace ^ 2)
      = 1 / |t| * (Real.sqrt (4 - A.trace ^ 2) * radius Q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)


def band (P : ℝ[X]) : Set ℝ := {x | |P.eval x| ≤ 2}

def endpoints (P : ℝ[X]) := P * P - C 4

theorem bands_cover (P : ℝ[X]) (D : ℝ) (hd : 0 < D)
    (hp : ∀ x, |P.eval x| < 2 →
      HasDerivAt (phase P) (deriv (phase P) x) x ∧ D ≤ |deriv (phase P) x|)
    (x : ℝ) (hx : x ∈ band P) :
    ∃ r : ℝ, IsRoot (endpoints P) r ∧ |x-r| ≤ 2 * Real.pi / D := by
  let a := x - 2 * Real.pi / D
  have hav : 0 < 2 * Real.pi / D := by positivity
  have ha : a < x := sub_lt_self _ hav
  have hx2 : |P.eval x| ≤ 2 := hx
  by_contra hn
  have hi : ∀ y ∈ Ioo a x, |P.eval y| < 2 := by
    intro y hy
    by_contra! h
    have hc : Continuous (fun s => -|P.eval s|) := P.continuous.abs.neg
    have hh : (-2 : ℝ) ∈ Icc (-|P.eval y|) (-|P.eval x|) := ⟨by linarith, by linarith⟩
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc hy.2.le hc.continuousOn hh
    apply hn
    refine ⟨r,?_,?_⟩
    · change -|P.eval r| = -2 at he
      rw [IsRoot, endpoints, eval_sub, eval_mul, eval_C]
      nlinarith only [sq_abs (P.eval r), he]
    · rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
      have hl := hy.1.trans_le hr.1
      unfold a at hl
      linarith
  have hc : Continuous (phase P) := Real.continuous_arcsin.comp (P.continuous.div_const 2)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (phase P) (deriv (phase P)) ha
    hc.continuousOn (fun y hy => (hp y (hi y hy)).1)
  have hl := (hp z (hi z hz)).2
  rw [he, abs_div, abs_of_pos (sub_pos.mpr ha), le_div_iff₀ (sub_pos.mpr ha)] at hl
  have hu : |phase P x - phase P a| ≤ Real.pi := by
    unfold phase
    apply abs_le.mpr
    constructor
    · linarith [Real.neg_pi_div_two_le_arcsin (P.eval x/2), Real.arcsin_le_pi_div_two (P.eval a/2)]
    · linarith [Real.arcsin_le_pi_div_two (P.eval x/2), Real.neg_pi_div_two_le_arcsin (P.eval a/2)]
  have hv : D * (x-a) = 2 * Real.pi := by
    unfold a
    field_simp
    ring
  linarith only [hl,hu,hv,Real.pi_pos]

theorem volume_band (P : ℝ[X]) (D : ℝ) (hd : 0 < D) (hdeg : 0 < P.natDegree)
    (hp : ∀ x, |P.eval x| < 2 →
      HasDerivAt (phase P) (deriv (phase P) x) x ∧ D ≤ |deriv (phase P) x|) :
    volume (band P) ≤ ENNReal.ofReal (P.natDegree * (8 * Real.pi / D)) := by
  let R := endpoints P
  have hr : R.natDegree = P.natDegree + P.natDegree :=
    degree_step hdeg hdeg (by rw [natDegree_C]; omega)
  have hr0 : R ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hr
    omega
  have hs : band P ⊆ ⋃ r ∈ R.roots.toFinset, Metric.closedBall r (2 * Real.pi / D) := by
    intro x hx
    obtain ⟨r,hR,hrx⟩ := bands_cover P D hd hp x hx
    simp only [Set.mem_iUnion, Multiset.mem_toFinset, exists_prop]
    exact ⟨r, (mem_roots hr0).mpr hR, by rw [Metric.mem_closedBall, Real.dist_eq]; exact hrx⟩
  calc volume (band P)
    _ ≤ volume (⋃ r ∈ R.roots.toFinset, Metric.closedBall r (2 * Real.pi / D)) := measure_mono hs
    _ ≤ ∑ r ∈ R.roots.toFinset, volume (Metric.closedBall r (2 * Real.pi / D)) :=
      measure_biUnion_finset_le _ _
    _ = ∑ _r ∈ R.roots.toFinset, ENNReal.ofReal (4 * Real.pi / D) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Real.volume_closedBall]
      congr 1
      ring
    _ = (R.roots.toFinset.card : ENNReal) * ENNReal.ofReal (4 * Real.pi / D) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (R.natDegree : ENNReal) * ENNReal.ofReal (4 * Real.pi / D) := by
      gcongr
      exact (Multiset.toFinset_card_le _).trans (card_roots' R)
    _ = _ := by
      rw [← ENNReal.ofReal_natCast R.natDegree, ← ENNReal.ofReal_mul (by positivity), hr]
      push_cast
      congr 1
      ring

theorem volume_level (VA VB t c : ℝ) (ht : t ≠ 0) (hc : 0 < c) (n : ℕ)
    (h : ∀ E, c * count n ≤ radius (form VA VB t E n)) :
    volume (band (tracePoly VA VB t n)) ≤ ENNReal.ofReal (8 * Real.pi * |t| / c) := by
  have hd := count_pos n
  have ht0 := abs_pos.mpr ht
  have hdeg : 0 < (tracePoly VA VB t n).natDegree := by
    rw [trace_degree VA VB t ht]
    exact Nat.fib_pos.mpr (by omega)
  refine (volume_band _ (c * count n / |t|) (by positivity) hdeg (fun x hx =>
    ⟨(phase_rate VA VB t x n hx).1, (div_le_div_of_nonneg_right (h x) ht0.le).trans
      (phase_rate VA VB t x n hx).2⟩)).trans_eq ?_
  rw [trace_degree VA VB t ht]
  change ENNReal.ofReal (count n * (8 * Real.pi / (c * count n / |t|))) = _
  congr 1
  field_simp


def boundedSet (VA VB t : ℝ) : Set ℝ := {E | ∃ C : ℝ, ∀ n : ℕ, |traceLevel VA VB t E n| ≤ C}

def ZeroMeasureTraces (VA VB t : ℝ) := volume (boundedSet VA VB t) = 0

theorem escape_ineq {a b p : ℝ} (hp : |p| ≤ |b|) (ha : 2 < |a|) (hb : 2 < |b|) :
    |a| + |b| - 2 ≤ |b * a - p| := by
  have h := abs_sub_abs_le_abs_sub (b*a) p
  rw [abs_mul] at h
  have h1 : 1 ≤ |b| := by linarith only [hb]
  linarith only [h,hp,mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr h1)]

theorem escape_step (VA VB t E : ℝ) (n : ℕ) (ha : 2 < |traceLevel VA VB t E n|)
    (hb : 2 < |traceLevel VA VB t E (n+1)|) :
    |traceLevel VA VB t E n| + |traceLevel VA VB t E (n+1)| - 2 ≤
    |traceLevel VA VB t E (n+2)| := by
  induction n with
  | zero =>
    have h := escape_ineq (p := 2) (by rw [abs_of_pos (by norm_num : (0:ℝ)<2)]; exact hb.le) ha hb
    simpa [traceLevel, transfer, block, site, trace_fin_two, sub_eq_add_neg, add_assoc,
      show (-1:ℝ) + -1 = -2 by norm_num] using h
  | succ n ih =>
    rw [trace_rec]
    refine escape_ineq ?_ ha hb
    rcases le_or_gt |traceLevel VA VB t E n| 2 with h|h
    · exact h.trans hb.le
    · have hx := ih h ha
      linarith

theorem escape_unbounded (VA VB t E : ℝ) (n : ℕ) (ha : 2 < |traceLevel VA VB t E n|)
    (hb : 2 < |traceLevel VA VB t E (n+1)|) : E ∉ boundedSet VA VB t := by
  rintro ⟨C,hc⟩
  let e := min (|traceLevel VA VB t E n| - 2) (|traceLevel VA VB t E (n+1)| - 2)
  have he : 0 < e := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hl : ∀ m : ℕ, 2 + e ≤ |traceLevel VA VB t E (n+m)| ∧
      2 + (m+1 : ℝ) * e ≤ |traceLevel VA VB t E (n+m+1)| := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, Nat.cast_zero, zero_add, one_mul]
      exact ⟨by linarith [show e ≤ _ from min_le_left _ _], by linarith [show e ≤ _ from min_le_right _ _]⟩
    | succ m ih =>
      have hm : 2 + e ≤ |traceLevel VA VB t E (n+m+1)| := by
        nlinarith only [ih.2, mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) he.le]
      have h := escape_step VA VB t E (n+m) (by linarith [ih.1]) (by linarith)
      rw [← Nat.add_assoc, Nat.cast_succ]
      refine ⟨hm, ?_⟩
      linarith only [h,ih.1,ih.2]
  obtain ⟨m,hm⟩ := exists_nat_gt (C/e)
  have hn := (div_lt_iff₀ he).mp hm
  linarith only [hn, (hl m).2, hc (n+m+1), he]

theorem band_cover (VA VB t : ℝ) (n : ℕ) :
    boundedSet VA VB t ⊆ band (tracePoly VA VB t n) ∪ band (tracePoly VA VB t (n+1)) := by
  intro E he
  simp only [band, mem_union, mem_setOf_eq, trace_eval]
  by_contra! hn
  exact escape_unbounded VA VB t E n hn.1 hn.2 he


theorem phase_growth (VA VB t : ℝ) (ht : t ≠ 0) (hv : VA ≠ VB) :
    ∃ r : ℝ, 1 < r ∧ ∀ (j : ℕ) (E : ℝ),
      r^j / 3 * count (4*j+2) ≤ radius (form VA VB t E (4*j+2)) ∧
      r^j / 3 * count (4*j+3) ≤ radius (form VA VB t E (4*j+3)) := by
  have hd : -((VA-VB)/t)^2 ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr hv) ht))
  obtain ⟨r,hr,hg⟩ := growth hd
  refine ⟨r,hr,fun j E => ?_⟩
  exact hg ((E-VB)/t) ((E-VA)/t) (by ring) j

theorem volume_cover (VA VB t : ℝ) (ht : t ≠ 0) (hv : VA ≠ VB) :
    ∃ r : ℝ, 1 < r ∧ ∀ j : ℕ,
      volume (band (tracePoly VA VB t (4*j+2)) ∪ band (tracePoly VA VB t (4*j+3))) ≤
        ENNReal.ofReal (48 * Real.pi * |t| * (1/r)^j) := by
  obtain ⟨r,hr,hg⟩ := phase_growth VA VB t ht hv
  refine ⟨r,hr,fun j => ?_⟩
  have hr0 : 0 < r := by linarith
  have hc : 0 < r^j/3 := by positivity
  have ha := volume_level VA VB t _ ht hc (4*j+2) (fun E => (hg j E).1)
  have hb := volume_level VA VB t _ ht hc (4*j+3) (fun E => (hg j E).2)
  refine ((measure_union_le _ _).trans (add_le_add ha hb)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), div_pow, one_pow]
  congr 1
  ring

theorem zeroMeasureTraces (VA VB t : ℝ) (ht : t ≠ 0) (hv : VA ≠ VB) :
    ZeroMeasureTraces VA VB t := by
  obtain ⟨r,hr,hvol⟩ := volume_cover VA VB t ht hv
  have hr0 : 0 < r := by linarith
  have hlim : Tendsto (fun j : ℕ => (1/r)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hr0).mpr hr)
  have hvlim := hlim.const_mul (48 * Real.pi * |t|)
  rw [mul_zero] at hvlim
  have hlim2 := (ENNReal.continuous_ofReal.tendsto 0).comp hvlim
  rw [ENNReal.ofReal_zero] at hlim2
  exact le_antisymm (ge_of_tendsto hlim2 (Eventually.of_forall (fun j =>
    (measure_mono (band_cover VA VB t (4*j+2))).trans (hvol j)))) (zero_le _)


def word : ℕ → List Bool
  | 0 => [false]
  | 1 => [true]
  | n+2 => word (n+1) ++ word n

theorem word_step (n : ℕ) : word (n+2) = word (n+1) ++ word n := rfl

theorem word_length : ∀ n : ℕ, (word n).length = Nat.fib (n+1)
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [word_step, List.length_append, word_length (n+1), word_length n,
      Nat.fib_add_two (n := n+1), add_comm]

theorem word_long (n : ℕ) : n ≤ (word n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact le_refl _
    | succ n =>
      rw [word_step, List.length_append]
      have hp : 0 < (word n).length := by
        rw [word_length]
        exact Nat.fib_pos.mpr (by omega)
      omega

theorem word_mono {n m : ℕ} (h : n ≤ m) : (word n).length ≤ (word m).length := by
  rw [word_length, word_length]
  exact Nat.fib_mono (by omega)

def segment (w : ℤ → Bool) (z : ℤ) (n : ℕ) :=
  List.ofFn fun j : Fin n => w (z + (j.val : ℤ))

def InHull (w : ℤ → Bool) : Prop := ∀ z : ℤ, ∀ l : ℕ, ∃ n, segment w z l <:+: word n

theorem segment_length (w : ℤ → Bool) (z : ℤ) (l : ℕ) : (segment w z l).length = l := by
  simp [segment]

def square (L : List Bool) := L ++ L

def Hit (m : ℕ) (s : List Bool) : Prop :=
  ∃ k : ℕ, m ≤ k ∧ k ≤ m+4 ∧ ∃ a b : List Bool, word k = a ++ b ∧ square (b ++ a) <+: s

theorem Hit.extends {m : ℕ} {s t : List Bool} (h : Hit m s) (hst : s <+: t) : Hit m t := by
  obtain ⟨k,hk,hu,a,b,he,hs⟩ := h
  exact ⟨k,hk,hu,a,b,he,hs.trans hst⟩

theorem prefix_prepend (a : List Bool) {b c : List Bool} (h : b <+: c) : a ++ b <+: a ++ c := by
  obtain ⟨d,rfl⟩ := h
  exact ⟨d,List.append_assoc _ _ _⟩

theorem prefix_of_both {a b c : List Bool} (ha : a <+: c) (hb : b <+: c)
    (hl : a.length ≤ b.length) : a <+: b := by
  have he := ha.take b.length
  rw [List.take_of_length_le hl] at he
  obtain ⟨d,rfl⟩ := hb
  simpa using he

theorem hit_from_square {m k i : ℕ} (hk : m ≤ k) (hu : k ≤ m+4) (s : List Bool)
    (hi : i ≤ (word k).length)
    (h : square (word k) ++ (word k).take i <+: s) : Hit m (s.drop i) := by
  let a := (word k).take i
  let b := (word k).drop i
  have he : a ++ b = word k := List.take_append_drop _ _
  refine ⟨k,hk,hu,a,b,he.symm,?_⟩
  have h1 : square (b ++ a) = (square (word k) ++ (word k).take i).drop i := by
    change square (b ++ a) = (square (word k) ++ a).drop i
    rw [← he, square, square, List.append_assoc a, List.append_assoc a,
      show i = a.length by simp [a, Nat.min_eq_left hi], List.drop_left]
    simp [List.append_assoc]
  rw [h1]
  exact h.drop i

theorem square_overlap (n : ℕ) :
    word (n+5) = square (word (n+3)) ++ word n ++ word (n+1) := by
  rw [square, word_step (n+3), word_step (n+2), word_step (n+1), word_step n]
  simp only [List.append_assoc]

theorem square_next (n : ℕ) (hn : 1 ≤ n) : word (n+2) <+: square (word (n+1)) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [word_step, square]
    exact prefix_prepend _ (List.prefix_append _ _)

theorem square_left {n : ℕ} (hn : 2 ≤ n) :
    square (word (n+1)) <+: square (word (n+2)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 2 m]
  refine List.IsPrefix.trans ?_ (square_next (m+3) (by omega))
  rw [square_overlap m]
  exact (List.prefix_append _ _).trans (List.prefix_append _ _)

theorem square_right {n : ℕ} (hn : 3 ≤ n) :
    square (word n) ++ word n <+: (square (word (n+2))).drop (word (n+1)).length := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 3 m, square, square, word_step (m+3), List.append_assoc (word (m+4)), List.drop_left]
  rw [word_step (m+2), word_step (m+1), word_step m]
  refine ⟨word m ++ word (m+1),?_⟩
  simp only [List.append_assoc]


theorem right_hit {m n i : ℕ} (hm : 3 ≤ m) (hml : m ≤ n) (hmu : n ≤ m+4)
    (hi : (word (n+1)).length ≤ i) (hu : i < (word (n+2)).length) :
    Hit m ((square (word (n+2))).drop i) := by
  let j := i - (word (n+1)).length
  have hj : j ≤ (word n).length := by
    rw [word_step, List.length_append] at hu
    unfold j
    omega
  have h := hit_from_square (i := j) hml hmu _ hj
    ((prefix_prepend _ (List.take_prefix j _)).trans (square_right (n := n) (by omega)))
  rw [List.drop_drop, show (word (n+1)).length + j = i by unfold j; omega] at h
  exact h

theorem large_offset_hit {m n i : ℕ} (hm : 3 ≤ m) (hl : (word (m+1)).length ≤ i)
    (hu : i < (word n).length) (hn : n ≤ m+6) : Hit m ((square (word n)).drop i) := by
  have hh : m+1 < n := lt_of_not_ge fun h => (not_lt_of_ge ((word_mono h).trans hl)) hu
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ n =>
      rcases lt_or_ge i (word (n+1)).length with hi|hi
      · have h : m+1 < n+1 :=
          lt_of_not_ge fun h => (not_lt_of_ge ((word_mono h).trans hl)) hi
        exact (ih hi (by omega) h).extends ((square_left (n := n) (by omega)).drop i)
      · exact right_hit hm (by omega) (by omega) hi hu

theorem small_offset_hit {m i : ℕ} (hi : i < (word (m+1)).length) :
    Hit m ((square (word (m+5))).drop i) := by
  have h1 : word (m+1) <+: word (m+4) := by
    rw [word_step (m+2), word_step (m+1), word_step m]
    exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).trans (List.prefix_append _ _)
  have h2 : square (word (m+4)) ++ word (m+1) <+: square (word (m+5)) := by
    refine List.IsPrefix.trans ?_ (square_next (m+4) (by omega))
    rw [square_overlap (m+1)]
    exact List.prefix_append _ _
  refine hit_from_square (k := m+4) (by omega) le_rfl _ (hi.le.trans h1.length_le) ?_
  exact (prefix_prepend _ (prefix_of_both (List.take_prefix _ _) h1
    (by rw [List.length_take]; omega))).trans h2

theorem square_descent {m : ℕ} (hm : 3 ≤ m) (n i : ℕ) (hn : m+5 ≤ n)
    (hi : i < (word n).length) : Hit m ((square (word n)).drop i) := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    rcases lt_or_ge n (m+7) with h|h
    · rcases lt_or_ge i (word (m+1)).length with hl|hl
      · have hs := small_offset_hit hl
        rcases show n = m+5 ∨ n = m+6 by omega with rfl|rfl
        · exact hs
        · exact hs.extends ((square_left (n := m+4) (by omega)).drop i)
      · exact large_offset_hit hm hl hi (by omega)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [add_comm 2 n] at *
    rcases lt_or_ge i (word (n+1)).length with hl|hl
    · exact (ih (n+1) (by omega) i (by omega) hl).extends ((square_left (n := n) (by omega)).drop i)
    let j := i - (word (n+1)).length
    have hj : j < (word n).length := by
      rw [word_step, List.length_append] at hi
      unfold j
      omega
    have hp := (List.prefix_append (square (word n)) _).trans (square_right (n := n) (by omega))
    have hs := (ih n (by omega) j (by omega) hj).extends (hp.drop j)
    rw [List.drop_drop, show (word (n+1)).length + j = i by unfold j; omega] at hs
    exact hs

theorem hull_squares {w : ℤ → Bool} (hw : InHull w) (z : ℤ) (m : ℕ) (hm : 3 ≤ m) :
    Hit m (segment w z (2 * (word (m+5)).length)) := by
  let l := 2 * (word (m+5)).length
  let s := segment w z l
  have hs : s.length = l := segment_length _ _ _
  obtain ⟨n,a,b,he⟩ := hw z l
  change a ++ s ++ b = word n at he
  have hp : 0 < (word (m+5)).length := lt_of_lt_of_le (by omega) (word_long _)
  have hl : (word (m+5)).length < (word n).length := by
    rw [← he, List.length_append, List.length_append, hs]
    unfold l
    omega
  have hn : m+5 ≤ n := (lt_of_not_ge (fun h => (not_lt_of_ge (word_mono h)) hl)).le
  have hi : a.length < (word n).length := by
    rw [← he, List.length_append, List.length_append, hs]
    unfold l
    omega
  obtain ⟨k,hk,hu,c,d,hcd,hpfx⟩ := square_descent hm n a.length hn hi
  have heq : s <+: (square (word n)).drop a.length := by
    rw [square, ← he, List.append_assoc a, List.append_assoc a, List.drop_left]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  refine ⟨k,hk,hu,c,d,hcd,prefix_of_both hpfx heq ?_⟩
  have ht := word_mono (show k ≤ m+5 by omega)
  rw [hcd, List.length_append] at ht
  rw [square, List.length_append, List.length_append, hs]
  unfold l
  omega


def val (VA VB : ℝ) (letter : Bool) : ℝ := if letter then VA else VB

def product (VA VB t E : ℝ) (s : List Bool) : Mat :=
  (s.map (fun c => site ((E - val VA VB c)/t))).prod

theorem product_append (VA VB t E : ℝ) (a b : List Bool) :
    product VA VB t E (a ++ b) = product VA VB t E a * product VA VB t E b := by
  simp [product]

theorem product_word (VA VB t E : ℝ) : ∀ n, product VA VB t E (word n) = transfer VA VB t E n
  | 0 => by simp [word, product, transfer, block, val]
  | 1 => by simp [word, product, transfer, block, val]
  | n+2 => by
    rw [word_step, product_append, product_word VA VB t E (n+1), product_word VA VB t E n]
    rfl

theorem rotate_trace (VA VB t E : ℝ) {n : ℕ} {a b : List Bool} (h : word n = a ++ b) :
    (product VA VB t E (b ++ a)).trace = traceLevel VA VB t E n ∧
    (product VA VB t E (b ++ a)).det = 1 := by
  rw [product_append]
  have he := product_word VA VB t E n
  rw [h, product_append] at he
  constructor
  · rw [trace_mul_comm, he]
    rfl
  · rw [det_mul, mul_comm, ← det_mul, he]
    exact block_det _ _ _

def state (u : ℤ → ℝ) (z : ℤ) : Mat := !![u z, -u (z-1); 0, 0]

def Solves (VA VB t E : ℝ) (w : ℤ → Bool) (u : ℤ → ℝ) (base : ℤ) : Prop :=
  ∀ z : ℤ, base ≤ z → t * (u (z+1) + u (z-1)) + val VA VB (w z) * u z = E * u z

def Reads (w : ℤ → Bool) (z : ℤ) (s : List Bool) : Prop :=
  ∀ i : ℕ, ∀ hi : i < s.length, w (z + (i : ℤ)) = s[i]

theorem reads_pre {w : ℤ → Bool} {z : ℤ} {l : ℕ} {s : List Bool}
    (h : s <+: segment w z l) : Reads w z s := by
  intro i hi
  rw [h.getElem hi]
  simp [segment]

theorem state_step {VA VB t E : ℝ} {w : ℤ → Bool} {u : ℤ → ℝ}
    {z : ℤ} (ht : t ≠ 0)
    (hu : t * (u (z+1) + u (z-1)) + val VA VB (w z) * u z = E * u z) :
    state u (z+1) = state u z * site ((E-val VA VB (w z))/t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [state, site]
  field_simp
  linarith only [hu]

theorem state_product {VA VB t E : ℝ} {w : ℤ → Bool} {u : ℤ → ℝ}
    {base : ℤ} (ht : t ≠ 0) (hu : Solves VA VB t E w u base) {s : List Bool} {z : ℤ}
    (hz : base ≤ z) (hs : Reads w z s) :
    state u (z + (s.length : ℤ)) = state u z * product VA VB t E s := by
  induction s generalizing z with
  | nil => simp [product]
  | cons a b ih =>
    have ha : w z = a := by simpa using hs 0 (by simp)
    have hb : Reads w (z+1) b := by
      intro i hi
      have h := hs (i+1) (by simpa using hi)
      rw [show z+1+(i:ℤ) = z+((i+1 : ℕ):ℤ) by omega]
      exact h
    rw [show z + (((a::b).length : ℕ):ℤ) = z+1+(b.length:ℤ) by simp; ring,
        ih (by omega) hb, state_step ht (hu z hz), ha]
    simp [product, mul_assoc]

theorem cayley {M : Mat} (hm : M.det = 1) : M * M + 1 = M.trace • M := by
  rw [det_fin_two] at hm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;> nlinarith only [hm]

theorem repetition {VA VB t E : ℝ} {w : ℤ → Bool} {u : ℤ → ℝ} {z : ℤ} {s : List Bool}
    {base : ℤ} (ht : t ≠ 0) (hu : Solves VA VB t E w u base) (hz : base ≤ z)
    (hs : Reads w z (square s))
    (hm : (product VA VB t E s).det = 1) :
    u (z + (s.length : ℤ) + (s.length : ℤ)) + u z =
      (product VA VB t E s).trace * u (z + (s.length : ℤ)) := by
  have ha : Reads w z s := by
    intro i hi
    rw [hs i (by simp [square]; omega)]
    simp [square, hi]
  have h1 := state_product ht hu hz ha
  have h2 := state_product ht hu hz hs
  rw [square, product_append, List.length_append, Nat.cast_add, ← add_assoc] at h2
  have hx := congrArg (fun A : Mat => state u z * A) (cayley hm)
  simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← h1, ← h2] at hx
  exact congrArg (fun A : Mat => A 0 0) hx

theorem no_decay {VA VB t E : ℝ} {w : ℤ → Bool} {u : ℤ → ℝ}
    (ht : t ≠ 0) (hw : InHull w) (he : E ∈ boundedSet VA VB t)
    {base : ℤ} (hu : Solves VA VB t E w u base) (hd : Tendsto u atTop (𝓝 0)) :
    ∀ z : ℤ, base ≤ z → u z = 0 := by
  obtain ⟨C,hc⟩ := he
  have hC := (abs_nonneg _).trans (hc 0)
  intro z hz
  by_contra h
  let e := |u z| / (C+2)
  have h1 : 0 < C+2 := by linarith
  have hp : 0 < e := div_pos (abs_pos.mpr h) h1
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hd.abs.eventually (gt_mem_nhds (by simpa using hp : |(0:ℝ)| < e)))
  let m := (N-z).toNat + 3
  obtain ⟨k,hk,_,a,b,hkword,hs⟩ := hull_squares hw z m (by unfold m; omega)
  obtain ⟨htr,hdet⟩ := rotate_trace VA VB t E hkword
  have hr := repetition ht hu hz (reads_pre hs) hdet
  rw [htr] at hr
  let p : ℤ := (b ++ a).length
  have hp1 : N ≤ z+p := by
    have hl := word_long k
    rw [hkword, List.length_append] at hl
    unfold p m at *
    rw [List.length_append]
    omega
  have h2 : |u (z+p)| < e := hN _ hp1
  have hp0 : 0 ≤ p := Int.natCast_nonneg _
  have h3 : |u (z+p+p)| < e := hN _ (by omega)
  have hr1 : u z = traceLevel VA VB t E k * u (z+p) - u (z+p+p) := by
    unfold p
    linarith only [hr]
  have hx : |u z| ≤ C * e + e := by
    rw [hr1]
    exact (abs_sub _ _).trans (add_le_add (by
      rw [abs_mul]
      exact mul_le_mul (hc k) h2.le (abs_nonneg _) hC) h3.le)
  have he : e * (C+2) = |u z| := div_mul_cancel₀ _ h1.ne.symm
  linarith only [he,hx,hp]

open scoped ENNReal InnerProductSpace

abbrev Space := lp (fun _ : ℤ => ℂ) 2

local instance complexModule : Module ℂ Space := (lp.instNormedSpace (𝕜:=ℂ)).toModule

local instance realModule : Module ℝ Space := (lp.instNormedSpace (𝕜:=ℝ)).toModule

abbrev Op := Space →L[ℂ] Space

theorem sum_sq (u : Space) : Summable (fun j : ℤ => ‖u j‖ ^ (2:ℕ)) := by
  simpa using (lp.memℓp u).summable (by norm_num)

theorem sq_norm (u : Space) : ‖u‖ ^ 2 = ∑' j : ℤ, ‖u j‖ ^ (2:ℕ) := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num) u

def toSpace (f : ℤ → ℂ) (hf : Summable (fun j : ℤ => ‖f j‖ ^ (2:ℕ))) : Space :=
  ⟨f, memℓp_gen (by simpa using hf)⟩

def shiftVec (k : ℤ) (u : Space) : Space :=
  toSpace (fun j => u (j+k)) (by
    have h := (Equiv.addRight k).summable_iff (f := fun j => ‖u j‖ ^ (2:ℕ))
    exact h.mpr (sum_sq u))

theorem norm_translate (k : ℤ) (u : Space) : ‖shiftVec k u‖ ≤ 1 * ‖u‖ := by
  have h : ‖shiftVec k u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [sq_norm, sq_norm]
    exact (Equiv.addRight k).tsum_eq (fun j => ‖u j‖ ^ (2:ℕ))
  nlinarith [norm_nonneg u]

def shift (k : ℤ) : Op :=
  LinearMap.mkContinuous
    ({ toFun := shiftVec k
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Space →ₗ[ℂ] Space) 1 (norm_translate k)

theorem shift_apply (k : ℤ) (u : Space) (z : ℤ) : (shift k u) z = u (z+k) := rfl

theorem shift_bound (k : ℤ) : ‖shift k‖ ≤ 1 :=
  (shift k).opNorm_le_bound zero_le_one (norm_translate k)

def mask (w : ℤ → Bool) (u : Space) : Space :=
  toSpace (fun j => if w j then u j else 0)
    (Summable.of_nonneg_of_le (by intro i; positivity) (by
      intro i
      by_cases hw : w i <;> simp [hw]) (sum_sq u))

theorem norm_mask (w : ℤ → Bool) (u : Space) : ‖mask w u‖ ≤ 1 * ‖u‖ := by
  have h : ‖mask w u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [sq_norm, sq_norm]
    apply Summable.tsum_le_tsum _ (sum_sq _) (sum_sq _)
    intro j
    change ‖if w j then u j else (0:ℂ)‖ ^ 2 ≤ _
    split <;> simp
  nlinarith [norm_nonneg u]

def projector (w : ℤ → Bool) : Op :=
  LinearMap.mkContinuous
    ({ toFun := mask w
       map_add' := by
         intro u v
         apply lp.ext
         funext j
         change (if w j then u j + v j else (0:ℂ)) =
           (if w j then u j else 0) + (if w j then v j else 0)
         split <;> simp
       map_smul' := by
         intro r u
         apply lp.ext
         funext j
         change (if w j then r * u j else (0:ℂ)) = r * (if w j then u j else 0)
         split <;> simp } : Space →ₗ[ℂ] Space) 1 (norm_mask w)

theorem projector_apply (w : ℤ → Bool) (u : Space) (z : ℤ) :
    (projector w u) z = if w z then u z else 0 := rfl

def chain (VA VB t : ℝ) (w : ℤ → Bool) : Op :=
  t • (shift 1 + shift (-1)) + (VA - VB) • projector w + VB • (1 : Op)

theorem chain_apply (VA VB t : ℝ) (w : ℤ → Bool) (u : Space) (z : ℤ) :
    (chain VA VB t w u) z =
      t * (u (z+1) + u (z-1)) + val VA VB (w z) * u z := by
  simp only [chain, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    Complex.real_smul, shift_apply, projector_apply, val, sub_eq_add_neg, Complex.ofReal_add,
    Complex.ofReal_neg]
  split <;> ring

theorem inner_shift (k : ℤ) (u v : Space) : ⟪shift k u, v⟫_ℂ = ⟪u, shift (-k) v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← (Equiv.addRight k).tsum_eq
    (fun j => ⟪u j, (shift (-k) v) j⟫_ℂ)]
  simp [shift_apply]

theorem chain_self (VA VB t : ℝ) (w : ℤ → Bool) : IsSelfAdjoint (chain VA VB t w) := by
  have hp : IsSelfAdjoint (projector w) := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    change ⟪projector w u, v⟫_ℂ = ⟪u, projector w v⟫_ℂ
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro j
    rw [projector_apply, projector_apply]
    split <;> simp
  have hs : IsSelfAdjoint (shift 1 + shift (-1)) := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    change ⟪shift 1 u + shift (-1) u, v⟫_ℂ = ⟪u, shift 1 v + shift (-1) v⟫_ℂ
    rw [inner_add_left, inner_add_right, inner_shift, inner_shift, neg_neg, add_comm]
  exact (((show IsSelfAdjoint t from rfl).smul hs).add
    ((show IsSelfAdjoint (VA-VB) from rfl).smul hp)).add
    ((show IsSelfAdjoint VB from rfl).smul (show IsSelfAdjoint (1 : Op) from star_one _))

theorem tends_zero (u : Space) : Tendsto (fun j => u j) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := ((sum_sq u).tendsto_cofinite_zero.mono_left
    (atTop_le_cofinite : (atTop : Filter ℤ) ≤ cofinite)).sqrt
  simpa using h

theorem no_decay_complex {VA VB t E : ℝ} {w : ℤ → Bool} (ht : t ≠ 0) (hw : InHull w)
    (he : E ∈ boundedSet VA VB t) (u : Space) (b : ℤ)
    (hu : ∀ j, b ≤ j → (chain VA VB t w u) j = E * u j) :
    ∀ j, b ≤ j → u j = 0 := by
  have eq (j : ℤ) (hj : b ≤ j) := (chain_apply VA VB t w u j).symm.trans (hu j hj)
  have hr : Solves VA VB t E w (fun j => (u j).re) b := by
    intro j hj
    simpa using congrArg Complex.re (eq j hj)
  have hi : Solves VA VB t E w (fun j => (u j).im) b := by
    intro j hj
    simpa using congrArg Complex.im (eq j hj)
  have zr := no_decay ht hw he hr (by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp (tends_zero u))
  have zi := no_decay ht hw he hi (by
    simpa [Function.comp_def] using (Complex.continuous_im.tendsto 0).comp (tends_zero u))
  intro j hj
  exact Complex.ext (zr j hj) (zi j hj)

open scoped InnerProductSpace

def residual (A : Op) (E : ℝ) : Op := algebraMap ℝ Op E - A

theorem residual_apply (A : Op) (E : ℝ) (u : Space) (j : ℤ) :
    (residual A E u) j = E * u j - (A u) j := by
  simp [residual, Algebra.algebraMap_eq_smul_one, Complex.real_smul]

theorem residual_self {A : Op} (ha : IsSelfAdjoint A) (E : ℝ) :
    IsSelfAdjoint (residual A E) := by
  rw [residual, Algebra.algebraMap_eq_smul_one]
  exact ((show IsSelfAdjoint E from rfl).smul (show IsSelfAdjoint (1 : Op) from star_one _)).sub ha

theorem right_zero {VA VB t E : ℝ} {w : ℤ → Bool} (ht : t ≠ 0) (hw : InHull w)
    (he : E ∈ boundedSet VA VB t) (u : Space) (k : ℤ)
    (hu : ∀ j, k < j → (residual (chain VA VB t w) E u) j = 0) :
    ∀ j, k ≤ j → u j = 0 := by
  have h (j : ℤ) (hj : k+1 ≤ j) : (chain VA VB t w u) j = E * u j := by
    have h0 := hu j (by omega)
    rw [residual_apply] at h0
    exact (sub_eq_zero.mp h0).symm
  have hz := no_decay_complex ht hw he u (k+1) h
  intro j hj
  rcases eq_or_lt_of_le hj with hj|hj
  · subst j
    have h1 := h (k+1) le_rfl
    rw [chain_apply, hz (k+1) le_rfl, hz (k+1+1) (by omega), add_sub_cancel_right] at h1
    simpa [ht] using h1
  · exact hz j (by omega)

theorem bounded_subset_spectrum {VA VB t : ℝ} {w : ℤ → Bool} (ht : t ≠ 0) (hw : InHull w) :
    boundedSet VA VB t ⊆ spectrum ℝ (chain VA VB t w) := by
  intro E he
  by_contra hn
  let A := residual (chain VA VB t w) E
  obtain ⟨B,hb⟩ := (spectrum.notMem_iff.mp hn).exists_right_inv
  change A * B = 1 at hb
  let u (i : ℤ) := B (lp.single 2 i (1:ℂ))
  have hu (i : ℤ) : A (u i) = lp.single 2 i (1:ℂ) := by
    unfold u
    rw [← ContinuousLinearMap.mul_apply, hb, ContinuousLinearMap.one_apply]
  have hz (i : ℤ) := right_zero ht hw he (u i) i (by
    intro j hj
    change (A (u i)) j = 0
    rw [hu, lp.single_apply, Pi.single_eq_of_ne (ne_of_gt hj)])
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (residual_self (chain_self VA VB t w) E) (u 0) (u 1)
  change ⟪A (u 0), u 1⟫_ℂ = ⟪u 0, A (u 1)⟫_ℂ at hs
  rw [hu, hu, lp.inner_single_left, lp.inner_single_right, hz 0 1 (by decide)] at hs
  have hz0 : u 1 0 = 0 := by simpa [RCLike.inner_apply] using hs
  have h1 : (A (u 1)) 1 = 1 := by rw [hu, lp.single_apply_self]
  unfold A at h1
  rw [residual_apply, chain_apply, hz 1 1 le_rfl, hz 1 (1+1) (by decide), sub_self, hz0] at h1
  simp at h1

theorem no_kernel {VA VB t E : ℝ} {w : ℤ → Bool} (ht : t ≠ 0) (hw : InHull w)
    (he : E ∈ boundedSet VA VB t) (u : Space) (hu : residual (chain VA VB t w) E u = 0) :
    u = 0 := by
  apply lp.ext
  funext j
  exact right_zero ht hw he u j (by intro i _; rw [hu]; rfl) j le_rfl

abbrev PMat := Matrix (Fin 2) (Fin 2) ℝ[X]

def polyBlock (VA VB t : ℝ) : List Bool → PMat
  | [] => 1
  | c :: cs => !![line (val VA VB c) t, -1; 1, 0] * polyBlock VA VB t cs

theorem poly_eval (VA VB t E : ℝ) (s : List Bool) :
    (polyBlock VA VB t s).map (evalRingHom E) = product VA VB t E s := by
  induction s with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp [polyBlock, product]
  | cons c cs ih =>
    rw [polyBlock, Matrix.map_mul, ih]
    have h : (!![line (val VA VB c) t, -1; 1, 0] : PMat).map (evalRingHom E) =
        site ((E - val VA VB c)/t) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [site, line]
      ring
    rw [h]
    simp [product]

theorem poly_rotation (VA VB t : ℝ) {n : ℕ} {a b : List Bool} (h : word n = a ++ b) :
    (polyBlock VA VB t (b ++ a)).trace = tracePoly VA VB t n ∧
    (polyBlock VA VB t (b ++ a)).det = 1 := by
  constructor
  · apply Polynomial.funext
    intro E
    have hr := (rotate_trace VA VB t E h).1
    rw [← poly_eval, trace_fin_two] at hr
    rw [trace_eval, trace_fin_two, eval_add]
    exact hr
  · apply Polynomial.funext
    intro E
    have hr := (rotate_trace VA VB t E h).2
    rw [← poly_eval, det_fin_two] at hr
    rw [det_fin_two, eval_sub, eval_mul, eval_mul, eval_one]
    exact hr

def coor (A : Op) (u : Space) (j : ℤ) (P : ℝ[X]) : ℂ := (aeval A P u) j

theorem coor_add (A : Op) (u : Space) (j : ℤ) (P Q : ℝ[X]) :
    coor A u j (P+Q) = coor A u j P + coor A u j Q := by
  simp [coor]

theorem coor_neg (A : Op) (u : Space) (j : ℤ) (P : ℝ[X]) :
    coor A u j (-P) = -coor A u j P := by
  simp [coor]

theorem coor_step (VA VB t : ℝ) (ht : t ≠ 0) (w : ℤ → Bool) (u : Space) (j : ℤ) (P : ℝ[X]) :
    coor (chain VA VB t w) u j (line (val VA VB (w j)) t * P) =
      coor (chain VA VB t w) u (j+1) P + coor (chain VA VB t w) u (j-1) P := by
  simp only [coor, line, map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.sub_apply, Pi.smul_apply,
    Complex.real_smul, chain_apply, Complex.ofReal_div, Complex.ofReal_one]
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp
  ring

theorem coor_product (VA VB t : ℝ) (ht : t ≠ 0) {w : ℤ → Bool} (u : Space)
    {s : List Bool} {z : ℤ} (hs : Reads w z s) (P Q : ℝ[X]) :
    let c := coor (chain VA VB t w) u
    let M := polyBlock VA VB t s
    c (z+s.length) P - c (z+s.length-1) Q =
      c z (M 0 0 * P + M 0 1 * Q) - c (z-1) (M 1 0 * P + M 1 1 * Q) := by
  induction s generalizing z with
  | nil => simp [polyBlock]
  | cons a b ih =>
    have ha : w z = a := by simpa using hs 0 (by simp)
    have hb : Reads w (z+1) b := by
      intro i hi
      have h := hs (i+1) (by simpa using hi)
      rw [show z+1+(i:ℤ) = z+((i+1 : ℕ):ℤ) by omega]
      exact h
    let M := polyBlock VA VB t b
    let R := M 0 0 * P + M 0 1 * Q
    let S := M 1 0 * P + M 1 1 * Q
    have hp : polyBlock VA VB t (a :: b) 0 0 * P + polyBlock VA VB t (a :: b) 0 1 * Q =
        line (val VA VB (w z)) t * R + -S := by
      simp [polyBlock, R, S, M, Matrix.mul_apply, Fin.sum_univ_two, ha]
      ring
    have hq : polyBlock VA VB t (a :: b) 1 0 * P + polyBlock VA VB t (a :: b) 1 1 * Q = R := by
      simp [polyBlock, R, M, Matrix.mul_apply, Fin.sum_univ_two]
    dsimp only
    rw [show z + (((a::b).length : ℕ):ℤ) = z+1+(b.length:ℤ) by simp; ring,
      ih hb, add_sub_cancel_right, hp, hq, coor_add _ _ _ _ (-S), coor_step VA VB t ht, coor_neg]
    change coor _ u (z+1) R - coor _ u z S = _
    ring

theorem magic_at (VA VB t : ℝ) (ht : t ≠ 0) {w : ℤ → Bool} (u : Space) {s : List Bool}
    {z : ℤ} (hs : Reads w z s) (hb : Reads w (z-s.length) s)
    (hd : (polyBlock VA VB t s).det = 1) :
    coor (chain VA VB t w) u z (polyBlock VA VB t s).trace = u (z+s.length) + u (z-s.length) := by
  let M := polyBlock VA VB t s
  have hf := coor_product VA VB t ht u hs 1 0
  have hr := coor_product VA VB t ht u hb (M 1 1) (-M 1 0)
  have h1 : M 0 0 * M 1 1 + M 0 1 * -M 1 0 = 1 := by
    rw [mul_neg, ← sub_eq_add_neg, ← det_fin_two]
    exact hd
  have h0 : M 1 0 * M 1 1 + M 1 1 * -M 1 0 = 0 := by ring
  dsimp only at hf hr
  unfold M at h1 h0 hr
  rw [sub_add_cancel, h1, h0, coor_neg] at hr
  have zero (j : ℤ) : coor (chain VA VB t w) u j 0 = 0 := by simp [coor]
  have one (j : ℤ) : coor (chain VA VB t w) u j 1 = u j := by simp [coor]
  simp only [mul_zero, mul_one, add_zero, zero, one, sub_zero] at hf hr
  rw [trace_fin_two, coor_add, hf, ← hr]
  ring

def tiled (s : List Bool) (p z : ℤ) : Bool :=
  s[((z-p) % (s.length : ℤ)).toNat]!

theorem tiled_reads (s : List Bool) (p : ℤ) : Reads (tiled s p) p s := by
  intro i hi
  have hm : (p + i - p) % (s.length : ℤ) = i :=
    by rw [add_sub_cancel_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [tiled, hm, Int.toNat_natCast]
  simp [hi]

theorem tiled_period (s : List Bool) (p z : ℤ) :
    tiled s p (z - s.length) = tiled s p z := by
  simp only [tiled, show z - s.length - p = z - p - s.length by ring, Int.sub_emod_right]

theorem tiled_segment (s : List Bool) (hs : 0 < s.length) (p z : ℤ) :
    ∃ a b, s = a ++ b ∧ Reads (tiled s p) z (b ++ a) := by
  let k := ((z-p) % (s.length : ℤ)).toNat
  have hp : 0 < (s.length : ℤ) := by omega
  have hk : (k : ℤ) = (z-p) % (s.length : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne.symm)
  have hks : k < s.length := by have := Int.emod_lt_of_pos (z-p) hp; omega
  refine ⟨s.take k,s.drop k,(List.take_append_drop k s).symm,?_⟩
  intro i hi
  have hi' := hi
  rw [List.length_append, List.length_drop, List.length_take] at hi'
  have hi0 : i < s.length := by omega
  have hm : (z + i - p) % (s.length : ℤ) = ((k : ℤ) + i) % (s.length : ℤ) := by
    rw [hk, Int.emod_add_emod]
    congr 1
    ring
  unfold tiled
  rw [hm]
  by_cases h : i < (s.drop k).length
  · rw [List.getElem_append_left h, List.getElem_drop]
    rw [List.length_drop] at h
    rw [Int.emod_eq_of_lt (by omega) (by omega), show ((k:ℤ)+i).toNat = k+i by omega]
    simp [show k+i < s.length by omega]
  · rw [List.getElem_append_right (le_of_not_gt h), List.getElem_take]
    have hd := List.length_drop (i:=k) (l:=s)
    rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega),
      show ((k:ℤ)+i-s.length).toNat = i - (s.drop k).length by omega]
    simp [show i - (s.length - k) < s.length by omega]

theorem periodic_magic (VA VB t : ℝ) (ht : t ≠ 0) (n : ℕ) (p : ℤ) :
    aeval (chain VA VB t (tiled (word n) p)) (tracePoly VA VB t n) =
      shift (word n).length + shift (-(word n).length : ℤ) := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext z
  have hw : 0 < (word n).length := by rw [word_length]; exact Nat.fib_pos.mpr (by omega)
  obtain ⟨a,b,he,hs⟩ := tiled_segment (word n) hw p z
  have hl : (b ++ a).length = (word n).length := by
    rw [he, List.length_append, List.length_append, add_comm]
  have hb : Reads (tiled (word n) p) (z-(b ++ a).length) (b ++ a) := by
    intro i hi
    rw [hl, show z - (word n).length + i = z + i - (word n).length by ring, tiled_period]
    exact hs i hi
  obtain ⟨htr,hd⟩ := poly_rotation VA VB t he
  have hx := magic_at VA VB t ht u hs hb hd
  rw [htr, hl, sub_eq_add_neg] at hx
  exact hx

theorem periodic_bound (VA VB t : ℝ) (ht : t ≠ 0) (n : ℕ) (p : ℤ) (E : ℝ)
    (he : E ∈ spectrum ℝ (chain VA VB t (tiled (word n) p))) :
    |traceLevel VA VB t E n| ≤ 2 := by
  have h := norm_apply_le_norm_cfc (fun x => (tracePoly VA VB t n).eval x)
    (chain VA VB t (tiled (word n) p)) he (by fun_prop) (chain_self _ _ _ _)
  dsimp only at h
  rw [Real.norm_eq_abs, trace_eval, cfc_polynomial _ _ (chain_self _ _ _ _),
    periodic_magic VA VB t ht] at h
  exact (h.trans (norm_add_le _ _)).trans
    ((add_le_add (shift_bound _) (shift_bound _)).trans (by norm_num))

theorem periodic_match {w : ℤ → Bool} (hw : InHull w) (N : ℕ) (s : Finset ℤ) :
    ∃ n ≥ N, ∃ p, ∀ j ∈ s, tiled (word n) p j = w j := by
  obtain ⟨a,ha⟩ := s.finite_toSet.bddBelow
  obtain ⟨b,hb⟩ := s.finite_toSet.bddAbove
  let l := (b-a).toNat + (word N).length + 1
  obtain ⟨n,hn⟩ := hw a l
  have hl := hn.length_le
  rw [segment_length] at hl
  have hN : N ≤ n := by
    by_contra! h
    have hx := word_mono h.le
    unfold l at hl
    omega
  obtain ⟨u,v,hu⟩ := hn
  refine ⟨n,hN,a-u.length,?_⟩
  intro j hj
  have ha' := ha hj
  have hb' := hb hj
  let i := (j-a).toNat
  have hi : i < (segment w a l).length := by
    rw [segment_length]
    unfold i l
    omega
  have hk : u.length + i < (word n).length := by
    rw [← hu, List.length_append, List.length_append]
    omega
  have he := tiled_reads (word n) (a-u.length) (u.length+i) hk
  rw [show a - u.length + ((u.length+i:ℕ):ℤ) = j by unfold i; omega] at he
  rw [he]
  have hc : (word n)[u.length+i] = (segment w a l)[i] := by
    simp only [← hu]
    rw [List.getElem_append_left (by rw [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    simp
  rw [hc]
  simp only [segment, List.getElem_ofFn, show a + (i:ℤ) = j by unfold i; omega]

def invariant (a b c : ℝ) := a^2 + b^2 + c^2 - a*b*c

theorem trace_invariant (VA VB t E : ℝ) (n : ℕ) :
    invariant (traceLevel VA VB t E n) (traceLevel VA VB t E (n+1))
      (traceLevel VA VB t E (n+2)) = 4 + ((VA-VB)/t)^2 := by
  induction n with
  | zero => simp [invariant, traceLevel, transfer, block, site, trace_fin_two]; ring
  | succ n ih =>
    rw [trace_rec, ← ih]
    unfold invariant
    ring

theorem invariant_bound {a b c K : ℝ} (ha : |a| ≤ 2) (hc : |c| ≤ 2)
    (he : invariant a b c = 4 + K^2) : |b| ≤ 6 + K^2 := by
  have h : a*b*c ≤ 4 * |b| := calc
    _ ≤ |a*b*c| := le_abs_self _
    _ = |a| * |b| * |c| := by rw [abs_mul,abs_mul]
    _ ≤ 2 * |b| * 2 := mul_le_mul (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) hc
      (abs_nonneg _) (by positivity)
    _ = _ := by ring
  unfold invariant at he
  by_contra! hb
  nlinarith only [h,he,hb,sq_nonneg K, sq_nonneg a, sq_nonneg c, sq_abs b,
    mul_pos (show 0 < |b|-6 by nlinarith only [hb,sq_nonneg K])
      (show 0 < |b|-4 by nlinarith only [hb,sq_nonneg K])]

theorem adjacent_escape {VA VB t E : ℝ} (hn : E ∉ boundedSet VA VB t) :
    ∃ n, 2 < |traceLevel VA VB t E n| ∧ 2 < |traceLevel VA VB t E (n+1)| := by
  by_contra! h
  apply hn
  refine ⟨max |traceLevel VA VB t E 0| (6 + ((VA-VB)/t)^2),?_⟩
  rintro (_|n)
  · exact le_max_left _ _
  apply le_max_of_le_right
  by_cases hb : 2 < |traceLevel VA VB t E (n+1)|
  · have ha : |traceLevel VA VB t E n| ≤ 2 := le_of_not_gt fun hh => hb.not_ge (h n hh)
    exact invariant_bound ha (h (n+1) hb) (trace_invariant VA VB t E n)
  · exact (le_of_not_gt hb).trans (by nlinarith [sq_nonneg ((VA-VB)/t)])

theorem always_escape {VA VB t E : ℝ} {n : ℕ} (ha : 2 < |traceLevel VA VB t E n|)
    (hb : 2 < |traceLevel VA VB t E (n+1)|) {m : ℕ} (hm : n ≤ m) :
    2 < |traceLevel VA VB t E m| ∧ 2 < |traceLevel VA VB t E (m+1)| := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨ha,hb⟩
  | succ m _ ih =>
    refine ⟨ih.2,?_⟩
    linarith only [ih.1,ih.2,escape_step VA VB t E m ih.1 ih.2]

theorem periodic_gap {VA VB t E : ℝ} (ht : t ≠ 0) (hn : E ∉ boundedSet VA VB t) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℤ,
      ∀ x ∈ spectrum ℝ (chain VA VB t (tiled (word n) p)), δ ≤ |E-x| := by
  obtain ⟨N,ha,hb⟩ := adjacent_escape hn
  have hs (n : ℕ) : IsOpen {x : ℝ | 2 < |traceLevel VA VB t x n|} := by
    simp only [← trace_eval]
    exact isOpen_lt continuous_const (by fun_prop)
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ((hs N).inter (hs (N+1))) E ⟨ha,hb⟩
  refine ⟨δ,hδ,N,?_⟩
  intro n hN p x hx
  by_contra! h
  have hd' : x ∈ Metric.ball E δ := by rw [Metric.mem_ball, dist_comm, Real.dist_eq]; exact h
  obtain ⟨h1,h2⟩ := hd hd'
  exact (always_escape h1 h2 hN).1.not_ge (periodic_bound VA VB t ht n p x hx)

theorem residual_cfc {A : Op} (ha : IsSelfAdjoint A) (E : ℝ) :
    cfc (fun x => E-x) A = residual A E := by
  unfold residual
  exact (cfc_sub (fun _ => E) id A).trans (by rw [cfc_const E A ha, cfc_id ℝ A ha])

theorem gap_inequality {A : Op} (ha : IsSelfAdjoint A) {δ E : ℝ} (hd : 0 < δ)
    (hg : ∀ x ∈ spectrum ℝ A, δ ≤ |E-x|) (u : Space) :
    ‖u‖ ≤ δ⁻¹ * ‖residual A E u‖ := by
  let f := fun x : ℝ => (E-x)⁻¹
  have hp (x : ℝ) (hx : x ∈ spectrum ℝ A) : E-x ≠ 0 := abs_pos.mp (hd.trans_le (hg x hx))
  have hf : ContinuousOn f (spectrum ℝ A) :=
    (show ContinuousOn (fun x => E-x) (spectrum ℝ A) by fun_prop).inv₀ hp
  have h1 : cfc f A * residual A E = 1 := by
    rw [← residual_cfc ha, ← cfc_mul f _ A hf, ← cfc_one ℝ A ha]
    apply cfc_congr
    intro x hx
    exact inv_mul_cancel₀ (hp x hx)
  have hb : ‖cfc f A‖ ≤ δ⁻¹ := by
    apply norm_cfc_le (by positivity)
    intro x hx
    rw [Real.norm_eq_abs, show f x = (E-x)⁻¹ from rfl, abs_inv]
    simpa [one_div] using one_div_le_one_div_of_le hd (hg x hx)
  have h := (cfc f A).le_of_opNorm_le hb (residual A E u)
  rwa [← ContinuousLinearMap.mul_apply, h1, ContinuousLinearMap.one_apply] at h

theorem gap_finite {VA VB t E δ : ℝ} {w : ℤ → Bool} (hw : InHull w) (hd : 0 < δ) {N : ℕ}
    (hg : ∀ n ≥ N, ∀ p : ℤ, ∀ x ∈ spectrum ℝ (chain VA VB t (tiled (word n) p)), δ ≤ |E-x|)
    (u : Space) (s : Finset ℤ) (hu : ∀ j ∉ s, u j = 0) :
    ‖u‖ ≤ δ⁻¹ * ‖residual (chain VA VB t w) E u‖ := by
  obtain ⟨n,hn,p,hp⟩ := periodic_match hw N s
  have he : residual (chain VA VB t w) E u =
      residual (chain VA VB t (tiled (word n) p)) E u := by
    apply lp.ext
    funext j
    rw [residual_apply, residual_apply, chain_apply, chain_apply]
    by_cases hj : j ∈ s
    · rw [hp j hj]
    · simp only [hu j hj, mul_zero]
  rw [he]
  exact gap_inequality (chain_self _ _ _ _) hd (hg n hn p) u

theorem gap_all {VA VB t E δ : ℝ} {w : ℤ → Bool} (hw : InHull w) (hd : 0 < δ) {N : ℕ}
    (hg : ∀ n ≥ N, ∀ p : ℤ, ∀ x ∈ spectrum ℝ (chain VA VB t (tiled (word n) p)), δ ≤ |E-x|)
    (u : Space) : ‖u‖ ≤ δ⁻¹ * ‖residual (chain VA VB t w) E u‖ := by
  let A := residual (chain VA VB t w) E
  let U := fun s : Finset ℤ => ∑ j ∈ s, (lp.single 2 j (u j) : Space)
  have hU : Tendsto U atTop (𝓝 u) := lp.hasSum_single (by norm_num) u
  apply le_of_tendsto_of_tendsto hU.norm
    (((A.continuous.tendsto _).comp hU).norm.const_mul δ⁻¹)
  refine Eventually.of_forall fun s => gap_finite hw hd hg (U s) s ?_
  intro j hj
  simp only [U, lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k hk
  rw [lp.single_apply, Pi.single_eq_of_ne (by rintro rfl; contradiction)]

open scoped CompactlySupported

def tent (E ε x : ℝ) : ℝ := max 0 (1 - |x-E| / ε)

theorem tent_cont (E ε : ℝ) : Continuous (tent E ε) := by unfold tent; fun_prop

theorem tent_self (E ε : ℝ) : tent E ε E = 1 := by simp [tent]

section tentFacts

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem cfc_factor (T : W →L[ℂ] W) (hT : IsSelfAdjoint T) (E ε : ℝ) :
    cfc (fun x => (x - E) * tent E ε x) T =
      (T - algebraMap ℝ (W →L[ℂ] W) E) * cfc (tent E ε) T := by
  rw [cfc_mul (fun x => x - E) (tent E ε) T (by fun_prop) (tent_cont E ε).continuousOn,
    show cfc (fun x => x-E) T = T - algebraMap ℝ (W →L[ℂ] W) E from
      (cfc_sub id (fun _ => E) T).trans (by rw [cfc_id ℝ T hT, cfc_const E T hT])]

theorem tent_nonneg (E0 ε x : ℝ) : 0 ≤ tent E0 ε x := le_max_left _ _

theorem tent_le_one (E0 : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) : tent E0 ε x ≤ 1 := by
  unfold tent
  apply max_le zero_le_one
  have h : 0 ≤ |x - E0| / ε := by positivity
  linarith

theorem tent_mono (E0 : ℝ) {ε ε' : ℝ} (hε' : 0 < ε') (h : ε' ≤ ε) (x : ℝ) : tent E0 ε' x ≤ tent E0 ε x := by
  unfold tent
  apply max_le_max le_rfl
  have h1 : |x - E0| / ε ≤ |x - E0| / ε' := div_le_div_of_nonneg_left (abs_nonneg _) hε' h
  linarith

theorem tent_zero_of_far (E0 : ℝ) {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : ε ≤ |x - E0|) : tent E0 ε x = 0 := by
  unfold tent
  apply max_eq_left
  rw [sub_nonpos, one_le_div hε]
  exact hx

theorem tent_hasCompactSupport (E0 : ℝ) {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (tent E0 ε) :=
  HasCompactSupport.intro (isCompact_closedBall E0 ε) (fun x hx => tent_zero_of_far E0 hε (by
    rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hx
    exact hx.le))

def tentC (E0 : ℝ) {ε : ℝ} (hε : 0 < ε) : C_c(ℝ, ℝ) :=
  ⟨⟨tent E0 ε, tent_cont E0 ε⟩, tent_hasCompactSupport E0 hε⟩

theorem norm_cfc_shift_tent_le (T : W →L[ℂ] W) (E0 : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖cfc (fun x => (x - E0) * tent E0 ε x) T‖ ≤ ε := by
  refine norm_cfc_le hε.le (fun x _ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tent_nonneg E0 ε x)]
  by_cases hx : |x - E0| ≤ ε
  · calc |x - E0| * tent E0 ε x ≤ ε * 1 := mul_le_mul hx (tent_le_one E0 hε x) (tent_nonneg _ _ _) hε.le
      _ = ε := mul_one _
  · push_neg at hx
    rw [tent_zero_of_far E0 hε hx.le, mul_zero]
    exact hε.le

end tentFacts

theorem peak_one {A : Op} (ha : IsSelfAdjoint A) {E : ℝ} (he : E ∈ spectrum ℝ A) (ε : ℝ) :
    1 ≤ ‖cfc (tent E ε) A‖ := by
  have h := norm_apply_le_norm_cfc (tent E ε) A he (tent_cont E ε).continuousOn ha
  rwa [tent_self, norm_one] at h

theorem peak_small {A : Op} (ha : IsSelfAdjoint A) (E : ℝ) {ε : ℝ} (hp : 0 < ε) :
    ‖residual A E * cfc (tent E ε) A‖ ≤ ε := by
  rw [residual, ← neg_sub A, neg_mul, norm_neg, ← cfc_factor A ha]
  exact norm_cfc_shift_tent_le A E hp

theorem spectrum_eq {VA VB t : ℝ} {w : ℤ → Bool} (ht : t ≠ 0) (hw : InHull w) :
    spectrum ℝ (chain VA VB t w) = boundedSet VA VB t := by
  refine Subset.antisymm ?_ (bounded_subset_spectrum ht hw)
  intro E he
  by_contra hn
  obtain ⟨δ,hd,N,hg⟩ := periodic_gap ht hn
  let A := chain VA VB t w
  let B := cfc (tent E (δ/2)) A
  have ha := chain_self VA VB t w
  have hp : ‖residual A E * B‖ ≤ δ/2 := peak_small ha E (half_pos hd)
  have hB : ‖B‖ ≤ δ⁻¹ * (δ/2) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    rw [mul_assoc]
    refine (gap_all hw hd hg (B u)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (residual A E * B).le_of_opNorm_le hp u
  have h1 : 1 ≤ δ⁻¹ * (δ/2) := (peak_one ha he _).trans hB
  rw [← mul_div_assoc, inv_mul_cancel₀ hd.ne.symm] at h1
  norm_num at h1

theorem spectrum_complex {VA VB t : ℝ} {w : ℤ → Bool} (ht : t ≠ 0) (hw : InHull w) :
    spectrum ℂ (chain VA VB t w) = Complex.ofReal '' boundedSet VA VB t := by
  rw [← spectrum_eq ht hw]
  exact (chain_self VA VB t w).spectrumRestricts.algebraMap_image.symm

theorem no_eigenvalue {VA VB t : ℝ} {w : ℤ → Bool} (ht : t ≠ 0) (hw : InHull w)
    (c : ℂ) (u : Space) (h : chain VA VB t w u = c • u) : u = 0 := by
  by_contra hn
  have hc : c ∈ spectrum ℂ (chain VA VB t w) := by
    rw [spectrum.mem_iff]
    intro hh
    obtain ⟨B,hb⟩ := hh.exists_left_inv
    have he := congrArg (fun A : Op => A u) hb
    simp [h] at he
    exact hn he.symm
  rw [spectrum_complex ht hw] at hc
  obtain ⟨E,hE,rfl⟩ := hc
  apply hn
  apply no_kernel ht hw hE
  rw [residual, ContinuousLinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, h, Complex.coe_smul, sub_self]

theorem spectrum_perfect {A : Op} (ha : IsSelfAdjoint A)
    (hn : ∀ (c : ℂ) (u : Space), A u = c • u → u = 0) : Perfect (spectrum ℝ A) := by
  refine ⟨spectrum.isClosed A,?_⟩
  intro E he
  rw [accPt_iff_frequently]
  by_contra h
  have hh : ∀ᶠ x in 𝓝 E, ¬(x ≠ E ∧ x ∈ spectrum ℝ A) := not_frequently.mp h
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp hh
  have hz : (A - algebraMap ℝ Op E) * cfc (tent E ε) A = 0 := by
    rw [← cfc_factor A ha, ← cfc_zero ℝ A]
    apply cfc_congr
    intro x hx
    change (x-E)*tent E ε x = 0
    rcases eq_or_ne x E with rfl|hne
    · simp
    · have hd : ε ≤ |x-E| :=
        le_of_not_gt fun hl => hb (by rwa [Real.dist_eq]) ⟨hne,hx⟩
      rw [tent_zero_of_far E hε hd, mul_zero]
  have hv : cfc (tent E ε) A = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply hn (E:ℂ)
    have hu := congrArg (fun B : Op => B u) hz
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.zero_apply, sub_eq_zero] at hu
    rw [Complex.coe_smul]
    exact hu
  have h1 := peak_one ha he ε
  rw [hv,norm_zero] at h1
  exact one_pos.not_ge h1

theorem null_disconnected {S : Set ℝ} (hs : volume S = 0) : IsTotallyDisconnected S := by
  intro T ht hc
  have order {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) : b ≤ a := by
    have h0 := measure_mono_null ((hc.Icc_subset ha hb).trans ht) hs
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
    exact sub_nonpos.mp h0
  exact fun _ ha _ hb => le_antisymm (order hb ha) (order ha hb)

def IsCantorSet (S : Set ℝ) : Prop :=
  S.Nonempty ∧ IsCompact S ∧ Perfect S ∧ IsTotallyDisconnected S

theorem null_spectrum {VA VB t : ℝ} {w : ℤ → Bool} (ht : t ≠ 0) (hv : VA ≠ VB) (hw : InHull w) :
    volume (spectrum ℝ (chain VA VB t w)) = 0 := by
  rw [spectrum_eq ht hw]
  exact zeroMeasureTraces VA VB t ht hv

theorem cantor_spectrum {VA VB t : ℝ} {w : ℤ → Bool} (ht : t ≠ 0) (hv : VA ≠ VB) (hw : InHull w) :
    IsCantorSet (spectrum ℝ (chain VA VB t w)) := by
  have ha := chain_self VA VB t w
  haveI : Nontrivial Space := by
    refine ⟨lp.single 2 (0:ℤ) (1:ℂ),0,?_⟩
    intro h
    have hx := congrArg (fun u : Space => u 0) h
    simp at hx
  exact ⟨ha.spectrum_nonempty, spectrum.isCompact _, spectrum_perfect ha (no_eigenvalue ht hw),
    null_disconnected (null_spectrum ht hv hw)⟩

theorem hull_nonempty : ∃ w : ℤ → Bool, InHull w := by
  let v := fun k : ℕ => tiled (word (2*k)) (-(k:ℤ))
  obtain ⟨w,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq (x := v) (fun _ => mem_univ _)
  refine ⟨w,?_⟩
  intro z l
  have hs : ∀ᶠ n in atTop, ∀ i : Fin l, v (φ n) (z + i.val) = w (z + i.val) := by
    apply Filter.eventually_all.mpr
    intro i
    have hh := tendsto_pi_nhds.mp ht (z+i.val)
    have hh' : ∀ᶠ x in 𝓝 (w (z+i.val)), x = w (z+i.val) := by simp [nhds_discrete]
    exact hh.eventually hh'
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop (z.natAbs + l)).and hs).exists
  let k := φ n
  let p := (z+k).toNat
  have hkn : n ≤ k := hφ.id_le n
  have hp : (p:ℤ) = z + k := by unfold p; omega
  have hlen : p + l ≤ (word (2*k)).length := by have := word_long (2*k); omega
  have eq : segment w z l = ((word (2*k)).drop p).take l := by
    apply List.ext_getElem
    · rw [segment_length, List.length_take, List.length_drop]
      omega
    intro i hi hj
    have hil : i < l := by rwa [segment_length] at hi
    rw [List.getElem_take, List.getElem_drop]
    simp only [segment, List.getElem_ofFn]
    have hx := tiled_reads (word (2*k)) (-(k:ℤ)) (p+i) (by omega)
    rw [show -(k:ℤ) + ((p+i:ℕ):ℤ) = z+i by omega] at hx
    exact (he ⟨i,hil⟩).symm.trans hx
  refine ⟨2*k,?_⟩
  rw [eq]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

section spectralMeasures

open scoped InnerProductSpace CompactlySupported

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem re_inner_cfc_nonneg (T : W →L[ℂ] W) (φ : W) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ (⟪φ, cfc f T φ⟫_ℂ).re := by
  have h : 0 ≤ cfc f T := cfc_nonneg (fun x _ => hf x)
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp h).re_inner_nonneg_right φ

def specFunctional (T : W →L[ℂ] W) (φ : W) : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => (⟪φ, cfc (fun x => f x) T φ⟫_ℂ).re
      map_add' := fun f g => by
        have h : cfc (fun x => (f + g) x) T = cfc (fun x => f x) T + cfc (fun x => g x) T := by
          have h1 := cfc_add (a := T) (fun x => f x) (fun x => g x) f.continuous.continuousOn
            g.continuous.continuousOn
          simpa using h1
        rw [h, ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re]
      map_smul' := fun c f => by
        have h : cfc (fun x => (c • f) x) T = c • cfc (fun x => f x) T := by
          have h1 := cfc_smul (a := T) c (fun x => f x) f.continuous.continuousOn
          simpa using h1
        rw [h]
        simp }
    (fun f hf => re_inner_cfc_nonneg T φ _ (fun x => by simpa using hf x))

theorem specFunctional_apply (T : W →L[ℂ] W) (φ : W) (f : C_c(ℝ, ℝ)) :
    specFunctional T φ f = (⟪φ, cfc (fun x => f x) T φ⟫_ℂ).re := rfl

def specMeasure (T : W →L[ℂ] W) (φ : W) : Measure ℝ := RealRMK.rieszMeasure (specFunctional T φ)

theorem integral_specMeasure (T : W →L[ℂ] W) (φ : W) (f : C_c(ℝ, ℝ)) :
    ∫ x, f x ∂(specMeasure T φ) = (⟪φ, cfc (fun x => f x) T φ⟫_ℂ).re :=
  RealRMK.integral_rieszMeasure (specFunctional T φ) f

theorem specMeasure_compl_spectrum (T : W →L[ℂ] W) (φ : W) : specMeasure T φ (spectrum ℝ T)ᶜ = 0 := by
  have hopen : IsOpen (spectrum ℝ T)ᶜ := (spectrum.isClosed T).isOpen_compl
  have hreg : (specMeasure T φ).Regular := RealRMK.regular_rieszMeasure _
  rw [hopen.measure_eq_iSup_isCompact]
  simp only [ENNReal.iSup_eq_zero]
  intro K hKU hK
  obtain ⟨f, hf1, hf0, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact hK (spectrum.isClosed T)
    (Set.disjoint_left.mpr fun x hx hxs => hKU hx hxs)
  have h1 := RealRMK.rieszMeasure_le_of_eq_one (specFunctional T φ) (f := ⟨f, hfc⟩)
    (fun x => (hf01 x).1) hK (fun x hx => hf1 hx)
  have h2 : specFunctional T φ ⟨f, hfc⟩ = 0 := by
    rw [specFunctional_apply]
    have h3 : cfc (fun x => (⟨f, hfc⟩ : C_c(ℝ, ℝ)) x) T = 0 :=
      (cfc_congr (g := fun _ => (0 : ℝ)) (a := T) (fun x hx => by simpa using hf0 hx)).trans
        (cfc_const_zero ℝ T)
    rw [h3]
    simp
  rw [h2, ENNReal.ofReal_zero] at h1
  exact le_antisymm h1 (zero_le _)

theorem specMeasure_singular (T : W →L[ℂ] W) (φ : W) (hnull : volume (spectrum ℝ T) = 0) :
    specMeasure T φ ⟂ₘ (volume : Measure ℝ) :=
  ⟨(spectrum ℝ T)ᶜ, (spectrum.isClosed T).measurableSet.compl, specMeasure_compl_spectrum T φ,
    by rwa [compl_compl]⟩

theorem specMeasure_univ (T : W →L[ℂ] W) (hT : IsSelfAdjoint T) (φ : W) :
    specMeasure T φ Set.univ = ENNReal.ofReal (‖φ‖ ^ 2) := by
  obtain ⟨f, hf1, -, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact (spectrum.isCompact (𝕜 := ℝ) T)
    isClosed_empty (Set.disjoint_empty _)
  have hval : specFunctional T φ ⟨f, hfc⟩ = ‖φ‖ ^ 2 := by
    rw [specFunctional_apply]
    have h3 : cfc (fun x => (⟨f, hfc⟩ : C_c(ℝ, ℝ)) x) T = 1 :=
      (cfc_congr (g := fun _ => (1 : ℝ)) (a := T) (fun x hx => by simpa using hf1 hx)).trans
        (cfc_const_one ℝ T)
    rw [h3, ContinuousLinearMap.one_apply]
    have h4 := inner_self_eq_norm_sq (𝕜 := ℂ) φ
    simpa using h4
  have hle : specMeasure T φ (spectrum ℝ T) ≤ ENNReal.ofReal (‖φ‖ ^ 2) := by
    have h1 := RealRMK.rieszMeasure_le_of_eq_one (specFunctional T φ) (f := ⟨f, hfc⟩)
      (fun x => (hf01 x).1) (spectrum.isCompact (𝕜 := ℝ) T) (fun x hx => hf1 hx)
    rwa [hval] at h1
  have hge : ENNReal.ofReal (‖φ‖ ^ 2) ≤ specMeasure T φ Set.univ := by
    have h1 := RealRMK.le_rieszMeasure_tsupport_subset (specFunctional T φ) (f := ⟨f, hfc⟩)
      (fun x => ⟨(hf01 x).1, (hf01 x).2⟩) (Set.subset_univ _)
    rwa [hval] at h1
  refine le_antisymm ?_ hge
  calc specMeasure T φ Set.univ
      ≤ specMeasure T φ (spectrum ℝ T) + specMeasure T φ (spectrum ℝ T)ᶜ := by
        rw [← Set.union_compl_self (spectrum ℝ T)]
        exact measure_union_le _ _
    _ = specMeasure T φ (spectrum ℝ T) := by rw [specMeasure_compl_spectrum, add_zero]
    _ ≤ ENNReal.ofReal (‖φ‖ ^ 2) := hle

theorem no_ac_vector (T : W →L[ℂ] W) (hT : IsSelfAdjoint T) (hnull : volume (spectrum ℝ T) = 0) (φ : W)
    (hac : specMeasure T φ ≪ (volume : Measure ℝ)) : φ = 0 := by
  have h0 := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac (specMeasure_singular T φ hnull)
  have h1 := specMeasure_univ T hT φ
  rw [h0] at h1
  have h2 : ‖φ‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp (by simpa using h1.symm)
  have h3 : ‖φ‖ = 0 := by nlinarith [norm_nonneg φ]
  exact norm_eq_zero.mp h3

theorem tent_quad (T : W →L[ℂ] W) (φ : W) (E0 : ℝ) {ε ε' : ℝ} (hε' : 0 < ε') (h : ε' ≤ ε) :
    ‖cfc (tent E0 ε) T φ - cfc (tent E0 ε') T φ‖ ^ 2
      ≤ (⟪φ, cfc (tent E0 ε) T φ⟫_ℂ).re - (⟪φ, cfc (tent E0 ε') T φ⟫_ℂ).re := by
  have hε : 0 < ε := lt_of_lt_of_le hε' h
  have hc := tent_cont E0 ε
  have hc' := tent_cont E0 ε'
  have hAeq : cfc (fun x => tent E0 ε x - tent E0 ε' x) T = cfc (tent E0 ε) T - cfc (tent E0 ε') T :=
    cfc_sub (tent E0 ε) (tent E0 ε') T
  have hAA : cfc (fun x => (tent E0 ε x - tent E0 ε' x) * (tent E0 ε x - tent E0 ε' x)) T
      = cfc (fun x => tent E0 ε x - tent E0 ε' x) T * cfc (fun x => tent E0 ε x - tent E0 ε' x) T :=
    cfc_mul (fun x => tent E0 ε x - tent E0 ε' x) (fun x => tent E0 ε x - tent E0 ε' x) T
  have hle : cfc (fun x => (tent E0 ε x - tent E0 ε' x) * (tent E0 ε x - tent E0 ε' x)) T
      ≤ cfc (fun x => tent E0 ε x - tent E0 ε' x) T := by
    refine cfc_mono (fun x _ => ?_)
    have h0 : 0 ≤ tent E0 ε x - tent E0 ε' x := sub_nonneg.mpr (tent_mono E0 hε' h x)
    have h1 : tent E0 ε x - tent E0 ε' x ≤ 1 := by linarith [tent_le_one E0 hε x, tent_nonneg E0 ε' x]
    nlinarith
  rw [hAA] at hle
  generalize cfc (fun x => tent E0 ε x - tent E0 ε' x) T = A at hAeq hle
  have hpos := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr hle)).re_inner_nonneg_right φ
  have hsa : IsSelfAdjoint A := by rw [hAeq]; exact IsSelfAdjoint.cfc.sub IsSelfAdjoint.cfc
  have hsym : ⟪A φ, A φ⟫_ℂ = ⟪φ, A (A φ)⟫_ℂ := hsa.isSymmetric φ (A φ)
  have hnorm : (⟪A φ, A φ⟫_ℂ).re = ‖A φ‖ ^ 2 := by
    have h4 := inner_self_eq_norm_sq (𝕜 := ℂ) (A φ)
    simpa using h4
  have hpos' : 0 ≤ (⟪φ, A φ⟫_ℂ).re - (⟪φ, A (A φ)⟫_ℂ).re := by
    simpa [inner_sub_right] using hpos
  have hAφ : A φ = cfc (tent E0 ε) T φ - cfc (tent E0 ε') T φ := by rw [hAeq]; rfl
  rw [← hsym, hnorm] at hpos'
  rw [← hAφ, ← Complex.sub_re, ← inner_sub_right, ← hAφ]
  linarith

theorem specMeasure_singleton_eq_zero (T : W →L[ℂ] W) (hT : IsSelfAdjoint T)
    (hno : ∀ (c : ℂ) (ψ : W), T ψ = c • ψ → ψ = 0) (φ : W) (E0 : ℝ) : specMeasure T φ {E0} = 0 := by
  have hεpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hεanti : ∀ k m : ℕ, k ≤ m → (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := fun k m hkm => by
    apply one_div_le_one_div_of_le (by positivity)
    have : (k : ℝ) ≤ m := by exact_mod_cast hkm
    linarith
  have hεlim : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hquad : ∀ k m : ℕ, k ≤ m →
      ‖cfc (tent E0 (1 / ((k : ℝ) + 1))) T φ - cfc (tent E0 (1 / ((m : ℝ) + 1))) T φ‖ ^ 2
        ≤ (⟪φ, cfc (tent E0 (1 / ((k : ℝ) + 1))) T φ⟫_ℂ).re
          - (⟪φ, cfc (tent E0 (1 / ((m : ℝ) + 1))) T φ⟫_ℂ).re :=
    fun k m hkm => tent_quad T φ E0 (hεpos m) (hεanti k m hkm)
  have hqnn : ∀ k : ℕ, 0 ≤ (⟪φ, cfc (tent E0 (1 / ((k : ℝ) + 1))) T φ⟫_ℂ).re :=
    fun k => re_inner_cfc_nonneg T φ _ (tent_nonneg E0 _)
  have hle : ∀ k : ℕ, specMeasure T φ {E0}
      ≤ ENNReal.ofReal ((⟪φ, cfc (tent E0 (1 / ((k : ℝ) + 1))) T φ⟫_ℂ).re) := fun k =>
    RealRMK.rieszMeasure_le_of_eq_one (specFunctional T φ) (f := tentC E0 (hεpos k))
      (fun x => tent_nonneg _ _ x) (isCompact_singleton (x := E0))
      (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact tent_self E0 _)
  have hshift : ∀ k : ℕ, ‖T (cfc (tent E0 (1 / ((k : ℝ) + 1))) T φ)
      - (E0 : ℂ) • cfc (tent E0 (1 / ((k : ℝ) + 1))) T φ‖ ≤ 1 / ((k : ℝ) + 1) * ‖φ‖ := fun k => by
    have e : T (cfc (tent E0 (1 / ((k : ℝ) + 1))) T φ) - (E0 : ℂ) • cfc (tent E0 (1 / ((k : ℝ) + 1))) T φ
        = cfc (fun x => (x - E0) * tent E0 (1 / ((k : ℝ) + 1)) x) T φ := by
      rw [cfc_factor T hT E0 (1 / ((k : ℝ) + 1))]
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
        Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
        Complex.coe_smul]
    rw [e]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_cfc_shift_tent_le T E0 (hεpos k)) (norm_nonneg _))
  generalize hP : (fun k : ℕ => cfc (tent E0 (1 / ((k : ℝ) + 1))) T φ) = ψs at *
  have hP' : ∀ k : ℕ, cfc (tent E0 (1 / ((k : ℝ) + 1))) T φ = ψs k := fun k => congrFun hP k
  simp only [hP'] at hquad hqnn hle hshift
  have hqanti : Antitone fun k : ℕ => (⟪φ, ψs k⟫_ℂ).re := fun k m hkm => by
    have h1 := hquad k m hkm
    have h2 := sq_nonneg ‖ψs k - ψs m‖
    show (⟪φ, ψs m⟫_ℂ).re ≤ (⟪φ, ψs k⟫_ℂ).re
    linarith
  have hbdd : BddBelow (Set.range fun k : ℕ => (⟪φ, ψs k⟫_ℂ).re) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hqnn k⟩
  have hqlim := tendsto_atTop_ciInf hqanti hbdd
  have hcauchy : CauchySeq ψs := by
    refine cauchySeq_of_le_tendsto_0
      (fun N : ℕ => Real.sqrt ((⟪φ, ψs N⟫_ℂ).re - ⨅ k : ℕ, (⟪φ, ψs k⟫_ℂ).re)) ?_ ?_
    · intro n m N hn hm
      have key : ∀ a b : ℕ, N ≤ a → a ≤ b →
          dist (ψs a) (ψs b) ≤ Real.sqrt ((⟪φ, ψs N⟫_ℂ).re - ⨅ k : ℕ, (⟪φ, ψs k⟫_ℂ).re) := by
        intro a b hNa hab
        have h1 := hquad a b hab
        have h2 : (⟪φ, ψs a⟫_ℂ).re ≤ (⟪φ, ψs N⟫_ℂ).re := hqanti hNa
        have h3 : (⨅ k : ℕ, (⟪φ, ψs k⟫_ℂ).re) ≤ (⟪φ, ψs b⟫_ℂ).re := ciInf_le hbdd b
        have h4 : ‖ψs a - ψs b‖ ^ 2 ≤ (⟪φ, ψs N⟫_ℂ).re - ⨅ k : ℕ, (⟪φ, ψs k⟫_ℂ).re := by linarith
        have h5 := Real.abs_le_sqrt h4
        rwa [abs_of_nonneg (norm_nonneg _), ← dist_eq_norm] at h5
      rcases le_total n m with hnm | hmn
      · exact key n m hn hnm
      · rw [dist_comm]
        exact key m n hm hmn
    · have h1 := hqlim.sub_const (⨅ k : ℕ, (⟪φ, ψs k⟫_ℂ).re)
      rw [sub_self] at h1
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      exact h2
  obtain ⟨ψ, hψ⟩ := cauchySeq_tendsto_of_complete hcauchy
  have heig : T ψ = (E0 : ℂ) • ψ := by
    have h1 : Filter.Tendsto (fun k => T (ψs k) - (E0 : ℂ) • ψs k) Filter.atTop (nhds (T ψ - (E0 : ℂ) • ψ)) :=
      ((T.continuous.tendsto ψ).comp hψ).sub (hψ.const_smul _)
    have h2 : Filter.Tendsto (fun k => T (ψs k) - (E0 : ℂ) • ψs k) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h3 := hεlim.mul_const ‖φ‖
      rw [zero_mul] at h3
      exact squeeze_zero (fun _ => norm_nonneg _) hshift h3
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  have hψ0 : ψ = 0 := hno _ ψ heig
  have hq0 : Filter.Tendsto (fun k : ℕ => (⟪φ, ψs k⟫_ℂ).re) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => ⟪φ, ψs k⟫_ℂ) Filter.atTop (nhds ⟪φ, ψ⟫_ℂ) :=
      (Filter.Tendsto.inner tendsto_const_nhds hψ)
    have h2 := (Complex.continuous_re.tendsto _).comp h1
    rw [hψ0, inner_zero_right, Complex.zero_re] at h2
    exact h2
  have hlim0 : Filter.Tendsto (fun k : ℕ => ENNReal.ofReal ((⟪φ, ψs k⟫_ℂ).re)) Filter.atTop (nhds 0) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp hq0
    rw [ENNReal.ofReal_zero] at h1
    exact h1
  exact le_antisymm (ge_of_tendsto' hlim0 hle) (zero_le _)

end spectralMeasures

open scoped InnerProductSpace CompactlySupported

def PureSingularContinuous (A : Op) : Prop :=
  (∀ (c : ℂ) (u : Space), A u = c • u → u = 0) ∧
  ∀ u : Space,
    (∀ f : C_c(ℝ, ℝ), ∫ x, f x ∂(specMeasure A u) = (⟪u, cfc (fun x => f x) A u⟫_ℂ).re) ∧
    specMeasure A u univ = ENNReal.ofReal (‖u‖ ^ 2) ∧
    specMeasure A u (spectrum ℝ A)ᶜ = 0 ∧
    (∀ E : ℝ, specMeasure A u {E} = 0) ∧
    specMeasure A u ⟂ₘ (volume : Measure ℝ) ∧
    (specMeasure A u ≪ (volume : Measure ℝ) → u = 0)

theorem singular_continuous {VA VB t : ℝ} {w : ℤ → Bool}
    (ht : t ≠ 0) (hv : VA ≠ VB) (hw : InHull w) :
    PureSingularContinuous (chain VA VB t w) := by
  let A := chain VA VB t w
  have ha : IsSelfAdjoint A := chain_self _ _ _ _
  have hnull : volume (spectrum ℝ A) = 0 := null_spectrum ht hv hw
  have hno : ∀ (c : ℂ) (u : Space), A u = c • u → u = 0 := no_eigenvalue ht hw
  exact ⟨hno, fun u => ⟨integral_specMeasure A u, specMeasure_univ A ha u,
    specMeasure_compl_spectrum A u, specMeasure_singleton_eq_zero A ha hno u,
    specMeasure_singular A u hnull, no_ac_vector A ha hnull u⟩⟩

theorem fibonacci_spectrum (VA VB t : ℝ) (ht : t ≠ 0) (hv : VA ≠ VB) :
    (∃ w, InHull w) ∧
    (∀ E : ℝ, ∀ n : ℕ, invariant (traceLevel VA VB t E n) (traceLevel VA VB t E (n+1))
      (traceLevel VA VB t E (n+2)) = 4 + ((VA-VB)/t)^2) ∧
    0 < ((VA-VB)/t)^2 ∧
    ∀ w : ℤ → Bool, InHull w →
      IsSelfAdjoint (chain VA VB t w) ∧
      spectrum ℂ (chain VA VB t w) = Complex.ofReal '' boundedSet VA VB t ∧
      spectrum ℝ (chain VA VB t w) = boundedSet VA VB t ∧
      volume (spectrum ℝ (chain VA VB t w)) = 0 ∧
      IsCantorSet (spectrum ℝ (chain VA VB t w)) ∧
      PureSingularContinuous (chain VA VB t w) :=
  ⟨hull_nonempty, trace_invariant VA VB t, sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hv) ht),
    fun w hw => ⟨chain_self VA VB t w, spectrum_complex ht hw, spectrum_eq ht hw,
    null_spectrum ht hv hw, cantor_spectrum ht hv hw, singular_continuous ht hv hw⟩⟩

end W35E.Fibonacci

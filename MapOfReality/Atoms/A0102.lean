import Mathlib

/-!
| Square | Catalog sentence (verbatim) | Headline theorems |
|---|---|---|
| A-0102 | "Derive Racah's tensor-operator algebra for atomic matrix elements between coupled states." | `cg_factorial`, `reduced_classifies`, `complex_wigner_eckart`, `sixJ_factorial`, `nineJ_factorial`, `sixJ_orthogonal`, `nineJ_orthogonal`, `sequentialMatrix_six`, `tensorMatrix_nine`, `spherical_adjoint` |
-/

noncomputable section

namespace W35A0102

open Finset

section Recoupling
variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def Ortho [DecidableEq ι] (A : ι → κ → ℝ) : Prop :=
  ∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0

def compose (A : ι → κ → ℝ) (B : κ → μ → ℝ) (i : ι) (k : μ) := ∑ j, A i j * B j k

def kron (A : ι → κ → ℝ) (B : μ → ν → ℝ) (i : ι × μ) (k : κ × ν) :=
  A i.1 k.1 * B i.2 k.2

theorem Ortho.dual [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℝ}
    (ha : Ortho A) (hc : Fintype.card ι = Fintype.card κ) :
    Ortho (fun k i => A i k) := by
  let e := Fintype.equivOfCardEq hc
  let M : Matrix ι ι ℝ := Matrix.of (fun i j => A i (e j))
  have h : M * M.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact (e.sum_comp (fun k => A i k * A j k)).trans (ha i j)
  have h' := mul_eq_one_comm.mp h
  intro k l
  obtain ⟨i, rfl⟩ := e.surjective k
  obtain ⟨j, rfl⟩ := e.surjective l
  simp only [Equiv.apply_eq_iff_eq]
  simpa only [Matrix.mul_apply, Matrix.one_apply, M, Matrix.of_apply, Matrix.transpose_apply]
    using congrArg (fun N : Matrix ι ι ℝ => N i j) h'

omit [Fintype ι] [Fintype ν] in
theorem compose_assoc (A : ι → κ → ℝ) (B : κ → μ → ℝ) (C : μ → ν → ℝ) :
    compose (compose A B) C = compose A (compose B C) := by
  funext i j
  simp only [compose, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

omit [Fintype ι] [Fintype μ] in
theorem compose_adjoint (A : ι → κ → ℝ) (B : κ → μ → ℝ) (i : ι) (j : μ) :
    compose A B i j = compose (fun k l => B l k) (fun k l => A l k) j i := by
  unfold compose
  apply Finset.sum_congr rfl
  intros
  exact mul_comm _ _

omit [Fintype ι] in
theorem Ortho.compose [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℝ} {B : κ → μ → ℝ}
    (ha : Ortho A) (hb : Ortho B) : Ortho (W35A0102.compose A B) := by
  intro i j
  change W35A0102.compose (W35A0102.compose A B) (fun k l => W35A0102.compose A B l k) i j = _
  have h : (fun k l => W35A0102.compose A B l k) =
      W35A0102.compose (fun k l => B l k) (fun k l => A l k) := by
    funext k l
    exact compose_adjoint A B l k
  rw [h, compose_assoc, ← compose_assoc B]
  have ht : W35A0102.compose B (fun k l => B l k) = fun k l => if k = l then (1 : ℝ) else 0 :=
    funext fun k => funext fun l => hb k l
  rw [ht]
  simpa [W35A0102.compose] using ha i j

omit [Fintype ι] [Fintype μ] in
theorem Ortho.kron [DecidableEq ι] [DecidableEq μ] {A : ι → κ → ℝ} {B : μ → ν → ℝ}
    (ha : Ortho A) (hb : Ortho B) : Ortho (W35A0102.kron A B) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ u, A i u * A k u) * ∑ v, B j v * B l v := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      exact mul_mul_mul_comm _ _ _ _
    _ = _ := by
      rw [ha, hb]
      by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

def overlap (A : ι → κ → ℝ) (B : μ → κ → ℝ) :=
  compose A (fun k j => B j k)

omit [Fintype ι] in
theorem recouple [DecidableEq κ] (A : ι → κ → ℝ) (B : μ → κ → ℝ)
    (hb : Ortho (fun k i => B i k)) : compose (overlap A B) B = A := by
  unfold overlap
  rw [compose_assoc]
  have ht : compose (fun k i => B i k) B = fun k l => if k = l then (1 : ℝ) else 0 :=
    funext fun k => funext fun l => hb k l
  rw [ht]
  funext i j
  simp [compose]

omit [Fintype ι] [Fintype ν] in
theorem overlap_trans [DecidableEq κ] (A : ι → κ → ℝ) (B : μ → κ → ℝ) (C : ν → κ → ℝ)
    (hb : Ortho (fun k i => B i k)) : compose (overlap A B) (overlap B C) = overlap A C := by
  change compose (overlap A B) (compose B _) = _
  rw [← compose_assoc, recouple A B hb]
  rfl

end Recoupling

abbrev State := ℕ → ℕ → ℝ

def Box (a b : ℕ) (x : State) := ∀ i j, a < i ∨ b < j → x i j = 0

def Grade (n : ℕ) (x : State) := ∀ i j, i+j ≠ n → x i j = 0

def low (a i : ℕ) (x : ℕ → ℝ) :=
  if i = 0 then 0 else ((a : ℝ) + 1 - i) * x (i-1)

def down (a b : ℕ) (x : State) : State :=
  fun i j => low a i (fun t => x t j) + low b j (x i)

def up (x : State) : State :=
  fun i j => (i+1 : ℝ) * x (i+1) j + (j+1 : ℝ) * x i (j+1)

def top (r : ℕ) : State :=
  fun i j => if i+j = r then (-1 : ℝ)^i * r.choose i else 0

def desc (a b r : ℕ) : ℕ → State
  | 0 => top r
  | n+1 => down a b (desc a b r n)

theorem down_scalar (a b : ℕ) (x : State) (c : ℝ) :
    down a b (c • x) = c • down a b x := by
  funext i j
  simp only [down, low, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem up_top (r : ℕ) : up (top r) = 0 := by
  funext i j
  by_cases h : i+j+1 = r
  · have hc : (r.choose (i+1) : ℝ) * (i+1 : ℝ) = r.choose i * (j+1 : ℝ) := by
      exact_mod_cast (Nat.choose_succ_right_eq r i).trans
        (congrArg (r.choose i * ·) (show r-i = j+1 by omega))
    simp only [up, top, if_pos (show i+1+j = r by omega), if_pos (show i+(j+1) = r by omega),
      pow_succ, Pi.zero_apply]
    linear_combination -(-1 : ℝ)^i * hc
  · simp [up, top, show i+1+j ≠ r by omega, show i+(j+1) ≠ r by omega]

theorem grade_desc (a b r n : ℕ) : Grade (r+n) (desc a b r n) := by
  induction n with
  | zero =>
    intro i j h
    simp [desc, top, show i+j ≠ r by omega]
  | succ n ih =>
    intro i j h
    simp only [desc, down, low]
    have hz : ∀ i' j', i'+j'+1 = i+j → desc a b r n i' j' = 0 :=
      fun i' j' h' => ih i' j' (by omega)
    split_ifs <;> try rw [hz (i-1) j (by omega)]
    all_goals try rw [hz i (j-1) (by omega)]
    all_goals ring

theorem box_desc {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b) (n : ℕ) :
    Box a b (desc a b r n) := by
  induction n with
  | zero =>
    intro i j h
    simp [desc, top, show i+j ≠ r by omega]
  | succ n ih =>
    intro i j h
    rw [desc, down]
    have hl : low a i (fun t => desc a b r n t j) = 0 := by
      by_cases he : i = a+1
      · simp [low, he]
      simp [low, ih (i-1) j (by omega)]
    have hr : low b j (desc a b r n i) = 0 := by
      by_cases he : j = b+1
      · simp [low, he]
      simp [low, ih i (j-1) (by omega)]
    rw [hl, hr, add_zero]

theorem up_down (a b : ℕ) (x : State) (i j : ℕ) :
    up (down a b x) i j = down a b (up x) i j +
      ((a:ℝ)+b-2*((i:ℝ)+j)) * x i j := by
  cases i <;> cases j <;> simp [down, up, low] <;> ring

def ladder (a b r n : ℕ) : ℝ := (n+1 : ℝ) * ((a:ℝ)+b-2*r-n)

theorem raise_desc (a b r n : ℕ) :
    up (desc a b r (n+1)) = ladder a b r n • desc a b r n := by
  induction n with
  | zero =>
    funext i j
    change up (down a b (top r)) i j = (ladder a b r 0 • top r) i j
    rw [up_down, up_top]
    simp [down, low, ladder, top]
    split
    · subst r
      push_cast
      ring
    ring
  | succ n ih =>
    funext i j
    change up (down a b (desc a b r (n+1))) i j = _
    rw [up_down, ih, down_scalar]
    change ladder a b r n * desc a b r (n+1) i j + _ =
      ladder a b r (n+1) * desc a b r (n+1) i j
    by_cases h : i+j = r+(n+1)
    · have h' : (i:ℝ)+j = r+(n+1:ℝ) := by exact_mod_cast h
      rw [h']
      unfold ladder
      push_cast
      ring
    · rw [grade_desc a b r (n+1) i j h]
      ring

def wt (a i : ℕ) : ℝ := (i.factorial : ℝ) * (a-i).factorial

theorem wt_pos (a i : ℕ) : 0 < wt a i := by
  unfold wt
  exact mul_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)

theorem wt_next {a i : ℕ} (h : i < a) :
    wt a (i+1) * ((a:ℝ)+1-(i+1:ℝ)) = wt a i * (i+1:ℝ) := by
  have he : (a-i).factorial = (a-i)*(a-(i+1)).factorial := by
    have h' : a-i = a-(i+1)+1 := by omega
    conv => lhs; arg 1; rw [h']
    rw [Nat.factorial_succ, ← h']
  unfold wt
  rw [he, Nat.factorial_succ]
  push_cast [Nat.cast_sub h.le]
  ring

theorem low_adjoint (a : ℕ) (x y : ℕ → ℝ) (hy : y (a+1) = 0) (c : ℝ) :
    (∑ i ∈ range (a+1), (c * wt a i) * low a i x * y i) =
      ∑ i ∈ range (a+1), (c * wt a i) * x i * ((i+1:ℝ) * y (i+1)) := by
  rw [sum_range_succ']
  conv => rhs; rw [sum_range_succ]
  simp only [hy, mul_zero, zero_mul, low, if_true, add_zero, Nat.succ_ne_zero, if_false,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  refine sum_congr rfl fun i hi => ?_
  linear_combination c * x i * y (i+1) * wt_next (mem_range.mp hi : i < a)

def pair (a b : ℕ) (x y : State) : ℝ :=
  ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), (wt a i * wt b j) * x i j * y i j

theorem pair_comm (a b : ℕ) (x y : State) : pair a b x y = pair a b y x := by
  unfold pair
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem pair_adjoint {a b : ℕ} (x y : State) (hy : Box a b y) :
    pair a b (down a b x) y = pair a b x (up y) := by
  have splitLow (a b c d : ℝ) : a * (b+c) * d = a*b*d + a*c*d := by ring
  simp only [pair, down, up, splitLow]
  simp only [mul_add, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    conv => rhs; rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simpa only [mul_comm (wt b j)] using low_adjoint a (fun i => x i j) (fun i => y i j)
      (hy (a+1) j (Or.inl (by omega))) (wt b j)
  · refine sum_congr rfl fun i _ => ?_
    exact low_adjoint b (x i) (y i) (hy i (b+1) (Or.inr (by omega))) (wt a i)

theorem pair_scalar (a b : ℕ) (x y : State) (c : ℝ) :
    pair a b x (c • y) = c * pair a b x y := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem lower_both {a b r s : ℕ} (ha : s ≤ a) (hb : s ≤ b) (n m : ℕ) :
    pair a b (desc a b r (n+1)) (desc a b s (m+1)) =
      ladder a b s m * pair a b (desc a b r n) (desc a b s m) := by
  exact (pair_adjoint (desc a b r n) (desc a b s (m+1)) (box_desc ha hb _)).trans
    (by rw [raise_desc, pair_scalar])

theorem pair_top {a b r s : ℕ} (ha : s ≤ a) (hb : s ≤ b) (n : ℕ) :
    pair a b (desc a b r (n+1)) (desc a b s 0) = 0 := by
  exact (pair_adjoint (desc a b r n) (desc a b s 0) (box_desc ha hb _)).trans
    (by rw [desc, up_top]; simp [pair])

theorem pair_other {a b r s : ℕ} (hr : r ≤ min a b) (hs : s ≤ min a b)
    (n m : ℕ) (h : r ≠ s ∨ n ≠ m) :
    pair a b (desc a b r n) (desc a b s m) = 0 := by
  obtain ⟨hra, hrb⟩ := le_min_iff.mp hr
  obtain ⟨hsa, hsb⟩ := le_min_iff.mp hs
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      unfold pair
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      by_cases he : i+j = r
      · rw [grade_desc a b s 0 i j (by omega), mul_zero]
      · rw [grade_desc a b r 0 i j (by omega), mul_zero, zero_mul]
    | succ m => rw [pair_comm, pair_top hra hrb]
  | succ n ih =>
    cases m with
    | zero => exact pair_top hsa hsb n
    | succ m => rw [lower_both hsa hsb, ih m (by omega), mul_zero]

def sq (a b r n : ℕ) := pair a b (desc a b r n) (desc a b r n)

theorem sq_pos {a b r : ℕ} (hr : r ≤ min a b) {n : ℕ} (hn : n ≤ a+b-2*r) :
    0 < sq a b r n := by
  obtain ⟨ha, hb⟩ := le_min_iff.mp hr
  induction n with
  | zero =>
    unfold sq pair
    have nn (i j : ℕ) : 0 ≤ wt a i * wt b j * desc a b r 0 i j * desc a b r 0 i j :=
      by rw [mul_assoc]; exact mul_nonneg (mul_pos (wt_pos a i) (wt_pos b j)).le (mul_self_nonneg _)
    refine sum_pos' (fun i _ => sum_nonneg fun j _ => nn i j)
      ⟨0, by simp, sum_pos' (fun j _ => nn 0 j) ⟨r, mem_range.mpr (by omega), ?_⟩⟩
    simpa [desc, top] using mul_pos (wt_pos a 0) (wt_pos b r)
  | succ n ih =>
    unfold sq
    rw [lower_both ha hb]
    refine mul_pos ?_ (ih (by omega))
    unfold ladder
    have he : (2 : ℝ)*r+n < (a:ℝ)+b := by exact_mod_cast (show 2*r+n < a+b by omega)
    exact mul_pos (by positivity) (by linarith)

abbrev Uncoupled (a b : ℕ) := Fin (a+1) × Fin (b+1)
abbrev Coupled (a b : ℕ) := Σ r : Fin (min a b + 1), Fin (a+b-2*r.val+1)

theorem card_sum (s k : ℕ) (h : 2*k ≤ s) :
    (∑ i ∈ range (k+1), (s - 2*i + 1)) = (k+1)*(s-k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih (by omega)]
    have he : s - 2*(k+1) + k + 1 = s - (k+1) := by omega
    have hf : s - (k+1) + 1 = s - k := by omega
    rw [← hf, ← he]
    ring

theorem card_coupled (a b : ℕ) :
    Fintype.card (Coupled a b) = Fintype.card (Uncoupled a b) := by
  simp only [Coupled, Uncoupled, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun r => a+b-2*r+1), card_sum _ _ (by omega)]
  rcases le_total a b with h | h
  · rw [min_eq_left h, Nat.add_sub_cancel_left]
  · rw [min_eq_right h, Nat.add_sub_cancel, mul_comm]

def cg (a b : ℕ) (p : Coupled a b) (v : Uncoupled a b) : ℝ :=
  Real.sqrt (wt a v.1 * wt b v.2) * desc a b p.1 p.2 v.1 v.2 /
    Real.sqrt (sq a b p.1 p.2)

theorem cg_pair (a b : ℕ) (p q : Coupled a b) :
    ∑ v, cg a b p v * cg a b q v =
      pair a b (desc a b p.1 p.2) (desc a b q.1 q.2) /
        (Real.sqrt (sq a b p.1 p.2) * Real.sqrt (sq a b q.1 q.2)) := by
  rw [Fintype.sum_prod_type]
  simp only [pair, sum_div]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  unfold cg
  dsimp only
  rw [div_mul_div_comm, mul_mul_mul_comm, Real.mul_self_sqrt (mul_pos (wt_pos _ _) (wt_pos _ _)).le]
  ring

theorem cg_rows (a b : ℕ) (p q : Coupled a b) :
    ∑ v, cg a b p v * cg a b q v = if p=q then 1 else 0 := by
  rw [cg_pair]
  by_cases h : p=q
  · subst q
    have hpos := sq_pos (a := a) (b := b) (r := p.1.val) (n := p.2.val)
      (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)
    rw [if_pos rfl, Real.mul_self_sqrt hpos.le]
    exact div_self hpos.ne'
  · have hh : p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val := by
      rcases p with ⟨r,n⟩
      rcases q with ⟨s,m⟩
      simp only
      by_contra! hh
      have he := Fin.ext hh.1
      subst s
      exact h (congrArg (Sigma.mk r) (Fin.ext hh.2))
    rw [if_neg h, pair_other (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ q.1.isLt)
      _ _ hh, zero_div]

def scale (c n : ℕ) : ℝ := (n.factorial : ℝ) * c.descFactorial n

theorem scale_pos {c n : ℕ} (h : n ≤ c) : 0 < scale c n := by
  unfold scale
  exact mul_pos (by exact_mod_cast Nat.factorial_pos n)
    (by exact_mod_cast Nat.descFactorial_pos.mpr h)

theorem norm_formula {a b c r n : ℕ} (hr : r ≤ min a b) (hc : a+b = c+2*r)
    (hn : n ≤ c+1) : sq a b r n = scale c n * sq a b r 0 := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    have hs : sq a b r (n+1) = ladder a b r n * sq a b r n :=
      lower_both (le_min_iff.mp hr).1 (le_min_iff.mp hr).2 n n
    rw [hs, ih (by omega)]
    have he : (a:ℝ)+b = c+2*(r:ℝ) := by exact_mod_cast hc
    unfold ladder scale
    rw [he, Nat.descFactorial_succ, Nat.factorial_succ]
    push_cast [Nat.cast_sub (by omega : n ≤ c)]
    ring

theorem pair_zero {a b : ℕ} {x : State} (hx : Box a b x) (h : pair a b x x = 0) : x = 0 := by
  have nn (i j : ℕ) : 0 ≤ wt a i * wt b j * x i j * x i j := by
    rw [mul_assoc]
    exact mul_nonneg (mul_pos (wt_pos a i) (wt_pos b j)).le (mul_self_nonneg _)
  funext i j
  by_cases hb : a < i ∨ b < j
  · exact hx i j hb
  unfold pair at h
  have hi := (sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg fun j _ => nn i j)).mp h i (mem_range.mpr (by omega))
  have hj := (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp hi j (mem_range.mpr (by omega))
  rw [mul_assoc] at hj
  exact (mul_self_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left
    (mul_pos (wt_pos a i) (wt_pos b j)).ne'))

theorem desc_tail {a b c r : ℕ} (hr : r ≤ min a b) (hc : a+b = c+2*r) :
    desc a b r (c+1) = 0 := by
  refine pair_zero (box_desc (le_min_iff.mp hr).1 (le_min_iff.mp hr).2 _) ?_
  change sq a b r (c+1) = _
  rw [norm_formula hr hc le_rfl]
  simp [scale]

def Triangle (a b c : ℕ) : Prop := ∃ r ≤ min a b, a+b = c+2*r

structure Intertwines (a b c : ℕ) (T : ℕ → State) : Prop where
  support : Box a b (T 0)
  magnetic : ∀ i j, a+b ≠ c+2*(i+j) → T 0 i j = 0
  highest : up (T 0) = 0
  lowering : ∀ n, n < c → down a b (T n) = T (n+1)
  raising : ∀ n, n < c → up (T (n+1)) = ((n+1:ℝ) * ((c:ℝ)-n)) • T n
  lowest : down a b (T c) = 0

theorem desc_intertwines {a b c r : ℕ} (hr : r ≤ min a b) (hc : a+b = c+2*r) :
    Intertwines a b c (desc a b r) := by
  refine ⟨box_desc (le_min_iff.mp hr).1 (le_min_iff.mp hr).2 _, ?_, up_top r,
    fun _ _ => rfl, ?_, desc_tail hr hc⟩
  · exact fun i j h => grade_desc _ _ _ _ i j (by omega)
  · intro n _
    have he : (a:ℝ)+b = c+2*(r:ℝ) := by exact_mod_cast hc
    rw [raise_desc]
    unfold ladder
    rw [he, add_sub_cancel_right]

theorem highest_unique {x y : State} (hx : up x = 0) (hy : up y = 0)
    (h0 : ∀ j, x 0 j = y 0 j) : x = y := by
  funext i j
  induction i generalizing j with
  | zero => exact h0 j
  | succ i ih =>
    have he : (i+1:ℝ) ≠ 0 := by positivity
    have h1 := congrFun (congrFun hx i) j
    have h2 := congrFun (congrFun hy i) j
    simp only [up, Pi.zero_apply] at h1 h2
    rw [ih] at h1
    exact mul_left_cancel₀ he (add_right_cancel (h1.trans h2.symm))

theorem Intertwines.factor {a b c r : ℕ} {T : ℕ → State} (h : Intertwines a b c T)
    (hc : a+b = c+2*r) {n : ℕ} (hn : n ≤ c) :
    T n = T 0 0 r • desc a b r n := by
  induction n with
  | zero =>
    refine highest_unique h.highest ?_ ?_
    · funext i j
      have hh := congrFun (congrFun (up_top r) i) j
      simp only [up, Pi.zero_apply] at hh
      simp only [desc, up, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination T 0 0 r * hh
    · intro j
      by_cases e : j = r
      · subst j
        simp [desc, top]
      · simp [desc, top, e, h.magnetic 0 j (by omega)]
  | succ n ih =>
    rw [← h.lowering n (by omega), ih (by omega), down_scalar]
    rfl

theorem Intertwines.forbidden {a b c : ℕ} {T : ℕ → State} (h : Intertwines a b c T)
    (ht : ¬ Triangle a b c) {n : ℕ} (hn : n ≤ c) : T n = 0 := by
  by_cases he : ∃ r, a+b = c+2*r
  · obtain ⟨r, hr⟩ := he
    have hz : T 0 0 r = 0 := by
      by_cases e : r ≤ b
      · have hr' : a < r := by
          by_contra! hf
          exact ht ⟨r, le_min hf e, hr⟩
        have h0 := h.support r 0 (Or.inl hr')
        have ht' := congrFun (congrFun (h.factor hr (Nat.zero_le c)) r) 0
        simp only [h0, Pi.smul_apply, smul_eq_mul, desc, top, add_zero, if_true,
          Nat.choose_self, Nat.cast_one, mul_one] at ht'
        exact (mul_eq_zero.mp ht'.symm).resolve_right (by simp)
      exact h.support 0 r (Or.inr (by omega))
    rw [h.factor hr hn, hz, zero_smul]
  · induction n with
    | zero =>
      funext i j
      exact h.magnetic i j (fun heq => he ⟨_,heq⟩)
    | succ n ih =>
      rw [← h.lowering n (by omega), ih (by omega)]
      funext i j
      simp [down, low]

theorem intertwiner_iff_triangle (a b c : ℕ) :
    (∃ T, Intertwines a b c T ∧ T 0 ≠ 0) ↔ Triangle a b c := by
  constructor
  · rintro ⟨T,h,h0⟩
    by_contra h'
    exact h0 (h.forbidden h' (Nat.zero_le c))
  · rintro ⟨r,hr,hc⟩
    refine ⟨desc a b r, desc_intertwines hr hc, ?_⟩
    intro hz
    have h := congrFun (congrFun hz 0) r
    simp [desc, top] at h

def element (a b c : ℕ) (T : ℕ → State) (n : ℕ) (v : Uncoupled a b) : ℝ :=
  Real.sqrt (wt a v.1 * wt b v.2) * T n v.1 v.2 / Real.sqrt (scale c n)

def reduced (a b r : ℕ) (T : ℕ → State) := T 0 0 r * Real.sqrt (sq a b r 0)

theorem wigner_eckart {a b c : ℕ} {T : ℕ → State} (h : Intertwines a b c T)
    (p : Coupled a b) (hc : a+b = c+2*p.1.val) (v : Uncoupled a b) :
    element a b c T p.2 v = reduced a b p.1 T * cg a b p v := by
  have hn : p.2.val ≤ c := by have := p.2.isLt; omega
  have hr : p.1.val ≤ min a b := Nat.le_of_lt_succ p.1.isLt
  have hp := Real.sqrt_pos.mpr (sq_pos hr (Nat.zero_le _))
  have hs := Real.sqrt_pos.mpr (scale_pos hn)
  unfold element reduced cg
  rw [h.factor hc hn, norm_formula hr hc (hn.trans (Nat.le_succ _)),
    Real.sqrt_mul (scale_pos hn).le]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

def dx (a : ℕ) : Module.End ℝ State where
  toFun x i j := low a i (fun t => x t j)
  map_add' x y := by
    funext i j
    simp only [low, Pi.add_apply]
    split <;> ring
  map_smul' c x := by
    funext i j
    simp only [low, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split <;> ring

def dy (b : ℕ) : Module.End ℝ State where
  toFun x i j := low b j (x i)
  map_add' x y := by
    funext i j
    simp only [low, Pi.add_apply]
    split <;> ring
  map_smul' c x := by
    funext i j
    simp only [low, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split <;> ring

theorem dx_dy (a b : ℕ) : Commute (dx a) (dy b) := by
  show dx a * dy b = dy b * dx a
  apply LinearMap.ext
  intro x
  funext i j
  simp only [Module.End.mul_apply, dx, dy, LinearMap.coe_mk, AddHom.coe_mk, low]
  split_ifs <;> ring

def factor (a i k : ℕ) : ℝ :=
  if k ≤ i then ((a-(i-k)).descFactorial k : ℝ) else 0

theorem factor_rec (a i k : ℕ) (hi : i+1 ≤ a) :
    factor a (i+1) (k+1) = ((a:ℝ)+1-(i+1:ℝ)) * factor a i k := by
  unfold factor
  simp only [Nat.succ_le_succ_iff, Nat.add_sub_add_right]
  split
  · rw [Nat.descFactorial_succ, show a-(i-k)-k = a-i by omega]
    push_cast [Nat.cast_sub (by omega : i ≤ a)]
    ring
  simp

theorem dx_pow (a i j k : ℕ) (x : State) (hi : i ≤ a) :
    ((dx a)^k) x i j = factor a i k * x (i-k) j := by
  induction k generalizing i with
  | zero => simp [factor]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    cases i with
    | zero => simp [dx, low, factor]
    | succ i =>
      simp only [dx, LinearMap.coe_mk, AddHom.coe_mk, low, Nat.succ_ne_zero, if_false,
        Nat.add_sub_cancel, Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one]
      rw [factor_rec _ _ _ hi, mul_assoc]
      exact congrArg (_ * ·) (ih i (by omega))

theorem dy_pow (b i j k : ℕ) (x : State) (hj : j ≤ b) :
    ((dy b)^k) x i j = factor b j k * x i (j-k) := by
  induction k generalizing j with
  | zero => simp [factor]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    cases j with
    | zero => simp [dy, low, factor]
    | succ j =>
      simp only [dy, LinearMap.coe_mk, AddHom.coe_mk, low, Nat.succ_ne_zero, if_false,
        Nat.add_sub_cancel, Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one]
      rw [factor_rec _ _ _ hj, mul_assoc]
      exact congrArg (_ * ·) (ih j (by omega))

theorem desc_pow (a b r n : ℕ) : desc a b r n = ((dx a + dy b)^n) (top r) := by
  induction n with
  | zero => simp [desc]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ← ih]
    rfl

def finiteCoeff (a b r n i j : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) *
    (factor a i k * (factor b j (n-k) * top r (i-k) (j-(n-k))))

theorem desc_formula (a b r n i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    desc a b r n i j = finiteCoeff a b r n i j := by
  rw [desc_pow, (dx_dy a b).add_pow',
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => n.choose k • (dx a ^ k * dy b ^ l))]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    Module.End.mul_apply, finiteCoeff]
  simp only [nsmul_eq_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [dx_pow _ _ _ _ _ hi, dy_pow _ _ _ _ _ hj]

theorem factor_factorial {a i k : ℕ} (hi : i ≤ a) (hk : k ≤ i) :
    factor a i k = (((a-(i-k)).factorial / (a-i).factorial : ℕ) : ℝ) := by
  rw [factor, if_pos hk, Nat.descFactorial_eq_div (by omega : k ≤ a-(i-k)),
    show a-(i-k)-k = a-i by omega]

def finiteSq (a b r n : ℕ) : ℝ :=
  ∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
    (wt a i * wt b j) * finiteCoeff a b r n i j * finiteCoeff a b r n i j

def factorialCG (a b : ℕ) (p : Coupled a b) (v : Uncoupled a b) : ℝ :=
  Real.sqrt (wt a v.1 * wt b v.2) * finiteCoeff a b p.1 p.2 v.1 v.2 /
    Real.sqrt (finiteSq a b p.1 p.2)

theorem cg_factorial (a b : ℕ) : cg a b = factorialCG a b := by
  funext p v
  have he : sq a b p.1 p.2 = finiteSq a b p.1 p.2 := by
    unfold sq pair finiteSq
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [desc_formula _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj))]
  unfold cg factorialCG
  rw [he, desc_formula _ _ _ _ _ _ (Nat.le_of_lt_succ v.1.isLt) (Nat.le_of_lt_succ v.2.isLt)]

theorem phase {a b r : ℕ} (hr : r ≤ min a b) :
    0 < cg a b ⟨⟨r, Nat.lt_succ_of_le hr⟩, 0⟩ ⟨0, ⟨r, Nat.lt_succ_of_le (le_min_iff.mp hr).2⟩⟩ := by
  simp only [cg, Fin.val_zero, desc, top, zero_add, if_true, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one]
  exact div_pos (Real.sqrt_pos.mpr (mul_pos (wt_pos _ _) (wt_pos _ _)))
    (Real.sqrt_pos.mpr (sq_pos hr (Nat.zero_le _)))

abbrev ComplexTensor := ℕ → ℕ → ℕ → ℂ

def Covariant (a b c : ℕ) (T : ComplexTensor) : Prop :=
  Intertwines a b c (fun n i j => (T n i j).re) ∧
  Intertwines a b c (fun n i j => (T n i j).im)

def matrixElt (a b c : ℕ) (T : ComplexTensor) (n : ℕ) (v : Uncoupled a b) : ℂ :=
  (Real.sqrt (wt a v.1 * wt b v.2) : ℂ) * T n v.1 v.2 / Real.sqrt (scale c n)

def reducedElt (a b r : ℕ) (T : ComplexTensor) : ℂ :=
  T 0 0 r * Real.sqrt (sq a b r 0)

theorem complex_wigner_eckart {a b c : ℕ} {T : ComplexTensor} (h : Covariant a b c T)
    (p : Coupled a b) (hc : a+b = c+2*p.1.val) (v : Uncoupled a b) :
    matrixElt a b c T p.2 v = reducedElt a b p.1 T * cg a b p v := by
  apply Complex.ext
  · simpa [matrixElt, reducedElt, Complex.div_ofReal_re, Complex.mul_re,
      element, reduced] using wigner_eckart h.1 p hc v
  · simpa [matrixElt, reducedElt, Complex.div_ofReal_im, Complex.mul_im,
      element, reduced] using wigner_eckart h.2 p hc v

theorem forbidden_complex {a b c : ℕ} {T : ComplexTensor} (h : Covariant a b c T)
    (ht : ¬ Triangle a b c) {n : ℕ} (hn : n ≤ c) (v : Uncoupled a b) :
    matrixElt a b c T n v = 0 := by
  have hz : T n v.1 v.2 = 0 := by
    apply Complex.ext
    · exact congrFun (congrFun (h.1.forbidden ht hn) v.1) v.2
    · exact congrFun (congrFun (h.2.forbidden ht hn) v.1) v.2
  rw [matrixElt, hz, mul_zero, zero_div]

theorem adjoint_element {a b c : ℕ} {T : ComplexTensor} (h : Covariant a b c T)
    (p : Coupled a b) (hc : a+b = c+2*p.1.val) (v : Uncoupled a b) :
    star (matrixElt a b c T p.2 v) = star (reducedElt a b p.1 T) * cg a b p v := by
  simp [complex_wigner_eckart h p hc v]

section Trees

abbrev Mag (a : ℕ) := Fin (a+1)

abbrev Sectors {I : Type} (a : I → ℕ) := Σ i, Mag (a i)

abbrev Fuse {I J : Type} (a : I → ℕ) (b : J → ℕ) :=
  Σ z : I × J, Mag (min (a z.1) (b z.2))

def spin {I J : Type} (a : I → ℕ) (b : J → ℕ) (r : Fuse a b) :=
  a r.1.1 + b r.1.2 - 2*r.2.val

def fuseIndex {I J : Type} {a : I → ℕ} {b : J → ℕ} (i : I) (j : J)
    (v : Uncoupled (a i) (b j)) : Sectors a × Sectors b := (⟨i, v.1⟩, ⟨j,v.2⟩)

def fuse {I J X Y : Type} {a : I → ℕ} {b : J → ℕ}
    (A : Sectors a → X → ℝ) (B : Sectors b → Y → ℝ)
    (p : Sectors (spin a b)) (v : X × Y) : ℝ :=
  ∑ k : Uncoupled (a p.1.1.1) (b p.1.1.2), cg _ _ ⟨p.1.2, p.2⟩ k *
    kron A B (fuseIndex p.1.1.1 p.1.1.2 k) v

theorem weighted_dot {U V X : Type} [Fintype U] [Fintype V] [Fintype X]
    (f : U → ℝ) (g : V → ℝ) (A : U → X → ℝ) (B : V → X → ℝ) :
    (∑ x, (∑ u, f u * A u x) * (∑ v, g v * B v x)) =
      ∑ u, ∑ v, f u * g v * (∑ x, A u x * B v x) := by
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => ?_
  ring

theorem fuseIndex_injective {I J : Type} {a : I → ℕ} {b : J → ℕ} (i : I) (j : J) :
    Function.Injective (fuseIndex (a := a) (b := b) i j) := by
  rintro ⟨k,l⟩ ⟨k',l'⟩ h
  simpa [fuseIndex] using h

theorem fuse_ortho {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    [DecidableEq I] [DecidableEq J] {a : I → ℕ} {b : J → ℕ}
    {A : Sectors a → X → ℝ} {B : Sectors b → Y → ℝ}
    (ha : Ortho A) (hb : Ortho B) : Ortho (fuse A B) := by
  rintro ⟨⟨⟨i,j⟩, r⟩, n⟩ ⟨⟨⟨k,l⟩, s⟩, m⟩
  have h := Ortho.kron ha hb
  unfold Ortho at h
  simp only [fuse]
  rw [weighted_dot]
  simp only [h]
  by_cases e : i=k ∧ j=l
  · obtain ⟨rfl,rfl⟩ := e
    simp only [(fuseIndex_injective (a := a) (b := b) i j).eq_iff, mul_ite, mul_one,
      mul_zero, sum_ite_eq, mem_univ, if_true]
    rw [cg_rows]
    by_cases hr : r=s
    · subst s
      simp
    · simp [hr]
  · have ne : ∀ u v, fuseIndex (a := a) (b := b) i j u ≠ fuseIndex (a := a) (b := b) k l v :=
      fun _ _ he => e ⟨congrArg (fun p => p.1.1) he, congrArg (fun p => p.2.1) he⟩
    have np : (i,j) ≠ (k,l) := fun he => e (Prod.mk.inj he)
    simp [ne, np]

theorem fuse_card {I J : Type} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ) :
    Fintype.card (Sectors (spin a b)) = Fintype.card (Sectors a) * Fintype.card (Sectors b) := by
  rw [Fintype.card_sigma, Fintype.sum_sigma, Fintype.sum_prod_type]
  conv => rhs; rw [Fintype.card_sigma, Fintype.card_sigma, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := card_coupled (a i) (b j)
  rw [Fintype.card_sigma, Fintype.card_prod] at h
  exact h

theorem ortho_reindex {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    [DecidableEq U] {A : U → Y → ℝ} (ha : Ortho A) (e : X ≃ Y) :
    Ortho (fun u x => A u (e x)) := by
  intro i j
  exact (e.sum_comp (fun y => A i y * A j y)).trans (ha i j)

def leaf (a : ℕ) (_ : Unit) := a

def single (a : ℕ) (r : Sectors (leaf a)) (i : Mag a) : ℝ := if r.2 = i then 1 else 0

theorem single_ortho (a : ℕ) : Ortho (single a) := by
  rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩
  simp [single]

theorem single_card (a : ℕ) : Fintype.card (Sectors (leaf a)) = Fintype.card (Mag a) := by
  simp [Sectors, leaf]

def branch (a b : ℕ) := fuse (single a) (single b)

theorem branch_cg (a b : ℕ) (p : Sectors (spin (leaf a) (leaf b))) (v : Uncoupled a b) :
    branch a b p v = cg a b ⟨p.1.2, p.2⟩ v := by
  unfold branch fuse
  change (∑ k : Uncoupled a b, cg a b ⟨p.1.2, p.2⟩ k *
      ((if k.1 = v.1 then 1 else 0) * (if k.2 = v.2 then 1 else 0))) = _
  rw [sum_eq_single v]
  · simp
  · intro k _ hn
    by_cases h : k.1 = v.1
    · simp [show k.2 ≠ v.2 from fun h' => hn (Prod.ext h h')]
    simp [h]
  simp

def Complete {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] (A : X → Y → ℝ) :=
  Ortho A ∧ Fintype.card X = Fintype.card Y

theorem single_complete (a : ℕ) : Complete (single a) :=
  ⟨single_ortho a, single_card a⟩

theorem Complete.fused {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    [DecidableEq I] [DecidableEq J] {a : I → ℕ} {b : J → ℕ}
    {A : Sectors a → X → ℝ} {B : Sectors b → Y → ℝ}
    (ha : Complete A) (hb : Complete B) : Complete (fuse A B) :=
  ⟨fuse_ortho ha.1 hb.1, by rw [fuse_card, ha.2, hb.2, Fintype.card_prod]⟩

theorem Complete.reindexed {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    [DecidableEq U] {A : U → Y → ℝ} (ha : Complete A) (e : X ≃ Y) :
    Complete (fun u x => A u (e x)) :=
  ⟨ortho_reindex ha.1 e, ha.2.trans (Fintype.card_congr e.symm)⟩

theorem complete_overlap {U V X : Type} [Fintype U] [Fintype V] [Fintype X]
    [DecidableEq U] [DecidableEq V] [DecidableEq X] {A : U → X → ℝ} {B : V → X → ℝ}
    (ha : Complete A) (hb : Complete B) :
    Complete (overlap A B) ∧ compose (overlap A B) B = A :=
  ⟨⟨ha.1.compose (hb.1.dual hb.2), ha.2.trans hb.2.symm⟩, recouple A B (hb.1.dual hb.2)⟩

theorem branch_complete (a b : ℕ) : Complete (branch a b) :=
  (single_complete a).fused (single_complete b)

def threeLeft (a b c : ℕ) := fuse (branch a b) (single c)

def threeRight (a b c : ℕ) :=
  fun p (v : Uncoupled a b × Mag c) =>
    fuse (single a) (branch b c) p (Equiv.prodAssoc _ _ _ v)

def six (a b c : ℕ) := overlap (threeLeft a b c) (threeRight a b c)

theorem six_recoupling (a b c : ℕ) :
    Complete (six a b c) ∧ compose (six a b c) (threeRight a b c) = threeLeft a b c :=
  complete_overlap ((branch_complete a b).fused (single_complete c))
    (((single_complete a).fused (branch_complete b c)).reindexed (Equiv.prodAssoc _ _ _))

def exchange (a b c d : ℕ) :
    Uncoupled a b × Uncoupled c d ≃ Uncoupled a c × Uncoupled b d where
  toFun v := ((v.1.1,v.2.1),(v.1.2,v.2.2))
  invFun v := ((v.1.1,v.2.1),(v.1.2,v.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def fourRows (a b c d : ℕ) := fuse (branch a b) (branch c d)

def fourCols (a b c d : ℕ) :=
  fun p v => fuse (branch a c) (branch b d) p (exchange a b c d v)

def nine (a b c d : ℕ) := overlap (fourRows a b c d) (fourCols a b c d)

theorem nine_recoupling (a b c d : ℕ) :
    Complete (nine a b c d) ∧ compose (nine a b c d) (fourCols a b c d) = fourRows a b c d :=
  complete_overlap ((branch_complete a b).fused (branch_complete c d))
    (((branch_complete a c).fused (branch_complete b d)).reindexed (exchange a b c d))

def vector {I X : Type} {a : I → ℕ} (A : Sectors a → X → ℝ) (i : I) (n : ℕ) (x : X) :=
  if h : n < a i + 1 then Real.sqrt (wt (a i) n) * A ⟨i,⟨n,h⟩⟩ x else 0

def Rises {I X : Type} [Fintype X] {a : I → ℕ}
    (A : Sectors a → X → ℝ) (K : X → X → ℝ) :=
  ∀ i n, n ≤ a i → ∀ x, ∑ y, K x y * vector A i n y = n * vector A i (n-1) x

def joint {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (K : X → X → ℝ) (L : Y → Y → ℝ) (u v : X × Y) : ℝ :=
  (if u.2 = v.2 then K u.1 v.1 else 0) + (if u.1 = v.1 then L u.2 v.2 else 0)

def elemUp (a : ℕ) (x y : Mag a) :=
  (y.val:ℝ) * vector (single a) () (y.val-1) x / Real.sqrt (wt a y.val)

theorem single_rises (a : ℕ) : Rises (single a) (elemUp a) := by
  rintro ⟨⟩ n hn x
  have hn' : n < leaf a () + 1 := Nat.lt_succ_of_le hn
  rw [sum_eq_single (⟨n,hn'⟩ : Mag a)]
  · have he : vector (single a) () n ⟨n,hn'⟩ = Real.sqrt (wt a n) := by
      rw [vector, dif_pos hn']
      simp [single, leaf]
    rw [he]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (wt_pos _ _)).ne'
  · intro y _ h
    have he : (⟨n,hn'⟩ : Mag a) ≠ y := Ne.symm h
    simp [vector, single, hn', he]
  simp

def evalPair (a b : ℕ) (x : State) (f g : ℕ → ℝ) :=
  ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), x i j * (f i * g j)

theorem shift_sum (a : ℕ) (x f : ℕ → ℝ) (hx : x (a+1) = 0) :
    (∑ i ∈ range (a+1), x i * ((i:ℝ) * f (i-1))) =
      ∑ i ∈ range (a+1), ((i:ℝ)+1) * x (i+1) * f i := by
  rw [sum_range_succ']
  conv => rhs; rw [sum_range_succ]
  simp only [hx, zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    Nat.add_sub_cancel]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem eval_shift {a b : ℕ} {x : State} (hx : Box a b x) (f g : ℕ → ℝ) :
    evalPair a b x (fun i => i * f (i-1)) g + evalPair a b x f (fun j => j * g (j-1)) =
    evalPair a b (up x) f g := by
  unfold evalPair
  conv => rhs; simp only [up, add_mul _ _ (f _ * g _), sum_add_distrib]
  congr 1
  · rw [sum_comm]
    conv => rhs; rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have he := shift_sum a (fun i => x i j) f (hx (a+1) j (Or.inl (by omega)))
    simpa only [← mul_assoc, sum_mul] using congrArg (· * g j) he
  · refine sum_congr rfl fun i _ => ?_
    have he := shift_sum b (x i) g (hx i (b+1) (Or.inr (by omega)))
    convert congrArg (· * f i) he using 1 <;>
      simp only [sum_mul] <;> refine sum_congr rfl fun j _ => ?_ <;> ring

def jointEval {I J X Y : Type} {a : I → ℕ} {b : J → ℕ}
    (A : Sectors a → X → ℝ) (B : Sectors b → Y → ℝ)
    (i : I) (j : J) (x : State) (v : X × Y) :=
  evalPair (a i) (b j) x (fun n => vector A i n v.1) (fun n => vector B j n v.2)

theorem act_eval {a b : ℕ} (x : State) {X : Type} [Fintype X] (K : X → ℝ)
    (f g : ℕ → X → ℝ) :
    (∑ y, K y * evalPair a b x (fun n => f n y) (fun m => g m y)) =
    ∑ n ∈ range (a+1), ∑ m ∈ range (b+1), x n m * ∑ y, K y * (f n y * g m y) := by
  simp only [evalPair, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun y _ => ?_
  ring

theorem joint_eval_up {I J X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {a : I → ℕ} {b : J → ℕ} {A : Sectors a → X → ℝ} {B : Sectors b → Y → ℝ}
    {K : X → X → ℝ} {L : Y → Y → ℝ} (ha : Rises A K) (hb : Rises B L)
    (i : I) (j : J) (x : State) (hx : Box (a i) (b j) x) (v : X × Y) :
    (∑ w, joint K L v w * jointEval A B i j x w) = jointEval A B i j (up x) v := by
  unfold jointEval
  rw [act_eval x (joint K L v) (fun n w => vector A i n w.1) (fun m w => vector B j m w.2)]
  rw [← eval_shift hx]
  simp only [evalPair, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => sum_congr rfl fun m hm => ?_
  rw [← ha i n (Nat.le_of_lt_succ (mem_range.mp hn)) v.1,
    ← hb j m (Nat.le_of_lt_succ (mem_range.mp hm)) v.2, Fintype.sum_prod_type]
  simp only [joint, add_mul, ite_mul, zero_mul, sum_add_distrib]
  simp only [sum_ite_eq, sum_ite_irrel, sum_const_zero, mem_univ, if_true]
  rw [mul_add]
  congr 1
  · simp only [sum_mul, mul_assoc]
  · simp only [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    ring

def ratio (a b r n : ℕ) :=
  Real.sqrt (wt (a+b-2*r) n) / Real.sqrt (sq a b r n)

theorem fused_vector {I J X Y : Type} {a : I → ℕ} {b : J → ℕ}
    (A : Sectors a → X → ℝ) (B : Sectors b → Y → ℝ) (r : Fuse a b)
    (n : ℕ) (hn : n ≤ spin a b r) (v : X × Y) :
    vector (fuse A B) r n v = ratio (a r.1.1) (b r.1.2) r.2 n *
      jointEval A B r.1.1 r.1.2 (desc (a r.1.1) (b r.1.2) r.2 n) v := by
  rw [vector, dif_pos (Nat.lt_succ_of_le hn), fuse, Fintype.sum_prod_type]
  unfold jointEval evalPair
  rw [← Fin.sum_univ_eq_sum_range, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [vector, dif_pos i.isLt, dif_pos j.isLt, ratio, cg, kron, fuseIndex, spin,
    Real.sqrt_mul (wt_pos _ _).le]
  ring

theorem ratio_step {a b r n : ℕ} (hr : r ≤ min a b) (hn : n < a+b-2*r) :
    ratio a b r (n+1) * ladder a b r n = ((n:ℝ)+1) * ratio a b r n := by
  let c := a+b-2*r
  have h1 : 0 < ((c:ℝ)-n) := sub_pos.mpr (by exact_mod_cast hn)
  have hw : wt c (n+1) * ((c:ℝ)-n) = wt c n * (n+1:ℝ) := by
    simpa only [add_sub_add_right_eq_sub] using wt_next (a := c) hn
  have he : (a:ℝ)+b-2*r = c := by
    rw [show c = a+b-2*r by rfl]
    push_cast [Nat.cast_sub (by omega : 2*r ≤ a+b)]
    rfl
  have hl : ladder a b r n = ((n:ℝ)+1) * ((c:ℝ)-n) := by rw [ladder, he]
  have hs : sq a b r (n+1) = ladder a b r n * sq a b r n :=
    lower_both (le_min_iff.mp hr).1 (le_min_iff.mp hr).2 _ _
  have hd := sq_pos hr hn.le
  have hn' : 0 < (n:ℝ)+1 := by positivity
  have hw' : 0 < wt c (n+1) := wt_pos _ _
  have hw'' : 0 < wt c n := wt_pos _ _
  change Real.sqrt (wt c (n+1)) / Real.sqrt (sq a b r (n+1)) * _ =
    _ * (Real.sqrt (wt c n) / Real.sqrt (sq a b r n))
  rw [hs, hl]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, div_pow, Real.sq_sqrt hw'.le, Real.sq_sqrt (by positivity),
    mul_pow ((n:ℝ)+1) (_ / _), div_pow, Real.sq_sqrt hw''.le, Real.sq_sqrt hd.le]
  field_simp
  nlinarith

theorem fuse_rises {I J X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {a : I → ℕ} {b : J → ℕ} {A : Sectors a → X → ℝ} {B : Sectors b → Y → ℝ}
    {K : X → X → ℝ} {L : Y → Y → ℝ} (ha : Rises A K) (hb : Rises B L) :
    Rises (fuse A B) (joint K L) := by
  intro r n hn v
  have hr : r.2.val ≤ min (a r.1.1) (b r.1.2) := Nat.le_of_lt_succ r.2.isLt
  have hx := box_desc (le_min_iff.mp hr).1 (le_min_iff.mp hr).2 n
  simp only [fused_vector A B r n hn, mul_left_comm (joint K L v _) (ratio _ _ _ _),
    ← mul_sum]
  rw [joint_eval_up ha hb _ _ _ hx]
  cases n with
  | zero => simp [desc, up_top, jointEval, evalPair]
  | succ n =>
    rw [raise_desc, Nat.add_sub_cancel, fused_vector A B r n (by omega)]
    have hf (x : State) (t : ℝ) :
        jointEval A B r.1.1 r.1.2 (t • x) v = t * jointEval A B r.1.1 r.1.2 x v := by
      simp only [jointEval, evalPair, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
    rw [hf, ← mul_assoc, ratio_step hr hn, mul_assoc, Nat.cast_add, Nat.cast_one]

def dot {X : Type} [Fintype X] (f g : X → ℝ) := ∑ x, f x * g x

theorem dot_swap {X : Type} [Fintype X] (f g : X → ℝ) : dot f g = dot g f := by
  unfold dot
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_action {X : Type} [Fintype X] (K : X → X → ℝ) (f g : X → ℝ) :
    dot f (fun x => ∑ y, K y x * g y) = dot (fun y => ∑ x, K y x * f x) g := by
  simp only [dot, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem dot_scale {X : Type} [Fintype X] (c : ℝ) (f g : X → ℝ) :
    dot (fun x => c * f x) g = c * dot f g := by
  simp only [dot, mul_sum, mul_assoc]

theorem complete_ext {I X : Type} [Fintype I] [Fintype X] [DecidableEq I]
    {a : I → ℕ} {A : Sectors a → X → ℝ} (ha : Complete A) (f g : X → ℝ)
    (h : ∀ i n, n ≤ a i → dot (vector A i n) f = dot (vector A i n) g) : f = g := by
  classical
  have he (s : Sectors a) : dot (A s) f = dot (A s) g := by
    obtain ⟨i,n⟩ := s
    have h0 := h i n (Nat.le_of_lt_succ n.isLt)
    have hi : vector A i n = fun x => Real.sqrt (wt (a i) n) * A ⟨i,n⟩ x := by
      funext x
      rw [vector, dif_pos n.isLt]
    rw [hi, dot_scale, dot_scale] at h0
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr (wt_pos _ _)).ne' h0
  have hd := ha.1.dual ha.2
  have expansion (h' : X → ℝ) (x : X) : (∑ s, A s x * dot (A s) h') = h' x := by
    simp only [dot, mul_sum, ← mul_assoc]
    rw [sum_comm]
    unfold Ortho at hd
    simp only [← sum_mul, hd]
    simp
  funext x
  rw [← expansion f x, ← expansion g x]
  exact sum_congr rfl fun s _ => by rw [he]

theorem dot_vector {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] {a : I → ℕ}
    {A : Sectors a → X → ℝ} (ha : Ortho A) (i j : I) (n m : ℕ) (hn : n ≤ a i) :
    dot (vector A i n) (vector A j m) = if i=j ∧ n=m then wt (a i) n else 0 := by
  by_cases hm : m ≤ a j
  · have he : ((⟨i,⟨n,Nat.lt_succ_of_le hn⟩⟩ : Sectors a) = ⟨j,⟨m,Nat.lt_succ_of_le hm⟩⟩)
        ↔ i=j ∧ n=m := by
      constructor
      · intro h
        exact ⟨congrArg Sigma.fst h, congrArg (fun u => u.2.val) h⟩
      · rintro ⟨rfl,rfl⟩
        rfl
    simp only [dot, vector, dif_pos (Nat.lt_succ_of_le hn), dif_pos (Nat.lt_succ_of_le hm),
      mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _) _, ← mul_sum]
    rw [ha]
    by_cases e : i=j ∧ n=m
    · obtain ⟨rfl,rfl⟩ := e
      simp [Real.mul_self_sqrt (wt_pos _ _).le]
    · rw [if_neg (mt he.mp e), if_neg e, mul_zero]
  · have he : ¬(i=j ∧ n=m) := by rintro ⟨rfl,rfl⟩; contradiction
    simp [dot, vector, show ¬ m < a j + 1 by omega, he]

theorem transpose_rises {I X : Type} [Fintype I] [Fintype X] [DecidableEq I]
    {a : I → ℕ} {A : Sectors a → X → ℝ} {K : X → X → ℝ} (ha : Complete A) (h : Rises A K)
    (i : I) (n : ℕ) (_hn : n ≤ a i) :
    (fun x => ∑ y, K y x * vector A i n y) = fun x => ((a i:ℝ)-n) * vector A i (n+1) x := by
  apply complete_ext ha
  intro j m hm
  rw [dot_action, show (fun y => ∑ x, K y x * vector A j m x) =
    (fun y => (m:ℝ) * vector A j (m-1) y) from funext (h _ _ hm)]
  rw [dot_scale, dot_swap _ (fun x => _ * vector _ _ _ x), dot_scale, dot_swap (vector A i (n+1))]
  rw [dot_vector ha.1 j i (m-1) n (by omega), dot_vector ha.1 j i m (n+1) hm]
  cases m with
  | zero => simp
  | succ m =>
    by_cases e : j=i ∧ m=n
    · obtain ⟨rfl,rfl⟩ := e
      simpa [mul_comm, add_sub_add_right_eq_sub] using (wt_next hm).symm
    · simp [e]

theorem reindex_rises {I X Y : Type} [Fintype X] [Fintype Y] {a : I → ℕ}
    {A : Sectors a → X → ℝ} {K : X → X → ℝ} {L : Y → Y → ℝ}
    (h : Rises A K) (e : Y ≃ X) (he : ∀ x y, K (e x) (e y) = L x y) :
    Rises (fun p y => A p (e y)) L := by
  intro i n hn x
  have vec (m : ℕ) (y : Y) : vector (fun p t => A p (e t)) i m y = vector A i m (e y) := rfl
  simp only [vec, ← he]
  exact (e.sum_comp (fun w => K (e x) w * vector A i n w)).trans (h i n hn (e x))

theorem joint_assoc {X Y Z : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (K : X → X → ℝ) (L : Y → Y → ℝ) (M : Z → Z → ℝ) (v w : X × Y × Z) :
    joint (joint K L) M ((Equiv.prodAssoc _ _ _).symm v) ((Equiv.prodAssoc _ _ _).symm w) =
      joint K (joint L M) v w := by
  rcases v with ⟨x,y,z⟩
  rcases w with ⟨i,j,k⟩
  simp only [joint, Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
  by_cases hx : x=i <;> by_cases hy : y=j <;> by_cases hz : z=k <;>
    simp [hx,hy,hz,add_assoc]

theorem joint_exchange (a b c d : ℕ) (K : Mag a → Mag a → ℝ) (L : Mag b → Mag b → ℝ)
    (M : Mag c → Mag c → ℝ) (N : Mag d → Mag d → ℝ)
    (v w : Uncoupled a b × Uncoupled c d) :
    joint (joint K M) (joint L N) (exchange a b c d v) (exchange a b c d w) =
      joint (joint K L) (joint M N) v w := by
  rcases v with ⟨⟨x,y⟩,z,t⟩
  rcases w with ⟨⟨i,j⟩,k,l⟩
  simp only [joint, exchange, Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases hx : x=i <;> by_cases hy : y=j <;> by_cases hz : z=k <;> by_cases ht : t=l <;>
    simp [hx,hy,hz,ht,add_left_comm,add_comm]

section Reduction
variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X] [DecidableEq I] [DecidableEq J]
    {a : I → ℕ} {b : J → ℕ} {A : Sectors a → X → ℝ} {B : Sectors b → X → ℝ}
    {K : X → X → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem overlap_step (hb : Complete B) (ha' : Rises A K) (hb' : Rises B K)
    (i : I) (j : J) (n m : ℕ) (hn : n ≤ a i) (hm : m ≤ b j) :
    ((b j:ℝ)-m) * dot (vector A i n) (vector B j (m+1)) =
      n * dot (vector A i (n-1)) (vector B j m) := by
  have he := dot_action K (vector A i n) (vector B j m)
  rw [transpose_rises hb hb' j m hm, show (fun y => ∑ x, K y x * vector A i n x) =
    (fun y => (n:ℝ) * vector A i (n-1) y) from funext (ha' _ _ hn)] at he
  rw [dot_scale, dot_swap _ (fun x => _ * vector _ _ _ x), dot_scale, dot_swap (vector B j (m+1))] at he
  exact he

theorem top_disjoint (ha : Complete A) (hb : Complete B) (ha' : Rises A K) (hb' : Rises B K)
    (i : I) (j : J) (h : a i ≠ b j) : dot (vector A i 0) (vector B j 0) = 0 := by
  have aux (ha1 : 1 ≤ a i) : b j * dot (vector A i 1) (vector B j 1) =
      dot (vector A i 0) (vector B j 0) := by
    simpa using overlap_step hb ha' hb' i j 1 0 ha1 (Nat.zero_le _)
  have aux' (hb1 : 1 ≤ b j) : a i * dot (vector A i 1) (vector B j 1) =
      dot (vector A i 0) (vector B j 0) := by
    simpa only [Nat.cast_zero, sub_zero, Nat.cast_one, one_mul, dot_swap (vector B _ _)]
      using overlap_step ha hb' ha' j i 1 0 hb1 (Nat.zero_le _)
  by_cases ha1 : 1 ≤ a i
  · by_cases hb1 : 1 ≤ b j
    · have hh : (a i:ℝ) ≠ b j := by exact_mod_cast h
      have hz := (mul_eq_zero.mp (show ((a i:ℝ)-b j) * dot (vector A i 1) (vector B j 1) = 0 by
        rw [sub_mul, aux ha1, aux' hb1, sub_self])).resolve_left (sub_ne_zero.mpr hh)
      rw [← aux ha1, hz, mul_zero]
    · rw [← aux ha1, show b j = 0 by omega, Nat.cast_zero, zero_mul]
  · rw [← aux' (by omega), show a i = 0 by omega, Nat.cast_zero, zero_mul]

theorem dot_disjoint (ha : Complete A) (hb : Complete B) (ha' : Rises A K) (hb' : Rises B K)
    (i : I) (j : J) (n m : ℕ) (hn : n ≤ a i) (hm : m ≤ b j)
    (h : ¬ (a i = b j ∧ n=m)) : dot (vector A i n) (vector B j m) = 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact top_disjoint ha hb ha' hb' i j (fun e => h ⟨e,rfl⟩)
    | succ n =>
      have hp : 0 < (a i:ℝ)-n := sub_pos.mpr (by exact_mod_cast hn)
      have he := overlap_step ha hb' ha' j i 0 n hm (by omega)
      rw [dot_swap, Nat.cast_zero, zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_left hp.ne'
  | succ m ih =>
    have hp : 0 < (b j:ℝ)-m := sub_pos.mpr (by exact_mod_cast hm)
    have he := overlap_step hb ha' hb' i j n m hn (by omega)
    apply (mul_eq_zero.mp _).resolve_left hp.ne'
    rw [he]
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, ih n (by omega) (by omega) (by omega), mul_zero]

omit [Fintype I] [DecidableEq I] in
theorem dot_diagonal (hb : Complete B) (ha' : Rises A K) (hb' : Rises B K)
    (i : I) (j : J) (n : ℕ) (hn : n ≤ a i) (h : a i = b j) :
    dot (vector A i n) (vector B j n) = wt (a i) n * overlap A B ⟨i,0⟩ ⟨j,0⟩ := by
  induction n with
  | zero =>
    simp only [dot, vector, dif_pos (Nat.succ_pos _), mul_mul_mul_comm (Real.sqrt _) _
      (Real.sqrt _) _, ← mul_sum, ← h, Real.mul_self_sqrt (wt_pos _ _).le, overlap, compose]
    rfl
  | succ n ih =>
    have hp : 0 < (b j:ℝ)-n := sub_pos.mpr (by exact_mod_cast (show n < b j by omega))
    apply mul_left_cancel₀ hp.ne'
    rw [overlap_step hb ha' hb' _ _ (n+1) n hn (by omega), Nat.add_sub_cancel, ih (by omega),
      ← congrArg (fun z : ℕ => (z:ℝ)) h, Nat.cast_add, Nat.cast_one]
    have hw : wt (a i) (n+1) * ((a i:ℝ)-n) = wt (a i) n * (n+1:ℝ) := by
      simpa only [add_sub_add_right_eq_sub] using wt_next hn
    linear_combination -overlap A B ⟨i,0⟩ ⟨j,0⟩ * hw

theorem scalar_overlap (ha : Complete A) (hb : Complete B) (ha' : Rises A K) (hb' : Rises B K)
    (p : Sectors a) (q : Sectors b) :
    overlap A B p q = if a p.1 = b q.1 ∧ p.2.val = q.2.val then
      overlap A B ⟨p.1,0⟩ ⟨q.1,0⟩ else 0 := by
  have hw : dot (vector A p.1 p.2) (vector B q.1 q.2) =
      Real.sqrt (wt (a p.1) p.2) * Real.sqrt (wt (b q.1) q.2) * overlap A B p q := by
    simp only [dot, vector, dif_pos p.2.isLt, dif_pos q.2.isLt,
      mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _) _, ← mul_sum, overlap, compose]
  split
  next h =>
    rw [← congrArg₂ wt h.1 h.2, ← h.2, Real.mul_self_sqrt (wt_pos _ _).le,
      dot_diagonal hb ha' hb' _ _ _ (Nat.le_of_lt_succ p.2.isLt) h.1] at hw
    exact mul_left_cancel₀ (wt_pos _ _).ne' hw.symm
  next h =>
    rw [dot_disjoint ha hb ha' hb' _ _ _ _ (Nat.le_of_lt_succ p.2.isLt)
      (Nat.le_of_lt_succ q.2.isLt) h] at hw
    exact (mul_eq_zero.mp hw.symm).resolve_left (mul_pos
      (Real.sqrt_pos.mpr (wt_pos _ _)) (Real.sqrt_pos.mpr (wt_pos _ _))).ne'

end Reduction

section Symbols

abbrev Left6 (a b c : ℕ) := Fuse (spin (leaf a) (leaf b)) (leaf c)
abbrev Right6 (a b c : ℕ) := Fuse (leaf a) (spin (leaf b) (leaf c))
abbrev Rows9 (a b c d : ℕ) := Fuse (spin (leaf a) (leaf b)) (spin (leaf c) (leaf d))

def sixExponent (a b c : ℕ) (i : Left6 a b c) : ℕ :=
  (a+b+c+spin (spin (leaf a) (leaf b)) (leaf c) i) / 2

theorem six_phase_integer (a b c : ℕ) (i : Left6 a b c) :
    2 * sixExponent a b c i = a+b+c+spin (spin (leaf a) (leaf b)) (leaf c) i := by
  have h := i.2.isLt
  have k := i.1.1.2.isLt
  simp only [sixExponent, spin, leaf] at h k ⊢
  omega

def dimWeight (x y : ℕ) : ℝ := Real.sqrt (((x : ℝ)+1) * ((y : ℝ)+1))

theorem dimWeight_pos (x y : ℕ) : 0 < dimWeight x y := by
  unfold dimWeight
  positivity

def sixWeight (a b c : ℕ) (i : Left6 a b c) (j : Right6 a b c) : ℝ :=
  (-1 : ℝ) ^ sixExponent a b c i *
    dimWeight (spin (leaf a) (leaf b) i.1.1) (spin (leaf b) (leaf c) j.1.2)

def nineWeight (a b c d : ℕ) (i : Rows9 a b c d) (j : Rows9 a c b d) : ℝ :=
  dimWeight (spin (leaf a) (leaf b) i.1.1) (spin (leaf c) (leaf d) i.1.2) *
  dimWeight (spin (leaf a) (leaf c) j.1.1) (spin (leaf b) (leaf d) j.1.2)

def sixJ (a b c : ℕ) (i : Left6 a b c) (j : Right6 a b c) : ℝ :=
  six a b c ⟨i,0⟩ ⟨j,0⟩ / sixWeight a b c i j

def nineJ (a b c d : ℕ) (i : Rows9 a b c d) (j : Rows9 a c b d) : ℝ :=
  nine a b c d ⟨i,0⟩ ⟨j,0⟩ / nineWeight a b c d i j

theorem sixWeight_ne (a b c : ℕ) (i : Left6 a b c) (j : Right6 a b c) :
    sixWeight a b c i j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (dimWeight_pos _ _).ne'

theorem nineWeight_pos (a b c d : ℕ) (i : Rows9 a b c d) (j : Rows9 a c b d) :
    0 < nineWeight a b c d i j := mul_pos (dimWeight_pos _ _) (dimWeight_pos _ _)

theorem sixJ_overlap (a b c : ℕ) (i : Left6 a b c) (j : Right6 a b c) :
    six a b c ⟨i,0⟩ ⟨j,0⟩ = sixWeight a b c i j * sixJ a b c i j :=
  (mul_div_cancel₀ _ (sixWeight_ne a b c i j)).symm

theorem nineJ_overlap (a b c d : ℕ) (i : Rows9 a b c d) (j : Rows9 a c b d) :
    nine a b c d ⟨i,0⟩ ⟨j,0⟩ = nineWeight a b c d i j * nineJ a b c d i j :=
  (mul_div_cancel₀ _ (nineWeight_pos a b c d i j).ne').symm

end Symbols

def pairSpin (a b : ℕ) := spin (leaf a) (leaf b)

def leftSpin (a b c : ℕ) := spin (pairSpin a b) (leaf c)

def rightSpin (a b c : ℕ) := spin (leaf a) (pairSpin b c)

def fourSpin (a b c d : ℕ) := spin (pairSpin a b) (pairSpin c d)

theorem branch_rises (a b : ℕ) : Rises (branch a b) (joint (elemUp a) (elemUp b)) :=
  fuse_rises (single_rises a) (single_rises b)

theorem six_uniform (a b c : ℕ) (p : Sectors (leftSpin a b c)) (q : Sectors (rightSpin a b c)) :
    six a b c p q = if leftSpin a b c p.1 = rightSpin a b c q.1 ∧ p.2.val = q.2.val then
      sixWeight a b c p.1 q.1 * sixJ a b c p.1 q.1 else 0 := by
  let K := joint (joint (elemUp a) (elemUp b)) (elemUp c)
  have h1 : Complete (threeLeft a b c) := (branch_complete a b).fused (single_complete c)
  have h2 : Complete (threeRight a b c) :=
    ((single_complete a).fused (branch_complete b c)).reindexed (Equiv.prodAssoc _ _ _)
  have r1 : Rises (threeLeft a b c) K := fuse_rises (branch_rises a b) (single_rises c)
  have r2 : Rises (threeRight a b c) K := by
    refine reindex_rises (fuse_rises (single_rises a) (branch_rises b c))
      (Equiv.prodAssoc _ _ _) ?_
    intro x y
    exact (joint_assoc (elemUp a) (elemUp b) (elemUp c)
      (Equiv.prodAssoc _ _ _ x) (Equiv.prodAssoc _ _ _ y)).symm
  rw [← sixJ_overlap]
  exact scalar_overlap h1 h2 r1 r2 p q

theorem nine_uniform (a b c d : ℕ)
    (p : Sectors (fourSpin a b c d)) (q : Sectors (fourSpin a c b d)) :
    nine a b c d p q = if fourSpin a b c d p.1 = fourSpin a c b d q.1 ∧ p.2.val = q.2.val then
      nineWeight a b c d p.1 q.1 * nineJ a b c d p.1 q.1 else 0 := by
  let K := joint (joint (elemUp a) (elemUp b)) (joint (elemUp c) (elemUp d))
  have h1 : Complete (fourRows a b c d) := (branch_complete a b).fused (branch_complete c d)
  have h2 : Complete (fourCols a b c d) :=
    ((branch_complete a c).fused (branch_complete b d)).reindexed (exchange a b c d)
  have r1 : Rises (fourRows a b c d) K := fuse_rises (branch_rises a b) (branch_rises c d)
  have r2 : Rises (fourCols a b c d) K :=
    reindex_rises (fuse_rises (branch_rises a c) (branch_rises b d)) (exchange a b c d)
      (joint_exchange a b c d (elemUp a) (elemUp b) (elemUp c) (elemUp d))
  rw [← nineJ_overlap]
  exact scalar_overlap h1 h2 r1 r2 p q

section FactorialSymbols

def factorialJoin {I J X Y : Type} {a : I → ℕ} {b : J → ℕ}
    (A : Sectors a → X → ℝ) (B : Sectors b → Y → ℝ)
    (p : Sectors (spin a b)) (v : X × Y) : ℝ :=
  ∑ k : Uncoupled (a p.1.1.1) (b p.1.1.2), factorialCG _ _ ⟨p.1.2, p.2⟩ k *
    (A ⟨p.1.1.1,k.1⟩ v.1 * B ⟨p.1.1.2,k.2⟩ v.2)

def factorialPair (a b : ℕ) (p : Sectors (spin (leaf a) (leaf b))) (v : Uncoupled a b) :=
  factorialCG a b ⟨p.1.2, p.2⟩ v

theorem branch_factorial (a b : ℕ) : branch a b = factorialPair a b := by
  funext p v
  rw [branch_cg, cg_factorial]
  rfl

theorem fuse_factorial {I J X Y : Type} {a : I → ℕ} {b : J → ℕ}
    (A : Sectors a → X → ℝ) (B : Sectors b → Y → ℝ) :
    fuse A B = factorialJoin A B := by
  funext p v
  unfold fuse factorialJoin
  simp only [cg_factorial, kron, fuseIndex]

theorem sixJ_factorial (a b c : ℕ) (i : Left6 a b c) (j : Right6 a b c) :
    sixJ a b c i j =
      (∑ v : Uncoupled a b × Mag c,
        factorialJoin (factorialPair a b) (single c) ⟨i,0⟩ v *
        factorialJoin (single a) (factorialPair b c) ⟨j,0⟩ (v.1.1, v.1.2, v.2)) /
        sixWeight a b c i j := by
  simp only [sixJ, six, overlap, compose, threeLeft, threeRight, fuse_factorial,
    branch_factorial, Equiv.prodAssoc_apply]

theorem nineJ_factorial (a b c d : ℕ) (i : Rows9 a b c d) (j : Rows9 a c b d) :
    nineJ a b c d i j =
      (∑ v : Uncoupled a b × Uncoupled c d,
        factorialJoin (factorialPair a b) (factorialPair c d) ⟨i,0⟩ v *
        factorialJoin (factorialPair a c) (factorialPair b d) ⟨j,0⟩
          ((v.1.1,v.2.1),(v.1.2,v.2.2))) /
        nineWeight a b c d i j := by
  simp only [nineJ, nine, overlap, compose, fourRows, fourCols, fuse_factorial,
    branch_factorial, exchange, Equiv.coe_fn_mk]

end FactorialSymbols

section AngularLabels

theorem spin_triangle {I J : Type} (a : I → ℕ) (b : J → ℕ) (i : Fuse a b) :
    Triangle (a i.1.1) (b i.1.2) (spin a b i) := by
  refine ⟨i.2.val, Nat.le_of_lt_succ i.2.isLt, ?_⟩
  have h := i.2.isLt
  unfold spin
  omega

theorem spin_realized {I J : Type} (a : I → ℕ) (b : J → ℕ) (i : I) (j : J) {s : ℕ}
    (h : Triangle (a i) (b j) s) : ∃ p : Fuse a b, p.1 = (i,j) ∧ spin a b p = s := by
  obtain ⟨r,hr,he⟩ := h
  exact ⟨⟨(i,j),⟨r,Nat.lt_succ_of_le hr⟩⟩, rfl, by
    change a i + b j - 2*r = s
    omega⟩

theorem spin_ext {I J : Type} {a : I → ℕ} {b : J → ℕ} {p q : Fuse a b}
    (hi : p.1 = q.1) (hs : spin a b p = spin a b q) : p = q := by
  rcases p with ⟨i,u⟩
  rcases q with ⟨j,v⟩
  change i = j at hi
  subst j
  congr 1
  apply Fin.ext
  change a i.1 + b i.2 - 2*u.val = a i.1 + b i.2 - 2*v.val at hs
  have hu := u.isLt
  have hv := v.isLt
  omega

def labels6 (a b c : ℕ) (p : Left6 a b c × Right6 a b c) :=
  (spin (leaf a) (leaf b) p.1.1.1, spin (leaf b) (leaf c) p.2.1.2,
    spin (spin (leaf a) (leaf b)) (leaf c) p.1, spin (leaf a) (spin (leaf b) (leaf c)) p.2)

def labels9 (a b c d : ℕ) (p : Rows9 a b c d × Rows9 a c b d) :=
  (spin (leaf a) (leaf b) p.1.1.1, spin (leaf c) (leaf d) p.1.1.2,
    spin (leaf a) (leaf c) p.2.1.1, spin (leaf b) (leaf d) p.2.1.2,
    spin (spin (leaf a) (leaf b)) (spin (leaf c) (leaf d)) p.1,
    spin (spin (leaf a) (leaf c)) (spin (leaf b) (leaf d)) p.2)

theorem labels6_injective (a b c : ℕ) : Function.Injective (labels6 a b c) := by
  intro p q h
  simp only [labels6, Prod.mk.injEq] at h
  exact Prod.ext
    (spin_ext (Prod.ext (spin_ext (Subsingleton.elim _ _) h.1) (Subsingleton.elim _ _)) h.2.2.1)
    (spin_ext (Prod.ext (Subsingleton.elim _ _) (spin_ext (Subsingleton.elim _ _) h.2.1)) h.2.2.2)

theorem labels9_injective (a b c d : ℕ) : Function.Injective (labels9 a b c d) := by
  intro p q h
  simp only [labels9, Prod.mk.injEq] at h
  exact Prod.ext
    (spin_ext (Prod.ext (spin_ext (Subsingleton.elim _ _) h.1)
      (spin_ext (Subsingleton.elim _ _) h.2.1)) h.2.2.2.2.1)
    (spin_ext (Prod.ext (spin_ext (Subsingleton.elim _ _) h.2.2.1)
      (spin_ext (Subsingleton.elim _ _) h.2.2.2.1)) h.2.2.2.2.2)

theorem labels6_iff (a b c x y t : ℕ) :
    (∃ p, labels6 a b c p = (x,y,t,t)) ↔
      Triangle a b x ∧ Triangle b c y ∧ Triangle x c t ∧ Triangle a y t := by
  constructor
  · rintro ⟨⟨i,j⟩,h⟩
    simp only [labels6, Prod.mk.injEq] at h
    rw [← h.1, ← h.2.1]
    exact ⟨spin_triangle (leaf a) (leaf b) i.1.1, spin_triangle (leaf b) (leaf c) j.1.2,
      h.2.2.1 ▸ spin_triangle _ _ i, h.2.2.2 ▸ spin_triangle _ _ j⟩
  · rintro ⟨hx,hy,hi,hj⟩
    obtain ⟨u,_,hu⟩ := spin_realized (leaf a) (leaf b) () () hx
    obtain ⟨v,_,hv⟩ := spin_realized (leaf b) (leaf c) () () hy
    obtain ⟨i,ei,si⟩ := spin_realized (spin (leaf a) (leaf b)) (leaf c) u ()
      (s := t) (by rw [hu]; exact hi)
    obtain ⟨j,ej,sj⟩ := spin_realized (leaf a) (spin (leaf b) (leaf c)) () v
      (s := t) (by rw [hv]; exact hj)
    exact ⟨(i,j), by simp only [labels6, ei, ej, hu, hv, si, sj]⟩

theorem labels9_iff (a b c d x y z w t : ℕ) :
    (∃ p, labels9 a b c d p = (x,y,z,w,t,t)) ↔
      Triangle a b x ∧ Triangle c d y ∧ Triangle a c z ∧ Triangle b d w ∧
      Triangle x y t ∧ Triangle z w t := by
  constructor
  · rintro ⟨⟨i,j⟩,h⟩
    simp only [labels9, Prod.mk.injEq] at h
    rw [← h.1, ← h.2.1, ← h.2.2.1, ← h.2.2.2.1]
    exact ⟨spin_triangle (leaf a) (leaf b) i.1.1, spin_triangle (leaf c) (leaf d) i.1.2,
      spin_triangle (leaf a) (leaf c) j.1.1, spin_triangle (leaf b) (leaf d) j.1.2,
      h.2.2.2.2.1 ▸ spin_triangle _ _ i, h.2.2.2.2.2 ▸ spin_triangle _ _ j⟩
  · rintro ⟨hx,hy,hz,hw,hi,hj⟩
    obtain ⟨u,_,hu⟩ := spin_realized (leaf a) (leaf b) () () hx
    obtain ⟨v,_,hv⟩ := spin_realized (leaf c) (leaf d) () () hy
    obtain ⟨m,_,hm⟩ := spin_realized (leaf a) (leaf c) () () hz
    obtain ⟨n,_,hn⟩ := spin_realized (leaf b) (leaf d) () () hw
    obtain ⟨i,ei,si⟩ := spin_realized (spin (leaf a) (leaf b)) (spin (leaf c) (leaf d)) u v
      (s := t) (by rw [hu,hv]; exact hi)
    obtain ⟨j,ej,sj⟩ := spin_realized (spin (leaf a) (leaf c)) (spin (leaf b) (leaf d)) m n
      (s := t) (by rw [hm,hn]; exact hj)
    exact ⟨(i,j), by simp only [labels9, ei, ej, hu, hv, hm, hn, si, sj]⟩

def symbolSum {U L : Type} [Fintype U] [DecidableEq L] (f : U → L)
    (s : U → ℝ) (l : L) : ℝ := ∑ u, if f u = l then s u else 0

theorem symbolSum_hit {U L : Type} [Fintype U] [DecidableEq L] {f : U → L}
    (hf : Function.Injective f) (s : U → ℝ) {l : L} {u : U} (h : f u = l) :
    symbolSum f s l = s u := by
  subst l
  unfold symbolSum
  rw [sum_eq_single u]
  · simp
  · exact fun v _ hv => if_neg (fun he => hv (hf he))
  · simp

theorem symbolSum_miss {U L : Type} [Fintype U] [DecidableEq L] {f : U → L}
    (s : U → ℝ) {l : L} (h : ¬ ∃ p, f p = l) : symbolSum f s l = 0 :=
  sum_eq_zero fun p _ => if_neg (fun he => h ⟨p,he⟩)

def wigner6J (a b x c t y : ℕ) : ℝ :=
  symbolSum (labels6 a b c) (fun p => sixJ a b c p.1 p.2) (x,y,t,t)

def wigner9J (a b x c d y z w t : ℕ) : ℝ :=
  symbolSum (labels9 a b c d) (fun p => nineJ a b c d p.1 p.2) (x,y,z,w,t,t)

theorem wigner6J_allowed {a b x c t y : ℕ} {p : Left6 a b c × Right6 a b c}
    (h : labels6 a b c p = (x,y,t,t)) :
    wigner6J a b x c t y = sixJ a b c p.1 p.2 :=
  symbolSum_hit (labels6_injective a b c) (fun u => sixJ a b c u.1 u.2) h

theorem wigner9J_allowed {a b x c d y z w t : ℕ} {p : Rows9 a b c d × Rows9 a c b d}
    (h : labels9 a b c d p = (x,y,z,w,t,t)) :
    wigner9J a b x c d y z w t = nineJ a b c d p.1 p.2 :=
  symbolSum_hit (labels9_injective a b c d) (fun u => nineJ a b c d u.1 u.2) h

theorem wigner6J_forbidden {a b x c t y : ℕ}
    (h : ¬ (Triangle a b x ∧ Triangle b c y ∧ Triangle x c t ∧ Triangle a y t)) :
    wigner6J a b x c t y = 0 :=
  symbolSum_miss _ (mt (labels6_iff a b c x y t).mp h)

theorem wigner9J_forbidden {a b x c d y z w t : ℕ}
    (h : ¬ (Triangle a b x ∧ Triangle c d y ∧ Triangle a c z ∧ Triangle b d w ∧
      Triangle x y t ∧ Triangle z w t)) : wigner9J a b x c d y z w t = 0 :=
  symbolSum_miss _ (mt (labels9_iff a b c d x y z w t).mp h)

end AngularLabels

section TensorProduct

theorem branch_element {a b : ℕ} (r : Fuse (leaf a) (leaf b)) {T : ComplexTensor}
    (h : Covariant a b (pairSpin a b r) T) (m : Mag (pairSpin a b r)) (v : Uncoupled a b) :
    matrixElt a b (pairSpin a b r) T m v =
      reducedElt a b r.2 T * (branch a b ⟨r,m⟩ v : ℂ) := by
  rw [branch_cg]
  refine complex_wigner_eckart h ⟨r.2,m⟩ ?_ v
  have hx := r.2.isLt
  simp only [pairSpin, spin, leaf] at hx ⊢
  omega

def tensorOutput (a b c d : ℕ) (T U : ComplexTensor) (q : Sectors (fourSpin a c b d))
    (x : Uncoupled a b × Uncoupled c d) : ℂ :=
  ∑ k : Uncoupled (pairSpin a c q.1.1.1) (pairSpin b d q.1.1.2),
    (cg _ _ ⟨q.1.2,q.2⟩ k : ℂ) *
      (matrixElt a c (pairSpin a c q.1.1.1) T k.1 (exchange a b c d x).1 *
       matrixElt b d (pairSpin b d q.1.1.2) U k.2 (exchange a b c d x).2)

def constituentProduct (a b c d : ℕ) (T U : ComplexTensor) (j : Rows9 a c b d) : ℂ :=
  reducedElt a c j.1.1.2 T * reducedElt b d j.1.2.2 U

theorem tensorOutput_eq {a b c d : ℕ} {T U : ComplexTensor} (q : Sectors (fourSpin a c b d))
    (hT : Covariant a c (pairSpin a c q.1.1.1) T)
    (hU : Covariant b d (pairSpin b d q.1.1.2) U) (x : Uncoupled a b × Uncoupled c d) :
    tensorOutput a b c d T U q x =
      constituentProduct a b c d T U q.1 * (fourCols a b c d q x : ℂ) := by
  unfold tensorOutput fourCols fuse
  rw [Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [branch_element _ hT, branch_element _ hU]
  simp only [constituentProduct, kron, fuseIndex, Complex.ofReal_mul, pairSpin]
  ring

def tensorProduct (a b c d : ℕ) (T U : ComplexTensor)
    (p : Sectors (fourSpin a b c d)) (q : Sectors (fourSpin a c b d)) : ℂ :=
  ∑ x, (fourRows a b c d p x : ℂ) * tensorOutput a b c d T U q x

def reducedProduct (a b c d : ℕ) (T U : ComplexTensor)
    (i : Rows9 a b c d) (j : Rows9 a c b d) : ℂ :=
  constituentProduct a b c d T U j * (nineWeight a b c d i j * nineJ a b c d i j : ℝ)

theorem tensorProduct_nine {a b c d : ℕ} {T U : ComplexTensor}
    (p : Sectors (fourSpin a b c d)) (q : Sectors (fourSpin a c b d))
    (hT : Covariant a c (pairSpin a c q.1.1.1) T)
    (hU : Covariant b d (pairSpin b d q.1.1.2) U) :
    tensorProduct a b c d T U p q =
      if fourSpin a b c d p.1 = fourSpin a c b d q.1 ∧ p.2.val = q.2.val then
        reducedProduct a b c d T U p.1 q.1 else 0 := by
  have h : tensorProduct a b c d T U p q =
      constituentProduct a b c d T U q.1 * (nine a b c d p q : ℂ) := by
    unfold tensorProduct nine overlap compose
    rw [Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [tensorOutput_eq q hT hU, Complex.ofReal_mul, mul_left_comm]
  rw [h, nine_uniform]
  split <;> simp [reducedProduct]

theorem cg_expand {a b : ℕ} (F : Uncoupled a b → ℂ) (k : Uncoupled a b) :
    F k = ∑ p, (cg a b p k : ℂ) * ∑ l, (cg a b p l : ℂ) * F l := by
  have h : Ortho (fun k p => cg a b p k) := Ortho.dual (cg_rows a b) (card_coupled a b)
  unfold Ortho at h
  simp only [mul_sum, ← mul_assoc, ← Complex.ofReal_mul]
  rw [sum_comm]
  simp only [← sum_mul, ← Complex.ofReal_sum, h]
  rw [sum_eq_single k]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

abbrev PairLabel (a b : ℕ) := Fuse (leaf a) (leaf b)

def coupleRows {a b c d : ℕ} (i : PairLabel a b) (j : PairLabel c d)
    (p : Coupled (pairSpin a b i) (pairSpin c d j)) : Sectors (fourSpin a b c d) :=
  ⟨⟨(i,j), p.1⟩,p.2⟩

def tensorMatrix (a b c d : ℕ) (T U : ComplexTensor) (i : PairLabel a b) (j : PairLabel c d)
    (q : Sectors (fourSpin a c b d)) (k : Uncoupled (pairSpin a b i) (pairSpin c d j)) : ℂ :=
  ∑ x, (kron (branch a b) (branch c d) (fuseIndex i j k) x : ℂ) * tensorOutput a b c d T U q x

theorem tensor_resolution (a b c d : ℕ) (T U : ComplexTensor) (i : PairLabel a b) (j : PairLabel c d)
    (q : Sectors (fourSpin a c b d)) (k : Uncoupled (pairSpin a b i) (pairSpin c d j)) :
    tensorMatrix a b c d T U i j q k = ∑ p, (cg _ _ p k : ℂ) *
      tensorProduct a b c d T U (coupleRows i j p) q := by
  rw [cg_expand (tensorMatrix a b c d T U i j q)]
  refine sum_congr rfl fun p _ => congrArg ((cg _ _ p k : ℂ) * ·) ?_
  simp only [tensorMatrix, tensorProduct, fourRows, fuse, coupleRows, Complex.ofReal_sum,
    Complex.ofReal_mul, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  rfl

theorem coupleRows_unique {a b c d : ℕ} (i : PairLabel a b) (j : PairLabel c d)
    {r s : Coupled (pairSpin a b i) (pairSpin c d j)}
    (ht : fourSpin a b c d (coupleRows i j r).1 = fourSpin a b c d (coupleRows i j s).1)
    (hm : r.2.val = s.2.val) : r = s := by
  have h : (coupleRows i j r).1 = (coupleRows i j s).1 := spin_ext rfl ht
  rcases r with ⟨r,n⟩
  rcases s with ⟨s,m⟩
  have hrs : r = s := by simpa [coupleRows] using h
  subst s
  exact congrArg (Sigma.mk r) (Fin.ext hm)

theorem tensorMatrix_nine {a b c d : ℕ} {T U : ComplexTensor}
    (i : PairLabel a b) (j : PairLabel c d) (q : Sectors (fourSpin a c b d))
    (hT : Covariant a c (pairSpin a c q.1.1.1) T)
    (hU : Covariant b d (pairSpin b d q.1.1.2) U)
    (k : Uncoupled (pairSpin a b i) (pairSpin c d j))
    (p : Coupled (pairSpin a b i) (pairSpin c d j))
    (ht : fourSpin a b c d (coupleRows i j p).1 = fourSpin a c b d q.1)
    (hm : p.2.val = q.2.val) :
    tensorMatrix a b c d T U i j q k =
      reducedProduct a b c d T U (coupleRows i j p).1 q.1 * cg _ _ p k := by
  rw [tensor_resolution, sum_eq_single p]
  · rw [tensorProduct_nine _ q hT hU, if_pos ⟨ht,hm⟩, mul_comm]
  · intro r _ hr
    rw [tensorProduct_nine _ q hT hU, if_neg, mul_zero]
    exact fun h => hr (coupleRows_unique i j (h.1.trans ht.symm) (h.2.trans hm.symm))
  · simp

theorem tensorMatrix_forbidden {a b c d : ℕ} {T U : ComplexTensor}
    (i : PairLabel a b) (j : PairLabel c d) (q : Sectors (fourSpin a c b d))
    (hT : Covariant a c (pairSpin a c q.1.1.1) T)
    (hU : Covariant b d (pairSpin b d q.1.1.2) U)
    (k : Uncoupled (pairSpin a b i) (pairSpin c d j))
    (ht : ¬ Triangle (pairSpin a b i) (pairSpin c d j) (fourSpin a c b d q.1)) :
    tensorMatrix a b c d T U i j q k = 0 := by
  rw [tensor_resolution]
  refine sum_eq_zero fun p _ => ?_
  rw [tensorProduct_nine _ q hT hU, if_neg, mul_zero]
  intro h
  apply ht
  rw [← h.1]
  exact spin_triangle (pairSpin a b) (pairSpin c d) (coupleRows i j p).1

end TensorProduct

section ReducedOrthogonality

theorem highest_ortho {I J : Type} [Fintype J] [DecidableEq I] {a : I → ℕ} {b : J → ℕ}
    {F : Sectors a → Sectors b → ℝ} (h : Ortho F)
    (hv : ∀ i (q : Sectors b), q.2.val ≠ 0 → F ⟨i,0⟩ q = 0) :
    Ortho (fun i j => F ⟨i,0⟩ ⟨j,0⟩) := by
  intro i k
  have e := h ⟨i,0⟩ ⟨k,0⟩
  have same : (⟨i,0⟩ : Sectors a) = ⟨k,0⟩ ↔ i=k :=
    ⟨fun he => congrArg Sigma.fst he, fun he => by subst k; rfl⟩
  rw [Fintype.sum_sigma, if_congr same rfl rfl] at e
  refine Eq.trans ?_ e
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single 0]
  · intro m _ hm
    rw [hv i ⟨j,m⟩ (fun he => hm (Fin.ext he)), zero_mul]
  · simp

theorem reduced_ortho {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {a : I → ℕ} {b : J → ℕ} {F : Sectors a → Sectors b → ℝ} {G : I → J → ℝ}
    (h : Complete F) (hv : ∀ p q, F p q = if a p.1 = b q.1 ∧ p.2.val = q.2.val then
      G p.1 q.1 else 0) (he : ∀ i j, F ⟨i,0⟩ ⟨j,0⟩ = G i j) :
    Ortho G ∧ Ortho (fun j i => G i j) := by
  have e : G = fun i j => F ⟨i,0⟩ ⟨j,0⟩ := (funext fun i => funext (he i)).symm
  rw [e]
  constructor
  · exact highest_ortho h.1 (fun i q hq => by rw [hv, if_neg (fun z => hq z.2.symm)])
  · exact highest_ortho (h.1.dual h.2) (fun j p hp => by rw [hv, if_neg (fun z => hp z.2)])

theorem sixJ_orthogonal (a b c : ℕ) :
    Ortho (fun i j => sixWeight a b c i j * sixJ a b c i j) ∧
    Ortho (fun j i => sixWeight a b c i j * sixJ a b c i j) :=
  reduced_ortho (six_recoupling a b c).1 (six_uniform a b c) (sixJ_overlap a b c)

theorem nineJ_orthogonal (a b c d : ℕ) :
    Ortho (fun i j => nineWeight a b c d i j * nineJ a b c d i j) ∧
    Ortho (fun j i => nineWeight a b c d i j * nineJ a b c d i j) :=
  reduced_ortho (nine_recoupling a b c d).1 (nine_uniform a b c d) (nineJ_overlap a b c d)

end ReducedOrthogonality

section Multiplicity

theorem Intertwines.rescale {a b c : ℕ} {T : ℕ → State} (h : Intertwines a b c T)
    (z : ℝ) : Intertwines a b c (fun n => z • T n) := by
  have up_scale (x : State) : up (z • x) = z • up x := by
    funext i j
    simp only [up, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j he
    simp [h.support i j he]
  · intro i j he
    simp [h.magnetic i j he]
  · rw [up_scale, h.highest, smul_zero]
  · intro n hn
    rw [down_scalar, h.lowering n hn]
  · intro n hn
    rw [up_scale, h.raising n hn, smul_comm]
  · rw [down_scalar, h.lowest, smul_zero]

theorem reduced_attainable {a b c r : ℕ} (hr : r ≤ min a b) (hc : a+b = c+2*r) (z : ℂ) :
    ∃ T, Covariant a b c T ∧ reducedElt a b r T = z := by
  let u : ℂ := z / Real.sqrt (sq a b r 0)
  refine ⟨fun n i j => u * desc a b r n i j, ⟨?_,?_⟩,?_⟩
  · simpa [Pi.smul_def] using (desc_intertwines hr hc).rescale u.re
  · simpa [Pi.smul_def] using (desc_intertwines hr hc).rescale u.im
  · have hp : (Real.sqrt (sq a b r 0) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sq_pos hr (Nat.zero_le _))).ne'
    simp [reducedElt, desc, top, u, hp]

theorem reduced_classifies {a b c r : ℕ} (hr : r ≤ min a b) (hc : a+b = c+2*r)
    {T U : ComplexTensor} (hT : Covariant a b c T) (hU : Covariant a b c U) :
    reducedElt a b r T = reducedElt a b r U ↔ ∀ n ≤ c, T n = U n := by
  constructor
  · intro h n hn
    have hp : (Real.sqrt (sq a b r 0) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sq_pos hr (Nat.zero_le _))).ne'
    have h0 : T 0 0 r = U 0 0 r := mul_right_cancel₀ hp h
    funext i j
    apply Complex.ext
    · have e := (hT.1.factor hc hn).trans (Eq.trans (congrArg
        (fun z : ℂ => z.re • desc a b r n) h0) (hU.1.factor hc hn).symm)
      exact congrFun (congrFun e i) j
    · have e := (hT.2.factor hc hn).trans (Eq.trans (congrArg
        (fun z : ℂ => z.im • desc a b r n) h0) (hU.2.factor hc hn).symm)
      exact congrFun (congrFun e i) j
  · intro h
    simp only [reducedElt, h 0 (Nat.zero_le _)]

end Multiplicity

section Spherical

theorem reflect_top {a b r s : ℕ} (hs : r+s=b) (n j : ℕ) (hj : j ≤ b) :
    (n.factorial : ℝ) * top s n j =
      (-1 : ℝ)^s * (-1 : ℝ)^j * desc a b r n 0 (b-j) := by
  induction n generalizing j with
  | zero =>
    by_cases h : j = s
    · subst j
      rw [← hs]
      simp only [Nat.factorial_zero, Nat.cast_one, top, desc, zero_add, if_true,
        Nat.choose_zero_right, pow_zero, mul_one, Nat.add_sub_cancel]
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    simp [top, desc, h, show b-j ≠ r by omega]
  | succ n ih =>
    by_cases h : j=b
    · subst j
      simp [top, desc, down, low, show n+1+b ≠ s by omega]
    have hu := congrFun (congrFun (up_top s) n) j
    change ((n:ℝ)+1) * top s (n+1) j + ((j:ℝ)+1) * top s n (j+1) = 0 at hu
    have he := ih (j+1) (by omega)
    rw [pow_succ] at he
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      desc, down, low, if_pos rfl, zero_add, low, if_neg (by omega : b-j ≠ 0),
      Nat.cast_sub hj, show b-j-1 = b-(j+1) by omega]
    linear_combination (n.factorial:ℝ) * hu - ((j:ℝ)+1) * he

theorem reflect_up {a b r c : ℕ} (hc : a+b = c+2*r) (n i l : ℕ) :
    ((i:ℝ)+1) * desc a b r n (i+1) l + ((l:ℝ)+1) * desc a b r n i (l+1) =
      if n = 0 then 0 else (n:ℝ) * ((c:ℝ)+1-n) * desc a b r (n-1) i l := by
  change up (desc a b r n) i l = _
  cases n with
  | zero => simp [desc, up_top]
  | succ n =>
    have h : (a:ℝ)+b = c + 2*(r:ℝ) := by exact_mod_cast hc
    rw [raise_desc, if_neg n.succ_ne_zero, Nat.add_sub_cancel]
    simp only [Pi.smul_apply, smul_eq_mul, ladder, h, Nat.cast_add, Nat.cast_one]
    ring

theorem reflect_desc {a b r s c : ℕ} (hr : r ≤ min a b) (hs : r+s=b)
    (hc : a+b = c+2*r) (i n j : ℕ) (hj : j ≤ b) :
    (n.factorial : ℝ) * desc c b s i n j =
      (-1 : ℝ)^s * (-1 : ℝ)^j * i.factorial * desc a b r n i (b-j) := by
  induction i generalizing n j with
  | zero =>
    rw [desc, Nat.factorial_zero, Nat.cast_one, mul_one]
    exact reflect_top hs n j hj
  | succ i ih =>
    have hu := reflect_up hc n i (b-j)
    rw [Nat.cast_sub hj] at hu
    have hn : (n.factorial:ℝ) * low c n (fun k => desc c b s i k j) =
        (-1:ℝ)^s * (-1:ℝ)^j * i.factorial *
          (if n = 0 then 0 else (n:ℝ) * ((c:ℝ)+1-n) * desc a b r (n-1) i (b-j)) := by
      cases n with
      | zero => simp [low]
      | succ n =>
        rw [low, if_neg n.succ_ne_zero, if_neg n.succ_ne_zero, Nat.add_sub_cancel,
          Nat.factorial_succ, Nat.cast_mul]
        linear_combination (↑(n+1 : ℕ):ℝ) * ((c:ℝ)+1-↑(n+1 : ℕ)) * ih n j hj
    have hk : (n.factorial:ℝ) * low b j (desc c b s i n) =
        -((-1:ℝ)^s * (-1:ℝ)^j * i.factorial * (((b:ℝ)-j+1) *
          desc a b r n i (b-j+1))) := by
      cases j with
      | zero =>
        have hz := box_desc (le_min_iff.mp hr).1 (le_min_iff.mp hr).2 n i (b+1) (by omega)
        simp [low, hz]
      | succ j =>
        rw [low, if_neg j.succ_ne_zero, Nat.add_sub_cancel, pow_succ, Nat.cast_add,
          Nat.cast_one, show b-(j+1)+1 = b-j by omega]
        linear_combination ((b:ℝ)-j) * ih n j (by omega)
    rw [desc, down, mul_add, hn, hk, ← hu, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    ring

def tensorSlot {a b c r : ℕ} (hr : r ≤ min a b) (hc : a+b = c+2*r)
    (n : Mag c) : Coupled a b :=
  ⟨⟨r,Nat.lt_succ_of_le hr⟩, ⟨n.val, by have := n.isLt; dsimp; omega⟩⟩

def angularNorm (a b c r : ℕ) := Real.sqrt (c.factorial : ℝ) * Real.sqrt (sq a b r 0)

theorem angularNorm_pos {a b r : ℕ} (hr : r ≤ min a b) (c : ℕ) :
    0 < angularNorm a b c r := by
  have hc : 0 < (c.factorial : ℝ) := by positivity
  exact mul_pos (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr (sq_pos hr (Nat.zero_le _)))

theorem norm_transfer {c n : ℕ} (hn : n ≤ c) :
    Real.sqrt (wt c n) * Real.sqrt (scale c n) =
      n.factorial * Real.sqrt (c.factorial : ℝ) := by
  have he : wt c n * scale c n = (n.factorial:ℝ)^2 * (c.factorial:ℝ) := by
    have h : ((c-n).factorial:ℝ) * c.descFactorial n = c.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial hn
    unfold wt scale
    linear_combination (n.factorial:ℝ)^2 * h
  rw [← Real.sqrt_mul (wt_pos _ _).le, he, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ (n.factorial:ℝ))]

theorem symmetric_cg {a b c r : ℕ} (hr : r ≤ min a b) (hc : a+b = c+2*r)
    (n : Mag c) (i : Mag a) (j : Mag b) :
    (n.val.factorial:ℝ) * angularNorm a b c r * cg a b (tensorSlot hr hc n) (i,j) =
      Real.sqrt (wt a i) * Real.sqrt (wt b j) * Real.sqrt (wt c n) *
        desc a b r n i j := by
  have hn : n.val ≤ c := Nat.le_of_lt_succ n.isLt
  have hx := (Real.sqrt_pos.mpr (sq_pos hr (show n.val ≤ a+b-2*r by omega))).ne'
  rw [cg, angularNorm]
  dsimp only [tensorSlot]
  rw [← mul_div_assoc, div_eq_iff hx, norm_formula hr hc (hn.trans (Nat.le_succ _)),
    Real.sqrt_mul (wt_pos _ _).le, Real.sqrt_mul (scale_pos hn).le]
  have ht := norm_transfer hn
  linear_combination -(Real.sqrt (wt a i) * Real.sqrt (wt b j) * desc a b r n i j *
    Real.sqrt (sq a b r 0)) * ht

def adjFactor (a b c r s : ℕ) : ℝ :=
  (-1:ℝ)^s * angularNorm c b a s / angularNorm a b c r

theorem reflected_cg {a b c r s : ℕ} (hr : r ≤ min a b) (hc : a+b = c+2*r)
    (hs : s ≤ min c b) (ha : c+b = a+2*s) (n : Mag c) (i : Mag a) (j : Mag b) :
    (-1:ℝ)^j.val * cg a b (tensorSlot hr hc n) (i,j.rev) =
      adjFactor a b c r s * cg c b (tensorSlot hs ha i) (n,j) := by
  have hbr : r+s = b := by omega
  have hj : j.val ≤ b := Nat.le_of_lt_succ j.isLt
  have he : j.rev.val = b-j.val := by rw [Fin.val_rev]; omega
  have hw : wt b (b-j.val) = wt b j := by
    unfold wt
    rw [Nat.sub_sub_self hj, mul_comm]
  have h1 := symmetric_cg hr hc n i j.rev
  rw [he, hw] at h1
  have h2 := symmetric_cg hs ha i n j
  have h3 := reflect_desc hr hbr hc i n j hj
  have h4 : (-1:ℝ)^s * (-1:ℝ)^s = 1 := by rw [← mul_pow]; norm_num
  have hp : 0 < (n.val.factorial:ℝ) * (i.val.factorial:ℝ) := by positivity
  rw [adjFactor, div_mul_eq_mul_div, eq_div_iff (angularNorm_pos hr c).ne']
  apply mul_left_cancel₀ hp.ne'
  let D := Real.sqrt (wt a i) * Real.sqrt (wt b j) * Real.sqrt (wt c n)
  linear_combination (i.val.factorial:ℝ) * (-1:ℝ)^j.val * h1 -
    (n.val.factorial:ℝ) * (-1:ℝ)^s * h2 - (-1:ℝ)^s * D * h3 -
    D * (-1:ℝ)^j.val * (i.val.factorial:ℝ) * desc a b r n i (b-j.val) * h4

theorem cg_block_norm {a b c r : ℕ} (hr : r ≤ min a b) (hc : a+b = c+2*r) :
    (∑ n : Mag c, ∑ i : Mag a, ∑ j : Mag b,
        cg a b (tensorSlot hr hc n) (i,j) ^ 2) = (c:ℝ)+1 := by
  have h (n : Mag c) : ∑ i : Mag a, ∑ j : Mag b,
      cg a b (tensorSlot hr hc n) (i,j)^2 = 1 := by
    simpa only [Uncoupled, Mag, Fintype.sum_prod_type, if_true, pow_two]
      using cg_rows a b (tensorSlot hr hc n) (tensorSlot hr hc n)
  simp [h, Mag]

theorem adjFactor_square {a b c r s : ℕ} (hr : r ≤ min a b) (hc : a+b = c+2*r)
    (hs : s ≤ min c b) (ha : c+b = a+2*s) :
    adjFactor a b c r s ^ 2 = ((c:ℝ)+1) / ((a:ℝ)+1) := by
  have h (n : Mag c) (i : Mag a) :
      ∑ j : Mag b, cg a b (tensorSlot hr hc n) (i,j) ^ 2 =
      ∑ j : Mag b, adjFactor a b c r s ^ 2 * cg c b (tensorSlot hs ha i) (n,j) ^ 2 := by
    rw [← Equiv.sum_comp (Fin.revPerm (n := b+1))
      (fun j => cg a b (tensorSlot hr hc n) (i,j) ^ 2)]
    refine sum_congr rfl fun j _ => ?_
    have h' := congrArg (fun x : ℝ => x^2) (reflected_cg hr hc hs ha n i j)
    simpa only [mul_pow, pow_right_comm (-1:ℝ) _ 2, neg_sq, one_pow, one_mul] using h'
  apply (eq_div_iff (by positivity : (a:ℝ)+1 ≠ 0)).mpr
  rw [← cg_block_norm hr hc, ← cg_block_norm hs ha]
  simp_rw [h]
  rw [sum_comm (f := fun n i =>
    ∑ j : Mag b, adjFactor a b c r s ^ 2 * cg c b (tensorSlot hs ha i) (n,j) ^ 2)]
  simp only [mul_sum]

theorem adjFactor_value {a b c r s : ℕ} (hr : r ≤ min a b) (hc : a+b = c+2*r)
    (hs : s ≤ min c b) (ha : c+b = a+2*s) :
    adjFactor a b c r s = (-1:ℝ)^s * Real.sqrt (((c:ℝ)+1) / ((a:ℝ)+1)) := by
  have h := adjFactor_square hr hc hs ha
  rw [adjFactor, mul_div_assoc, mul_pow, pow_right_comm (-1:ℝ) s 2] at h
  norm_num at h
  rw [adjFactor, mul_div_assoc, ← h, Real.sqrt_sq (div_pos
    (angularNorm_pos hs a) (angularNorm_pos hr c)).le]

def sphericalAdjoint (a b c : ℕ) (T : ComplexTensor) (i : Mag a) (v : Uncoupled c b) : ℂ :=
  (-1:ℂ)^v.2.val * star (matrixElt a b c T v.1 (i,v.2.rev))

theorem spherical_adjoint {a b c r s : ℕ} {T : ComplexTensor} (h : Covariant a b c T)
    (hr : r ≤ min a b) (hc : a+b = c+2*r) (hs : s ≤ min c b) (ha : c+b = a+2*s)
    (i : Mag a) (n : Mag c) (j : Mag b) :
    sphericalAdjoint a b c T i (n,j) =
      ((-1 : ℂ)^s * (Real.sqrt (((c:ℝ)+1) / ((a:ℝ)+1)) : ℂ) *
        star (reducedElt a b r T)) * (cg c b (tensorSlot hs ha i) (n,j) : ℂ) := by
  have e := congrArg Complex.ofReal (reflected_cg hr hc hs ha n i j)
  rw [adjFactor_value hr hc hs ha] at e
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] at e
  unfold sphericalAdjoint
  rw [show star (matrixElt a b c T n (i,j.rev)) =
      star (reducedElt a b r T) * (cg a b (tensorSlot hr hc n) (i,j.rev) : ℂ)
      from adjoint_element h (tensorSlot hr hc n) hc (i,j.rev)]
  change (-1:ℂ)^j.val * _ = _
  rw [mul_left_comm, e]
  ring

end Spherical

section Sequential

def sequentialOutput (a b c : ℕ) (T U : ComplexTensor) (p : Sectors (leftSpin a b c))
    (v : Uncoupled a b × Mag c) : ℂ :=
  ∑ m : Mag (pairSpin a b p.1.1.1),
    matrixElt (pairSpin a b p.1.1.1) c (leftSpin a b c p.1) U p.2 (m,v.2) *
      matrixElt a b (pairSpin a b p.1.1.1) T m v.1

def successiveProduct (a b c : ℕ) (T U : ComplexTensor) (i : Left6 a b c) : ℂ :=
  reducedElt (pairSpin a b i.1.1) c i.2 U * reducedElt a b i.1.1.2 T

theorem left_sum (a b c : ℕ) (p : Sectors (leftSpin a b c)) (v : Uncoupled a b × Mag c) :
    threeLeft a b c p v = ∑ m : Mag (pairSpin a b p.1.1.1),
      cg (pairSpin a b p.1.1.1) c ⟨p.1.2,p.2⟩ (m,v.2) * branch a b ⟨p.1.1.1,m⟩ v.1 := by
  unfold threeLeft fuse
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  change (∑ l : Mag c, cg (pairSpin a b p.1.1.1) c ⟨p.1.2,p.2⟩ (m,l) *
    (branch a b ⟨p.1.1.1,m⟩ v.1 * if l = v.2 then 1 else 0)) = _
  rw [sum_eq_single v.2]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

theorem sequentialOutput_eq {a b c : ℕ} {T U : ComplexTensor} (p : Sectors (leftSpin a b c))
    (hT : Covariant a b (pairSpin a b p.1.1.1) T)
    (hU : Covariant (pairSpin a b p.1.1.1) c (leftSpin a b c p.1) U)
    (v : Uncoupled a b × Mag c) :
    sequentialOutput a b c T U p v =
      successiveProduct a b c T U p.1 * (threeLeft a b c p v : ℂ) := by
  have hc : pairSpin a b p.1.1.1 + c = leftSpin a b c p.1 + 2*p.1.2.val := by
    have hr := p.1.2.isLt
    simp only [leftSpin, pairSpin, spin, leaf] at hr ⊢
    omega
  rw [sequentialOutput, left_sum, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [branch_element _ hT, complex_wigner_eckart hU ⟨p.1.2,p.2⟩ hc, Complex.ofReal_mul]
  simp only [successiveProduct]
  ring

def sequentialProduct (a b c : ℕ) (T U : ComplexTensor)
    (p : Sectors (leftSpin a b c)) (q : Sectors (rightSpin a b c)) : ℂ :=
  ∑ x, sequentialOutput a b c T U p x * (threeRight a b c q x : ℂ)

def reducedSequential (a b c : ℕ) (T U : ComplexTensor)
    (i : Left6 a b c) (j : Right6 a b c) : ℂ :=
  successiveProduct a b c T U i * (sixWeight a b c i j * sixJ a b c i j : ℝ)

theorem sequentialProduct_six {a b c : ℕ} {T U : ComplexTensor}
    (p : Sectors (leftSpin a b c)) (q : Sectors (rightSpin a b c))
    (hT : Covariant a b (pairSpin a b p.1.1.1) T)
    (hU : Covariant (pairSpin a b p.1.1.1) c (leftSpin a b c p.1) U) :
    sequentialProduct a b c T U p q =
      if leftSpin a b c p.1 = rightSpin a b c q.1 ∧ p.2.val = q.2.val then
        reducedSequential a b c T U p.1 q.1 else 0 := by
  have h : sequentialProduct a b c T U p q =
      successiveProduct a b c T U p.1 * (six a b c p q : ℂ) := by
    unfold sequentialProduct six overlap compose
    rw [Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sequentialOutput_eq p hT hU, Complex.ofReal_mul, mul_assoc]
  rw [h, six_uniform]
  split <;> simp [reducedSequential]

def coupleRight {a b c : ℕ} (i : PairLabel b c)
    (q : Coupled a (pairSpin b c i)) : Sectors (rightSpin a b c) :=
  ⟨⟨((),i),q.1⟩,q.2⟩

def sequentialMatrix (a b c : ℕ) (T U : ComplexTensor) (p : Sectors (leftSpin a b c))
    (i : PairLabel b c) (k : Uncoupled a (pairSpin b c i)) : ℂ :=
  ∑ x, sequentialOutput a b c T U p x *
    (kron (single a) (branch b c) (fuseIndex () i k) (Equiv.prodAssoc _ _ _ x) : ℂ)

theorem sequential_resolution (a b c : ℕ) (T U : ComplexTensor)
    (p : Sectors (leftSpin a b c)) (i : PairLabel b c) (k : Uncoupled a (pairSpin b c i)) :
    sequentialMatrix a b c T U p i k = ∑ q, (cg _ _ q k : ℂ) *
      sequentialProduct a b c T U p (coupleRight i q) := by
  rw [cg_expand (sequentialMatrix a b c T U p i)]
  refine sum_congr rfl fun q _ => congrArg ((cg _ _ q k : ℂ) * ·) ?_
  simp only [sequentialMatrix, sequentialProduct, threeRight, fuse, coupleRight,
    Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun l _ => ?_
  rw [mul_left_comm]
  rfl

theorem coupleRight_unique {a b c : ℕ} (i : PairLabel b c)
    {r s : Coupled a (pairSpin b c i)}
    (ht : rightSpin a b c (coupleRight i r).1 = rightSpin a b c (coupleRight i s).1)
    (hm : r.2.val = s.2.val) : r = s := by
  have h : (coupleRight i r).1 = (coupleRight i s).1 := spin_ext rfl ht
  rcases r with ⟨r,n⟩
  rcases s with ⟨s,m⟩
  have hrs : r = s := by simpa [coupleRight] using h
  subst s
  exact congrArg (Sigma.mk r) (Fin.ext hm)

theorem sequentialMatrix_six {a b c : ℕ} {T U : ComplexTensor}
    (p : Sectors (leftSpin a b c)) (i : PairLabel b c)
    (hT : Covariant a b (pairSpin a b p.1.1.1) T)
    (hU : Covariant (pairSpin a b p.1.1.1) c (leftSpin a b c p.1) U)
    (k : Uncoupled a (pairSpin b c i)) (q : Coupled a (pairSpin b c i))
    (ht : leftSpin a b c p.1 = rightSpin a b c (coupleRight i q).1)
    (hm : p.2.val = q.2.val) :
    sequentialMatrix a b c T U p i k =
      reducedSequential a b c T U p.1 (coupleRight i q).1 * cg _ _ q k := by
  rw [sequential_resolution, sum_eq_single q]
  · rw [sequentialProduct_six p _ hT hU, if_pos ⟨ht,hm⟩, mul_comm]
  · intro r _ hr
    rw [sequentialProduct_six p _ hT hU, if_neg, mul_zero]
    exact fun h => hr (coupleRight_unique i (h.1.symm.trans ht) (h.2.symm.trans hm))
  · simp

theorem sequentialMatrix_forbidden {a b c : ℕ} {T U : ComplexTensor}
    (p : Sectors (leftSpin a b c)) (i : PairLabel b c)
    (hT : Covariant a b (pairSpin a b p.1.1.1) T)
    (hU : Covariant (pairSpin a b p.1.1.1) c (leftSpin a b c p.1) U)
    (k : Uncoupled a (pairSpin b c i))
    (ht : ¬ Triangle a (pairSpin b c i) (leftSpin a b c p.1)) :
    sequentialMatrix a b c T U p i k = 0 := by
  rw [sequential_resolution]
  refine sum_eq_zero fun q _ => ?_
  rw [sequentialProduct_six p _ hT hU, if_neg, mul_zero]
  intro h
  apply ht
  rw [h.1]
  exact spin_triangle (leaf a) (pairSpin b c) (coupleRight i q).1

end Sequential

end Trees

end W35A0102

end


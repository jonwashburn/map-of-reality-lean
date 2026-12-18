import Mathlib

/-!
| ID | Catalog sentence | Theorems |
|---|---|---|
| A-0054 | Derive the term symbol (2S + 1)L_J as the label of LS-coupled atomic levels. | `classify`, `diagonal_chain`, `casimir_action`, `complex_multiplicity_one`, `ls_term_symbols` |
-/

noncomputable section

namespace W35C0054

open Finset

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Ortho [DecidableEq ι] (A : ι → κ → ℝ) : Prop :=
  ∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0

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

def mix (A : ι → κ → ℝ) (x : κ → ℂ) (i : ι) := ∑ k, (A i k : ℂ) * x k

theorem Ortho.invert [DecidableEq ι] {A : ι → κ → ℝ} (h : Ortho A) (x : ι → ℂ) :
    mix A (mix (fun k i => A i k) x) = x := by
  funext i
  unfold mix
  simp only [mul_sum, ← mul_assoc, ← Complex.ofReal_mul]
  rw [sum_comm]
  simp only [← sum_mul, ← Complex.ofReal_sum, h i]
  rw [sum_eq_single i]
  · simp
  · intro j _ hn
    simp [Ne.symm hn]
  · simp

def Ortho.equiv [DecidableEq ι] [DecidableEq κ] {A : ι → κ → ℝ}
    (h : Ortho A) (hc : Fintype.card ι = Fintype.card κ) : (ι → ℂ) ≃ₗ[ℂ] (κ → ℂ) where
  toFun := mix (fun k i => A i k)
  invFun := mix A
  left_inv := h.invert
  right_inv := (h.dual hc).invert
  map_add' := by intros; ext; simp [mix, mul_add, sum_add_distrib]
  map_smul' := by
    intro c x
    funext k
    simp only [mix, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

end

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

abbrev ComplexTensor := ℕ → ℕ → ℕ → ℂ

def Covariant (a b c : ℕ) (T : ComplexTensor) : Prop :=
  Intertwines a b c (fun n i j => (T n i j).re) ∧
  Intertwines a b c (fun n i j => (T n i j).im)

def angular (a b c : ℕ) : Prop :=
  a ≤ b+c ∧ b ≤ a+c ∧ c ≤ a+b ∧ c % 2 = (a+b) % 2

theorem triangle_range (a b c : ℕ) : Triangle a b c ↔ angular a b c := by
  unfold Triangle angular
  constructor
  · rintro ⟨r,hr,h⟩
    omega
  · intro h
    exact ⟨(a+b-c)/2, by omega, by omega⟩

theorem zero_intertwines (a b c : ℕ) : Intertwines a b c (fun _ => 0) := by
  have hu : up 0 = 0 := by funext i j; simp [up]
  have hd : down a b 0 = 0 := by funext i j; simp [down, low]
  exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, hu, fun _ _ => hd,
    fun _ _ => hu.trans (smul_zero _).symm, hd⟩

theorem complex_range (a b c : ℕ) :
    (∃ T, Covariant a b c T ∧ T 0 ≠ 0) ↔ angular a b c := by
  rw [← triangle_range]
  constructor
  · rintro ⟨T,ht,hn⟩
    by_contra h
    apply hn
    funext i j
    apply Complex.ext
    · exact congrFun (congrFun (ht.1.forbidden h (Nat.zero_le c)) i) j
    · exact congrFun (congrFun (ht.2.forbidden h (Nat.zero_le c)) i) j
  · intro h
    obtain ⟨S,hs,hne⟩ := (intertwiner_iff_triangle a b c).mpr h
    refine ⟨fun n i j => S n i j, ⟨hs, ?_⟩, ?_⟩
    · simpa using zero_intertwines a b c
    · intro he
      apply hne
      funext i j
      exact Complex.ofReal_eq_zero.mp (congrFun (congrFun he i) j)

theorem complex_multiplicity_one {a b c r : ℕ} {T : ComplexTensor} (ht : Covariant a b c T)
    (he : a+b = c+2*r) :
    ∃! z : ℂ, ∀ n ≤ c, ∀ i j, T n i j = z * desc a b r n i j := by
  refine ⟨T 0 0 r, ?_, ?_⟩
  · intro n hn i j
    apply Complex.ext
    · simpa using congrFun (congrFun (ht.1.factor he hn) i) j
    · simpa using congrFun (congrFun (ht.2.factor he hn) i) j
  · intro z hz
    simpa [desc, top] using (hz 0 (Nat.zero_le c) 0 r).symm

abbrev Branch (a b : ℕ) := Fin (min a b + 1)

def twoJ (a b : ℕ) (r : Branch a b) := a+b-2*r.val

theorem twoJ_eq (a b : ℕ) (r : Branch a b) : a+b = twoJ a b r + 2*r.val := by
  have := r.isLt
  unfold twoJ
  omega

theorem twoJ_injective (a b : ℕ) : Function.Injective (twoJ a b) := by
  intro r s h
  have := twoJ_eq a b r
  have := twoJ_eq a b s
  exact Fin.ext (by omega)

theorem twoJ_range (a b c : ℕ) : (∃! r, twoJ a b r = c) ↔ angular a b c := by
  rw [← triangle_range]
  constructor
  · rintro ⟨r,rfl,_⟩
    exact ⟨r, Nat.le_of_lt_succ r.isLt, twoJ_eq a b r⟩
  · rintro ⟨r,hr,h⟩
    have he : twoJ a b ⟨r, by omega⟩ = c := by simp only [twoJ]; omega
    exact ⟨_, he, fun _ hk => twoJ_injective a b (hk.trans he.symm)⟩

theorem diagonal_chain (a b : ℕ) (r : Branch a b) :
    Intertwines a b (twoJ a b r) (desc a b r) ∧
    ∀ n ≤ twoJ a b r, desc a b r n ≠ 0 ∧ Grade (r.val+n) (desc a b r n) := by
  have hr := Nat.le_of_lt_succ r.isLt
  refine ⟨desc_intertwines hr (twoJ_eq a b r), fun n hn => ⟨?_, grade_desc _ _ _ _⟩⟩
  intro hz
  have hp := sq_pos (a := a) (b := b) (r := r.val) hr hn
  simp [sq, hz, pair] at hp

def coupling (a b : ℕ) : (Coupled a b → ℂ) ≃ₗ[ℂ] (Uncoupled a b → ℂ) :=
  Ortho.equiv (A := cg a b) (cg_rows a b) (card_coupled a b)

theorem coupling_apply (a b : ℕ) (p : Coupled a b) (v : Uncoupled a b) :
    coupling a b (Pi.single p 1) v = cg a b p v := by
  change (∑ i, (cg a b i v : ℂ) * (Pi.single p 1 : Coupled a b → ℂ) i) = _
  simp [Pi.single_apply]



def twiceWeight (a b i j : ℕ) : ℝ := (a:ℝ) + b - 2 * ((i:ℝ) + j)

def fourCasimir (a b : ℕ) (x : State) : State := fun i j =>
  twiceWeight a b i j * (twiceWeight a b i j + 2) * x i j + 4 * down a b (up x) i j

theorem weight_action (a b : ℕ) (r : Branch a b) (n i j : ℕ) :
    twiceWeight a b i j * desc a b r n i j =
    ((twoJ a b r:ℝ) - 2*n) * desc a b r n i j := by
  by_cases h : i+j = r.val+n
  · have hh : (i:ℝ)+j = (r.val:ℝ)+n := by exact_mod_cast h
    have he : (a:ℝ)+b = (twoJ a b r:ℝ)+2*r.val := by exact_mod_cast twoJ_eq a b r
    unfold twiceWeight
    rw [hh, he]
    ring
  · rw [grade_desc _ _ _ _ i j h]
    ring

theorem casimir_action (a b : ℕ) (r : Branch a b) (n : ℕ) :
    fourCasimir a b (desc a b r n) =
      ((twoJ a b r:ℝ) * ((twoJ a b r:ℝ)+2)) • desc a b r n := by
  funext i j
  have ht : down a b (up (desc a b r.val n)) i j =
      (n:ℝ) * ((twoJ a b r:ℝ)+1-n) * desc a b r.val n i j := by
    cases n with
    | zero => simp [desc, up_top, down, low]
    | succ n =>
      have he : (a:ℝ)+b = (twoJ a b r:ℝ)+2*r.val := by exact_mod_cast twoJ_eq a b r
      rw [raise_desc, down_scalar, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← desc]
      unfold ladder
      rw [he]
      push_cast
      ring
  simp only [fourCasimir, ht, Pi.smul_apply, smul_eq_mul]
  linear_combination (twiceWeight a b i j + ((twoJ a b r:ℝ)-2*n) + 2) *
    weight_action a b r n i j

inductive Letter where
  | S | P | D | F | G | H | I | K | L | M | N | O | Q | R | T | U | V | W | X | Y | Z
  | further (k : ℕ)
  deriving DecidableEq

def letter : ℕ → Letter
  | 0 => .S
  | 1 => .P
  | 2 => .D
  | 3 => .F
  | 4 => .G
  | 5 => .H
  | 6 => .I
  | 7 => .K
  | 8 => .L
  | 9 => .M
  | 10 => .N
  | 11 => .O
  | 12 => .Q
  | 13 => .R
  | 14 => .T
  | 15 => .U
  | 16 => .V
  | 17 => .W
  | 18 => .X
  | 19 => .Y
  | 20 => .Z
  | k+21 => .further k

def orbital : Letter → ℕ
  | .S => 0 | .P => 1 | .D => 2 | .F => 3 | .G => 4 | .H => 5 | .I => 6
  | .K => 7 | .L => 8 | .M => 9 | .N => 10 | .O => 11 | .Q => 12 | .R => 13
  | .T => 14 | .U => 15 | .V => 16 | .W => 17 | .X => 18 | .Y => 19 | .Z => 20
  | .further k => k+21

theorem recover_letter (l : ℕ) : orbital (letter l) = l := by
  unfold letter
  split <;> rfl

structure Symbol where
  multiplicity : ℕ
  name : Letter
  twiceTotal : ℕ
  deriving DecidableEq

def term (l s : ℕ) (r : Branch (2*l) s) : Symbol :=
  ⟨Fintype.card (Fin (s+1)), letter l, twoJ (2*l) s r⟩

abbrev Components (a b : ℕ) := (r : Branch a b) → Fin (twoJ a b r+1) → ℂ

def splitLS (a b : ℕ) : (Uncoupled a b → ℂ) ≃ₗ[ℂ] Components a b :=
  (coupling a b).symm.trans (LinearEquiv.piCurry ℂ (fun _ _ => ℂ))

def embed (a b : ℕ) (r : Branch a b) :
    (Fin (twoJ a b r+1) → ℂ) →ₗ[ℂ] (Uncoupled a b → ℂ) :=
  (splitLS a b).symm.toLinearMap.comp (LinearMap.single ℂ (fun k : Branch a b =>
    Fin (twoJ a b k+1) → ℂ) r)

theorem split_embed (a b : ℕ) (r : Branch a b) (x : Fin (twoJ a b r+1) → ℂ) :
    splitLS a b (embed a b r x) = Pi.single r x :=
  (splitLS a b).apply_symm_apply _

def level (a b : ℕ) (r : Branch a b) := LinearMap.range (embed a b r)

theorem level_dimension (a b : ℕ) (r : Branch a b) :
    Module.finrank ℂ (level a b r) = twoJ a b r+1 := by
  have hi : Function.Injective (embed a b r) := by
    intro x y h
    have he := congrArg (splitLS a b) h
    rw [split_embed, split_embed] at he
    simpa using congrFun he r
  rw [level, ← (LinearEquiv.ofInjective (embed a b r) hi).finrank_eq,
    Module.finrank_pi, Fintype.card_fin]

theorem levels_disjoint {a b : ℕ} {r s : Branch a b} (h : r ≠ s) :
    Disjoint (level a b r) (level a b s) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  have ht := congrArg (splitLS a b) he
  rw [split_embed, split_embed] at ht
  have hz : x = 0 := by simpa [h] using (congrFun ht r).symm
  rw [hz, map_zero]

theorem sum_levels (a b : ℕ) (x : Components a b) :
    ∑ r, embed a b r (x r) = (splitLS a b).symm x := by
  apply (splitLS a b).injective
  rw [map_sum, LinearEquiv.apply_symm_apply]
  funext s
  rw [sum_apply, sum_eq_single s]
  · simp [split_embed]
  · intro r _ h
    simp [split_embed, Ne.symm h]
  · simp

theorem full_decomposition (a b : ℕ) (v : Uncoupled a b → ℂ) :
    ∃! x : Components a b, ∑ r, embed a b r (x r) = v := by
  simp only [sum_levels, LinearEquiv.symm_apply_eq]
  exact existsUnique_eq

def repeated {ι : Type} (l s : ι → ℕ) :
    ((i : ι) → Uncoupled (2*l i) (s i) → ℂ) ≃ₗ[ℂ]
    ((i : ι) → Components (2*l i) (s i)) :=
  LinearEquiv.piCongrRight (fun i => splitLS (2*l i) (s i))

theorem term_range (l s m c : ℕ) (w : Letter) :
    (∃! r, term l s r = ⟨m,w,c⟩) ↔
      s+1 = m ∧ letter l = w ∧ angular (2*l) s c := by
  constructor
  · rintro ⟨r,h,_⟩
    simp only [term, Fintype.card_fin, Symbol.mk.injEq] at h
    exact ⟨h.1, h.2.1, (twoJ_range _ _ _).mp
      ⟨r,h.2.2,fun _ e => twoJ_injective _ _ (e.trans h.2.2.symm)⟩⟩
  · rintro ⟨rfl,rfl,h⟩
    obtain ⟨r,he,hu⟩ := (twoJ_range _ _ _).mpr h
    exact ⟨r, by simp [term,he], fun t ht => hu t (congrArg Symbol.twiceTotal ht)⟩

theorem repeated_count (l s c d : ℕ) (h : angular (2*l) s c) :
    Fintype.card (Fin d × {r : Branch (2*l) s // twoJ (2*l) s r = c}) = d := by
  obtain ⟨r,hr,hu⟩ := (twoJ_range _ _ _).mpr h
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_eq_one_iff.mpr
    ⟨⟨r,hr⟩,fun t => Subtype.ext (hu t.val t.property)⟩, mul_one]

theorem singlet (l : ℕ) (r : Branch (2*l) 0) : term l 0 r = ⟨1,letter l,2*l⟩ := by
  have hz : r.val = 0 := by have := r.isLt; omega
  simp [term, twoJ, hz]

theorem zero_orbital (s : ℕ) (r : Branch (2*0) s) : term 0 s r = ⟨s+1,.S,s⟩ := by
  simp [term, twoJ, letter]

section Irreducibles
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def iterate (A : Module.End ℂ V) (v : V) : ℕ → V
  | 0 => v
  | n+1 => A (iterate A v n)

theorem shift_weight {H A : Module.End ℂ V} {δ μ : ℂ} {v : V}
    (comm : ∀ x, H (A x) = A (H x) + δ • A x) (hw : H v = μ • v) (n : ℕ) :
    H (iterate A v n) = (μ + n * δ) • iterate A v n := by
  induction n with
  | zero => simp [iterate, hw]
  | succ n ih =>
    rw [iterate, comm, ih, map_smul, ← add_smul]
    push_cast
    congr 1
    ring

theorem shift_inj (μ δ : ℂ) (hd : δ ≠ 0) (k : ℕ) :
    Function.Injective (fun i : Fin k => μ + i.val * δ) := by
  intro i j he
  apply Fin.ext
  exact_mod_cast mul_right_cancel₀ hd (add_left_cancel he)

variable [FiniteDimensional ℂ V]

theorem endpoint {H A : Module.End ℂ V} {δ μ : ℂ} {v : V}
    (comm : ∀ x, H (A x) = A (H x) + δ • A x) (hd : δ ≠ 0)
    (hw : H v = μ • v) (hv : v ≠ 0) :
    ∃ n, iterate A v n ≠ 0 ∧ iterate A v (n+1) = 0 := by
  by_contra! h
  have hn : ∀ n, iterate A v n ≠ 0 := by
    intro n
    induction n with
    | zero => exact hv
    | succ n ih => exact h _ ih
  have hi := H.eigenvectors_linearIndependent' _
    (shift_inj μ δ hd (Module.finrank ℂ V + 1)) (fun i => iterate A v i.val)
    (fun i => ⟨Module.End.mem_eigenspace_iff.mpr (shift_weight comm hw _), hn _⟩)
  simpa using hi.fintype_card_le_finrank

structure Turns (H E F : Module.End ℂ V) : Prop where
  raising : ∀ x, H (E x) = E (H x) + (2 : ℂ) • E x
  lowering : ∀ x, H (F x) = F (H x) + (-2 : ℂ) • F x
  bracket : ∀ x, E (F x) = F (E x) + H x

omit [FiniteDimensional ℂ V] in
theorem ascent {H E F : Module.End ℂ V} (t : Turns H E F) {μ : ℂ} {v : V}
    (hw : H v = μ • v) (ht : E v = 0) (n : ℕ) :
    E (iterate F v (n+1)) = (((n:ℂ)+1)*(μ-n)) • iterate F v n := by
  induction n with
  | zero => simp [iterate, t.bracket, ht, hw]
  | succ n ih =>
    rw [iterate, t.bracket, ih, map_smul, shift_weight t.lowering hw, ← iterate,
      ← add_smul]
    push_cast
    congr 1
    ring

def SimpleTurns (H E F : Module.End ℂ V) : Prop :=
  ∀ W : Submodule ℂ V, (∀ x ∈ W, H x ∈ W) → (∀ x ∈ W, E x ∈ W) →
    (∀ x ∈ W, F x ∈ W) → W = ⊥ ∨ W = ⊤

omit [FiniteDimensional ℂ V] in
theorem stable_span {ι : Type} (v : ι → V) (A : Module.End ℂ V)
    (h : ∀ i, A (v i) ∈ Submodule.span ℂ (Set.range v)) :
    ∀ x ∈ Submodule.span ℂ (Set.range v), A x ∈ Submodule.span ℂ (Set.range v) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul c x _ a => rw [map_smul]; exact Submodule.smul_mem _ c a

theorem classify [Nontrivial V] {H E F : Module.End ℂ V} (t : Turns H E F)
    (hs : SimpleTurns H E F) :
    ∃ (a : ℕ) (v : V), v ≠ 0 ∧ H v = (a:ℂ) • v ∧ E v = 0 ∧ iterate F v (a+1) = 0 ∧
      Module.finrank ℂ V = a+1 ∧
      (∃ B : Module.Basis (Fin (a+1)) ℂ V, ∀ i, B i = iterate F v i.val) ∧
      (∀ n, H (iterate F v n) = ((a:ℂ) - 2*n) • iterate F v n) ∧
      (∀ n, E (iterate F v (n+1)) = (((n:ℂ)+1)*((a:ℂ)-n)) • iterate F v n) := by
  obtain ⟨μ,he⟩ := H.exists_eigenvalue
  obtain ⟨x,hx,hx0⟩ := he.exists_hasEigenvector
  have hx' := Module.End.mem_eigenspace_iff.mp hx
  obtain ⟨m,hv,hend⟩ := endpoint t.raising (by norm_num) hx' hx0
  let v := iterate E x m
  have ht : E v = 0 := hend
  have hw := shift_weight t.raising hx' m
  obtain ⟨a,ha,hstop⟩ := endpoint t.lowering (by norm_num) hw hv
  have hscalar := ascent t hw ht a
  rw [hstop, map_zero, eq_comm, smul_eq_zero] at hscalar
  have hp : (a:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_pos a).ne'
  have hw' : H v = (a:ℂ) • v := by
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp (hscalar.resolve_right ha)).resolve_left hp)
    exact hw.trans (by rw [heq])
  let e : Fin (a+1) → V := fun i => iterate F v i.val
  have hn : ∀ k ≤ a, iterate F v k ≠ 0 := by
    intro k hk hk0
    apply ha
    change iterate F v a = 0
    exact Nat.le_induction hk0 (fun n _ h => by rw [iterate,h,map_zero]) a hk
  have hi := H.eigenvectors_linearIndependent' _ (shift_inj a (-2) (by norm_num) (a+1)) e
    (fun i => ⟨Module.End.mem_eigenspace_iff.mpr (shift_weight t.lowering hw' _),
      hn _ (Nat.le_of_lt_succ i.isLt)⟩)
  let W := Submodule.span ℂ (Set.range e)
  have hm (k : ℕ) (hk : k ≤ a) : iterate F v k ∈ W :=
    Submodule.subset_span ⟨⟨k, by omega⟩,rfl⟩
  have hH : ∀ i, H (e i) ∈ W := by
    intro i
    dsimp only [e]
    rw [shift_weight t.lowering hw']
    exact W.smul_mem _ (hm _ (Nat.le_of_lt_succ i.isLt))
  have hE : ∀ i, E (e i) ∈ W := by
    rintro ⟨k,hk⟩
    change E (iterate F v k) ∈ W
    cases k with
    | zero => rw [iterate,ht]; exact W.zero_mem
    | succ k => rw [ascent t hw' ht]; exact W.smul_mem _ (hm _ (by omega))
  have hF : ∀ i, F (e i) ∈ W := by
    rintro ⟨k,hk⟩
    change iterate F v (k+1) ∈ W
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with heq | h
    · rw [heq,show iterate F v (a+1) = 0 from hstop]; exact W.zero_mem
    · exact hm _ h
  have htop : W = ⊤ := by
    refine (hs W (stable_span e H hH) (stable_span e E hE)
      (stable_span e F hF)).resolve_left ?_
    intro h
    have hvw := hm 0 (by omega)
    rw [h,Submodule.mem_bot] at hvw
    exact hv hvw
  let B := Module.Basis.mk hi (ge_of_eq htop)
  refine ⟨a,v,hv,hw',ht,hstop,?_,⟨B,Module.Basis.mk_apply _ _⟩,?_,ascent t hw' ht⟩
  · simpa using Module.finrank_eq_card_basis B
  · intro n
    rw [shift_weight t.lowering hw']
    congr 1
    ring

end Irreducibles

theorem ls_term_symbols (l s : ℕ) :
    (∀ v : Uncoupled (2*l) s → ℂ, ∃! x : Components (2*l) s,
      ∑ r, embed (2*l) s r (x r) = v) ∧
    (∀ r : Branch (2*l) s, (term l s r).multiplicity = s+1 ∧
      orbital (term l s r).name = l ∧
      Module.finrank ℂ (level (2*l) s r) = (term l s r).twiceTotal+1 ∧
      Intertwines (2*l) s (term l s r).twiceTotal (desc (2*l) s r)) ∧
    (∀ c, (∃! r, term l s r = ⟨s+1, letter l, c⟩) ↔
      (∃ T, Covariant (2*l) s c T ∧ T 0 ≠ 0)) ∧
    (∀ c, (∃! r, term l s r = ⟨s+1, letter l, c⟩) ↔
      (2*l-s)+(s-2*l) ≤ c ∧ c ≤ 2*l+s ∧ c % 2 = s % 2) := by
  refine ⟨full_decomposition _ _, fun r =>
    ⟨Fintype.card_fin _, recover_letter _, level_dimension _ _ _, (diagonal_chain _ _ r).1⟩,
    ?_, ?_⟩
  · intro c
    rw [term_range, complex_range]
    simp
  · intro c
    rw [term_range, and_iff_right rfl, and_iff_right rfl]
    unfold angular
    omega

end W35C0054

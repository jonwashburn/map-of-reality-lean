import Mathlib

-- Derive, from postings drawn independently, how the energy held by a group of cells changes over many ticks.

-- Cells have a common finite capacity. Each tick draws an ordered pair uniformly with replacement.
-- A refusal leaves the state unchanged. The mean and variance are over draws at fixed total.
noncomputable section
open Finset Filter Topology
namespace W35I.T0278

section Mixing

variable {X D : Type} [Fintype D] (P : X → D → X)

def step (f : X → ℝ) (x : X) : ℝ :=
  (∑ d, f (P x d)) / Fintype.card D

def evolve (f : X → ℝ) (n : ℕ) := (step P)^[n] f

lemma advance (f : X → ℝ) (n : ℕ) :
    evolve P f (n+1) = step P (evolve P f n) :=
  Function.iterate_succ_apply' _ _ _

def play : (n : ℕ) → (Fin n → D) → X → X
  | 0, _, x => x
  | n+1, u, x => play n (fun i => u i.succ) (P x (u 0))

lemma iid (f : X → ℝ) (n : ℕ) (x : X) :
    evolve P f n x = (∑ u : Fin n → D, f (play P n u x)) / (Fintype.card D : ℝ)^n := by
  induction n generalizing x with
  | zero => simp [evolve, play]
  | succ n ih =>
    rw [advance, step]
    have h := (Fin.consEquiv (fun _ : Fin (n+1) => D)).sum_comp
      (fun u => f (play P (n+1) u x))
    rw [← h, Fintype.sum_prod_type]
    simp only [ih, play, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ← sum_div,
      pow_succ]
    ring

variable [Nonempty D]

lemma row_identity (f : X → ℝ) (x : X) :
    ∑ d, (f (P x d) - step P f x)^2 =
      (∑ d, (f (P x d))^2) - Fintype.card D * (step P f x)^2 := by
  have h : (∑ d, f (P x d)) = Fintype.card D * step P f x := by
    rw [step, mul_div_cancel₀ _ (by positivity : (Fintype.card D : ℝ) ≠ 0)]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul]
  rw [h]
  ring

variable [Fintype X]

def mass2 (f : X → ℝ) := ∑ x, f x ^ 2

variable (inv : ∀ g : X → ℝ, ∑ x, step P g x = ∑ x, g x)

include inv in
lemma loss (f : X → ℝ) :
    ∑ x, ∑ d, (f (P x d) - step P f x)^2 =
      Fintype.card D * (mass2 f - mass2 (step P f)) := by
  have h := inv (fun x => f x ^ 2)
  simp only [step, ← sum_div] at h
  have e := (div_eq_iff (by positivity : (Fintype.card D : ℝ) ≠ 0)).mp h
  simp only [row_identity, sum_sub_distrib, ← mul_sum, mass2]
  rw [e]
  ring

include inv in
lemma discrepancy (f : X → ℝ) (x : X) (d : D) :
    Tendsto (fun n => evolve P f n (P x d) - evolve P f (n+1) x) atTop (𝓝 0) := by
  let a (n : ℕ) := mass2 (evolve P f n)
  have mono : Antitone a := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp [a]
    rw [advance]
    have h : 0 ≤ (Fintype.card D : ℝ) *
        (mass2 (evolve P f n) - mass2 (step P (evolve P f n))) := by
      rw [← loss P inv]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))
  have low : BddBelow (Set.range a) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact sum_nonneg fun _ _ => sq_nonneg _
  have lim := tendsto_atTop_ciInf mono low
  have diff : Tendsto (fun n => (Fintype.card D : ℝ) * (a n - a (n+1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, mul_zero] using
      (lim.sub (lim.comp (tendsto_add_atTop_nat 1))).const_mul (Fintype.card D : ℝ)
  have limsq : Tendsto (fun n => (evolve P f n (P x d) - evolve P f (n+1) x)^2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds diff
      (fun _ => sq_nonneg _) ?_
    intro n
    dsimp [a]
    rw [advance, ← loss P inv]
    exact le_trans (single_le_sum (f := fun b => (evolve P f n (P x b) -
      step P (evolve P f n) x)^2) (fun _ _ => sq_nonneg _) (mem_univ d))
      (single_le_sum (f := fun y => ∑ b, (evolve P f n (P y b) -
        step P (evolve P f n) y)^2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ x))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using limsq.sqrt

include inv in
theorem mixing (loop : ∀ x, ∃ d, P x d = x)
    (reach : ∀ (B : X → Prop), (∀ x d, B x → B (P x d)) → ∀ x y, B x → B y)
    (f : X → ℝ) (x : X) :
    Tendsto (fun n => evolve P f n x) atTop (𝓝 ((∑ y, f y) / Fintype.card X)) := by
  haveI : Nonempty X := ⟨x⟩
  have edge (y : X) (d : D) :
      Tendsto (fun n => evolve P f n y - evolve P f n (P y d)) atTop (𝓝 0) := by
    obtain ⟨b, hb⟩ := loop y
    simpa only [hb, sub_sub_sub_cancel_right, sub_zero] using
      (discrepancy P inv f y b).sub (discrepancy P inv f y d)
  have allDiff (y : X) :
      Tendsto (fun n => evolve P f n x - evolve P f n y) atTop (𝓝 0) := by
    refine reach (fun z => Tendsto (fun n => evolve P f n x - evolve P f n z)
      atTop (𝓝 0)) ?_ x y (by simp)
    intro z d h
    simpa only [sub_add_sub_cancel, add_zero] using h.add (edge z d)
  have total (n : ℕ) : ∑ y, evolve P f n y = ∑ y, f y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [advance, inv, ih]
  have s := tendsto_finset_sum univ (fun y _ => allDiff y)
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, total, mul_zero] at s
  have hp : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simpa only [sub_add_cancel, zero_add, mul_div_cancel_left₀ _ hp] using
    (s.add_const (∑ y, f y)).div_const (Fintype.card X : ℝ)

end Mixing

section Cells

variable {ι : Type} [Fintype ι] {c M : ℕ}

abbrev Shell (ι : Type) [Fintype ι] (c M : ℕ) :=
  {a : ι → Fin (c+1) // ∑ i, (a i).val = M}

def v (x : Shell ι c M) (i : ι) := (x.val i).val

lemma bound (x : Shell ι c M) (i : ι) : v x i ≤ c := Nat.le_of_lt_succ (x.val i).isLt

lemma total (x : Shell ι c M) : ∑ i, v x i = M := x.property

lemma same {x y : Shell ι c M} (h : ∀ i, v x i = v y i) : x = y :=
  Subtype.ext (funext fun i => Fin.ext (h i))

variable [DecidableEq ι]

def Shift (x y : Shell ι c M) (i j : ι) :=
  ∀ k, v y k + (if k = i then 1 else 0) = v x k + (if k = j then 1 else 0)

lemma Shift.unique {x y z : Shell ι c M} {i j : ι}
    (h : Shift x y i j) (g : Shift x z i j) : y = z :=
  same fun k => Nat.add_right_cancel ((h k).trans (g k).symm)

lemma Shift.first {x y : Shell ι c M} {i j : ι} (h : Shift x y i j) (ne : i ≠ j) :
    v y i + 1 = v x i := by simpa [ne] using h i

lemma Shift.last {x y : Shell ι c M} {i j : ι} (h : Shift x y i j) (ne : i ≠ j) :
    v y j = v x j + 1 := by simpa [Ne.symm ne] using h j

lemma transfer {x : Shell ι c M} {i j : ι} (hi : 0 < v x i) (hj : v x j < c) :
    ∃ y, Shift x y i j := by
  let a (k : ι) := v x k + (if k = j then 1 else 0) - (if k = i then 1 else 0)
  have ha (k : ι) : a k < c + 1 := by
    dsimp [a]
    split_ifs with e
    all_goals first | subst k; omega | have := bound x k; omega
  have hb (k : ι) :
      a k + (if k = i then 1 else 0) = v x k + (if k = j then 1 else 0) := by
    dsimp [a]
    split_ifs <;> first | subst k; omega | omega
  have hc := sum_congr (s₁ := (univ : Finset ι)) rfl (fun k _ => hb k)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, total, Nat.add_right_cancel_iff] at hc
  exact ⟨⟨fun k => ⟨a k, ha k⟩, hc⟩, hb⟩

variable (G : ι → ι → Prop)

def can (x : Shell ι c M) (p : ι × ι) :=
  G p.1 p.2 ∧ p.1 ≠ p.2 ∧ 0 < v x p.1 ∧ v x p.2 < c

open Classical in
def post (x : Shell ι c M) (p : ι × ι) :=
  if h : can G x p then (transfer h.2.2.1 h.2.2.2).choose else x

omit [DecidableEq ι] in
lemma can_rev {x y : Shell ι c M} {i j : ι} (g : ∀ i j, G i j → G j i)
    (h : can G x (i,j)) (a : v y i + 1 = v x i) (b : v y j = v x j + 1) :
    can G y (j,i) := by
  refine ⟨g i j h.1, Ne.symm h.2.1, ?_, ?_⟩
  · change 0 < v y j
    omega
  · change v y i < c
    have := bound x i
    omega

lemma post_move {x : Shell ι c M} {p : ι × ι} (h : can G x p) :
    Shift x (post G x p) p.1 p.2 := by
  rw [post, dif_pos h]
  exact (transfer h.2.2.1 h.2.2.2).choose_spec

lemma post_hold {x : Shell ι c M} {p : ι × ι} (h : ¬can G x p) :
    post G x p = x := by rw [post, dif_neg h]

open Classical in
def reverseDraw (z : Shell ι c M × (ι × ι)) :=
  (post G z.1 z.2, if can G z.1 z.2 then z.2.swap else z.2)

lemma reverse_twice (g : ∀ i j, G i j → G j i) :
    Function.Involutive (reverseDraw (c := c) (M := M) G) := by
  rintro ⟨x,i,j⟩
  by_cases h : can G x (i,j)
  · have a : Shift x (post G x (i,j)) i j := post_move G h
    have b := can_rev G g h (a.first h.2.1) (a.last h.2.1)
    have e := (post_move G b).unique (z := x) (fun k => (a k).symm)
    simp only [reverseDraw, h, b, ↓reduceIte, Prod.swap_prod_mk, e]
  · simp only [reverseDraw, h, ↓reduceIte, post_hold G h]

variable [Nonempty ι]

lemma invariant (g : ∀ i j, G i j → G j i) (f : Shell ι c M → ℝ) :
    ∑ x, step (post G) f x = ∑ x, f x := by
  have h := Equiv.sum_comp ((reverse_twice (c := c) (M := M) G g).toPerm _)
    (fun z => f z.1)
  change (∑ z : Shell ι c M × (ι × ι), f (post G z.1 z.2)) = ∑ z : Shell ι c M × (ι × ι), f z.1 at h
  conv_lhs at h => rw [Fintype.sum_prod_type]
  conv_rhs at h => rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  simp only [step, ← sum_div, h]
  exact mul_div_cancel_left₀ _ (by positivity)

omit [Nonempty ι] in
lemma path_shift (B : Shell ι c M → Prop)
    (hb : ∀ x p, B x → B (post G x p))
    {i j : ι} (r : Relation.ReflTransGen G i j)
    {x y : Shell ι c M} (s : Shift x y i j) (hx : B x) : B y := by
  induction r generalizing x y with
  | refl =>
    have h := s.unique (z := x) (fun _ => rfl)
    exact h.symm ▸ hx
  | @tail a b _ hab ih =>
    by_cases e : i = b
    · subst b
      rw [s.unique (z := x) (fun _ => rfl)]
      exact hx
    by_cases e' : a = b
    · subst a
      exact ih s hx
    have give := s.first e
    have take := s.last e
    have room := bound y b
    by_cases he : v x a = 0
    · obtain ⟨z, hz⟩ := transfer (i := i) (j := a) (x := x) (by omega) (by omega)
      have aa : i ≠ a := by intro eq; subst a; omega
      have t : Shift z y a b := by
        intro k
        have := hz k
        have := s k
        omega
      have hit : can G z (a,b) := by
        refine ⟨hab, e', ?_, ?_⟩
        · change 0 < v z a
          have := hz.last aa
          omega
        · change v z b < c
          have := t.last e'
          omega
      rw [t.unique (post_move G hit)]
      exact hb _ _ (ih hz hx)
    · have hit : can G x (a,b) := ⟨hab, e', Nat.pos_of_ne_zero he, show v x b < c by omega⟩
      have u : Shift x (post G x (a,b)) a b := post_move G hit
      apply ih (x := post G x (a,b)) _ (hb _ _ hx)
      intro k
      have := u k
      have := s k
      omega

omit [DecidableEq ι] [Nonempty ι] in
lemma surplus {x y : Shell ι c M} (ne : x ≠ y) : ∃ i, v y i < v x i := by
  by_contra! h
  apply ne
  apply same
  intro i
  by_contra neq
  have hh := sum_lt_sum (s := univ) (f := v x) (g := v y)
    (fun k _ => h k) ⟨i, mem_univ i, lt_of_le_of_ne (h i) neq⟩
  rw [total, total] at hh
  exact lt_irrefl _ hh

omit [Nonempty ι] in
lemma accessible (paths : ∀ i j, Relation.ReflTransGen G i j)
    (B : Shell ι c M → Prop) (hb : ∀ x p, B x → B (post G x p))
    (x y : Shell ι c M) (hx : B x) : B y := by
  let gap (w : Shell ι c M) := ∑ k, (v w k - v y k)
  generalize he : gap x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases e : x = y
    · exact e ▸ hx
    obtain ⟨i, hi⟩ := surplus e
    obtain ⟨j, hj⟩ := surplus (Ne.symm e)
    have ne : i ≠ j := by intro e'; subst j; omega
    obtain ⟨z, hz⟩ := transfer (x := x) (i := i) (j := j) (by omega)
      (lt_of_lt_of_le hj (bound y j))
    have g : gap z < n := by
      rw [← he]
      apply sum_lt_sum
      · intro k _
        by_cases ek : k = j
        · subst k
          have := hz.last ne
          omega
        · have := hz k
          simp only [if_neg ek] at this
          omega
      · refine ⟨i, mem_univ _, ?_⟩
        have := hz.first ne
        omega
    exact ih (gap z) g z (path_shift G B hb (paths i j) hz hx) rfl

theorem settle (g : ∀ i j, G i j → G j i) (paths : ∀ i j, Relation.ReflTransGen G i j)
    (f : Shell ι c M → ℝ) (x : Shell ι c M) :
    Tendsto (fun n => evolve (post G) f n x) atTop
      (𝓝 ((∑ y, f y) / Fintype.card (Shell ι c M))) := by
  apply mixing (post G) (invariant G g) _ (accessible G paths)
  intro y
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨(i,i), post_hold G (fun h => h.2.1 rfl)⟩

omit [Nonempty ι] [DecidableEq ι] in
lemma reindex_total (e : Equiv.Perm ι) (x : Shell ι c M) :
    ∑ i, v x (e i) = M := (Equiv.sum_comp e (v x)).trans (total x)

def reindex (e : Equiv.Perm ι) (x : Shell ι c M) : Shell ι c M :=
  ⟨fun i => x.val (e i), reindex_total e x⟩

omit [Nonempty ι] in
lemma equipartition (i j : ι) :
    ∑ x : Shell ι c M, (v x i : ℝ) = ∑ x : Shell ι c M, (v x j : ℝ) := by
  have h : Function.Involutive (reindex (c := c) (M := M) (Equiv.swap i j)) := by
    intro x
    apply same
    intro k
    simp [v, reindex]
  have e := Equiv.sum_comp (h.toPerm _) (fun x => (v x j : ℝ))
  change (∑ x : Shell ι c M, (v x (Equiv.swap i j j) : ℝ)) = _ at e
  rwa [Equiv.swap_apply_right] at e

lemma cell_sum (i : ι) :
    ∑ x : Shell ι c M, (v x i : ℝ) =
      Fintype.card (Shell ι c M) * (M : ℝ) / Fintype.card ι := by
  have h (x : Shell ι c M) : ∑ j, (v x j : ℝ) = M := by exact_mod_cast total x
  rw [eq_div_iff (by positivity : (Fintype.card ι : ℝ) ≠ 0), mul_comm]
  calc
    _ = ∑ _j : ι, ∑ x : Shell ι c M, (v x i : ℝ) := by simp
    _ = ∑ j : ι, ∑ x : Shell ι c M, (v x j : ℝ) :=
      sum_congr rfl (fun j _ => equipartition i j)
    _ = _ := by rw [sum_comm]; simp [h]

def energy (A : Finset ι) (x : Shell ι c M) : ℝ := ∑ i ∈ A, (v x i : ℝ)

def share (A : Finset ι) (m : ℕ) : ℝ := A.card * (m : ℝ) / Fintype.card ι

lemma shell_mean (A : Finset ι) [Nonempty (Shell ι c M)] :
    (∑ x : Shell ι c M, energy A x) / Fintype.card (Shell ι c M) = share A M := by
  unfold energy share
  rw [sum_comm]
  simp only [cell_sum, sum_const, nsmul_eq_mul]
  field_simp

def expected (ρ f : Shell ι c M → ℝ) (n : ℕ) :=
    ∑ x, ρ x * evolve (post G) f n x

omit [Nonempty ι] in
theorem paths_mean (ρ f : Shell ι c M → ℝ) (n : ℕ) :
    expected G ρ f n = ∑ x, ρ x * ((∑ u : Fin n → (ι × ι), f (play (post G) n u x)) /
      (Fintype.card ι : ℝ)^(2*n)) := by
  simp only [expected, iid, Fintype.card_prod, Nat.cast_mul, pow_mul, sq]

theorem limit_all (g : ∀ i j, G i j → G j i) (paths : ∀ i j, Relation.ReflTransGen G i j)
    (ρ : Shell ι c M → ℝ) (hρ : ∑ x, ρ x = 1) (f : Shell ι c M → ℝ) :
    Tendsto (expected G ρ f) atTop (𝓝 ((∑ y, f y) / Fintype.card (Shell ι c M))) := by
  have z := tendsto_finset_sum univ (fun x _ => (settle G g paths f x).const_mul (ρ x))
  simpa only [expected, ← sum_mul, hρ, one_mul] using z

def spread (G : ι → ι → Prop) (A : Finset ι) (ρ : Shell ι c M → ℝ) (n : ℕ) :=
  expected G ρ (fun y => energy A y ^ 2) n - (expected G ρ (energy A) n)^2

theorem mean_and_spread (g : ∀ i j, G i j → G j i)
    (paths : ∀ i j, Relation.ReflTransGen G i j) (A : Finset ι)
    (ρ : Shell ι c M → ℝ) (hρ : ∑ x, ρ x = 1) :
    Tendsto (expected G ρ (energy A)) atTop (𝓝 (share A M)) ∧
    Tendsto (spread G A ρ) atTop
      (𝓝 ((∑ y : Shell ι c M, energy A y ^ 2) / Fintype.card (Shell ι c M) - (share A M)^2)) := by
  haveI : Nonempty (Shell ι c M) := by
    by_contra! h
    simp at hρ
  have m := limit_all G g paths ρ hρ (energy A)
  rw [shell_mean] at m
  exact ⟨m, (limit_all G g paths ρ hρ (fun y => energy A y ^ 2)).sub (m.pow 2)⟩

omit [Nonempty ι] in
theorem shell_exists (hm : M ≤ Fintype.card ι * c) : Nonempty (Shell ι c M) := by
  induction M with
  | zero => exact ⟨⟨fun _ => 0, by simp⟩⟩
  | succ m ih =>
    obtain ⟨x⟩ := ih (by omega)
    have room : ∃ i, v x i < c := by
      by_contra! h
      have e := sum_le_sum (s := (univ : Finset ι)) (fun i _ => h i)
      rw [total, sum_const, card_univ, smul_eq_mul] at e
      omega
    obtain ⟨i,hi⟩ := room
    let a (k : ι) := v x k + (if k = i then 1 else 0)
    have ha (k : ι) : a k < c + 1 := by
      dsimp [a]
      split_ifs with e
      · subst k
        omega
      · have := bound x k
        omega
    refine ⟨⟨fun k => ⟨a k, ha k⟩, ?_⟩⟩
    change ∑ k, a k = m+1
    simp [a, sum_add_distrib, total]

omit [Nonempty ι] in
theorem self_draws (x : Shell ι c M) (i : ι) (n : ℕ) :
    play (post G) n (fun _ => (i,i)) x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [play, post_hold G (fun h => h.2.1 rfl)]
    exact ih

theorem probability (ρ : Shell ι c M → ℝ) (hp : ∀ x, 0 ≤ ρ x) (hρ : ∑ x, ρ x = 1)
    (n : ℕ) : expected G ρ (fun _ => 1) n = 1 ∧
      ∀ f : Shell ι c M → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ expected G ρ f n := by
  constructor
  · simp [expected, iid, hρ, show (Fintype.card ι : ℝ) ≠ 0 by positivity]
  · intro f hf
    unfold expected
    refine sum_nonneg fun x _ => mul_nonneg (hp x) ?_
    rw [iid]
    exact div_nonneg (sum_nonneg fun _ _ => hf _) (by positivity)

omit [Nonempty ι] in
lemma binary_move (x : Shell ι 1 M) (k i j : ι) :
    (v (post (fun _ _ => True) x (i,j)) k : ℝ) =
    (v x k : ℝ) + ((if k = j then (v x i : ℝ) * (1 - v x j) else 0) -
      (if k = i then (v x i : ℝ) * (1 - v x j) else 0)) := by
  have hi := bound x i
  have hj := bound x j
  by_cases h : can (fun _ _ => True) x (i,j)
  · have e := post_move _ h k
    change True ∧ i ≠ j ∧ 0 < v x i ∧ v x j < 1 at h
    have hx : v x i = 1 := by omega
    have hy : v x j = 0 := by omega
    have e' : (v (post (fun _ _ => True) x (i,j)) k : ℝ) + (if k = i then 1 else 0) =
        (v x k : ℝ) + (if k = j then 1 else 0) := by exact_mod_cast e
    simp only [hx, hy, Nat.cast_one, Nat.cast_zero, sub_zero, one_mul]
    linarith
  · rw [post_hold _ h]
    have e : v x i = 0 ∨ v x j = 1 := by
      by_contra! he
      exact h ⟨trivial, fun e => by dsimp at e; subst j; omega, by dsimp; omega, by dsimp; omega⟩
    rcases e with e | e <;> simp [e]

omit [Nonempty ι] in
lemma binary_sum (x : Shell ι 1 M) (k : ι) :
    ∑ p : ι × ι, (v (post (fun _ _ => True) x p) k : ℝ) =
      (Fintype.card ι : ℝ)^2 * v x k + (M - (Fintype.card ι : ℝ) * v x k) := by
  have e : (∑ i, (v x i : ℝ)) = M := by exact_mod_cast total x
  rw [Fintype.sum_prod_type]
  simp only [binary_move, sum_add_distrib, sum_sub_distrib]
  conv_lhs =>
    rhs
    rhs
    rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul,
    ← sum_mul, ← mul_sum, sum_sub_distrib, e]
  ring

lemma binary_step (x : Shell ι 1 M) (A : Finset ι) :
    step (post (fun _ _ => True)) (energy A) x = share A M +
      (1 - 1 / (Fintype.card ι : ℝ)) * (energy A x - share A M) := by
  unfold step energy share
  rw [sum_comm]
  simp only [binary_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  field_simp
  ring

theorem binary_ticks (x : Shell ι 1 M) (A : Finset ι) (n : ℕ) :
    evolve (post (fun _ _ => True)) (energy A) n x = share A M +
      (1 - 1 / (Fintype.card ι : ℝ)) ^ n * (energy A x - share A M) := by
  induction n generalizing x with
  | zero => simp [evolve]
  | succ n ih =>
    rw [advance, step]
    simp only [ih, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul]
    have e := binary_step x A
    rw [step, div_eq_iff (by positivity)] at e
    rw [e, pow_succ]
    field_simp
    ring

theorem mean_ticks (ρ : Shell ι 1 M → ℝ) (hρ : ∑ x, ρ x = 1)
    (A : Finset ι) (n : ℕ) :
    expected (fun _ _ => True) ρ (energy A) n - share A M =
      (1 - 1 / (Fintype.card ι : ℝ)) ^ n *
        (expected (fun _ _ => True) ρ (energy A) 0 - share A M) := by
  have e (x : Shell ι 1 M) : evolve (post (fun _ _ => True)) (energy A) 0 x = energy A x := rfl
  unfold expected
  conv_lhs =>
    simp only [binary_ticks, mul_add, sum_add_distrib, ← sum_mul, hρ, one_mul]
  simp only [e, add_sub_cancel_left]
  simp_rw [mul_left_comm (ρ _) ((1 - 1 / (Fintype.card ι : ℝ)) ^ n)]
  simp only [← mul_sum, mul_sub, sum_sub_distrib, ← sum_mul, hρ, one_mul]

theorem same_side (ρ : Shell ι 1 M → ℝ) (hρ : ∑ x, ρ x = 1) (A : Finset ι) (n : ℕ) :
    0 ≤ (expected (fun _ _ => True) ρ (energy A) n - share A M) *
      (expected (fun _ _ => True) ρ (energy A) 0 - share A M) := by
  have h : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have e : 0 ≤ 1 - 1 / (Fintype.card ι : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simpa using h))
  rw [mean_ticks ρ hρ A n, mul_assoc, ← sq]
  exact mul_nonneg (pow_nonneg e n) (sq_nonneg _)

end Cells
end W35I.T0278

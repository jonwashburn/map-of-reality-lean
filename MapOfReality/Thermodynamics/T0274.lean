import Mathlib

/- Derive that a part trading whole units of energy with a bath of two-state cells, which a reservoir fills and empties with fixed chances, settles from any starting state to the Boltzmann weight in its energy. -/

noncomputable section
open Finset Filter Topology Classical

namespace W35I.T0274

section Chain
variable {X : Type}

def Reach (K : X → X → ℝ) := Relation.ReflTransGen (fun x y => 0 < K x y)

variable [Fintype X] {K : X → X → ℝ} {w : X → ℝ}

def step (K : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ := ∑ y, K x y * f y

def run (K : X → X → ℝ) (f : X → ℝ) (n : ℕ) := (step K)^[n] f

lemma run_succ (K : X → X → ℝ) (f : X → ℝ) (n : ℕ) :
    run K f (n+1) = step K (run K f n) :=
  Function.iterate_succ_apply' (step K) n f

lemma run_one (row : ∀ x, ∑ y, K x y = 1) (n : ℕ) (x : X) :
    run K (fun _ => 1) n x = 1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [run_succ, step, ih, row]

lemma run_nonneg (hk : ∀ x y, 0 ≤ K x y) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (n : ℕ) (x : X) : 0 ≤ run K f n x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    rw [run_succ]
    exact sum_nonneg fun y _ => mul_nonneg (hk x y) (ih y)

lemma invariant (row : ∀ x, ∑ y, K x y = 1)
    (rev : ∀ x y, w x * K x y = w y * K y x) (f : X → ℝ) :
    ∑ x, w x * step K f x = ∑ x, w x * f x := by
  simp only [step, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro y _
  calc
    _ = ∑ x, w y * K y x * f y := sum_congr rfl fun x _ => by rw [rev x y]
    _ = _ := by rw [← sum_mul, ← mul_sum, row, mul_one]

lemma preserve (row : ∀ x, ∑ y, K x y = 1)
    (rev : ∀ x y, w x * K x y = w y * K y x) (f : X → ℝ) (n : ℕ) :
    ∑ x, w x * run K f n x = ∑ x, w x * f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, invariant row rev, ih]

lemma drop_identity (row : ∀ x, ∑ y, K x y = 1)
    (rev : ∀ x y, w x * K x y = w y * K y x) (f : X → ℝ) :
    ∑ x, ∑ y, w x * K x y * (f y - step K f x)^2 =
      (∑ x, w x * (f x)^2) - ∑ x, w x * (step K f x)^2 := by
  rw [← invariant row rev (fun x => f x ^ 2), ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x _
  let m := step K f x
  have hm : (∑ y, K x y * f y) = m := rfl
  calc
    _ = ∑ y, (w x * (K x y * f y ^ 2) - (2 * w x * m) * (K x y * f y) +
        w x * m ^ 2 * K x y) := by
          refine sum_congr rfl ?_
          intro y _
          unfold m
          ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hm, row x]
      unfold m step
      ring

lemma edge_limit (hk : ∀ x y, 0 ≤ K x y) (hw : ∀ x, 0 < w x)
    (row : ∀ x, ∑ y, K x y = 1) (rev : ∀ x y, w x * K x y = w y * K y x)
    (f : X → ℝ) {x y : X} (hxy : 0 < K x y) :
    Tendsto (fun n => run K f n y - run K f (n+1) x) atTop (𝓝 0) := by
  let V := fun n => ∑ i, w i * (run K f n i)^2
  let D := fun n i j => w i * K i j * (run K f n j - run K f (n+1) i)^2
  have nn (n i j) : 0 ≤ D n i j :=
    mul_nonneg (mul_nonneg (hw i).le (hk i j)) (sq_nonneg _)
  have drop (n) : ∑ i, ∑ j, D n i j = V n - V (n+1) := by
    unfold D V
    rw [run_succ, drop_identity row rev]
  have monoV : Antitone V := by
    apply antitone_nat_of_succ_le
    intro n
    rw [← sub_nonneg, ← drop n]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => nn n i j
  have low : BddBelow (Set.range V) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  have lim := tendsto_atTop_ciInf monoV low
  have gap : Tendsto (fun n => V n - V (n+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using lim.sub (lim.comp (tendsto_add_atTop_nat 1))
  have term : Tendsto (fun n => D n x y) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds gap (fun n => nn n x y) ?_
    intro n
    change D n x y ≤ V n - V (n+1)
    rw [← drop n]
    exact (single_le_sum (f := D n x) (fun j _ => nn n x j) (mem_univ y)).trans
      (single_le_sum (f := fun i => ∑ j, D n i j)
        (fun i _ => sum_nonneg (fun j _ => nn n i j)) (mem_univ x))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hc := (mul_pos (hw x) hxy).ne'
  simpa only [D, Function.comp_def, mul_div_cancel_left₀ _ hc, zero_div, Real.sqrt_zero,
    Real.sqrt_sq_eq_abs] using (term.div_const (w x * K x y)).sqrt

lemma consensus (hk : ∀ x y, 0 ≤ K x y) (hw : ∀ x, 0 < w x)
    (row : ∀ x, ∑ y, K x y = 1) (rev : ∀ x y, w x * K x y = w y * K y x)
    (hold : ∀ x, 0 < K x x) (f : X → ℝ) {x y : X} (path : Reach K x y) :
    Tendsto (fun n => run K f n x - run K f n y) atTop (𝓝 0) := by
  induction path with
  | refl => simp
  | @tail b c _ h ih =>
    have self := edge_limit hk hw row rev f (hold b)
    have cross := edge_limit hk hw row rev f (x := b) (y := c) h
    have lim := ih.add (self.sub cross)
    simp only [sub_self, add_zero] at lim
    exact lim.congr' (Eventually.of_forall (fun n => by ring))

theorem convergence (hk : ∀ x y, 0 ≤ K x y) (hw : ∀ x, 0 < w x)
    (row : ∀ x, ∑ y, K x y = 1) (rev : ∀ x y, w x * K x y = w y * K y x)
    (hold : ∀ x, 0 < K x x) (paths : ∀ x y, Reach K x y) (f : X → ℝ) (x : X) :
    Tendsto (fun n => run K f n x) atTop (𝓝 ((∑ y, w y * f y) / ∑ y, w y)) := by
  have hw' : 0 < ∑ y, w y := sum_pos (fun i _ => hw i) ⟨x, mem_univ _⟩
  have lim := tendsto_finset_sum univ
    (fun y _ => (consensus hk hw row rev hold f (paths x y)).const_mul (w y))
  simp only [mul_zero, sum_const_zero] at lim
  have h := (lim.add_const (∑ y, w y * f y)).div_const (∑ y, w y)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with n
  simp only [mul_sub, sum_sub_distrib, preserve row rev, sub_add_cancel, ← sum_mul,
    mul_div_cancel_left₀ _ hw'.ne']

end Chain

section Clock
variable {X : Type} [Fintype X] {r : X → X → ℝ}

def clock (X : Type) [Fintype X] : ℝ := 1 + (Fintype.card X : ℝ) * 4

lemma clock_pos (X : Type) [Fintype X] : 0 < clock X := by
  unfold clock
  positivity

def tick (r : X → X → ℝ) (x y : X) : ℝ :=
  r x y / clock X + if y = x then 1 - (∑ z, r x z) / clock X else 0

lemma stochastic (r : X → X → ℝ) (x : X) : ∑ y, tick r x y = 1 := by
  simp [tick, sum_add_distrib, ← sum_div]

lemma spare (h : ∀ x y, r x y ≤ 4) (x : X) : 0 < 1 - (∑ y, r x y) / clock X := by
  rw [sub_pos, div_lt_one (clock_pos X)]
  have b := sum_le_sum (s := (univ : Finset X)) (fun y _ => h x y)
  simp only [sum_const, card_univ, nsmul_eq_mul] at b
  exact lt_of_le_of_lt b (lt_add_of_pos_left _ zero_lt_one)

lemma lazy_tick (nn : ∀ x y, 0 ≤ r x y) (h : ∀ x y, r x y ≤ 4) (x : X) :
    0 < tick r x x := by
  rw [tick, if_pos rfl]
  exact add_pos_of_nonneg_of_pos (div_nonneg (nn x x) (clock_pos X).le) (spare h x)

lemma tick_nonneg (nn : ∀ x y, 0 ≤ r x y) (h : ∀ x y, r x y ≤ 4) (x y : X) :
    0 ≤ tick r x y := by
  by_cases he : y = x
  · subst y
    exact (lazy_tick nn h x).le
  · rw [tick, if_neg he, add_zero]
    exact div_nonneg (nn x y) (clock_pos X).le

lemma one_step (h : ∀ x y, r x y ≤ 4) {x y : X} (e : 0 < r x y) :
    Reach (tick r) x y := by
  apply Relation.ReflTransGen.single
  change 0 < tick r x y
  apply add_pos_of_pos_of_nonneg (div_pos e (clock_pos X))
  split
  · exact (spare h x).le
  · exact le_rfl

lemma clock_balance {w : X → ℝ} (h : ∀ x y, w x * r x y = w y * r y x) (x y : X) :
    w x * tick r x y = w y * tick r y x := by
  by_cases he : y = x
  · subst y
    rfl
  · rw [tick, tick, if_neg he, if_neg (Ne.symm he), add_zero, add_zero, ← mul_div_assoc,
      ← mul_div_assoc, h x y]

end Clock

section Exchange

variable {S B : Type} {p q : ℝ} {E : S → ℕ} {R : S → S → Prop}

def Connected (R : S → S → Prop) :=
  ∀ i j, Relation.ReflTransGen (fun a b => R a b ∨ R b a) i j

def Ladder (E : S → ℕ) (R : S → S → Prop) :=
  ∀ i j, R i j → E j = E i + 1

def Fill (x y : S × Finset B) : Prop :=
  x.1 = y.1 ∧ x.2 ⊆ y.2 ∧ y.2.card = x.2.card + 1

def Take (R : S → S → Prop) (x y : S × Finset B) : Prop :=
  R x.1 y.1 ∧ y.2 ⊆ x.2 ∧ x.2.card = y.2.card + 1

-- A bath is its set of full cells. Four proposals per destination and one idle proposal.
def rate (R : S → S → Prop) (p q : ℝ) (x y : S × Finset B) : ℝ :=
  (if Fill x y then p else 0) + (if Fill y x then q else 0) +
  (if Take R x y then 1 else 0) + (if Take R y x then 1 else 0)

lemma rate_nonneg (hp : 0 < p) (hq : 0 < q) (R : S → S → Prop) (x y : S × Finset B) :
    0 ≤ rate R p q x y := by
  unfold rate
  positivity

lemma rate_le (hp : p ≤ 1) (hq : q ≤ 1) (R : S → S → Prop) (x y : S × Finset B) :
    rate R p q x y ≤ 4 := by
  have a : (if Fill x y then p else 0) ≤ 1 := by split <;> simp [hp]
  have b : (if Fill y x then q else 0) ≤ 1 := by split <;> simp [hq]
  have c (z t : S × Finset B) : (if Take R z t then (1 : ℝ) else 0) ≤ 1 :=
    by split <;> norm_num
  unfold rate
  linarith only [a, b, c x y, c y x]

def weight (E : S → ℕ) (p q : ℝ) (x : S × Finset B) : ℝ :=
  (p/q)^(E x.1 + x.2.card)

lemma weight_pos (hp : 0 < p) (hq : 0 < q) (E : S → ℕ) (x : S × Finset B) :
    0 < weight E p q x := pow_pos (div_pos hp hq) _

lemma fill_balance (hq : 0 < q) (E : S → ℕ) (p : ℝ) (x y : S × Finset B) :
    weight E p q x * (if Fill x y then p else 0) =
      weight E p q y * (if Fill x y then q else 0) := by
  by_cases h : Fill x y
  · rw [if_pos h, if_pos h, weight, weight, h.1, h.2.2, ← add_assoc, pow_succ,
      mul_assoc, div_mul_cancel₀ _ hq.ne']
  · simp [h]

theorem conserved_trade (lad : Ladder E R) {x y : S × Finset B} (h : Take R x y) :
    E x.1 + x.2.card = E y.1 + y.2.card := by
  rw [lad _ _ h.1, h.2.2]
  omega

lemma trade_balance (lad : Ladder E R) (p q : ℝ) (x y : S × Finset B) :
    weight E p q x * (if Take R x y then 1 else 0) =
      weight E p q y * (if Take R x y then 1 else 0) := by
  by_cases h : Take R x y
  · rw [weight, weight, conserved_trade lad h]
  · simp [h]

lemma balance (lad : Ladder E R) (hq : 0 < q) (p : ℝ) (x y : S × Finset B) :
    weight E p q x * rate R p q x y = weight E p q y * rate R p q y x := by
  simp only [rate, mul_add]
  rw [fill_balance hq E p x y, fill_balance hq E p y x, trade_balance lad p q x y,
    trade_balance lad p q y x]
  ring

end Exchange

section Communication

variable {S B : Type} [Fintype S] [Fintype B]
variable {R : S → S → Prop} {p q : ℝ}

lemma flip_paths (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (R : S → S → Prop) {x y : S × Finset B} (a : Fill x y) :
    Reach (tick (rate R p q)) x y ∧ Reach (tick (rate R p q)) y x := by
  have hp' := hp.1
  have hq' := hq.1
  constructor
  · apply one_step (rate_le hp.2 hq.2 R)
    rw [rate, if_pos a]
    positivity
  · apply one_step (rate_le hp.2 hq.2 R)
    rw [rate, if_pos a]
    positivity

lemma trade_paths (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    {x y : S × Finset B} (a : Take R x y) :
    Reach (tick (rate R p q)) x y ∧ Reach (tick (rate R p q)) y x := by
  have hp' := hp.1
  have hq' := hq.1
  constructor
  · apply one_step (rate_le hp.2 hq.2 R)
    rw [rate, if_pos a]
    positivity
  · apply one_step (rate_le hp.2 hq.2 R)
    rw [rate, if_pos a]
    positivity

lemma reset (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (R : S → S → Prop) (i : S) (s : Finset B) :
    Reach (tick (rate R p q)) (i, s) (i, ∅) ∧ Reach (tick (rate R p q)) (i, ∅) (i, s) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @insert a s ha ih =>
    have h : Fill (i,s) (i,insert a s) := ⟨rfl, subset_insert a s, card_insert_of_notMem ha⟩
    have path := flip_paths hp hq R h
    exact ⟨Relation.ReflTransGen.trans path.2 ih.1, Relation.ReflTransGen.trans ih.2 path.1⟩

lemma lift_edge (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (b : B) {i j : S} (e : R i j) :
    Reach (tick (rate (B := B) R p q)) (i, ∅) (j, ∅) ∧
    Reach (tick (rate (B := B) R p q)) (j, ∅) (i, ∅) := by
  have t : Take R (i, ({b} : Finset B)) (j, ∅) := ⟨e, empty_subset _, by simp⟩
  have a := reset hp hq R i {b}
  have d := trade_paths hp hq t
  exact ⟨Relation.ReflTransGen.trans a.2 d.1, Relation.ReflTransGen.trans d.2 a.1⟩

theorem communicating [Nonempty B] (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) (conn : Connected R) (x y : S × Finset B) :
    Reach (tick (rate R p q)) x y := by
  obtain ⟨b⟩ := ‹Nonempty B›
  rcases x with ⟨i,s⟩
  rcases y with ⟨j,t⟩
  have bridge : Reach (tick (rate (B := B) R p q)) (i, ∅) (j, ∅) := by
    induction conn i j with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih =>
      apply Relation.ReflTransGen.trans ih
      rcases e with h | h
      · exact (lift_edge hp hq b h).1
      · exact (lift_edge hp hq b h).2
  exact Relation.ReflTransGen.trans (reset hp hq R i s).1
    (Relation.ReflTransGen.trans bridge (reset hp hq R j t).2)

end Communication

section Limit
variable {S B : Type} {R : S → S → Prop} {p q c : ℝ} {E : S → ℕ}

def beta (p q c : ℝ) := Real.log (q/p) / c

def boltzmann (E : S → ℕ) (p q c : ℝ) (i : S) : ℝ :=
  Real.exp (-beta p q c * (c * E i))

lemma odds (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (E : S → ℕ) (i : S) :
    boltzmann E p q c i = (p/q)^(E i) := by
  have a : -beta p q c * (c * E i) = (E i : ℝ) * Real.log (p/q) := by
    rw [beta, Real.log_div hq.ne' hp.ne', Real.log_div hp.ne' hq.ne']
    field_simp
    ring
  rw [boltzmann, a, Real.exp_nat_mul, Real.exp_log (div_pos hp hq)]

def event (a : S) (x : S × Finset B) : ℝ := if x.1 = a then 1 else 0

lemma separate (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (E : S → ℕ) (x : S × Finset B) :
    weight E p q x = boltzmann E p q c x.1 * (p/q)^x.2.card := by
  rw [odds hp hq hc, weight, pow_add]

variable [Fintype S] [Fintype B]

def partProbability (R : S → S → Prop) (p q : ℝ) (a : S) (n : ℕ) (x : S × Finset B) :=
  run (tick (rate R p q)) (event a) n x

theorem nonnegative (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (R : S → S → Prop) (a : S) (n : ℕ) (x : S × Finset B) :
    0 ≤ partProbability R p q a n x := by
  exact run_nonneg (tick_nonneg (rate_nonneg hp.1 hq.1 R) (rate_le hp.2 hq.2 R))
    (f := event a) (fun _ => by unfold event; split <;> norm_num) n x

theorem normalized (R : S → S → Prop) (p q : ℝ) (n : ℕ) (x : S × Finset B) :
    ∑ a, partProbability R p q a n x = 1 := by
  induction n generalizing x with
  | zero =>
    change ∑ a, event a x = 1
    simp [event]
  | succ n ih =>
    simp only [partProbability, run_succ, step]
    rw [sum_comm]
    simp only [← mul_sum]
    unfold partProbability at ih
    simp only [ih, mul_one, stochastic]

lemma flip_chances (lad : Ladder E R) (p q : ℝ) {x y : S × Finset B} (h : Fill x y) :
    tick (rate R p q) x y = p / clock (S × Finset B) ∧
    tick (rate R p q) y x = q / clock (S × Finset B) := by
  have hc := h.2.2
  have ne : x ≠ y := by intro e; subst y; omega
  have no : ¬ Fill y x := by
    intro d
    have := d.2.2
    omega
  have st : ¬ Take R x y := by
    intro d
    have := lad _ _ d.1
    rw [h.1] at this
    omega
  have ts : ¬ Take R y x := by
    intro d
    have := lad _ _ d.1
    rw [h.1] at this
    omega
  simp [tick, rate, h, no, st, ts, ne, Ne.symm ne]

lemma trade_chances (lad : Ladder E R) (p q : ℝ) {x y : S × Finset B} (h : Take R x y) :
    tick (rate R p q) x y = 1 / clock (S × Finset B) ∧
    tick (rate R p q) y x = 1 / clock (S × Finset B) := by
  have he := lad _ _ h.1
  have ab : x.1 ≠ y.1 := by intro e; rw [e] at he; omega
  have ne : x ≠ y := by intro e; subst y; exact ab rfl
  have no : ¬ Take R y x := by
    intro d
    have := lad _ _ d.1
    omega
  have st : ¬ Fill x y := fun d => ab d.1
  have ts : ¬ Fill y x := fun d => ab d.1.symm
  simp [tick, rate, h, no, st, ts, ne, Ne.symm ne]

lemma marginal (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (E : S → ℕ) (a : S) :
    (∑ y : S × Finset B, weight E p q y * event a y) /
    (∑ y : S × Finset B, weight E p q y) =
    boltzmann E p q c a / ∑ i, boltzmann E p q c i := by
  let Z := ∑ s : Finset B, (p/q)^s.card
  have pos : 0 < Z := sum_pos (fun _ _ => pow_pos (div_pos hp hq) _) ⟨∅, mem_univ _⟩
  have num : ∑ y : S × Finset B, weight E p q y * event a y = boltzmann E p q c a * Z := by
    rw [Fintype.sum_prod_type]
    rw [sum_eq_single_of_mem a (mem_univ a)]
    · simp only [event, if_true, mul_one, separate hp hq hc, ← mul_sum, Z]
    · intro i _ h
      simp [event, h]
  have den : ∑ y : S × Finset B, weight E p q y = (∑ i, boltzmann E p q c i) * Z := by
    rw [Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro i _
    simp only [separate hp hq hc, ← mul_sum, Z]
  rw [num, den, mul_div_mul_right _ _ pos.ne']

theorem joint [Nonempty B] (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (lad : Ladder E R) (conn : Connected R) (f : S × Finset B → ℝ) (x : S × Finset B) :
    Tendsto (fun n => run (tick (rate R p q)) f n x) atTop
    (𝓝 ((∑ y, weight E p q y * f y) / (∑ y : S × Finset B, weight E p q y))) := by
  have nn := rate_nonneg (B := B) hp.1 hq.1 R
  have cap := rate_le (B := B) hp.2 hq.2 R
  exact convergence (tick_nonneg nn cap) (weight_pos hp.1 hq.1 E) (stochastic _)
    (clock_balance (balance lad hq.1 p)) (lazy_tick nn cap) (communicating hp hq conn) f x

theorem settles [Nonempty B] (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hc : 0 < c) (lad : Ladder E R) (conn : Connected R) (x : S × Finset B) (a : S) :
    Tendsto (fun n => partProbability R p q a n x) atTop
      (𝓝 (Real.exp (-beta p q c * (c * E a)) / ∑ i, Real.exp (-beta p q c * (c * E i)))) := by
  have h := joint hp hq lad conn (event a) x
  rw [marginal hp.1 hq.1 hc] at h
  exact h

theorem mixture [Nonempty B] (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hc : 0 < c) (lad : Ladder E R) (conn : Connected R)
    (u : S × Finset B → ℝ) (hu : 0 < ∑ x, u x) (a : S) :
    Tendsto (fun n => (∑ x, u x * partProbability R p q a n x) / ∑ x, u x) atTop
      (𝓝 (boltzmann E p q c a / ∑ i, boltzmann E p q c i)) := by
  have h := tendsto_finset_sum univ
    (fun x _ => (settles hp hq hc lad conn x a).const_mul (u x))
  rw [← sum_mul] at h
  simpa only [mul_div_cancel_left₀ _ hu.ne', boltzmann] using h.div_const (∑ x, u x)

end Limit

section Example

def adjacent {d : ℕ} (i j : Fin (d+1)) := j.val = i.val + 1

theorem connected_levels (d : ℕ) : Connected (adjacent (d := d)) := by
  let rel := fun i j : Fin (d+1) => adjacent i j ∨ adjacent j i
  have go (k : ℕ) (hk : k < d+1) :
      Relation.ReflTransGen rel 0 ⟨k,hk⟩ ∧ Relation.ReflTransGen rel ⟨k,hk⟩ 0 := by
    induction k with
    | zero => exact ⟨.refl, .refl⟩
    | succ k ih =>
      have h : k < d+1 := by omega
      have stepUp : rel ⟨k,h⟩ ⟨k+1,hk⟩ := Or.inl rfl
      have stepDown : rel ⟨k+1,hk⟩ ⟨k,h⟩ := Or.inr rfl
      exact ⟨(ih h).1.tail stepUp, (Relation.ReflTransGen.single stepDown).trans (ih h).2⟩
  intro i j
  exact (go i.val i.isLt).2.trans (go j.val j.isLt).1

theorem whole_ladder {d : ℕ} {B : Type} [Fintype B] [Nonempty B] {p q c : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hc : 0 < c)
    (x : Fin (d+1) × Finset B) (a : Fin (d+1)) :
    Tendsto (fun n => partProbability adjacent p q a n x) atTop
      (𝓝 (Real.exp (-beta p q c * (c * a.val)) /
        ∑ i : Fin (d+1), Real.exp (-beta p q c * (c * i.val)))) :=
  settles hp hq hc (E := Fin.val) (fun _ _ h => h) (connected_levels d) x a

end Example

end W35I.T0274

import Mathlib

/-!
# F-0199. No front leaves the cube; no two-wave packet outruns the wave in the ball

Catalog sentence. Derive that the front of the pair law's walk, of the local scalar wave and of a coined four-leg
walk stays inside a cube growing one edge per move, that the walk's front nevertheless leaves the ball of that
radius, and that no packet of two scalar waves moves faster than one edge per move in any direction.

## The objects (all defined in this file, Mathlib only)

* `Place`: three integer axis coordinates. The unit is HALF A CUBE EDGE, so one edge is `2`.
* `leg`: the four legs `(1,1,1)`, `(1,-1,-1)`, `(-1,1,-1)`, `(-1,-1,1)`, the alternate corners of the cube with corners
  `(±1,±1,±1)` (`leg_abs`, `leg_alternate`).
* `Record`, `place`: four accounts with a debit count and a credit count each; the place is each account's net count
  stepped along its leg. A debit on `a` moves the place by `leg a`, a credit on `b` by `-leg b`
  (`place_postDebit`, `place_postCredit`): one posting is half an edge along every axis.
* A MOVE is one of the sixteen debit-and-credit pairs `(a, b)`; it moves the place by `disp (a, b) = leg a - leg b`
  (`place_post`), at most one edge on every axis (`disp_abs_le`).
* THE PAIR LAW: every one of the sixteen pairs has chance one sixteenth. `walkExp N f x` is the mean of `f` over all
  histories of `N` moves from `x`, each history with chance `(1/16)^N`; `walkChance N d` is the chance that `N` moves
  displace the place by `d`; `pairOp` is one move as an operator. `walkExp N = pairOp^[N]` (`walkExp_eq_iterate`),
  and on observables of the place the record's own pair law is `pairOp` (`recordPair_place`).
* THE LOCAL SCALAR WAVE: `IsWave A` is the two-step law `A (N + 2) = 2 * edge (A (N + 1)) - A N`, one step per move,
  with `edge = 2 * pairOp - 1`. The edge step is local: it reads a place and the twelve places one face diagonal
  away (`edge_neighbours`). `IsWaveC c` is the same law with a weight `c` on the edge step; `c = 1` is `IsWave`.
* A COINED FOUR-LEG WALK: `legWalk`, complex amplitudes on (place, leg). One move is: coin, each leg's amplitude out
  along its leg, coin, back along its leg, coin. The coins are arbitrary maps that fix zero and may depend on the place
  and on the move.

## What is proved

1. FRONTS STAY IN THE CUBE (`Within r f`: `f` vanishes wherever some axis coordinate exceeds `r` in size).
   * the pair law's walk: `within_pairOp_iterate` (operator form, for every function of the place), `reach_abs_le` and
     `walk_in_cube` (history form: a displacement of positive chance after `N` moves has every coordinate at most `2N`
     in size, that is `N` edges);
   * the local scalar wave: `within_wave` (and `within_waveC` for every weight);
   * a coined four-leg walk with any coins fixing zero: `within_legWalk`.
2. THE WALK'S FRONT LEAVES THE BALL: `walk_leaves_ball`. After `N ≥ 1` moves the walk sits, with chance at least
   `(1/16)^N`, at a place inside the cube, on its boundary, whose Euclidean length exceeds `2N` (the ball of `N`
   edges).
3. NO PACKET OF TWO SCALAR WAVES OUTRUNS ONE EDGE PER MOVE.
   * `edge_plane`: the edge step multiplies every plane wave by the symbol `edgeSym`.
   * `trav_isWaveC_iff`: the travelling wave `cos (θ·x - N ω)` solves the law exactly when `cos ω = c * edgeSym θ`;
     `trav_isWaveC_iff_freq`: for `ω` in `[0, π]` exactly when `ω = freqC c θ`; `trav_normal_form`: every travelling
     wave that solves the law is the travelling wave of `θ` or of `-θ` at that wave vector's own frequency in `[0, π]`.
     So the frequency is not chosen: it is forced by the law, and every other branch reduces to it.
   * `packet_bound`: `(freqC c q - freqC c p)^2 ≤ (2c)^2 |q - p|^2` for all wave vectors `p`, `q` and `0 ≤ c ≤ 1`
     (Euclidean length); `wave_packet_bound` is the catalog's case `c = 1`.
   * `packet_eq`: the sum of two travelling waves is twice a carrier times an envelope; `packet_envelope_speed`: the
     envelope is carried into itself by one move together with the displacement `envVel`, which points along `q - p`
     and has squared length at most `(2c)^2`: at most `2` place units, one edge, per move, whatever the direction of
     `q - p`.
   * `packet_bound_attained`: along an axis the bound is met exactly.
4. THE SCALAR LAW IS THE LAW OF A LEG SUM: `flat_legSum_wave`. For the four-leg walk whose coin is the reflection
   `flatCoin` (twice the mean of the four leg amplitudes less the amplitude; a coined four-leg walk by `legWalk_flat`),
   the sum of the four leg amplitudes obeys the scalar two-step law exactly, for every start. So within this file the
   scalar law is not a separate assumption: it is the law of the summed amplitude of that walk.
5. `no_front_leaves_the_cube_no_packet_outruns_the_wave`: the catalog sentence in one statement.

## Scope, said plainly

* Every statement is about the objects defined above. Nothing here says which physical thing obeys the scalar two-step
  law; the theorems hold for the recursion itself.
* A packet is the sum of two travelling waves at their forced frequencies in `[0, π]`. A frequency is only fixed up to
  sign and whole turns; `trav_normal_form` shows every travelling solution is one of these, with `θ` or `-θ`.
* The speed bounded is that of the displacement `envVel` along `q - p`. Time is counted in whole moves, so the same
  envelope is also carried by other displacements (add any vector across `q - p`, or a whole turn of its phase); the
  bound is for `envVel` at the forced frequencies, not for those. Packets of more than two waves are not treated.
* The front statements are about where a function can be nonzero, measured by the largest axis coordinate. In that
  measure the bound is met: `walk_leaves_ball` places the walk on the cube's boundary.
* Not in this file: any statement about a law of motion other than the pair law, the scalar two-step law and the
  coined four-leg walk defined above.
-/

namespace W43_F0199

open Real

/-! ## 1. The place, the four legs, the record -/

/-- A place: three axis coordinates, in units of half a cube edge. -/
abbrev Place := Fin 3 → ℤ

/-- The four legs: the alternate corners of the cube with corners `(±1, ±1, ±1)`. -/
def leg : Fin 4 → Place := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- Every leg has every axis coordinate of size one: a posting is half an edge along every axis. -/
theorem leg_abs : ∀ (a : Fin 4) (i : Fin 3), |leg a i| = 1 := by decide

/-- The legs are alternate corners: the product of the three coordinates is `+1`, and no two legs agree. -/
theorem leg_alternate :
    (∀ a : Fin 4, leg a 0 * leg a 1 * leg a 2 = 1) ∧ ∀ a b : Fin 4, leg a = leg b → a = b := by decide

/-- A record of four accounts: a debit count and a credit count for each account. -/
structure Record where
  /-- the debit count of each account -/
  debit : Fin 4 → ℤ
  /-- the credit count of each account -/
  credit : Fin 4 → ℤ

/-- A posting to the debit side of account `a`. -/
def postDebit (a : Fin 4) (r : Record) : Record :=
  ⟨fun c => if c = a then r.debit c + 1 else r.debit c, r.credit⟩

/-- A posting to the credit side of account `b`. -/
def postCredit (b : Fin 4) (r : Record) : Record :=
  ⟨r.debit, fun c => if c = b then r.credit c + 1 else r.credit c⟩

/-- The place of a record: each account's net count (debits less credits) stepped along its leg. -/
def place (r : Record) : Place := fun i => ∑ a : Fin 4, (r.debit a - r.credit a) * leg a i

/-- A debit on account `a` moves the place by `leg a`. -/
theorem place_postDebit (a : Fin 4) (r : Record) : place (postDebit a r) = place r + leg a := by
  funext i
  have h : ∀ c : Fin 4, ((if c = a then r.debit c + 1 else r.debit c) - r.credit c) * leg c i =
      (r.debit c - r.credit c) * leg c i + (if c = a then leg c i else 0) := by
    intro c
    split_ifs <;> ring
  simp only [place, postDebit, Pi.add_apply]
  rw [Finset.sum_congr rfl (fun c _ => h c), Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a,
    if_pos (Finset.mem_univ a)]

/-- A credit on account `b` moves the place by `-leg b`. -/
theorem place_postCredit (b : Fin 4) (r : Record) : place (postCredit b r) = place r - leg b := by
  funext i
  have h : ∀ c : Fin 4, (r.debit c - (if c = b then r.credit c + 1 else r.credit c)) * leg c i =
      (r.debit c - r.credit c) * leg c i - (if c = b then leg c i else 0) := by
    intro c
    split_ifs <;> ring
  simp only [place, postCredit, Pi.sub_apply]
  rw [Finset.sum_congr rfl (fun c _ => h c), Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ b,
    if_pos (Finset.mem_univ b)]

/-! ## 2. The sixteen moves and the pair law -/

/-- One move: a debit on account `p.1` with a credit on account `p.2`, one of the sixteen debit-and-credit pairs. -/
def post (p : Fin 4 × Fin 4) (r : Record) : Record := postCredit p.2 (postDebit p.1 r)

/-- The displacement of the place by one move. -/
def disp (p : Fin 4 × Fin 4) : Place := leg p.1 - leg p.2

/-- A move displaces the record's place by `disp`. -/
theorem place_post (p : Fin 4 × Fin 4) (r : Record) : place (post p r) = place r + disp p := by
  rw [post, place_postCredit, place_postDebit, disp, add_sub_assoc]

/-- One move changes every axis coordinate by at most `2`: one edge. -/
theorem disp_abs_le (p : Fin 4 × Fin 4) (i : Fin 3) : |disp p i| ≤ 2 := by
  have h := abs_sub_le (leg p.1 i) 0 (leg p.2 i)
  rw [sub_zero, zero_sub, abs_neg, leg_abs, leg_abs] at h
  show |leg p.1 i - leg p.2 i| ≤ 2
  linarith

/-- **The pair law** as an operator on functions of the place: the mean over the sixteen debit-and-credit pairs, each
with chance one sixteenth. `pairOp f x` is the expected value of `f` one move after the place `x`. -/
noncomputable def pairOp (f : Place → ℝ) (x : Place) : ℝ := (1 / 16) * ∑ p : Fin 4 × Fin 4, f (x + disp p)

/-- The pair law on the record itself: the mean of an observable of the record over the sixteen moves. -/
noncomputable def recordPair (g : Record → ℝ) (r : Record) : ℝ := (1 / 16) * ∑ p : Fin 4 × Fin 4, g (post p r)

/-- On observables of the place, the record's pair law is `pairOp`. -/
theorem recordPair_place (f : Place → ℝ) (r : Record) :
    recordPair (fun s => f (place s)) r = pairOp f (place r) := by
  simp only [recordPair, pairOp, place_post]

/-- The place reached from the origin by a history of `N` moves. -/
def reach {N : ℕ} (h : Fin N → Fin 4 × Fin 4) : Place := ∑ k : Fin N, disp (h k)

/-- A history of `N + 1` moves: one move and a history of `N` moves. -/
theorem reach_cons {N : ℕ} (p : Fin 4 × Fin 4) (h : Fin N → Fin 4 × Fin 4) :
    reach (Fin.cons p h : Fin (N + 1) → Fin 4 × Fin 4) = reach h + disp p := by
  simp only [reach, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  exact add_comm _ _

/-- **The pair law's walk**: the expected value of `f` after `N` moves from the place `x`. Every history of `N` moves
has the chance `(1/16)^N`. -/
noncomputable def walkExp (N : ℕ) (f : Place → ℝ) (x : Place) : ℝ :=
  (1 / 16) ^ N * ∑ h : Fin N → Fin 4 × Fin 4, f (x + reach h)

/-- No move: the walk stays. -/
theorem walkExp_zero (f : Place → ℝ) (x : Place) : walkExp 0 f x = f x := by
  simp [walkExp, reach]

/-- The last move of `N + 1` moves is one application of the pair law. -/
theorem walkExp_succ (N : ℕ) (f : Place → ℝ) (x : Place) : walkExp (N + 1) f x = walkExp N (pairOp f) x := by
  have e : (∑ g : Fin (N + 1) → Fin 4 × Fin 4, f (x + reach g)) =
      ∑ h : Fin N → Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4, f (x + reach h + disp p) := by
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (N + 1) => Fin 4 × Fin 4)
      (fun q => f (x + reach (Fin.cons q.1 q.2 : Fin (N + 1) → Fin 4 × Fin 4))) (fun g => f (x + reach g))
      (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun p _ => ?_
    rw [reach_cons, add_assoc]
  simp only [walkExp, pairOp, e, ← Finset.mul_sum]
  ring

/-- **The walk of `N` independent moves is the pair law applied `N` times.** -/
theorem walkExp_eq_iterate : ∀ (N : ℕ) (f : Place → ℝ) (x : Place), walkExp N f x = (pairOp^[N] f) x
  | 0, f, x => walkExp_zero f x
  | N + 1, f, x => by
      rw [walkExp_succ, walkExp_eq_iterate N (pairOp f) x, Function.iterate_succ_apply]

/-- The chance that `N` moves of the pair law displace the place by `d`: the number of histories that reach `d`, each
with chance `(1/16)^N`. -/
noncomputable def walkChance (N : ℕ) (d : Place) : ℝ :=
  (1 / 16) ^ N * ((Finset.univ.filter fun h : Fin N → Fin 4 × Fin 4 => reach h = d).card : ℝ)

/-- The chance of the displacement `d` is the walk's mean of the mark of the place `x + d`. -/
theorem walkChance_eq_walkExp (N : ℕ) (x d : Place) :
    walkExp N (fun y => if y = x + d then 1 else 0) x = walkChance N d := by
  simp [walkExp, walkChance, Finset.sum_boole]

/-- A displacement has positive chance exactly when some history reaches it. -/
theorem walkChance_pos_iff (N : ℕ) (d : Place) :
    0 < walkChance N d ↔ ∃ h : Fin N → Fin 4 × Fin 4, reach h = d := by
  have hp : (0 : ℝ) < (1 / 16) ^ N := by positivity
  unfold walkChance
  rw [mul_pos_iff_of_pos_left hp, Nat.cast_pos, Finset.card_pos]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, (Finset.mem_filter.mp hh).2⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩⟩

/-! ## 3. Fronts in the cube: the pair law's walk -/

/-- `f` vanishes wherever some axis coordinate exceeds `r` in size: `f` lives in the cube of half side `r`. -/
def Within (r : ℤ) (f : Place → ℝ) : Prop := ∀ x : Place, (∃ i : Fin 3, r < |x i|) → f x = 0

/-- A larger cube holds what a smaller one holds. -/
theorem within_mono {r s : ℤ} (hrs : r ≤ s) {f : Place → ℝ} (h : Within r f) : Within s f := by
  intro x hx
  obtain ⟨i, hi⟩ := hx
  exact h x ⟨i, lt_of_le_of_lt hrs hi⟩

/-- A place more than `r + 2` out on some axis is still more than `r` out after one move. -/
theorem far_add_disp (r : ℤ) (x : Place) (p : Fin 4 × Fin 4) (h : ∃ i : Fin 3, r + 2 < |x i|) :
    ∃ i : Fin 3, r < |(x + disp p) i| := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  have h1 := disp_abs_le p i
  have h2 := abs_sub_abs_le_abs_sub (x i) (-(disp p i))
  rw [abs_neg, sub_neg_eq_add] at h2
  show r < |x i + disp p i|
  linarith

/-- **One move of the pair law moves the front by at most one edge on every axis.** -/
theorem within_pairOp {r : ℤ} {f : Place → ℝ} (h : Within r f) : Within (r + 2) (pairOp f) := by
  intro x hx
  simp only [pairOp]
  rw [Finset.sum_eq_zero (fun p _ => h _ (far_add_disp r x p hx)), mul_zero]

/-- **The front of the pair law's walk stays in the cube that grows one edge per move** (operator form: for every
function of the place). -/
theorem within_pairOp_iterate {r : ℤ} {f : Place → ℝ} (h : Within r f) :
    ∀ N : ℕ, Within (r + 2 * (N : ℤ)) (pairOp^[N] f)
  | 0 => by simpa using h
  | N + 1 => by
      rw [Function.iterate_succ_apply']
      have hN := within_pairOp (within_pairOp_iterate h N)
      refine within_mono ?_ hN
      push_cast
      linarith

/-- **No history leaves the cube**: after `N` moves every axis coordinate has changed by at most `2N` place units,
that is `N` edges. -/
theorem reach_abs_le {N : ℕ} (h : Fin N → Fin 4 × Fin 4) (i : Fin 3) : |reach h i| ≤ 2 * (N : ℤ) := by
  have e : reach h i = ∑ k : Fin N, disp (h k) i := by
    simp only [reach, Finset.sum_apply]
  rw [e]
  calc |∑ k : Fin N, disp (h k) i| ≤ ∑ k : Fin N, |disp (h k) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin N, (2 : ℤ) := Finset.sum_le_sum fun k _ => disp_abs_le (h k) i
    _ = 2 * (N : ℤ) := by simp [mul_comm]

/-- **The front of the pair law's walk stays in the cube** (history form): a displacement of positive chance after `N`
moves has every axis coordinate at most `2N` in size. -/
theorem walk_in_cube (N : ℕ) (d : Place) (h : 0 < walkChance N d) (i : Fin 3) : |d i| ≤ 2 * (N : ℤ) := by
  obtain ⟨g, hg⟩ := (walkChance_pos_iff N d).mp h
  rw [← hg]
  exact reach_abs_le g i

/-- The place reached by the same move made `N` times. -/
theorem reach_const (N : ℕ) (p : Fin 4 × Fin 4) (i : Fin 3) :
    reach (Function.const (Fin N) p) i = (N : ℤ) * disp p i := by
  simp [reach, Finset.sum_apply]

/-- **The walk's front leaves the ball.** After `N ≥ 1` moves the walk is found, with chance at least `(1/16)^N`, at
the place `N·(2, 2, 0)`: inside the cube and on its boundary (first coordinate exactly `2N`), at squared Euclidean
distance `8N²`, beyond the ball of radius `2N` place units (`N` edges). -/
theorem walk_leaves_ball (N : ℕ) (hN : 0 < N) :
    ∃ d : Place, (1 / 16 : ℝ) ^ N ≤ walkChance N d ∧ (∀ i : Fin 3, |d i| ≤ 2 * (N : ℤ)) ∧ d 0 = 2 * (N : ℤ) ∧
      (2 * (N : ℤ)) ^ 2 < d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
  have d0 : disp ((0 : Fin 4), (3 : Fin 4)) 0 = 2 := by decide
  have d1 : disp ((0 : Fin 4), (3 : Fin 4)) 1 = 2 := by decide
  have d2 : disp ((0 : Fin 4), (3 : Fin 4)) 2 = 0 := by decide
  refine ⟨reach (Function.const (Fin N) ((0 : Fin 4), (3 : Fin 4))), ?_, fun i => reach_abs_le _ i, ?_, ?_⟩
  · have hc : 1 ≤ (Finset.univ.filter fun h : Fin N → Fin 4 × Fin 4 =>
        reach h = reach (Function.const (Fin N) ((0 : Fin 4), (3 : Fin 4)))).card :=
      Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hc' : (1 : ℝ) ≤ ((Finset.univ.filter fun h : Fin N → Fin 4 × Fin 4 =>
        reach h = reach (Function.const (Fin N) ((0 : Fin 4), (3 : Fin 4)))).card : ℝ) := by exact_mod_cast hc
    unfold walkChance
    calc (1 / 16 : ℝ) ^ N = (1 / 16) ^ N * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hc' (by positivity)
  · rw [reach_const, d0]
    ring
  · rw [reach_const, reach_const, reach_const, d0, d1, d2]
    have hpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    nlinarith [mul_pos hpos hpos]

/-! ## 4. The local scalar wave and its front -/

/-- **The edge step**: twice the pair law less the identity. -/
noncomputable def edge (f : Place → ℝ) (x : Place) : ℝ := 2 * pairOp f x - f x

/-- The twelve face diagonals: two coordinates `±2`, one `0`. -/
def faces : List Place :=
  [![0, 2, 2], ![0, 2, -2], ![0, -2, 2], ![0, -2, -2], ![2, 0, 2], ![2, 0, -2], ![-2, 0, 2], ![-2, 0, -2],
    ![2, 2, 0], ![2, -2, 0], ![-2, 2, 0], ![-2, -2, 0]]

/-- The sixteen displacements: four stays and the twelve face diagonals. -/
theorem disp_table :
    disp (0, 0) = 0 ∧ disp (1, 1) = 0 ∧ disp (2, 2) = 0 ∧ disp (3, 3) = 0 ∧
    disp (0, 1) = ![0, 2, 2] ∧ disp (0, 2) = ![2, 0, 2] ∧ disp (0, 3) = ![2, 2, 0] ∧
    disp (1, 0) = ![0, -2, -2] ∧ disp (1, 2) = ![2, -2, 0] ∧ disp (1, 3) = ![2, 0, -2] ∧
    disp (2, 0) = ![-2, 0, -2] ∧ disp (2, 1) = ![-2, 2, 0] ∧ disp (2, 3) = ![0, 2, -2] ∧
    disp (3, 0) = ![-2, -2, 0] ∧ disp (3, 1) = ![-2, 0, 2] ∧ disp (3, 2) = ![0, -2, 2] := by decide

/-- **The pair law is a stay with chance one quarter and each of the twelve face diagonals with chance one
sixteenth.** -/
theorem pairOp_neighbours (f : Place → ℝ) (x : Place) :
    pairOp f x = (1 / 4) * f x + (1 / 16) * (faces.map fun d => f (x + d)).sum := by
  obtain ⟨h00, h11, h22, h33, h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32⟩ := disp_table
  simp only [pairOp, Fintype.sum_prod_type, Fin.sum_univ_four, h00, h11, h22, h33, h01, h02, h03, h10, h12, h13,
    h20, h21, h23, h30, h31, h32, add_zero, faces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- **The edge step is local**: it reads the place itself and the twelve places one face diagonal away. -/
theorem edge_neighbours (f : Place → ℝ) (x : Place) :
    edge f x = (1 / 8) * (faces.map fun d => f (x + d)).sum - (1 / 2) * f x := by
  rw [edge, pairOp_neighbours]
  ring

/-- The scalar two-step law with weight `c` on the edge step: `A (N + 2) = 2 c · edge (A (N + 1)) - A N`. -/
def IsWaveC (c : ℝ) (A : ℕ → Place → ℝ) : Prop :=
  ∀ (N : ℕ) (x : Place), A (N + 2) x = 2 * (c * edge (A (N + 1)) x) - A N x

/-- **The local scalar wave**: `A (N + 2) = 2 · edge (A (N + 1)) - A N`, one step `N` per move. -/
def IsWave (A : ℕ → Place → ℝ) : Prop := ∀ (N : ℕ) (x : Place), A (N + 2) x = 2 * edge (A (N + 1)) x - A N x

/-- The local scalar wave is the law with weight one. -/
theorem isWaveC_one (A : ℕ → Place → ℝ) : IsWaveC 1 A ↔ IsWave A := by
  simp only [IsWaveC, IsWave, one_mul]

/-- The wave with the first two values `f0` and `f1`: the law fixes all later values. -/
noncomputable def waveFrom (c : ℝ) (f0 f1 : Place → ℝ) : ℕ → Place → ℝ
  | 0 => f0
  | 1 => f1
  | N + 2 => fun x => 2 * (c * edge (waveFrom c f0 f1 (N + 1)) x) - waveFrom c f0 f1 N x

/-- Every pair of first two values carries a wave. -/
theorem waveFrom_isWaveC (c : ℝ) (f0 f1 : Place → ℝ) : IsWaveC c (waveFrom c f0 f1) := fun _ _ => rfl

/-- **The edge step moves the front by at most one edge.** -/
theorem within_edge {r : ℤ} {f : Place → ℝ} (h : Within r f) : Within (r + 2) (edge f) := by
  intro x hx
  have e1 := within_pairOp h x hx
  have e2 := within_mono (by linarith : r ≤ r + 2) h x hx
  simp only [edge, e1, e2]
  norm_num

/-- The front of a wave of the scalar law with any weight stays in the cube that grows one edge per move. -/
theorem within_waveC {c : ℝ} {A : ℕ → Place → ℝ} (hA : IsWaveC c A) {r : ℤ} (h0 : Within r (A 0))
    (h1 : Within (r + 2) (A 1)) :
    ∀ N : ℕ, Within (r + 2 * (N : ℤ)) (A N) ∧ Within (r + 2 * ((N + 1 : ℕ) : ℤ)) (A (N + 1))
  | 0 => ⟨by simpa using h0, by simpa using h1⟩
  | N + 1 => by
      obtain ⟨ha, hb⟩ := within_waveC hA h0 h1 N
      refine ⟨hb, ?_⟩
      intro x hx
      have e1 : edge (A (N + 1)) x = 0 := by
        refine within_edge hb x ?_
        obtain ⟨i, hi⟩ := hx
        exact ⟨i, by push_cast at hi ⊢; linarith⟩
      have e2 : A N x = 0 := by
        refine ha x ?_
        obtain ⟨i, hi⟩ := hx
        exact ⟨i, by push_cast at hi ⊢; linarith⟩
      have e := hA N x
      rw [e1, e2] at e
      show A (N + 2) x = 0
      rw [e]
      ring

/-- **The front of the local scalar wave stays in the cube that grows one edge per move**: a wave that starts within
`r` (and within `r + 2` one move later) is within `r + 2N` after `N` moves. -/
theorem within_wave {A : ℕ → Place → ℝ} (hA : IsWave A) {r : ℤ} (h0 : Within r (A 0)) (h1 : Within (r + 2) (A 1))
    (N : ℕ) : Within (r + 2 * (N : ℤ)) (A N) :=
  (within_waveC ((isWaveC_one A).mpr hA) h0 h1 N).1

/-! ## 5. A coined four-leg walk and its front -/

/-- An amplitude field of the four-leg walk: at each place one complex amplitude for each leg. -/
abbrev Amp := Place → Fin 4 → ℂ

/-- The amplitude field vanishes wherever some axis coordinate exceeds `r` in size. -/
def WithinV (r : ℤ) (ψ : Amp) : Prop := ∀ x : Place, (∃ i : Fin 3, r < |x i|) → ψ x = 0

/-- Each leg's amplitude moves out along its own leg. -/
def shiftOut (ψ : Amp) : Amp := fun x a => ψ (x - leg a) a

/-- Each leg's amplitude moves back along its own leg. -/
def shiftBack (ψ : Amp) : Amp := fun x a => ψ (x + leg a) a

/-- A coin at every place; the coin may depend on the place. -/
def coinAt (c : Place → (Fin 4 → ℂ) → (Fin 4 → ℂ)) (ψ : Amp) : Amp := fun x => c x (ψ x)

/-- One move of the coined four-leg walk: coin, out along the legs, coin, back along the legs, coin. -/
def legStep (c1 c2 c3 : Place → (Fin 4 → ℂ) → (Fin 4 → ℂ)) (ψ : Amp) : Amp :=
  coinAt c3 (shiftBack (coinAt c2 (shiftOut (coinAt c1 ψ))))

/-- A coined four-leg walk whose three coins may change from move to move. -/
noncomputable def legWalk (c1 c2 c3 : ℕ → Place → (Fin 4 → ℂ) → (Fin 4 → ℂ)) (ψ : Amp) : ℕ → Amp
  | 0 => ψ
  | N + 1 => legStep (c1 N) (c2 N) (c3 N) (legWalk c1 c2 c3 ψ N)

/-- A place more than `r + 1` out on some axis is more than `r` out one leg back. -/
theorem far_sub_leg (r : ℤ) (x : Place) (a : Fin 4) (h : ∃ i : Fin 3, r + 1 < |x i|) :
    ∃ i : Fin 3, r < |(x - leg a) i| := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  have h1 := leg_abs a i
  have h2 := abs_sub_abs_le_abs_sub (x i) (leg a i)
  show r < |x i - leg a i|
  linarith

/-- A place more than `r + 1` out on some axis is more than `r` out one leg on. -/
theorem far_add_leg (r : ℤ) (x : Place) (a : Fin 4) (h : ∃ i : Fin 3, r + 1 < |x i|) :
    ∃ i : Fin 3, r < |(x + leg a) i| := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  have h1 := leg_abs a i
  have h2 := abs_sub_abs_le_abs_sub (x i) (-(leg a i))
  rw [abs_neg, sub_neg_eq_add] at h2
  show r < |x i + leg a i|
  linarith

/-- The shift out moves the front by at most half an edge on every axis. -/
theorem within_shiftOut {r : ℤ} {ψ : Amp} (h : WithinV r ψ) : WithinV (r + 1) (shiftOut ψ) := by
  intro x hx
  funext a
  exact congrFun (h (x - leg a) (far_sub_leg r x a hx)) a

/-- The shift back moves the front by at most half an edge on every axis. -/
theorem within_shiftBack {r : ℤ} {ψ : Amp} (h : WithinV r ψ) : WithinV (r + 1) (shiftBack ψ) := by
  intro x hx
  funext a
  exact congrFun (h (x + leg a) (far_add_leg r x a hx)) a

/-- A coin that fixes zero does not move the front, whatever its dependence on the place. -/
theorem within_coinAt {c : Place → (Fin 4 → ℂ) → (Fin 4 → ℂ)} (hc : ∀ x, c x 0 = 0) {r : ℤ} {ψ : Amp}
    (h : WithinV r ψ) : WithinV r (coinAt c ψ) := by
  intro x hx
  show c x (ψ x) = 0
  rw [h x hx]
  exact hc x

/-- A larger cube holds what a smaller one holds. -/
theorem withinV_mono {r s : ℤ} (hrs : r ≤ s) {ψ : Amp} (h : WithinV r ψ) : WithinV s ψ := by
  intro x hx
  obtain ⟨i, hi⟩ := hx
  exact h x ⟨i, lt_of_le_of_lt hrs hi⟩

/-- **One move of a coined four-leg walk moves the front by at most one edge on every axis**, for any coins that fix
zero. -/
theorem within_legStep {c1 c2 c3 : Place → (Fin 4 → ℂ) → (Fin 4 → ℂ)} (h1 : ∀ x, c1 x 0 = 0)
    (h2 : ∀ x, c2 x 0 = 0) (h3 : ∀ x, c3 x 0 = 0) {r : ℤ} {ψ : Amp} (h : WithinV r ψ) :
    WithinV (r + 2) (legStep c1 c2 c3 ψ) := by
  have s5 := within_coinAt h3 (within_shiftBack (within_coinAt h2 (within_shiftOut (within_coinAt h1 h))))
  exact withinV_mono (by linarith) s5

/-- **The front of a coined four-leg walk stays in the cube that grows one edge per move**, for any coins that fix
zero, whatever their dependence on the place and on the move. -/
theorem within_legWalk (c1 c2 c3 : ℕ → Place → (Fin 4 → ℂ) → (Fin 4 → ℂ)) (h1 : ∀ n x, c1 n x 0 = 0)
    (h2 : ∀ n x, c2 n x 0 = 0) (h3 : ∀ n x, c3 n x 0 = 0) {r : ℤ} {ψ : Amp} (h : WithinV r ψ) :
    ∀ N : ℕ, WithinV (r + 2 * (N : ℤ)) (legWalk c1 c2 c3 ψ N)
  | 0 => by simpa [legWalk] using h
  | N + 1 => by
      have hN := within_legStep (h1 N) (h2 N) (h3 N) (within_legWalk c1 c2 c3 h1 h2 h3 h N)
      show WithinV (r + 2 * ((N + 1 : ℕ) : ℤ)) (legStep (c1 N) (c2 N) (c3 N) (legWalk c1 c2 c3 ψ N))
      refine withinV_mono ?_ hN
      push_cast
      linarith

/-! ## 6. Plane waves: the symbol of the pair law and of the edge step -/

/-- The phase of the wave vector `θ` (radians per place unit) at the place `x`. -/
def phase (θ : Fin 3 → ℝ) (x : Place) : ℝ := θ 0 * (x 0 : ℝ) + θ 1 * (x 1 : ℝ) + θ 2 * (x 2 : ℝ)

/-- The phase is additive in the place. -/
theorem phase_add (θ : Fin 3 → ℝ) (x y : Place) : phase θ (x + y) = phase θ x + phase θ y := by
  simp only [phase, Pi.add_apply, Int.cast_add]
  ring

/-- The phase of a move is the phase of its debit leg less the phase of its credit leg. -/
theorem phase_disp (θ : Fin 3 → ℝ) (p : Fin 4 × Fin 4) :
    phase θ (disp p) = phase θ (leg p.1) - phase θ (leg p.2) := by
  simp only [phase, disp, Pi.sub_apply, Int.cast_sub]
  ring

/-- The phase of the opposite wave vector. -/
theorem phase_neg (θ : Fin 3 → ℝ) (x : Place) : phase (fun i => -θ i) x = -phase θ x := by
  simp only [phase]
  ring

/-- The phases of the four legs. -/
theorem phase_leg (θ : Fin 3 → ℝ) :
    phase θ (leg 0) = θ 0 + θ 1 + θ 2 ∧ phase θ (leg 1) = θ 0 - θ 1 - θ 2 ∧
      phase θ (leg 2) = -θ 0 + θ 1 - θ 2 ∧ phase θ (leg 3) = -θ 0 - θ 1 + θ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [phase, leg]
  · simp [phase, leg]
    ring
  · simp [phase, leg]
    ring
  · simp [phase, leg]
    ring

/-- The four legs, cosine. -/
theorem legs_cos (t0 t1 t2 : ℝ) :
    cos (t0 + t1 + t2) + cos (t0 - t1 - t2) + cos (-t0 + t1 - t2) + cos (-t0 - t1 + t2) =
      4 * (cos t0 * cos t1 * cos t2) := by
  simp only [cos_add, cos_sub, sin_add, sin_sub, cos_neg, sin_neg]
  ring

/-- The four legs, sine. -/
theorem legs_sin (t0 t1 t2 : ℝ) :
    sin (t0 + t1 + t2) + sin (t0 - t1 - t2) + sin (-t0 + t1 - t2) + sin (-t0 - t1 + t2) =
      -(4 * (sin t0 * sin t1 * sin t2)) := by
  simp only [cos_add, cos_sub, sin_add, sin_sub, cos_neg, sin_neg]
  ring

/-- The sixteen pairs, cosine. -/
theorem sum16_cos (Φ τ0 τ1 τ2 τ3 : ℝ) :
    cos (Φ + (τ0 - τ0)) + cos (Φ + (τ0 - τ1)) + cos (Φ + (τ0 - τ2)) + cos (Φ + (τ0 - τ3)) +
      (cos (Φ + (τ1 - τ0)) + cos (Φ + (τ1 - τ1)) + cos (Φ + (τ1 - τ2)) + cos (Φ + (τ1 - τ3))) +
      (cos (Φ + (τ2 - τ0)) + cos (Φ + (τ2 - τ1)) + cos (Φ + (τ2 - τ2)) + cos (Φ + (τ2 - τ3))) +
      (cos (Φ + (τ3 - τ0)) + cos (Φ + (τ3 - τ1)) + cos (Φ + (τ3 - τ2)) + cos (Φ + (τ3 - τ3))) =
      cos Φ * ((cos τ0 + cos τ1 + cos τ2 + cos τ3) ^ 2 + (sin τ0 + sin τ1 + sin τ2 + sin τ3) ^ 2) := by
  simp only [cos_add, cos_sub, sin_sub]
  ring

/-- **The pair law's symbol**: its eigenvalue on the plane wave of wave vector `θ`. -/
noncomputable def pairSym (θ : Fin 3 → ℝ) : ℝ :=
  (cos (θ 0) * cos (θ 1) * cos (θ 2)) ^ 2 + (sin (θ 0) * sin (θ 1) * sin (θ 2)) ^ 2

/-- **The edge step's symbol.** -/
noncomputable def edgeSym (θ : Fin 3 → ℝ) : ℝ := 2 * pairSym θ - 1

/-- **The pair law multiplies every plane wave by its symbol.** -/
theorem pairOp_plane (θ : Fin 3 → ℝ) (s : ℝ) (x : Place) :
    pairOp (fun y => cos (phase θ y + s)) x = pairSym θ * cos (phase θ x + s) := by
  obtain ⟨l0, l1, l2, l3⟩ := phase_leg θ
  have e : ∀ p : Fin 4 × Fin 4, cos (phase θ (x + disp p) + s) =
      cos (phase θ x + s + (phase θ (leg p.1) - phase θ (leg p.2))) := fun p => by
    rw [phase_add, phase_disp, add_right_comm]
  have h16 := sum16_cos (phase θ x + s) (θ 0 + θ 1 + θ 2) (θ 0 - θ 1 - θ 2) (-θ 0 + θ 1 - θ 2) (-θ 0 - θ 1 + θ 2)
  rw [legs_cos, legs_sin] at h16
  simp only [pairOp, e, Fintype.sum_prod_type, Fin.sum_univ_four, l0, l1, l2, l3, pairSym]
  linear_combination (1 / 16) * h16

/-- **The edge step multiplies every plane wave by its symbol.** -/
theorem edge_plane (θ : Fin 3 → ℝ) (s : ℝ) (x : Place) :
    edge (fun y => cos (phase θ y + s)) x = edgeSym θ * cos (phase θ x + s) := by
  simp only [edge, pairOp_plane, edgeSym]
  ring

/-- The pair symbol is a chance: it is not negative. -/
theorem pairSym_nonneg (θ : Fin 3 → ℝ) : 0 ≤ pairSym θ := by
  unfold pairSym
  positivity

/-- The pair symbol is at most one. -/
theorem pairSym_le_one (θ : Fin 3 → ℝ) : pairSym θ ≤ 1 := by
  have e0 : sin (θ 0) ^ 2 = 1 - cos (θ 0) ^ 2 := by linarith [sin_sq_add_cos_sq (θ 0)]
  have e1 : sin (θ 1) ^ 2 = 1 - cos (θ 1) ^ 2 := by linarith [sin_sq_add_cos_sq (θ 1)]
  have e2 : sin (θ 2) ^ 2 = 1 - cos (θ 2) ^ 2 := by linarith [sin_sq_add_cos_sq (θ 2)]
  have hT : pairSym θ = cos (θ 0) ^ 2 * cos (θ 1) ^ 2 * cos (θ 2) ^ 2 +
      (1 - cos (θ 0) ^ 2) * (1 - cos (θ 1) ^ 2) * (1 - cos (θ 2) ^ 2) := by
    rw [← e0, ← e1, ← e2, pairSym]
    ring
  rw [hT]
  nlinarith [mul_nonneg (sq_nonneg (cos (θ 0))) (sub_nonneg.mpr (cos_sq_le_one (θ 1))),
    mul_nonneg (sq_nonneg (cos (θ 1))) (sub_nonneg.mpr (cos_sq_le_one (θ 2))),
    mul_nonneg (sq_nonneg (cos (θ 2))) (sub_nonneg.mpr (cos_sq_le_one (θ 0)))]

/-- The edge symbol lies between `-1` and `1`. -/
theorem edgeSym_bounds (θ : Fin 3 → ℝ) : -1 ≤ edgeSym θ ∧ edgeSym θ ≤ 1 := by
  have h0 := pairSym_nonneg θ
  have h1 := pairSym_le_one θ
  unfold edgeSym
  constructor <;> linarith

/-- The edge symbol does not see the sign of the wave vector. -/
theorem edgeSym_neg (θ : Fin 3 → ℝ) : edgeSym (fun i => -θ i) = edgeSym θ := by
  simp only [edgeSym, pairSym, cos_neg, sin_neg]
  ring

/-! ## 7. Travelling waves and the forced frequency -/

/-- The travelling plane wave with wave vector `θ` and frequency `ω` per move. -/
noncomputable def trav (θ : Fin 3 → ℝ) (ω : ℝ) (N : ℕ) (x : Place) : ℝ := cos (phase θ x - N * ω)

/-- The edge step multiplies a travelling wave by the symbol. -/
theorem edge_trav (θ : Fin 3 → ℝ) (ω : ℝ) (N : ℕ) (x : Place) :
    edge (trav θ ω N) x = edgeSym θ * trav θ ω N x := by
  have e : trav θ ω N = fun y => cos (phase θ y + -(N * ω)) := by
    funext y
    simp only [trav, sub_eq_add_neg]
  rw [e, edge_plane]

/-- Two neighbouring steps of a cosine. -/
theorem cos_sub_add_cos_add (u ω : ℝ) : cos (u - ω) + cos (u + ω) = 2 * (cos ω * cos u) := by
  rw [cos_sub, cos_add]
  ring

/-- Three consecutive values of a travelling wave. -/
theorem trav_step (θ : Fin 3 → ℝ) (ω : ℝ) (N : ℕ) (x : Place) :
    trav θ ω (N + 2) x + trav θ ω N x = 2 * (cos ω * trav θ ω (N + 1) x) := by
  have h := cos_sub_add_cos_add (phase θ x - ((N + 1 : ℕ) : ℝ) * ω) ω
  have e1 : phase θ x - ((N + 2 : ℕ) : ℝ) * ω = phase θ x - ((N + 1 : ℕ) : ℝ) * ω - ω := by
    push_cast
    ring
  have e2 : phase θ x - (N : ℝ) * ω = phase θ x - ((N + 1 : ℕ) : ℝ) * ω + ω := by
    push_cast
    ring
  simp only [trav]
  rw [e1, e2]
  exact h

/-- A travelling wave at the origin. -/
theorem trav_origin (θ : Fin 3 → ℝ) (ω : ℝ) (N : ℕ) : trav θ ω N 0 = cos (N * ω) := by
  simp [trav, phase]

/-- **A travelling wave solves the scalar law with weight `c` exactly when the cosine of its frequency is `c` times
the edge symbol.** -/
theorem trav_isWaveC_iff (c : ℝ) (θ : Fin 3 → ℝ) (ω : ℝ) : IsWaveC c (trav θ ω) ↔ cos ω = c * edgeSym θ := by
  constructor
  · intro h
    by_contra hne
    have key : ∀ N : ℕ, trav θ ω (N + 1) 0 = 0 := by
      intro N
      have h1 := h N 0
      have h2 := trav_step θ ω N 0
      rw [edge_trav] at h1
      have h3 : (cos ω - c * edgeSym θ) * trav θ ω (N + 1) 0 = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd (sub_eq_zero.mp h4) hne
      · exact h4
    have k0 := key 0
    have k1 := key 1
    rw [trav_origin] at k0 k1
    norm_num at k0 k1
    rw [cos_two_mul, k0] at k1
    norm_num at k1
  · intro hω N x
    have h := trav_step θ ω N x
    rw [hω] at h
    rw [edge_trav]
    linarith

/-- **The frequency** of the scalar law with weight `c` at the wave vector `θ`: the angle in `[0, π]` whose cosine is
`c` times the edge symbol. -/
noncomputable def freqC (c : ℝ) (θ : Fin 3 → ℝ) : ℝ := arccos (c * edgeSym θ)

/-- **The frequency of the local scalar wave** at the wave vector `θ`. -/
noncomputable def freq (θ : Fin 3 → ℝ) : ℝ := arccos (edgeSym θ)

/-- The local scalar wave is the case of weight one. -/
theorem freqC_one (θ : Fin 3 → ℝ) : freqC 1 θ = freq θ := by
  simp only [freqC, freq, one_mul]

/-- For a weight between `0` and `1` the weighted symbol lies between `-1` and `1`. -/
theorem arg_bounds {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (θ : Fin 3 → ℝ) :
    -1 ≤ c * edgeSym θ ∧ c * edgeSym θ ≤ 1 := by
  obtain ⟨hl, hu⟩ := edgeSym_bounds θ
  have a := mul_nonneg h0 (sub_nonneg.mpr hu)
  have b := mul_nonneg h0 (by linarith : (0 : ℝ) ≤ edgeSym θ + 1)
  constructor <;> linarith

/-- **The frequency is forced.** For `ω` in `[0, π]` the travelling wave solves the law exactly when `ω` is the
frequency `freqC c θ`. -/
theorem trav_isWaveC_iff_freq {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (θ : Fin 3 → ℝ) {ω : ℝ} (hω0 : 0 ≤ ω)
    (hωπ : ω ≤ π) : IsWaveC c (trav θ ω) ↔ ω = freqC c θ := by
  obtain ⟨hl, hu⟩ := arg_bounds h0 h1 θ
  rw [trav_isWaveC_iff]
  constructor
  · intro h
    rw [freqC, ← h, arccos_cos hω0 hωπ]
  · intro h
    rw [h, freqC, cos_arccos hl hu]

/-- Whole turns in the frequency do not change a travelling wave. -/
theorem cos_turns_add (u f : ℝ) (N : ℕ) (k : ℤ) : cos (u - N * (2 * k * π + f)) = cos (u - N * f) := by
  have e : u - N * (2 * k * π + f) = u - N * f - ((N * k : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  rw [e, cos_sub_int_mul_two_pi]

/-- The opposite frequency is the opposite wave vector. -/
theorem cos_turns_sub (u f : ℝ) (N : ℕ) (k : ℤ) : cos (u - N * (2 * k * π - f)) = cos (-u - N * f) := by
  have e : u - N * (2 * k * π - f) = -(-u - N * f) - ((N * k : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  rw [e, cos_sub_int_mul_two_pi, cos_neg]

/-- **Every travelling wave has the forced frequency.** If `cos (θ·x - N ω)` solves the law, it is the travelling wave
of `θ` or of `-θ` at that wave vector's own frequency in `[0, π]`. -/
theorem trav_normal_form {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (θ : Fin 3 → ℝ) (ω : ℝ) (h : IsWaveC c (trav θ ω)) :
    (∀ (N : ℕ) (x : Place), trav θ ω N x = trav θ (freqC c θ) N x) ∨
      ∀ (N : ℕ) (x : Place), trav θ ω N x = trav (fun i => -θ i) (freqC c fun i => -θ i) N x := by
  have hc := (trav_isWaveC_iff c θ ω).mp h
  obtain ⟨hl, hu⟩ := arg_bounds h0 h1 θ
  have hcos : cos (freqC c θ) = cos ω := by rw [freqC, cos_arccos hl hu, hc]
  obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.mp hcos
  · left
    intro N x
    simp only [trav]
    rw [hk]
    exact cos_turns_add _ _ _ _
  · right
    intro N x
    have hf : freqC c (fun i => -θ i) = freqC c θ := by rw [freqC, freqC, edgeSym_neg]
    simp only [trav, hf, phase_neg]
    rw [hk]
    exact cos_turns_sub _ _ _ _

/-- The sum of two waves of the law is a wave of the law. -/
theorem isWaveC_add {c : ℝ} {A B : ℕ → Place → ℝ} (hA : IsWaveC c A) (hB : IsWaveC c B) :
    IsWaveC c (fun N x => A N x + B N x) := by
  intro N x
  have e : edge (fun y => A (N + 1) y + B (N + 1) y) x = edge (A (N + 1)) x + edge (B (N + 1)) x := by
    simp only [edge, pairOp, Finset.sum_add_distrib]
    ring
  show A (N + 2) x + B (N + 2) x = 2 * (c * edge (fun y => A (N + 1) y + B (N + 1) y) x) - (A N x + B N x)
  rw [e, hA N x, hB N x]
  ring

/-! ## 8. The packet bound -/

/-- The wave vector `p + t d` on the segment from `p` in the direction `d`. -/
def lineK (p d : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := fun i => p i + t * d i

/-- The segment starts at `p`. -/
theorem lineK_zero (p d : Fin 3 → ℝ) : lineK p d 0 = p := by
  funext i
  simp [lineK]

/-- The segment from `p` in the direction `q - p` ends at `q`. -/
theorem lineK_one (p q : Fin 3 → ℝ) : lineK p (fun i => q i - p i) 1 = q := by
  funext i
  simp [lineK]

/-- The gradient of the pair symbol. -/
noncomputable def gradSym (θ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![sin (2 * θ 0) * (sin (θ 1) ^ 2 * sin (θ 2) ^ 2 - cos (θ 1) ^ 2 * cos (θ 2) ^ 2),
    sin (2 * θ 1) * (sin (θ 0) ^ 2 * sin (θ 2) ^ 2 - cos (θ 0) ^ 2 * cos (θ 2) ^ 2),
    sin (2 * θ 2) * (sin (θ 0) ^ 2 * sin (θ 1) ^ 2 - cos (θ 0) ^ 2 * cos (θ 1) ^ 2)]

/-- The slope of the pair symbol along a segment of wave vectors. -/
noncomputable def lineD (p d : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  d 0 * gradSym (lineK p d t) 0 + d 1 * gradSym (lineK p d t) 1 + d 2 * gradSym (lineK p d t) 2

/-- The pair symbol is differentiable along every segment, with the gradient's component along it. -/
theorem hasDerivAt_pairSym_line (p d : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => pairSym (lineK p d s)) (lineD p d t) t := by
  have hl : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => p i + s * d i) (d i) t := fun i =>
    (hasDerivAt_mul_const (d i)).const_add (p i)
  have hc : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => cos (p i + s * d i)) (-sin (p i + t * d i) * d i) t :=
    fun i => (hl i).cos
  have hs : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => sin (p i + s * d i)) (cos (p i + t * d i) * d i) t :=
    fun i => (hl i).sin
  have h := ((((hc 0).mul (hc 1)).mul (hc 2)).pow 2).add ((((hs 0).mul (hs 1)).mul (hs 2)).pow 2)
  convert h using 1
  simp [lineD, gradSym, lineK, sin_two_mul]
  ring

/-- An exact identity behind the gradient bound. -/
theorem margin_poly (x y z : ℝ) :
    4 * (x * y * z + (1 - x) * (1 - y) * (1 - z)) * (1 - (x * y * z + (1 - x) * (1 - y) * (1 - z))) -
      (4 * x * (1 - x) * ((1 - y) * (1 - z) - y * z) ^ 2 + 4 * y * (1 - y) * ((1 - x) * (1 - z) - x * z) ^ 2 +
        4 * z * (1 - z) * ((1 - x) * (1 - y) - x * y) ^ 2) =
      4 * (x * y * (1 - x) * (1 - y) + x * z * (1 - x) * (1 - z) + y * z * (1 - y) * (1 - z)) := by
  ring

/-- The gradient bound in the squared cosines. -/
theorem margin_xyz (x y z : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    4 * x * (1 - x) * ((1 - y) * (1 - z) - y * z) ^ 2 + 4 * y * (1 - y) * ((1 - x) * (1 - z) - x * z) ^ 2 +
        4 * z * (1 - z) * ((1 - x) * (1 - y) - x * y) ^ 2 ≤
      4 * (x * y * z + (1 - x) * (1 - y) * (1 - z)) * (1 - (x * y * z + (1 - x) * (1 - y) * (1 - z))) := by
  have a := mul_nonneg (mul_nonneg (mul_nonneg hx0 hy0) (sub_nonneg.mpr hx1)) (sub_nonneg.mpr hy1)
  have b := mul_nonneg (mul_nonneg (mul_nonneg hx0 hz0) (sub_nonneg.mpr hx1)) (sub_nonneg.mpr hz1)
  have c := mul_nonneg (mul_nonneg (mul_nonneg hy0 hz0) (sub_nonneg.mpr hy1)) (sub_nonneg.mpr hz1)
  rw [sub_eq_iff_eq_add.mp (margin_poly x y z)]
  linarith

/-- **The gradient bound**: the squared gradient of the pair symbol is at most `4 T (1 - T)`. -/
theorem gradSym_sq_le (θ : Fin 3 → ℝ) :
    gradSym θ 0 ^ 2 + gradSym θ 1 ^ 2 + gradSym θ 2 ^ 2 ≤ 4 * pairSym θ * (1 - pairSym θ) := by
  have e0 : sin (θ 0) ^ 2 = 1 - cos (θ 0) ^ 2 := by linarith [sin_sq_add_cos_sq (θ 0)]
  have e1 : sin (θ 1) ^ 2 = 1 - cos (θ 1) ^ 2 := by linarith [sin_sq_add_cos_sq (θ 1)]
  have e2 : sin (θ 2) ^ 2 = 1 - cos (θ 2) ^ 2 := by linarith [sin_sq_add_cos_sq (θ 2)]
  have hT : pairSym θ = cos (θ 0) ^ 2 * cos (θ 1) ^ 2 * cos (θ 2) ^ 2 +
      (1 - cos (θ 0) ^ 2) * (1 - cos (θ 1) ^ 2) * (1 - cos (θ 2) ^ 2) := by
    rw [← e0, ← e1, ← e2, pairSym]
    ring
  have g0 : gradSym θ 0 ^ 2 = 4 * cos (θ 0) ^ 2 * (1 - cos (θ 0) ^ 2) *
      ((1 - cos (θ 1) ^ 2) * (1 - cos (θ 2) ^ 2) - cos (θ 1) ^ 2 * cos (θ 2) ^ 2) ^ 2 := by
    rw [← e0, ← e1, ← e2]
    show (sin (2 * θ 0) * (sin (θ 1) ^ 2 * sin (θ 2) ^ 2 - cos (θ 1) ^ 2 * cos (θ 2) ^ 2)) ^ 2 = _
    rw [sin_two_mul]
    ring
  have g1 : gradSym θ 1 ^ 2 = 4 * cos (θ 1) ^ 2 * (1 - cos (θ 1) ^ 2) *
      ((1 - cos (θ 0) ^ 2) * (1 - cos (θ 2) ^ 2) - cos (θ 0) ^ 2 * cos (θ 2) ^ 2) ^ 2 := by
    rw [← e0, ← e1, ← e2]
    show (sin (2 * θ 1) * (sin (θ 0) ^ 2 * sin (θ 2) ^ 2 - cos (θ 0) ^ 2 * cos (θ 2) ^ 2)) ^ 2 = _
    rw [sin_two_mul]
    ring
  have g2 : gradSym θ 2 ^ 2 = 4 * cos (θ 2) ^ 2 * (1 - cos (θ 2) ^ 2) *
      ((1 - cos (θ 0) ^ 2) * (1 - cos (θ 1) ^ 2) - cos (θ 0) ^ 2 * cos (θ 1) ^ 2) ^ 2 := by
    rw [← e0, ← e1, ← e2]
    show (sin (2 * θ 2) * (sin (θ 0) ^ 2 * sin (θ 1) ^ 2 - cos (θ 0) ^ 2 * cos (θ 1) ^ 2)) ^ 2 = _
    rw [sin_two_mul]
    ring
  rw [g0, g1, g2, hT]
  exact margin_xyz _ _ _ (sq_nonneg _) (cos_sq_le_one _) (sq_nonneg _) (cos_sq_le_one _) (sq_nonneg _)
    (cos_sq_le_one _)

/-- Cauchy's inequality for three terms. -/
theorem cauchy3 (a b c x y z : ℝ) :
    (a * x + b * y + c * z) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (a * y - b * x), sq_nonneg (a * z - c * x), sq_nonneg (b * z - c * y)]

/-- The slope of the pair symbol along a segment, squared, is at most `|d|² · 4 T (1 - T)`. -/
theorem lineD_sq_le (p d : Fin 3 → ℝ) (t : ℝ) :
    lineD p d t ^ 2 ≤
      (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) * (4 * pairSym (lineK p d t) * (1 - pairSym (lineK p d t))) :=
  (cauchy3 _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (gradSym_sq_le _) (by positivity))

/-- A pure inequality: the slope of an arccosine with a bounded argument. -/
theorem slope_sq_le {c L D n S : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (hn : 0 ≤ n) (hS : 0 < S)
    (hS2 : S ^ 2 = 1 - (c * L) ^ 2) (hD : D ^ 2 ≤ n * (1 - L ^ 2)) :
    (-(1 / S) * (c * (2 * D))) ^ 2 ≤ (2 * c) ^ 2 * n := by
  have e : 1 / S * S = 1 := one_div_mul_cancel hS.ne'
  have ht : (-(1 / S) * (c * (2 * D))) ^ 2 * S ^ 2 = (2 * c) ^ 2 * D ^ 2 := by
    linear_combination ((2 * c) ^ 2 * D ^ 2 * (1 / S * S + 1)) * e
  have hc2 : c ^ 2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hstep : n * (1 - L ^ 2) ≤ n * S ^ 2 := by
    rw [hS2]
    refine mul_le_mul_of_nonneg_left ?_ hn
    nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hc2)]
  have hle : (-(1 / S) * (c * (2 * D))) ^ 2 * S ^ 2 ≤ (2 * c) ^ 2 * n * S ^ 2 := by
    rw [ht]
    have hm := mul_le_mul_of_nonneg_left (hD.trans hstep) (sq_nonneg (2 * c))
    linarith
  exact le_of_mul_le_mul_right hle (pow_pos hS 2)

/-- The slope of the frequency along a segment of wave vectors. -/
noncomputable def lineDW (c : ℝ) (p d : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  -(1 / √(1 - (c * edgeSym (lineK p d t)) ^ 2)) * (c * (2 * lineD p d t))

/-- For a weight below one the weighted symbol is strictly inside `(-1, 1)`. -/
theorem arg_sq_lt_one {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (θ : Fin 3 → ℝ) : (c * edgeSym θ) ^ 2 < 1 := by
  obtain ⟨hl, hu⟩ := edgeSym_bounds θ
  have hL2 : edgeSym θ ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : (0 : ℝ) ≤ edgeSym θ + 1)]
  have hc2 : c ^ 2 < 1 := by nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - c)]
  have hm : (c * edgeSym θ) ^ 2 ≤ c ^ 2 := by
    rw [mul_pow]
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hL2)]
  linarith

/-- For a weight below one the frequency is differentiable along every segment of wave vectors. -/
theorem hasDerivAt_freqC_line {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (p d : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => freqC c (lineK p d s)) (lineDW c p d t) t := by
  have hlt := arg_sq_lt_one h0 h1 (lineK p d t)
  have hne1 : c * edgeSym (lineK p d t) ≠ -1 := by
    intro h
    rw [h] at hlt
    norm_num at hlt
  have hne2 : c * edgeSym (lineK p d t) ≠ 1 := by
    intro h
    rw [h] at hlt
    norm_num at hlt
  have hT := (((hasDerivAt_pairSym_line p d t).const_mul 2).sub_const 1).const_mul c
  exact (Real.hasDerivAt_arccos hne1 hne2).comp t hT

/-- The slope of the frequency along a segment is at most `2c · |d|` in size. -/
theorem lineDW_sq_le {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (p d : Fin 3 → ℝ) (t : ℝ) :
    lineDW c p d t ^ 2 ≤ (2 * c) ^ 2 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) := by
  have hden : 0 < 1 - (c * edgeSym (lineK p d t)) ^ 2 := by linarith [arg_sq_lt_one h0 h1 (lineK p d t)]
  have hD := lineD_sq_le p d t
  have hTL : 4 * pairSym (lineK p d t) * (1 - pairSym (lineK p d t)) = 1 - edgeSym (lineK p d t) ^ 2 := by
    unfold edgeSym
    ring
  rw [hTL] at hD
  exact slope_sq_le h0 h1.le (by positivity) (Real.sqrt_pos.mpr hden) (Real.sq_sqrt hden.le) hD

/-- **The packet bound for a weight below one**: between any two wave vectors the frequency differs by at most `2c`
times their Euclidean distance. -/
theorem packet_bound_open {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (p q : Fin 3 → ℝ) :
    (freqC c q - freqC c p) ^ 2 ≤ (2 * c) ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2) := by
  have hC : 0 ≤ (2 * c) ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2) := by positivity
  have hb : ∀ t ∈ (Set.univ : Set ℝ), ‖lineDW c p (fun i => q i - p i) t‖ ≤
      √((2 * c) ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2)) := by
    intro t _
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (lineDW_sq_le h0 h1 p (fun i => q i - p i) t)
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hasDerivAt_freqC_line h0 h1 p (fun i => q i - p i) t).hasDerivWithinAt) hb
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
  have hmvt2 : ‖freqC c (lineK p (fun i => q i - p i) 1) - freqC c (lineK p (fun i => q i - p i) 0)‖ ≤
      √((2 * c) ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2)) * ‖(1 : ℝ) - 0‖ := hmvt
  rw [sub_zero, norm_one, mul_one, Real.norm_eq_abs, lineK_zero, lineK_one] at hmvt2
  have hab := abs_le.mp hmvt2
  have hsq := sq_le_sq' hab.1 hab.2
  rwa [Real.sq_sqrt hC] at hsq

/-- The frequency is continuous in the weight. -/
theorem freqC_continuous (θ : Fin 3 → ℝ) : Continuous fun c : ℝ => freqC c θ :=
  Real.continuous_arccos.comp (continuous_id.mul continuous_const)

/-- **THE PACKET BOUND.** For every weight `0 ≤ c ≤ 1` and every two wave vectors the frequencies differ by at most
`2c` times the Euclidean distance of the wave vectors. -/
theorem packet_bound {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (p q : Fin 3 → ℝ) :
    (freqC c q - freqC c p) ^ 2 ≤ (2 * c) ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2) := by
  have hF : Continuous fun b : ℝ => (freqC b q - freqC b p) ^ 2 :=
    ((freqC_continuous q).sub (freqC_continuous p)).pow 2
  have hG : Continuous fun b : ℝ => (2 * b) ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2) :=
    ((continuous_const.mul continuous_id).pow 2).mul continuous_const
  have hcl : IsClosed {b : ℝ | (freqC b q - freqC b p) ^ 2 ≤
      (2 * b) ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2)} := isClosed_le hF hG
  have hsub : Set.Ico (0 : ℝ) 1 ⊆ {b : ℝ | (freqC b q - freqC b p) ^ 2 ≤
      (2 * b) ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2)} :=
    fun b hb => packet_bound_open hb.1 hb.2 p q
  have hcl2 := hcl.closure_subset_iff.mpr hsub
  rw [closure_Ico (zero_ne_one' ℝ)] at hcl2
  exact hcl2 ⟨h0, h1⟩

/-- **The packet bound for the local scalar wave**: between any two wave vectors the frequency differs by at most
twice their Euclidean distance: one edge per move. -/
theorem wave_packet_bound (p q : Fin 3 → ℝ) :
    (freq q - freq p) ^ 2 ≤ 4 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2) := by
  have h := packet_bound zero_le_one le_rfl p q
  rw [freqC_one, freqC_one] at h
  linarith

/-! ## 9. The packet of two travelling waves and the speed of its envelope -/

/-- A plane wave of half the phase: the envelope (differences) and the carrier (sums) of a two-wave packet, as a
function of a real point `y`. -/
noncomputable def halfWave (κ : Fin 3 → ℝ) (ν : ℝ) (N : ℕ) (y : Fin 3 → ℝ) : ℝ :=
  cos ((κ 0 * y 0 + κ 1 * y 1 + κ 2 * y 2 - N * ν) / 2)

/-- **The packet of two travelling waves is twice the envelope times the carrier.** The envelope is the half wave of
the differences `q - p`, `ωq - ωp`; the carrier that of the sums. -/
theorem packet_eq (p q : Fin 3 → ℝ) (ωp ωq : ℝ) (N : ℕ) (x : Place) :
    trav p ωp N x + trav q ωq N x =
      2 * halfWave (fun i => q i - p i) (ωq - ωp) N (fun i => (x i : ℝ)) *
        halfWave (fun i => q i + p i) (ωq + ωp) N (fun i => (x i : ℝ)) := by
  have h := cos_sub_add_cos_add
    (((q 0 + p 0) * (x 0 : ℝ) + (q 1 + p 1) * (x 1 : ℝ) + (q 2 + p 2) * (x 2 : ℝ) - N * (ωq + ωp)) / 2)
    (((q 0 - p 0) * (x 0 : ℝ) + (q 1 - p 1) * (x 1 : ℝ) + (q 2 - p 2) * (x 2 : ℝ) - N * (ωq - ωp)) / 2)
  have e1 : p 0 * (x 0 : ℝ) + p 1 * (x 1 : ℝ) + p 2 * (x 2 : ℝ) - N * ωp =
      ((q 0 + p 0) * (x 0 : ℝ) + (q 1 + p 1) * (x 1 : ℝ) + (q 2 + p 2) * (x 2 : ℝ) - N * (ωq + ωp)) / 2 -
        ((q 0 - p 0) * (x 0 : ℝ) + (q 1 - p 1) * (x 1 : ℝ) + (q 2 - p 2) * (x 2 : ℝ) - N * (ωq - ωp)) / 2 := by
    ring
  have e2 : q 0 * (x 0 : ℝ) + q 1 * (x 1 : ℝ) + q 2 * (x 2 : ℝ) - N * ωq =
      ((q 0 + p 0) * (x 0 : ℝ) + (q 1 + p 1) * (x 1 : ℝ) + (q 2 + p 2) * (x 2 : ℝ) - N * (ωq + ωp)) / 2 +
        ((q 0 - p 0) * (x 0 : ℝ) + (q 1 - p 1) * (x 1 : ℝ) + (q 2 - p 2) * (x 2 : ℝ) - N * (ωq - ωp)) / 2 := by
    ring
  simp only [trav, phase, halfWave]
  rw [e1, e2, h]
  ring

/-- **A half wave is carried into itself by one move together with any displacement `v` with `κ·v = ν`.** -/
theorem halfWave_carried (κ : Fin 3 → ℝ) (ν : ℝ) (v : Fin 3 → ℝ)
    (hv : κ 0 * v 0 + κ 1 * v 1 + κ 2 * v 2 = ν) (N : ℕ) (y : Fin 3 → ℝ) :
    halfWave κ ν (N + 1) (fun i => y i + v i) = halfWave κ ν N y := by
  simp only [halfWave]
  congr 1
  push_cast
  linear_combination (1 / 2) * hv

/-- The velocity of the envelope: along the difference `κ` of the wave vectors, of size `|ν| / |κ|`. -/
noncomputable def envVel (κ : Fin 3 → ℝ) (ν : ℝ) : Fin 3 → ℝ :=
  fun i => ν / (κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2) * κ i

/-- The envelope's velocity advances the phase by exactly the frequency difference. -/
theorem envVel_dot {κ : Fin 3 → ℝ} (hκ : κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2 ≠ 0) (ν : ℝ) :
    κ 0 * envVel κ ν 0 + κ 1 * envVel κ ν 1 + κ 2 * envVel κ ν 2 = ν := by
  have h : ν / (κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2) * (κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2) = ν := div_mul_cancel₀ ν hκ
  simp only [envVel]
  linear_combination h

/-- The squared size of the envelope's velocity. -/
theorem envVel_sq {κ : Fin 3 → ℝ} (hκ : κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2 ≠ 0) (ν : ℝ) :
    envVel κ ν 0 ^ 2 + envVel κ ν 1 ^ 2 + envVel κ ν 2 ^ 2 = ν ^ 2 / (κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2) := by
  have h : ν / (κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2) * (κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2) = ν := div_mul_cancel₀ ν hκ
  simp only [envVel]
  linear_combination (ν / (κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2)) * h

/-- **NO PACKET OF TWO WAVES OUTRUNS ONE EDGE PER MOVE.** For two different wave vectors `p`, `q` and a weight
`0 ≤ c ≤ 1`, the envelope of the packet of the two travelling waves at their forced frequencies is carried into itself
by one move together with the displacement `envVel`, which points along `q - p` and has squared length at most
`(2c)²`: at most `2c` place units, `c` edges, per move, whatever the direction of `q - p`. -/
theorem packet_envelope_speed {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (p q : Fin 3 → ℝ)
    (hpq : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 ≠ 0) :
    (∀ (N : ℕ) (y : Fin 3 → ℝ),
      halfWave (fun i => q i - p i) (freqC c q - freqC c p) (N + 1)
          (fun i => y i + envVel (fun i => q i - p i) (freqC c q - freqC c p) i) =
        halfWave (fun i => q i - p i) (freqC c q - freqC c p) N y) ∧
      envVel (fun i => q i - p i) (freqC c q - freqC c p) 0 ^ 2 +
          envVel (fun i => q i - p i) (freqC c q - freqC c p) 1 ^ 2 +
          envVel (fun i => q i - p i) (freqC c q - freqC c p) 2 ^ 2 ≤ (2 * c) ^ 2 := by
  have hκ : (fun i => q i - p i : Fin 3 → ℝ) 0 ^ 2 + (fun i => q i - p i : Fin 3 → ℝ) 1 ^ 2 +
      (fun i => q i - p i : Fin 3 → ℝ) 2 ^ 2 ≠ 0 := hpq
  refine ⟨fun N y => halfWave_carried _ _ _ (envVel_dot hκ _) N y, ?_⟩
  rw [envVel_sq hκ]
  have hpos : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hpq)
  show (freqC c q - freqC c p) ^ 2 / ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2) ≤ (2 * c) ^ 2
  rw [div_le_iff₀ hpos]
  exact packet_bound h0 h1 p q

/-- A wave vector along the first axis. -/
def axisK (k : ℝ) : Fin 3 → ℝ := ![k, 0, 0]

/-- Along an axis the edge symbol is `cos 2k`. -/
theorem edgeSym_axis (k : ℝ) : edgeSym (axisK k) = cos (2 * k) := by
  simp [edgeSym, pairSym, axisK, cos_two_mul]

/-- Along an axis the frequency of the local scalar wave is twice the wave number, up to a quarter turn. -/
theorem freq_axis {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ π / 2) : freq (axisK k) = 2 * k := by
  rw [freq, edgeSym_axis, arccos_cos (by linarith) (by linarith)]

/-- **The bound is met along an axis**: there the frequency difference is exactly twice the distance of the wave
vectors, one edge per move. -/
theorem packet_bound_attained {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ π / 2) :
    (freq (axisK k) - freq (axisK 0)) ^ 2 =
      4 * ((axisK k 0 - axisK 0 0) ^ 2 + (axisK k 1 - axisK 0 1) ^ 2 + (axisK k 2 - axisK 0 2) ^ 2) := by
  rw [freq_axis hk0 hk1, freq_axis le_rfl (by positivity)]
  simp [axisK]
  ring

/-! ## 10. The scalar law is the law of the leg sum of the reflection-coined walk -/

/-- The reflection coin: twice the mean of the four leg amplitudes less the amplitude itself. -/
noncomputable def flatCoin (v : Fin 4 → ℂ) : Fin 4 → ℂ := fun a => (1 / 2 : ℂ) * (∑ b : Fin 4, v b) - v a

/-- The reflection coin fixes zero. -/
theorem flatCoin_zero : flatCoin 0 = 0 := by
  funext a
  simp [flatCoin]

/-- One move of the four-leg walk with the reflection coin: coin, out, coin, back. -/
noncomputable def flatStep (ψ : Amp) : Amp := legStep (fun _ => flatCoin) (fun _ => flatCoin) (fun _ v => v) ψ

/-- The reflection-coined walk is a coined four-leg walk: the same coins at every place and at every move. -/
theorem legWalk_flat (ψ : Amp) :
    ∀ N : ℕ, legWalk (fun _ _ => flatCoin) (fun _ _ => flatCoin) (fun _ _ v => v) ψ N = flatStep^[N] ψ
  | 0 => rfl
  | N + 1 => by
      rw [Function.iterate_succ_apply', ← legWalk_flat ψ N]
      rfl

/-- The sum of the four leg amplitudes at a place. -/
noncomputable def legSum (ψ : Amp) (x : Place) : ℂ := ∑ a : Fin 4, ψ x a

/-- One move of the reflection-coined walk, written out. -/
theorem flatStep_apply (φ : Amp) (y : Place) (b : Fin 4) :
    flatStep φ y b =
      (1 / 2 : ℂ) * (∑ a : Fin 4, ((1 / 2 : ℂ) * legSum φ (y + leg b - leg a) - φ (y + leg b - leg a) a)) -
        (1 / 2 : ℂ) * legSum φ y + φ y b := by
  simp only [flatStep, legStep, coinAt, shiftBack, shiftOut, flatCoin, legSum, add_sub_cancel_right]
  ring

/-- The leg sum after one move. -/
theorem legSum_flatStep (φ : Amp) (x : Place) :
    legSum (flatStep φ) x =
      (1 / 4 : ℂ) * (∑ a : Fin 4, ∑ b : Fin 4, legSum φ (x + leg a - leg b)) -
        (1 / 2 : ℂ) * (∑ a : Fin 4, ∑ b : Fin 4, φ (x + leg a - leg b) b) - legSum φ x := by
  have hs : legSum φ x = φ x 0 + φ x 1 + φ x 2 + φ x 3 := by simp only [legSum, Fin.sum_univ_four]
  have h : legSum (flatStep φ) x = ∑ b : Fin 4, flatStep φ x b := rfl
  rw [h]
  simp only [flatStep_apply, Fin.sum_univ_four]
  linear_combination (-1 : ℂ) * hs

/-- The leg sum before one move, read from the field after it. -/
theorem legSum_flatStep_back (φ : Amp) (x : Place) :
    legSum φ x =
      (1 / 2 : ℂ) * (∑ a : Fin 4, ∑ b : Fin 4, flatStep φ (x + leg a - leg b) b) - legSum (flatStep φ) x := by
  rw [legSum_flatStep]
  simp only [flatStep_apply, sub_add_cancel, Fin.sum_univ_four]
  ring

/-- Three consecutive leg sums of the reflection-coined walk. -/
theorem flat_two_step (φ : Amp) (x : Place) :
    4 * (legSum (flatStep (flatStep φ)) x + legSum φ x) =
      (∑ a : Fin 4, ∑ b : Fin 4, legSum (flatStep φ) (x + leg a - leg b)) - 8 * legSum (flatStep φ) x := by
  have h1 := legSum_flatStep (flatStep φ) x
  have h2 := legSum_flatStep_back φ x
  linear_combination 4 * h1 + 4 * h2

/-- **The summed amplitude of the reflection-coined four-leg walk obeys the scalar two-step law exactly**, for every
start: both its real part and its imaginary part are local scalar waves. -/
theorem flat_legSum_wave (ψ : Amp) :
    IsWave (fun N x => (legSum (flatStep^[N] ψ) x).re) ∧ IsWave (fun N x => (legSum (flatStep^[N] ψ) x).im) := by
  constructor
  · intro N x
    have E := congrArg Complex.re (flat_two_step (flatStep^[N] ψ) x)
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_sum, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at E
    show (legSum (flatStep^[N + 2] ψ) x).re =
      2 * edge (fun y => (legSum (flatStep^[N + 1] ψ) y).re) x - (legSum (flatStep^[N] ψ) x).re
    rw [Function.iterate_succ_apply' flatStep (N + 1) ψ, Function.iterate_succ_apply' flatStep N ψ]
    simp only [edge, pairOp, Fintype.sum_prod_type, disp, ← add_sub_assoc]
    linarith
  · intro N x
    have E := congrArg Complex.im (flat_two_step (flatStep^[N] ψ) x)
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.im_sum, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, add_zero] at E
    show (legSum (flatStep^[N + 2] ψ) x).im =
      2 * edge (fun y => (legSum (flatStep^[N + 1] ψ) y).im) x - (legSum (flatStep^[N] ψ) x).im
    rw [Function.iterate_succ_apply' flatStep (N + 1) ψ, Function.iterate_succ_apply' flatStep N ψ]
    simp only [edge, pairOp, Fintype.sum_prod_type, disp, ← add_sub_assoc]
    linarith

/-! ## 11. The catalog sentence in one statement -/

/-- **F-0199.** (1) The front of the pair law's walk stays in the cube that grows one edge (`2` place units) per move,
in the operator form and in the history form. (2) So does the front of the local scalar wave. (3) So does the front
of a coined four-leg walk, for any coins that fix zero. (4) The walk's front nevertheless leaves the ball of that
radius. (5) The travelling waves of the scalar law have a forced frequency, and for any two wave vectors the packet of
the two waves is a wave whose frequencies differ by at most twice the Euclidean distance of the wave vectors; for
different wave vectors its envelope is carried by a displacement of squared length at most `4` per move: one edge per
move, in any direction. -/
theorem no_front_leaves_the_cube_no_packet_outruns_the_wave :
    (∀ (r : ℤ) (f : Place → ℝ), Within r f → ∀ N : ℕ, Within (r + 2 * (N : ℤ)) (pairOp^[N] f)) ∧
    (∀ (N : ℕ) (d : Place), 0 < walkChance N d → ∀ i : Fin 3, |d i| ≤ 2 * (N : ℤ)) ∧
    (∀ A : ℕ → Place → ℝ, IsWave A → ∀ r : ℤ, Within r (A 0) → Within (r + 2) (A 1) →
      ∀ N : ℕ, Within (r + 2 * (N : ℤ)) (A N)) ∧
    (∀ c1 c2 c3 : ℕ → Place → (Fin 4 → ℂ) → (Fin 4 → ℂ), (∀ n x, c1 n x 0 = 0) → (∀ n x, c2 n x 0 = 0) →
      (∀ n x, c3 n x 0 = 0) → ∀ (r : ℤ) (ψ : Amp), WithinV r ψ →
        ∀ N : ℕ, WithinV (r + 2 * (N : ℤ)) (legWalk c1 c2 c3 ψ N)) ∧
    (∀ N : ℕ, 0 < N → ∃ d : Place, (1 / 16 : ℝ) ^ N ≤ walkChance N d ∧ (∀ i : Fin 3, |d i| ≤ 2 * (N : ℤ)) ∧
      d 0 = 2 * (N : ℤ) ∧ (2 * (N : ℤ)) ^ 2 < d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) ∧
    (∀ (θ : Fin 3 → ℝ) (ω : ℝ), 0 ≤ ω → ω ≤ π → (IsWave (trav θ ω) ↔ ω = freq θ)) ∧
    (∀ p q : Fin 3 → ℝ,
      IsWave (fun N x => trav p (freq p) N x + trav q (freq q) N x) ∧
      (∀ (N : ℕ) (x : Place), trav p (freq p) N x + trav q (freq q) N x =
        2 * halfWave (fun i => q i - p i) (freq q - freq p) N (fun i => (x i : ℝ)) *
          halfWave (fun i => q i + p i) (freq q + freq p) N (fun i => (x i : ℝ))) ∧
      (freq q - freq p) ^ 2 ≤ 4 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2)) ∧
    (∀ p q : Fin 3 → ℝ, (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 ≠ 0 →
      (∀ (N : ℕ) (y : Fin 3 → ℝ),
        halfWave (fun i => q i - p i) (freq q - freq p) (N + 1)
            (fun i => y i + envVel (fun i => q i - p i) (freq q - freq p) i) =
          halfWave (fun i => q i - p i) (freq q - freq p) N y) ∧
        envVel (fun i => q i - p i) (freq q - freq p) 0 ^ 2 + envVel (fun i => q i - p i) (freq q - freq p) 1 ^ 2 +
          envVel (fun i => q i - p i) (freq q - freq p) 2 ^ 2 ≤ 4) := by
  have hfreq : ∀ θ : Fin 3 → ℝ, IsWave (trav θ (freq θ)) := fun θ =>
    (isWaveC_one _).mp ((trav_isWaveC_iff_freq zero_le_one le_rfl θ (arccos_nonneg _) (arccos_le_pi _)).mpr
      (freqC_one θ).symm)
  refine ⟨fun r f h N => within_pairOp_iterate h N, walk_in_cube, fun A hA r h0 h1 N => within_wave hA h0 h1 N,
    fun c1 c2 c3 h1 h2 h3 r ψ h N => within_legWalk c1 c2 c3 h1 h2 h3 h N, walk_leaves_ball, ?_, ?_, ?_⟩
  · intro θ ω hω0 hωπ
    rw [← isWaveC_one, trav_isWaveC_iff_freq zero_le_one le_rfl θ hω0 hωπ, freqC_one]
  · intro p q
    refine ⟨(isWaveC_one _).mp (isWaveC_add ((isWaveC_one _).mpr (hfreq p)) ((isWaveC_one _).mpr (hfreq q))),
      fun N x => packet_eq p q (freq p) (freq q) N x, wave_packet_bound p q⟩
  · intro p q hpq
    have h := packet_envelope_speed zero_le_one le_rfl p q hpq
    rw [freqC_one, freqC_one] at h
    refine ⟨h.1, ?_⟩
    linarith [h.2]

end W43_F0199

import Mathlib

/-!
# W49 F-0228: the links stay closed, posting after posting, around a body of one value at a place

Catalog sentence (square F-0228): "Derive that the links stay closed, posting after posting, around
a body that obeys a rule of two postings with one value at a place."
Catalog title: "The links' closing is kept for a body of one value at a place, if light is fed by
the body's flow."

Everything is defined in this file (Mathlib only). No statement here rests on a rule of light's
own: the legacy grant "light's own rule of posting is the triangle loop law" is not a hypothesis of
the main theorems. It is replaced by an exact law that holds for EVERY history of links, and the
triangle loop law is then proved to be one case of it.

## The objects

* Places are the points of any commutative group `V`; the bonds of a place are a list `B` of steps.
  The 24 bonds are `bonds24`: the 24 unit quaternions `+-1, +-i, +-j, +-k, (+-1 +-i +-j +-k)/2`,
  the tick's direction first (`bondsZ` in doubled whole-number coordinates).
* A link field gives a real angle to each place and bond; a time link gives a real angle to each
  place. `turn q a = cos (q a) + i sin (q a)` is the turn of the angle `a` at the share `q`.
* The body has ONE complex value at a place. `BodyRule` is its rule of two postings: the next time
  link's turn times the next value is twice the hop of the present values (a real hold at the place
  plus, over the bonds, a real weight times the bond's link turned at the share times the value at
  the bond's far end), less the conjugate of the previous time link's turn times the previous value.
* `read` is the body's read at a place between two successive postings; `flow` is the body's flow
  out of a place along a bond.
* `lightField` is light's field on a bond at a posting: previous links less present links plus the
  time link's difference along the bond. `defect` is the links' closing defect at a place: the sum
  of light's field over the bonds of the place, less the coupling times the body's read there. The
  links CLOSE at a place at a posting when the defect is zero there.
* `FedAt` says that light is fed by the body's flow at a place in a posting, with no other net
  source there: over the bonds of the place, what light's field gains is minus the coupling times
  the body's flow out. This is the title's "if", in its weakest form. It names no rule of light.

## What is proved

1. `read_change`: from the body's rule alone (any hold, any weights, any share, any time links, ANY
   links), the read's change at a place is minus the sum of the body's flow out along the bonds.
2. `defect_change`: THE EXACT LAW, for ANY history of links: the defect's change in a posting is
   what light's field gains over the bonds of the place plus the coupling times the body's flow out.
3. `closing_kept_iff_fed`: so the defect is kept at a posting and place EXACTLY WHEN light is fed
   there by the body's flow. `links_stay_closed`: fed at every posting and place, links that close
   at every place at the first posting close at every place at every posting (the catalog
   sentence). `closed_forever_iff`: the links close at every posting and place exactly when they
   close at the first posting and light is fed by the body's flow at every posting and place.
4. Rules of light that feed it by the body's flow. `LightRule`: next links are twice the step
   polynomial of an own operator `L` on the present links, less the previous links, plus the
   coupling times a source field, plus the change of the time links' differences.
   `defect_change_of_lightRule`: under it the defect changes by the place sum of light's own term
   plus the coupling times (the flow's place sum less the source's place sum).
   `closing_kept_iff_ownTerm`: with the body's flow as the source the defect is kept exactly when
   light's own term has zero place sum. `fed_of_noSource`: this holds for every own operator whose
   answer has zero place sum (`NoSource`).
5. `loopOp_placeSum`, `triLoop_noSource`: the triangle loop operator (any force, any weight, any
   triangle weights that are the same for a pair of bonds in either order) has zero place sum, on
   every bond list. `triW_symm`: equal triangle weights are such weights when the bond list holds
   each bond's reverse. So the triangle loop law is one PROVED case, not a grant.
6. `F0228`: the summary on any bond list that holds each bond's reverse; `F0228_bonds24`: on the 24
   bonds. The only hypothesis is the body's rule.
7. `run_bodyRule`, `run_lightRule`, `exists_run`: from any first two postings of the body and of
   the links, and any time links, the two rules together have a run. `run_closing`: every such run
   with an own operator of zero place sum keeps the defect at every posting and place.
8. `closing_start_with_moving_read`: on the 24 bonds, for every share, coupling, weight and force,
   a run whose links close at every place at the first posting while the read at the place 0 falls
   from 0 to -12 in the next posting and the links' field there takes the place sum -12 times the
   coupling. `net_source_changes_defect`: an own operator WITH a net source (the constant one) moves
   the defect by 65/3 at every place in every posting, so "no other source" cannot be dropped.

## Scope / Not claimed

* "Light is fed by the body's flow" is the square's own "if" (its title). It is NOT derived here.
  It enters as the hypothesis `FedAt` of `links_stay_closed`, and `closing_kept_iff_fed` proves it
  is necessary as well as sufficient.
* That the links close at the first posting is a hypothesis of `links_stay_closed`. Nothing here
  makes links close; where they fail to close at the first posting they fail at every posting.
* Not claimed: that a real body obeys `BodyRule`, that real light is fed by a real body's flow,
  that the triangle loop law is the law of real light, or any value of the share, the coupling, the
  weight or the force. The statement is about runs of the rules written above.
* The step polynomial is the one written in `stepPoly` (coefficients 1, -1/2, 1/24, 1/144). No
  other polynomial is treated.
* The body has one value at a place. Bodies of more values at a place are not treated.
* No limit of long waves, no speed and no measured number is in this file.
-/

namespace W49_F0228

open ComplexConjugate Quaternion

noncomputable section

/-! ## 1. Sums over a list -/

theorem lsum_zero {α : Type*} (l : List α) : (l.map fun _ => (0 : ℝ)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, add_zero]

theorem lsum_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem lsum_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem lsum_mul {α : Type*} (l : List α) (r : ℝ) (f : α → ℝ) :
    (l.map fun a => r * f a).sum = r * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem lsum_lin3 {α : Type*} (l : List α) (r s : ℝ) (f g k : α → ℝ) :
    (l.map fun a => f a - r * g a - s * k a).sum
      = (l.map f).sum - r * (l.map g).sum - s * (l.map k).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- A double sum over two lists may be taken in either order. -/
theorem lsum_swap {α β : Type*} (l : List α) (m : List β) (F : α → β → ℝ) :
    (l.map fun a => (m.map fun b => F a b).sum).sum
      = (m.map fun b => (l.map fun a => F a b).sum).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (lsum_zero m).symm
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (lsum_add m (fun b => F a b) (fun b => (l.map fun a => F a b).sum)).symm

/-- A double sum over one list of `tw a b * (G a b - G b a)` is zero when `tw` takes the same value
on a pair of members in either order. -/
theorem lsum_antisymm {α : Type*} (l : List α) (tw G : α → α → ℝ)
    (htw : ∀ a ∈ l, ∀ b ∈ l, tw a b = tw b a) :
    (l.map fun a => (l.map fun b => tw a b * (G a b - G b a)).sum).sum = 0 := by
  have h1 : ∀ a, (l.map fun b => tw a b * (G a b - G b a)).sum
      = (l.map fun b => tw a b * G a b).sum - (l.map fun b => tw a b * G b a).sum := by
    intro a
    rw [← lsum_sub l (fun b => tw a b * G a b) (fun b => tw a b * G b a)]
    refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
    ring
  have e1 : (l.map fun a => (l.map fun b => tw a b * (G a b - G b a)).sum).sum
      = (l.map fun a =>
          (l.map fun b => tw a b * G a b).sum - (l.map fun b => tw a b * G b a).sum).sum :=
    congrArg List.sum (List.map_congr_left fun a _ => h1 a)
  have h2 : (l.map fun a => (l.map fun b => tw a b * G b a).sum).sum
      = (l.map fun a => (l.map fun b => tw a b * G a b).sum).sum := by
    rw [lsum_swap l l (fun a b => tw a b * G b a)]
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    rw [htw a ha b hb]
  rw [e1, lsum_sub, h2, sub_self]

theorem im_mul_lsum {α : Type*} (l : List α) (z : ℂ) (f : α → ℂ) :
    (z * (l.map f).sum).im = (l.map fun a => (z * f a).im).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, mul_add, Complex.add_im, ih]

/-! ## 2. Place sums -/

/-- THE PLACE SUM of a bond field `F` at the place `X`: the sum of `F X b` over the bonds `b` of the
list `B`. -/
def placeSum {V : Type*} (B : List V) (F : V → V → ℝ) (X : V) : ℝ := (B.map fun b => F X b).sum

theorem placeSum_zero {V : Type*} (B : List V) (X : V) : placeSum B (fun _ _ => 0) X = 0 :=
  lsum_zero B

theorem placeSum_sub {V : Type*} (B : List V) (F G : V → V → ℝ) (X : V) :
    placeSum B (fun Y b => F Y b - G Y b) X = placeSum B F X - placeSum B G X :=
  lsum_sub B (fun b => F X b) (fun b => G X b)

theorem placeSum_mul {V : Type*} (B : List V) (r : ℝ) (F : V → V → ℝ) (X : V) :
    placeSum B (fun Y b => r * F Y b) X = r * placeSum B F X :=
  lsum_mul B r (fun b => F X b)

theorem placeSum_congr {V : Type*} (B : List V) (F G : V → V → ℝ) (X : V)
    (hFG : ∀ b ∈ B, F X b = G X b) : placeSum B F X = placeSum B G X :=
  congrArg List.sum (List.map_congr_left hFG)

/-! ## 3. The body: one value at a place, a rule of two postings -/

/-- THE TURN of a link of angle `a` at the share `q`: the complex number `cos (q a) + i sin (q a)`. -/
def turn (q a : ℝ) : ℂ := ⟨Real.cos (q * a), Real.sin (q * a)⟩

theorem turn_mul_conj (q a : ℝ) : turn q a * conj (turn q a) = 1 := by
  have hcs := Real.cos_sq_add_sin_sq (q * a)
  refine Complex.ext ?_ ?_
  · simp only [turn, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re]
    linear_combination hcs
  · simp only [turn, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]
    ring

theorem turn_zero (q : ℝ) : turn q 0 = 1 := by
  refine Complex.ext ?_ ?_
  · simp [turn]
  · simp [turn]

/-- THE BODY'S HOP at a place: its real hold there times its value there, plus over the bonds of the
place the real weight of the bond times the bond's link turned at the share times the value at the
bond's far end. -/
def hop {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ) (q : ℝ)
    (ϑ : V → V → ℝ) (c : V → ℂ) (X : V) : ℂ :=
  (h X : ℂ) * c X + (B.map fun b => (w X b : ℂ) * turn q (ϑ X b) * c (X + b)).sum

/-- THE BODY'S RULE OF TWO POSTINGS, one complex value at a place: at every posting and place, the
next time link's turn times the next value is twice the hop of the present values on the present
links, less the conjugate of the previous time link's turn times the previous value. The hold `h`,
the weights `w`, the share `q`, the time links `φ` and the links `θ` are any. -/
def BodyRule {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ) (q : ℝ)
    (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) (c : ℕ → V → ℂ) : Prop :=
  ∀ n X, turn q (φ (n + 1) X) * c (n + 2) X
    = 2 * hop B h w q (θ (n + 1)) (c (n + 1)) X - conj (turn q (φ n X)) * c n X

/-- THE BODY'S READ at a place between the postings `n` and `n + 1`: the imaginary part of the
conjugate of the value at `n` times the time link's turn times the value at `n + 1`. -/
def read {V : Type*} (q : ℝ) (φ : ℕ → V → ℝ) (c : ℕ → V → ℂ) (n : ℕ) (X : V) : ℝ :=
  (conj (c n X) * (turn q (φ n X) * c (n + 1) X)).im

/-- THE BODY'S FLOW out of the place `X` along the bond `b`, on the links `ϑ`. -/
def flow {V : Type*} [AddCommGroup V] (w : V → V → ℝ) (q : ℝ) (ϑ : V → V → ℝ) (c : V → ℂ)
    (X b : V) : ℝ :=
  -2 * (conj (c X) * ((w X b : ℂ) * turn q (ϑ X b) * c (X + b))).im

/-- The pointwise core of the rule of two postings. -/
theorem two_step_read (uprev u p x x' T : ℂ) (hstep : u * x' = 2 * T - conj uprev * p) :
    (conj x * (u * x')).im - (conj p * (uprev * x)).im = 2 * (conj x * T).im := by
  have e : (2 : ℂ) * T = T + T := two_mul T
  rw [hstep, e]
  simp only [Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re, Complex.add_im,
    Complex.add_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **THE READ'S CHANGE AT A PLACE IS MINUS THE SUM OF THE BODY'S FLOW OUT ALONG THE BONDS**, from
the body's rule alone: any hold, any weights, any share, any time links, any links. -/
theorem read_change {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ) (q : ℝ)
    (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) (c : ℕ → V → ℂ) (hBody : BodyRule B h w q φ θ c)
    (n : ℕ) (X : V) :
    read q φ c (n + 1) X - read q φ c n X = -placeSum B (flow w q (θ (n + 1)) (c (n + 1))) X := by
  have key : (conj (c (n + 1) X) * (turn q (φ (n + 1) X) * c (n + 2) X)).im
      - (conj (c n X) * (turn q (φ n X) * c (n + 1) X)).im
      = 2 * (conj (c (n + 1) X) * hop B h w q (θ (n + 1)) (c (n + 1)) X).im :=
    two_step_read (turn q (φ n X)) (turn q (φ (n + 1) X)) (c n X) (c (n + 1) X) (c (n + 2) X)
      (hop B h w q (θ (n + 1)) (c (n + 1)) X) (hBody n X)
  have hhold : (conj (c (n + 1) X) * ((h X : ℂ) * c (n + 1) X)).im = 0 := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hhop : (conj (c (n + 1) X) * hop B h w q (θ (n + 1)) (c (n + 1)) X).im
      = (B.map fun b => (conj (c (n + 1) X)
          * ((w X b : ℂ) * turn q (θ (n + 1) X b) * c (n + 1) (X + b))).im).sum := by
    unfold hop
    rw [mul_add, Complex.add_im, im_mul_lsum, hhold, zero_add]
  have hflow : placeSum B (flow w q (θ (n + 1)) (c (n + 1))) X
      = -2 * (B.map fun b => (conj (c (n + 1) X)
          * ((w X b : ℂ) * turn q (θ (n + 1) X b) * c (n + 1) (X + b))).im).sum :=
    lsum_mul B (-2) (fun b => (conj (c (n + 1) X)
      * ((w X b : ℂ) * turn q (θ (n + 1) X b) * c (n + 1) (X + b))).im)
  have hgoal : read q φ c (n + 1) X - read q φ c n X
      = (conj (c (n + 1) X) * (turn q (φ (n + 1) X) * c (n + 2) X)).im
        - (conj (c n X) * (turn q (φ n X) * c (n + 1) X)).im := rfl
  rw [hgoal, key, hhop, hflow]
  ring

/-! ## 4. Light's field, the links' closing defect, and the exact law -/

/-- The difference of a time link along a bond: head less tail. -/
def grad {V : Type*} [AddCommGroup V] (ψ : V → ℝ) (X b : V) : ℝ := ψ (X + b) - ψ X

/-- LIGHT'S FIELD on a bond at the posting `n`: the previous links less the present links, plus the
previous time link's difference along the bond (`θ n` the previous links, `θ (n + 1)` the present
links, `φ n` the previous time link). -/
def lightField {V : Type*} [AddCommGroup V] (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) (n : ℕ)
    (X b : V) : ℝ :=
  θ n X b - θ (n + 1) X b + grad (φ n) X b

/-- THE LINKS' CLOSING DEFECT at a place at the posting `n`: the place sum of light's field, less
the coupling times the body's read there. The links CLOSE at the place when it is zero. -/
def defect {V : Type*} [AddCommGroup V] (B : List V) (q κ : ℝ) (φ : ℕ → V → ℝ) (c : ℕ → V → ℂ)
    (θ : ℕ → V → V → ℝ) (n : ℕ) (X : V) : ℝ :=
  placeSum B (lightField φ θ n) X - κ * read q φ c n X

/-- LIGHT IS FED BY THE BODY'S FLOW at the place `X` in the posting after `n`, with no other net
source there: over the bonds of the place, what light's field gains in the posting is minus the
coupling times the body's flow out along them. No rule of light is named. -/
def FedAt {V : Type*} [AddCommGroup V] (B : List V) (w : V → V → ℝ) (q κ : ℝ) (φ : ℕ → V → ℝ)
    (c : ℕ → V → ℂ) (θ : ℕ → V → V → ℝ) (n : ℕ) (X : V) : Prop :=
  placeSum B (fun Y b => lightField φ θ (n + 1) Y b - lightField φ θ n Y b) X
    = -(κ * placeSum B (flow w q (θ (n + 1)) (c (n + 1))) X)

/-- **THE EXACT LAW, FOR ANY HISTORY OF LINKS.** Around a body that obeys the rule of two postings,
the closing defect at a place changes in a posting by what light's field gains over the bonds of the
place plus the coupling times the body's flow out along them. Nothing is asked of the links. -/
theorem defect_change {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ)
    (q κ : ℝ) (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) (c : ℕ → V → ℂ)
    (hBody : BodyRule B h w q φ θ c) (n : ℕ) (X : V) :
    defect B q κ φ c θ (n + 1) X - defect B q κ φ c θ n X
      = placeSum B (fun Y b => lightField φ θ (n + 1) Y b - lightField φ θ n Y b) X
        + κ * placeSum B (flow w q (θ (n + 1)) (c (n + 1))) X := by
  have hr := read_change B h w q φ θ c hBody n X
  have hs := placeSum_sub B (lightField φ θ (n + 1)) (lightField φ θ n) X
  unfold defect
  rw [hs]
  linear_combination (-κ) * hr

/-- **THE CLOSING DEFECT IS KEPT AT A POSTING AND PLACE EXACTLY WHEN LIGHT IS FED THERE BY THE
BODY'S FLOW.** -/
theorem closing_kept_iff_fed {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ)
    (w : V → V → ℝ) (q κ : ℝ) (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) (c : ℕ → V → ℂ)
    (hBody : BodyRule B h w q φ θ c) (n : ℕ) (X : V) :
    defect B q κ φ c θ (n + 1) X = defect B q κ φ c θ n X ↔ FedAt B w q κ φ c θ n X := by
  have hd := defect_change B h w q κ φ θ c hBody n X
  unfold FedAt
  constructor
  · intro e
    linarith
  · intro e
    linarith

/-- Fed at every posting, the defect at a place is at every posting what it was at the first. -/
theorem defect_eq_start {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ)
    (q κ : ℝ) (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) (c : ℕ → V → ℂ)
    (hBody : BodyRule B h w q φ θ c) (X : V) (hFed : ∀ n, FedAt B w q κ φ c θ n X) (n : ℕ) :
    defect B q κ φ c θ n X = defect B q κ φ c θ 0 X := by
  induction n with
  | zero => rfl
  | succ k ih => rw [(closing_kept_iff_fed B h w q κ φ θ c hBody k X).mpr (hFed k), ih]

/-- **THE LINKS STAY CLOSED, POSTING AFTER POSTING** (the catalog sentence). Around a body of one
value at a place that obeys the rule of two postings, if light is fed by the body's flow at every
posting and place, then links that close at every place at the first posting close at every place at
every posting. -/
theorem links_stay_closed {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ)
    (q κ : ℝ) (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) (c : ℕ → V → ℂ)
    (hBody : BodyRule B h w q φ θ c) (hFed : ∀ n X, FedAt B w q κ φ c θ n X)
    (hStart : ∀ X, defect B q κ φ c θ 0 X = 0) (n : ℕ) (X : V) :
    defect B q κ φ c θ n X = 0 := by
  rw [defect_eq_start B h w q κ φ θ c hBody X (fun m => hFed m X) n]
  exact hStart X

/-- **EXACTLY WHEN.** The links close at every posting and place exactly when they close at every
place at the first posting and light is fed by the body's flow at every posting and place. -/
theorem closed_forever_iff {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ)
    (q κ : ℝ) (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) (c : ℕ → V → ℂ)
    (hBody : BodyRule B h w q φ θ c) :
    (∀ n X, defect B q κ φ c θ n X = 0)
      ↔ (∀ X, defect B q κ φ c θ 0 X = 0) ∧ ∀ n X, FedAt B w q κ φ c θ n X := by
  constructor
  · intro hall
    refine ⟨fun X => hall 0 X, fun n X => ?_⟩
    refine (closing_kept_iff_fed B h w q κ φ θ c hBody n X).mp ?_
    rw [hall (n + 1) X, hall n X]
  · intro hboth n X
    exact links_stay_closed B h w q κ φ θ c hBody hboth.2 hboth.1 n X

/-! ## 5. Rules of light that feed it by the body's flow -/

/-- THE STEP POLYNOMIAL of an operator `L` on link fields: `1 - L/2 + L^2/24 + L^3/144`. -/
def stepPoly {V : Type*} (L : (V → V → ℝ) → V → V → ℝ) (ϑ : V → V → ℝ) (X b : V) : ℝ :=
  ϑ X b - (1 / 2) * L ϑ X b + (1 / 24) * L (L ϑ) X b + (1 / 144) * L (L (L ϑ)) X b

/-- LIGHT'S OWN TERM on a bond: twice what the step polynomial of light's own operator takes away
from the present links. -/
def ownTerm {V : Type*} (L : (V → V → ℝ) → V → V → ℝ) (ϑ : V → V → ℝ) (X b : V) : ℝ :=
  2 * (ϑ X b - stepPoly L ϑ X b)

/-- LIGHT'S RULE OF TWO POSTINGS with own operator `L`, coupling `κ` and source `S`: the next links
are twice the step polynomial of `L` on the present links, less the previous links, plus the
coupling times the source on the bond, plus the change of the time links' differences along it. -/
def LightRule {V : Type*} [AddCommGroup V] (L : (V → V → ℝ) → V → V → ℝ) (κ : ℝ)
    (S : ℕ → V → V → ℝ) (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) : Prop :=
  ∀ n X b, θ (n + 2) X b
    = 2 * stepPoly L (θ (n + 1)) X b - θ n X b + κ * S (n + 1) X b
      + (grad (φ (n + 1)) X b - grad (φ n) X b)

/-- An operator on link fields HAS NO NET SOURCE on the bond list `B`: its answer sums to zero over
the bonds of every place, for every link field. -/
def NoSource {V : Type*} (B : List V) (L : (V → V → ℝ) → V → V → ℝ) : Prop :=
  ∀ ϑ X, placeSum B (L ϑ) X = 0

theorem ownTerm_eq {V : Type*} (L : (V → V → ℝ) → V → V → ℝ) (ϑ : V → V → ℝ) (X b : V) :
    ownTerm L ϑ X b = L ϑ X b - (1 / 12) * L (L ϑ) X b - (1 / 72) * L (L (L ϑ)) X b := by
  unfold ownTerm stepPoly
  ring

/-- The own term of an operator with no net source has zero place sum. -/
theorem placeSum_ownTerm {V : Type*} (B : List V) (L : (V → V → ℝ) → V → V → ℝ)
    (hL : NoSource B L) (ϑ : V → V → ℝ) (X : V) : placeSum B (ownTerm L ϑ) X = 0 := by
  have h1 : (B.map fun b => L ϑ X b).sum = 0 := hL ϑ X
  have h2 : (B.map fun b => L (L ϑ) X b).sum = 0 := hL (L ϑ) X
  have h3 : (B.map fun b => L (L (L ϑ)) X b).sum = 0 := hL (L (L ϑ)) X
  have e : placeSum B (ownTerm L ϑ) X
      = (B.map fun b =>
          L ϑ X b - (1 / 12) * L (L ϑ) X b - (1 / 72) * L (L (L ϑ)) X b).sum :=
    congrArg List.sum (List.map_congr_left fun b _ => ownTerm_eq L ϑ X b)
  have e2 := lsum_lin3 B (1 / 12) (1 / 72) (fun b => L ϑ X b) (fun b => L (L ϑ) X b)
    (fun b => L (L (L ϑ)) X b)
  rw [e, e2, h1, h2, h3]
  ring

/-- Under light's rule, what light's field gains on a bond in a posting is light's own term less the
coupling times the source. -/
theorem lightField_gain {V : Type*} [AddCommGroup V] (L : (V → V → ℝ) → V → V → ℝ) (κ : ℝ)
    (S : ℕ → V → V → ℝ) (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) (hLight : LightRule L κ S φ θ)
    (n : ℕ) (X b : V) :
    lightField φ θ (n + 1) X b - lightField φ θ n X b
      = ownTerm L (θ (n + 1)) X b - κ * S (n + 1) X b := by
  have hl := hLight n X b
  have e : lightField φ θ (n + 1) X b - lightField φ θ n X b
      = (θ (n + 1) X b - θ (n + 2) X b + grad (φ (n + 1)) X b)
        - (θ n X b - θ (n + 1) X b + grad (φ n) X b) := rfl
  rw [e, hl]
  unfold ownTerm
  ring

theorem placeSum_lightField_gain {V : Type*} [AddCommGroup V] (B : List V)
    (L : (V → V → ℝ) → V → V → ℝ) (κ : ℝ) (S : ℕ → V → V → ℝ) (φ : ℕ → V → ℝ)
    (θ : ℕ → V → V → ℝ) (hLight : LightRule L κ S φ θ) (n : ℕ) (X : V) :
    placeSum B (fun Y b => lightField φ θ (n + 1) Y b - lightField φ θ n Y b) X
      = placeSum B (ownTerm L (θ (n + 1))) X - κ * placeSum B (S (n + 1)) X := by
  have hg : placeSum B (fun Y b => lightField φ θ (n + 1) Y b - lightField φ θ n Y b) X
      = placeSum B (fun Y b => ownTerm L (θ (n + 1)) Y b - κ * S (n + 1) Y b) X :=
    placeSum_congr B _ _ X fun b _ => lightField_gain L κ S φ θ hLight n X b
  have hs := placeSum_sub B (ownTerm L (θ (n + 1))) (fun Y b => κ * S (n + 1) Y b) X
  have hm := placeSum_mul B κ (S (n + 1)) X
  rw [hg, hs, hm]

/-- **WITH ANY SOURCE.** Around a body that obeys the rule of two postings, if light's links obey
light's rule with own operator `L` and ANY source `S`, the closing defect at a place changes in a
posting by the place sum of light's own term plus the coupling times (the place sum of the body's
flow less the place sum of the source). -/
theorem defect_change_of_lightRule {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ)
    (w : V → V → ℝ) (q κ : ℝ) (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) (c : ℕ → V → ℂ)
    (hBody : BodyRule B h w q φ θ c) (L : (V → V → ℝ) → V → V → ℝ) (S : ℕ → V → V → ℝ)
    (hLight : LightRule L κ S φ θ) (n : ℕ) (X : V) :
    defect B q κ φ c θ (n + 1) X - defect B q κ φ c θ n X
      = placeSum B (ownTerm L (θ (n + 1))) X
        + κ * (placeSum B (flow w q (θ (n + 1)) (c (n + 1))) X - placeSum B (S (n + 1)) X) := by
  rw [defect_change B h w q κ φ θ c hBody n X,
    placeSum_lightField_gain B L κ S φ θ hLight n X]
  ring

/-- With the body's flow as the source, light is fed by the body's flow at a posting and place
exactly when light's own term has zero place sum there. -/
theorem fedAt_iff_ownTerm {V : Type*} [AddCommGroup V] (B : List V) (w : V → V → ℝ) (q κ : ℝ)
    (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) (c : ℕ → V → ℂ) (L : (V → V → ℝ) → V → V → ℝ)
    (hLight : LightRule L κ (fun n => flow w q (θ n) (c n)) φ θ) (n : ℕ) (X : V) :
    FedAt B w q κ φ c θ n X ↔ placeSum B (ownTerm L (θ (n + 1))) X = 0 := by
  have hg := placeSum_lightField_gain B L κ (fun m => flow w q (θ m) (c m)) φ θ hLight n X
  unfold FedAt
  rw [hg]
  constructor
  · intro e
    linarith
  · intro e
    linarith

/-- **EXACTLY WHEN, FOR LIGHT'S RULE.** With the body's flow as the source and any own operator, the
closing defect is kept at a posting and place exactly when light's own term has zero place sum
there. -/
theorem closing_kept_iff_ownTerm {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ)
    (w : V → V → ℝ) (q κ : ℝ) (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) (c : ℕ → V → ℂ)
    (hBody : BodyRule B h w q φ θ c) (L : (V → V → ℝ) → V → V → ℝ)
    (hLight : LightRule L κ (fun n => flow w q (θ n) (c n)) φ θ) (n : ℕ) (X : V) :
    defect B q κ φ c θ (n + 1) X = defect B q κ φ c θ n X
      ↔ placeSum B (ownTerm L (θ (n + 1))) X = 0 :=
  (closing_kept_iff_fed B h w q κ φ θ c hBody n X).trans
    (fedAt_iff_ownTerm B w q κ φ θ c L hLight n X)

/-- **EVERY OWN OPERATOR WITH NO NET SOURCE FEEDS LIGHT BY THE BODY'S FLOW**: if light's links obey
light's rule with such an own operator and the body's flow as the source, light is fed by the body's
flow at every posting and place. -/
theorem fed_of_noSource {V : Type*} [AddCommGroup V] (B : List V) (w : V → V → ℝ) (q κ : ℝ)
    (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) (c : ℕ → V → ℂ) (L : (V → V → ℝ) → V → V → ℝ)
    (hL : NoSource B L) (hLight : LightRule L κ (fun n => flow w q (θ n) (c n)) φ θ)
    (n : ℕ) (X : V) : FedAt B w q κ φ c θ n X :=
  (fedAt_iff_ownTerm B w q κ φ θ c L hLight n X).mpr (placeSum_ownTerm B L hL (θ (n + 1)) X)

/-! ## 6. The triangle loop operator has no net source -/

/-- The circulation of a link field round the triangle `X`, `X + u`, `X + v`, back to `X`. -/
def circ {V : Type*} [AddCommGroup V] (ϑ : V → V → ℝ) (X u v : V) : ℝ :=
  ϑ X u + ϑ (X + u) (v - u) + ϑ (X + v) (-v)

/-- THE TRIANGLE LOOP OPERATOR on the bond list `B` with triangle weights `tw` and force `f`: on the
bond `b` at the place `X`, half the sum over the bonds `c` of the weight of the pair times the
force of the circulation round the triangle one way less the force of it the other way. -/
def loopOp {V : Type*} [AddCommGroup V] (B : List V) (tw : V → V → ℝ) (f : ℝ → ℝ)
    (ϑ : V → V → ℝ) (X b : V) : ℝ :=
  (1 / 2) * (B.map fun c => tw b c * (f (circ ϑ X b c) - f (circ ϑ X c b))).sum

/-- **THE TRIANGLE LOOP OPERATOR'S ANSWER SUMS TO ZERO OVER THE BONDS OF EVERY PLACE**, for every
link field, every force, and every triangle weights that are the same for a pair of bonds in either
order. -/
theorem loopOp_placeSum {V : Type*} [AddCommGroup V] (B : List V) (tw : V → V → ℝ)
    (htw : ∀ b ∈ B, ∀ c ∈ B, tw b c = tw c b) (f : ℝ → ℝ) (ϑ : V → V → ℝ) (X : V) :
    placeSum B (loopOp B tw f ϑ) X = 0 := by
  have hz := lsum_antisymm B tw (fun b c => f (circ ϑ X b c)) htw
  have e : placeSum B (loopOp B tw f ϑ) X
      = (1 / 2) * (B.map fun b =>
          (B.map fun c => tw b c * (f (circ ϑ X b c) - f (circ ϑ X c b))).sum).sum :=
    lsum_mul B (1 / 2)
      (fun b => (B.map fun c => tw b c * (f (circ ϑ X b c) - f (circ ϑ X c b))).sum)
  rw [e, hz, mul_zero]

/-- LIGHT'S TRIANGLE LOOP LAW at the weight `cL`: the weight times the triangle loop operator. -/
def triLoop {V : Type*} [AddCommGroup V] (B : List V) (tw : V → V → ℝ) (cL : ℝ) (f : ℝ → ℝ)
    (ϑ : V → V → ℝ) (X b : V) : ℝ :=
  cL * loopOp B tw f ϑ X b

/-- **THE TRIANGLE LOOP LAW HAS NO NET SOURCE**, at every weight and for every force. -/
theorem triLoop_noSource {V : Type*} [AddCommGroup V] (B : List V) (tw : V → V → ℝ)
    (htw : ∀ b ∈ B, ∀ c ∈ B, tw b c = tw c b) (cL : ℝ) (f : ℝ → ℝ) :
    NoSource B (triLoop B tw cL f) := by
  intro ϑ X
  have e : placeSum B (triLoop B tw cL f ϑ) X = cL * placeSum B (loopOp B tw f ϑ) X :=
    placeSum_mul B cL (loopOp B tw f ϑ) X
  rw [e, loopOp_placeSum B tw htw f ϑ X, mul_zero]

/-- EQUAL TRIANGLE WEIGHTS: one when the third side `c - b` of the triangle is a bond, else zero. -/
def triW {V : Type*} [AddCommGroup V] (B : List V) (b c : V) : ℝ :=
  @ite ℝ (c - b ∈ B) (Classical.propDecidable (c - b ∈ B)) 1 0

/-- Equal triangle weights are the same for a pair of bonds in either order, when the bond list
holds each bond's reverse. -/
theorem triW_symm {V : Type*} [AddCommGroup V] (B : List V) (hneg : ∀ x ∈ B, -x ∈ B) (b c : V) :
    triW B b c = triW B c b := by
  have hfwd : c - b ∈ B → b - c ∈ B := by
    intro hm
    have hm' := hneg (c - b) hm
    rwa [neg_sub] at hm'
  have hback : b - c ∈ B → c - b ∈ B := by
    intro hm
    have hm' := hneg (b - c) hm
    rwa [neg_sub] at hm'
  unfold triW
  by_cases hm : c - b ∈ B
  · rw [if_pos hm, if_pos (hfwd hm)]
  · rw [if_neg hm, if_neg (fun hm' => hm (hback hm'))]

/-! ## 7. The summary theorem -/

/-- **F-0228.** On any bond list `B` that holds each bond's reverse, take a body of one value at a
place that obeys the rule of two postings (any real hold, any real weights, any share, any time
links, each hop turned by its bond's link at the share), and ANY history of links. Then:

1. at every posting and place the read's change is minus the sum of the body's flow out along the
   bonds;
2. the closing defect is kept at a posting and place exactly when light is fed there by the body's
   flow;
3. if light is fed by the body's flow at every posting and place, links that close at every place
   at the first posting close at every place at every posting;
4. light is so fed whenever the links obey light's rule of two postings with the body's flow as the
   source and an own operator with no net source;
5. the triangle loop law with equal triangle weights, at every weight and for every force, is such
   an own operator.

The only hypothesis is the body's rule. -/
theorem F0228 {V : Type*} [AddCommGroup V] (B : List V) (hneg : ∀ x ∈ B, -x ∈ B) (h : V → ℝ)
    (w : V → V → ℝ) (q κ : ℝ) (φ : ℕ → V → ℝ) (θ : ℕ → V → V → ℝ) (c : ℕ → V → ℂ)
    (hBody : BodyRule B h w q φ θ c) :
    (∀ n X, read q φ c (n + 1) X - read q φ c n X
        = -placeSum B (flow w q (θ (n + 1)) (c (n + 1))) X)
    ∧ (∀ n X, defect B q κ φ c θ (n + 1) X = defect B q κ φ c θ n X ↔ FedAt B w q κ φ c θ n X)
    ∧ ((∀ n X, FedAt B w q κ φ c θ n X) → (∀ X, defect B q κ φ c θ 0 X = 0)
        → ∀ n X, defect B q κ φ c θ n X = 0)
    ∧ (∀ L : (V → V → ℝ) → V → V → ℝ, NoSource B L
        → LightRule L κ (fun n => flow w q (θ n) (c n)) φ θ → ∀ n X, FedAt B w q κ φ c θ n X)
    ∧ (∀ (cL : ℝ) (f : ℝ → ℝ), NoSource B (triLoop B (triW B) cL f)) :=
  ⟨fun n X => read_change B h w q φ θ c hBody n X,
    fun n X => closing_kept_iff_fed B h w q κ φ θ c hBody n X,
    fun hFed hStart n X => links_stay_closed B h w q κ φ θ c hBody hFed hStart n X,
    fun L hL hLight n X => fed_of_noSource B w q κ φ θ c L hL hLight n X,
    fun cL f => triLoop_noSource B (triW B) (fun b _ c _ => triW_symm B hneg b c) cL f⟩

/-! ## 8. The 24 bonds -/

/-- The 24 bonds in doubled whole-number coordinates, the tick's direction first: two steps of two
ticks, six steps along the edges of the cube, sixteen steps of one tick along the cube's half
diagonals. -/
def bondsZ : List (ℤ × ℤ × ℤ × ℤ) :=
  [(2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0), (0, 0, 2, 0), (0, 0, -2, 0),
   (0, 0, 0, 2), (0, 0, 0, -2),
   (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
   (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1),
   (-1, 1, 1, 1), (-1, 1, 1, -1), (-1, 1, -1, 1), (-1, 1, -1, -1),
   (-1, -1, 1, 1), (-1, -1, 1, -1), (-1, -1, -1, 1), (-1, -1, -1, -1)]

theorem bondsZ_length : bondsZ.length = 24 := rfl

theorem bondsZ_nodup : bondsZ.Nodup := by decide +kernel

/-- The list holds each bond's reverse. -/
theorem bondsZ_neg : ∀ p ∈ bondsZ, -p ∈ bondsZ := by decide +kernel

/-- Every bond has squared length four in the doubled coordinates. -/
theorem bondsZ_sq :
    ∀ p ∈ bondsZ, p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 4 := by decide +kernel

/-- A doubled whole-number quadruple as a quaternion (halved). -/
def toH (p : ℤ × ℤ × ℤ × ℤ) : ℍ[ℝ] :=
  ⟨(p.1 : ℝ) / 2, (p.2.1 : ℝ) / 2, (p.2.2.1 : ℝ) / 2, (p.2.2.2 : ℝ) / 2⟩

theorem toH_neg (p : ℤ × ℤ × ℤ × ℤ) : toH (-p) = -toH p := by
  ext <;> simp [toH] <;> ring

theorem toH_injective : Function.Injective toH := by
  intro p p' hpp
  have h1 : (p.1 : ℝ) / 2 = (p'.1 : ℝ) / 2 := congrArg (fun x : ℍ[ℝ] => x.re) hpp
  have h2 : (p.2.1 : ℝ) / 2 = (p'.2.1 : ℝ) / 2 := congrArg (fun x : ℍ[ℝ] => x.imI) hpp
  have h3 : (p.2.2.1 : ℝ) / 2 = (p'.2.2.1 : ℝ) / 2 := congrArg (fun x : ℍ[ℝ] => x.imJ) hpp
  have h4 : (p.2.2.2 : ℝ) / 2 = (p'.2.2.2 : ℝ) / 2 := congrArg (fun x : ℍ[ℝ] => x.imK) hpp
  have e1 : p.1 = p'.1 := by
    have e : (p.1 : ℝ) = (p'.1 : ℝ) := by linarith
    exact_mod_cast e
  have e2 : p.2.1 = p'.2.1 := by
    have e : (p.2.1 : ℝ) = (p'.2.1 : ℝ) := by linarith
    exact_mod_cast e
  have e3 : p.2.2.1 = p'.2.2.1 := by
    have e : (p.2.2.1 : ℝ) = (p'.2.2.1 : ℝ) := by linarith
    exact_mod_cast e
  have e4 : p.2.2.2 = p'.2.2.2 := by
    have e : (p.2.2.2 : ℝ) = (p'.2.2.2 : ℝ) := by linarith
    exact_mod_cast e
  exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))

/-- THE 24 BONDS: the 24 unit quaternions `+-1, +-i, +-j, +-k, (+-1 +-i +-j +-k)/2`. -/
def bonds24 : List ℍ[ℝ] := bondsZ.map toH

theorem bonds24_length : bonds24.length = 24 := by
  unfold bonds24
  rw [List.length_map]
  exact bondsZ_length

theorem bonds24_nodup : bonds24.Nodup := List.Nodup.map toH_injective bondsZ_nodup

/-- The 24 bonds hold each bond's reverse. -/
theorem bonds24_neg : ∀ x ∈ bonds24, -x ∈ bonds24 := by
  intro x hx
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hx
  rw [← hpx, ← toH_neg]
  exact List.mem_map.mpr ⟨-p, bondsZ_neg p hp, rfl⟩

/-- **F-0228 ON THE 24 BONDS.** -/
theorem F0228_bonds24 (h : ℍ[ℝ] → ℝ) (w : ℍ[ℝ] → ℍ[ℝ] → ℝ) (q κ : ℝ) (φ : ℕ → ℍ[ℝ] → ℝ)
    (θ : ℕ → ℍ[ℝ] → ℍ[ℝ] → ℝ) (c : ℕ → ℍ[ℝ] → ℂ) (hBody : BodyRule bonds24 h w q φ θ c) :
    (∀ n X, read q φ c (n + 1) X - read q φ c n X
        = -placeSum bonds24 (flow w q (θ (n + 1)) (c (n + 1))) X)
    ∧ (∀ n X, defect bonds24 q κ φ c θ (n + 1) X = defect bonds24 q κ φ c θ n X
        ↔ FedAt bonds24 w q κ φ c θ n X)
    ∧ ((∀ n X, FedAt bonds24 w q κ φ c θ n X) → (∀ X, defect bonds24 q κ φ c θ 0 X = 0)
        → ∀ n X, defect bonds24 q κ φ c θ n X = 0)
    ∧ (∀ L : (ℍ[ℝ] → ℍ[ℝ] → ℝ) → ℍ[ℝ] → ℍ[ℝ] → ℝ, NoSource bonds24 L
        → LightRule L κ (fun n => flow w q (θ n) (c n)) φ θ
        → ∀ n X, FedAt bonds24 w q κ φ c θ n X)
    ∧ (∀ (cL : ℝ) (f : ℝ → ℝ), NoSource bonds24 (triLoop bonds24 (triW bonds24) cL f)) :=
  F0228 bonds24 bonds24_neg h w q κ φ θ c hBody

/-! ## 9. Runs of the two rules together -/

/-- ONE POSTING of the two rules together, on the body's last two slices and the links' last two
slices `(previous values, present values, previous links, present links)`; `k` counts postings. -/
def post {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ) (q κ : ℝ)
    (L : (V → V → ℝ) → V → V → ℝ) (φ : ℕ → V → ℝ) (k : ℕ)
    (s : (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ)) :
    (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ) :=
  (s.2.1,
    fun X => conj (turn q (φ (k + 1) X))
      * (2 * hop B h w q s.2.2.2 s.2.1 X - conj (turn q (φ k X)) * s.1 X),
    s.2.2.2,
    fun X b => 2 * stepPoly L s.2.2.2 X b - s.2.2.1 X b + κ * flow w q s.2.2.2 s.2.1 X b
      + (grad (φ (k + 1)) X b - grad (φ k) X b))

/-- THE RUN of the two rules together from a start. -/
def run {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ) (q κ : ℝ)
    (L : (V → V → ℝ) → V → V → ℝ) (φ : ℕ → V → ℝ)
    (s0 : (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ)) (n : ℕ) :
    (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ) :=
  Nat.rec (motive := fun _ => (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ)) s0
    (fun k s => post B h w q κ L φ k s) n

/-- The body's values along the run. -/
def runBody {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ) (q κ : ℝ)
    (L : (V → V → ℝ) → V → V → ℝ) (φ : ℕ → V → ℝ)
    (s0 : (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ)) (n : ℕ) : V → ℂ :=
  (run B h w q κ L φ s0 n).1

/-- The links along the run. -/
def runLinks {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ) (q κ : ℝ)
    (L : (V → V → ℝ) → V → V → ℝ) (φ : ℕ → V → ℝ)
    (s0 : (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ)) (n : ℕ) : V → V → ℝ :=
  (run B h w q κ L φ s0 n).2.2.1

theorem runBody_zero {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ)
    (q κ : ℝ) (L : (V → V → ℝ) → V → V → ℝ) (φ : ℕ → V → ℝ)
    (s0 : (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ)) :
    runBody B h w q κ L φ s0 0 = s0.1 := rfl

theorem runBody_one {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ)
    (q κ : ℝ) (L : (V → V → ℝ) → V → V → ℝ) (φ : ℕ → V → ℝ)
    (s0 : (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ)) :
    runBody B h w q κ L φ s0 1 = s0.2.1 := rfl

theorem runLinks_zero {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ)
    (q κ : ℝ) (L : (V → V → ℝ) → V → V → ℝ) (φ : ℕ → V → ℝ)
    (s0 : (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ)) :
    runLinks B h w q κ L φ s0 0 = s0.2.2.1 := rfl

theorem runLinks_one {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ)
    (q κ : ℝ) (L : (V → V → ℝ) → V → V → ℝ) (φ : ℕ → V → ℝ)
    (s0 : (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ)) :
    runLinks B h w q κ L φ s0 1 = s0.2.2.2 := rfl

theorem runBody_step {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ)
    (q κ : ℝ) (L : (V → V → ℝ) → V → V → ℝ) (φ : ℕ → V → ℝ)
    (s0 : (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ)) (n : ℕ) (X : V) :
    runBody B h w q κ L φ s0 (n + 2) X
      = conj (turn q (φ (n + 1) X))
        * (2 * hop B h w q (runLinks B h w q κ L φ s0 (n + 1)) (runBody B h w q κ L φ s0 (n + 1)) X
          - conj (turn q (φ n X)) * runBody B h w q κ L φ s0 n X) := rfl

theorem runLinks_step {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ)
    (q κ : ℝ) (L : (V → V → ℝ) → V → V → ℝ) (φ : ℕ → V → ℝ)
    (s0 : (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ)) (n : ℕ) (X b : V) :
    runLinks B h w q κ L φ s0 (n + 2) X b
      = 2 * stepPoly L (runLinks B h w q κ L φ s0 (n + 1)) X b - runLinks B h w q κ L φ s0 n X b
        + κ * flow w q (runLinks B h w q κ L φ s0 (n + 1)) (runBody B h w q κ L φ s0 (n + 1)) X b
        + (grad (φ (n + 1)) X b - grad (φ n) X b) := rfl

/-- **THE RUN OBEYS THE BODY'S RULE**, on its own links. -/
theorem run_bodyRule {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ)
    (q κ : ℝ) (L : (V → V → ℝ) → V → V → ℝ) (φ : ℕ → V → ℝ)
    (s0 : (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ)) :
    BodyRule B h w q φ (runLinks B h w q κ L φ s0) (runBody B h w q κ L φ s0) := by
  intro n X
  rw [runBody_step, ← mul_assoc, turn_mul_conj, one_mul]

/-- **THE RUN OBEYS LIGHT'S RULE**, with the body's flow as the source. -/
theorem run_lightRule {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ)
    (q κ : ℝ) (L : (V → V → ℝ) → V → V → ℝ) (φ : ℕ → V → ℝ)
    (s0 : (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ)) :
    LightRule L κ
      (fun n => flow w q (runLinks B h w q κ L φ s0 n) (runBody B h w q κ L φ s0 n)) φ
      (runLinks B h w q κ L φ s0) :=
  fun n X b => runLinks_step B h w q κ L φ s0 n X b

/-- **FROM ANY FIRST TWO POSTINGS AND ANY TIME LINKS THE TWO RULES HAVE A RUN.** -/
theorem exists_run {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ)
    (q κ : ℝ) (L : (V → V → ℝ) → V → V → ℝ) (φ : ℕ → V → ℝ) (c0 c1 : V → ℂ)
    (θ0 θ1 : V → V → ℝ) :
    ∃ (c : ℕ → V → ℂ) (θ : ℕ → V → V → ℝ), c 0 = c0 ∧ c 1 = c1 ∧ θ 0 = θ0 ∧ θ 1 = θ1
      ∧ BodyRule B h w q φ θ c ∧ LightRule L κ (fun n => flow w q (θ n) (c n)) φ θ :=
  ⟨runBody B h w q κ L φ (c0, c1, θ0, θ1), runLinks B h w q κ L φ (c0, c1, θ0, θ1),
    rfl, rfl, rfl, rfl, run_bodyRule B h w q κ L φ (c0, c1, θ0, θ1),
    run_lightRule B h w q κ L φ (c0, c1, θ0, θ1)⟩

/-- **EVERY RUN WITH AN OWN OPERATOR OF NO NET SOURCE KEEPS THE CLOSING DEFECT**, at every posting
and place: no hypothesis is left but that on light's own operator. -/
theorem run_closing {V : Type*} [AddCommGroup V] (B : List V) (h : V → ℝ) (w : V → V → ℝ)
    (q κ : ℝ) (L : (V → V → ℝ) → V → V → ℝ) (hL : NoSource B L) (φ : ℕ → V → ℝ)
    (s0 : (V → ℂ) × (V → ℂ) × (V → V → ℝ) × (V → V → ℝ)) (n : ℕ) (X : V) :
    defect B q κ φ (runBody B h w q κ L φ s0) (runLinks B h w q κ L φ s0) n X
      = defect B q κ φ (runBody B h w q κ L φ s0) (runLinks B h w q κ L φ s0) 0 X :=
  defect_eq_start B h w q κ φ (runLinks B h w q κ L φ s0) (runBody B h w q κ L φ s0)
    (run_bodyRule B h w q κ L φ s0) X
    (fun m => fed_of_noSource B w q κ φ (runLinks B h w q κ L φ s0) (runBody B h w q κ L φ s0) L hL
      (run_lightRule B h w q κ L φ s0) m X) n

/-- **ON THE 24 BONDS, WITH THE TRIANGLE LOOP LAW, NO HYPOTHESIS IS LEFT.** For every hold, weights,
share, coupling, weight and force of light's law, time links and start, the run of the two rules
keeps the closing defect at every posting and place; so its links close at every posting exactly
when they close at the first. -/
theorem run_closing_bonds24 (h : ℍ[ℝ] → ℝ) (w : ℍ[ℝ] → ℍ[ℝ] → ℝ) (q κ cL : ℝ) (f : ℝ → ℝ)
    (φ : ℕ → ℍ[ℝ] → ℝ)
    (s0 : (ℍ[ℝ] → ℂ) × (ℍ[ℝ] → ℂ) × (ℍ[ℝ] → ℍ[ℝ] → ℝ) × (ℍ[ℝ] → ℍ[ℝ] → ℝ)) :
    (∀ n X,
      defect bonds24 q κ φ
          (runBody bonds24 h w q κ (triLoop bonds24 (triW bonds24) cL f) φ s0)
          (runLinks bonds24 h w q κ (triLoop bonds24 (triW bonds24) cL f) φ s0) n X
        = defect bonds24 q κ φ
          (runBody bonds24 h w q κ (triLoop bonds24 (triW bonds24) cL f) φ s0)
          (runLinks bonds24 h w q κ (triLoop bonds24 (triW bonds24) cL f) φ s0) 0 X)
    ∧ ((∀ n X,
        defect bonds24 q κ φ
          (runBody bonds24 h w q κ (triLoop bonds24 (triW bonds24) cL f) φ s0)
          (runLinks bonds24 h w q κ (triLoop bonds24 (triW bonds24) cL f) φ s0) n X = 0)
      ↔ ∀ X,
        defect bonds24 q κ φ
          (runBody bonds24 h w q κ (triLoop bonds24 (triW bonds24) cL f) φ s0)
          (runLinks bonds24 h w q κ (triLoop bonds24 (triW bonds24) cL f) φ s0) 0 X = 0) := by
  have hkept := fun (n : ℕ) (X : ℍ[ℝ]) =>
    run_closing bonds24 h w q κ (triLoop bonds24 (triW bonds24) cL f)
      (triLoop_noSource bonds24 (triW bonds24)
        (fun b _ c _ => triW_symm bonds24 bonds24_neg b c) cL f) φ s0 n X
  refine ⟨hkept, ?_, ?_⟩
  · intro hall X
    exact hall 0 X
  · intro hStart n X
    rw [hkept n X]
    exact hStart X

/-! ## 10. The result is not empty -/

/-- A built start (not a body): the value `(Re X)^2 + i` at the place `X`. -/
def bump (X : ℍ[ℝ]) : ℂ := ((X.re ^ 2 : ℝ) : ℂ) + Complex.I

/-- With unit weights and links of zero angle, the built start's flow out of `X` along `b`. -/
theorem bump_flow (q : ℝ) (X b : ℍ[ℝ]) :
    flow (fun _ _ => 1) q (fun _ _ => 0) bump X b = 2 * ((X + b).re ^ 2 - X.re ^ 2) := by
  have e : flow (fun _ _ => 1) q (fun _ _ => 0) bump X b
      = -2 * (conj (((X.re ^ 2 : ℝ) : ℂ) + Complex.I)
          * (((1 : ℝ) : ℂ) * turn q 0 * ((((X + b).re ^ 2 : ℝ) : ℂ) + Complex.I))).im := rfl
  rw [e, turn_zero, Complex.ofReal_one, one_mul, one_mul]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Over the 24 bonds, twice the squared tick coordinates sum to 12. -/
theorem bonds24_tick_sq : (bonds24.map fun b => 2 * b.re ^ 2).sum = 12 := by
  simp [bonds24, bondsZ, toH]
  norm_num

/-- The built start's flows out of the place 0 sum to 12 over the 24 bonds. -/
theorem bump_flow_sum (q : ℝ) :
    placeSum bonds24 (flow (fun _ _ => 1) q (fun _ _ => 0) bump) 0 = 12 := by
  have e : placeSum bonds24 (flow (fun _ _ => 1) q (fun _ _ => 0) bump) 0
      = (bonds24.map fun b => 2 * b.re ^ 2).sum := by
    refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
    rw [bump_flow, zero_add, Quaternion.re_zero]
    ring
  rw [e, bonds24_tick_sq]

/-- The triangle loop law with equal triangle weights on the 24 bonds has no net source. -/
theorem triLoop24_noSource (cL : ℝ) (f : ℝ → ℝ) :
    NoSource bonds24 (triLoop bonds24 (triW bonds24) cL f) :=
  triLoop_noSource bonds24 (triW bonds24) (fun b _ c _ => triW_symm bonds24 bonds24_neg b c) cL f

/-- The body's values along the built run: no hold, unit weights, time links of zero angle, light's
triangle loop law at the weight `cL` with force `f`, from the built start at both first postings and
links of zero angle. -/
def witBody (q κ cL : ℝ) (f : ℝ → ℝ) : ℕ → ℍ[ℝ] → ℂ :=
  runBody bonds24 (fun _ => 0) (fun _ _ => 1) q κ (triLoop bonds24 (triW bonds24) cL f)
    (fun _ _ => 0) (bump, bump, fun _ _ => 0, fun _ _ => 0)

/-- The links along the built run. -/
def witLinks (q κ cL : ℝ) (f : ℝ → ℝ) : ℕ → ℍ[ℝ] → ℍ[ℝ] → ℝ :=
  runLinks bonds24 (fun _ => 0) (fun _ _ => 1) q κ (triLoop bonds24 (triW bonds24) cL f)
    (fun _ _ => 0) (bump, bump, fun _ _ => 0, fun _ _ => 0)

theorem wit_bodyRule (q κ cL : ℝ) (f : ℝ → ℝ) :
    BodyRule bonds24 (fun _ => 0) (fun _ _ => 1) q (fun _ _ => 0) (witLinks q κ cL f)
      (witBody q κ cL f) :=
  run_bodyRule bonds24 (fun _ => 0) (fun _ _ => 1) q κ (triLoop bonds24 (triW bonds24) cL f)
    (fun _ _ => 0) (bump, bump, fun _ _ => 0, fun _ _ => 0)

theorem wit_lightRule (q κ cL : ℝ) (f : ℝ → ℝ) :
    LightRule (triLoop bonds24 (triW bonds24) cL f) κ
      (fun n => flow (fun _ _ => 1) q (witLinks q κ cL f n) (witBody q κ cL f n)) (fun _ _ => 0)
      (witLinks q κ cL f) :=
  run_lightRule bonds24 (fun _ => 0) (fun _ _ => 1) q κ (triLoop bonds24 (triW bonds24) cL f)
    (fun _ _ => 0) (bump, bump, fun _ _ => 0, fun _ _ => 0)

/-- The built run's read is zero at every place at the first posting. -/
theorem wit_read_zero (q κ cL : ℝ) (f : ℝ → ℝ) (X : ℍ[ℝ]) :
    read q (fun _ _ => 0) (witBody q κ cL f) 0 X = 0 := by
  have e : read q (fun _ _ => 0) (witBody q κ cL f) 0 X
      = (conj (bump X) * (turn q 0 * bump X)).im := rfl
  rw [e, turn_zero, one_mul]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The built run's links close at every place at the first posting. -/
theorem wit_closes_at_start (q κ cL : ℝ) (f : ℝ → ℝ) (X : ℍ[ℝ]) :
    defect bonds24 q κ (fun _ _ => 0) (witBody q κ cL f) (witLinks q κ cL f) 0 X = 0 := by
  have hz : ∀ b ∈ bonds24, lightField (fun _ _ => 0) (witLinks q κ cL f) 0 X b = 0 := by
    intro b _
    have e : lightField (fun _ _ => 0) (witLinks q κ cL f) 0 X b = (0 : ℝ) - 0 + (0 - 0) := rfl
    rw [e]
    ring
  have hfield : placeSum bonds24 (lightField (fun _ _ => 0) (witLinks q κ cL f) 0) X = 0 :=
    (placeSum_congr bonds24 (lightField (fun _ _ => 0) (witLinks q κ cL f) 0) (fun _ _ => 0) X
      hz).trans (placeSum_zero bonds24 X)
  unfold defect
  rw [hfield, wit_read_zero]
  ring

/-- The built run's read at the place 0 is -12 at the second posting. -/
theorem wit_read_one (q κ cL : ℝ) (f : ℝ → ℝ) :
    read q (fun _ _ => 0) (witBody q κ cL f) 1 0 = -12 := by
  have hch : read q (fun _ _ => 0) (witBody q κ cL f) 1 0
      - read q (fun _ _ => 0) (witBody q κ cL f) 0 0
      = -placeSum bonds24 (flow (fun _ _ => 1) q (fun _ _ => 0) bump) 0 :=
    read_change bonds24 (fun _ => 0) (fun _ _ => 1) q (fun _ _ => 0) (witLinks q κ cL f)
      (witBody q κ cL f) (wit_bodyRule q κ cL f) 0 0
  have hsum := bump_flow_sum q
  have h0 := wit_read_zero q κ cL f 0
  linarith

/-- The built run's links' field at the place 0 has the place sum -12 times the coupling at the
second posting. -/
theorem wit_field_one (q κ cL : ℝ) (f : ℝ → ℝ) :
    placeSum bonds24 (lightField (fun _ _ => 0) (witLinks q κ cL f) 1) 0 = -12 * κ := by
  have hFed : ∀ n X, FedAt bonds24 (fun _ _ => 1) q κ (fun _ _ => 0) (witBody q κ cL f)
      (witLinks q κ cL f) n X :=
    fun n X => fed_of_noSource bonds24 (fun _ _ => 1) q κ (fun _ _ => 0) (witLinks q κ cL f)
      (witBody q κ cL f) (triLoop bonds24 (triW bonds24) cL f) (triLoop24_noSource cL f)
      (wit_lightRule q κ cL f) n X
  have hd : placeSum bonds24 (lightField (fun _ _ => 0) (witLinks q κ cL f) 1) 0
      - κ * read q (fun _ _ => 0) (witBody q κ cL f) 1 0 = 0 :=
    links_stay_closed bonds24 (fun _ => 0) (fun _ _ => 1) q κ (fun _ _ => 0) (witLinks q κ cL f)
      (witBody q κ cL f) (wit_bodyRule q κ cL f) hFed (wit_closes_at_start q κ cL f) 1 0
  rw [wit_read_one] at hd
  linarith

/-- **THE RESULT IS NOT EMPTY.** On the 24 bonds, for every share, coupling, weight and force of
light's triangle loop law (no hold, unit weights, time links of zero angle): there is a history that
obeys the body's rule and light's rule fed by the body's flow, whose links close at every place at
the first posting, whose read at the place 0 is 0 at the first posting and -12 at the next, and
whose links' field at the place 0 then has the place sum -12 times the coupling. -/
theorem closing_start_with_moving_read (q κ cL : ℝ) (f : ℝ → ℝ) :
    ∃ (c : ℕ → ℍ[ℝ] → ℂ) (θ : ℕ → ℍ[ℝ] → ℍ[ℝ] → ℝ),
      BodyRule bonds24 (fun _ => 0) (fun _ _ => 1) q (fun _ _ => 0) θ c
      ∧ LightRule (triLoop bonds24 (triW bonds24) cL f) κ
          (fun n => flow (fun _ _ => 1) q (θ n) (c n)) (fun _ _ => 0) θ
      ∧ (∀ X, defect bonds24 q κ (fun _ _ => 0) c θ 0 X = 0)
      ∧ read q (fun _ _ => 0) c 0 0 = 0
      ∧ read q (fun _ _ => 0) c 1 0 = -12
      ∧ placeSum bonds24 (lightField (fun _ _ => 0) θ 1) 0 = -12 * κ :=
  ⟨witBody q κ cL f, witLinks q κ cL f, wit_bodyRule q κ cL f, wit_lightRule q κ cL f,
    wit_closes_at_start q κ cL f, wit_read_zero q κ cL f 0, wit_read_one q κ cL f,
    wit_field_one q κ cL f⟩

/-- A light whose own operator HAS a net source: the constant one. -/
def constOp {V : Type*} (ϑ : V → V → ℝ) (X b : V) : ℝ := 1 + 0 * ϑ X b

/-- **"NO OTHER SOURCE" CANNOT BE DROPPED.** On the 24 bonds, if light's links obey light's rule with
the body's flow as the source but with the constant one as own operator, then around every body that
obeys the rule of two postings the closing defect rises by 65/3 at every place in every posting; so
links that close at a posting do not close at the next. -/
theorem net_source_changes_defect (h : ℍ[ℝ] → ℝ) (w : ℍ[ℝ] → ℍ[ℝ] → ℝ) (q κ : ℝ)
    (φ : ℕ → ℍ[ℝ] → ℝ) (θ : ℕ → ℍ[ℝ] → ℍ[ℝ] → ℝ) (c : ℕ → ℍ[ℝ] → ℂ)
    (hBody : BodyRule bonds24 h w q φ θ c)
    (hLight : LightRule constOp κ (fun n => flow w q (θ n) (c n)) φ θ) (n : ℕ) (X : ℍ[ℝ]) :
    defect bonds24 q κ φ c θ (n + 1) X - defect bonds24 q κ φ c θ n X = 65 / 3 := by
  have hd := defect_change_of_lightRule bonds24 h w q κ φ θ c hBody constOp
    (fun m => flow w q (θ m) (c m)) hLight n X
  have hown : placeSum bonds24 (ownTerm constOp (θ (n + 1))) X = 65 / 3 := by
    have e : placeSum bonds24 (ownTerm constOp (θ (n + 1))) X
        = (bonds24.map fun _ => (65 / 72 : ℝ)).sum := by
      refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
      rw [ownTerm_eq]
      unfold constOp
      ring
    rw [e, List.map_const', List.sum_replicate, bonds24_length]
    norm_num
  rw [hd, hown]
  ring

end

end W49_F0228

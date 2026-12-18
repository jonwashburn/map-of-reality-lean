import Mathlib

/-!
# W49 F-0239: one step of a body and light together that does both jobs

Catalog sentence (square F-0239): "Derive one step of a body and light together in which the body
keeps its count, light's links are fed by the body, and the links' closing is kept from posting to
posting."
Catalog title: "A step that does both jobs: it moves a body, feeds light, and keeps the links'
closing."

The sentence asks for ONE step with three properties. This file BUILDS such a step from its own
definitions (Mathlib only) and proves the three properties of it. No law of motion is used: the
legacy grant "the accepted law of motion" is not a hypothesis of any statement here.

## The objects

* Places are the points of any commutative group `V`; the bonds of a place are a list `B` of steps.
  The 24 bonds are `bonds24`: the 24 unit quaternions `+-1, +-i, +-j, +-k, (+-1 +-i +-j +-k)/2`.
* A link field gives a real angle to each place and bond; a time link gives a real angle to each
  place. `turn q a = cos (q a) + i sin (q a)` is the turn of the angle `a` at the share `q`.
* THE BODY has one complex value at a place. Its COUNT at a place is the plain square of its value
  there (`count`).
* THE BODY'S STEP is an ordered list of LAYERS (`layersStep`). A layer (`Layer`: a bond direction,
  a set of lower places, two real numbers `cs`, `sn`) hops every lower place with the place one
  bond ahead by the two-place hop `pairLo`, `pairHi`, turned by that bond's link at the share. In
  a posting the stepped value is then turned by the time link (`layersPost`).
* WHAT THE BODY FEEDS (`layersFeed`): on each bond, the share times the count the hops carry along
  that bond (`layersCarry`, the sum of each layer's own carry at the state that layer acts on).
* ONE POSTING OF THE BODY AND LIGHT TOGETHER (`jointPost`), on the state `(body values, previous
  links, present links, previous time link)`, given the next time link: the body steps on the
  present links; light's next links are twice the step polynomial of light's own operator on the
  present links, less the previous links, plus the coupling times the body's feed, plus the change
  of the time links' differences.
* LIGHT'S FIELD of a state on a bond (`stField`): previous links less present links plus the
  previous time link's difference. THE CLOSING DEFECT at a place (`stDefect`): the bond sum of
  light's field, less the coupling times the share times the count there. The links CLOSE at the
  place when it is zero.

## What is proved

1. THE BODY KEEPS ITS COUNT. Each hop keeps the count of its two places together
   (`pair_count_kept`, `layerStep_pair_count`). For a state of finite support the whole count, the
   sum of the plain squares over all places, is the same after a layer (`layer_count_kept`), after
   any ordered list of paired layers (`layers_count_kept`), and after the posting
   (`layersPost_count_kept`). The support stays finite (`layers_support`).
2. LIGHT'S LINKS ARE FED BY THE BODY. Bond by bond, light's field after a posting is the field
   before, plus light's own term, less the coupling times the body's feed on that bond
   (`light_fed_by_body`). The feed is a bond current: read from the far end of a bond it is the
   opposite (`layersCarry_antisymm`), and its bond sum at a place is minus the share times the
   change of the count there (`layers_carry_place`, `layers_feed_identity`).
3. THE CLOSING IS KEPT. `defect_post`: the exact change of the defect in a posting, for ANY body
   posting, ANY feed and ANY own operator of light. `both_jobs`: it is zero when light's own
   operator has no net source and the feed has the place identity. `both_jobs_iff`: for a coupling
   that is not zero, the defect is kept by every posting EXACTLY WHEN the feed has the place
   identity. `run_defect`, `run_closes_iff`: along every run the links close at every posting
   exactly when they close at the start.
4. `loopOp_placeSum`, `triLoop_noSource`: light's triangle loop law (any force, any weight, equal
   triangle weights) has no net source; it is the own operator of the built step.
5. `F0239`, `F0239_bonds24`: the summary for every ordered list of paired layers on a bond list
   without repeats that holds each bond's reverse, and on the 24 bonds.
6. `both_jobs_with_moving_count`: the result is not empty. On the 24 bonds, for every share,
   coupling, weight and force, a built layer and a built start whose links close at every posting
   of every run while the count at the place 0 goes from 1 to 0 in the first posting.

## Scope / Not claimed

* The step is BUILT, not derived: ordered lists of layers of two-place hops on a body of one value
  at a place. That it is the law of a real body (its four hands, its mass, any rate) is NOT
  claimed, and the accepted law of motion is not used. The sentence asks for one step with the
  three properties; this is one.
* The feed of a list of layers is DEFINED as the share times the sum of each layer's own carry at
  the state that layer acts on. It is proved to be a bond current that accounts for the count. That
  it is the step's rate of change as a link's angle turns is not proved here.
* The whole count is treated for states of finite support. Nothing is said of states of infinite
  support beyond the count of each pair.
* That the links close at the start is a hypothesis wherever "close at every posting" is concluded.
* Light's own operator in the summary is the triangle loop law; `both_jobs` holds for any own
  operator with no net source. Two sub-steps of light to one posting of the body are not treated.
* No charge of matter, no far field, no pull between bodies, no speed and no measured number is in
  this file.
-/

namespace W49_F0239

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

/-- A sum that reads a value at one member only is zero when that member is not in the list. -/
theorem lsum_ite_absent {α : Type*} (l : List α) (b0 : α) (v : ℝ) (h0 : b0 ∉ l) :
    (l.map fun β => @ite ℝ (β = b0) (Classical.propDecidable (β = b0)) v 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ b0 := fun e => h0 (List.mem_cons.mpr (Or.inl e.symm))
    have hxs : b0 ∉ xs := fun e => h0 (List.mem_cons.mpr (Or.inr e))
    rw [List.map_cons, List.sum_cons, if_neg hx, ih hxs, add_zero]

/-- A sum that reads a value at one member only is that value, on a list without repeats that holds
the member. -/
theorem lsum_ite_single {α : Type*} (l : List α) (hl : l.Nodup) (b0 : α) (v : ℝ) (h0 : b0 ∈ l) :
    (l.map fun β => @ite ℝ (β = b0) (Classical.propDecidable (β = b0)) v 0).sum = v := by
  induction l with
  | nil => simp at h0
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    by_cases hx : x = b0
    · have hxs : b0 ∉ xs := by
        intro e
        apply hl.1
        rw [hx]
        exact e
      rw [if_pos hx, lsum_ite_absent xs b0 v hxs, add_zero]
    · have hmem : b0 ∈ xs := by
        rcases List.mem_cons.mp h0 with e | e
        · exact absurd e.symm hx
        · exact e
      rw [if_neg hx, ih hl.2 hmem, zero_add]

/-! ## 2. Place sums -/

/-- THE PLACE SUM (bond sum) of a bond field `F` at the place `X`: the sum of `F X b` over the bonds
`b` of the list `B`. -/
def placeSum {V : Type*} (B : List V) (F : V → V → ℝ) (X : V) : ℝ := (B.map fun b => F X b).sum

theorem placeSum_zero {V : Type*} (B : List V) (X : V) : placeSum B (fun _ _ => 0) X = 0 :=
  lsum_zero B

theorem placeSum_add {V : Type*} (B : List V) (F G : V → V → ℝ) (X : V) :
    placeSum B (fun Y b => F Y b + G Y b) X = placeSum B F X + placeSum B G X :=
  lsum_add B (fun b => F X b) (fun b => G X b)

theorem placeSum_sub {V : Type*} (B : List V) (F G : V → V → ℝ) (X : V) :
    placeSum B (fun Y b => F Y b - G Y b) X = placeSum B F X - placeSum B G X :=
  lsum_sub B (fun b => F X b) (fun b => G X b)

theorem placeSum_mul {V : Type*} (B : List V) (r : ℝ) (F : V → V → ℝ) (X : V) :
    placeSum B (fun Y b => r * F Y b) X = r * placeSum B F X :=
  lsum_mul B r (fun b => F X b)

theorem placeSum_congr {V : Type*} (B : List V) (F G : V → V → ℝ) (X : V)
    (hFG : ∀ b ∈ B, F X b = G X b) : placeSum B F X = placeSum B G X :=
  congrArg List.sum (List.map_congr_left hFG)

/-! ## 3. Turns -/

/-- THE TURN of a link of angle `a` at the share `q`: the complex number `cos (q a) + i sin (q a)`. -/
def turn (q a : ℝ) : ℂ := ⟨Real.cos (q * a), Real.sin (q * a)⟩

/-- A turn has plain square one. -/
theorem turn_normSq (q a : ℝ) : Complex.normSq (turn q a) = 1 := by
  have hcs := Real.cos_sq_add_sin_sq (q * a)
  unfold turn
  rw [Complex.normSq_mk]
  linear_combination hcs

/-! ## 4. Light: its own term, and the triangle loop law -/

/-- The difference of a time link along a bond: head less tail. -/
def grad {V : Type*} [AddCommGroup V] (ψ : V → ℝ) (X b : V) : ℝ := ψ (X + b) - ψ X

/-- THE STEP POLYNOMIAL of an operator `L` on link fields: `1 - L/2 + L^2/24 + L^3/144`. -/
def stepPoly {V : Type*} (L : (V → V → ℝ) → V → V → ℝ) (ϑ : V → V → ℝ) (X b : V) : ℝ :=
  ϑ X b - (1 / 2) * L ϑ X b + (1 / 24) * L (L ϑ) X b + (1 / 144) * L (L (L ϑ)) X b

/-- LIGHT'S OWN TERM on a bond: twice what the step polynomial of light's own operator takes away
from the present links. -/
def ownTerm {V : Type*} (L : (V → V → ℝ) → V → V → ℝ) (ϑ : V → V → ℝ) (X b : V) : ℝ :=
  2 * (ϑ X b - stepPoly L ϑ X b)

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

/-! ## 5. One posting of a body and light together, and the exact law of the closing

This section is about ANY body: its states are the members of any type `St`, its count at a place
is any function `N`, its posting is any map `P` (given the next time link and the present links),
and what it feeds is any bond field `Fd` (of the present links and the state). -/

/-- LIGHT'S FIELD of a joint state `(body, previous links, present links, previous time link)` on a
bond: the previous links less the present links, plus the previous time link's difference. -/
def stField {V : Type*} [AddCommGroup V] {St : Type*}
    (s : St × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ)) (X b : V) : ℝ :=
  s.2.1 X b - s.2.2.1 X b + grad s.2.2.2 X b

/-- THE CLOSING DEFECT of a joint state at a place: the bond sum of light's field, less the coupling
times the share times the body's count there. The links CLOSE at the place when it is zero. -/
def stDefect {V : Type*} [AddCommGroup V] {St : Type*} (B : List V) (N : St → V → ℝ) (q κ : ℝ)
    (s : St × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ)) (X : V) : ℝ :=
  placeSum B (stField s) X - κ * (q * N s.1 X)

/-- ONE POSTING OF A BODY AND LIGHT TOGETHER, given the next time link `ψ`: the body is posted on the
present links; light's next links are twice the step polynomial of light's own operator `L` on the
present links, less the previous links, plus the coupling times what the body feeds on the bond,
plus the change of the time links' differences along it. -/
def jointPost {V : Type*} [AddCommGroup V] {St : Type*}
    (P : (V → ℝ) → (V → V → ℝ) → St → St) (Fd : (V → V → ℝ) → St → V → V → ℝ) (κ : ℝ)
    (L : (V → V → ℝ) → V → V → ℝ) (ψ : V → ℝ)
    (s : St × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ)) :
    St × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ) :=
  (P ψ s.2.2.1 s.1, s.2.2.1,
    fun X b => 2 * stepPoly L s.2.2.1 X b - s.2.1 X b + κ * Fd s.2.2.1 s.1 X b
      + (grad ψ X b - grad s.2.2.2 X b),
    ψ)

/-- **LIGHT'S LINKS ARE FED BY THE BODY, BOND BY BOND.** Light's field after a posting is the field
before, plus light's own term, less the coupling times what the body feeds on that bond. -/
theorem light_fed_by_body {V : Type*} [AddCommGroup V] {St : Type*}
    (P : (V → ℝ) → (V → V → ℝ) → St → St) (Fd : (V → V → ℝ) → St → V → V → ℝ) (κ : ℝ)
    (L : (V → V → ℝ) → V → V → ℝ) (ψ : V → ℝ)
    (s : St × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ)) (X b : V) :
    stField (jointPost P Fd κ L ψ s) X b
      = stField s X b + ownTerm L s.2.2.1 X b - κ * Fd s.2.2.1 s.1 X b := by
  have e : stField (jointPost P Fd κ L ψ s) X b
      = s.2.2.1 X b
        - (2 * stepPoly L s.2.2.1 X b - s.2.1 X b + κ * Fd s.2.2.1 s.1 X b
          + (grad ψ X b - grad s.2.2.2 X b))
        + grad ψ X b := rfl
  rw [e]
  unfold stField ownTerm
  ring

/-- **THE EXACT LAW OF THE CLOSING, FOR ANY BODY, ANY FEED AND ANY LIGHT.** In one posting the
closing defect at a place changes by the place sum of light's own term, less the coupling times (the
place sum of what the body feeds plus the share times the change of the body's count there). -/
theorem defect_post {V : Type*} [AddCommGroup V] {St : Type*} (B : List V) (N : St → V → ℝ)
    (q κ : ℝ) (P : (V → ℝ) → (V → V → ℝ) → St → St) (Fd : (V → V → ℝ) → St → V → V → ℝ)
    (L : (V → V → ℝ) → V → V → ℝ) (ψ : V → ℝ)
    (s : St × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ)) (X : V) :
    stDefect B N q κ (jointPost P Fd κ L ψ s) X - stDefect B N q κ s X
      = placeSum B (ownTerm L s.2.2.1) X
        - κ * (placeSum B (Fd s.2.2.1 s.1) X + q * (N (P ψ s.2.2.1 s.1) X - N s.1 X)) := by
  have h1 : placeSum B (stField (jointPost P Fd κ L ψ s)) X
      = placeSum B (fun Y b => stField s Y b + ownTerm L s.2.2.1 Y b - κ * Fd s.2.2.1 s.1 Y b) X :=
    placeSum_congr B _ _ X fun b _ => light_fed_by_body P Fd κ L ψ s X b
  have h2 := placeSum_sub B (fun Y b => stField s Y b + ownTerm L s.2.2.1 Y b)
    (fun Y b => κ * Fd s.2.2.1 s.1 Y b) X
  have h3 := placeSum_add B (stField s) (ownTerm L s.2.2.1) X
  have h4 := placeSum_mul B κ (Fd s.2.2.1 s.1) X
  have e : stDefect B N q κ (jointPost P Fd κ L ψ s) X
      = placeSum B (stField (jointPost P Fd κ L ψ s)) X - κ * (q * N (P ψ s.2.2.1 s.1) X) := rfl
  rw [e, h1, h2, h3, h4]
  unfold stDefect
  ring

/-- THE FEED'S PLACE IDENTITY: at every place, the bond sum of what the body feeds is minus the share
times the change of the body's count there in a posting; for every next time link, every link field
and every state. -/
def FeedIdentity {V : Type*} {St : Type*} (B : List V) (N : St → V → ℝ) (q : ℝ)
    (P : (V → ℝ) → (V → V → ℝ) → St → St) (Fd : (V → V → ℝ) → St → V → V → ℝ) : Prop :=
  ∀ ψ θ σ X, placeSum B (Fd θ σ) X = -(q * (N (P ψ θ σ) X - N σ X))

/-- **THE STEP DOES BOTH JOBS.** If light's own operator has no net source and the body's feed has
the place identity, the closing defect is the same after a posting as before, at every place, for
every state and every next time link. -/
theorem both_jobs {V : Type*} [AddCommGroup V] {St : Type*} (B : List V) (N : St → V → ℝ)
    (q κ : ℝ) (P : (V → ℝ) → (V → V → ℝ) → St → St) (Fd : (V → V → ℝ) → St → V → V → ℝ)
    (L : (V → V → ℝ) → V → V → ℝ) (hL : NoSource B L) (hF : FeedIdentity B N q P Fd)
    (ψ : V → ℝ) (s : St × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ)) (X : V) :
    stDefect B N q κ (jointPost P Fd κ L ψ s) X = stDefect B N q κ s X := by
  have hd := defect_post B N q κ P Fd L ψ s X
  have ho := placeSum_ownTerm B L hL s.2.2.1 X
  have hf := hF ψ s.2.2.1 s.1 X
  linear_combination hd + ho - κ * hf

/-- **EXACTLY WHEN.** For a light with no net source and a coupling that is not zero, the closing
defect is kept by every posting (every state, every next time link, every place) exactly when the
body's feed has the place identity. -/
theorem both_jobs_iff {V : Type*} [AddCommGroup V] {St : Type*} (B : List V) (N : St → V → ℝ)
    (q κ : ℝ) (hκ : κ ≠ 0) (P : (V → ℝ) → (V → V → ℝ) → St → St)
    (Fd : (V → V → ℝ) → St → V → V → ℝ) (L : (V → V → ℝ) → V → V → ℝ) (hL : NoSource B L) :
    (∀ (ψ : V → ℝ) (s : St × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ)) (X : V),
        stDefect B N q κ (jointPost P Fd κ L ψ s) X = stDefect B N q κ s X)
      ↔ FeedIdentity B N q P Fd := by
  constructor
  · intro hkept ψ θ σ X
    have hd : stDefect B N q κ (jointPost P Fd κ L ψ (σ, θ, θ, ψ)) X
        - stDefect B N q κ (σ, θ, θ, ψ) X
        = placeSum B (ownTerm L θ) X
          - κ * (placeSum B (Fd θ σ) X + q * (N (P ψ θ σ) X - N σ X)) :=
      defect_post B N q κ P Fd L ψ (σ, θ, θ, ψ) X
    have ho := placeSum_ownTerm B L hL θ X
    have hk := hkept ψ (σ, θ, θ, ψ) X
    have hmul : κ * (placeSum B (Fd θ σ) X + q * (N (P ψ θ σ) X - N σ X)) = 0 := by
      linear_combination hd + ho - hk
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 hκ
    · linarith
  · intro hF ψ s X
    exact both_jobs B N q κ P Fd L hL hF ψ s X

/-- THE RUN of the joint posting from a start, for a sequence of next time links. -/
def jointRun {V : Type*} [AddCommGroup V] {St : Type*}
    (P : (V → ℝ) → (V → V → ℝ) → St → St) (Fd : (V → V → ℝ) → St → V → V → ℝ) (κ : ℝ)
    (L : (V → V → ℝ) → V → V → ℝ) (φ : ℕ → V → ℝ)
    (s0 : St × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ)) (n : ℕ) :
    St × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ) :=
  Nat.rec (motive := fun _ => St × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ)) s0
    (fun k s => jointPost P Fd κ L (φ k) s) n

/-- **THE CLOSING DEFECT IS THE SAME AT EVERY POSTING OF EVERY RUN**, at every place. -/
theorem run_defect {V : Type*} [AddCommGroup V] {St : Type*} (B : List V) (N : St → V → ℝ)
    (q κ : ℝ) (P : (V → ℝ) → (V → V → ℝ) → St → St) (Fd : (V → V → ℝ) → St → V → V → ℝ)
    (L : (V → V → ℝ) → V → V → ℝ) (hL : NoSource B L) (hF : FeedIdentity B N q P Fd)
    (φ : ℕ → V → ℝ) (s0 : St × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ)) (X : V) (n : ℕ) :
    stDefect B N q κ (jointRun P Fd κ L φ s0 n) X = stDefect B N q κ s0 X := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have e : jointRun P Fd κ L φ s0 (k + 1)
        = jointPost P Fd κ L (φ k) (jointRun P Fd κ L φ s0 k) := rfl
    rw [e, both_jobs B N q κ P Fd L hL hF (φ k) (jointRun P Fd κ L φ s0 k) X, ih]

/-- **THE LINKS CLOSE AT EVERY POSTING EXACTLY WHEN THEY CLOSE AT THE START**; where they fail to
close at the start they fail at every posting. -/
theorem run_closes_iff {V : Type*} [AddCommGroup V] {St : Type*} (B : List V) (N : St → V → ℝ)
    (q κ : ℝ) (P : (V → ℝ) → (V → V → ℝ) → St → St) (Fd : (V → V → ℝ) → St → V → V → ℝ)
    (L : (V → V → ℝ) → V → V → ℝ) (hL : NoSource B L) (hF : FeedIdentity B N q P Fd)
    (φ : ℕ → V → ℝ) (s0 : St × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ)) :
    (∀ n X, stDefect B N q κ (jointRun P Fd κ L φ s0 n) X = 0)
      ↔ ∀ X, stDefect B N q κ s0 X = 0 := by
  constructor
  · intro hall X
    exact hall 0 X
  · intro hStart n X
    rw [run_defect B N q κ P Fd L hL hF φ s0 X n]
    exact hStart X

/-! ## 6. The two-place hop on one link -/

/-- The lower place's value after the hop: `cs a - conj u (sn b)`, `u` the link's turn. -/
def pairLo (cs sn : ℝ) (u a b : ℂ) : ℂ := (cs : ℂ) * a - conj u * ((sn : ℂ) * b)

/-- The upper place's value after the hop: `u (sn a) + cs b`. -/
def pairHi (cs sn : ℝ) (u a b : ℂ) : ℂ := u * ((sn : ℂ) * a) + (cs : ℂ) * b

/-- **THE HOP KEEPS THE COUNT OF ITS TWO PLACES TOGETHER**, when the two numbers' squares add to one
and the link's turn has plain square one. -/
theorem pair_count_kept (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (u a b : ℂ)
    (hu : Complex.normSq u = 1) :
    Complex.normSq (pairLo cs sn u a b) + Complex.normSq (pairHi cs sn u a b)
      = Complex.normSq a + Complex.normSq b := by
  rw [Complex.normSq_apply] at hu
  unfold pairLo pairHi
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linear_combination (a.re * a.re + a.im * a.im + b.re * b.re + b.im * b.im) * hcs
    + sn ^ 2 * (a.re * a.re + a.im * a.im + b.re * b.re + b.im * b.im) * hu

/-- WHAT THE HOP CARRIES along its bond: what the count gains at the upper place. -/
def pairCarry (cs sn : ℝ) (u a b : ℂ) : ℝ :=
  Complex.normSq (pairHi cs sn u a b) - Complex.normSq b

/-- What the count gains at the lower place is minus what the hop carries. -/
theorem pairCarry_lower (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (u a b : ℂ)
    (hu : Complex.normSq u = 1) :
    Complex.normSq (pairLo cs sn u a b) - Complex.normSq a = -pairCarry cs sn u a b := by
  have hk := pair_count_kept cs sn hcs u a b hu
  unfold pairCarry
  linarith

/-! ## 7. A layer of two-place hops along one bond direction -/

/-- A layer's step: a lower place hops with the place one bond ahead, any other place with the place
one bond behind; each hop is turned by its link at the share `q`. -/
def layerStep {V : Type*} [AddCommGroup V] (d : V) (low : V → Prop) (cs sn q : ℝ)
    (θ : V → V → ℝ) (c : V → ℂ) (X : V) : ℂ :=
  @ite ℂ (low X) (Classical.propDecidable (low X))
    (pairLo cs sn (turn q (θ X d)) (c X) (c (X + d)))
    (pairHi cs sn (turn q (θ (X - d) d)) (c (X - d)) (c X))

theorem layerStep_low {V : Type*} [AddCommGroup V] (d : V) (low : V → Prop) (cs sn q : ℝ)
    (θ : V → V → ℝ) (c : V → ℂ) (X : V) (hX : low X) :
    layerStep d low cs sn q θ c X = pairLo cs sn (turn q (θ X d)) (c X) (c (X + d)) :=
  if_pos hX

theorem layerStep_high {V : Type*} [AddCommGroup V] (d : V) (low : V → Prop) (cs sn q : ℝ)
    (θ : V → V → ℝ) (c : V → ℂ) (X : V) (hX : ¬ low X) :
    layerStep d low cs sn q θ c X
      = pairHi cs sn (turn q (θ (X - d) d)) (c (X - d)) (c X) :=
  if_neg hX

/-- A layer's carry, as a field on bonds read outward from a place: at a lower place, on the layer's
bond, what its hop carries; at any other place, on the reverse bond, the opposite of what the hop
with the place behind carries. -/
def layerCarry {V : Type*} [AddCommGroup V] (d : V) (low : V → Prop) (cs sn q : ℝ)
    (θ : V → V → ℝ) (c : V → ℂ) (X β : V) : ℝ :=
  @ite ℝ (low X) (Classical.propDecidable (low X))
    (@ite ℝ (β = d) (Classical.propDecidable (β = d))
      (pairCarry cs sn (turn q (θ X d)) (c X) (c (X + d))) 0)
    (@ite ℝ (β = -d) (Classical.propDecidable (β = -d))
      (-pairCarry cs sn (turn q (θ (X - d) d)) (c (X - d)) (c X)) 0)

/-- **THE PLACE IDENTITY FOR A LAYER**: the bond sum of the carry at a place is minus the change of
the count there. -/
theorem layer_carry_place {V : Type*} [AddCommGroup V] (B : List V) (hB : B.Nodup) (d : V)
    (low : V → Prop) (cs sn : ℝ) (hd : d ∈ B) (hn : -d ∈ B) (hcs : cs ^ 2 + sn ^ 2 = 1) (q : ℝ)
    (θ : V → V → ℝ) (c : V → ℂ) (X : V) :
    placeSum B (layerCarry d low cs sn q θ c) X
      = -(Complex.normSq (layerStep d low cs sn q θ c X) - Complex.normSq (c X)) := by
  by_cases hX : low X
  · have e : placeSum B (layerCarry d low cs sn q θ c) X
        = (B.map fun β => @ite ℝ (β = d) (Classical.propDecidable (β = d))
            (pairCarry cs sn (turn q (θ X d)) (c X) (c (X + d))) 0).sum :=
      congrArg List.sum (List.map_congr_left fun β _ => if_pos hX)
    have hlo := pairCarry_lower cs sn hcs (turn q (θ X d)) (c X) (c (X + d))
      (turn_normSq q (θ X d))
    rw [e, lsum_ite_single B hB d _ hd, layerStep_low d low cs sn q θ c X hX]
    linarith
  · have e : placeSum B (layerCarry d low cs sn q θ c) X
        = (B.map fun β => @ite ℝ (β = -d) (Classical.propDecidable (β = -d))
            (-pairCarry cs sn (turn q (θ (X - d) d)) (c (X - d)) (c X)) 0).sum :=
      congrArg List.sum (List.map_congr_left fun β _ => if_neg hX)
    rw [e, lsum_ite_single B hB (-d) _ hn, layerStep_high d low cs sn q θ c X hX]
    unfold pairCarry
    ring

/-- **FOR A PAIRED LAYER THE CARRY READ FROM THE FAR END OF A BOND IS THE OPPOSITE**: what leaves a
place along a bond arrives at the bond's far end. -/
theorem layerCarry_antisymm {V : Type*} [AddCommGroup V] (d : V) (low : V → Prop) (cs sn : ℝ)
    (hp : ∀ X, low (X + d) ↔ ¬ low X) (q : ℝ) (θ : V → V → ℝ) (c : V → ℂ) (X β : V) :
    layerCarry d low cs sn q θ c (X + β) (-β) = -layerCarry d low cs sn q θ c X β := by
  have hbehind : ∀ Y, ¬ low Y → low (Y - d) := by
    intro Y hY
    have h := hp (Y - d)
    rw [sub_add_cancel] at h
    by_contra h3
    exact hY (h.mpr h3)
  by_cases hX : low X
  · by_cases hβ : β = d
    · have hfar : ¬ low (X + β) := by
        rw [hβ]
        exact fun h => (hp X).mp h hX
      have hneg : -β = -d := by rw [hβ]
      unfold layerCarry
      rw [if_neg hfar, if_pos hX, if_pos hβ, if_pos hneg, hβ, add_sub_cancel_right]
    · have hR : layerCarry d low cs sn q θ c X β = 0 := by
        unfold layerCarry
        rw [if_pos hX, if_neg hβ]
      have hL : layerCarry d low cs sn q θ c (X + β) (-β) = 0 := by
        unfold layerCarry
        by_cases hfar : low (X + β)
        · have hne : ¬ (-β = d) := by
            intro h
            have hβ' : β = -d := by rw [← h, neg_neg]
            rw [hβ', ← sub_eq_add_neg] at hfar
            have h2 := hp (X - d)
            rw [sub_add_cancel] at h2
            exact h2.mp hX hfar
          rw [if_pos hfar, if_neg hne]
        · have hne : ¬ (-β = -d) := fun h => hβ (neg_injective h)
          rw [if_neg hfar, if_neg hne]
      rw [hL, hR, neg_zero]
  · by_cases hβ : β = -d
    · have hfar : low (X + β) := by
        rw [hβ, ← sub_eq_add_neg]
        exact hbehind X hX
      have hneg : -β = d := by rw [hβ, neg_neg]
      unfold layerCarry
      rw [if_pos hfar, if_neg hX, if_pos hβ, if_pos hneg, hβ, ← sub_eq_add_neg, sub_add_cancel,
        neg_neg]
    · have hR : layerCarry d low cs sn q θ c X β = 0 := by
        unfold layerCarry
        rw [if_neg hX, if_neg hβ]
      have hL : layerCarry d low cs sn q θ c (X + β) (-β) = 0 := by
        unfold layerCarry
        by_cases hfar : low (X + β)
        · have hne : ¬ (-β = d) := by
            intro h
            apply hβ
            rw [← h, neg_neg]
          rw [if_pos hfar, if_neg hne]
        · have hne : ¬ (-β = -d) := by
            intro h
            have hβ' : β = d := neg_injective h
            rw [hβ'] at hfar
            exact hfar ((hp X).mpr hX)
          rw [if_neg hfar, if_neg hne]
      rw [hL, hR, neg_zero]

/-! ## 8. The body keeps its count -/

/-- THE BODY'S COUNT at a place: the plain square of its value there. -/
def count {V : Type*} (c : V → ℂ) (X : V) : ℝ := Complex.normSq (c X)

/-- The place a place hops with in a layer. -/
def partner {V : Type*} [AddCommGroup V] (d : V) (low : V → Prop) (X : V) : V :=
  @ite V (low X) (Classical.propDecidable (low X)) (X + d) (X - d)

/-- In a paired layer, hopping partners are each other's partner. -/
theorem partner_involutive {V : Type*} [AddCommGroup V] (d : V) (low : V → Prop)
    (hp : ∀ X, low (X + d) ↔ ¬ low X) : Function.Involutive (partner d low) := by
  intro X
  by_cases hX : low X
  · have h1 : partner d low X = X + d := if_pos hX
    have h2 : ¬ low (X + d) := fun h => (hp X).mp h hX
    have h3 : partner d low (X + d) = X + d - d := if_neg h2
    rw [h1, h3, add_sub_cancel_right]
  · have h1 : partner d low X = X - d := if_neg hX
    have h2 : low (X - d) := by
      have h := hp (X - d)
      rw [sub_add_cancel] at h
      by_contra h3
      exact hX (h.mpr h3)
    have h3 : partner d low (X - d) = X - d + d := if_pos h2
    rw [h1, h3, sub_add_cancel]

/-- **A PAIRED LAYER KEEPS THE COUNT OF EACH PAIR OF PARTNERS TOGETHER.** -/
theorem layerStep_pair_count {V : Type*} [AddCommGroup V] (d : V) (low : V → Prop) (cs sn : ℝ)
    (hp : ∀ X, low (X + d) ↔ ¬ low X) (hcs : cs ^ 2 + sn ^ 2 = 1) (q : ℝ) (θ : V → V → ℝ)
    (c : V → ℂ) (X : V) :
    Complex.normSq (layerStep d low cs sn q θ c X)
        + Complex.normSq (layerStep d low cs sn q θ c (partner d low X))
      = Complex.normSq (c X) + Complex.normSq (c (partner d low X)) := by
  by_cases hX : low X
  · have hpX : partner d low X = X + d := if_pos hX
    have hfar : ¬ low (X + d) := fun h => (hp X).mp h hX
    rw [hpX, layerStep_low d low cs sn q θ c X hX, layerStep_high d low cs sn q θ c (X + d) hfar,
      add_sub_cancel_right]
    exact pair_count_kept cs sn hcs (turn q (θ X d)) (c X) (c (X + d)) (turn_normSq q (θ X d))
  · have hpX : partner d low X = X - d := if_neg hX
    have hnear : low (X - d) := by
      have h := hp (X - d)
      rw [sub_add_cancel] at h
      by_contra h3
      exact hX (h.mpr h3)
    have hk := pair_count_kept cs sn hcs (turn q (θ (X - d) d)) (c (X - d)) (c (X - d + d))
      (turn_normSq q (θ (X - d) d))
    rw [hpX, layerStep_high d low cs sn q θ c X hX, layerStep_low d low cs sn q θ c (X - d) hnear]
    rw [sub_add_cancel] at hk ⊢
    linarith

/-- A layer's step is zero at a place where the state is zero at the place and at its partner. -/
theorem layerStep_eq_zero {V : Type*} [AddCommGroup V] (d : V) (low : V → Prop) (cs sn q : ℝ)
    (θ : V → V → ℝ) (c : V → ℂ) (X : V) (h1 : c X = 0) (h2 : c (partner d low X) = 0) :
    layerStep d low cs sn q θ c X = 0 := by
  by_cases hX : low X
  · have hpX : partner d low X = X + d := if_pos hX
    rw [hpX] at h2
    rw [layerStep_low d low cs sn q θ c X hX, h1, h2]
    unfold pairLo
    simp
  · have hpX : partner d low X = X - d := if_neg hX
    rw [hpX] at h2
    rw [layerStep_high d low cs sn q θ c X hX, h1, h2]
    unfold pairHi
    simp

/-- A paired layer keeps a state's support finite. -/
theorem layerStep_support {V : Type*} [AddCommGroup V] (d : V) (low : V → Prop) (cs sn : ℝ)
    (hp : ∀ X, low (X + d) ↔ ¬ low X) (q : ℝ) (θ : V → V → ℝ) (c : V → ℂ)
    (hc : (Function.support c).Finite) :
    (Function.support (layerStep d low cs sn q θ c)).Finite := by
  have hinv := partner_involutive d low hp
  have hpre : (partner d low ⁻¹' Function.support c).Finite :=
    hc.preimage hinv.injective.injOn
  refine (hc.union hpre).subset fun X hX => ?_
  by_contra hnot
  apply hX
  have h1 : c X = 0 := by
    by_contra h
    exact hnot (Or.inl h)
  have h2 : c (partner d low X) = 0 := by
    by_contra h
    exact hnot (Or.inr h)
  exact layerStep_eq_zero d low cs sn q θ c X h1 h2

/-- The plain squares of a state of finite support have finite support. -/
theorem support_normSq {V : Type*} (c : V → ℂ) (hc : (Function.support c).Finite) :
    (Function.support fun X => Complex.normSq (c X)).Finite := by
  refine hc.subset fun X hX => ?_
  intro hzero
  apply hX
  show Complex.normSq (c X) = 0
  rw [hzero, map_zero]

/-- If two real functions of finite support have the same sum over each pair of partners of an
involution, they have the same sum over everything. -/
theorem finsum_pair_kept {α : Type*} (σ : α → α) (hσ : Function.Involutive σ) (N M : α → ℝ)
    (hpair : ∀ x, N x + N (σ x) = M x + M (σ x)) (hN : (Function.support N).Finite)
    (hM : (Function.support M).Finite) : ∑ᶠ x, N x = ∑ᶠ x, M x := by
  have hNσ : (Function.support fun x => N (σ x)).Finite := hN.preimage hσ.injective.injOn
  have hMσ : (Function.support fun x => M (σ x)).Finite := hM.preimage hσ.injective.injOn
  have e1 : ∑ᶠ x, N (σ x) = ∑ᶠ x, N x := finsum_comp_equiv (Function.Involutive.toPerm σ hσ)
  have e2 : ∑ᶠ x, M (σ x) = ∑ᶠ x, M x := finsum_comp_equiv (Function.Involutive.toPerm σ hσ)
  have a1 : ∑ᶠ x, (N x + N (σ x)) = ∑ᶠ x, N x + ∑ᶠ x, N (σ x) := finsum_add_distrib hN hNσ
  have a2 : ∑ᶠ x, (M x + M (σ x)) = ∑ᶠ x, M x + ∑ᶠ x, M (σ x) := finsum_add_distrib hM hMσ
  have a3 : ∑ᶠ x, (N x + N (σ x)) = ∑ᶠ x, (M x + M (σ x)) := finsum_congr hpair
  linarith

/-- **A PAIRED LAYER KEEPS THE WHOLE COUNT** of a state of finite support. -/
theorem layer_count_kept {V : Type*} [AddCommGroup V] (d : V) (low : V → Prop) (cs sn : ℝ)
    (hp : ∀ X, low (X + d) ↔ ¬ low X) (hcs : cs ^ 2 + sn ^ 2 = 1) (q : ℝ) (θ : V → V → ℝ)
    (c : V → ℂ) (hc : (Function.support c).Finite) :
    ∑ᶠ X, Complex.normSq (layerStep d low cs sn q θ c X) = ∑ᶠ X, Complex.normSq (c X) :=
  finsum_pair_kept (partner d low) (partner_involutive d low hp)
    (fun X => Complex.normSq (layerStep d low cs sn q θ c X)) (fun X => Complex.normSq (c X))
    (fun X => layerStep_pair_count d low cs sn hp hcs q θ c X)
    (support_normSq (layerStep d low cs sn q θ c) (layerStep_support d low cs sn hp q θ c hc))
    (support_normSq c hc)

/-! ## 9. Ordered lists of layers: the body's step, its carry and its feed -/

/-- A LAYER of two-place hops: a bond direction, the set of lower places, and the hop's two numbers
`cs`, `sn`. -/
abbrev Layer (V : Type*) : Type _ := V × (V → Prop) × ℝ × ℝ

/-- THE BODY'S STEP: an ordered list of layers, the first layer acting first; every layer reads the
same link slice. -/
def layersStep {V : Type*} [AddCommGroup V] (q : ℝ) (θ : V → V → ℝ) (ls : List (Layer V)) :
    (V → ℂ) → V → ℂ :=
  List.rec (motive := fun _ => (V → ℂ) → V → ℂ) (fun c => c)
    (fun l _ rest c => rest (layerStep l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c)) ls

/-- THE CARRY of an ordered list of layers: the sum of each layer's own carry at the state that
layer acts on. -/
def layersCarry {V : Type*} [AddCommGroup V] (q : ℝ) (θ : V → V → ℝ) (ls : List (Layer V)) :
    (V → ℂ) → V → V → ℝ :=
  List.rec (motive := fun _ => (V → ℂ) → V → V → ℝ) (fun _ _ _ => 0)
    (fun l _ rest c X β => layerCarry l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c X β
      + rest (layerStep l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c) X β) ls

/-- WHAT THE BODY FEEDS on a bond: the share times the count its step carries along the bond. -/
def layersFeed {V : Type*} [AddCommGroup V] (q : ℝ) (θ : V → V → ℝ) (ls : List (Layer V))
    (c : V → ℂ) (X β : V) : ℝ :=
  q * layersCarry q θ ls c X β

/-- THE BODY'S POSTING: its step on the present links, then turned at each place by the next time
link at the share. -/
def layersPost {V : Type*} [AddCommGroup V] (q : ℝ) (ls : List (Layer V)) (ψ : V → ℝ)
    (θ : V → V → ℝ) (c : V → ℂ) (X : V) : ℂ :=
  conj (turn q (ψ X)) * layersStep q θ ls c X

/-- The layers LIE ON the bond list: each direction and its reverse are bonds, and each hop's two
numbers have squares adding to one. -/
def LayersOn {V : Type*} [AddCommGroup V] (B : List V) (ls : List (Layer V)) : Prop :=
  ∀ l ∈ ls, l.1 ∈ B ∧ -l.1 ∈ B ∧ l.2.2.1 ^ 2 + l.2.2.2 ^ 2 = 1

/-- The layers are PAIRED: in each layer the place one bond ahead of a place is lower exactly when
that place is not, so the places fall into pairs of hopping partners. -/
def LayersPaired {V : Type*} [AddCommGroup V] (ls : List (Layer V)) : Prop :=
  ∀ l ∈ ls, ∀ X, l.2.1 (X + l.1) ↔ ¬ l.2.1 X

theorem layersStep_cons {V : Type*} [AddCommGroup V] (q : ℝ) (θ : V → V → ℝ) (l : Layer V)
    (ls : List (Layer V)) (c : V → ℂ) :
    layersStep q θ (l :: ls) c
      = layersStep q θ ls (layerStep l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c) := rfl

/-- **THE PLACE IDENTITY FOR THE BODY'S STEP**: the bond sum of the carry at a place is minus the
change of the count there. -/
theorem layers_carry_place {V : Type*} [AddCommGroup V] (B : List V) (hB : B.Nodup) (q : ℝ)
    (θ : V → V → ℝ) (X : V) (ls : List (Layer V)) (hOn : LayersOn B ls) (c : V → ℂ) :
    placeSum B (layersCarry q θ ls c) X
      = -(Complex.normSq (layersStep q θ ls c X) - Complex.normSq (c X)) := by
  induction ls generalizing c with
  | nil =>
    have e : placeSum B (layersCarry q θ [] c) X = placeSum B (fun _ _ => 0) X := rfl
    have e2 : layersStep q θ [] c X = c X := rfl
    rw [e, placeSum_zero, e2]
    ring
  | cons l ls ih =>
    have hl := hOn l (List.mem_cons.mpr (Or.inl rfl))
    have hrest : LayersOn B ls := fun m hm => hOn m (List.mem_cons.mpr (Or.inr hm))
    have e : placeSum B (layersCarry q θ (l :: ls) c) X
        = placeSum B (layerCarry l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c) X
          + placeSum B (layersCarry q θ ls (layerStep l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c)) X :=
      placeSum_add B (layerCarry l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c)
        (layersCarry q θ ls (layerStep l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c)) X
    rw [e, layer_carry_place B hB l.1 l.2.1 l.2.2.1 l.2.2.2 hl.1 hl.2.1 hl.2.2 q θ c X,
      ih hrest (layerStep l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c), layersStep_cons]
    ring

/-- **THE CARRY OF PAIRED LAYERS IS A BOND CURRENT**: read from the far end of a bond it is the
opposite. -/
theorem layersCarry_antisymm {V : Type*} [AddCommGroup V] (q : ℝ) (θ : V → V → ℝ)
    (ls : List (Layer V)) (hPair : LayersPaired ls) (c : V → ℂ) (X β : V) :
    layersCarry q θ ls c (X + β) (-β) = -layersCarry q θ ls c X β := by
  induction ls generalizing c with
  | nil =>
    have e1 : layersCarry q θ [] c (X + β) (-β) = 0 := rfl
    have e2 : layersCarry q θ [] c X β = 0 := rfl
    rw [e1, e2, neg_zero]
  | cons l ls ih =>
    have hl := hPair l (List.mem_cons.mpr (Or.inl rfl))
    have hrest : LayersPaired ls := fun m hm => hPair m (List.mem_cons.mpr (Or.inr hm))
    have e1 : layersCarry q θ (l :: ls) c (X + β) (-β)
        = layerCarry l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c (X + β) (-β)
          + layersCarry q θ ls (layerStep l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c) (X + β) (-β) := rfl
    have e2 : layersCarry q θ (l :: ls) c X β
        = layerCarry l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c X β
          + layersCarry q θ ls (layerStep l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c) X β := rfl
    rw [e1, e2, layerCarry_antisymm l.1 l.2.1 l.2.2.1 l.2.2.2 hl q θ c X β,
      ih hrest (layerStep l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c)]
    ring

/-- Paired layers keep a state's support finite. -/
theorem layers_support {V : Type*} [AddCommGroup V] (q : ℝ) (θ : V → V → ℝ)
    (ls : List (Layer V)) (hPair : LayersPaired ls) (c : V → ℂ)
    (hc : (Function.support c).Finite) : (Function.support (layersStep q θ ls c)).Finite := by
  induction ls generalizing c with
  | nil => exact hc
  | cons l ls ih =>
    have hl := hPair l (List.mem_cons.mpr (Or.inl rfl))
    have hrest : LayersPaired ls := fun m hm => hPair m (List.mem_cons.mpr (Or.inr hm))
    exact ih hrest (layerStep l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c)
      (layerStep_support l.1 l.2.1 l.2.2.1 l.2.2.2 hl q θ c hc)

/-- **THE BODY'S STEP KEEPS THE WHOLE COUNT** of a state of finite support: any ordered list of
paired layers whose hop numbers have squares adding to one. -/
theorem layers_count_kept {V : Type*} [AddCommGroup V] (q : ℝ) (θ : V → V → ℝ)
    (ls : List (Layer V)) (hSq : ∀ l ∈ ls, l.2.2.1 ^ 2 + l.2.2.2 ^ 2 = 1)
    (hPair : LayersPaired ls) (c : V → ℂ) (hc : (Function.support c).Finite) :
    ∑ᶠ X, Complex.normSq (layersStep q θ ls c X) = ∑ᶠ X, Complex.normSq (c X) := by
  induction ls generalizing c with
  | nil => rfl
  | cons l ls ih =>
    have hl := hPair l (List.mem_cons.mpr (Or.inl rfl))
    have hsq := hSq l (List.mem_cons.mpr (Or.inl rfl))
    have hrestP : LayersPaired ls := fun m hm => hPair m (List.mem_cons.mpr (Or.inr hm))
    have hrestS : ∀ m ∈ ls, m.2.2.1 ^ 2 + m.2.2.2 ^ 2 = 1 :=
      fun m hm => hSq m (List.mem_cons.mpr (Or.inr hm))
    have h1 := ih hrestS hrestP (layerStep l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c)
      (layerStep_support l.1 l.2.1 l.2.2.1 l.2.2.2 hl q θ c hc)
    have h2 := layer_count_kept l.1 l.2.1 l.2.2.1 l.2.2.2 hl hsq q θ c hc
    have e : (∑ᶠ X, Complex.normSq (layersStep q θ (l :: ls) c X))
        = ∑ᶠ X, Complex.normSq (layersStep q θ ls
            (layerStep l.1 l.2.1 l.2.2.1 l.2.2.2 q θ c) X) := rfl
    rw [e, h1, h2]

/-- The turn by the time link does not change the count at a place. -/
theorem layersPost_count {V : Type*} [AddCommGroup V] (q : ℝ) (ls : List (Layer V)) (ψ : V → ℝ)
    (θ : V → V → ℝ) (c : V → ℂ) (X : V) :
    count (layersPost q ls ψ θ c) X = Complex.normSq (layersStep q θ ls c X) := by
  have e : count (layersPost q ls ψ θ c) X
      = Complex.normSq (conj (turn q (ψ X)) * layersStep q θ ls c X) := rfl
  rw [e, Complex.normSq_mul, Complex.normSq_conj, turn_normSq, one_mul]

/-- **THE BODY'S POSTING KEEPS THE WHOLE COUNT** of a state of finite support, and keeps its support
finite. -/
theorem layersPost_count_kept {V : Type*} [AddCommGroup V] (q : ℝ) (ls : List (Layer V))
    (hSq : ∀ l ∈ ls, l.2.2.1 ^ 2 + l.2.2.2 ^ 2 = 1) (hPair : LayersPaired ls) (ψ : V → ℝ)
    (θ : V → V → ℝ) (c : V → ℂ) (hc : (Function.support c).Finite) :
    (Function.support (layersPost q ls ψ θ c)).Finite
      ∧ ∑ᶠ X, count (layersPost q ls ψ θ c) X = ∑ᶠ X, count c X := by
  constructor
  · refine (layers_support q θ ls hPair c hc).subset fun X hX => ?_
    intro hzero
    apply hX
    show conj (turn q (ψ X)) * layersStep q θ ls c X = 0
    rw [hzero, mul_zero]
  · have e1 : (∑ᶠ X, count (layersPost q ls ψ θ c) X)
        = ∑ᶠ X, Complex.normSq (layersStep q θ ls c X) :=
      finsum_congr fun X => layersPost_count q ls ψ θ c X
    have e2 : (∑ᶠ X, count c X) = ∑ᶠ X, Complex.normSq (c X) := rfl
    rw [e1, e2]
    exact layers_count_kept q θ ls hSq hPair c hc

/-- **THE BODY'S FEED HAS THE PLACE IDENTITY**, for every ordered list of layers on a bond list
without repeats. -/
theorem layers_feed_identity {V : Type*} [AddCommGroup V] (B : List V) (hB : B.Nodup) (q : ℝ)
    (ls : List (Layer V)) (hOn : LayersOn B ls) :
    FeedIdentity B count q (layersPost q ls) (fun θ c => layersFeed q θ ls c) := by
  intro ψ θ c X
  have h1 : placeSum B (layersFeed q θ ls c) X = q * placeSum B (layersCarry q θ ls c) X :=
    placeSum_mul B q (layersCarry q θ ls c) X
  have h2 := layers_carry_place B hB q θ X ls hOn c
  have h3 := layersPost_count q ls ψ θ c X
  have h4 : count c X = Complex.normSq (c X) := rfl
  show placeSum B (layersFeed q θ ls c) X
    = -(q * (count (layersPost q ls ψ θ c) X - count c X))
  rw [h1, h2, h3, h4]
  ring

/-! ## 10. The summary theorem -/

/-- **F-0239.** On any bond list `B` without repeats that holds each bond's reverse, take the body's
step to be any ordered list `ls` of paired layers on `B`, any share `q`, any coupling `κ`, and
light's triangle loop law with equal triangle weights at any weight `cL` and any force `f` as
light's own operator. Then for the joint posting `jointPost` of the body and light:

1. THE BODY KEEPS ITS COUNT: a state of finite support has finite support after the posting, and the
   whole count is the same;
2. what the body feeds is a bond current (read from the far end of a bond it is the opposite) whose
   bond sum at a place is minus the share times the change of the count there;
3. LIGHT'S LINKS ARE FED BY THE BODY: on every bond, light's field after the posting is the field
   before, plus light's own term, less the coupling times the body's feed on that bond;
4. THE LINKS' CLOSING IS KEPT: the closing defect is the same after the posting as before, at every
   place, for every state and every next time link; and along every run the links close at every
   posting exactly when they close at the start. -/
theorem F0239 {V : Type*} [AddCommGroup V] (B : List V) (hB : B.Nodup) (hneg : ∀ x ∈ B, -x ∈ B)
    (ls : List (Layer V)) (hOn : LayersOn B ls) (hPair : LayersPaired ls) (q κ cL : ℝ)
    (f : ℝ → ℝ) :
    (∀ (ψ : V → ℝ) (θ : V → V → ℝ) (c : V → ℂ), (Function.support c).Finite →
        (Function.support (layersPost q ls ψ θ c)).Finite
        ∧ ∑ᶠ X, count (layersPost q ls ψ θ c) X = ∑ᶠ X, count c X)
    ∧ (∀ (θ : V → V → ℝ) (c : V → ℂ) (X b : V),
        layersFeed q θ ls c (X + b) (-b) = -layersFeed q θ ls c X b)
    ∧ (∀ (ψ : V → ℝ) (θ : V → V → ℝ) (c : V → ℂ) (X : V),
        placeSum B (layersFeed q θ ls c) X
          = -(q * (count (layersPost q ls ψ θ c) X - count c X)))
    ∧ (∀ (ψ : V → ℝ) (s : (V → ℂ) × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ)) (X b : V),
        stField (jointPost (layersPost q ls) (fun θ c => layersFeed q θ ls c) κ
            (triLoop B (triW B) cL f) ψ s) X b
          = stField s X b + ownTerm (triLoop B (triW B) cL f) s.2.2.1 X b
            - κ * layersFeed q s.2.2.1 ls s.1 X b)
    ∧ (∀ (ψ : V → ℝ) (s : (V → ℂ) × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ)) (X : V),
        stDefect B count q κ (jointPost (layersPost q ls) (fun θ c => layersFeed q θ ls c) κ
            (triLoop B (triW B) cL f) ψ s) X
          = stDefect B count q κ s X)
    ∧ (∀ (φ : ℕ → V → ℝ) (s0 : (V → ℂ) × (V → V → ℝ) × (V → V → ℝ) × (V → ℝ)),
        (∀ n X, stDefect B count q κ (jointRun (layersPost q ls)
            (fun θ c => layersFeed q θ ls c) κ (triLoop B (triW B) cL f) φ s0 n) X = 0)
          ↔ ∀ X, stDefect B count q κ s0 X = 0) :=
  ⟨fun ψ θ c hc =>
      layersPost_count_kept q ls (fun l hl => (hOn l hl).2.2) hPair ψ θ c hc,
    fun θ c X b => by
      have ha := layersCarry_antisymm q θ ls hPair c X b
      unfold layersFeed
      rw [ha]
      ring,
    fun ψ θ c X => layers_feed_identity B hB q ls hOn ψ θ c X,
    fun ψ s X b =>
      light_fed_by_body (layersPost q ls) (fun θ c => layersFeed q θ ls c) κ
        (triLoop B (triW B) cL f) ψ s X b,
    fun ψ s X =>
      both_jobs B count q κ (layersPost q ls) (fun θ c => layersFeed q θ ls c)
        (triLoop B (triW B) cL f)
        (triLoop_noSource B (triW B) (fun b _ c _ => triW_symm B hneg b c) cL f)
        (layers_feed_identity B hB q ls hOn) ψ s X,
    fun φ s0 =>
      run_closes_iff B count q κ (layersPost q ls) (fun θ c => layersFeed q θ ls c)
        (triLoop B (triW B) cL f)
        (triLoop_noSource B (triW B) (fun b _ c _ => triW_symm B hneg b c) cL f)
        (layers_feed_identity B hB q ls hOn) φ s0⟩

/-! ## 11. The 24 bonds -/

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

/-- The 24 bonds have no repeats. -/
theorem bonds24_nodup : bonds24.Nodup := List.Nodup.map toH_injective bondsZ_nodup

/-- The 24 bonds hold each bond's reverse. -/
theorem bonds24_neg : ∀ x ∈ bonds24, -x ∈ bonds24 := by
  intro x hx
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hx
  rw [← hpx, ← toH_neg]
  exact List.mem_map.mpr ⟨-p, bondsZ_neg p hp, rfl⟩

/-- **F-0239 ON THE 24 BONDS.** For every ordered list of paired layers on the 24 bonds, every
share, coupling, weight and force: the joint posting keeps the body's count, feeds light's links by
the body, and keeps the links' closing. -/
theorem F0239_bonds24 (ls : List (Layer ℍ[ℝ])) (hOn : LayersOn bonds24 ls)
    (hPair : LayersPaired ls) (q κ cL : ℝ) (f : ℝ → ℝ) :
    (∀ (ψ : ℍ[ℝ] → ℝ) (θ : ℍ[ℝ] → ℍ[ℝ] → ℝ) (c : ℍ[ℝ] → ℂ), (Function.support c).Finite →
        (Function.support (layersPost q ls ψ θ c)).Finite
        ∧ ∑ᶠ X, count (layersPost q ls ψ θ c) X = ∑ᶠ X, count c X)
    ∧ (∀ (θ : ℍ[ℝ] → ℍ[ℝ] → ℝ) (c : ℍ[ℝ] → ℂ) (X b : ℍ[ℝ]),
        layersFeed q θ ls c (X + b) (-b) = -layersFeed q θ ls c X b)
    ∧ (∀ (ψ : ℍ[ℝ] → ℝ) (θ : ℍ[ℝ] → ℍ[ℝ] → ℝ) (c : ℍ[ℝ] → ℂ) (X : ℍ[ℝ]),
        placeSum bonds24 (layersFeed q θ ls c) X
          = -(q * (count (layersPost q ls ψ θ c) X - count c X)))
    ∧ (∀ (ψ : ℍ[ℝ] → ℝ)
        (s : (ℍ[ℝ] → ℂ) × (ℍ[ℝ] → ℍ[ℝ] → ℝ) × (ℍ[ℝ] → ℍ[ℝ] → ℝ) × (ℍ[ℝ] → ℝ)) (X b : ℍ[ℝ]),
        stField (jointPost (layersPost q ls) (fun θ c => layersFeed q θ ls c) κ
            (triLoop bonds24 (triW bonds24) cL f) ψ s) X b
          = stField s X b + ownTerm (triLoop bonds24 (triW bonds24) cL f) s.2.2.1 X b
            - κ * layersFeed q s.2.2.1 ls s.1 X b)
    ∧ (∀ (ψ : ℍ[ℝ] → ℝ)
        (s : (ℍ[ℝ] → ℂ) × (ℍ[ℝ] → ℍ[ℝ] → ℝ) × (ℍ[ℝ] → ℍ[ℝ] → ℝ) × (ℍ[ℝ] → ℝ)) (X : ℍ[ℝ]),
        stDefect bonds24 count q κ (jointPost (layersPost q ls)
            (fun θ c => layersFeed q θ ls c) κ (triLoop bonds24 (triW bonds24) cL f) ψ s) X
          = stDefect bonds24 count q κ s X)
    ∧ (∀ (φ : ℕ → ℍ[ℝ] → ℝ)
        (s0 : (ℍ[ℝ] → ℂ) × (ℍ[ℝ] → ℍ[ℝ] → ℝ) × (ℍ[ℝ] → ℍ[ℝ] → ℝ) × (ℍ[ℝ] → ℝ)),
        (∀ n X, stDefect bonds24 count q κ (jointRun (layersPost q ls)
            (fun θ c => layersFeed q θ ls c) κ (triLoop bonds24 (triW bonds24) cL f) φ s0 n) X
              = 0)
          ↔ ∀ X, stDefect bonds24 count q κ s0 X = 0) :=
  F0239 bonds24 bonds24_nodup bonds24_neg ls hOn hPair q κ cL f

/-! ## 12. The result is not empty: a built layer and a built start on the 24 bonds -/

/-- The bond `j`. -/
def jDir : ℍ[ℝ] := toH (0, 0, 2, 0)

/-- The lower places of the built layer: those whose j-coordinate has an even whole part. -/
def jLow (X : ℍ[ℝ]) : Prop := Even ⌊X.imJ⌋

/-- The built layer: a full swap along the bond `j`. -/
def jLayer : Layer ℍ[ℝ] := (jDir, jLow, 0, 1)

theorem jDir_imJ : jDir.imJ = 1 := by
  show ((2 : ℤ) : ℝ) / 2 = 1
  norm_num

theorem jDir_mem : jDir ∈ bonds24 :=
  List.mem_map.mpr ⟨(0, 0, 2, 0), by decide +kernel, rfl⟩

/-- The built layer lies on the 24 bonds. -/
theorem jLayer_on : LayersOn bonds24 [jLayer] := by
  intro l hl
  rw [List.mem_singleton] at hl
  rw [hl]
  refine ⟨jDir_mem, bonds24_neg jDir jDir_mem, ?_⟩
  show (0 : ℝ) ^ 2 + 1 ^ 2 = 1
  norm_num

/-- The built layer is paired. -/
theorem jLayer_paired : LayersPaired [jLayer] := by
  intro l hl X
  rw [List.mem_singleton] at hl
  rw [hl]
  show Even ⌊(X + jDir).imJ⌋ ↔ ¬ Even ⌊X.imJ⌋
  rw [Quaternion.imJ_add, jDir_imJ, Int.floor_add_one, Int.even_add_one]

/-- A built state (not a body): the value one at the place 0, zero elsewhere. -/
def oneSeed (X : ℍ[ℝ]) : ℂ := @ite ℂ (X = 0) (Classical.propDecidable (X = 0)) 1 0

/-- **THE COUNT MOVES**: under the built layer the count at the place 0 goes from one to zero, at
every share and on every link field. -/
theorem jLayer_moves_count (q : ℝ) (θ : ℍ[ℝ] → ℍ[ℝ] → ℝ) :
    count (layersStep q θ [jLayer] oneSeed) 0 = 0 ∧ count oneSeed 0 = 1 := by
  have hlow : jLow 0 := by
    show Even ⌊(0 : ℍ[ℝ]).imJ⌋
    rw [Quaternion.imJ_zero, Int.floor_zero]
    exact ⟨0, (add_zero 0).symm⟩
  have hne : (0 : ℍ[ℝ]) + jDir ≠ 0 := by
    intro e
    have h : ((0 : ℍ[ℝ]) + jDir).imJ = (0 : ℍ[ℝ]).imJ := by rw [e]
    rw [Quaternion.imJ_add, Quaternion.imJ_zero, zero_add, jDir_imJ] at h
    exact one_ne_zero h
  constructor
  · have e : count (layersStep q θ [jLayer] oneSeed) 0
        = Complex.normSq (layerStep jDir jLow 0 1 q θ oneSeed 0) := rfl
    have e1 : oneSeed (0 + jDir) = 0 := if_neg hne
    rw [e, layerStep_low jDir jLow 0 1 q θ oneSeed 0 hlow, e1]
    unfold pairLo
    simp
  · have e : count oneSeed 0
        = Complex.normSq (@ite ℂ ((0 : ℍ[ℝ]) = 0) (Classical.propDecidable ((0 : ℍ[ℝ]) = 0)) 1 0) :=
      rfl
    rw [e, if_pos rfl, Complex.normSq_one]

/-- The previous links of the built start: the whole bond sum the closing asks, on the bond `j`. -/
def seedLinks (q κ : ℝ) (Y β : ℍ[ℝ]) : ℝ :=
  @ite ℝ (β = jDir) (Classical.propDecidable (β = jDir)) (κ * (q * count oneSeed Y)) 0

/-- The built start: the built state, the previous links above, present links of zero angle and a
previous time link of zero angle. -/
def seedStart (q κ : ℝ) :
    (ℍ[ℝ] → ℂ) × (ℍ[ℝ] → ℍ[ℝ] → ℝ) × (ℍ[ℝ] → ℍ[ℝ] → ℝ) × (ℍ[ℝ] → ℝ) :=
  (oneSeed, seedLinks q κ, fun _ _ => 0, fun _ => 0)

/-- The built start's links close at every place. -/
theorem seedStart_closes (q κ : ℝ) (X : ℍ[ℝ]) :
    stDefect bonds24 count q κ (seedStart q κ) X = 0 := by
  have e : placeSum bonds24 (stField (seedStart q κ)) X
      = (bonds24.map fun β => @ite ℝ (β = jDir) (Classical.propDecidable (β = jDir))
          (κ * (q * count oneSeed X)) 0).sum := by
    refine congrArg List.sum (List.map_congr_left fun β _ => ?_)
    have e' : stField (seedStart q κ) X β = seedLinks q κ X β - 0 + ((0 : ℝ) - 0) := rfl
    rw [e']
    unfold seedLinks
    ring
  have e2 : stDefect bonds24 count q κ (seedStart q κ) X
      = placeSum bonds24 (stField (seedStart q κ)) X - κ * (q * count oneSeed X) := rfl
  rw [e2, e, lsum_ite_single bonds24 bonds24_nodup jDir _ jDir_mem, sub_self]

/-- **THE RESULT IS NOT EMPTY.** On the 24 bonds, for every share, coupling, weight and force of
light's triangle loop law: there are a list of paired layers on the 24 bonds and a start such that
along every run of the joint posting the links close at every posting and place, while the count at
the place 0 is one at the start and zero after the first posting, whatever the next time link. -/
theorem both_jobs_with_moving_count (q κ cL : ℝ) (f : ℝ → ℝ) :
    ∃ (ls : List (Layer ℍ[ℝ]))
      (s0 : (ℍ[ℝ] → ℂ) × (ℍ[ℝ] → ℍ[ℝ] → ℝ) × (ℍ[ℝ] → ℍ[ℝ] → ℝ) × (ℍ[ℝ] → ℝ)),
      LayersOn bonds24 ls ∧ LayersPaired ls
      ∧ (∀ (φ : ℕ → ℍ[ℝ] → ℝ) (n : ℕ) (X : ℍ[ℝ]),
          stDefect bonds24 count q κ (jointRun (layersPost q ls)
            (fun θ c => layersFeed q θ ls c) κ (triLoop bonds24 (triW bonds24) cL f) φ s0 n) X
              = 0)
      ∧ count s0.1 0 = 1
      ∧ (∀ ψ : ℍ[ℝ] → ℝ,
          count (jointPost (layersPost q ls) (fun θ c => layersFeed q θ ls c) κ
            (triLoop bonds24 (triW bonds24) cL f) ψ s0).1 0 = 0) :=
  ⟨[jLayer], seedStart q κ, jLayer_on, jLayer_paired,
    fun φ n X =>
      ((F0239_bonds24 [jLayer] jLayer_on jLayer_paired q κ cL f).2.2.2.2.2 φ
        (seedStart q κ)).mpr (seedStart_closes q κ) n X,
    (jLayer_moves_count q (fun _ _ => 0)).2,
    fun ψ => by
      have e : count (jointPost (layersPost q [jLayer])
            (fun θ c => layersFeed q θ [jLayer] c) κ (triLoop bonds24 (triW bonds24) cL f) ψ
            (seedStart q κ)).1 0
          = count (layersPost q [jLayer] ψ (fun _ _ => 0) oneSeed) 0 := rfl
      rw [e, layersPost_count]
      exact (jLayer_moves_count q (fun _ _ => 0)).1⟩

end

end W49_F0239

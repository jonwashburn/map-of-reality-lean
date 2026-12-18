import Mathlib

/-!
# T-0004. The Clausius statement of the second law

Catalog statement: "Derive the Clausius statement that heat does not flow by itself from a colder
body to a hotter one."

## The objects

* A body is a system with finitely many states `x` and an energy `E x` for each. Nothing else is
  asked of it: any number of states, any energies.
* A body at temperature `T` is a body whose states carry the Gibbs probabilities, `exp (-E x / T)`
  over the sum of these (`gibbs`, written with the coldness `β = 1 / T`, Boltzmann's constant
  one). This is what it is for a body to have a temperature; `gibbs_stationary` shows that it is
  a state of rest of the body by itself.
* The two bodies start independent, each at its own temperature.
* "By itself" is a step `K` of the pair with four properties (`Unaided`): chances that are not
  negative; chances that add up to one from every joint state; chances that add up to one into
  every joint state (the step favours no state); and no step that can happen changes the total
  energy of the two bodies (no work is done on the pair and no heat goes anywhere else). Every
  one-to-one rule on the joint states that keeps the energy is such a step (`unaided_of_perm`),
  so is every rule as likely backwards as forwards (`unaided_of_symmetric`), every mixture of
  such steps (`unaided_mix`) and every succession of them (`unaided_mul`, `unaided_pow`).
* The heat taken up by a body in a step is its gain in energy; `meanHeat` is the mean of it.

## What is proved

1. `clausius`, `clausius_statement`, `clausius_statement_hot`. For any two bodies and any step
   taken unaided, the mean heat taken up by the colder body is not negative, and the mean gain
   of the hotter body is not positive: in the mean, heat does not pass by itself from the colder
   body to the hotter one. The proof is the inequality `exp (-x) ≥ 1 - x`, summed over the
   possible steps.
2. `clausius_every_tick`, `colder_never_below_start`, `hotter_never_above_start`. The same after
   any number of ticks of a run: the mean energy of the colder body is never below its start,
   that of the hotter never above.
3. `clausius_strict`. If the temperatures differ and some step that can happen changes the
   energy of the first body, heat does pass in the mean, strictly, and to the colder body.
4. `meanHeat_eq_zero_of_same_coldness`. At equal temperatures no heat passes in the mean.
5. `exchange_fluctuation`. For a step as likely backwards as forwards, a single step that carries
   the heat `Q` to the first body is `exp ((β₁ - β₂) * Q)` times as likely as its reverse. A
   single step can go the wrong way; this is by how much it is the rarer.
6. `funnel_breaks_clausius`, `exchange_breaks_clausius`. Each of the two clauses of "by itself"
   that carry weight is needed. A step that favours a state can carry heat, in the mean, from
   the colder body to the hotter; so can a step that does not keep the energy (work is done).
7. `integral_fluctuation`, `backward_heat_rare`. For every step taken unaided the mean of
   `exp (-(β₁ - β₂) * Q)` is exactly one, and so the chance that in one run the colder body gives
   up at least the heat `q` is at most `exp (-(β₁ - β₂) * q)`.

## What is assumed

The hypotheses of `clausius_statement` are `0 < T₁ < T₂` and `Unaided E₁ E₂ K`, with the two
bodies starting in their Gibbs states, independent (this is written into `meanHeat`). There is
no other hypothesis: no special kind of body, no special rule of exchange, and no reading of a
unit as energy (the energies are any real numbers).

## Limits

* Parts 1 to 4 are means over the Gibbs states and over the chances of the step. In a single
  run heat can pass from the colder body to the hotter; what is proved about single runs is the
  ratio of part 5 and the bound of part 7, no more.
* The mean heat is not claimed to grow tick by tick, only never to be negative counted from the
  start (part 2).
* Bodies have finitely many states. Nothing is said about bodies that do not start in a Gibbs
  state; for those, colder and hotter are not defined here.
* That a body in nature at a temperature is in a Gibbs state, and that steps in nature favour no
  state, are not derived here.
-/

namespace W52_T0004

open Finset

noncomputable section

/-! ## 0. The objects -/

/-- The Boltzmann weight of a state of energy `E x` at coldness `β`. The coldness is the inverse
temperature, `β = 1 / T`, in units in which Boltzmann's constant is one. -/
def boltz {X : Type*} (E : X → ℝ) (β : ℝ) (x : X) : ℝ := Real.exp (-(β * E x))

/-- The Gibbs probability of a state of a body with finitely many states: its Boltzmann weight
divided by the sum of the weights of all the states. A body at temperature `T = 1 / β` is a body
whose states carry these probabilities. -/
def gibbs {X : Type*} [Fintype X] (E : X → ℝ) (β : ℝ) (x : X) : ℝ :=
  boltz E β x / ∑ y, boltz E β y

/-- A step that the pair of bodies takes by itself. `K s t` is the chance that the joint state
`s` (a state of the first body and a state of the second) is followed by the joint state `t`.
Four clauses:
* the chances are not negative;
* from every state the chances add up to one;
* into every state the chances add up to one: the step favours no state (it keeps the even
  spread over the joint states). Every step that is a one-to-one rule on the joint states is of
  this kind, and so is every mixture of such rules;
* a step that can happen keeps the total energy of the two bodies: no work is done on the pair
  and no heat passes to anything else. -/
def Unaided {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ)
    (K : X × Y → X × Y → ℝ) : Prop :=
  (∀ s t, 0 ≤ K s t) ∧ (∀ s, ∑ t, K s t = 1) ∧ (∀ t, ∑ s, K s t = 1) ∧
    ∀ s t, K s t ≠ 0 → E₁ s.1 + E₂ s.2 = E₁ t.1 + E₂ t.2

/-- The mean heat taken up by the first body in a step `K`, when the first body starts at
coldness `β₁` and the second at coldness `β₂`, each in its Gibbs state and the two independent:
the mean, over the starting joint state `s` and the following state `t`, of the gain in energy
of the first body. -/
def meanHeat {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ) (β₁ β₂ : ℝ)
    (K : X × Y → X × Y → ℝ) : ℝ :=
  ∑ s, ∑ t, gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t * (E₁ t.1 - E₁ s.1)

/-! ## 1. Heat does not pass by itself from the colder body to the hotter -/

/-- A Boltzmann weight is positive. -/
theorem boltz_pos {X : Type*} (E : X → ℝ) (β : ℝ) (x : X) : 0 < boltz E β x := Real.exp_pos _

/-- The sum of the Boltzmann weights of a body is not negative. -/
theorem sum_boltz_nonneg {X : Type*} [Fintype X] (E : X → ℝ) (β : ℝ) :
    0 ≤ ∑ y, boltz E β y :=
  Finset.sum_nonneg fun y _ => (boltz_pos E β y).le

/-- When the total energy is the same in the joint states `s` and `t`, the weight of `t` is the
weight of `s` times `exp (-x)`, where `x` is the difference of the two coldnesses times the gain
in energy of the first body from `s` to `t`. -/
theorem weight_end_eq {X Y : Type*} (E₁ : X → ℝ) (E₂ : Y → ℝ) (β₁ β₂ : ℝ) (s t : X × Y)
    (he : E₁ s.1 + E₂ s.2 = E₁ t.1 + E₂ t.2) :
    boltz E₁ β₁ t.1 * boltz E₂ β₂ t.2 =
      boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 * Real.exp (-((β₁ - β₂) * (E₁ t.1 - E₁ s.1))) := by
  have h2 : E₂ t.2 = E₁ s.1 + E₂ s.2 - E₁ t.1 := by linarith
  unfold boltz
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, h2]
  congr 1
  ring

/-- One possible step, weighed with the Boltzmann weights of its start `s` and of its end `t`.
`k` is the chance of the step. Because `exp (-x) ≥ 1 - x`, the weight of the start less the
weight of the end, times `k`, is at most the weight of the start times `k` times `x`, with `x`
the difference of the coldnesses times the gain in energy of the first body. -/
theorem weight_step_le {X Y : Type*} (E₁ : X → ℝ) (E₂ : Y → ℝ) (β₁ β₂ k : ℝ) (s t : X × Y)
    (hk : 0 ≤ k) (hE : k ≠ 0 → E₁ s.1 + E₂ s.2 = E₁ t.1 + E₂ t.2) :
    boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 * k - boltz E₁ β₁ t.1 * boltz E₂ β₂ t.2 * k ≤
      boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 * k * ((β₁ - β₂) * (E₁ t.1 - E₁ s.1)) := by
  by_cases hk0 : k = 0
  · rw [hk0]
    simp
  · rw [weight_end_eq E₁ E₂ β₁ β₂ s t (hE hk0)]
    nlinarith [mul_nonneg (mul_nonneg (mul_pos (boltz_pos E₁ β₁ s.1) (boltz_pos E₂ β₂ s.2)).le hk)
      (sub_nonneg.mpr (Real.add_one_le_exp (-((β₁ - β₂) * (E₁ t.1 - E₁ s.1)))))]

/-- The same with a strict sign: when the step can happen (`k > 0`) and the quantity `x` is not
zero, the inequality is strict, because `exp (-x) > 1 - x` for `x ≠ 0`. -/
theorem weight_step_lt {X Y : Type*} (E₁ : X → ℝ) (E₂ : Y → ℝ) (β₁ β₂ k : ℝ) (s t : X × Y)
    (hk : 0 < k) (he : E₁ s.1 + E₂ s.2 = E₁ t.1 + E₂ t.2)
    (hx : (β₁ - β₂) * (E₁ t.1 - E₁ s.1) ≠ 0) :
    boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 * k - boltz E₁ β₁ t.1 * boltz E₂ β₂ t.2 * k <
      boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 * k * ((β₁ - β₂) * (E₁ t.1 - E₁ s.1)) := by
  rw [weight_end_eq E₁ E₂ β₁ β₂ s t he]
  nlinarith [mul_pos (mul_pos (mul_pos (boltz_pos E₁ β₁ s.1) (boltz_pos E₂ β₂ s.2)) hk)
    (sub_pos.mpr (Real.add_one_lt_exp (neg_ne_zero.mpr hx)))]

/-- Summed over the end states, the weighted chances out of a state give back its weight; summed
over the start states, the weighted chances into a state give back its weight. So the two double
sums are equal. This is where the step is used to favour no state. -/
theorem sum_weight_start_eq_end {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ)
    (E₂ : Y → ℝ) (β₁ β₂ : ℝ) (K : X × Y → X × Y → ℝ) (hrow : ∀ s, ∑ t, K s t = 1)
    (hcol : ∀ t, ∑ s, K s t = 1) :
    ∑ s : X × Y, ∑ t : X × Y, boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 * K s t =
      ∑ s : X × Y, ∑ t : X × Y, boltz E₁ β₁ t.1 * boltz E₂ β₂ t.2 * K s t := by
  have h1 : ∑ s : X × Y, ∑ t : X × Y, boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 * K s t =
      ∑ s : X × Y, boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 :=
    Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum, hrow s, mul_one]
  have h2 : ∑ s : X × Y, ∑ t : X × Y, boltz E₁ β₁ t.1 * boltz E₂ β₂ t.2 * K s t =
      ∑ t : X × Y, boltz E₁ β₁ t.1 * boltz E₂ β₂ t.2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by rw [← Finset.mul_sum, hcol t, mul_one]
  rw [h1, h2]

/-- The heart of the matter, with the weights not yet divided by their sums: the weighted mean
of (difference of the coldnesses) times (gain in energy of the first body) is not negative. -/
theorem weighted_heat_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ)
    (β₁ β₂ : ℝ) (K : X × Y → X × Y → ℝ) (hK : Unaided E₁ E₂ K) :
    0 ≤ ∑ s : X × Y, ∑ t : X × Y,
      boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 * K s t * ((β₁ - β₂) * (E₁ t.1 - E₁ s.1)) := by
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (univ : Finset (X × Y))) =>
    Finset.sum_le_sum fun t (_ : t ∈ (univ : Finset (X × Y))) =>
      weight_step_le E₁ E₂ β₁ β₂ (K s t) s t (hK.1 s t) (hK.2.2.2 s t)
  simp only [Finset.sum_sub_distrib] at hsum
  rw [sum_weight_start_eq_end E₁ E₂ β₁ β₂ K hK.2.1 hK.2.2.1, sub_self] at hsum
  exact hsum

/-- The mean heat written with the weights: the weighted sum divided by the product of the two
sums of weights. -/
theorem meanHeat_eq {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ)
    (β₁ β₂ : ℝ) (K : X × Y → X × Y → ℝ) :
    meanHeat E₁ E₂ β₁ β₂ K =
      (∑ s : X × Y, ∑ t : X × Y,
        boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 * K s t * (E₁ t.1 - E₁ s.1)) /
        ((∑ x, boltz E₁ β₁ x) * ∑ y, boltz E₂ β₂ y) := by
  unfold meanHeat gibbs
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- The difference of the coldnesses can be taken inside the weighted sum. -/
theorem mul_weighted_sum {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ)
    (β₁ β₂ : ℝ) (K : X × Y → X × Y → ℝ) :
    (β₁ - β₂) * ∑ s : X × Y, ∑ t : X × Y,
        boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 * K s t * (E₁ t.1 - E₁ s.1) =
      ∑ s : X × Y, ∑ t : X × Y,
        boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 * K s t * ((β₁ - β₂) * (E₁ t.1 - E₁ s.1)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **Clausius, with coldnesses.** Two bodies with finitely many states and any energies. The
first is at coldness `β₁`, the second at `β₂`, each in its Gibbs state, the two independent.
They take any step by themselves (`Unaided`: chances that favour no state and keep the total
energy). Then the difference of the coldnesses times the mean heat taken up by the first body is
not negative: in the mean, heat goes to the body of greater coldness, never away from it. -/
theorem clausius {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ) (β₁ β₂ : ℝ)
    (K : X × Y → X × Y → ℝ) (hK : Unaided E₁ E₂ K) :
    0 ≤ (β₁ - β₂) * meanHeat E₁ E₂ β₁ β₂ K := by
  rw [meanHeat_eq, ← mul_div_assoc, mul_weighted_sum]
  exact div_nonneg (weighted_heat_nonneg E₁ E₂ β₁ β₂ K hK)
    (mul_nonneg (sum_boltz_nonneg E₁ β₁) (sum_boltz_nonneg E₂ β₂))

/-- **The Clausius statement.** Two bodies at temperatures `0 < T₁ < T₂`, each in its Gibbs
state, take any step by themselves. Then the mean heat taken up by the colder body is not
negative: in the mean, heat does not pass from the colder body to the hotter one. -/
theorem clausius_statement {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ)
    (T₁ T₂ : ℝ) (K : X × Y → X × Y → ℝ) (hT₁ : 0 < T₁) (hT : T₁ < T₂)
    (hK : Unaided E₁ E₂ K) : 0 ≤ meanHeat E₁ E₂ (1 / T₁) (1 / T₂) K := by
  have h := clausius E₁ E₂ (1 / T₁) (1 / T₂) K hK
  have hβ : 0 < 1 / T₁ - 1 / T₂ := sub_pos.mpr (one_div_lt_one_div_of_lt hT₁ hT)
  exact le_of_mul_le_mul_left (by rw [mul_zero]; exact h) hβ

/-- What the first body takes up in the mean the second gives up: the mean gain in energy of the
second body is minus the mean heat taken up by the first. -/
theorem meanHeat_second {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ)
    (β₁ β₂ : ℝ) (K : X × Y → X × Y → ℝ) (hK : Unaided E₁ E₂ K) :
    ∑ s : X × Y, ∑ t : X × Y, gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t * (E₂ t.2 - E₂ s.2) =
      -meanHeat E₁ E₂ β₁ β₂ K := by
  unfold meanHeat
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hk : K s t = 0
  · rw [hk]
    ring
  · have he := hK.2.2.2 s t hk
    have h2 : E₂ t.2 - E₂ s.2 = -(E₁ t.1 - E₁ s.1) := by linarith
    rw [h2]
    ring

/-- **The hotter body does not gain.** Under the hypotheses of `clausius_statement`, the mean
gain in energy of the hotter body is not positive. -/
theorem clausius_statement_hot {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ)
    (T₁ T₂ : ℝ) (K : X × Y → X × Y → ℝ) (hT₁ : 0 < T₁) (hT : T₁ < T₂)
    (hK : Unaided E₁ E₂ K) :
    ∑ s : X × Y, ∑ t : X × Y,
      gibbs E₁ (1 / T₁) s.1 * gibbs E₂ (1 / T₂) s.2 * K s t * (E₂ t.2 - E₂ s.2) ≤ 0 := by
  rw [meanHeat_second E₁ E₂ (1 / T₁) (1 / T₂) K hK]
  exact neg_nonpos.mpr (clausius_statement E₁ E₂ T₁ T₂ K hT₁ hT hK)

/-- **Strictly, when anything can pass.** If the coldnesses differ and some step that can happen
changes the energy of the first body, the difference of the coldnesses times the mean heat taken
up by the first body is strictly positive: heat does pass, in the mean, and it passes to the
colder body. -/
theorem clausius_strict {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ)
    (β₁ β₂ : ℝ) (K : X × Y → X × Y → ℝ) (hK : Unaided E₁ E₂ K) (hβ : β₁ ≠ β₂)
    (s₀ t₀ : X × Y) (hk : K s₀ t₀ ≠ 0) (hΔ : E₁ t₀.1 ≠ E₁ s₀.1) :
    0 < (β₁ - β₂) * meanHeat E₁ E₂ β₁ β₂ K := by
  have hkpos : 0 < K s₀ t₀ := lt_of_le_of_ne (hK.1 s₀ t₀) (Ne.symm hk)
  have hx : (β₁ - β₂) * (E₁ t₀.1 - E₁ s₀.1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hβ) (sub_ne_zero.mpr hΔ)
  have hinner : ∑ t : X × Y,
      (boltz E₁ β₁ s₀.1 * boltz E₂ β₂ s₀.2 * K s₀ t -
        boltz E₁ β₁ t.1 * boltz E₂ β₂ t.2 * K s₀ t) <
      ∑ t : X × Y, boltz E₁ β₁ s₀.1 * boltz E₂ β₂ s₀.2 * K s₀ t *
        ((β₁ - β₂) * (E₁ t.1 - E₁ s₀.1)) :=
    Finset.sum_lt_sum
      (fun t _ => weight_step_le E₁ E₂ β₁ β₂ (K s₀ t) s₀ t (hK.1 s₀ t) (hK.2.2.2 s₀ t))
      ⟨t₀, Finset.mem_univ t₀,
        weight_step_lt E₁ E₂ β₁ β₂ (K s₀ t₀) s₀ t₀ hkpos (hK.2.2.2 s₀ t₀ hk) hx⟩
  have hsum := Finset.sum_lt_sum
    (fun s (_ : s ∈ (univ : Finset (X × Y))) =>
      Finset.sum_le_sum fun t (_ : t ∈ (univ : Finset (X × Y))) =>
        weight_step_le E₁ E₂ β₁ β₂ (K s t) s t (hK.1 s t) (hK.2.2.2 s t))
    ⟨s₀, Finset.mem_univ s₀, hinner⟩
  simp only [Finset.sum_sub_distrib] at hsum
  rw [sum_weight_start_eq_end E₁ E₂ β₁ β₂ K hK.2.1 hK.2.2.1, sub_self] at hsum
  rw [meanHeat_eq, ← mul_div_assoc, mul_weighted_sum]
  exact div_pos hsum (mul_pos
    (Finset.sum_pos (fun x _ => boltz_pos E₁ β₁ x) ⟨s₀.1, Finset.mem_univ _⟩)
    (Finset.sum_pos (fun y _ => boltz_pos E₂ β₂ y) ⟨s₀.2, Finset.mem_univ _⟩))

/-- **No mean heat between bodies of one temperature.** If the two bodies have the same
coldness, no step taken by themselves moves heat in the mean. -/
theorem meanHeat_eq_zero_of_same_coldness {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ)
    (E₂ : Y → ℝ) (β : ℝ) (K : X × Y → X × Y → ℝ) (hK : Unaided E₁ E₂ K) :
    meanHeat E₁ E₂ β β K = 0 := by
  have hterm : ∀ s t : X × Y,
      boltz E₁ β s.1 * boltz E₂ β s.2 * K s t * (E₁ t.1 - E₁ s.1) =
        boltz E₁ β t.1 * boltz E₂ β t.2 * K s t * E₁ t.1 -
          boltz E₁ β s.1 * boltz E₂ β s.2 * K s t * E₁ s.1 := by
    intro s t
    by_cases hk : K s t = 0
    · rw [hk]
      ring
    · rw [weight_end_eq E₁ E₂ β β s t (hK.2.2.2 s t hk), sub_self, zero_mul, neg_zero,
        Real.exp_zero]
      ring
  have h1 : ∑ s : X × Y, ∑ t : X × Y, boltz E₁ β t.1 * boltz E₂ β t.2 * K s t * E₁ t.1 =
      ∑ t : X × Y, boltz E₁ β t.1 * boltz E₂ β t.2 * E₁ t.1 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hK.2.2.1 t, mul_one]
  have h2 : ∑ s : X × Y, ∑ t : X × Y, boltz E₁ β s.1 * boltz E₂ β s.2 * K s t * E₁ s.1 =
      ∑ s : X × Y, boltz E₁ β s.1 * boltz E₂ β s.2 * E₁ s.1 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hK.2.1 s, mul_one]
  rw [meanHeat_eq]
  simp only [hterm, Finset.sum_sub_distrib]
  rw [h1, h2, sub_self, zero_div]

/-- **One run: the exchange fluctuation relation.** Suppose in addition that the step is as
likely backwards as forwards (`K s t = K t s`). Then the chance of starting in `s` and stepping
to `t` is `exp ((β₁ - β₂) * Q)` times the chance of starting in `t` and stepping back to `s`,
where `Q` is the heat the first body takes up from `s` to `t`. A single step can carry heat from
the colder body to the hotter one, but it is less likely than its reverse by exactly this
factor. -/
theorem exchange_fluctuation {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ)
    (β₁ β₂ : ℝ) (K : X × Y → X × Y → ℝ) (hK : Unaided E₁ E₂ K)
    (hsym : ∀ s t, K s t = K t s) (s t : X × Y) :
    gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t =
      Real.exp ((β₁ - β₂) * (E₁ t.1 - E₁ s.1)) *
        (gibbs E₁ β₁ t.1 * gibbs E₂ β₂ t.2 * K t s) := by
  by_cases hk : K s t = 0
  · rw [← hsym s t, hk]
    ring
  · have hexp : Real.exp ((β₁ - β₂) * (E₁ t.1 - E₁ s.1)) *
        Real.exp (-((β₁ - β₂) * (E₁ t.1 - E₁ s.1))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have key : boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 =
        Real.exp ((β₁ - β₂) * (E₁ t.1 - E₁ s.1)) *
          (boltz E₁ β₁ t.1 * boltz E₂ β₂ t.2) := by
      rw [weight_end_eq E₁ E₂ β₁ β₂ s t (hK.2.2.2 s t hk)]
      linear_combination (-(boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2)) * hexp
    unfold gibbs
    rw [← hsym s t]
    calc boltz E₁ β₁ s.1 / (∑ y, boltz E₁ β₁ y) * (boltz E₂ β₂ s.2 / ∑ y, boltz E₂ β₂ y) *
          K s t
        = boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 *
            ((∑ y, boltz E₁ β₁ y)⁻¹ * (∑ y, boltz E₂ β₂ y)⁻¹ * K s t) := by ring
      _ = Real.exp ((β₁ - β₂) * (E₁ t.1 - E₁ s.1)) *
            (boltz E₁ β₁ t.1 * boltz E₂ β₂ t.2) *
            ((∑ y, boltz E₁ β₁ y)⁻¹ * (∑ y, boltz E₂ β₂ y)⁻¹ * K s t) := by rw [key]
      _ = Real.exp ((β₁ - β₂) * (E₁ t.1 - E₁ s.1)) *
            (boltz E₁ β₁ t.1 / (∑ y, boltz E₁ β₁ y) * (boltz E₂ β₂ t.2 / ∑ y, boltz E₂ β₂ y) *
              K s t) := by ring

/-! ## 2. At every tick of a run -/

/-- Doing nothing is a step taken unaided. -/
theorem unaided_one {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (E₁ : X → ℝ) (E₂ : Y → ℝ) : Unaided E₁ E₂ (1 : Matrix (X × Y) (X × Y) ℝ) := by
  refine ⟨fun s t => ?_, fun s => ?_, fun t => ?_, fun s t h => ?_⟩
  · rw [Matrix.one_apply]
    split_ifs
    · exact zero_le_one
    · exact le_refl 0
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply]
  · have hst : s = t := by
      by_contra hne
      exact h (Matrix.one_apply_ne hne)
    rw [hst]

/-- One step taken unaided followed by another is a step taken unaided. The chance of going from
`s` to `u` in the two steps is the sum over the middle state `t` of the chance from `s` to `t`
times the chance from `t` to `u`: the matrix product. -/
theorem unaided_mul {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ)
    (K L : Matrix (X × Y) (X × Y) ℝ) (hK : Unaided E₁ E₂ K) (hL : Unaided E₁ E₂ L) :
    Unaided E₁ E₂ (K * L) := by
  refine ⟨fun s u => ?_, fun s => ?_, fun u => ?_, fun s u h => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hK.1 s t) (hL.1 t u)
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    rw [← hK.2.1 s]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, hL.2.1 t, mul_one]
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm, ← hL.2.2.1 u]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, hK.2.2.1 t, one_mul]
  · rw [Matrix.mul_apply] at h
    obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [hK.2.2.2 s t (left_ne_zero_of_mul ht), hL.2.2.2 t u (right_ne_zero_of_mul ht)]

/-- Any number of repetitions of a step taken unaided is a step taken unaided. -/
theorem unaided_pow {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (E₁ : X → ℝ) (E₂ : Y → ℝ) (K : Matrix (X × Y) (X × Y) ℝ) (hK : Unaided E₁ E₂ K) (n : ℕ) :
    Unaided E₁ E₂ (K ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact unaided_one E₁ E₂
  | succ n ih =>
    rw [pow_succ]
    exact unaided_mul E₁ E₂ (K ^ n) K ih hK

/-- The mean heat taken up by the first body in a step is its mean energy after the step less
its mean energy before. -/
theorem meanHeat_eq_sub {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ)
    (β₁ β₂ : ℝ) (K : X × Y → X × Y → ℝ) (hK : Unaided E₁ E₂ K) :
    meanHeat E₁ E₂ β₁ β₂ K =
      (∑ s : X × Y, ∑ t : X × Y, gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t * E₁ t.1) -
        ∑ s : X × Y, gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * E₁ s.1 := by
  unfold meanHeat
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hrow : ∑ t : X × Y, gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t * E₁ s.1 =
      gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * E₁ s.1 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hK.2.1 s, mul_one]
  rw [← hrow, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **Clausius at every tick, with coldnesses.** Repeat any step taken unaided `n` times, from
the two bodies each in its Gibbs state. For every `n`, the difference of the coldnesses times
the mean heat taken up by the first body over the `n` ticks is not negative. -/
theorem clausius_every_tick {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (E₁ : X → ℝ) (E₂ : Y → ℝ) (β₁ β₂ : ℝ) (K : Matrix (X × Y) (X × Y) ℝ)
    (hK : Unaided E₁ E₂ K) (n : ℕ) : 0 ≤ (β₁ - β₂) * meanHeat E₁ E₂ β₁ β₂ (K ^ n) :=
  clausius E₁ E₂ β₁ β₂ (K ^ n) (unaided_pow E₁ E₂ K hK n)

/-- **The colder body is never below its start.** Two bodies at temperatures `0 < T₁ < T₂`,
each in its Gibbs state, joined by any step taken unaided and left to run. After any number `n`
of ticks the mean energy of the colder body is at least what it was at the start. -/
theorem colder_never_below_start {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (E₁ : X → ℝ) (E₂ : Y → ℝ) (T₁ T₂ : ℝ) (K : Matrix (X × Y) (X × Y) ℝ)
    (hT₁ : 0 < T₁) (hT : T₁ < T₂) (hK : Unaided E₁ E₂ K) (n : ℕ) :
    ∑ s : X × Y, gibbs E₁ (1 / T₁) s.1 * gibbs E₂ (1 / T₂) s.2 * E₁ s.1 ≤
      ∑ s : X × Y, ∑ t : X × Y,
        gibbs E₁ (1 / T₁) s.1 * gibbs E₂ (1 / T₂) s.2 * (K ^ n) s t * E₁ t.1 := by
  have hn := unaided_pow E₁ E₂ K hK n
  have h := clausius_statement E₁ E₂ T₁ T₂ (K ^ n) hT₁ hT hn
  rw [meanHeat_eq_sub E₁ E₂ (1 / T₁) (1 / T₂) (K ^ n) hn] at h
  exact sub_nonneg.mp h

/-- **The hotter body is never above its start.** Under the same hypotheses, after any number of
ticks the mean energy of the hotter body is at most what it was at the start. -/
theorem hotter_never_above_start {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (E₁ : X → ℝ) (E₂ : Y → ℝ) (T₁ T₂ : ℝ) (K : Matrix (X × Y) (X × Y) ℝ)
    (hT₁ : 0 < T₁) (hT : T₁ < T₂) (hK : Unaided E₁ E₂ K) (n : ℕ) :
    ∑ s : X × Y, ∑ t : X × Y,
        gibbs E₁ (1 / T₁) s.1 * gibbs E₂ (1 / T₂) s.2 * (K ^ n) s t * E₂ t.2 ≤
      ∑ s : X × Y, gibbs E₁ (1 / T₁) s.1 * gibbs E₂ (1 / T₂) s.2 * E₂ s.2 := by
  have hn := unaided_pow E₁ E₂ K hK n
  have h := clausius_statement_hot E₁ E₂ T₁ T₂ (K ^ n) hT₁ hT hn
  have hsplit : ∑ s : X × Y, ∑ t : X × Y,
      gibbs E₁ (1 / T₁) s.1 * gibbs E₂ (1 / T₂) s.2 * (K ^ n) s t * (E₂ t.2 - E₂ s.2) =
      (∑ s : X × Y, ∑ t : X × Y,
        gibbs E₁ (1 / T₁) s.1 * gibbs E₂ (1 / T₂) s.2 * (K ^ n) s t * E₂ t.2) -
        ∑ s : X × Y, gibbs E₁ (1 / T₁) s.1 * gibbs E₂ (1 / T₂) s.2 * E₂ s.2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hrow : ∑ t : X × Y,
        gibbs E₁ (1 / T₁) s.1 * gibbs E₂ (1 / T₂) s.2 * (K ^ n) s t * E₂ s.2 =
        gibbs E₁ (1 / T₁) s.1 * gibbs E₂ (1 / T₂) s.2 * E₂ s.2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hn.2.1 s, mul_one]
    rw [← hrow, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hsplit] at h
  exact sub_nonpos.mp h

/-! ## 3. Which steps are taken unaided, and a body at rest -/

/-- A rule of chances that is as likely backwards as forwards, and keeps the total energy, is a
step taken unaided: being as likely backwards as forwards, it favours no state. A random
exchange between the two bodies in which a refused exchange counts as a hold is of this kind. -/
theorem unaided_of_symmetric {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ)
    (K : X × Y → X × Y → ℝ) (h0 : ∀ s t, 0 ≤ K s t) (hrow : ∀ s, ∑ t, K s t = 1)
    (hsym : ∀ s t, K s t = K t s)
    (hE : ∀ s t, K s t ≠ 0 → E₁ s.1 + E₂ s.2 = E₁ t.1 + E₂ t.2) : Unaided E₁ E₂ K :=
  ⟨h0, hrow, fun t => by
    rw [← hrow t]
    exact Finset.sum_congr rfl fun s _ => hsym s t, hE⟩

/-- Every one-to-one rule on the joint states that keeps the total energy is a step taken
unaided: a rule that sends each joint state to one state, and different states to different
states, favours none. Every law of motion that can be run backwards is of this kind. -/
theorem unaided_of_perm {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (E₁ : X → ℝ) (E₂ : Y → ℝ) (σ : Equiv.Perm (X × Y))
    (hσ : ∀ s, E₁ (σ s).1 + E₂ (σ s).2 = E₁ s.1 + E₂ s.2) :
    Unaided E₁ E₂ (fun s t => if σ s = t then 1 else 0) := by
  refine ⟨fun s t => ?_, fun s => ?_, fun t => ?_, fun s t h => ?_⟩
  · show (0 : ℝ) ≤ if σ s = t then 1 else 0
    split_ifs
    · exact zero_le_one
    · exact le_refl 0
  · simp
  · rw [Finset.sum_eq_single (σ.symm t)]
    · simp
    · intro s _ hs
      have hne : σ s ≠ t := fun h => hs (by rw [← h, Equiv.symm_apply_apply])
      show (if σ s = t then (1 : ℝ) else 0) = 0
      rw [if_neg hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hst : σ s = t := by
      by_contra hne
      exact h (if_neg hne)
    rw [← hst, hσ s]

/-- A mixture of two steps taken unaided (the first with chance `1 - p`, the second with chance
`p`) is a step taken unaided. -/
theorem unaided_mix {X Y : Type*} [Fintype X] [Fintype Y] (E₁ : X → ℝ) (E₂ : Y → ℝ)
    (K L : X × Y → X × Y → ℝ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hK : Unaided E₁ E₂ K)
    (hL : Unaided E₁ E₂ L) : Unaided E₁ E₂ (fun s t => (1 - p) * K s t + p * L s t) := by
  refine ⟨fun s t => ?_, fun s => ?_, fun t => ?_, fun s t h => ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (hK.1 s t)) (mul_nonneg hp0 (hL.1 s t))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hK.2.1 s, hL.2.1 s]
    ring
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hK.2.2.1 t, hL.2.2.1 t]
    ring
  · by_cases hk : K s t = 0
    · have hl : L s t ≠ 0 := by
        intro hl0
        apply h
        show (1 - p) * K s t + p * L s t = 0
        rw [hk, hl0, mul_zero, mul_zero, add_zero]
      exact hL.2.2.2 s t hl
    · exact hK.2.2.2 s t hk

/-- A Gibbs probability is positive. -/
theorem gibbs_pos {X : Type*} [Fintype X] (E : X → ℝ) (β : ℝ) (x : X) : 0 < gibbs E β x :=
  div_pos (boltz_pos E β x)
    (Finset.sum_pos (fun y _ => boltz_pos E β y) ⟨x, Finset.mem_univ x⟩)

/-- The Gibbs probabilities of a body add up to one. -/
theorem sum_gibbs {X : Type*} [Fintype X] [Nonempty X] (E : X → ℝ) (β : ℝ) :
    ∑ x, gibbs E β x = 1 := by
  unfold gibbs
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos (fun y _ => boltz_pos E β y) Finset.univ_nonempty))

/-- **A body by itself stays in its Gibbs state.** Under any step of one body that favours no
state and keeps its energy, the Gibbs probabilities after the step are the Gibbs probabilities
before: the Gibbs state is a state of rest, whatever the temperature. This is the sense in which
each body, before the two are joined, is settled at its own temperature. -/
theorem gibbs_stationary {X : Type*} [Fintype X] (E : X → ℝ) (β : ℝ) (K : X → X → ℝ)
    (hcol : ∀ y, ∑ x, K x y = 1) (hE : ∀ x y, K x y ≠ 0 → E x = E y) (y : X) :
    ∑ x, gibbs E β x * K x y = gibbs E β y := by
  have hterm : ∀ x, gibbs E β x * K x y = gibbs E β y * K x y := by
    intro x
    by_cases hk : K x y = 0
    · rw [hk, mul_zero, mul_zero]
    · unfold gibbs boltz
      rw [hE x y hk]
  simp only [hterm]
  rw [← Finset.mul_sum, hcol y, mul_one]

/-! ## 4. Each clause of a step taken unaided is needed -/

/-- A two-level cell: energy 1 when it holds a unit, 0 when empty. -/
def twoLevel (b : Bool) : ℝ := if b then 1 else 0

/-- A cell whose unit is worth 2. -/
def twoLevelWide (b : Bool) : ℝ := if b then 2 else 0

/-- The funnel: the joint state (true, false) is sent to (false, true); every other state
stays. -/
def funnel (s t : Bool × Bool) : ℝ :=
  if t = (if s = (true, false) then (false, true) else s) then 1 else 0

/-- The exchange: (true, false) and (false, true) change places; the other two states stay. -/
def exchange (s t : Bool × Bool) : ℝ :=
  if t = (if s = (true, false) then (false, true) else
    if s = (false, true) then (true, false) else s) then 1 else 0

/-- Every state of a cell with two states has a positive Gibbs probability. -/
theorem gibbs_bool_pos (E : Bool → ℝ) (β : ℝ) (b : Bool) : 0 < gibbs E β b := by
  unfold gibbs
  rw [Fintype.sum_bool]
  exact div_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) (Real.exp_pos _))

/-- The funnel is a rule of chances that keeps the total energy of two equal two-level cells,
but it favours a state: the chances into the state (true, false) do not add up to one. -/
theorem funnel_clauses :
    (∀ s t, 0 ≤ funnel s t) ∧ (∀ s, ∑ t, funnel s t = 1) ∧
      (∀ s t, funnel s t ≠ 0 →
        twoLevel s.1 + twoLevel s.2 = twoLevel t.1 + twoLevel t.2) ∧
      ¬ ∀ t, ∑ s, funnel s t = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t
    unfold funnel
    split_ifs <;> norm_num
  · intro s
    simp [funnel]
  · rintro ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp [funnel, twoLevel]
  · intro h
    have h1 := h (true, false)
    rw [Fintype.sum_prod_type] at h1
    simp [funnel] at h1

/-- The funnel is not a step taken unaided: it fails the clause that no state is favoured. -/
theorem funnel_not_unaided : ¬ Unaided twoLevel twoLevel funnel :=
  fun h => funnel_clauses.2.2.2 h.2.2.1

/-- The mean heat taken up by the first cell under the funnel: minus the chance that the first
cell holds a unit and the second is empty. -/
theorem funnel_meanHeat (β₁ β₂ : ℝ) :
    meanHeat twoLevel twoLevel β₁ β₂ funnel =
      -(gibbs twoLevel β₁ true * gibbs twoLevel β₂ false) := by
  unfold meanHeat
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [funnel, twoLevel]

/-- Under the funnel the first cell loses heat on average, whatever the two temperatures. -/
theorem funnel_meanHeat_neg (β₁ β₂ : ℝ) : meanHeat twoLevel twoLevel β₁ β₂ funnel < 0 := by
  rw [funnel_meanHeat]
  exact neg_neg_of_pos (mul_pos (gibbs_bool_pos _ _ _) (gibbs_bool_pos _ _ _))

/-- **Without the clause that no state is favoured, heat can pass from the colder body to the
hotter.** The funnel keeps the energy and is a rule of chances, yet when the first cell is the
colder one (`β₂ < β₁`) it still loses heat on average. -/
theorem funnel_breaks_clausius (β₁ β₂ : ℝ) (h : β₂ < β₁) :
    (β₁ - β₂) * meanHeat twoLevel twoLevel β₁ β₂ funnel < 0 :=
  mul_neg_of_pos_of_neg (sub_pos.mpr h) (funnel_meanHeat_neg β₁ β₂)

/-- The exchange is a rule of chances that favours no state, but it does not keep the total
energy when the unit of the second cell is worth 2: passing the unit across changes the total
by one, so work is done on the pair. -/
theorem exchange_clauses :
    (∀ s t, 0 ≤ exchange s t) ∧ (∀ s, ∑ t, exchange s t = 1) ∧
      (∀ t, ∑ s, exchange s t = 1) ∧
      ¬ ∀ s t, exchange s t ≠ 0 →
        twoLevel s.1 + twoLevelWide s.2 = twoLevel t.1 + twoLevelWide t.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t
    unfold exchange
    split_ifs <;> norm_num
  · intro s
    simp [exchange]
  · rintro ⟨c, d⟩
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    cases c <;> cases d <;> simp [exchange]
  · intro h
    have h1 := h (true, false) (false, true)
    norm_num [exchange, twoLevel, twoLevelWide] at h1

/-- With a unit worth 2 in the second cell the exchange is not a step taken unaided: it fails
the clause that the total energy is kept. -/
theorem exchange_not_unaided : ¬ Unaided twoLevel twoLevelWide exchange :=
  fun h => exchange_clauses.2.2.2 h.2.2.2

/-- The mean heat taken up by the first cell under the exchange: the chance that the first cell
is empty and the second holds a unit, less the chance that the first holds a unit and the second
is empty. -/
theorem exchange_meanHeat (E₂ : Bool → ℝ) (β₁ β₂ : ℝ) :
    meanHeat twoLevel E₂ β₁ β₂ exchange =
      gibbs twoLevel β₁ false * gibbs E₂ β₂ true -
        gibbs twoLevel β₁ true * gibbs E₂ β₂ false := by
  unfold meanHeat
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [exchange, twoLevel]
  ring

/-- With the first cell colder (coldness 3 against 2) and the unit of the second cell worth 2,
the first cell loses heat on average under the exchange. -/
theorem exchange_meanHeat_neg : meanHeat twoLevel twoLevelWide 3 2 exchange < 0 := by
  have hZ1 : 0 < boltz twoLevel 3 true + boltz twoLevel 3 false :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hZ2 : 0 < boltz twoLevelWide 2 true + boltz twoLevelWide 2 false :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have key : boltz twoLevel 3 false * boltz twoLevelWide 2 true <
      boltz twoLevel 3 true * boltz twoLevelWide 2 false := by
    norm_num [boltz, twoLevel, twoLevelWide]
  rw [exchange_meanHeat, sub_neg]
  unfold gibbs
  rw [Fintype.sum_bool, Fintype.sum_bool, div_mul_div_comm, div_mul_div_comm]
  exact div_lt_div_of_pos_right key (mul_pos hZ1 hZ2)

/-- **Without the clause that the energy is kept, heat can pass from the colder body to the
hotter.** The exchange favours no state, but with a unit worth 2 in the second cell it does work
on the pair, and the colder first cell (coldness 3 against 2) loses heat on average. -/
theorem exchange_breaks_clausius :
    ((3 : ℝ) - 2) * meanHeat twoLevel twoLevelWide 3 2 exchange < 0 :=
  mul_neg_of_pos_of_neg (by norm_num) exchange_meanHeat_neg

/-- The contrast: between two equal two-level cells the exchange is a step taken unaided. -/
theorem exchange_unaided : Unaided twoLevel twoLevel exchange := by
  refine ⟨exchange_clauses.1, exchange_clauses.2.1, exchange_clauses.2.2.1, ?_⟩
  rintro ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [exchange, twoLevel]

/-! ## 5. One run: how rare it is for heat to go the wrong way -/

/-- **An exact law for the whole spread of the heat.** For two bodies each in its Gibbs state and
any step taken unaided, the mean of `exp (-(β₁ - β₂) * Q)`, with `Q` the heat taken up by the
first body in the step, is exactly one. -/
theorem integral_fluctuation {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (E₁ : X → ℝ) (E₂ : Y → ℝ) (β₁ β₂ : ℝ) (K : X × Y → X × Y → ℝ) (hK : Unaided E₁ E₂ K) :
    ∑ s : X × Y, ∑ t : X × Y, gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t *
      Real.exp (-((β₁ - β₂) * (E₁ t.1 - E₁ s.1))) = 1 := by
  have hterm : ∀ s t : X × Y, gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t *
      Real.exp (-((β₁ - β₂) * (E₁ t.1 - E₁ s.1))) =
        gibbs E₁ β₁ t.1 * gibbs E₂ β₂ t.2 * K s t := by
    intro s t
    by_cases hk : K s t = 0
    · rw [hk]
      ring
    · have hw := weight_end_eq E₁ E₂ β₁ β₂ s t (hK.2.2.2 s t hk)
      unfold gibbs
      calc boltz E₁ β₁ s.1 / (∑ y, boltz E₁ β₁ y) * (boltz E₂ β₂ s.2 / ∑ y, boltz E₂ β₂ y) *
            K s t * Real.exp (-((β₁ - β₂) * (E₁ t.1 - E₁ s.1)))
          = boltz E₁ β₁ s.1 * boltz E₂ β₂ s.2 *
              Real.exp (-((β₁ - β₂) * (E₁ t.1 - E₁ s.1))) *
              ((∑ y, boltz E₁ β₁ y)⁻¹ * (∑ y, boltz E₂ β₂ y)⁻¹ * K s t) := by ring
        _ = boltz E₁ β₁ t.1 * boltz E₂ β₂ t.2 *
              ((∑ y, boltz E₁ β₁ y)⁻¹ * (∑ y, boltz E₂ β₂ y)⁻¹ * K s t) := by rw [← hw]
        _ = boltz E₁ β₁ t.1 / (∑ y, boltz E₁ β₁ y) * (boltz E₂ β₂ t.2 / ∑ y, boltz E₂ β₂ y) *
              K s t := by ring
  have hcol : ∀ t : X × Y, ∑ s : X × Y, gibbs E₁ β₁ t.1 * gibbs E₂ β₂ t.2 * K s t =
      gibbs E₁ β₁ t.1 * gibbs E₂ β₂ t.2 := fun t => by
    rw [← Finset.mul_sum, hK.2.2.1 t, mul_one]
  simp only [hterm]
  rw [Finset.sum_comm]
  simp only [hcol]
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, sum_gibbs, sum_gibbs, one_mul]

/-- **One run.** Let the first body be the colder one (`β₂ ≤ β₁`), the two bodies each in its
Gibbs state, and let them take any step by themselves. Then the chance that in this step the
colder body gives up at least the heat `q` is at most `exp (-(β₁ - β₂) * q)`. Heat can pass from
the colder body to the hotter in a single run, but large amounts do so only with a chance that
dies off at this rate. -/
theorem backward_heat_rare {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (E₁ : X → ℝ) (E₂ : Y → ℝ) (β₁ β₂ : ℝ) (K : X × Y → X × Y → ℝ) (hK : Unaided E₁ E₂ K)
    (hβ : β₂ ≤ β₁) (q : ℝ) :
    ∑ s : X × Y, ∑ t : X × Y,
        (if E₁ t.1 - E₁ s.1 ≤ -q then gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t else 0) ≤
      Real.exp (-((β₁ - β₂) * q)) := by
  have hterm : ∀ s t : X × Y,
      (if E₁ t.1 - E₁ s.1 ≤ -q then gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t else 0) ≤
        Real.exp (-((β₁ - β₂) * q)) * (gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t *
          Real.exp (-((β₁ - β₂) * (E₁ t.1 - E₁ s.1)))) := by
    intro s t
    have hP : 0 ≤ gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t :=
      mul_nonneg (mul_pos (gibbs_pos E₁ β₁ s.1) (gibbs_pos E₂ β₂ s.2)).le (hK.1 s t)
    split_ifs with hq
    · have hge : 1 ≤ Real.exp (-((β₁ - β₂) * q)) *
          Real.exp (-((β₁ - β₂) * (E₁ t.1 - E₁ s.1))) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        nlinarith [mul_nonneg (sub_nonneg.mpr hβ)
          (by linarith : (0 : ℝ) ≤ -q - (E₁ t.1 - E₁ s.1))]
      calc gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t
          = gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t * 1 := (mul_one _).symm
        _ ≤ gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t *
            (Real.exp (-((β₁ - β₂) * q)) *
              Real.exp (-((β₁ - β₂) * (E₁ t.1 - E₁ s.1)))) :=
          mul_le_mul_of_nonneg_left hge hP
        _ = Real.exp (-((β₁ - β₂) * q)) * (gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t *
            Real.exp (-((β₁ - β₂) * (E₁ t.1 - E₁ s.1)))) := by ring
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hP (Real.exp_pos _).le)
  calc ∑ s : X × Y, ∑ t : X × Y,
        (if E₁ t.1 - E₁ s.1 ≤ -q then gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t else 0)
      ≤ ∑ s : X × Y, ∑ t : X × Y, Real.exp (-((β₁ - β₂) * q)) *
          (gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t *
            Real.exp (-((β₁ - β₂) * (E₁ t.1 - E₁ s.1)))) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hterm s t
    _ = Real.exp (-((β₁ - β₂) * q)) * ∑ s : X × Y, ∑ t : X × Y,
          gibbs E₁ β₁ s.1 * gibbs E₂ β₂ s.2 * K s t *
            Real.exp (-((β₁ - β₂) * (E₁ t.1 - E₁ s.1))) := by
        simp only [Finset.mul_sum]
    _ = Real.exp (-((β₁ - β₂) * q)) := by
        rw [integral_fluctuation E₁ E₂ β₁ β₂ K hK, mul_one]

end

end W52_T0004

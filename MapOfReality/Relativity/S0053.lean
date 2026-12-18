import Mathlib

/-!
# S-0053: Action and reaction

Catalog statement:
"Derive Newton's third law, equal and opposite forces between interacting bodies, from momentum conservation."

## What force means here

The force on a body is the rate of change of its momentum: in continuous time the derivative of the
momentum, tick by tick the change of the body's wave numbers over one tick (`push`). In the sections
on force laws the force on a body is a function of the state, and the law of motion (`law`,
`IsMotionN`) says that the momentum changes at that rate. These say what "force" and "push" mean.
They are definitions here and are not derived in this file.

## Results

Two bodies at an instant. No model of the interaction is used.
* `reaction_of_action`, `action_iff_reaction`, `deriv_reaction`: if the summed momentum of two
  bodies is constant near an instant `t` and the force on the one at `t` is `F`, then the force on
  the other at `t` exists and is `-F`.
* `sum_kept_iff_change_opposite`: the sum is the same at two times exactly when the change of the
  one between them is minus the change of the other.
* `conserved_of_opposite_forces`: conversely, opposite forces on an open interval keep the sum.

Two bodies tick by tick.
* `action_reaction_ticks`, `change_opposite_ticks`: the summed wave numbers are kept at every tick
  exactly when the pushes are opposite at every tick, and then the changes over any span are
  opposite.
* `push_opposite_of_kept_mod_turn`: the same at long waves, when the sum is kept only up to whole
  turns.

Two bodies with force laws.
* `third_law_of_momentumConserved`, `momentumConserved_of_third_law`,
  `third_law_iff_momentumConserved`: for continuously differentiable force laws, momentum is
  conserved along every motion exactly when the two forces are opposite in every state. Passing from
  motions to states needs a motion through every state; `exists_motion_through` gives one from the
  existence theorem for differential equations.

Many bodies with two-body forces.
* `third_law_many_bodies`: if every two bodies, taken alone, conserve their summed momentum, then
  the forces between every two bodies are opposite in every state, and all the bodies together
  conserve their summed momentum.
* `total_conservation_not_enough`: three bodies whose summed momentum is conserved along every
  motion, while the forces between two of them are not opposite. Conservation has to be applied to
  each interacting pair.

A meeting rule on the lattice.
* `meeting_keeps_sum_mod_turn`, `meeting_pushes_opposite`: a meeting rule that scales with the
  records and is the same after a joint move of both bodies by one unit along each axis (the tick is
  one of the axes) keeps the summed wave number along each axis up to whole turns, and exactly along
  every axis on which the long-wave bound holds, so that there what the wave vector of the one body
  gains the other loses.
* `wave_add_whole_turn`: wave vectors on the lattice are defined only up to whole turns, which is
  why the exact statement needs the long-wave bound.

## What is assumed

* The antecedent of the catalog statement, momentum conservation, is a hypothesis: `hcons` in the
  theorems at an instant, the kept sum in the tick theorems, `MomentumConserved` for force laws. In
  `third_law_many_bodies` it is assumed for every two bodies taken alone, and
  `total_conservation_not_enough` shows that conservation of the total alone is not enough.
* In `third_law_many_bodies` the force on a body is the sum of forces due to each other body, each
  a function of the two-body state of that pair (`netForce`).
* Force laws are continuously differentiable where the third law is concluded, and the space of
  positions and momenta is complete; these give a motion through every state.
* In the lattice theorems conservation is not assumed. The hypotheses there are that the rule
  scales with the records, is the same after joint moves, gives a finite sum of different pairs of
  body waves, and, for the exact statement, the long-wave bound.
-/

namespace W46_S0053

/-! ## Changes over any span of time -/

section Change

variable {T G : Type*} [AddCommGroup G]

/-- For two quantities `p₁`, `p₂` with values in a commutative group, read at two times `s` and `t`:
the sum is the same at `s` and at `t` exactly when the change of the one from `s` to `t` is minus
the change of the other. -/
theorem sum_kept_iff_change_opposite {p₁ p₂ : T → G} {s t : T} :
    p₁ s + p₂ s = p₁ t + p₂ t ↔ p₁ t - p₁ s = -(p₂ t - p₂ s) := by
  rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm (p₂ s)]
  exact eq_comm

end Change

/-! ## Tick by tick -/

section Ticks

/-! In this section ticks are natural numbers and wave numbers take values in a commutative group
`G`. For wave numbers along several axes `G` is a group of vectors. -/

variable {G : Type*} [AddCommGroup G]

/-- The push on a body at tick `t`: the change of its wave numbers `k` from tick `t` to tick
`t + 1`. -/
def push (k : ℕ → G) (t : ℕ) : G := k (t + 1) - k t

/-- At one tick, the summed wave numbers of two bodies are kept exactly when the push on the one is
minus the push on the other. -/
theorem sum_kept_iff_push_opposite {k₁ k₂ : ℕ → G} {t : ℕ} :
    k₁ (t + 1) + k₂ (t + 1) = k₁ t + k₂ t ↔ push k₁ t = -push k₂ t := by
  rw [eq_comm]
  exact sum_kept_iff_change_opposite

/-- If the summed wave numbers are kept at every tick, they are the same at any two ticks. -/
theorem sum_kept_all {k₁ k₂ : ℕ → G} (h : ∀ t, k₁ (t + 1) + k₂ (t + 1) = k₁ t + k₂ t)
    (s t : ℕ) : k₁ s + k₂ s = k₁ t + k₂ t := by
  have h0 : ∀ n, k₁ n + k₂ n = k₁ 0 + k₂ 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [h n, ih]
  rw [h0 s, h0 t]

/-- **Action and reaction, tick by tick.** The summed wave numbers of two bodies are kept at every
tick exactly when at every tick the push on the one is minus the push on the other. -/
theorem action_reaction_ticks {k₁ k₂ : ℕ → G} :
    (∀ t, k₁ (t + 1) + k₂ (t + 1) = k₁ t + k₂ t) ↔ ∀ t, push k₁ t = -push k₂ t :=
  forall_congr' fun _ => sum_kept_iff_push_opposite

/-- If the summed wave numbers of two bodies are kept at every tick, then over any span of ticks
the change of the one's wave numbers is minus the change of the other's. -/
theorem change_opposite_ticks {k₁ k₂ : ℕ → G}
    (h : ∀ t, k₁ (t + 1) + k₂ (t + 1) = k₁ t + k₂ t) (s t : ℕ) :
    k₁ t - k₁ s = -(k₂ t - k₂ s) :=
  sum_kept_iff_change_opposite.mp (sum_kept_all h s t)

end Ticks

/-! ## Whole turns and long waves -/

section Turns

/-- An integer number of whole turns that is smaller in size than one whole turn is zero. -/
theorem eq_zero_of_whole_turns {x : ℝ} {n : ℤ} (hx : x = n * (2 * Real.pi))
    (hlt : |x| < 2 * Real.pi) : x = 0 := by
  have hn : n = 0 := by
    rw [hx, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    have h1 : |(n : ℝ)| < 1 := (mul_lt_iff_lt_one_left Real.two_pi_pos).mp hlt
    rw [← Int.cast_abs] at h1
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast h1)
  rw [hx, hn, Int.cast_zero, zero_mul]

/-- Long waves at one tick. Wave numbers along the axes `ι` are real numbers. If along every axis
the summed wave numbers of two bodies change by an integer number of whole turns, and by less than
one whole turn, then the push on the one is minus the push on the other. -/
theorem push_opposite_of_kept_mod_turn {ι : Type*} {k₁ k₂ : ℕ → ι → ℝ} {t : ℕ}
    (hmod : ∀ a, ∃ n : ℤ,
      (k₁ (t + 1) a + k₂ (t + 1) a) - (k₁ t a + k₂ t a) = n * (2 * Real.pi))
    (hlong : ∀ a, |(k₁ (t + 1) a + k₂ (t + 1) a) - (k₁ t a + k₂ t a)| < 2 * Real.pi) :
    push k₁ t = -push k₂ t := by
  refine sum_kept_iff_push_opposite.mp (funext fun a => ?_)
  obtain ⟨n, hn⟩ := hmod a
  exact sub_eq_zero.mp (eq_zero_of_whole_turns hn (hlong a))

end Turns

/-! ## Forces at an instant -/

section Instants

/-! In this section momenta take values in a real normed space `E` and time is a real number. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Action and reaction at an instant.** Let `p₁`, `p₂` be the momenta of two bodies as functions
of time, and let their sum equal a constant `P` at all times near `t`. If the force on the first
body at `t` is `F` (its momentum has derivative `F` at `t`), then the force on the second body at
`t` exists and is `-F`. -/
theorem reaction_of_action {p₁ p₂ : ℝ → E} {P F : E} {t : ℝ}
    (hcons : ∀ᶠ s in nhds t, p₁ s + p₂ s = P) (h₁ : HasDerivAt p₁ F t) :
    HasDerivAt p₂ (-F) t := by
  have h3 : HasDerivAt (fun s => P - p₁ s) (-F) t := by
    simpa using (hasDerivAt_const t P).sub h₁
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hcons] with s hs
  rw [← hs, add_sub_cancel_left]

/-- Under the hypothesis of `reaction_of_action`: the force on the first body at `t` is `F` exactly
when the force on the second body at `t` is `-F`. -/
theorem action_iff_reaction {p₁ p₂ : ℝ → E} {P F : E} {t : ℝ}
    (hcons : ∀ᶠ s in nhds t, p₁ s + p₂ s = P) :
    HasDerivAt p₁ F t ↔ HasDerivAt p₂ (-F) t := by
  refine ⟨reaction_of_action hcons, fun h₂ => ?_⟩
  have h := reaction_of_action (p₁ := p₂) (p₂ := p₁)
    (hcons.mono fun s hs => (add_comm _ _).trans hs) h₂
  rwa [neg_neg] at h

/-- Under the hypothesis of `reaction_of_action`: if the momentum of the first body is
differentiable at `t`, so is the momentum of the second, and `deriv p₂ t = -deriv p₁ t`. -/
theorem deriv_reaction {p₁ p₂ : ℝ → E} {P : E} {t : ℝ}
    (hcons : ∀ᶠ s in nhds t, p₁ s + p₂ s = P) (h₁ : DifferentiableAt ℝ p₁ t) :
    DifferentiableAt ℝ p₂ t ∧ deriv p₂ t = -deriv p₁ t :=
  ⟨(reaction_of_action hcons h₁.hasDerivAt).differentiableAt,
    (reaction_of_action hcons h₁.hasDerivAt).deriv⟩

/-- **Conservation from action and reaction.** If at every instant of the open interval `(a, b)`
the force on the first body is `F t` and the force on the second is `-F t`, then the summed momentum
is the same at any two instants of the interval. -/
theorem conserved_of_opposite_forces {p₁ p₂ : ℝ → E} {F : ℝ → E} {a b : ℝ}
    (h₁ : ∀ t ∈ Set.Ioo a b, HasDerivAt p₁ (F t) t)
    (h₂ : ∀ t ∈ Set.Ioo a b, HasDerivAt p₂ (-F t) t) :
    ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, p₁ s + p₂ s = p₁ t + p₂ t := by
  have hd : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun τ => p₁ τ + p₂ τ) 0 t := fun t ht => by
    simpa using (h₁ t ht).add (h₂ t ht)
  intro s hs t ht
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun τ => p₁ τ + p₂ τ) isPreconnected_Ioo
    (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ => (hd τ hτ).deriv) hs ht

end Instants

/-! ## Force laws -/

section ForceLaws

/-- State of two bodies: the pair of their positions and the pair of their momenta. -/
abbrev TwoBody (E : Type*) : Type _ := (E × E) × (E × E)

/-! In this section positions and momenta take values in a real normed space `E`. The masses
`m₁`, `m₂` are real numbers; no sign condition on them is used. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The law of motion of two bodies of masses `m₁`, `m₂` under the force laws `f₁`, `f₂`, which
give the force on each body as a function of the state. In the state `s` the positions change at
the velocities `m₁⁻¹ p₁`, `m₂⁻¹ p₂` and the momenta change at the forces `f₁ s`, `f₂ s`. -/
noncomputable def law (m₁ m₂ : ℝ) (f₁ f₂ : TwoBody E → E) (s : TwoBody E) : TwoBody E :=
  ((m₁⁻¹ • s.2.1, m₂⁻¹ • s.2.2), (f₁ s, f₂ s))

/-- `σ` is a motion on the open time interval `(a, b)`: at every instant of the interval the state
changes at the rate given by the law of motion. -/
def IsMotion (m₁ m₂ : ℝ) (f₁ f₂ : TwoBody E → E) (a b : ℝ) (σ : ℝ → TwoBody E) : Prop :=
  ∀ t ∈ Set.Ioo a b, HasDerivAt σ (law m₁ m₂ f₁ f₂ (σ t)) t

/-- Momentum conservation for the two bodies: along every motion on every open interval the summed
momentum is the same at any two instants of the interval. -/
def MomentumConserved (m₁ m₂ : ℝ) (f₁ f₂ : TwoBody E → E) : Prop :=
  ∀ (a b : ℝ) (σ : ℝ → TwoBody E), IsMotion m₁ m₂ f₁ f₂ a b σ →
    ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, (σ s).2.1 + (σ s).2.2 = (σ t).2.1 + (σ t).2.2

/-- Along a motion, at every instant `t` of its interval, the momentum of the first body has
derivative `f₁ (σ t)` and the momentum of the second has derivative `f₂ (σ t)`. -/
theorem hasDerivAt_momenta {m₁ m₂ : ℝ} {f₁ f₂ : TwoBody E → E} {a b : ℝ} {σ : ℝ → TwoBody E}
    (hσ : IsMotion m₁ m₂ f₁ f₂ a b σ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun τ => (σ τ).2.1) (f₁ (σ t)) t ∧
      HasDerivAt (fun τ => (σ τ).2.2) (f₂ (σ t)) t := by
  have hsnd : HasDerivAt (fun τ => (σ τ).2) (f₁ (σ t), f₂ (σ t)) t :=
    (ContinuousLinearMap.snd ℝ (E × E) (E × E)).hasFDerivAt.comp_hasDerivAt t (hσ t ht)
  exact ⟨(ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hsnd,
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hsnd⟩

/-- **Opposite forces at every state a conserving motion visits.** If the summed momentum is the
same at any two instants of a motion `σ` on `(a, b)`, then at every instant `t` of the interval the
force laws are equal and opposite in the state `σ t`. -/
theorem forces_opposite_along_motion {m₁ m₂ : ℝ} {f₁ f₂ : TwoBody E → E} {a b : ℝ}
    {σ : ℝ → TwoBody E} (hσ : IsMotion m₁ m₂ f₁ f₂ a b σ)
    (hcons : ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b,
      (σ s).2.1 + (σ s).2.2 = (σ t).2.1 + (σ t).2.2)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) : f₁ (σ t) = -f₂ (σ t) := by
  have h := hasDerivAt_momenta hσ ht
  have hev : ∀ᶠ s in nhds t, (σ s).2.1 + (σ s).2.2 = (σ t).2.1 + (σ t).2.2 :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hcons s hs t ht
  rw [h.2.unique (reaction_of_action hev h.1), neg_neg]

/-- The law of motion is continuously differentiable at every state at which both force laws
are. -/
theorem contDiffAt_law (m₁ m₂ : ℝ) {f₁ f₂ : TwoBody E → E} {s₀ : TwoBody E}
    (hf₁ : ContDiffAt ℝ 1 f₁ s₀) (hf₂ : ContDiffAt ℝ 1 f₂ s₀) :
    ContDiffAt ℝ 1 (law m₁ m₂ f₁ f₂) s₀ :=
  ((contDiffAt_snd.fst.const_smul m₁⁻¹).prodMk (contDiffAt_snd.snd.const_smul m₂⁻¹)).prodMk
    (hf₁.prodMk hf₂)

/-- **Through every state there is a motion.** Let `E` be complete and let both force laws be
continuously differentiable at the state `s₀`. For every time `t₀` there is a motion on an open
interval around `t₀` that is in the state `s₀` at `t₀`. -/
theorem exists_motion_through [CompleteSpace E] (m₁ m₂ : ℝ) {f₁ f₂ : TwoBody E → E}
    {s₀ : TwoBody E} (hf₁ : ContDiffAt ℝ 1 f₁ s₀) (hf₂ : ContDiffAt ℝ 1 f₂ s₀) (t₀ : ℝ) :
    ∃ σ : ℝ → TwoBody E, σ t₀ = s₀ ∧
      ∃ ε > (0 : ℝ), IsMotion m₁ m₂ f₁ f₂ (t₀ - ε) (t₀ + ε) σ :=
  (contDiffAt_law m₁ m₂ hf₁ hf₂).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
    t₀

/-- **Newton's third law from momentum conservation.** Let `E` be complete. If momentum is
conserved along every motion of the two bodies, then in every state `s` at which both force laws
are continuously differentiable the force on the first body is minus the force on the second. -/
theorem third_law_of_momentumConserved [CompleteSpace E] {m₁ m₂ : ℝ} {f₁ f₂ : TwoBody E → E}
    (hcons : MomentumConserved m₁ m₂ f₁ f₂) {s : TwoBody E}
    (hf₁ : ContDiffAt ℝ 1 f₁ s) (hf₂ : ContDiffAt ℝ 1 f₂ s) : f₁ s = -f₂ s := by
  obtain ⟨σ, hσ0, ε, hε, hσ⟩ := exists_motion_through m₁ m₂ hf₁ hf₂ 0
  have h0 : (0 : ℝ) ∈ Set.Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  have key := forces_opposite_along_motion hσ (hcons _ _ σ hσ) h0
  rwa [hσ0] at key

/-- **Momentum conservation from Newton's third law.** If in every state the force on the first
body is minus the force on the second, then momentum is conserved along every motion. -/
theorem momentumConserved_of_third_law {m₁ m₂ : ℝ} {f₁ f₂ : TwoBody E → E}
    (h3 : ∀ s, f₁ s = -f₂ s) : MomentumConserved m₁ m₂ f₁ f₂ := by
  intro a b σ hσ
  have h₂ : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun τ => (σ τ).2.2) (-f₁ (σ t)) t := fun t ht => by
    rw [h3 (σ t), neg_neg]
    exact (hasDerivAt_momenta hσ ht).2
  exact conserved_of_opposite_forces (F := fun t => f₁ (σ t))
    (fun t ht => (hasDerivAt_momenta hσ ht).1) h₂

/-- **S-0053 for force laws.** Let `E` be complete and let both force laws be continuously
differentiable. Momentum is conserved along every motion of the two bodies exactly when in every
state the force on the first body is minus the force on the second. -/
theorem third_law_iff_momentumConserved [CompleteSpace E] {m₁ m₂ : ℝ} {f₁ f₂ : TwoBody E → E}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) :
    MomentumConserved m₁ m₂ f₁ f₂ ↔ ∀ s, f₁ s = -f₂ s :=
  ⟨fun hcons _ => third_law_of_momentumConserved hcons hf₁.contDiffAt hf₂.contDiffAt,
    momentumConserved_of_third_law⟩

end ForceLaws

/-! ## Many bodies with two-body forces -/

section ManyBodies

/-- The two bodies of a two-body state exchanged. -/
def swap {E : Type*} (s : TwoBody E) : TwoBody E := ((s.1.2, s.1.1), (s.2.2, s.2.1))

/-- The two-body state of the bodies `i` and `j`, read off a state `s` of all the bodies, which
gives the position and the momentum of each. -/
def pair {E ι : Type*} (s : ι → E × E) (i j : ι) : TwoBody E :=
  (((s i).1, (s j).1), ((s i).2, (s j).2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exchanging the two bodies is continuously differentiable. -/
theorem contDiff_swap : ContDiff ℝ 1 (swap : TwoBody E → TwoBody E) :=
  (contDiff_fst.snd.prodMk contDiff_fst.fst).prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst)

/-! From here on the bodies are indexed by a finite type `ι`. Positions and momenta take values in
a real normed space `E`, and the masses `m i` are real numbers with no sign condition. -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The force on body `i` in the state `s` of all the bodies under two-body forces: the sum of the
forces on it due to the other bodies. `F i j` gives the force on body `i` due to body `j` as a
function of the two-body state of `i` and `j`. -/
def netForce (F : ι → ι → TwoBody E → E) (s : ι → E × E) (i : ι) : E :=
  ∑ j, if j = i then 0 else F i j (pair s i j)

/-- `x`, `p` are a motion of the bodies `ι` with masses `m` on the open time interval `(a, b)`:
`x i` and `p i` are the position and the momentum of body `i` as functions of time; at every
instant of the interval the position of body `i` changes at the velocity `(m i)⁻¹ pᵢ` and its
momentum changes at the force on it. -/
def IsMotionN (m : ι → ℝ) (F : ι → ι → TwoBody E → E) (a b : ℝ) (x p : ι → ℝ → E) : Prop :=
  ∀ t ∈ Set.Ioo a b, ∀ i, HasDerivAt (x i) ((m i)⁻¹ • p i t) t ∧
    HasDerivAt (p i) (netForce F (fun l => (x l t, p l t)) i) t

/-- If in every state the forces on all the bodies sum to zero, then along every motion of all the
bodies the summed momentum is the same at any two instants. -/
theorem conservedN_of_total_force_zero {m : ι → ℝ} {F : ι → ι → TwoBody E → E}
    (h0 : ∀ s : ι → E × E, ∑ i, netForce F s i = 0) {a b : ℝ} {x p : ι → ℝ → E}
    (hσ : IsMotionN m F a b x p) :
    ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, ∑ i, p i s = ∑ i, p i t := by
  have hd : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun τ => ∑ i, p i τ) 0 t := fun t ht => by
    rw [← h0 fun l => (x l t, p l t)]
    exact HasDerivAt.fun_sum fun i _ => (hσ t ht i).2
  intro s hs t ht
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun τ => ∑ i, p i τ) isPreconnected_Ioo
    (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ => (hd τ hτ).deriv) hs ht

/-- If for every two different bodies the force on the one due to the other is minus the force on
the other due to the one, then in every state the forces on all the bodies sum to zero. -/
theorem total_force_zero_of_third_law {F : ι → ι → TwoBody E → E}
    (h3 : ∀ i j, i ≠ j → ∀ s, F i j s = -F j i (swap s)) (s : ι → E × E) :
    ∑ i, netForce F s i = 0 := by
  have hanti : ∀ i j : ι, (if j = i then (0 : E) else F i j (pair s i j)) =
      -(if i = j then (0 : E) else F j i (pair s j i)) := by
    intro i j
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij.symm, neg_zero]
    · rw [if_neg hij, if_neg (Ne.symm hij), h3 i j hij (pair s i j)]
      rfl
  have hS : ∑ i, netForce F s i = -∑ i, netForce F s i := by
    calc ∑ i, netForce F s i
        = ∑ i, ∑ j, -(if i = j then (0 : E) else F j i (pair s j i)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hanti i j
      _ = -∑ i, ∑ j, (if i = j then (0 : E) else F j i (pair s j i)) := by
          simp only [Finset.sum_neg_distrib]
      _ = -∑ i, netForce F s i := by rw [Finset.sum_comm]; rfl
  have h2 : (2 : ℝ) • ∑ i, netForce F s i = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hS]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **S-0053 for many bodies with two-body forces.** Let `E` be complete and let all the two-body
force laws be continuously differentiable. Suppose that every two different bodies `i`, `j`, taken
alone as a two-body system with the force laws `F i j` and `F j i`, conserve their summed momentum
along every motion. Then for every two different bodies the force on the one due to the other is
minus the force on the other due to the one, in every state; and along every motion of all the
bodies together the summed momentum is the same at any two instants. -/
theorem third_law_many_bodies [CompleteSpace E] {m : ι → ℝ} {F : ι → ι → TwoBody E → E}
    (hF : ∀ i j, ContDiff ℝ 1 (F i j))
    (hpair : ∀ i j, i ≠ j →
      MomentumConserved (m i) (m j) (F i j) (fun s => F j i (swap s))) :
    (∀ i j, i ≠ j → ∀ s, F i j s = -F j i (swap s)) ∧
      ∀ (a b : ℝ) (x p : ι → ℝ → E), IsMotionN m F a b x p →
        ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, ∑ i, p i s = ∑ i, p i t := by
  have h3 : ∀ i j, i ≠ j → ∀ s, F i j s = -F j i (swap s) := fun i j hij s =>
    third_law_of_momentumConserved (hpair i j hij) (hF i j).contDiffAt
      ((hF j i).comp contDiff_swap).contDiffAt
  exact ⟨h3, fun _ _ _ _ hσ =>
    conservedN_of_total_force_zero (total_force_zero_of_third_law h3) hσ⟩

end ManyBodies

/-! ## Conservation of the total alone is not enough -/

section Counterexample

/-- Three bodies on a line. Body `0` feels from body `1` a force equal to its own position and from
body `2` the opposite force; there are no other forces. -/
def cexF (i j : Fin 3) (s : TwoBody ℝ) : ℝ :=
  (if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 2 then -1 else 0) * s.1.1

/-- **Conservation of the total momentum of many bodies does not give the third law.** For the
three bodies of `cexF`, with any masses: along every motion of the three bodies the summed momentum
is the same at any two instants; yet the force on body `0` due to body `1` is not minus the force
on body `1` due to body `0`; and bodies `0` and `1` taken alone do not conserve their summed
momentum. -/
theorem total_conservation_not_enough (m : Fin 3 → ℝ) :
    (∀ (a b : ℝ) (x p : Fin 3 → ℝ → ℝ), IsMotionN m cexF a b x p →
        ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, ∑ i, p i s = ∑ i, p i t) ∧
      cexF 0 1 ((1, 0), (0, 0)) ≠ -cexF 1 0 (swap ((1, 0), (0, 0))) ∧
      ¬ MomentumConserved (m 0) (m 1) (cexF 0 1) (fun s => cexF 1 0 (swap s)) := by
  have hne : cexF 0 1 ((1, 0), (0, 0)) ≠ -cexF 1 0 (swap ((1, 0), (0, 0))) := by
    simp [cexF, swap]
  have hsmooth : ∀ i j : Fin 3, ContDiff ℝ 1 (cexF i j) := fun i j =>
    contDiff_const.mul contDiff_fst.fst
  refine ⟨fun a b x p hσ => conservedN_of_total_force_zero (fun s => ?_) hσ, hne, fun hcons => ?_⟩
  · simp [netForce, cexF, pair, Fin.sum_univ_three]
  · exact hne (third_law_of_momentumConserved hcons (hsmooth 0 1).contDiffAt
      ((hsmooth 1 0).comp contDiff_swap).contDiffAt)

end Counterexample

/-! ## A meeting rule that is the same everywhere -/

section Meeting

/-! In this section the axes of the lattice are indexed by a finite type `ι`, a record of two bodies
is a complex function of their joint place, and wave vectors are real vectors `ι → ℝ`. -/

/-- The joint place of two bodies on the lattice with axes `ι`: one site for each body. The tick is
one of the axes. -/
abbrev Places (ι : Type*) : Type _ := (ι → ℤ) × (ι → ℤ)

section Shift

variable {ι : Type*} [DecidableEq ι]

/-- One unit along the axis `a` for both bodies. -/
def unit (a : ι) : Places ι := (Pi.single a 1, Pi.single a 1)

/-- The record `ψ` of two bodies after a joint move of both by one unit along the axis `a`. -/
def shift (a : ι) (ψ : Places ι → ℂ) : Places ι → ℂ := fun x => ψ (x + unit a)

/-- A joint move acts term by term on a finite sum of scaled records. -/
theorem shift_sum_smul {α : Type*} (a : ι) (J : Finset α) (c : α → ℂ) (φ : α → Places ι → ℂ) :
    shift a (∑ j ∈ J, c j • φ j) = ∑ j ∈ J, c j • shift a (φ j) := by
  funext x
  simp only [shift, Finset.sum_apply, Pi.smul_apply]

end Shift

section Waves

variable {ι : Type*} [Fintype ι]

/-- The phase at the joint place `x` of the pair of body waves with wave vectors `k₁`, `k₂`. -/
def phase (k₁ k₂ : ι → ℝ) (x : Places ι) : ℝ := ∑ a, (k₁ a * x.1 a + k₂ a * x.2 a)

/-- The pair of body waves with wave vectors `k₁`, `k₂`. -/
noncomputable def wave (k₁ k₂ : ι → ℝ) (x : Places ι) : ℂ :=
  Complex.exp (Complex.I * (phase k₁ k₂ x : ℂ))

/-- The phase is additive in the joint place. -/
theorem phase_add (k₁ k₂ : ι → ℝ) (x y : Places ι) :
    phase k₁ k₂ (x + y) = phase k₁ k₂ x + phase k₁ k₂ y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, mul_add,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- A pair of body waves at a sum of joint places is the product of its values. -/
theorem wave_add (k₁ k₂ : ι → ℝ) (x y : Places ι) :
    wave k₁ k₂ (x + y) = wave k₁ k₂ x * wave k₁ k₂ y := by
  rw [wave, wave, wave, phase_add, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- A pair of body waves is `1` at the zero joint place. -/
theorem wave_zero (k₁ k₂ : ι → ℝ) : wave k₁ k₂ 0 = 1 := by
  simp [wave, phase]

/-- A pair of body waves as a character of the joint places. -/
noncomputable def waveHom (k₁ k₂ : ι → ℝ) : Multiplicative (Places ι) →* ℂ where
  toFun g := wave k₁ k₂ (Multiplicative.toAdd g)
  map_one' := wave_zero k₁ k₂
  map_mul' g h := wave_add k₁ k₂ (Multiplicative.toAdd g) (Multiplicative.toAdd h)

end Waves

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The phase at one unit along the axis `a` for both bodies is the summed wave number along
`a`. -/
theorem phase_unit (k₁ k₂ : ι → ℝ) (a : ι) : phase k₁ k₂ (unit a) = k₁ a + k₂ a := by
  simp [phase, unit, Pi.single_apply, Finset.sum_add_distrib]

/-- A joint move by one unit along the axis `a` multiplies a pair of body waves by the number
`wave k₁ k₂ (unit a)`. -/
theorem shift_wave (k₁ k₂ : ι → ℝ) (a : ι) :
    shift a (wave k₁ k₂) = wave k₁ k₂ (unit a) • wave k₁ k₂ := by
  funext x
  show wave k₁ k₂ (x + unit a) = wave k₁ k₂ (unit a) * wave k₁ k₂ x
  rw [wave_add, mul_comm]

/-- Wave vectors on the lattice are defined only up to whole turns: adding one whole turn along the
axis `a` to the wave vector of the first body gives the same pair of body waves. So the same record
is listed by wave vectors whose sums differ by a whole turn, and an exact statement about the
summed wave vector needs the long-wave bound. -/
theorem wave_add_whole_turn (k₁ k₂ : ι → ℝ) (a : ι) :
    wave (k₁ + Pi.single a (2 * Real.pi)) k₂ = wave k₁ k₂ := by
  funext x
  have hsum : ∑ b, (Pi.single a (2 * Real.pi) : ι → ℝ) b * (x.1 b : ℝ) =
      2 * Real.pi * (x.1 a : ℝ) := by
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
      (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same]
  have hphase : phase (k₁ + Pi.single a (2 * Real.pi)) k₂ x =
      phase k₁ k₂ x + 2 * Real.pi * (x.1 a : ℝ) := by
    rw [← hsum, phase, phase, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [Pi.add_apply]; ring
  have hturn : Complex.I * ((2 * Real.pi * (x.1 a : ℝ) : ℝ) : ℂ) =
      (x.1 a : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [wave, wave, hphase, Complex.ofReal_add, mul_add, Complex.exp_add, hturn,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The meeting keeps the summed wave vector up to whole turns.** Let `M` be a meeting rule on
the records of two bodies that scales with the records (`M (z • ψ) = z • M ψ`) and is the same
after a joint move of both bodies by one unit along each axis (`M (shift a ψ) = shift a (M ψ)`).
Let its result on the pair of body waves `k₁`, `k₂` be a finite sum of pairs of body waves
`κ₁ j`, `κ₂ j` with coefficients `c j`, the listed pairs being different as records. Then for every
listed pair `j` with `c j ≠ 0` and every axis `a`, the summed wave number `κ₁ j a + κ₂ j a` differs
from `k₁ a + k₂ a` by an integer number of whole turns. -/
theorem meeting_keeps_sum_mod_turn {α : Type*} (M : (Places ι → ℂ) → (Places ι → ℂ))
    (hscale : ∀ (z : ℂ) (ψ : Places ι → ℂ), M (z • ψ) = z • M ψ)
    (hshift : ∀ (a : ι) (ψ : Places ι → ℂ), M (shift a ψ) = shift a (M ψ))
    {k₁ k₂ : ι → ℝ} {J : Finset α} {c : α → ℂ} {κ₁ κ₂ : α → ι → ℝ}
    (hres : M (wave k₁ k₂) = ∑ j ∈ J, c j • wave (κ₁ j) (κ₂ j))
    (hdist : ∀ i ∈ J, ∀ j ∈ J, wave (κ₁ i) (κ₂ i) = wave (κ₁ j) (κ₂ j) → i = j)
    {j : α} (hj : j ∈ J) (hc : c j ≠ 0) (a : ι) :
    ∃ n : ℤ, (κ₁ j a + κ₂ j a) - (k₁ a + k₂ a) = n * (2 * Real.pi) := by
  -- the two ways of moving the result
  have hA : M (shift a (wave k₁ k₂)) =
      wave k₁ k₂ (unit a) • ∑ i ∈ J, c i • wave (κ₁ i) (κ₂ i) := by
    rw [shift_wave, hscale, hres]
  have hB : M (shift a (wave k₁ k₂)) =
      ∑ i ∈ J, c i • (wave (κ₁ i) (κ₂ i) (unit a) • wave (κ₁ i) (κ₂ i)) := by
    rw [hshift, hres, shift_sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [shift_wave]
  have h1 : ∀ x : Places ι, ∑ i ∈ J,
      c i * (wave k₁ k₂ (unit a) - wave (κ₁ i) (κ₂ i) (unit a)) * wave (κ₁ i) (κ₂ i) x = 0 := by
    intro x
    have hx := congrFun (hA.symm.trans hB) x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hx
    calc ∑ i ∈ J, c i * (wave k₁ k₂ (unit a) - wave (κ₁ i) (κ₂ i) (unit a)) *
          wave (κ₁ i) (κ₂ i) x
        = wave k₁ k₂ (unit a) * ∑ i ∈ J, c i * wave (κ₁ i) (κ₂ i) x -
            ∑ i ∈ J, c i * (wave (κ₁ i) (κ₂ i) (unit a) * wave (κ₁ i) (κ₂ i) x) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hx, sub_self]
  -- different pairs of body waves are linearly independent
  have hinj : Function.Injective fun i : J => waveHom (κ₁ i) (κ₂ i) := fun i i' h =>
    Subtype.ext (hdist i i.2 i' i'.2
      (funext fun x => DFunLike.congr_fun h (Multiplicative.ofAdd x)))
  have hli := (linearIndependent_monoidHom (Multiplicative (Places ι)) ℂ).comp _ hinj
  have hzero := Fintype.linearIndependent_iff.mp hli
    (fun i : J => c i * (wave k₁ k₂ (unit a) - wave (κ₁ i) (κ₂ i) (unit a)))
    (funext fun g => by
      rw [Finset.sum_apply]
      exact (Finset.sum_coe_sort J fun i =>
        c i * (wave k₁ k₂ (unit a) - wave (κ₁ i) (κ₂ i) (unit a)) *
          wave (κ₁ i) (κ₂ i) (Multiplicative.toAdd g)).trans (h1 (Multiplicative.toAdd g)))
    ⟨j, hj⟩
  have heq : wave (κ₁ j) (κ₂ j) (unit a) = wave k₁ k₂ (unit a) :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hc)).symm
  rw [wave, wave, phase_unit, phase_unit] at heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  refine ⟨n, ?_⟩
  have hC : (((κ₁ j a + κ₂ j a) - (k₁ a + k₂ a) : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
    refine mul_left_cancel₀ Complex.I_ne_zero ?_
    push_cast at hn ⊢
    linear_combination hn
  exact_mod_cast hC

/-- **Pushes equal and opposite at long waves.** Under the hypotheses of
`meeting_keeps_sum_mod_turn`, if moreover along the axis `a` the summed wave number of the listed
pair `j` differs from that of the incoming pair by less than one whole turn, then along `a` what the
wave vector of the one body gains the wave vector of the other loses:
`κ₁ j a - k₁ a = -(κ₂ j a - k₂ a)`. -/
theorem meeting_pushes_opposite {α : Type*} (M : (Places ι → ℂ) → (Places ι → ℂ))
    (hscale : ∀ (z : ℂ) (ψ : Places ι → ℂ), M (z • ψ) = z • M ψ)
    (hshift : ∀ (a : ι) (ψ : Places ι → ℂ), M (shift a ψ) = shift a (M ψ))
    {k₁ k₂ : ι → ℝ} {J : Finset α} {c : α → ℂ} {κ₁ κ₂ : α → ι → ℝ}
    (hres : M (wave k₁ k₂) = ∑ j ∈ J, c j • wave (κ₁ j) (κ₂ j))
    (hdist : ∀ i ∈ J, ∀ j ∈ J, wave (κ₁ i) (κ₂ i) = wave (κ₁ j) (κ₂ j) → i = j)
    {j : α} (hj : j ∈ J) (hc : c j ≠ 0) (a : ι)
    (hlong : |(κ₁ j a + κ₂ j a) - (k₁ a + k₂ a)| < 2 * Real.pi) :
    κ₁ j a - k₁ a = -(κ₂ j a - k₂ a) := by
  obtain ⟨n, hn⟩ := meeting_keeps_sum_mod_turn M hscale hshift hres hdist hj hc a
  linarith [eq_zero_of_whole_turns hn hlong]

end Meeting

end W46_S0053

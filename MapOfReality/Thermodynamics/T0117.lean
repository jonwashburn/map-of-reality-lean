import Mathlib

/-!
# The BBGKY hierarchy of reduced distribution functions

Catalog statement T-0117: "Derive the BBGKY hierarchy of reduced distribution functions from
Liouville's equation."

Everything below is proved from the definitions in this file and Mathlib. The hierarchy is named
after Bogoliubov, Born, Green, Kirkwood and Yvon.

## Setting

* Each body has a position and a momentum in a finite dimensional real inner product space `E`
  with its volume; physical space is the case of dimension three. A phase point of `s` kept bodies
  and `k` further bodies is a pair `(a, b)` with `a : Fin s → E × E` and `b : Fin k → E × E`.
* All bodies are identical: one mass `m`, one outer force `G` and one pair force `F`. Body `i` at
  position `x_i` with momentum `p_i` moves with velocity `p_i / m` and feels the force
  `G x_i + ∑ F (x_i - x_l)`, the sum over all other bodies. `fieldA` and `fieldB` are this
  phase-space velocity for the kept and for the further bodies, `fieldS` the same law for the
  kept bodies on their own.
* `Liouville m G F ρ t z` is Liouville's equation `∂ₜ ρ + Dρ · X = 0` at time `t` and phase point
  `z`, with `X` the phase-space velocity of all `s + k` bodies.
* `marginal ρ a` is the reduced distribution function of the kept bodies: the integral of the
  density over the phase points of the further bodies. `marginalNext ρ j a y` keeps, in addition,
  the further body `j` at the phase point `y`; for `j = 0` it is the reduced distribution function
  of `s + 1` bodies (`marginalNext_zero_eq_marginal_resplit`).
* `Envelope` is the decay hypothesis: near the time and the kept configuration considered, the
  density and its derivative, weighted by the size of the phase-space velocity, are dominated by
  one integrable function of the further bodies.
* `BoundedSupport ρ t₀` says that near the time `t₀` the density vanishes unless the phase point
  of every body lies in one ball.

## Main results

1. `integral_streaming_eq_zero`, `integral_force_eq_zero`, `integral_fieldB_eq_zero`: the
   streaming of an integrated body and the force on it are boundary terms; their integrals vanish.
2. `hasDerivAt_marginal_time`, `hasFDerivAt_marginal`, `fderiv_marginal_apply`: under the decay
   hypothesis the reduced distribution function is differentiable in time and in the kept
   variables, and its derivatives are the integrals of the derivatives of the density.
3. `bbgky_first_form`, `bbgky_next`: for any number of kept and further bodies, the time
   derivative of the reduced distribution function of the kept bodies is minus its own Liouville
   flow minus, for every kept body `i` and further body `j`, the force of `j` on `i` averaged over
   the reduced distribution function of the kept bodies and body `j`. No symmetry is assumed.
4. `bbgky`: for a density that is unchanged when the further bodies exchange their labels, the
   pair term is `N - s` times the term of one further body: the hierarchy equation linking the
   `s`-body function to the `(s + 1)`-body function, for every `s < N`.
5. `envelope_of_bounded_support`, `bbgky_first_form_of_bounded_support`,
   `bbgky_next_of_bounded_support`, `bbgky_of_bounded_support`: for continuous forces and a
   density that is continuously differentiable and of bounded support, the decay hypothesis is
   derived, so the hierarchy follows from Liouville's equation alone.
6. `marginal_eq_integral_marginalNext`: integrating the `(s + 1)`-body function over the extra
   body gives back the `s`-body function.

## Scope

The solutions are classical: differentiable in phase space near the time considered, with
Liouville's equation holding at every phase point. The general theorems ask for the decay
hypothesis `Envelope`; it is derived here only for densities of bounded support. The symmetry of
the density under exchange of the further bodies is asked at the time considered; that a
symmetric start stays symmetric is not proved here. Existence of solutions of Liouville's equation
is not treated. The pair force depends on the relative position only and the outer force on the
position only; forces that depend on momentum are outside these statements.
-/

namespace W48_T0117

open MeasureTheory Metric Filter Topology

/-! ## Phase-space velocity, Liouville's equation and reduced distribution functions -/

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Phase-space velocity of the `s` kept bodies inside the full system of `s + k` bodies. Body `i`
has position `(a i).1` and momentum `(a i).2`; it moves with velocity `p / m` and feels the outer
force `G`, the pair forces `F` of the other kept bodies and the pair forces of the `k` further
bodies. -/
noncomputable def fieldA (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E) (b : Fin k → E × E) :
    Fin s → E × E := fun i =>
  (m⁻¹ • (a i).2,
    G (a i).1 + (∑ l ∈ Finset.univ.erase i, F ((a i).1 - (a l).1)) + ∑ j, F ((a i).1 - (b j).1))

/-- Phase-space velocity of the `k` further bodies inside the full system. -/
noncomputable def fieldB (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E) (b : Fin k → E × E) :
    Fin k → E × E := fun j =>
  (m⁻¹ • (b j).2,
    G (b j).1 + (∑ l ∈ Finset.univ.erase j, F ((b j).1 - (b l).1)) + ∑ i, F ((b j).1 - (a i).1))

/-- Phase-space velocity of `s` bodies on their own: the same law of motion with no further
bodies. -/
noncomputable def fieldS (m : ℝ) (G F : E → E) {s : ℕ} (a : Fin s → E × E) : Fin s → E × E := fun i =>
  (m⁻¹ • (a i).2, G (a i).1 + ∑ l ∈ Finset.univ.erase i, F ((a i).1 - (a l).1))

/-- **Liouville's equation** at time `t` and phase point `z = (a, b)` for the density `ρ` of
`s + k` bodies: `∂ₜ ρ + Dρ · X = 0`, with `X` the phase-space velocity of all the bodies. -/
def Liouville (m : ℝ) (G F : E → E) {s k : ℕ}
    (ρ : ℝ → (Fin s → E × E) × (Fin k → E × E) → ℝ) (t : ℝ)
    (z : (Fin s → E × E) × (Fin k → E × E)) : Prop :=
  HasDerivAt (fun τ => ρ τ z)
    (-(fderiv ℝ (ρ t) z (fieldA m G F z.1 z.2, fieldB m G F z.1 z.2))) t

/-- Size of the phase-space velocity, counted term by term: speeds, outer forces and every pair
force. -/
noncomputable def weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E) (b : Fin k → E × E) : ℝ :=
  1 + (∑ i, (‖m⁻¹ • (a i).2‖ + ‖G (a i).1‖
        + (∑ l ∈ Finset.univ.erase i, ‖F ((a i).1 - (a l).1)‖) + ∑ j, ‖F ((a i).1 - (b j).1)‖))
    + ∑ j, (‖m⁻¹ • (b j).2‖ + ‖G (b j).1‖
        + (∑ l ∈ Finset.univ.erase j, ‖F ((b j).1 - (b l).1)‖) + ∑ i, ‖F ((b j).1 - (a i).1)‖)

end Fields

section Marginal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The reduced distribution function of the `s` kept bodies: the density integrated over the
phase points of the `k` further bodies. -/
noncomputable def marginal {s k : ℕ} (ρ : (Fin s → E × E) × (Fin k → E × E) → ℝ)
    (a : Fin s → E × E) : ℝ := ∫ b, ρ (a, b)

/-- Decay hypothesis: near the time `t₀` and the kept configuration `a₀`, the density and its
derivative, weighted by the size of the phase-space velocity, are dominated by one integrable
function of the further bodies. -/
def Envelope (m : ℝ) (G F : E → E) {s k : ℕ}
    (ρ : ℝ → (Fin s → E × E) × (Fin k → E × E) → ℝ) (t₀ : ℝ) (a₀ : Fin s → E × E) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ g : (Fin k → E × E) → ℝ, Integrable g ∧
    ∀ t ∈ ball t₀ ε, ∀ a ∈ ball a₀ ε, ∀ b,
      (|ρ t (a, b)| + ‖fderiv ℝ (ρ t) (a, b)‖) * weight m G F a b ≤ g b

end Marginal

/-! ## Size of the phase-space velocity and its splitting -/

section SingleSum

variable {E : Type*} [NormedAddCommGroup E]

/-- The sum over the kept bodies of the pair forces from the further bodies, each placed in the
momentum slot of its body, is the family of the summed forces. -/
theorem sum_single_cross (F : E → E) {s k : ℕ} (a : Fin s → E × E) (b : Fin k → E × E) :
    (∑ i, ∑ j, (Pi.single i ((0 : E), F ((a i).1 - (b j).1)) : Fin s → E × E))
      = fun i => ((0 : E), ∑ j, F ((a i).1 - (b j).1)) := by
  funext i'
  rw [Finset.sum_apply, Finset.sum_eq_single i']
  · rw [Finset.sum_apply]
    simp only [Pi.single_eq_same]
    exact Prod.ext (by rw [Prod.fst_sum]; exact Finset.sum_const_zero) (Prod.snd_sum)
  · intro i _ hne
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => Pi.single_eq_of_ne hne.symm _
  · intro h
    exact absurd (Finset.mem_univ i') h

end SingleSum

section NormBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The share of the weight that belongs to the kept body `i`. -/
noncomputable def termA (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) (i : Fin s) : ℝ :=
  ‖m⁻¹ • (a i).2‖ + ‖G (a i).1‖
    + (∑ l ∈ Finset.univ.erase i, ‖F ((a i).1 - (a l).1)‖) + ∑ j, ‖F ((a i).1 - (b j).1)‖

/-- The share of the weight that belongs to the further body `j`. -/
noncomputable def termB (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) (j : Fin k) : ℝ :=
  ‖m⁻¹ • (b j).2‖ + ‖G (b j).1‖
    + (∑ l ∈ Finset.univ.erase j, ‖F ((b j).1 - (b l).1)‖) + ∑ i, ‖F ((b j).1 - (a i).1)‖

theorem weight_eq (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E) (b : Fin k → E × E) :
    weight m G F a b = 1 + (∑ i, termA m G F a b i) + ∑ j, termB m G F a b j := rfl

theorem termA_nonneg (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E) (b : Fin k → E × E)
    (i : Fin s) : 0 ≤ termA m G F a b i := by
  have h1 : 0 ≤ ∑ l ∈ Finset.univ.erase i, ‖F ((a i).1 - (a l).1)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : 0 ≤ ∑ j, ‖F ((a i).1 - (b j).1)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h3 := norm_nonneg (m⁻¹ • (a i).2)
  have h4 := norm_nonneg (G (a i).1)
  unfold termA
  linarith

theorem termB_nonneg (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E) (b : Fin k → E × E)
    (j : Fin k) : 0 ≤ termB m G F a b j := by
  have h1 : 0 ≤ ∑ l ∈ Finset.univ.erase j, ‖F ((b j).1 - (b l).1)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : 0 ≤ ∑ i, ‖F ((b j).1 - (a i).1)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h3 := norm_nonneg (m⁻¹ • (b j).2)
  have h4 := norm_nonneg (G (b j).1)
  unfold termB
  linarith

/-- The weight is at least one. -/
theorem one_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) : 1 ≤ weight m G F a b := by
  have h1 : 0 ≤ ∑ i, termA m G F a b i := Finset.sum_nonneg fun i _ => termA_nonneg m G F a b i
  have h2 : 0 ≤ ∑ j, termB m G F a b j := Finset.sum_nonneg fun j _ => termB_nonneg m G F a b j
  rw [weight_eq]
  linarith

theorem termA_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) (i : Fin s) : termA m G F a b i ≤ weight m G F a b := by
  have h1 : termA m G F a b i ≤ ∑ i', termA m G F a b i' :=
    Finset.single_le_sum (f := fun i' => termA m G F a b i')
      (fun i' _ => termA_nonneg m G F a b i') (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ j, termB m G F a b j := Finset.sum_nonneg fun j _ => termB_nonneg m G F a b j
  rw [weight_eq]
  linarith

theorem termB_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) (j : Fin k) : termB m G F a b j ≤ weight m G F a b := by
  have h1 : termB m G F a b j ≤ ∑ j', termB m G F a b j' :=
    Finset.single_le_sum (f := fun j' => termB m G F a b j')
      (fun j' _ => termB_nonneg m G F a b j') (Finset.mem_univ j)
  have h2 : 0 ≤ ∑ i, termA m G F a b i := Finset.sum_nonneg fun i _ => termA_nonneg m G F a b i
  rw [weight_eq]
  linarith

/-- One pair force between a kept body and a further body is at most the weight. -/
theorem norm_cross_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) (i : Fin s) (j : Fin k) :
    ‖F ((a i).1 - (b j).1)‖ ≤ weight m G F a b := by
  have h1 : ‖F ((a i).1 - (b j).1)‖ ≤ ∑ j', ‖F ((a i).1 - (b j').1)‖ :=
    Finset.single_le_sum (f := fun j' => ‖F ((a i).1 - (b j').1)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h2 : 0 ≤ ∑ l ∈ Finset.univ.erase i, ‖F ((a i).1 - (a l).1)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h3 := norm_nonneg (m⁻¹ • (a i).2)
  have h4 := norm_nonneg (G (a i).1)
  have h5 : ‖F ((a i).1 - (b j).1)‖ ≤ termA m G F a b i := by
    unfold termA
    linarith
  exact h5.trans (termA_le_weight m G F a b i)

/-- The force on a kept body from the outer force and the other kept bodies is at most the
weight. -/
theorem norm_forceS_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) (i : Fin s) :
    ‖G (a i).1 + ∑ l ∈ Finset.univ.erase i, F ((a i).1 - (a l).1)‖ ≤ weight m G F a b := by
  have h1 := norm_add_le (G (a i).1) (∑ l ∈ Finset.univ.erase i, F ((a i).1 - (a l).1))
  have h2 := norm_sum_le (Finset.univ.erase i) fun l => F ((a i).1 - (a l).1)
  have h3 : 0 ≤ ∑ j, ‖F ((a i).1 - (b j).1)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 := norm_nonneg (m⁻¹ • (a i).2)
  have h5 : ‖G (a i).1 + ∑ l ∈ Finset.univ.erase i, F ((a i).1 - (a l).1)‖
      ≤ termA m G F a b i := by
    unfold termA
    linarith
  exact h5.trans (termA_le_weight m G F a b i)

/-- The speed of a kept body is at most the weight. -/
theorem norm_speedA_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) (i : Fin s) : ‖m⁻¹ • (a i).2‖ ≤ weight m G F a b := by
  have h1 : 0 ≤ ∑ l ∈ Finset.univ.erase i, ‖F ((a i).1 - (a l).1)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : 0 ≤ ∑ j, ‖F ((a i).1 - (b j).1)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 := norm_nonneg (G (a i).1)
  have h5 : ‖m⁻¹ • (a i).2‖ ≤ termA m G F a b i := by
    unfold termA
    linarith
  exact h5.trans (termA_le_weight m G F a b i)

/-- The speed of a further body is at most the weight. -/
theorem norm_speedB_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) (j : Fin k) : ‖m⁻¹ • (b j).2‖ ≤ weight m G F a b := by
  have h1 : 0 ≤ ∑ l ∈ Finset.univ.erase j, ‖F ((b j).1 - (b l).1)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : 0 ≤ ∑ i, ‖F ((b j).1 - (a i).1)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 := norm_nonneg (G (b j).1)
  have h5 : ‖m⁻¹ • (b j).2‖ ≤ termB m G F a b j := by
    unfold termB
    linarith
  exact h5.trans (termB_le_weight m G F a b j)

/-- The force on a further body is at most the weight. -/
theorem norm_forceB_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) (j : Fin k) : ‖(fieldB m G F a b j).2‖ ≤ weight m G F a b := by
  have h0 : (fieldB m G F a b j).2 = G (b j).1
      + (∑ l ∈ Finset.univ.erase j, F ((b j).1 - (b l).1)) + ∑ i, F ((b j).1 - (a i).1) := rfl
  have h1 := norm_add_le (G (b j).1 + ∑ l ∈ Finset.univ.erase j, F ((b j).1 - (b l).1))
    (∑ i, F ((b j).1 - (a i).1))
  have h2 := norm_add_le (G (b j).1) (∑ l ∈ Finset.univ.erase j, F ((b j).1 - (b l).1))
  have h3 := norm_sum_le (Finset.univ.erase j) fun l => F ((b j).1 - (b l).1)
  have h4 := norm_sum_le Finset.univ fun i => F ((b j).1 - (a i).1)
  have h5 := norm_nonneg (m⁻¹ • (b j).2)
  have h6 : ‖(fieldB m G F a b j).2‖ ≤ termB m G F a b j := by
    rw [h0]
    unfold termB
    linarith
  exact h6.trans (termB_le_weight m G F a b j)

/-- The force on a kept body is at most the weight. -/
theorem norm_forceA_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) (i : Fin s) : ‖(fieldA m G F a b i).2‖ ≤ weight m G F a b := by
  have h0 : (fieldA m G F a b i).2 = G (a i).1
      + (∑ l ∈ Finset.univ.erase i, F ((a i).1 - (a l).1)) + ∑ j, F ((a i).1 - (b j).1) := rfl
  have h1 := norm_add_le (G (a i).1 + ∑ l ∈ Finset.univ.erase i, F ((a i).1 - (a l).1))
    (∑ j, F ((a i).1 - (b j).1))
  have h2 := norm_add_le (G (a i).1) (∑ l ∈ Finset.univ.erase i, F ((a i).1 - (a l).1))
  have h3 := norm_sum_le (Finset.univ.erase i) fun l => F ((a i).1 - (a l).1)
  have h4 := norm_sum_le Finset.univ fun j => F ((a i).1 - (b j).1)
  have h5 := norm_nonneg (m⁻¹ • (a i).2)
  have h6 : ‖(fieldA m G F a b i).2‖ ≤ termA m G F a b i := by
    rw [h0]
    unfold termA
    linarith
  exact h6.trans (termA_le_weight m G F a b i)

/-- The velocity of the kept bodies on their own, placed in the kept slots, is at most the
weight. -/
theorem norm_fieldS_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) :
    ‖(fieldS m G F a, (0 : Fin k → E × E))‖ ≤ weight m G F a b := by
  have hw : 0 ≤ weight m G F a b := zero_le_one.trans (one_le_weight m G F a b)
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg hw).mpr fun i => ?_
  exact max_le (norm_speedA_le_weight m G F a b i) (norm_forceS_le_weight m G F a b i)

/-- One pair force placed in the momentum slot of a kept body is at most the weight. -/
theorem norm_crossVec_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) (i : Fin s) (j : Fin k) :
    ‖((Pi.single i ((0 : E), F ((a i).1 - (b j).1)) : Fin s → E × E), (0 : Fin k → E × E))‖
      ≤ weight m G F a b := by
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), Pi.norm_single, Prod.norm_mk,
    norm_zero, max_eq_right (norm_nonneg _)]
  exact norm_cross_le_weight m G F a b i j

/-- The streaming velocity of one further body is at most the weight. -/
theorem norm_streamVec_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) (j : Fin k) :
    ‖((0 : Fin s → E × E), (Pi.single j (m⁻¹ • (b j).2, (0 : E)) : Fin k → E × E))‖
      ≤ weight m G F a b := by
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), Pi.norm_single, Prod.norm_mk,
    norm_zero, max_eq_left (norm_nonneg _)]
  exact norm_speedB_le_weight m G F a b j

/-- The force on one further body, placed in its momentum slot, is at most the weight. -/
theorem norm_forceVec_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) (j : Fin k) :
    ‖((0 : Fin s → E × E),
        (Pi.single j ((0 : E), (fieldB m G F a b j).2) : Fin k → E × E))‖
      ≤ weight m G F a b := by
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), Pi.norm_single, Prod.norm_mk,
    norm_zero, max_eq_right (norm_nonneg _)]
  exact norm_forceB_le_weight m G F a b j

/-- The velocity of all further bodies is at most the weight. -/
theorem norm_fieldBVec_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) :
    ‖((0 : Fin s → E × E), fieldB m G F a b)‖ ≤ weight m G F a b := by
  have hw : 0 ≤ weight m G F a b := zero_le_one.trans (one_le_weight m G F a b)
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg hw).mpr fun j => ?_
  exact max_le (norm_speedB_le_weight m G F a b j) (norm_forceB_le_weight m G F a b j)

/-- The velocity of all kept bodies is at most the weight. -/
theorem norm_fieldAVec_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) :
    ‖(fieldA m G F a b, (0 : Fin k → E × E))‖ ≤ weight m G F a b := by
  have hw : 0 ≤ weight m G F a b := zero_le_one.trans (one_le_weight m G F a b)
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg hw).mpr fun i => ?_
  exact max_le (norm_speedA_le_weight m G F a b i) (norm_forceA_le_weight m G F a b i)

/-- The phase-space velocity of all the bodies is bounded in norm by the weight. -/
theorem norm_field_le_weight (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) : ‖(fieldA m G F a b, fieldB m G F a b)‖ ≤ weight m G F a b := by
  have hA := norm_fieldAVec_le_weight m G F a b
  have hB := norm_fieldBVec_le_weight m G F a b
  rw [Prod.norm_mk, norm_zero] at hA hB
  rw [Prod.norm_mk]
  exact max_le ((le_max_left _ _).trans hA) ((le_max_right _ _).trans hB)

/-- **Splitting of the phase-space velocity.** The velocity of all bodies is the velocity of the
kept bodies on their own, plus the pair forces of the further bodies on the kept ones, plus the
velocity of the further bodies. -/
theorem field_decomp (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E) (b : Fin k → E × E) :
    (fieldA m G F a b, fieldB m G F a b)
      = (fieldS m G F a, (0 : Fin k → E × E))
        + (∑ i, ∑ j, ((Pi.single i ((0 : E), F ((a i).1 - (b j).1)) : Fin s → E × E),
            (0 : Fin k → E × E)))
        + ((0 : Fin s → E × E), fieldB m G F a b) := by
  have hsum : (∑ i, ∑ j, ((Pi.single i ((0 : E), F ((a i).1 - (b j).1)) : Fin s → E × E),
      (0 : Fin k → E × E)))
      = ((fun i => ((0 : E), ∑ j, F ((a i).1 - (b j).1)) : Fin s → E × E),
        (0 : Fin k → E × E)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp only [Prod.fst_sum]
      exact sum_single_cross F a b
    · rw [Prod.snd_sum]
      simp only [Prod.snd_sum, Finset.sum_const_zero]
  rw [hsum]
  refine Prod.ext ?_ ?_
  · funext i
    simp only [Prod.fst_add, Pi.add_apply, fieldA, fieldS]
    exact Prod.ext (by simp) (by simp)
  · simp only [Prod.snd_add, add_zero, zero_add]

end NormBounds

/-! ## Differentiation of the reduced distribution function -/

section RealBounds

/-- If `(x + d) * w ≤ c` with `x` nonnegative and `w` at least one, then `d * w ≤ c`. -/
theorem ck_right_mul_le {x d w c : ℝ} (hx : 0 ≤ x) (hw : 1 ≤ w) (h : (x + d) * w ≤ c) :
    d * w ≤ c :=
  le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hx) (le_trans zero_le_one hw)) h

end RealBounds

section OperatorBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A functional applied to a vector of norm at most `w` is dominated by the envelope bound. -/
theorem ck_norm_apply_le (L : X →L[ℝ] ℝ) (v : X) {x w c : ℝ} (hx : 0 ≤ x) (hw : 1 ≤ w)
    (hv : ‖v‖ ≤ w) (h : (x + ‖L‖) * w ≤ c) : ‖L v‖ ≤ c :=
  le_trans (le_trans (L.le_opNorm v) (mul_le_mul_of_nonneg_left hv (norm_nonneg L)))
    (ck_right_mul_le hx hw h)

end OperatorBounds

section KeptVariables

/-- Restricting a functional on a product to the first factor does not increase its norm. -/
theorem ck_norm_comp_inl_le {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : (A × B) →L[ℝ] ℝ) :
    ‖L.comp (ContinuousLinearMap.inl ℝ A B)‖ ≤ ‖L‖ :=
  le_trans (L.opNorm_comp_le (ContinuousLinearMap.inl ℝ A B))
    (mul_le_of_le_one_right (norm_nonneg L) (ContinuousLinearMap.norm_inl_le_one ℝ A B))

/-- Restricting a functional on a product to the first factor is continuous in the functional. -/
theorem ck_continuous_comp_inl {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    Continuous (fun L : (A × B) →L[ℝ] ℝ => L.comp (ContinuousLinearMap.inl ℝ A B)) :=
  continuous_id.clm_comp continuous_const

/-- A continuous function on a product, with the first variable frozen, is measurable along a
measurable map into the second variable. -/
theorem ck_measurable_section {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace B] [OpensMeasurableSpace B] [MeasurableSpace C] (R : A × B → ℝ)
    (hR : Continuous R) (ι : C → B) (hι : Measurable ι) (a : A) :
    Measurable (fun c : C => R (a, ι c)) :=
  Measurable.comp (g := fun b : B => R (a, b)) (hR.comp (Continuous.prodMk_right a)).measurable hι

/-- The derivative of any function on a product, restricted to the first factor, is measurable
along a measurable map into the second variable. -/
theorem ck_measurable_fderiv_comp_inl {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace A] [MeasurableSpace B]
    [OpensMeasurableSpace (A × B)] [MeasurableSpace C] (R : A × B → ℝ) (ι : C → B)
    (hι : Measurable ι) (a : A) :
    Measurable (fun c : C => (fderiv ℝ R (a, ι c)).comp (ContinuousLinearMap.inl ℝ A B)) :=
  Measurable.comp (g := fun L : (A × B) →L[ℝ] ℝ => L.comp (ContinuousLinearMap.inl ℝ A B))
    (ck_continuous_comp_inl (A := A) (B := B)).measurable
    (Measurable.comp (g := fderiv ℝ R) (measurable_fderiv ℝ R) (measurable_const.prodMk hι))

/-- The derivative of any function on a product, applied to a measurable vector field, is
measurable along a measurable map into the second variable. -/
theorem ck_measurable_fderiv_apply {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace A] [MeasurableSpace B]
    [OpensMeasurableSpace (A × B)] [SecondCountableTopology (A × B)] [MeasurableSpace C]
    (R : A × B → ℝ) (ι : C → B) (hι : Measurable ι) (a : A) (V : C → A × B)
    (hVm : Measurable V) :
    Measurable (fun c : C => fderiv ℝ R (a, ι c) (V c)) :=
  ContinuousLinearMap.measurable_apply₂.comp
    ((Measurable.comp (g := fderiv ℝ R) (measurable_fderiv ℝ R)
      (measurable_const.prodMk hι)).prodMk hVm)

/-- A pointwise integrable bound on the function and its derivative makes the derivative restricted
to the first factor integrable. -/
theorem ck_integrable_fderiv_comp_inl {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace A]
    [MeasurableSpace B] [OpensMeasurableSpace (A × B)] [MeasurableSpace C] {μ : Measure C}
    (R : A × B → ℝ) (ι : C → B) (hι : Measurable ι) (a₀ : A) (g : C → ℝ) (hg : Integrable g μ)
    (hb : ∀ c, |R (a₀, ι c)| + ‖fderiv ℝ R (a₀, ι c)‖ ≤ g c) :
    Integrable (fun c : C => (fderiv ℝ R (a₀, ι c)).comp (ContinuousLinearMap.inl ℝ A B)) μ :=
  hg.mono' (ck_measurable_fderiv_comp_inl R ι hι a₀).aestronglyMeasurable
    (ae_of_all _ fun c => le_trans (ck_norm_comp_inl_le (fderiv ℝ R (a₀, ι c)))
      (le_trans (le_add_of_nonneg_left (abs_nonneg (R (a₀, ι c)))) (hb c)))

/-- Differentiation under the integral in the kept variables, along a measurable map into the
integrated variables. -/
theorem hasFDerivAt_integral_inl {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace C]
    {μ : Measure C} (R : A × B → ℝ) (hR : Differentiable ℝ R) (ι : C → B) (hι : Measurable ι)
    (a₀ : A) {ε : ℝ} (hε : 0 < ε) (g : C → ℝ) (hg : Integrable g μ)
    (hb : ∀ a ∈ ball a₀ ε, ∀ c, |R (a, ι c)| + ‖fderiv ℝ R (a, ι c)‖ ≤ g c) :
    HasFDerivAt (fun a => ∫ c, R (a, ι c) ∂μ)
      (∫ c, (fderiv ℝ R (a₀, ι c)).comp (ContinuousLinearMap.inl ℝ A B) ∂μ) a₀ := by
  haveI : SecondCountableTopologyEither A B := secondCountableTopologyEither_of_left A B
  have hF_meas : ∀ᶠ a in 𝓝 a₀, AEStronglyMeasurable (fun c : C => R (a, ι c)) μ :=
    Filter.Eventually.of_forall fun a =>
      (ck_measurable_section R hR.continuous ι hι a).aestronglyMeasurable
  have hF_int : Integrable (fun c : C => R (a₀, ι c)) μ :=
    hg.mono' (ck_measurable_section R hR.continuous ι hι a₀).aestronglyMeasurable
      (ae_of_all _ fun c => (Real.norm_eq_abs _).trans_le
        (le_trans (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ R (a₀, ι c))))
          (hb a₀ (mem_ball_self hε) c)))
  have hF'_meas : AEStronglyMeasurable
      (fun c : C => (fderiv ℝ R (a₀, ι c)).comp (ContinuousLinearMap.inl ℝ A B)) μ :=
    (ck_measurable_fderiv_comp_inl R ι hι a₀).aestronglyMeasurable
  have h_bound : ∀ᵐ c ∂μ, ∀ a ∈ ball a₀ ε,
      ‖(fderiv ℝ R (a, ι c)).comp (ContinuousLinearMap.inl ℝ A B)‖ ≤ g c :=
    ae_of_all _ fun c a ha => le_trans (ck_norm_comp_inl_le (fderiv ℝ R (a, ι c)))
      (le_trans (le_add_of_nonneg_left (abs_nonneg (R (a, ι c)))) (hb a ha c))
  have h_diff : ∀ᵐ c ∂μ, ∀ a ∈ ball a₀ ε,
      HasFDerivAt (fun a' : A => R (a', ι c))
        ((fderiv ℝ R (a, ι c)).comp (ContinuousLinearMap.inl ℝ A B)) a :=
    ae_of_all _ fun c a _ => (hR (a, ι c)).hasFDerivAt.comp a (hasFDerivAt_prodMk_left a (ι c))
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hε hF_meas hF_int hF'_meas h_bound hg h_diff

/-- Evaluation of that derivative. -/
theorem integral_comp_inl_apply {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace C]
    {μ : Measure C} (R : A × B → ℝ) (ι : C → B) (hι : Measurable ι)
    (a₀ : A) {ε : ℝ} (hε : 0 < ε) (g : C → ℝ) (hg : Integrable g μ)
    (hb : ∀ a ∈ ball a₀ ε, ∀ c, |R (a, ι c)| + ‖fderiv ℝ R (a, ι c)‖ ≤ g c) (h : A) :
    (∫ c, (fderiv ℝ R (a₀, ι c)).comp (ContinuousLinearMap.inl ℝ A B) ∂μ) h
      = ∫ c, fderiv ℝ R (a₀, ι c) (h, 0) ∂μ := by
  haveI : SecondCountableTopologyEither A B := secondCountableTopologyEither_of_left A B
  exact ContinuousLinearMap.integral_apply
    (ck_integrable_fderiv_comp_inl R ι hι a₀ g hg (hb a₀ (mem_ball_self hε))) h

end KeptVariables

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The velocity of one kept body depends measurably on the further bodies. -/
theorem ck_measurable_fieldA_apply (m : ℝ) (G F : E → E) (hF : Measurable F) {s k : ℕ}
    (a : Fin s → E × E) (i : Fin s) :
    Measurable (fun b : Fin k → E × E =>
      (m⁻¹ • (a i).2, G (a i).1 + (∑ l ∈ Finset.univ.erase i, F ((a i).1 - (a l).1))
        + ∑ j, F ((a i).1 - (b j).1))) :=
  measurable_const.prodMk (measurable_const.add
    (Finset.measurable_fun_sum _ fun j _ =>
      hF.comp ((measurable_fst.comp (measurable_pi_apply j)).const_sub (a i).1)))

/-- The velocity of one further body depends measurably on the further bodies. -/
theorem ck_measurable_fieldB_apply (m : ℝ) (G F : E → E) (hG : Measurable G) (hF : Measurable F)
    {s k : ℕ} (a : Fin s → E × E) (j : Fin k) :
    Measurable (fun b : Fin k → E × E =>
      (m⁻¹ • (b j).2, G (b j).1 + (∑ l ∈ Finset.univ.erase j, F ((b j).1 - (b l).1))
        + ∑ i, F ((b j).1 - (a i).1))) :=
  ((measurable_snd.comp (measurable_pi_apply j)).const_smul m⁻¹).prodMk
    (((hG.comp (measurable_fst.comp (measurable_pi_apply j))).add
      (Finset.measurable_fun_sum _ fun l _ => hF.comp
        ((measurable_fst.comp (measurable_pi_apply j)).sub
          (measurable_fst.comp (measurable_pi_apply l))))).add
      (Finset.measurable_fun_sum _ fun i _ => hF.comp
        ((measurable_fst.comp (measurable_pi_apply j)).sub_const (a i).1)))

/-- The phase-space velocity of all the bodies depends measurably on the further bodies. -/
theorem measurable_field (m : ℝ) (G F : E → E) (hG : Measurable G) (hF : Measurable F) {s k : ℕ}
    (a : Fin s → E × E) :
    Measurable (fun b : Fin k → E × E => (fieldA m G F a b, fieldB m G F a b)) :=
  (measurable_pi_lambda _ fun i => ck_measurable_fieldA_apply m G F hF a i).prodMk
    (measurable_pi_lambda _ fun j => ck_measurable_fieldB_apply m G F hG hF a j)

/-- The decay hypothesis gives one integrable function that dominates the density and its
derivative for kept configurations near the given one. -/
theorem ck_envelope_kept (m : ℝ) (G F : E → E) {s k : ℕ}
    (ρ : ℝ → (Fin s → E × E) × (Fin k → E × E) → ℝ) (t₀ : ℝ) (a₀ : Fin s → E × E)
    (hE : Envelope m G F ρ t₀ a₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ g : (Fin k → E × E) → ℝ, Integrable g ∧
      ∀ a ∈ ball a₀ ε, ∀ b, |ρ t₀ (a, b)| + ‖fderiv ℝ (ρ t₀) (a, b)‖ ≤ g b := by
  obtain ⟨ε, hε, g, hg, hb⟩ := hE
  exact ⟨ε, hε, g, hg, fun a ha b => le_trans
    (le_mul_of_one_le_right
      (add_nonneg (abs_nonneg (ρ t₀ (a, b))) (norm_nonneg (fderiv ℝ (ρ t₀) (a, b))))
      (one_le_weight m G F a b))
    (hb t₀ (mem_ball_self hε) a ha b)⟩

/-- Under the decay hypothesis the density is integrable over the further bodies. -/
theorem integrable_density (m : ℝ) (G F : E → E) {s k : ℕ}
    (ρ : ℝ → (Fin s → E × E) × (Fin k → E × E) → ℝ) (t₀ : ℝ) (a₀ : Fin s → E × E)
    (hdiff : Differentiable ℝ (ρ t₀)) (hE : Envelope m G F ρ t₀ a₀) :
    Integrable (fun b : Fin k → E × E => ρ t₀ (a₀, b)) := by
  haveI : OpensMeasurableSpace (Fin k → E × E) := inferInstance
  obtain ⟨ε, hε, g, hg, hb⟩ := ck_envelope_kept m G F ρ t₀ a₀ hE
  exact hg.mono'
    (ck_measurable_section (ρ t₀) hdiff.continuous id measurable_id a₀).aestronglyMeasurable
    (ae_of_all _ fun b => (Real.norm_eq_abs _).trans_le
      (le_trans (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (ρ t₀) (a₀, b))))
        (hb a₀ (mem_ball_self hε) b)))

/-- Under the decay hypothesis the derivative of the density, applied to a measurable vector field
no larger than the weight, is integrable over the further bodies. -/
theorem integrable_fderiv_apply (m : ℝ) (G F : E → E) {s k : ℕ}
    (ρ : ℝ → (Fin s → E × E) × (Fin k → E × E) → ℝ) (t₀ : ℝ) (a₀ : Fin s → E × E)
    (hE : Envelope m G F ρ t₀ a₀)
    (V : (Fin k → E × E) → (Fin s → E × E) × (Fin k → E × E)) (hVm : Measurable V)
    (hVb : ∀ b, ‖V b‖ ≤ weight m G F a₀ b) :
    Integrable (fun b : Fin k → E × E => fderiv ℝ (ρ t₀) (a₀, b) (V b)) := by
  haveI : OpensMeasurableSpace ((Fin s → E × E) × (Fin k → E × E)) := inferInstance
  haveI : SecondCountableTopology ((Fin s → E × E) × (Fin k → E × E)) := inferInstance
  obtain ⟨ε, hε, g, hg, hb⟩ := hE
  exact hg.mono'
    (ck_measurable_fderiv_apply (ρ t₀) id measurable_id a₀ V hVm).aestronglyMeasurable
    (ae_of_all _ fun b => ck_norm_apply_le _ _ (abs_nonneg _) (one_le_weight m G F a₀ b) (hVb b)
      (hb t₀ (mem_ball_self hε) a₀ (mem_ball_self hε) b))

/-- The reduced distribution function is differentiable in the kept bodies, and its derivative is
the integral of the derivative of the density restricted to the kept bodies. -/
theorem hasFDerivAt_marginal (m : ℝ) (G F : E → E) {s k : ℕ}
    (ρ : ℝ → (Fin s → E × E) × (Fin k → E × E) → ℝ) (t₀ : ℝ) (a₀ : Fin s → E × E)
    (hdiff : Differentiable ℝ (ρ t₀)) (hE : Envelope m G F ρ t₀ a₀) :
    HasFDerivAt (marginal (ρ t₀))
      (∫ b, (fderiv ℝ (ρ t₀) (a₀, b)).comp
        (ContinuousLinearMap.inl ℝ (Fin s → E × E) (Fin k → E × E))) a₀ := by
  haveI : FiniteDimensional ℝ (Fin s → E × E) := inferInstance
  haveI : BorelSpace (Fin s → E × E) := inferInstance
  haveI : BorelSpace (Fin k → E × E) := inferInstance
  obtain ⟨ε, hε, g, hg, hb⟩ := ck_envelope_kept m G F ρ t₀ a₀ hE
  exact hasFDerivAt_integral_inl (ρ t₀) hdiff id measurable_id a₀ hε g hg hb

/-- The derivative of the reduced distribution function in a direction of the kept bodies is the
integral of the derivative of the density in that direction. -/
theorem fderiv_marginal_apply (m : ℝ) (G F : E → E) {s k : ℕ}
    (ρ : ℝ → (Fin s → E × E) × (Fin k → E × E) → ℝ) (t₀ : ℝ) (a₀ : Fin s → E × E)
    (hdiff : Differentiable ℝ (ρ t₀)) (hE : Envelope m G F ρ t₀ a₀) (h : Fin s → E × E) :
    fderiv ℝ (marginal (ρ t₀)) a₀ h = ∫ b, fderiv ℝ (ρ t₀) (a₀, b) (h, 0) := by
  haveI : FiniteDimensional ℝ (Fin s → E × E) := inferInstance
  haveI : BorelSpace (Fin s → E × E) := inferInstance
  haveI : BorelSpace (Fin k → E × E) := inferInstance
  obtain ⟨ε, hε, g, hg, hb⟩ := ck_envelope_kept m G F ρ t₀ a₀ hE
  exact (DFunLike.congr_fun (hasFDerivAt_marginal m G F ρ t₀ a₀ hdiff hE).fderiv h).trans
    (integral_comp_inl_apply (ρ t₀) id measurable_id a₀ hε g hg hb h)

/-- The reduced distribution function is differentiable in time, and its time derivative is the
integral over the further bodies of the time derivative given by the Liouville equation. -/
theorem hasDerivAt_marginal_time (m : ℝ) (G F : E → E) (hG : Measurable G) (hF : Measurable F)
    {s k : ℕ} (ρ : ℝ → (Fin s → E × E) × (Fin k → E × E) → ℝ) (t₀ : ℝ) (a₀ : Fin s → E × E)
    (hdiff : ∀ᶠ t in 𝓝 t₀, Differentiable ℝ (ρ t))
    (hL : ∀ᶠ t in 𝓝 t₀, ∀ z, Liouville m G F ρ t z)
    (hE : Envelope m G F ρ t₀ a₀) :
    HasDerivAt (fun τ => marginal (ρ τ) a₀)
      (∫ b, -(fderiv ℝ (ρ t₀) (a₀, b) (fieldA m G F a₀ b, fieldB m G F a₀ b))) t₀ := by
  haveI : OpensMeasurableSpace (Fin k → E × E) := inferInstance
  haveI : OpensMeasurableSpace ((Fin s → E × E) × (Fin k → E × E)) := inferInstance
  haveI : SecondCountableTopology ((Fin s → E × E) × (Fin k → E × E)) := inferInstance
  have hint : Integrable (fun b : Fin k → E × E => ρ t₀ (a₀, b)) :=
    integrable_density m G F ρ t₀ a₀ hdiff.self_of_nhds hE
  obtain ⟨ε, hε, g, hg, hb⟩ := hE
  obtain ⟨δ, hδ, hδL⟩ := Metric.eventually_nhds_iff_ball.1 hL
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun b : Fin k → E × E => ρ t (a₀, b)) volume :=
    hdiff.mono fun t ht =>
      (ck_measurable_section (ρ t) ht.continuous id measurable_id a₀).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun b : Fin k → E × E =>
      -(fderiv ℝ (ρ t₀) (a₀, b) (fieldA m G F a₀ b, fieldB m G F a₀ b))) volume :=
    (ck_measurable_fderiv_apply (ρ t₀) id measurable_id a₀ _
      (measurable_field m G F hG hF a₀)).neg.aestronglyMeasurable
  have h_bound : ∀ᵐ b ∂(volume : Measure (Fin k → E × E)), ∀ t ∈ ball t₀ (min ε δ),
      ‖-(fderiv ℝ (ρ t) (a₀, b) (fieldA m G F a₀ b, fieldB m G F a₀ b))‖ ≤ g b :=
    ae_of_all _ fun b t ht => (norm_neg _).trans_le
      (ck_norm_apply_le _ _ (abs_nonneg _) (one_le_weight m G F a₀ b)
        (norm_field_le_weight m G F a₀ b)
        (hb t (ball_subset_ball (min_le_left ε δ) ht) a₀ (mem_ball_self hε) b))
  have h_diff : ∀ᵐ b ∂(volume : Measure (Fin k → E × E)), ∀ t ∈ ball t₀ (min ε δ),
      HasDerivAt (fun τ => ρ τ (a₀, b))
        (-(fderiv ℝ (ρ t) (a₀, b) (fieldA m G F a₀ b, fieldB m G F a₀ b))) t :=
    ae_of_all _ fun b t ht => hδL t (ball_subset_ball (min_le_right ε δ) ht) (a₀, b)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (lt_min hε hδ) hF_meas hint hF'_meas
    h_bound hg h_diff).2

end Calculus

/-! ## Boundary terms: the integrated bodies drop out -/

section Transport

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- Change of variables along a measure preserving map: the integral of `g ∘ T` against the source
measure is the integral of `g` against the target measure. -/
theorem bt_integral_comp {T : α → β} (hT : MeasurePreserving T μ ν) {g : β → ℝ}
    (hg : Integrable g ν) : ∫ x, g (T x) ∂μ = ∫ y, g y ∂ν := by
  have hm : AEStronglyMeasurable g (Measure.map T μ) := by
    rw [hT.map_eq]
    exact hg.aestronglyMeasurable
  have h := integral_map hT.measurable.aemeasurable hm
  rw [hT.map_eq] at h
  exact h.symm

end Transport

section LineDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The integral over the whole space of a derivative along a fixed direction vanishes when the
function and that derivative are integrable. -/
theorem integral_lineDeriv_eq_zero (φ φ' : E → ℝ) (v : E) (hφ : Integrable φ)
    (hφ' : Integrable φ') (hd : ∀ x, HasLineDerivAt ℝ φ (φ' x) x v) : ∫ x, φ' x = 0 := by
  have h1 : Integrable (fun x => ContinuousLinearMap.mul ℝ ℝ (φ' x) 1) := hφ'.mul_const 1
  have h2 : Integrable (fun x => ContinuousLinearMap.mul ℝ ℝ (φ x) 0) := hφ.mul_const 0
  have h3 : Integrable (fun x => ContinuousLinearMap.mul ℝ ℝ (φ x) 1) := hφ.mul_const 1
  have hc : ∀ x : E, HasLineDerivAt ℝ (fun _ : E => (1 : ℝ)) 0 x v :=
    fun _ => hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have h : ∫ x, ContinuousLinearMap.mul ℝ ℝ (φ x) 0
      = -∫ x, ContinuousLinearMap.mul ℝ ℝ (φ' x) 1 :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (g := fun _ : E => (1 : ℝ)) (g' := fun _ : E => (0 : ℝ)) h1 h2 h3 hd hc
  have e1 : ∫ x, ContinuousLinearMap.mul ℝ ℝ (φ x) 0 = 0 :=
    (integral_congr_ae (ae_of_all _ fun x => mul_zero (φ x))).trans (integral_zero E ℝ)
  have e2 : ∫ x, ContinuousLinearMap.mul ℝ ℝ (φ' x) 1 = ∫ x, φ' x :=
    integral_congr_ae (ae_of_all _ fun x => mul_one (φ' x))
  rw [e1, e2] at h
  linarith

/-- Slice form: on a product whose last factor is the whole space, a function that on every slice
is the derivative of an integrable function along a slice-dependent direction integrates to zero. -/
theorem integral_slice_lineDeriv_eq_zero {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν] (Φ Ψ : (A × B) × E → ℝ)
    (w : A × B → E) (hΦ : Integrable Φ ((μ.prod ν).prod volume))
    (hΨ : Integrable Ψ ((μ.prod ν).prod volume))
    (hd : ∀ α x, HasLineDerivAt ℝ (fun x' => Φ (α, x')) (Ψ (α, x)) x (w α)) :
    ∫ p, Ψ p ∂((μ.prod ν).prod volume) = 0 := by
  have hae : ∀ᵐ α ∂(μ.prod ν), ∫ x, Ψ (α, x) = 0 :=
    (hΦ.prod_right_ae.and hΨ.prod_right_ae).mono fun α h =>
      integral_lineDeriv_eq_zero (fun x => Φ (α, x)) (fun x => Ψ (α, x)) (w α) h.1 h.2 (hd α)
  exact (integral_prod Ψ hΨ).trans (integral_eq_zero_of_ae hae)

end LineDerivative

section Slices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Putting one phase point into slot `j` of the remaining bodies keeps volume. -/
theorem bt_measurePreserving_insertNth {n : ℕ} (j : Fin (n + 1)) :
    MeasurePreserving
      (fun q : (E × E) × (Fin n → E × E) => (Fin.insertNth j q.1 q.2 : Fin (n + 1) → E × E))
      ((volume : Measure (E × E)).prod (volume : Measure (Fin n → E × E)))
      volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E × E) j).symm _

/-- Slicing with the position of body `j` as last variable: the map from the remaining bodies, the
momentum and the position to the full tuple keeps volume. -/
theorem bt_measurePreserving_pos {n : ℕ} (j : Fin (n + 1)) :
    MeasurePreserving
      (fun q : ((Fin n → E × E) × E) × E =>
        (Fin.insertNth j (q.2, q.1.2) q.1.1 : Fin (n + 1) → E × E))
      (((volume : Measure (Fin n → E × E)).prod (volume : Measure E)).prod (volume : Measure E))
      volume :=
  (bt_measurePreserving_insertNth j).comp
    (((Measure.measurePreserving_swap (μ := (volume : Measure E))
          (ν := (volume : Measure E))).prod
        (MeasurePreserving.id (volume : Measure (Fin n → E × E)))).comp
      ((Measure.measurePreserving_swap (μ := (volume : Measure (Fin n → E × E)))
          (ν := (volume : Measure E).prod (volume : Measure E))).comp
        (measurePreserving_prodAssoc (volume : Measure (Fin n → E × E)) (volume : Measure E)
          (volume : Measure E))))

/-- Slicing with the momentum of body `j` as last variable: the map from the remaining bodies, the
position and the momentum to the full tuple keeps volume. -/
theorem bt_measurePreserving_mom {n : ℕ} (j : Fin (n + 1)) :
    MeasurePreserving
      (fun q : ((Fin n → E × E) × E) × E =>
        (Fin.insertNth j (q.1.2, q.2) q.1.1 : Fin (n + 1) → E × E))
      (((volume : Measure (Fin n → E × E)).prod (volume : Measure E)).prod (volume : Measure E))
      volume :=
  (bt_measurePreserving_insertNth j).comp
    ((Measure.measurePreserving_swap (μ := (volume : Measure (Fin n → E × E)))
        (ν := (volume : Measure E).prod (volume : Measure E))).comp
      (measurePreserving_prodAssoc (volume : Measure (Fin n → E × E)) (volume : Measure E)
        (volume : Measure E)))

end Slices

section Affine

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Moving the entry in slot `j` along `d` moves the whole tuple along `d` placed in slot `j`. -/
theorem bt_insertNth_add_smul {n : ℕ} (j : Fin (n + 1)) (y d : X) (c : Fin n → X) (t : ℝ) :
    (Fin.insertNth j (y + t • d) c : Fin (n + 1) → X)
      = Fin.insertNth j y c + t • (Pi.single j d : Fin (n + 1) → X) := by
  have h1 : (Fin.insertNth j (y + t • d) c : Fin (n + 1) → X) j
      = (Fin.insertNth j y c + t • (Pi.single j d : Fin (n + 1) → X) : Fin (n + 1) → X) j := by
    rw [Pi.add_apply, Pi.smul_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_same,
      Pi.single_eq_same]
  have h2 : ∀ i : Fin n, (Fin.insertNth j (y + t • d) c : Fin (n + 1) → X) (j.succAbove i)
      = (Fin.insertNth j y c + t • (Pi.single j d : Fin (n + 1) → X) : Fin (n + 1) → X) (j.succAbove i) := by
    intro i
    rw [Pi.add_apply, Pi.smul_apply, Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne j i), smul_zero,
      add_zero]
  exact funext ((Fin.forall_iff_succAbove
    (P := fun l => (Fin.insertNth j (y + t • d) c : Fin (n + 1) → X) l
      = (Fin.insertNth j y c + t • (Pi.single j d : Fin (n + 1) → X) : Fin (n + 1) → X) l) j).2 ⟨h1, h2⟩)

end Affine

section LineAffine

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A differentiable function composed with a map that is affine along one line has, along that
line, the derivative given by the Frechet derivative applied to the image direction. -/
theorem bt_hasLineDerivAt_comp_affine (f : V → ℝ) (hf : Differentiable ℝ f) (g : W → V) (x v : W)
    (u : V) (hg : ∀ t : ℝ, g (x + t • v) = g x + t • u) :
    HasLineDerivAt ℝ (fun y => f (g y)) (fderiv ℝ f (g x) u) x v := by
  have h : HasDerivAt (fun t : ℝ => f (g x + t • u)) (fderiv ℝ f (g x) u) 0 :=
    (hf (g x)).hasFDerivAt.hasLineDerivAt u
  have e : (fun t : ℝ => f (g x + t • u)) = fun t : ℝ => f (g (x + t • v)) :=
    funext fun t => congrArg f (hg t).symm
  rw [e] at h
  exact h

end LineAffine

section InsertFst

variable {E : Type*}

/-- The positions of a tuple with one inserted phase point do not depend on the inserted
momentum. -/
theorem bt_insertNth_fst {n : ℕ} (j : Fin (n + 1)) (c : Fin n → E × E) (x p p' : E)
    (l : Fin (n + 1)) :
    (Fin.insertNth (α := fun _ => E × E) j (x, p) c l).1
      = (Fin.insertNth (α := fun _ => E × E) j (x, p') c l).1 := by
  have h1 : ((Fin.insertNth j (x, p) c : Fin (n + 1) → E × E) j).1
      = ((Fin.insertNth j (x, p') c : Fin (n + 1) → E × E) j).1 := by
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  have h2 : ∀ i : Fin n, ((Fin.insertNth j (x, p) c : Fin (n + 1) → E × E) (j.succAbove i)).1
      = ((Fin.insertNth j (x, p') c : Fin (n + 1) → E × E) (j.succAbove i)).1 := by
    intro i
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  exact (Fin.forall_iff_succAbove
    (P := fun l => ((Fin.insertNth j (x, p) c : Fin (n + 1) → E × E) l).1
      = ((Fin.insertNth j (x, p') c : Fin (n + 1) → E × E) l).1) j).2 ⟨h1, h2⟩ l

end InsertFst

section SliceDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The force on a further body depends on the positions only. -/
theorem bt_fieldB_snd_congr (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b b' : Fin k → E × E) (h : ∀ l, (b l).1 = (b' l).1) (j : Fin k) :
    (fieldB m G F a b j).2 = (fieldB m G F a b' j).2 := by
  simp only [fieldB, h]

/-- The force on body `j` does not depend on the momentum of body `j`. -/
theorem bt_fieldB_force_insertNth (m : ℝ) (G F : E → E) {s n : ℕ} (a : Fin s → E × E)
    (j : Fin (n + 1)) (c : Fin n → E × E) (x p : E) :
    (fieldB m G F a (Fin.insertNth j (x, p) c) j).2
      = (fieldB m G F a (Fin.insertNth j (x, (0 : E)) c) j).2 :=
  bt_fieldB_snd_congr m G F a _ _ (bt_insertNth_fst j c x p 0) j

/-- Derivative of the density in the position of body `j` along `v`, the other variables fixed. -/
theorem bt_hasLineDerivAt_pos {s n : ℕ} (R : (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ)
    (hR : Differentiable ℝ R) (a : Fin s → E × E) (j : Fin (n + 1)) (c : Fin n → E × E)
    (p x v : E) :
    HasLineDerivAt ℝ (fun x' : E => R (a, Fin.insertNth j (x', p) c))
      (fderiv ℝ R (a, Fin.insertNth j (x, p) c) (0, Pi.single j (v, (0 : E)))) x v := by
  have hg : ∀ t : ℝ, ((a, Fin.insertNth j (x + t • v, p) c) :
        (Fin s → E × E) × (Fin (n + 1) → E × E))
      = (a, Fin.insertNth j (x, p) c)
        + t • ((0 : Fin s → E × E), (Pi.single j (v, (0 : E)) : Fin (n + 1) → E × E)) := by
    intro t
    have e : (x + t • v, p) = (x, p) + t • (v, (0 : E)) := by
      rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    rw [e, bt_insertNth_add_smul, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
  exact bt_hasLineDerivAt_comp_affine R hR
    (fun x' : E => ((a, Fin.insertNth j (x', p) c) : (Fin s → E × E) × (Fin (n + 1) → E × E)))
    x v (0, Pi.single j (v, 0)) hg

/-- Derivative of the density in the momentum of body `j` along `v`, the other variables fixed. -/
theorem bt_hasLineDerivAt_mom {s n : ℕ} (R : (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ)
    (hR : Differentiable ℝ R) (a : Fin s → E × E) (j : Fin (n + 1)) (c : Fin n → E × E)
    (x p v : E) :
    HasLineDerivAt ℝ (fun p' : E => R (a, Fin.insertNth j (x, p') c))
      (fderiv ℝ R (a, Fin.insertNth j (x, p) c) (0, Pi.single j ((0 : E), v))) p v := by
  have hg : ∀ t : ℝ, ((a, Fin.insertNth j (x, p + t • v) c) :
        (Fin s → E × E) × (Fin (n + 1) → E × E))
      = (a, Fin.insertNth j (x, p) c)
        + t • ((0 : Fin s → E × E), (Pi.single j ((0 : E), v) : Fin (n + 1) → E × E)) := by
    intro t
    have e : (x, p + t • v) = (x, p) + t • ((0 : E), v) := by
      rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    rw [e, bt_insertNth_add_smul, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
  exact bt_hasLineDerivAt_comp_affine R hR
    (fun p' : E => ((a, Fin.insertNth j (x, p') c) : (Fin s → E × E) × (Fin (n + 1) → E × E)))
    p v (0, Pi.single j (0, v)) hg

/-- The streaming term of body `j` is the derivative of the density in the position of body `j`
along its velocity, which does not depend on that position. -/
theorem bt_hasLineDerivAt_stream (m : ℝ) {s n : ℕ}
    (R : (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ) (hR : Differentiable ℝ R)
    (a : Fin s → E × E) (j : Fin (n + 1)) (c : Fin n → E × E) (p x : E) :
    HasLineDerivAt ℝ (fun x' : E => R (a, Fin.insertNth j (x', p) c))
      (fderiv ℝ R (a, Fin.insertNth j (x, p) c)
        (0, Pi.single j
          (m⁻¹ • ((Fin.insertNth j (x, p) c : Fin (n + 1) → E × E) j).2, (0 : E))))
      x (m⁻¹ • p) := by
  rw [Fin.insertNth_apply_same]
  exact bt_hasLineDerivAt_pos R hR a j c p x (m⁻¹ • p)

/-- The force term of body `j` is the derivative of the density in the momentum of body `j` along
the force, which does not depend on that momentum. -/
theorem bt_hasLineDerivAt_force (m : ℝ) (G F : E → E) {s n : ℕ}
    (R : (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ) (hR : Differentiable ℝ R)
    (a : Fin s → E × E) (j : Fin (n + 1)) (c : Fin n → E × E) (x p : E) :
    HasLineDerivAt ℝ (fun p' : E => R (a, Fin.insertNth j (x, p') c))
      (fderiv ℝ R (a, Fin.insertNth j (x, p) c)
        (0, Pi.single j ((0 : E), (fieldB m G F a (Fin.insertNth j (x, p) c) j).2)))
      p (fieldB m G F a (Fin.insertNth j (x, (0 : E)) c) j).2 := by
  rw [bt_fieldB_force_insertNth m G F a j c x p]
  exact bt_hasLineDerivAt_mom R hR a j c x p (fieldB m G F a (Fin.insertNth j (x, (0 : E)) c) j).2

/-- The velocity of the further bodies is the sum, over these bodies, of the streaming velocity and
of the force of each, placed in its own slot. -/
theorem bt_fieldB_decomp (m : ℝ) (G F : E → E) {s k : ℕ} (a : Fin s → E × E)
    (b : Fin k → E × E) :
    ((0 : Fin s → E × E), fieldB m G F a b)
      = ∑ j, (((0 : Fin s → E × E), (Pi.single j (m⁻¹ • (b j).2, (0 : E)) : Fin k → E × E))
          + ((0 : Fin s → E × E),
              (Pi.single j ((0 : E), (fieldB m G F a b j).2) : Fin k → E × E))) := by
  have h1 : ∀ j : Fin k,
      (((0 : Fin s → E × E), (Pi.single j (m⁻¹ • (b j).2, (0 : E)) : Fin k → E × E))
        + ((0 : Fin s → E × E),
            (Pi.single j ((0 : E), (fieldB m G F a b j).2) : Fin k → E × E)))
      = ((0 : Fin s → E × E), (Pi.single j (fieldB m G F a b j) : Fin k → E × E)) := by
    intro j
    have h2 : (m⁻¹ • (b j).2, (0 : E)) + ((0 : E), (fieldB m G F a b j).2)
        = fieldB m G F a b j := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
      rfl
    rw [Prod.mk_add_mk, add_zero, ← Pi.single_add, h2]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => (h1 j).symm)
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    exact Finset.sum_const_zero.symm
  · rw [Prod.snd_sum]
    exact (Finset.univ_sum_single (fieldB m G F a b)).symm

end SliceDerivative

section OneBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The streaming term of one integrated body is a boundary term: its integral over the further
bodies vanishes. -/
theorem integral_streaming_eq_zero (m : ℝ) {s n : ℕ}
    (R : (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ) (hR : Differentiable ℝ R)
    (a : Fin s → E × E) (j : Fin (n + 1))
    (hint : Integrable (fun b : Fin (n + 1) → E × E => R (a, b)))
    (hstream : Integrable (fun b : Fin (n + 1) → E × E =>
      fderiv ℝ R (a, b) (0, Pi.single j (m⁻¹ • (b j).2, (0 : E))))) :
    ∫ b : Fin (n + 1) → E × E, fderiv ℝ R (a, b) (0, Pi.single j (m⁻¹ • (b j).2, (0 : E))) = 0 :=
  (bt_integral_comp (bt_measurePreserving_pos j) hstream).symm.trans
    (integral_slice_lineDeriv_eq_zero
      (μ := (volume : Measure (Fin n → E × E))) (ν := (volume : Measure E))
      (fun q : ((Fin n → E × E) × E) × E => R (a, Fin.insertNth j (q.2, q.1.2) q.1.1))
      (fun q : ((Fin n → E × E) × E) × E =>
        fderiv ℝ R (a, Fin.insertNth j (q.2, q.1.2) q.1.1)
          (0, Pi.single j
            (m⁻¹ • ((Fin.insertNth j (q.2, q.1.2) q.1.1 : Fin (n + 1) → E × E) j).2, (0 : E))))
      (fun α : (Fin n → E × E) × E => m⁻¹ • α.2)
      ((bt_measurePreserving_pos j).integrable_comp_of_integrable hint)
      ((bt_measurePreserving_pos j).integrable_comp_of_integrable hstream)
      (fun α x => bt_hasLineDerivAt_stream m R hR a j α.1 α.2 x))

/-- The force term of one integrated body is a boundary term: its integral over the further
bodies vanishes. -/
theorem integral_force_eq_zero (m : ℝ) (G F : E → E) {s n : ℕ}
    (R : (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ) (hR : Differentiable ℝ R)
    (a : Fin s → E × E) (j : Fin (n + 1))
    (hint : Integrable (fun b : Fin (n + 1) → E × E => R (a, b)))
    (hforce : Integrable (fun b : Fin (n + 1) → E × E =>
      fderiv ℝ R (a, b) (0, Pi.single j ((0 : E), (fieldB m G F a b j).2)))) :
    ∫ b : Fin (n + 1) → E × E,
      fderiv ℝ R (a, b) (0, Pi.single j ((0 : E), (fieldB m G F a b j).2)) = 0 :=
  (bt_integral_comp (bt_measurePreserving_mom j) hforce).symm.trans
    (integral_slice_lineDeriv_eq_zero
      (μ := (volume : Measure (Fin n → E × E))) (ν := (volume : Measure E))
      (fun q : ((Fin n → E × E) × E) × E => R (a, Fin.insertNth j (q.1.2, q.2) q.1.1))
      (fun q : ((Fin n → E × E) × E) × E =>
        fderiv ℝ R (a, Fin.insertNth j (q.1.2, q.2) q.1.1)
          (0, Pi.single j
            ((0 : E), (fieldB m G F a (Fin.insertNth j (q.1.2, q.2) q.1.1) j).2)))
      (fun α : (Fin n → E × E) × E =>
        (fieldB m G F a (Fin.insertNth j (α.2, (0 : E)) α.1) j).2)
      ((bt_measurePreserving_mom j).integrable_comp_of_integrable hint)
      ((bt_measurePreserving_mom j).integrable_comp_of_integrable hforce)
      (fun α p => bt_hasLineDerivAt_force m G F R hR a j α.1 α.2 p))

/-- The two boundary terms of one integrated body, for any number of further bodies. -/
theorem integral_onebody_eq_zero (m : ℝ) (G F : E → E) {s k : ℕ}
    (R : (Fin s → E × E) × (Fin k → E × E) → ℝ) (hR : Differentiable ℝ R)
    (a : Fin s → E × E) (j : Fin k)
    (hint : Integrable (fun b : Fin k → E × E => R (a, b)))
    (hstream : Integrable (fun b : Fin k → E × E =>
      fderiv ℝ R (a, b) (0, Pi.single j (m⁻¹ • (b j).2, (0 : E)))))
    (hforce : Integrable (fun b : Fin k → E × E =>
      fderiv ℝ R (a, b) (0, Pi.single j ((0 : E), (fieldB m G F a b j).2)))) :
    (∫ b : Fin k → E × E, fderiv ℝ R (a, b) (0, Pi.single j (m⁻¹ • (b j).2, (0 : E)))) = 0
      ∧ (∫ b : Fin k → E × E,
          fderiv ℝ R (a, b) (0, Pi.single j ((0 : E), (fieldB m G F a b j).2))) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos j).ne'
  exact ⟨integral_streaming_eq_zero m R hR a j hint hstream,
    integral_force_eq_zero m G F R hR a j hint hforce⟩

/-- **The integrated bodies drop out.** For any number of further bodies, the integral over the
further bodies of the derivative of the density along the velocity of the further bodies vanishes:
the streaming of each further body and the force on it are boundary terms. -/
theorem integral_fieldB_eq_zero (m : ℝ) (G F : E → E) {s k : ℕ}
    (R : (Fin s → E × E) × (Fin k → E × E) → ℝ) (hR : Differentiable ℝ R)
    (a : Fin s → E × E)
    (hint : Integrable (fun b : Fin k → E × E => R (a, b)))
    (hstream : ∀ j : Fin k, Integrable (fun b : Fin k → E × E =>
      fderiv ℝ R (a, b) (0, Pi.single j (m⁻¹ • (b j).2, (0 : E)))))
    (hforce : ∀ j : Fin k, Integrable (fun b : Fin k → E × E =>
      fderiv ℝ R (a, b) (0, Pi.single j ((0 : E), (fieldB m G F a b j).2)))) :
    ∫ b : Fin k → E × E, fderiv ℝ R (a, b) (0, fieldB m G F a b) = 0 := by
  have hterm : ∀ b : Fin k → E × E, fderiv ℝ R (a, b) (0, fieldB m G F a b)
      = ∑ j, (fderiv ℝ R (a, b) (0, Pi.single j (m⁻¹ • (b j).2, (0 : E)))
          + fderiv ℝ R (a, b) (0, Pi.single j ((0 : E), (fieldB m G F a b j).2))) := fun b =>
    (congrArg (fderiv ℝ R (a, b)) (bt_fieldB_decomp m G F a b)).trans
      ((map_sum (fderiv ℝ R (a, b)) _ Finset.univ).trans
        (Finset.sum_congr rfl fun j _ => map_add (fderiv ℝ R (a, b)) _ _))
  have hsum : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      Integrable (fun b : Fin k → E × E =>
        fderiv ℝ R (a, b) (0, Pi.single j (m⁻¹ • (b j).2, (0 : E)))
          + fderiv ℝ R (a, b) (0, Pi.single j ((0 : E), (fieldB m G F a b j).2))) :=
    fun j _ => (hstream j).add (hforce j)
  rw [integral_congr_ae (ae_of_all _ hterm), integral_finset_sum _ hsum]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨h1, h2⟩ := integral_onebody_eq_zero m G F R hR a j hint (hstream j) (hforce j)
  rw [integral_add (hstream j) (hforce j), h1, h2, add_zero]

end OneBody

/-! ## The hierarchy, first form -/

section Assembly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The pair force of a further body on a kept body, placed in the momentum slot of the kept
body, depends measurably on the further bodies. -/
theorem measurable_crossVec (F : E → E) (hF : Measurable F) {s k : ℕ} (a : Fin s → E × E)
    (i : Fin s) (j : Fin k) :
    Measurable (fun b : Fin k → E × E =>
      ((Pi.single i ((0 : E), F ((a i).1 - (b j).1)) : Fin s → E × E), (0 : Fin k → E × E))) := by
  have h1 : Measurable (fun b : Fin k → E × E => ((0 : E), F ((a i).1 - (b j).1))) :=
    measurable_const.prodMk (hF.comp (measurable_const.sub (measurable_pi_apply j).fst))
  exact ((continuous_single i).measurable.comp h1).prodMk measurable_const

/-- The streaming velocity of one further body depends measurably on the further bodies. -/
theorem measurable_streamVec (m : ℝ) {s k : ℕ} (j : Fin k) :
    Measurable (fun b : Fin k → E × E =>
      ((0 : Fin s → E × E), (Pi.single j (m⁻¹ • (b j).2, (0 : E)) : Fin k → E × E))) := by
  have h1 : Measurable (fun b : Fin k → E × E => (m⁻¹ • (b j).2, (0 : E))) :=
    ((measurable_pi_apply j).snd.const_smul m⁻¹).prodMk measurable_const
  exact measurable_const.prodMk ((continuous_single j).measurable.comp h1)

/-- The force on one further body depends measurably on the further bodies. -/
theorem measurable_forceVec (m : ℝ) (G F : E → E) (hG : Measurable G) (hF : Measurable F)
    {s k : ℕ} (a : Fin s → E × E) (j : Fin k) :
    Measurable (fun b : Fin k → E × E =>
      ((0 : Fin s → E × E),
        (Pi.single j ((0 : E), (fieldB m G F a b j).2) : Fin k → E × E))) := by
  have h0 : Measurable (fun b : Fin k → E × E => fieldB m G F a b) :=
    (measurable_field m G F hG hF a).snd
  have h1 : Measurable (fun b : Fin k → E × E => ((0 : E), (fieldB m G F a b j).2)) :=
    measurable_const.prodMk ((measurable_pi_apply j).comp h0).snd
  exact measurable_const.prodMk ((continuous_single j).measurable.comp h1)

/-- The velocity of all further bodies depends measurably on the further bodies. -/
theorem measurable_fieldBVec (m : ℝ) (G F : E → E) (hG : Measurable G) (hF : Measurable F)
    {s k : ℕ} (a : Fin s → E × E) :
    Measurable (fun b : Fin k → E × E => ((0 : Fin s → E × E), fieldB m G F a b)) :=
  measurable_const.prodMk (measurable_field m G F hG hF a).snd

/-- **The BBGKY hierarchy, first form.** Let the density `ρ` of `s + k` bodies be differentiable in
phase space and solve Liouville's equation near the time `t₀`, with the decay hypothesis near
`t₀` and the kept configuration `a₀`. Then the reduced distribution function of the `s` kept
bodies is differentiable in time at `t₀`, and its time derivative is minus its own Liouville flow
(its derivative along the velocity of `s` bodies on their own) minus, for every kept body `i` and
every further body `j`, the integral of the derivative of `ρ` in the momentum of body `i` along
the pair force that body `j` exerts on it. No symmetry of the density is assumed. -/
theorem bbgky_first_form (m : ℝ) (G F : E → E) (hG : Measurable G) (hF : Measurable F)
    {s k : ℕ} (ρ : ℝ → (Fin s → E × E) × (Fin k → E × E) → ℝ) (t₀ : ℝ) (a₀ : Fin s → E × E)
    (hdiff : ∀ᶠ t in 𝓝 t₀, Differentiable ℝ (ρ t))
    (hL : ∀ᶠ t in 𝓝 t₀, ∀ z, Liouville m G F ρ t z)
    (hE : Envelope m G F ρ t₀ a₀) :
    HasDerivAt (fun τ => marginal (ρ τ) a₀)
      (-(fderiv ℝ (marginal (ρ t₀)) a₀ (fieldS m G F a₀))
        - ∑ i, ∑ j, ∫ b : Fin k → E × E, fderiv ℝ (ρ t₀) (a₀, b)
            ((Pi.single i ((0 : E), F ((a₀ i).1 - (b j).1)) : Fin s → E × E),
              (0 : Fin k → E × E))) t₀ := by
  have hd0 : Differentiable ℝ (ρ t₀) := hdiff.self_of_nhds
  have hT := hasDerivAt_marginal_time m G F hG hF ρ t₀ a₀ hdiff hL hE
  have iS : Integrable (fun b : Fin k → E × E =>
      fderiv ℝ (ρ t₀) (a₀, b) (fieldS m G F a₀, (0 : Fin k → E × E))) :=
    integrable_fderiv_apply m G F ρ t₀ a₀ hE
      (fun _ => (fieldS m G F a₀, (0 : Fin k → E × E))) measurable_const
      (fun b => norm_fieldS_le_weight m G F a₀ b)
  have iSn : Integrable (fun b : Fin k → E × E =>
      -(fderiv ℝ (ρ t₀) (a₀, b) (fieldS m G F a₀, (0 : Fin k → E × E)))) := iS.neg
  have iC : ∀ (i : Fin s) (j : Fin k), Integrable (fun b : Fin k → E × E =>
      fderiv ℝ (ρ t₀) (a₀, b)
        ((Pi.single i ((0 : E), F ((a₀ i).1 - (b j).1)) : Fin s → E × E),
          (0 : Fin k → E × E))) := fun i j =>
    integrable_fderiv_apply m G F ρ t₀ a₀ hE _ (measurable_crossVec F hF a₀ i j)
      (fun b => norm_crossVec_le_weight m G F a₀ b i j)
  have iCC : Integrable (fun b : Fin k → E × E => ∑ i, ∑ j, fderiv ℝ (ρ t₀) (a₀, b)
      ((Pi.single i ((0 : E), F ((a₀ i).1 - (b j).1)) : Fin s → E × E),
        (0 : Fin k → E × E))) :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => iC i j
  have iB : Integrable (fun b : Fin k → E × E =>
      fderiv ℝ (ρ t₀) (a₀, b) ((0 : Fin s → E × E), fieldB m G F a₀ b)) :=
    integrable_fderiv_apply m G F ρ t₀ a₀ hE _ (measurable_fieldBVec m G F hG hF a₀)
      (fun b => norm_fieldBVec_le_weight m G F a₀ b)
  have iSC : Integrable (fun b : Fin k → E × E =>
      -(fderiv ℝ (ρ t₀) (a₀, b) (fieldS m G F a₀, (0 : Fin k → E × E)))
        - ∑ i, ∑ j, fderiv ℝ (ρ t₀) (a₀, b)
          ((Pi.single i ((0 : E), F ((a₀ i).1 - (b j).1)) : Fin s → E × E),
            (0 : Fin k → E × E))) := iSn.sub iCC
  have hB0 : ∫ b : Fin k → E × E,
      fderiv ℝ (ρ t₀) (a₀, b) ((0 : Fin s → E × E), fieldB m G F a₀ b) = 0 :=
    integral_fieldB_eq_zero m G F (ρ t₀) hd0 a₀ (integrable_density m G F ρ t₀ a₀ hd0 hE)
      (fun j => integrable_fderiv_apply m G F ρ t₀ a₀ hE _ (measurable_streamVec m j)
        (fun b => norm_streamVec_le_weight m G F a₀ b j))
      (fun j => integrable_fderiv_apply m G F ρ t₀ a₀ hE _
        (measurable_forceVec m G F hG hF a₀ j)
        (fun b => norm_forceVec_le_weight m G F a₀ b j))
  have hsum : ∫ b : Fin k → E × E, ∑ i, ∑ j, fderiv ℝ (ρ t₀) (a₀, b)
      ((Pi.single i ((0 : E), F ((a₀ i).1 - (b j).1)) : Fin s → E × E),
        (0 : Fin k → E × E))
      = ∑ i, ∑ j, ∫ b : Fin k → E × E, fderiv ℝ (ρ t₀) (a₀, b)
        ((Pi.single i ((0 : E), F ((a₀ i).1 - (b j).1)) : Fin s → E × E),
          (0 : Fin k → E × E)) := by
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => iC i j]
    exact Finset.sum_congr rfl fun i _ => integral_finset_sum _ fun j _ => iC i j
  have hsplit : ∀ b : Fin k → E × E,
      -(fderiv ℝ (ρ t₀) (a₀, b) (fieldA m G F a₀ b, fieldB m G F a₀ b))
        = -(fderiv ℝ (ρ t₀) (a₀, b) (fieldS m G F a₀, (0 : Fin k → E × E)))
          - (∑ i, ∑ j, fderiv ℝ (ρ t₀) (a₀, b)
            ((Pi.single i ((0 : E), F ((a₀ i).1 - (b j).1)) : Fin s → E × E),
              (0 : Fin k → E × E)))
          - fderiv ℝ (ρ t₀) (a₀, b) ((0 : Fin s → E × E), fieldB m G F a₀ b) := by
    intro b
    rw [field_decomp, map_add, map_add, map_sum]
    simp only [map_sum]
    ring
  have hval : ∫ b : Fin k → E × E,
      -(fderiv ℝ (ρ t₀) (a₀, b) (fieldA m G F a₀ b, fieldB m G F a₀ b))
      = -(fderiv ℝ (marginal (ρ t₀)) a₀ (fieldS m G F a₀))
        - ∑ i, ∑ j, ∫ b : Fin k → E × E, fderiv ℝ (ρ t₀) (a₀, b)
          ((Pi.single i ((0 : E), F ((a₀ i).1 - (b j).1)) : Fin s → E × E),
            (0 : Fin k → E × E)) := by
    rw [integral_congr_ae (ae_of_all _ hsplit), integral_sub iSC iB, integral_sub iSn iCC,
      integral_neg, hB0, sub_zero, hsum,
      fderiv_marginal_apply m G F ρ t₀ a₀ hd0 hE (fieldS m G F a₀)]
  rw [hval] at hT
  exact hT

end Assembly

/-! ## The hierarchy through the next reduced distribution function -/

section Slicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An integral over the further bodies is an integral over one of them of the integral over the
others. -/
theorem integral_insertNth {n : ℕ} (j : Fin (n + 1)) (Ψ : (Fin (n + 1) → E × E) → ℝ)
    (hΨ : Integrable Ψ) :
    ∫ b, Ψ b = ∫ y : E × E, ∫ c : Fin n → E × E, Ψ (Fin.insertNth j y c) := by
  have hmp := bt_measurePreserving_insertNth (E := E) j
  have hint : Integrable
      (fun q : (E × E) × (Fin n → E × E) => Ψ (Fin.insertNth j q.1 q.2))
      ((volume : Measure (E × E)).prod (volume : Measure (Fin n → E × E))) :=
    hmp.integrable_comp_of_integrable hΨ
  exact (bt_integral_comp hmp hΨ).symm.trans (integral_prod _ hint)

/-- For almost every phase point of one further body, the slice over the others is integrable. -/
theorem integrable_insertNth_section {n : ℕ} (j : Fin (n + 1))
    (Ψ : (Fin (n + 1) → E × E) → ℝ) (hΨ : Integrable Ψ) :
    ∀ᵐ y : E × E, Integrable (fun c : Fin n → E × E => Ψ (Fin.insertNth j y c)) := by
  have hint : Integrable
      (fun q : (E × E) × (Fin n → E × E) => Ψ (Fin.insertNth j q.1 q.2))
      ((volume : Measure (E × E)).prod (volume : Measure (Fin n → E × E))) :=
    (bt_measurePreserving_insertNth (E := E) j).integrable_comp_of_integrable hΨ
  exact hint.prod_right_ae

end Slicing

section Next

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The reduced distribution function of the kept bodies together with the further body `j`,
which sits at the phase point `y`: the density integrated over the other further bodies. For
`j = 0` this is the `(s + 1)`-body reduced distribution function. -/
noncomputable def marginalNext {s n : ℕ}
    (R : (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ) (j : Fin (n + 1))
    (a : Fin s → E × E) (y : E × E) : ℝ :=
  ∫ c : Fin n → E × E, R (a, Fin.insertNth j y c)

/-- Derivative of the `(s + 1)`-body reduced distribution function in the kept variables. -/
theorem fderiv_marginalNext_apply {s n : ℕ}
    (R : (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ) (hR : Differentiable ℝ R)
    (a₀ : Fin s → E × E) {ε : ℝ} (hε : 0 < ε) (g : (Fin (n + 1) → E × E) → ℝ)
    (hb : ∀ a ∈ ball a₀ ε, ∀ b, |R (a, b)| + ‖fderiv ℝ R (a, b)‖ ≤ g b)
    (j : Fin (n + 1)) (y : E × E)
    (hgy : Integrable (fun c : Fin n → E × E => g (Fin.insertNth j y c)))
    (h : Fin s → E × E) :
    fderiv ℝ (fun a => marginalNext R j a y) a₀ h
      = ∫ c : Fin n → E × E, fderiv ℝ R (a₀, Fin.insertNth j y c) (h, 0) := by
  haveI : FiniteDimensional ℝ (Fin s → E × E) := inferInstance
  haveI : BorelSpace (Fin s → E × E) := inferInstance
  haveI : BorelSpace (Fin (n + 1) → E × E) := inferInstance
  have hι : Measurable
      (fun c : Fin n → E × E => (Fin.insertNth j y c : Fin (n + 1) → E × E)) :=
    (bt_measurePreserving_insertNth (E := E) j).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hD := hasFDerivAt_integral_inl R hR
    (fun c : Fin n → E × E => (Fin.insertNth j y c : Fin (n + 1) → E × E)) hι a₀ hε
    (fun c => g (Fin.insertNth j y c)) hgy (fun a ha c => hb a ha (Fin.insertNth j y c))
  have hfun : (fun a => marginalNext R j a y)
      = fun a => ∫ c : Fin n → E × E, R (a, Fin.insertNth j y c) := rfl
  rw [hfun, hD.fderiv]
  exact integral_comp_inl_apply R
    (fun c : Fin n → E × E => (Fin.insertNth j y c : Fin (n + 1) → E × E)) hι a₀ hε
    (fun c => g (Fin.insertNth j y c)) hgy (fun a ha c => hb a ha (Fin.insertNth j y c)) h

/-- **The pair term through the next reduced distribution function.** The integral over all
further bodies of the derivative of the density in the momentum of the kept body `i` along the
force of the further body `j` is the integral, over the phase point `y` of that body alone, of the
derivative of the reduced distribution function of the kept bodies and body `j` along the force
`F (x_i - y)`. -/
theorem pair_term_eq_next (m : ℝ) (G F : E → E) (hF : Measurable F) {s n : ℕ}
    (ρ : ℝ → (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ) (t₀ : ℝ) (a₀ : Fin s → E × E)
    (hd0 : Differentiable ℝ (ρ t₀)) (hE : Envelope m G F ρ t₀ a₀) (i : Fin s)
    (j : Fin (n + 1)) :
    ∫ b : Fin (n + 1) → E × E, fderiv ℝ (ρ t₀) (a₀, b)
        ((Pi.single i ((0 : E), F ((a₀ i).1 - (b j).1)) : Fin s → E × E),
          (0 : Fin (n + 1) → E × E))
      = ∫ y : E × E, fderiv ℝ (fun a => marginalNext (ρ t₀) j a y) a₀
          (Pi.single i ((0 : E), F ((a₀ i).1 - y.1))) := by
  have iC : Integrable (fun b : Fin (n + 1) → E × E => fderiv ℝ (ρ t₀) (a₀, b)
      ((Pi.single i ((0 : E), F ((a₀ i).1 - (b j).1)) : Fin s → E × E),
        (0 : Fin (n + 1) → E × E))) :=
    integrable_fderiv_apply m G F ρ t₀ a₀ hE _ (measurable_crossVec F hF a₀ i j)
      (fun b => norm_crossVec_le_weight m G F a₀ b i j)
  obtain ⟨ε, hε, g, hg, hb⟩ := ck_envelope_kept m G F ρ t₀ a₀ hE
  rw [integral_insertNth j _ iC]
  refine integral_congr_ae ?_
  filter_upwards [integrable_insertNth_section j g hg] with y hgy
  rw [fderiv_marginalNext_apply (ρ t₀) hd0 a₀ hε g hb j y hgy]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  beta_reduce
  rw [Fin.insertNth_apply_same]

/-- **The BBGKY hierarchy through the next reduced distribution functions.** With at least one
further body, the time derivative of the reduced distribution function of the `s` kept bodies is
minus its own Liouville flow minus, for every kept body `i` and every further body `j`, the force
of body `j` on body `i` averaged over the reduced distribution function of the kept bodies and
body `j`. No symmetry of the density is assumed. -/
theorem bbgky_next (m : ℝ) (G F : E → E) (hG : Measurable G) (hF : Measurable F) {s n : ℕ}
    (ρ : ℝ → (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ) (t₀ : ℝ) (a₀ : Fin s → E × E)
    (hdiff : ∀ᶠ t in 𝓝 t₀, Differentiable ℝ (ρ t))
    (hL : ∀ᶠ t in 𝓝 t₀, ∀ z, Liouville m G F ρ t z)
    (hE : Envelope m G F ρ t₀ a₀) :
    HasDerivAt (fun τ => marginal (ρ τ) a₀)
      (-(fderiv ℝ (marginal (ρ t₀)) a₀ (fieldS m G F a₀))
        - ∑ i, ∑ j, ∫ y : E × E, fderiv ℝ (fun a => marginalNext (ρ t₀) j a y) a₀
            (Pi.single i ((0 : E), F ((a₀ i).1 - y.1)))) t₀ := by
  have h1 := bbgky_first_form m G F hG hF ρ t₀ a₀ hdiff hL hE
  have h2 : (∑ i, ∑ j, ∫ b : Fin (n + 1) → E × E, fderiv ℝ (ρ t₀) (a₀, b)
      ((Pi.single i ((0 : E), F ((a₀ i).1 - (b j).1)) : Fin s → E × E),
        (0 : Fin (n + 1) → E × E)))
      = ∑ i, ∑ j, ∫ y : E × E, fderiv ℝ (fun a => marginalNext (ρ t₀) j a y) a₀
          (Pi.single i ((0 : E), F ((a₀ i).1 - y.1))) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      pair_term_eq_next m G F hF ρ t₀ a₀ hdiff.self_of_nhds hE i j
  rw [h2] at h1
  exact h1

/-- Placing a body at the place `j` is placing it first and then moving the labels by a cycle. -/
theorem insertNth_eq_cons_comp {α : Type*} {n : ℕ} (j : Fin (n + 1)) (y : α) (c : Fin n → α) :
    (Fin.insertNth j y c : Fin (n + 1) → α) = (Fin.cons y c : Fin (n + 1) → α) ∘ j.cycleRange := by
  funext i
  refine (Fin.forall_iff_succAbove (P := fun i =>
    (Fin.insertNth j y c : Fin (n + 1) → α) i
      = ((Fin.cons y c : Fin (n + 1) → α) ∘ j.cycleRange) i) j).mpr ⟨?_, fun l => ?_⟩ i
  · rw [Fin.insertNth_apply_same, Function.comp_apply, Fin.cycleRange_self, Fin.cons_zero]
  · rw [Fin.insertNth_apply_succAbove, Function.comp_apply, Fin.cycleRange_succAbove,
      Fin.cons_succ]

/-- For a density that does not change when the further bodies exchange their labels, the reduced
distribution function of the kept bodies and one further body is the same for every further
body. -/
theorem marginalNext_eq_of_symm {s n : ℕ}
    (R : (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (a : Fin s → E × E) (b : Fin (n + 1) → E × E),
      R (a, b ∘ σ) = R (a, b))
    (j : Fin (n + 1)) (a : Fin s → E × E) (y : E × E) :
    marginalNext R j a y = marginalNext R 0 a y := by
  unfold marginalNext
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  beta_reduce
  rw [insertNth_eq_cons_comp j y c, hsymm j.cycleRange a (Fin.cons y c), Fin.insertNth_zero']

/-- **The BBGKY hierarchy.** Let the density of `N = s + n + 1` identical bodies solve Liouville's
equation near `t₀`, with the decay hypothesis, and let it be unchanged at `t₀` when the further
bodies exchange their labels. Then the reduced distribution function `f_s` of the `s` kept bodies
satisfies: its time derivative is minus its own Liouville flow minus `N - s = n + 1` times the sum
over the kept bodies `i` of the force `F (x_i - y)` of one further body at the phase point `y`,
averaged over the `(s + 1)`-body reduced distribution function. -/
theorem bbgky (m : ℝ) (G F : E → E) (hG : Measurable G) (hF : Measurable F) {s n : ℕ}
    (ρ : ℝ → (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ) (t₀ : ℝ) (a₀ : Fin s → E × E)
    (hdiff : ∀ᶠ t in 𝓝 t₀, Differentiable ℝ (ρ t))
    (hL : ∀ᶠ t in 𝓝 t₀, ∀ z, Liouville m G F ρ t z)
    (hE : Envelope m G F ρ t₀ a₀)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (a : Fin s → E × E) (b : Fin (n + 1) → E × E),
      ρ t₀ (a, b ∘ σ) = ρ t₀ (a, b)) :
    HasDerivAt (fun τ => marginal (ρ τ) a₀)
      (-(fderiv ℝ (marginal (ρ t₀)) a₀ (fieldS m G F a₀))
        - ((n + 1 : ℕ) : ℝ) * ∑ i, ∫ y : E × E,
            fderiv ℝ (fun a => marginalNext (ρ t₀) 0 a y) a₀
              (Pi.single i ((0 : E), F ((a₀ i).1 - y.1)))) t₀ := by
  have h1 := bbgky_next m G F hG hF ρ t₀ a₀ hdiff hL hE
  have hfun : ∀ (j : Fin (n + 1)) (y : E × E),
      (fun a => marginalNext (ρ t₀) j a y) = fun a => marginalNext (ρ t₀) 0 a y :=
    fun j y => funext fun a => marginalNext_eq_of_symm (ρ t₀) hsymm j a y
  have h2 : (∑ i : Fin s, ∑ j : Fin (n + 1), ∫ y : E × E,
      fderiv ℝ (fun a => marginalNext (ρ t₀) j a y) a₀
        (Pi.single i ((0 : E), F ((a₀ i).1 - y.1))))
      = ((n + 1 : ℕ) : ℝ) * ∑ i : Fin s, ∫ y : E × E,
          fderiv ℝ (fun a => marginalNext (ρ t₀) 0 a y) a₀
            (Pi.single i ((0 : E), F ((a₀ i).1 - y.1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), (∫ y : E × E,
        fderiv ℝ (fun a => marginalNext (ρ t₀) j a y) a₀
          (Pi.single i ((0 : E), F ((a₀ i).1 - y.1))))
        = ∫ y : E × E, fderiv ℝ (fun a => marginalNext (ρ t₀) 0 a y) a₀
          (Pi.single i ((0 : E), F ((a₀ i).1 - y.1))) := fun j _ =>
      integral_congr_ae (ae_of_all _ fun y => by
        beta_reduce
        rw [hfun j y])
    rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [h2] at h1
  exact h1

/-- Integrating the reduced distribution function of the kept bodies and one further body over
the phase point of that body gives the reduced distribution function of the kept bodies. -/
theorem marginal_eq_integral_marginalNext {s n : ℕ}
    (R : (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ) (j : Fin (n + 1)) (a : Fin s → E × E)
    (hint : Integrable (fun b : Fin (n + 1) → E × E => R (a, b))) :
    marginal R a = ∫ y : E × E, marginalNext R j a y :=
  integral_insertNth j (fun b : Fin (n + 1) → E × E => R (a, b)) hint

end Next

section Resplit

variable {E : Type*}

/-- The same density with the labels split one place later: the first further body is counted
among the kept ones. -/
def resplit {s n : ℕ} (R : (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ)
    (z : (Fin (s + 1) → E × E) × (Fin n → E × E)) : ℝ :=
  R (Fin.init z.1, Fin.cons (z.1 (Fin.last s)) z.2)

end Resplit

section NextIsMarginal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The next function is the `(s + 1)`-body reduced distribution function.** With the first
further body counted among the kept ones, `marginalNext` at the place `0` is the reduced
distribution function of `s + 1` bodies, evaluated at the kept bodies followed by the extra one. -/
theorem marginalNext_zero_eq_marginal_resplit {s n : ℕ}
    (R : (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ) (a : Fin s → E × E) (y : E × E) :
    marginalNext R 0 a y = marginal (resplit R) (Fin.snoc a y) := by
  unfold marginalNext marginal resplit
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  dsimp only
  rw [Fin.insertNth_zero', Fin.init_snoc, Fin.snoc_last]

end NextIsMarginal

/-! ## Densities of bounded support satisfy the decay hypothesis -/

section Slice

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Chain rule on a time slice: the derivative of the density in the phase variables at a fixed
time is the full derivative in time and phase space restricted to the phase directions. -/
theorem cs_fderiv_slice (ρ : ℝ → Z → ℝ) (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (t : ℝ) (z : Z) :
    fderiv ℝ (ρ t) z
      = (fderiv ℝ (Function.uncurry ρ) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ Z) :=
  ((hρ.differentiable one_ne_zero (t, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)).fderiv

/-- For a density that is continuously differentiable in time and phase space together, the
derivative in the phase variables is continuous in time and phase point jointly. -/
theorem cs_continuous_fderiv_slice (ρ : ℝ → Z → ℝ) (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) :
    Continuous (fun q : ℝ × Z => fderiv ℝ (ρ q.1) q.2) := by
  have hc : Continuous (fun _ : ℝ × Z => ContinuousLinearMap.inr ℝ ℝ Z) := continuous_const
  have h1 : Continuous (fun q : ℝ × Z =>
      (fderiv ℝ (Function.uncurry ρ) q).comp (ContinuousLinearMap.inr ℝ ℝ Z)) :=
    (hρ.continuous_fderiv one_ne_zero).clm_comp hc
  exact h1.congr fun q => (cs_fderiv_slice ρ hρ q.1 q.2).symm

/-- A function that vanishes at every point of norm larger than `r` has zero derivative at every
such point. -/
theorem cs_fderiv_eq_zero_of_norm_lt (f : Z → ℝ) (r : ℝ) (hf : ∀ z : Z, r < ‖z‖ → f z = 0)
    (z₀ : Z) (hz₀ : r < ‖z₀‖) : fderiv ℝ f z₀ = 0 :=
  fderiv_of_notMem_tsupport ℝ fun h =>
    not_le.mpr hz₀
      (closure_minimal (fun z hz => not_lt.mp fun hlt => Function.mem_support.mp hz (hf z hlt))
        (isClosed_le continuous_norm continuous_const) h)

end Slice

section Weight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For continuous forces the size of the phase-space velocity depends continuously on the phase
point of all the bodies. -/
theorem cs_continuous_weight (m : ℝ) (G F : E → E) (hG : Continuous G) (hF : Continuous F)
    {s k : ℕ} :
    Continuous (fun z : (Fin s → E × E) × (Fin k → E × E) => weight m G F z.1 z.2) := by
  unfold weight
  fun_prop

/-- The quantity bounded in the decay hypothesis is continuous in time and phase point jointly. -/
theorem cs_continuous_bound (m : ℝ) (G F : E → E) (hG : Continuous G) (hF : Continuous F)
    {s k : ℕ} (ρ : ℝ → (Fin s → E × E) × (Fin k → E × E) → ℝ)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) :
    Continuous (fun q : ℝ × (Fin s → E × E) × (Fin k → E × E) =>
      (|ρ q.1 q.2| + ‖fderiv ℝ (ρ q.1) q.2‖) * weight m G F q.2.1 q.2.2) :=
  (hρ.continuous.abs.add (cs_continuous_fderiv_slice ρ hρ).norm).mul
    ((cs_continuous_weight m G F hG hF).comp continuous_snd)

end Weight

section Support

variable {E : Type*} [NormedAddCommGroup E]

/-- **Bounded support.** Near the time `t₀` the density vanishes unless the phase point of every
body, kept or further, lies in one ball: for some radius `r`, a phase point `z` with
`ρ t z ≠ 0` has every position and momentum pair of norm at most `r`. -/
def BoundedSupport {s k : ℕ} (ρ : ℝ → (Fin s → E × E) × (Fin k → E × E) → ℝ) (t₀ : ℝ) : Prop :=
  ∃ r : ℝ, ∀ᶠ t in 𝓝 t₀, ∀ z : (Fin s → E × E) × (Fin k → E × E), ρ t z ≠ 0 →
    (∀ i, ‖z.1 i‖ ≤ r) ∧ ∀ j, ‖z.2 j‖ ≤ r

/-- A phase point all of whose bodies lie in the ball of radius `r` has norm at most
`max r 0`. -/
theorem cs_norm_le_of_components {s k : ℕ} (z : (Fin s → E × E) × (Fin k → E × E)) (r : ℝ)
    (hA : ∀ i, ‖z.1 i‖ ≤ r) (hB : ∀ j, ‖z.2 j‖ ≤ r) : ‖z‖ ≤ max r 0 := by
  have h0 : (0 : ℝ) ≤ max r 0 := le_max_right r 0
  have h1 := (pi_norm_le_iff_of_nonneg h0).mpr fun i => (hA i).trans (le_max_left r 0)
  have h2 := (pi_norm_le_iff_of_nonneg h0).mpr fun j => (hB j).trans (le_max_left r 0)
  rw [Prod.norm_def]
  exact max_le h1 h2

/-- Bounded support in terms of the norm of the whole phase point. -/
theorem cs_norm_form {s k : ℕ} (ρ : ℝ → (Fin s → E × E) × (Fin k → E × E) → ℝ) (t₀ : ℝ)
    (h : BoundedSupport ρ t₀) :
    ∃ r : ℝ, ∀ᶠ t in 𝓝 t₀, ∀ z : (Fin s → E × E) × (Fin k → E × E), r < ‖z‖ → ρ t z = 0 := by
  obtain ⟨r, hr⟩ := h
  refine ⟨max r 0, hr.mono fun t ht z hz => ?_⟩
  by_contra hne
  obtain ⟨hA, hB⟩ := ht z hne
  exact not_le.mpr hz (cs_norm_le_of_components z r hA hB)

end Support

section Envelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A constant on a closed ball of phase points of the further bodies, and zero outside it, is
integrable. -/
theorem cs_integrable_bound {k : ℕ} (r C : ℝ) :
    Integrable ((closedBall (0 : Fin k → E × E) r).indicator fun _ => C) := by
  haveI : IsFiniteMeasureOnCompacts (volume : Measure (Fin k → E × E)) := inferInstance
  haveI : OpensMeasurableSpace (Fin k → E × E) := inferInstance
  have h : IntegrableOn (fun _ : Fin k → E × E => C) (closedBall (0 : Fin k → E × E) r) volume :=
    integrableOn_const measure_closedBall_lt_top.ne enorm_ne_top
  exact h.integrable_indicator measurableSet_closedBall

/-- **The decay hypothesis holds for densities of bounded support.** If the forces are
continuous, the density is continuously differentiable in time and phase space together, and it has bounded
support near the time `t₀`, then the decay hypothesis holds at every kept configuration. -/
theorem envelope_of_bounded_support (m : ℝ) (G F : E → E) (hG : Continuous G) (hF : Continuous F)
    {s k : ℕ} (ρ : ℝ → (Fin s → E × E) × (Fin k → E × E) → ℝ) (t₀ : ℝ) (a₀ : Fin s → E × E)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hsupp : BoundedSupport ρ t₀) :
    Envelope m G F ρ t₀ a₀ := by
  obtain ⟨r, hr⟩ := cs_norm_form ρ t₀ hsupp
  obtain ⟨δ, hδ, hδr⟩ := Metric.eventually_nhds_iff_ball.mp hr
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ δ).prod ((isCompact_closedBall a₀ δ).prod
    (isCompact_closedBall (0 : Fin k → E × E) r))).exists_bound_of_continuousOn
      (cs_continuous_bound m G F hG hF ρ hρ).continuousOn
  refine ⟨δ, hδ, (closedBall (0 : Fin k → E × E) r).indicator (fun _ => C),
    cs_integrable_bound r C, fun t ht a ha b => ?_⟩
  by_cases hb : b ∈ closedBall (0 : Fin k → E × E) r
  · have hg : (closedBall (0 : Fin k → E × E) r).indicator (fun _ => C) b = C :=
      Set.indicator_of_mem hb (fun _ => C)
    rw [hg]
    exact (Real.le_norm_self _).trans (hC (t, a, b) (Set.mk_mem_prod (ball_subset_closedBall ht)
      (Set.mk_mem_prod (ball_subset_closedBall ha) hb)))
  · have hg : (closedBall (0 : Fin k → E × E) r).indicator (fun _ => C) b = 0 :=
      Set.indicator_of_notMem hb (fun _ => C)
    have hlt : r < ‖(a, b)‖ :=
      (not_le.mp fun h => hb (mem_closedBall_zero_iff.mpr h)).trans_le (le_max_right ‖a‖ ‖b‖)
    have h0 : ρ t (a, b) = 0 := hδr t ht (a, b) hlt
    have h1 : fderiv ℝ (ρ t) (a, b) = 0 :=
      cs_fderiv_eq_zero_of_norm_lt (ρ t) r (hδr t ht) (a, b) hlt
    rw [hg, h0, h1, abs_zero, ContinuousLinearMap.opNorm_zero, add_zero, zero_mul]

end Envelope

/-! ## The hierarchy for densities of bounded support -/

section SliceRegularity

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Every time slice of a density that is continuously differentiable in time and phase space
together is differentiable in phase space. -/
theorem differentiable_slice (ρ : ℝ → Z → ℝ) (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (t : ℝ) :
    Differentiable ℝ (ρ t) :=
  (hρ.differentiable one_ne_zero).comp ((differentiable_const t).prodMk differentiable_id)

end SliceRegularity

section BoundedSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The BBGKY hierarchy for densities of bounded support, first form.** Continuous forces, a
density that is continuously differentiable in time and phase space together and has bounded
support near the time `t₀`, and Liouville's equation near `t₀`: no further hypothesis. -/
theorem bbgky_first_form_of_bounded_support (m : ℝ) (G F : E → E) (hG : Continuous G)
    (hF : Continuous F) {s k : ℕ} (ρ : ℝ → (Fin s → E × E) × (Fin k → E × E) → ℝ) (t₀ : ℝ)
    (a₀ : Fin s → E × E) (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hsupp : BoundedSupport ρ t₀)
    (hL : ∀ᶠ t in 𝓝 t₀, ∀ z, Liouville m G F ρ t z) :
    HasDerivAt (fun τ => marginal (ρ τ) a₀)
      (-(fderiv ℝ (marginal (ρ t₀)) a₀ (fieldS m G F a₀))
        - ∑ i, ∑ j, ∫ b : Fin k → E × E, fderiv ℝ (ρ t₀) (a₀, b)
            ((Pi.single i ((0 : E), F ((a₀ i).1 - (b j).1)) : Fin s → E × E),
              (0 : Fin k → E × E))) t₀ :=
  bbgky_first_form m G F hG.measurable hF.measurable ρ t₀ a₀
    (Filter.Eventually.of_forall fun t => differentiable_slice ρ hρ t) hL
    (envelope_of_bounded_support m G F hG hF ρ t₀ a₀ hρ hsupp)

/-- **The BBGKY hierarchy for densities of bounded support, through the next reduced distribution
functions.** No symmetry is assumed. -/
theorem bbgky_next_of_bounded_support (m : ℝ) (G F : E → E) (hG : Continuous G)
    (hF : Continuous F) {s n : ℕ} (ρ : ℝ → (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ)
    (t₀ : ℝ) (a₀ : Fin s → E × E) (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hsupp : BoundedSupport ρ t₀)
    (hL : ∀ᶠ t in 𝓝 t₀, ∀ z, Liouville m G F ρ t z) :
    HasDerivAt (fun τ => marginal (ρ τ) a₀)
      (-(fderiv ℝ (marginal (ρ t₀)) a₀ (fieldS m G F a₀))
        - ∑ i, ∑ j, ∫ y : E × E, fderiv ℝ (fun a => marginalNext (ρ t₀) j a y) a₀
            (Pi.single i ((0 : E), F ((a₀ i).1 - y.1)))) t₀ :=
  bbgky_next m G F hG.measurable hF.measurable ρ t₀ a₀
    (Filter.Eventually.of_forall fun t => differentiable_slice ρ hρ t) hL
    (envelope_of_bounded_support m G F hG hF ρ t₀ a₀ hρ hsupp)

/-- **The BBGKY hierarchy for densities of bounded support.** For `N = s + n + 1` identical bodies
with continuous outer and pair forces, let the density be continuously differentiable in time and
phase space together, have bounded support near the time `t₀`, solve Liouville's
equation near `t₀`, and be unchanged at `t₀` when the further bodies exchange their labels. Then
the time derivative of the reduced distribution function of the `s` kept bodies is minus its own
Liouville flow minus `N - s` times the sum over the kept bodies of the force of one further body
averaged over the `(s + 1)`-body reduced distribution function. -/
theorem bbgky_of_bounded_support (m : ℝ) (G F : E → E) (hG : Continuous G) (hF : Continuous F)
    {s n : ℕ} (ρ : ℝ → (Fin s → E × E) × (Fin (n + 1) → E × E) → ℝ) (t₀ : ℝ)
    (a₀ : Fin s → E × E) (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hsupp : BoundedSupport ρ t₀)
    (hL : ∀ᶠ t in 𝓝 t₀, ∀ z, Liouville m G F ρ t z)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (a : Fin s → E × E) (b : Fin (n + 1) → E × E),
      ρ t₀ (a, b ∘ σ) = ρ t₀ (a, b)) :
    HasDerivAt (fun τ => marginal (ρ τ) a₀)
      (-(fderiv ℝ (marginal (ρ t₀)) a₀ (fieldS m G F a₀))
        - ((n + 1 : ℕ) : ℝ) * ∑ i, ∫ y : E × E,
            fderiv ℝ (fun a => marginalNext (ρ t₀) 0 a y) a₀
              (Pi.single i ((0 : E), F ((a₀ i).1 - y.1)))) t₀ :=
  bbgky m G F hG.measurable hF.measurable ρ t₀ a₀
    (Filter.Eventually.of_forall fun t => differentiable_slice ρ hρ t) hL
    (envelope_of_bounded_support m G F hG hF ρ t₀ a₀ hρ hsupp) hsymm

end BoundedSupport

end W48_T0117

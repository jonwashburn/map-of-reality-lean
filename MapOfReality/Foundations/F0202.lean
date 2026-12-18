import Mathlib

/-!
# W44 F-0202: a wave law on the 24 bonds with no direction term at second order

## The setting, built from its own definitions

* **The 24 bonds** (`bonds24`), in coordinates with the tick first and half cube edges for places: the two
  steps of two ticks with no change of place (`unitBonds`), the sixteen steps of one tick forward or back with
  one of the eight half-steps of a move (`toneBonds`), and the six steps of one cube edge with no tick
  (`edgeBonds`). `bonds24_count`, `bonds24_shape` and `bonds24_sphere` give the class sizes 2, 16, 6, no
  repeats, the shape of every bond in each class, the common squared length and closure under reversal.
* **The scalar law with equal weight** (`bondLaw φ X`): `Σ_b (φ(X) - φ(X + b))` over the 24 bonds, each with
  weight one; the law asks that this be zero at every event. `equalWeight_iff`: any common nonzero weight
  gives the same law.
* **Decaying waves**: `wave E k`, the real wave `e^{-E t} cos(k·x)`, and `cwave E k`, the complex plane wave
  `e^{-E t} e^{i k·x}`, with decay rate `E` per tick and wave vector `k` per half cube edge.
* **A decay rate at `k`** (`IsDecayRate k E`): a number `E ≥ 0` whose real decaying wave solves the law at
  every event.

## What is proved

1. **Exactly one decay rate at every wave vector.** `bondLaw_wave`, `bondLaw_cwave`: the law multiplies a
   decaying wave by `-4` times the shell polynomial `τ² + 4Pτ + Σ cos² k_j - 8` at `τ = cosh E`,
   `P = cos k₀ cos k₁ cos k₂`. This is computed from the 24 bonds; nothing about it is a hypothesis.
   `shell_iff_tau`: the polynomial has exactly one root `τ ≥ 1`, in closed form
   `tau k = -2P + √(4P² + 8 - Σ cos² k_j)`. `existsUnique_decayRate`: exactly one decay rate,
   `rate k = arcosh (tau k)`. `wave_solves_iff_abs`: a real rate of either sign solves exactly when its absolute
   value is `rate k`. `existsUnique_decayRate_cwave`: the same for the complex wave.
2. **Fourth order.** `cosh_rate_fourth_order`: along every direction `n` of length `L`,
   `(cosh E(κ n) - cosh(κ L))/κ⁴ → 0` as `κ → 0`. `cosh_rate_exp4`:
   `cosh E(κ n) = 1 + (L²/2) κ² + (L⁴/24) κ⁴ + o(κ⁴)`. `cosh_rate_coeffs`, `second_order_direction_free`: these
   coefficients are the only ones, so the direction enters through its length alone and no direction-dependent
   term stands at second order (nor at fourth). `rate_sq_fourth_order`, `rate_sq_div_sq`:
   `(E(κ n)² - (κ L)²)/κ⁴ → 0` and `E(κ n)²/κ² → L²`.
3. **Slope.** `rate_pos_iff`: the rate is positive exactly where the three cosines of the wave vector do not
   multiply to one. `rate_hasDerivAt_line`: wherever the rate is positive it has a derivative along every line,
   `rateSlope`, in closed form. `tau_hasDerivAt_line`: the time factor has one at every point.
4. **Speed limit.** `slope_bound_iff_speedIneq`: at a wave vector where the rate is positive, the bound
   `slope² ≤ |d|²` for all directions `d` (half a cube edge per tick) is equivalent to the one polynomial
   inequality `SpeedIneq` at the three cosines and the time factor there. `speedIneq_shell`: that inequality
   is proved here at every point of the shell with `τ ≥ 1`. `speed_limit`: so the bound holds wherever the rate
   is positive. `rate_segment_bound`: the rates at the two ends of a segment along which the rate stays
   positive differ by at most the distance of the wave vectors.

`F0202` states the four clauses together.

## Scope

* The waves are the single decaying waves `e^{-E t} cos(k·x)` and `e^{-E t} e^{i k·x}` with real `E` and real
  `k`. Rates come in pairs `E, -E`; the decay rate is the nonnegative one. Waves that change sign from tick to
  tick are outside this family.
* The long-wave statements are along each ray `κ ↦ κ n` separately, as `κ → 0` with `κ ≠ 0`; no uniformity in
  the direction is claimed. The first direction-dependent term of the rate is not computed here.
* The slope is a derivative along lines. Where the rate is zero no slope is claimed. The two-point bound is
  for segments along which the rate stays positive.
* The speed limit is in the units of the file: wave vector per half cube edge, rate per tick.
* Every statement is about the scalar equal-weight law as defined here. That this law is the law of any wave
  in nature, that it is light's law, that the accepted law of motion posts on these bonds, and that a decay
  rate is a frequency in time are not used in any proof and are not derived here.
-/

open Real Filter Topology

namespace W44_F0202

noncomputable section

/-! ## 1. The 24 bonds -/

/-- An event: entry `0` counts ticks, entries `1, 2, 3` count half cube edges along the three axes of space. -/
abbrev Ev := Fin 4 → ℤ

/-- A wave vector, per half cube edge, along the three axes of space. -/
abbrev K3 := Fin 3 → ℝ

/-- The two steps of two ticks with no change of place. -/
def unitBonds : List Ev := [![2, 0, 0, 0], ![-2, 0, 0, 0]]

/-- The sixteen steps of one tick forward or back, each with one of the eight half-steps of a move (half a cube
diagonal). -/
def toneBonds : List Ev :=
  [![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1],
   ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, -1],
   ![-1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, 1, -1, 1], ![-1, 1, -1, -1],
   ![-1, -1, 1, 1], ![-1, -1, 1, -1], ![-1, -1, -1, 1], ![-1, -1, -1, -1]]

/-- The six steps of one cube edge with no tick. -/
def edgeBonds : List Ev :=
  [![0, 2, 0, 0], ![0, -2, 0, 0], ![0, 0, 2, 0], ![0, 0, -2, 0], ![0, 0, 0, 2], ![0, 0, 0, -2]]

/-- **The 24 bonds**: the two-tick steps, the one-tick steps and the cube edges. -/
def bonds24 : List Ev := unitBonds ++ toneBonds ++ edgeBonds

/-- The three classes have 2, 16 and 6 bonds, 24 in all, and no bond is listed twice. -/
theorem bonds24_count :
    unitBonds.length = 2 ∧ toneBonds.length = 16 ∧ edgeBonds.length = 6 ∧ bonds24.length = 24 ∧
      bonds24.Nodup := by
  decide

/-- The shape of each class: a two-tick step moves two ticks and no place; a one-tick step has every entry `1`
or `-1`; a cube edge has no tick and moves two half edges along exactly one axis. -/
theorem bonds24_shape :
    (∀ b ∈ unitBonds, (b 0 = 2 ∨ b 0 = -2) ∧ b 1 = 0 ∧ b 2 = 0 ∧ b 3 = 0) ∧
    (∀ b ∈ toneBonds, ∀ i, b i = 1 ∨ b i = -1) ∧
    (∀ b ∈ edgeBonds, b 0 = 0 ∧ b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 = 4 ∧
      (b 1 = 0 ∧ b 2 = 0 ∨ b 1 = 0 ∧ b 3 = 0 ∨ b 2 = 0 ∧ b 3 = 0)) := by
  decide

/-- Every bond has squared length `4` in these coordinates, and the reverse of a bond is a bond. -/
theorem bonds24_sphere :
    (∀ b ∈ bonds24, b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 = 4) ∧ (∀ b ∈ bonds24, -b ∈ bonds24) := by
  decide

/-! ## 2. The scalar law with equal weight on the 24 bonds, and its decaying waves -/

/-- **The scalar wave law giving the 24 bonds equal weight**: the left side of the law at the event `X`,
`Σ_b (φ(X) - φ(X + b))`, the sum over the 24 bonds, each with weight one. The law is `bondLaw φ X = 0` at every
event. The field may take real or complex values. -/
def bondLaw {A : Type*} [AddCommGroup A] (φ : Ev → A) (X : Ev) : A :=
  (bonds24.map fun b => φ X - φ (X + b)).sum

/-- One common weight `c ≠ 0` on all 24 bonds gives the same law as weight one. -/
theorem equalWeight_iff (c : ℝ) (hc : c ≠ 0) (φ : Ev → ℝ) (X : Ev) :
    (bonds24.map fun b => c * (φ X - φ (X + b))).sum = 0 ↔ bondLaw φ X = 0 := by
  rw [List.sum_map_mul_left, mul_eq_zero]
  constructor
  · intro h
    exact h.resolve_left hc
  · intro h
    exact Or.inr h

/-- The complex decaying plane wave at the event `X = (t, x)`: `e^{-E t} e^{i k·x}`, with decay rate `E` per tick
and wave vector `k` per half cube edge. -/
def cwave (E : ℝ) (k : K3) (X : Ev) : ℂ :=
  Complex.exp (-((E : ℂ) * (X 0 : ℂ)) +
    Complex.I * ((k 0 : ℂ) * (X 1 : ℂ) + (k 1 : ℂ) * (X 2 : ℂ) + (k 2 : ℂ) * (X 3 : ℂ)))

/-- The real decaying wave at the event `X = (t, x)`: `e^{-E t} cos(k·x)`. It is the real part of `cwave`. -/
def wave (E : ℝ) (k : K3) (X : Ev) : ℝ :=
  Real.exp (-(E * (X 0 : ℝ))) * Real.cos (k 0 * (X 1 : ℝ) + k 1 * (X 2 : ℝ) + k 2 * (X 3 : ℝ))

theorem cwave_re (E : ℝ) (k : K3) (X : Ev) : (cwave E k X).re = wave E k X := by
  have e : -((E : ℂ) * (X 0 : ℂ)) +
      Complex.I * ((k 0 : ℂ) * (X 1 : ℂ) + (k 1 : ℂ) * (X 2 : ℂ) + (k 2 : ℂ) * (X 3 : ℂ)) =
      ((-(E * (X 0 : ℝ)) : ℝ) : ℂ) +
        ((k 0 * (X 1 : ℝ) + k 1 * (X 2 : ℝ) + k 2 * (X 3 : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [cwave, e, Complex.exp_re, wave, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
    zero_add]

theorem cwave_add (E : ℝ) (k : K3) (X b : Ev) : cwave E k (X + b) = cwave E k X * cwave E k b := by
  unfold cwave
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add]
  ring

theorem cwave_ne_zero (E : ℝ) (k : K3) (X : Ev) : cwave E k X ≠ 0 := Complex.exp_ne_zero _

theorem wave_zero (E : ℝ) (k : K3) : wave E k 0 = 1 := by
  simp [wave]

/-- `e^{-E n}`: the factor of `n` ticks. -/
def tick (E : ℝ) (n : ℤ) : ℂ := Complex.exp (-((E : ℂ) * (n : ℂ)))

/-- `e^{i t n}`: the factor of `n` half edges along one axis. -/
def turn (t : ℝ) (n : ℤ) : ℂ := Complex.exp (Complex.I * ((t : ℂ) * (n : ℂ)))

theorem cwave_vec (E : ℝ) (k : K3) (a b c d : ℤ) :
    cwave E k ![a, b, c, d] = tick E a * turn (k 0) b * turn (k 1) c * turn (k 2) d := by
  show Complex.exp (-((E : ℂ) * (a : ℂ)) +
    Complex.I * ((k 0 : ℂ) * (b : ℂ) + (k 1 : ℂ) * (c : ℂ) + (k 2 : ℂ) * (d : ℂ))) = _
  rw [tick, turn, turn, turn, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

theorem tick_zero (E : ℝ) : tick E 0 = 1 := by
  rw [tick, Int.cast_zero, mul_zero, neg_zero, Complex.exp_zero]

theorem tick_one (E : ℝ) : tick E 1 = (Real.cosh E : ℂ) - (Real.sinh E : ℂ) := by
  rw [tick, Int.cast_one, mul_one, Complex.ofReal_cosh, Complex.ofReal_sinh, Complex.cosh_sub_sinh]

theorem tick_neg_one (E : ℝ) : tick E (-1) = (Real.cosh E : ℂ) + (Real.sinh E : ℂ) := by
  rw [tick, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg, Complex.ofReal_cosh, Complex.ofReal_sinh,
    Complex.cosh_add_sinh]

theorem tick_two (E : ℝ) : tick E 2 = ((Real.cosh E : ℂ) - (Real.sinh E : ℂ)) ^ 2 := by
  rw [← tick_one, tick, tick, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem tick_neg_two (E : ℝ) : tick E (-2) = ((Real.cosh E : ℂ) + (Real.sinh E : ℂ)) ^ 2 := by
  rw [← tick_neg_one, tick, tick, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem turn_zero (t : ℝ) : turn t 0 = 1 := by
  rw [turn, Int.cast_zero, mul_zero, mul_zero, Complex.exp_zero]

theorem turn_one (t : ℝ) : turn t 1 = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [turn, Int.cast_one, mul_one, mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem turn_neg_one (t : ℝ) : turn t (-1) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
  have e : Complex.I * ((t : ℂ) * ((-1 : ℤ) : ℂ)) = (-(t : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [turn, e, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

theorem turn_two (t : ℝ) : turn t 2 = ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) ^ 2 := by
  rw [← turn_one, turn, turn, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem turn_neg_two (t : ℝ) : turn t (-2) = ((Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I) ^ 2 := by
  rw [← turn_neg_one, turn, turn, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-! ## 3. The law on a decaying wave: the shell polynomial, computed from the 24 bonds -/

/-- **The shell polynomial of the law**, in the time factor `τ = cosh E` and the three cosines `c_j = cos k_j`:
`τ² + 4 c₀c₁c₂ τ + (c₀² + c₁² + c₂²) - 8`. `bondLaw_cwave` and `bondLaw_wave` prove that the law multiplies a
decaying wave by `-4` times this polynomial. -/
def shellRes (τ c0 c1 c2 : ℝ) : ℝ := τ ^ 2 + 4 * (c0 * c1 * c2) * τ + (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) - 8

/-- The two-tick steps: `Σ (1 - e(b)) = 4 - 4 cosh² E`. -/
theorem unit_sum (E : ℝ) (k : K3) :
    (unitBonds.map fun b => 1 - cwave E k b).sum = ((4 - 4 * cosh E ^ 2 : ℝ) : ℂ) := by
  simp only [unitBonds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cwave_vec, tick_two,
    tick_neg_two, turn_zero]
  push_cast
  linear_combination (2 : ℂ) * Complex.cosh_sq (E : ℂ)

/-- The one-tick steps: `Σ (1 - e(b)) = 16 - 16 c₀c₁c₂ cosh E`. -/
theorem tone_sum (E : ℝ) (k : K3) :
    (toneBonds.map fun b => 1 - cwave E k b).sum =
      ((16 - 16 * (cos (k 0) * cos (k 1) * cos (k 2)) * cosh E : ℝ) : ℂ) := by
  simp only [toneBonds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cwave_vec, tick_one,
    tick_neg_one, turn_one, turn_neg_one]
  push_cast
  ring

/-- The cube edges: `Σ (1 - e(b)) = 12 - 4 (c₀² + c₁² + c₂²)`. -/
theorem edge_sum (E : ℝ) (k : K3) :
    (edgeBonds.map fun b => 1 - cwave E k b).sum =
      ((12 - 4 * (cos (k 0) ^ 2 + cos (k 1) ^ 2 + cos (k 2) ^ 2) : ℝ) : ℂ) := by
  simp only [edgeBonds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cwave_vec, tick_zero,
    turn_zero, turn_two, turn_neg_two]
  push_cast
  linear_combination
    (-2 * (Complex.sin (k 0 : ℂ) ^ 2 + Complex.sin (k 1 : ℂ) ^ 2 + Complex.sin (k 2 : ℂ) ^ 2)) * Complex.I_sq +
      2 * Complex.sin_sq_add_cos_sq (k 0 : ℂ) + 2 * Complex.sin_sq_add_cos_sq (k 1 : ℂ) +
      2 * Complex.sin_sq_add_cos_sq (k 2 : ℂ)

/-- All 24 bonds: `Σ_b (1 - e(b)) = -4 · shellRes (cosh E) (cos k₀) (cos k₁) (cos k₂)`. -/
theorem bond_sum (E : ℝ) (k : K3) :
    (bonds24.map fun b => 1 - cwave E k b).sum =
      ((-4 * shellRes (cosh E) (cos (k 0)) (cos (k 1)) (cos (k 2)) : ℝ) : ℂ) := by
  rw [bonds24, List.map_append, List.map_append, List.sum_append, List.sum_append, unit_sum, tone_sum, edge_sum,
    shellRes]
  push_cast
  ring

/-- **The law on a complex decaying wave**: at every event it multiplies the wave by `-4` times the shell
polynomial at `τ = cosh E`, `c_j = cos k_j`. -/
theorem bondLaw_cwave (E : ℝ) (k : K3) (X : Ev) :
    bondLaw (cwave E k) X =
      cwave E k X * ((-4 * shellRes (cosh E) (cos (k 0)) (cos (k 1)) (cos (k 2)) : ℝ) : ℂ) := by
  have e : (fun b : Ev => cwave E k X - cwave E k (X + b)) = fun b => cwave E k X * (1 - cwave E k b) := by
    funext b
    rw [cwave_add]
    ring
  rw [bondLaw, e, List.sum_map_mul_left, bond_sum]

theorem re_list_sum (l : List Ev) (f : Ev → ℂ) : ((l.map f).sum).re = (l.map fun b => (f b).re).sum := by
  induction l with
  | nil => simp
  | cons b l ih => rw [List.map_cons, List.sum_cons, Complex.add_re, ih, List.map_cons, List.sum_cons]

/-- The law commutes with taking real parts. -/
theorem bondLaw_re (φ : Ev → ℂ) (X : Ev) : bondLaw (fun Y => (φ Y).re) X = (bondLaw φ X).re := by
  rw [bondLaw, bondLaw, re_list_sum]
  simp only [Complex.sub_re]

/-- **The law on a real decaying wave**: at every event it multiplies the wave by `-4` times the shell
polynomial at `τ = cosh E`, `c_j = cos k_j`. -/
theorem bondLaw_wave (E : ℝ) (k : K3) (X : Ev) :
    bondLaw (wave E k) X = wave E k X * (-4 * shellRes (cosh E) (cos (k 0)) (cos (k 1)) (cos (k 2))) := by
  have e : wave E k = fun Y => (cwave E k Y).re := funext fun Y => (cwave_re E k Y).symm
  calc bondLaw (wave E k) X = bondLaw (fun Y => (cwave E k Y).re) X := by rw [e]
    _ = (bondLaw (cwave E k) X).re := bondLaw_re _ X
    _ = wave E k X * (-4 * shellRes (cosh E) (cos (k 0)) (cos (k 1)) (cos (k 2))) := by
      rw [bondLaw_cwave, Complex.re_mul_ofReal, cwave_re]

/-- **The real wave solves the law at every event exactly when the shell polynomial vanishes.** -/
theorem wave_solves_iff (E : ℝ) (k : K3) :
    (∀ X : Ev, bondLaw (wave E k) X = 0) ↔ shellRes (cosh E) (cos (k 0)) (cos (k 1)) (cos (k 2)) = 0 := by
  constructor
  · intro h
    have h0 := h 0
    rw [bondLaw_wave, wave_zero, one_mul] at h0
    linarith
  · intro h X
    rw [bondLaw_wave, h, mul_zero, mul_zero]

/-- **The complex wave solves the law at one event, any event, exactly when the shell polynomial vanishes.** -/
theorem cwave_solves_iff (E : ℝ) (k : K3) (X : Ev) :
    bondLaw (cwave E k) X = 0 ↔ shellRes (cosh E) (cos (k 0)) (cos (k 1)) (cos (k 2)) = 0 := by
  rw [bondLaw_cwave, mul_eq_zero]
  constructor
  · intro h
    have h1 := h.resolve_left (cwave_ne_zero E k X)
    have h2 : (-4 * shellRes (cosh E) (cos (k 0)) (cos (k 1)) (cos (k 2)) : ℝ) = 0 := by exact_mod_cast h1
    linarith
  · intro h
    right
    rw [h, mul_zero, Complex.ofReal_zero]

/-! ## 4. The one time factor of at least one, in closed form -/

/-- The radicand of the root: `4 (c₀c₁c₂)² + 8 - (c₀² + c₁² + c₂²)`. -/
def disc (c0 c1 c2 : ℝ) : ℝ := 4 * (c0 * c1 * c2) ^ 2 + 8 - (c0 ^ 2 + c1 ^ 2 + c2 ^ 2)

/-- **The time factor in closed form**: `-2 c₀c₁c₂ + √(4 (c₀c₁c₂)² + 8 - (c₀² + c₁² + c₂²))`. -/
def root (c0 c1 c2 : ℝ) : ℝ := -2 * (c0 * c1 * c2) + √(disc c0 c1 c2)

theorem disc_ge {c0 c1 c2 : ℝ} (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) : 5 ≤ disc c0 c1 c2 := by
  unfold disc
  linarith [sq_nonneg (c0 * c1 * c2)]

theorem prod_sq_le_one {c0 c1 c2 : ℝ} (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) :
    (c0 * c1 * c2) ^ 2 ≤ 1 := by
  have h01 : c0 ^ 2 * c1 ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 h0) (sq_nonneg c1)]
  have h012 : c0 ^ 2 * c1 ^ 2 * c2 ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h01) (sq_nonneg c2)]
  have e : (c0 * c1 * c2) ^ 2 = c0 ^ 2 * c1 ^ 2 * c2 ^ 2 := by ring
  rw [e]
  exact h012

theorem prod_le_one {c0 c1 c2 : ℝ} (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) :
    c0 * c1 * c2 ≤ 1 := by
  nlinarith [prod_sq_le_one h0 h1 h2, sq_nonneg (c0 * c1 * c2 - 1)]

theorem neg_one_le_prod {c0 c1 c2 : ℝ} (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) :
    -1 ≤ c0 * c1 * c2 := by
  nlinarith [prod_sq_le_one h0 h1 h2, sq_nonneg (c0 * c1 * c2 + 1)]

theorem sqrt_disc_gt_two {c0 c1 c2 : ℝ} (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) :
    2 < √(disc c0 c1 c2) := by
  have hD := disc_ge h0 h1 h2
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ disc c0 c1 c2)
  have hr := Real.sqrt_nonneg (disc c0 c1 c2)
  by_contra hcon
  push_neg at hcon
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hcon)]

/-- **The shell polynomial factors through the root.** -/
theorem shellRes_factor {c0 c1 c2 : ℝ} (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) (τ : ℝ) :
    shellRes τ c0 c1 c2 = (τ - root c0 c1 c2) * (τ + root c0 c1 c2 + 4 * (c0 * c1 * c2)) := by
  have hD := disc_ge h0 h1 h2
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ disc c0 c1 c2)
  have hd : disc c0 c1 c2 = 4 * (c0 * c1 * c2) ^ 2 + 8 - (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) := rfl
  unfold shellRes root
  linear_combination hs + hd

theorem shellRes_root {c0 c1 c2 : ℝ} (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) :
    shellRes (root c0 c1 c2) c0 c1 c2 = 0 := by
  rw [shellRes_factor h0 h1 h2, sub_self, zero_mul]

/-- **The root is at least one.** -/
theorem root_ge_one {c0 c1 c2 : ℝ} (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) :
    1 ≤ root c0 c1 c2 := by
  have hD := disc_ge h0 h1 h2
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ disc c0 c1 c2)
  have hr := Real.sqrt_nonneg (disc c0 c1 c2)
  have hd : disc c0 c1 c2 = 4 * (c0 * c1 * c2) ^ 2 + 8 - (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) := rfl
  have hP := prod_le_one h0 h1 h2
  unfold root
  by_contra hcon
  push_neg at hcon
  have hpos : 0 < (1 + 2 * (c0 * c1 * c2) - √(disc c0 c1 c2)) * (1 + 2 * (c0 * c1 * c2) + √(disc c0 c1 c2)) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [hpos, hs, hd, hP, h0, h1, h2]

theorem root_other_pos {c0 c1 c2 : ℝ} (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) {τ : ℝ}
    (hτ : 1 ≤ τ) : 0 < τ + root c0 c1 c2 + 4 * (c0 * c1 * c2) := by
  have hr := sqrt_disc_gt_two h0 h1 h2
  have hP := neg_one_le_prod h0 h1 h2
  unfold root
  linarith

/-- **It is the only root that is at least one.** -/
theorem root_unique {c0 c1 c2 : ℝ} (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) {τ : ℝ} (hτ : 1 ≤ τ)
    (h : shellRes τ c0 c1 c2 = 0) : τ = root c0 c1 c2 := by
  have hf := shellRes_factor h0 h1 h2 τ
  rw [h] at hf
  have hpos := root_other_pos h0 h1 h2 hτ
  rcases mul_eq_zero.mp hf.symm with h3 | h3
  · linarith
  · linarith

theorem sq_eq_one_of_prod {c0 c1 c2 : ℝ} (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1)
    (hP : c0 * c1 * c2 = 1) : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 = 3 := by
  have e : c0 ^ 2 * c1 ^ 2 * c2 ^ 2 = 1 := by
    have e1 : c0 ^ 2 * c1 ^ 2 * c2 ^ 2 = (c0 * c1 * c2) ^ 2 := by ring
    rw [e1, hP, one_pow]
  have a0 : 1 ≤ c0 ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg c0) (sq_nonneg c1)) (sub_nonneg.2 h2),
      mul_nonneg (sq_nonneg c0) (sub_nonneg.2 h1)]
  have a1 : 1 ≤ c1 ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg c0) (sq_nonneg c1)) (sub_nonneg.2 h2),
      mul_nonneg (sq_nonneg c1) (sub_nonneg.2 h0)]
  have a2 : 1 ≤ c2 ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg c0) (sq_nonneg c2)) (sub_nonneg.2 h1),
      mul_nonneg (sq_nonneg c2) (sub_nonneg.2 h0)]
  linarith

/-- **The root is one exactly where the three cosines multiply to one.** -/
theorem root_eq_one_iff {c0 c1 c2 : ℝ} (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) :
    root c0 c1 c2 = 1 ↔ c0 * c1 * c2 = 1 := by
  constructor
  · intro h
    have hr := shellRes_root h0 h1 h2
    rw [h] at hr
    unfold shellRes at hr
    have hP := prod_le_one h0 h1 h2
    linarith
  · intro hP
    have hS := sq_eq_one_of_prod h0 h1 h2 hP
    have hres : shellRes 1 c0 c1 c2 = 0 := by
      unfold shellRes
      rw [hP, hS]
      norm_num
    exact (root_unique h0 h1 h2 le_rfl hres).symm

/-! ## 5. Exactly one decay rate at every wave vector -/

/-- **The time factor of the law at the wave vector `k`**, in closed form:
`τ(k) = -2P + √(4P² + 8 - Σ cos² k_j)`, `P = cos k₀ cos k₁ cos k₂`. -/
def tau (k : K3) : ℝ := root (cos (k 0)) (cos (k 1)) (cos (k 2))

/-- **The decay rate of the law at the wave vector `k`**, per tick: `arcosh τ(k)`. -/
def rate (k : K3) : ℝ := Real.arcosh (tau k)

theorem tau_ge_one (k : K3) : 1 ≤ tau k :=
  root_ge_one (Real.cos_sq_le_one _) (Real.cos_sq_le_one _) (Real.cos_sq_le_one _)

theorem cosh_rate (k : K3) : cosh (rate k) = tau k := Real.cosh_arcosh (tau_ge_one k)

theorem rate_nonneg (k : K3) : 0 ≤ rate k := Real.arcosh_nonneg (tau_ge_one k)

/-- **Exactly one time factor of at least one**: a number `τ ≥ 1` is a root of the shell polynomial at `k`
exactly when it is `tau k`. -/
theorem shell_iff_tau (k : K3) {τ : ℝ} (hτ : 1 ≤ τ) :
    shellRes τ (cos (k 0)) (cos (k 1)) (cos (k 2)) = 0 ↔ τ = tau k := by
  constructor
  · intro h
    exact root_unique (Real.cos_sq_le_one _) (Real.cos_sq_le_one _) (Real.cos_sq_le_one _) hτ h
  · intro h
    rw [h]
    exact shellRes_root (Real.cos_sq_le_one _) (Real.cos_sq_le_one _) (Real.cos_sq_le_one _)

/-- A real rate `E`, of either sign, has `cosh E = tau k` exactly when `|E|` is the decay rate. -/
theorem cosh_eq_tau_iff (k : K3) (E : ℝ) : cosh E = tau k ↔ |E| = rate k := by
  constructor
  · intro h
    rw [rate, ← h, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg E)]
  · intro h
    rw [← Real.cosh_abs, h, cosh_rate]

/-- **The real wave `e^{-E t} cos(k·x)` solves the law at every event exactly when `cosh E = tau k`.** -/
theorem wave_solves_iff_cosh (k : K3) (E : ℝ) :
    (∀ X : Ev, bondLaw (wave E k) X = 0) ↔ cosh E = tau k := by
  rw [wave_solves_iff, shell_iff_tau k (Real.one_le_cosh E)]

/-- **The complex wave `e^{-E t} e^{i k·x}` solves the law at an event exactly when `cosh E = tau k`.** -/
theorem cwave_solves_iff_cosh (k : K3) (E : ℝ) (X : Ev) :
    bondLaw (cwave E k) X = 0 ↔ cosh E = tau k := by
  rw [cwave_solves_iff, shell_iff_tau k (Real.one_le_cosh E)]

/-- **A decay rate of the law at the wave vector `k`**: a number `E ≥ 0` whose decaying wave
`e^{-E t} cos(k·x)` solves the law at every event. -/
def IsDecayRate (k : K3) (E : ℝ) : Prop := 0 ≤ E ∧ ∀ X : Ev, bondLaw (wave E k) X = 0

theorem isDecayRate_iff (k : K3) (E : ℝ) : IsDecayRate k E ↔ E = rate k := by
  unfold IsDecayRate
  rw [wave_solves_iff_cosh, cosh_eq_tau_iff]
  constructor
  · rintro ⟨hE, h⟩
    rw [← h, abs_of_nonneg hE]
  · intro h
    rw [h]
    exact ⟨rate_nonneg k, abs_of_nonneg (rate_nonneg k)⟩

/-- **Exactly one decay rate at every wave vector.** -/
theorem existsUnique_decayRate (k : K3) : ∃! E : ℝ, IsDecayRate k E :=
  ⟨rate k, (isDecayRate_iff k (rate k)).2 rfl, fun E hE => (isDecayRate_iff k E).1 hE⟩

/-- **The same for the complex plane wave**: exactly one `E ≥ 0` whose wave `e^{-E t} e^{i k·x}` solves the law
at every event. -/
theorem existsUnique_decayRate_cwave (k : K3) : ∃! E : ℝ, 0 ≤ E ∧ ∀ X : Ev, bondLaw (cwave E k) X = 0 := by
  refine ⟨rate k, ⟨rate_nonneg k, fun X => (cwave_solves_iff_cosh k (rate k) X).2 (cosh_rate k)⟩, ?_⟩
  rintro E ⟨hE, h⟩
  have h1 := (cwave_solves_iff_cosh k E 0).1 (h 0)
  rw [cosh_eq_tau_iff, abs_of_nonneg hE] at h1
  exact h1

/-- **Rates of either sign**: the real wave at a real rate `E` solves the law at every event exactly when
`|E|` is the decay rate. -/
theorem wave_solves_iff_abs (k : K3) (E : ℝ) : (∀ X : Ev, bondLaw (wave E k) X = 0) ↔ |E| = rate k := by
  rw [wave_solves_iff_cosh, cosh_eq_tau_iff]

/-! ## 6. Where the rate is zero -/

theorem tau_eq_one_iff (k : K3) : tau k = 1 ↔ cos (k 0) * cos (k 1) * cos (k 2) = 1 :=
  root_eq_one_iff (Real.cos_sq_le_one _) (Real.cos_sq_le_one _) (Real.cos_sq_le_one _)

theorem rate_pos_iff_tau (k : K3) : 0 < rate k ↔ 1 < tau k := by
  constructor
  · intro h
    refine lt_of_le_of_ne (tau_ge_one k) fun h1 => ?_
    rw [rate, ← h1, Real.arcosh_zero] at h
    exact lt_irrefl 0 h
  · intro h
    exact Real.arcosh_pos h

/-- **The rate is positive exactly where the three cosines of the wave vector do not multiply to one.** -/
theorem rate_pos_iff (k : K3) : 0 < rate k ↔ cos (k 0) * cos (k 1) * cos (k 2) ≠ 1 := by
  rw [rate_pos_iff_tau, ← not_iff_not, not_lt, not_not, ← tau_eq_one_iff]
  constructor
  · intro h
    exact le_antisymm h (tau_ge_one k)
  · intro h
    exact h.le

theorem tau_zero : tau 0 = 1 := by
  rw [tau_eq_one_iff]
  simp

theorem rate_zero : rate 0 = 0 := by
  rw [rate, tau_zero, Real.arcosh_zero]

/-! ## 7. Fourth-order limits of the cosine and the hyperbolic cosine -/

/-- `(y - sin y)/y³ → 1/6`. -/
theorem sin_cubic_tendsto : Tendsto (fun y : ℝ => (y - sin y) / y ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
  have hsmall : ∀ᶠ y in 𝓝[≠] (0 : ℝ), |y| < 1 := by
    have hc : Continuous fun y : ℝ => |y| := by fun_prop
    exact nhdsWithin_le_nhds ((hc.tendsto' 0 0 (by simp)).eventually_lt_const zero_lt_one)
  have hb : Tendsto (fun y : ℝ => 5 / 96 * |y|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ => 5 / 96 * |y|) := by fun_prop
    exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun y : ℝ => (y - sin y) / y ^ 3 - 1 / 6) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [self_mem_nhdsWithin, hsmall] with y hy hy1
    have hy0 : y ≠ 0 := hy
    have h3 : (0 : ℝ) < |y| ^ 3 := by positivity
    have hsb := Real.sin_bound hy1.le
    have hq := div_mul_cancel₀ (y - sin y) (pow_ne_zero 3 hy0)
    have e : (y - sin y) / y ^ 3 - 1 / 6 = -(sin y - (y - y ^ 3 / 6)) / y ^ 3 := by
      rw [eq_div_iff (pow_ne_zero 3 hy0)]
      linear_combination hq
    rw [Real.norm_eq_abs, e, abs_div, abs_neg, abs_pow, div_le_iff₀ h3]
    calc |sin y - (y - y ^ 3 / 6)| ≤ |y| ^ 4 * (5 / 96) := hsb
      _ = 5 / 96 * |y| * |y| ^ 3 := by ring
  have h1 := h0.add_const (1 / 6)
  simp only [sub_add_cancel, zero_add] at h1
  exact h1

/-- `sin y / y → 1`. -/
theorem sin_div_tendsto : Tendsto (fun y : ℝ => sin y / y) (𝓝[≠] 0) (𝓝 1) := by
  have hy : Tendsto (fun y : ℝ => y ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ => y ^ 2) := by fun_prop
    exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have h := (hy.mul sin_cubic_tendsto).const_sub 1
  have hv : (1 : ℝ) - 0 * (1 / 6) = 1 := by norm_num
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy0
  have hy0' : y ≠ 0 := hy0
  have h3 := div_mul_cancel₀ (y - sin y) (pow_ne_zero 3 hy0')
  rw [eq_div_iff hy0']
  linear_combination (-1 : ℝ) * h3

/-- **`(cos x - 1 + x²/2)/x⁴ → 1/24`.** -/
theorem cos_quartic_tendsto :
    Tendsto (fun x : ℝ => (cos x - 1 + x ^ 2 / 2) / x ^ 4) (𝓝[≠] 0) (𝓝 (1 / 24)) := by
  have hhalf : Tendsto (fun x : ℝ => x / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun x : ℝ => x / 2) := by fun_prop
      exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := hx
      exact div_ne_zero hx0 two_ne_zero
  have h1 : Tendsto (fun x : ℝ => (x / 2 - sin (x / 2)) / (x / 2) ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6)) :=
    sin_cubic_tendsto.comp hhalf
  have h2 : Tendsto (fun x : ℝ => sin (x / 2) / (x / 2)) (𝓝[≠] 0) (𝓝 1) := sin_div_tendsto.comp hhalf
  have h := (h1.mul (h2.const_add 1)).const_mul (1 / 8)
  have hv : (1 / 8 : ℝ) * (1 / 6 * (1 + 1)) = 1 / 24 := by norm_num
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx0 two_ne_zero
  have hc : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
    have h2x : cos x = cos (2 * (x / 2)) := by
      congr 1
      ring
    have hp := Real.sin_sq_add_cos_sq (x / 2)
    rw [h2x, Real.cos_two_mul]
    linarith
  have ha := div_mul_cancel₀ (x / 2 - sin (x / 2)) (pow_ne_zero 3 hx2)
  have hb := div_mul_cancel₀ (sin (x / 2)) hx2
  rw [hc, eq_div_iff (pow_ne_zero 4 hx0)]
  linear_combination (2 * (x / 2 + sin (x / 2) / (x / 2) * (x / 2))) * ha + (2 * (x / 2 - sin (x / 2))) * hb

/-- The exponential's fourth-order bound on `[-1, 1]`. -/
theorem exp_five_bound {x : ℝ} (hx : |x| ≤ 1) :
    |exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)| ≤ |x| ^ 5 / 100 := by
  have hb := Real.exp_bound hx (n := 5) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 5, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  norm_num [Nat.factorial] at hb
  linarith

/-- **`(cosh x - 1 - x²/2)/x⁴ → 1/24`.** -/
theorem cosh_quartic_tendsto :
    Tendsto (fun x : ℝ => (cosh x - 1 - x ^ 2 / 2) / x ^ 4) (𝓝[≠] 0) (𝓝 (1 / 24)) := by
  have hsmall : ∀ᶠ x in 𝓝[≠] (0 : ℝ), |x| < 1 := by
    have hc : Continuous fun x : ℝ => |x| := by fun_prop
    exact nhdsWithin_le_nhds ((hc.tendsto' 0 0 (by simp)).eventually_lt_const zero_lt_one)
  have hb : Tendsto (fun x : ℝ => 1 / 100 * |x|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => 1 / 100 * |x|) := by fun_prop
    exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun x : ℝ => (cosh x - 1 - x ^ 2 / 2) / x ^ 4 - 1 / 24) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [self_mem_nhdsWithin, hsmall] with x hx hx1
    have hx0 : x ≠ 0 := hx
    have h4 : (0 : ℝ) < x ^ 4 := by positivity
    have h44 : |x| ^ 4 = x ^ 4 := by rw [← abs_pow, abs_of_pos h4]
    have hp := exp_five_bound hx1.le
    have hm := exp_five_bound (x := -x) (by rw [abs_neg]; exact hx1.le)
    rw [abs_neg] at hm
    obtain ⟨hp1, hp2⟩ := abs_le.mp hp
    obtain ⟨hm1, hm2⟩ := abs_le.mp hm
    have ec : cosh x - 1 - x ^ 2 / 2 - x ^ 4 / 24 =
        ((exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)) +
          (exp (-x) - (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6 + (-x) ^ 4 / 24))) / 2 := by
      rw [Real.cosh_eq]
      ring
    have key : |cosh x - 1 - x ^ 2 / 2 - x ^ 4 / 24| ≤ |x| ^ 5 / 100 := by
      rw [ec, abs_le]
      constructor <;> linarith
    have hq := div_mul_cancel₀ (cosh x - 1 - x ^ 2 / 2) h4.ne'
    have e2 : (cosh x - 1 - x ^ 2 / 2) / x ^ 4 - 1 / 24 = (cosh x - 1 - x ^ 2 / 2 - x ^ 4 / 24) / x ^ 4 := by
      rw [eq_div_iff h4.ne']
      linear_combination hq
    rw [Real.norm_eq_abs, e2, abs_div, abs_of_pos h4, div_le_iff₀ h4]
    calc |cosh x - 1 - x ^ 2 / 2 - x ^ 4 / 24| ≤ |x| ^ 5 / 100 := key
      _ = 1 / 100 * |x| * x ^ 4 := by
        rw [← h44]
        ring
  have h1 := h0.add_const (1 / 24)
  simp only [sub_add_cancel, zero_add] at h1
  exact h1

/-- The fourth-order remainder of `cos` along `κ a`. -/
def quartCos (a κ : ℝ) : ℝ := (cos (κ * a) - 1 + (κ * a) ^ 2 / 2) / κ ^ 4

/-- The fourth-order remainder of `cosh` along `κ a`. -/
def quartCosh (a κ : ℝ) : ℝ := (cosh (κ * a) - 1 - (κ * a) ^ 2 / 2) / κ ^ 4

theorem scaleRay_tendsto {a : ℝ} (ha : a ≠ 0) : Tendsto (fun κ : ℝ => κ * a) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun κ : ℝ => κ * a) := by fun_prop
    exact (hcont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with κ hκ
    have hκ0 : κ ≠ 0 := hκ
    exact mul_ne_zero hκ0 ha

theorem quartCos_tendsto (a : ℝ) : Tendsto (quartCos a) (𝓝[≠] 0) (𝓝 (a ^ 4 / 24)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have e : quartCos 0 = fun _ => 0 := by
      funext κ
      simp [quartCos]
    have hv : (0 : ℝ) ^ 4 / 24 = 0 := by norm_num
    rw [e, hv]
    exact tendsto_const_nhds
  · have h1 : Tendsto (fun κ : ℝ => (cos (κ * a) - 1 + (κ * a) ^ 2 / 2) / (κ * a) ^ 4) (𝓝[≠] 0) (𝓝 (1 / 24)) :=
      cos_quartic_tendsto.comp (scaleRay_tendsto ha)
    have h := h1.const_mul (a ^ 4)
    have hv : a ^ 4 * (1 / 24) = a ^ 4 / 24 := by ring
    rw [hv] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    have hκ0 : κ ≠ 0 := hκ
    have hd := div_mul_cancel₀ (cos (κ * a) - 1 + (κ * a) ^ 2 / 2) (pow_ne_zero 4 (mul_ne_zero hκ0 ha))
    unfold quartCos
    rw [eq_div_iff (pow_ne_zero 4 hκ0)]
    linear_combination hd

theorem quartCosh_tendsto (a : ℝ) : Tendsto (quartCosh a) (𝓝[≠] 0) (𝓝 (a ^ 4 / 24)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have e : quartCosh 0 = fun _ => 0 := by
      funext κ
      simp [quartCosh]
    have hv : (0 : ℝ) ^ 4 / 24 = 0 := by norm_num
    rw [e, hv]
    exact tendsto_const_nhds
  · have h1 : Tendsto (fun κ : ℝ => (cosh (κ * a) - 1 - (κ * a) ^ 2 / 2) / (κ * a) ^ 4) (𝓝[≠] 0) (𝓝 (1 / 24)) :=
      cosh_quartic_tendsto.comp (scaleRay_tendsto ha)
    have h := h1.const_mul (a ^ 4)
    have hv : a ^ 4 * (1 / 24) = a ^ 4 / 24 := by ring
    rw [hv] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    have hκ0 : κ ≠ 0 := hκ
    have hd := div_mul_cancel₀ (cosh (κ * a) - 1 - (κ * a) ^ 2 / 2) (pow_ne_zero 4 (mul_ne_zero hκ0 ha))
    unfold quartCosh
    rw [eq_div_iff (pow_ne_zero 4 hκ0)]
    linear_combination hd

/-- The cosine written with its remainder, exactly. -/
theorem cos_expand (a : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    cos (κ * a) = 1 - (κ * a) ^ 2 / 2 + κ ^ 4 * quartCos a κ := by
  have h := div_mul_cancel₀ (cos (κ * a) - 1 + (κ * a) ^ 2 / 2) (pow_ne_zero 4 hκ)
  unfold quartCos
  linear_combination (-1 : ℝ) * h

/-- The hyperbolic cosine written with its remainder, exactly. -/
theorem cosh_expand (a : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    cosh (κ * a) = 1 + (κ * a) ^ 2 / 2 + κ ^ 4 * quartCosh a κ := by
  have h := div_mul_cancel₀ (cosh (κ * a) - 1 - (κ * a) ^ 2 / 2) (pow_ne_zero 4 hκ)
  unfold quartCosh
  linear_combination (-1 : ℝ) * h

/-- A continuous function of five reals along five convergent functions. -/
theorem tendsto_five {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous (fun q : ℝ × ℝ × ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) {l : Filter ℝ}
    {f1 f2 f3 f4 f5 : ℝ → ℝ} {a1 a2 a3 a4 a5 : ℝ} (h1 : Tendsto f1 l (𝓝 a1)) (h2 : Tendsto f2 l (𝓝 a2))
    (h3 : Tendsto f3 l (𝓝 a3)) (h4 : Tendsto f4 l (𝓝 a4)) (h5 : Tendsto f5 l (𝓝 a5)) :
    Tendsto (fun x => F (f1 x) (f2 x) (f3 x) (f4 x) (f5 x)) l (𝓝 (F a1 a2 a3 a4 a5)) :=
  (hF.tendsto (a1, a2, a3, a4, a5)).comp (h1.prodMk_nhds (h2.prodMk_nhds (h3.prodMk_nhds (h4.prodMk_nhds h5))))

/-! ## 8. Long waves: the cosh of the rate agrees with the cosh of the wave number through fourth order -/

/-- The scaled excess of the time factor: `cosh(κ L) = 1 + κ² · longU (L²) κ h` with `h` the cosh remainder. -/
def longU (s κ h : ℝ) : ℝ := s / 2 + κ ^ 2 * h

/-- The scaled deficit of a cosine: `cos(κ a) = 1 + κ² · longV (a²) κ q` with `q` the cosine remainder. -/
def longV (a κ q : ℝ) : ℝ := -a / 2 + κ ^ 2 * q

/-- The shell polynomial along a ray, divided by `κ⁴`, as a polynomial in `κ` and the four remainders. -/
def longG (a0 a1 a2 κ h q0 q1 q2 : ℝ) : ℝ :=
  6 * (h + q0 + q1 + q2) +
    (longU (a0 + a1 + a2) κ h ^ 2 +
      4 * longU (a0 + a1 + a2) κ h * (longV a0 κ q0 + longV a1 κ q1 + longV a2 κ q2) +
      4 * (longV a0 κ q0 * longV a1 κ q1 + longV a0 κ q0 * longV a2 κ q2 + longV a1 κ q1 * longV a2 κ q2) +
      (longV a0 κ q0 ^ 2 + longV a1 κ q1 ^ 2 + longV a2 κ q2 ^ 2)) +
    κ ^ 2 * (4 * (longU (a0 + a1 + a2) κ h *
        (longV a0 κ q0 * longV a1 κ q1 + longV a0 κ q0 * longV a2 κ q2 + longV a1 κ q1 * longV a2 κ q2) +
      longV a0 κ q0 * longV a1 κ q1 * longV a2 κ q2)) +
    κ ^ 4 * (4 * longU (a0 + a1 + a2) κ h * longV a0 κ q0 * longV a1 κ q1 * longV a2 κ q2)

theorem longG_spec (a0 a1 a2 κ h q0 q1 q2 : ℝ) :
    shellRes (1 + κ ^ 2 * longU (a0 + a1 + a2) κ h) (1 + κ ^ 2 * longV a0 κ q0) (1 + κ ^ 2 * longV a1 κ q1)
        (1 + κ ^ 2 * longV a2 κ q2) = κ ^ 4 * longG a0 a1 a2 κ h q0 q1 q2 := by
  unfold shellRes longG longU longV
  ring

theorem longG_cont (a0 a1 a2 : ℝ) : Continuous (fun q : ℝ × ℝ × ℝ × ℝ × ℝ =>
    longG a0 a1 a2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  unfold longG longU longV
  fun_prop

/-- At the limits of the remainders the polynomial is zero: no term through fourth order survives. -/
theorem longG_val (a0 a1 a2 : ℝ) :
    longG a0 a1 a2 0 ((a0 + a1 + a2) ^ 2 / 24) (a0 ^ 2 / 24) (a1 ^ 2 / 24) (a2 ^ 2 / 24) = 0 := by
  unfold longG longU longV
  ring

/-- The shell polynomial along the ray `κ n`, at the time factor `cosh(κ L)` with `L` the length of `n`. -/
theorem shell_ray (n : K3) (L : ℝ) (hL : L ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) {κ : ℝ} (hκ : κ ≠ 0) :
    shellRes (cosh (κ * L)) (cos (κ * n 0)) (cos (κ * n 1)) (cos (κ * n 2)) =
      κ ^ 4 * longG (n 0 ^ 2) (n 1 ^ 2) (n 2 ^ 2) κ (quartCosh L κ) (quartCos (n 0) κ) (quartCos (n 1) κ)
        (quartCos (n 2) κ) := by
  have ec : ∀ a : ℝ, cos (κ * a) = 1 + κ ^ 2 * longV (a ^ 2) κ (quartCos a κ) := by
    intro a
    rw [cos_expand a hκ, longV]
    ring
  have eh : cosh (κ * L) = 1 + κ ^ 2 * longU (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) κ (quartCosh L κ) := by
    rw [cosh_expand L hκ, longU, ← hL]
    ring
  rw [← longG_spec, ec (n 0), ec (n 1), ec (n 2), eh]

theorem shell_ray_tendsto (n : K3) (L : ℝ) (hL : L ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) :
    Tendsto (fun κ : ℝ => shellRes (cosh (κ * L)) (cos (κ * n 0)) (cos (κ * n 1)) (cos (κ * n 2)) / κ ^ 4)
      (𝓝[≠] 0) (𝓝 0) := by
  have hk : Tendsto (fun κ : ℝ => κ) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hcomp := tendsto_five (F := longG (n 0 ^ 2) (n 1 ^ 2) (n 2 ^ 2)) (longG_cont _ _ _) hk
    (quartCosh_tendsto L) (quartCos_tendsto (n 0)) (quartCos_tendsto (n 1)) (quartCos_tendsto (n 2))
  have hval : longG (n 0 ^ 2) (n 1 ^ 2) (n 2 ^ 2) 0 (L ^ 4 / 24) (n 0 ^ 4 / 24) (n 1 ^ 4 / 24) (n 2 ^ 4 / 24) =
      0 := by
    have e1 : L ^ 4 / 24 = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) ^ 2 / 24 := by
      rw [← hL]
      ring
    have e2 : ∀ a : ℝ, a ^ 4 / 24 = (a ^ 2) ^ 2 / 24 := fun a => by ring
    rw [e1, e2 (n 0), e2 (n 1), e2 (n 2)]
    exact longG_val (n 0 ^ 2) (n 1 ^ 2) (n 2 ^ 2)
  rw [hval] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hκ0 : κ ≠ 0 := hκ
  rw [shell_ray n L hL hκ0, mul_div_cancel_left₀ _ (pow_ne_zero 4 hκ0)]

theorem tau_smul (κ : ℝ) (n : K3) : tau (κ • n) = root (cos (κ * n 0)) (cos (κ * n 1)) (cos (κ * n 2)) := rfl

theorem tau_ray_continuous (n : K3) : Continuous fun κ : ℝ => tau (κ • n) := by
  have e : (fun κ : ℝ => tau (κ • n)) = fun κ : ℝ =>
      -2 * (cos (κ * n 0) * cos (κ * n 1) * cos (κ * n 2)) +
        √(4 * (cos (κ * n 0) * cos (κ * n 1) * cos (κ * n 2)) ^ 2 + 8 -
          (cos (κ * n 0) ^ 2 + cos (κ * n 1) ^ 2 + cos (κ * n 2) ^ 2)) := by
    funext κ
    rfl
  rw [e]
  fun_prop

/-- **The time factor agrees with the cosh of the wave number through fourth order**, along every direction
`n`, of any length `L`: `(cosh(κ L) - τ(κ n))/κ⁴ → 0`. -/
theorem tau_ray_fourth (n : K3) (L : ℝ) (hL : L ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) :
    Tendsto (fun κ : ℝ => (cosh (κ * L) - tau (κ • n)) / κ ^ 4) (𝓝[≠] 0) (𝓝 0) := by
  have hden_c : Continuous fun κ : ℝ => cosh (κ * L) + tau (κ • n) +
      4 * (cos (κ * n 0) * cos (κ * n 1) * cos (κ * n 2)) := by
    have h1 := tau_ray_continuous n
    fun_prop
  have hden : Tendsto (fun κ : ℝ => cosh (κ * L) + tau (κ • n) +
      4 * (cos (κ * n 0) * cos (κ * n 1) * cos (κ * n 2))) (𝓝[≠] 0) (𝓝 6) := by
    refine (hden_c.tendsto' 0 6 ?_).mono_left nhdsWithin_le_nhds
    simp only [zero_mul, zero_smul, Real.cosh_zero, Real.cos_zero, tau_zero]
    norm_num
  have hq := (shell_ray_tendsto n L hL).div hden (by norm_num)
  rw [zero_div] at hq
  refine Tendsto.congr (fun κ => ?_) hq
  show shellRes (cosh (κ * L)) (cos (κ * n 0)) (cos (κ * n 1)) (cos (κ * n 2)) / κ ^ 4 /
      (cosh (κ * L) + tau (κ • n) + 4 * (cos (κ * n 0) * cos (κ * n 1) * cos (κ * n 2))) =
    (cosh (κ * L) - tau (κ • n)) / κ ^ 4
  have hpos : 0 < cosh (κ * L) + tau (κ • n) + 4 * (cos (κ * n 0) * cos (κ * n 1) * cos (κ * n 2)) :=
    root_other_pos (Real.cos_sq_le_one _) (Real.cos_sq_le_one _) (Real.cos_sq_le_one _)
      (Real.one_le_cosh (κ * L))
  rw [shellRes_factor (Real.cos_sq_le_one _) (Real.cos_sq_le_one _) (Real.cos_sq_le_one _) (cosh (κ * L)),
    ← tau_smul, div_div, mul_div_mul_right _ _ hpos.ne']

/-- `f(κ) = a + b κ² + c κ⁴ + o(κ⁴)` as `κ → 0`: the expansion of `f` at long waves through fourth order. -/
def Exp4 (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  Tendsto (fun κ : ℝ => (f κ - a - b * κ ^ 2) / κ ^ 4) (𝓝[≠] 0) (𝓝 c)

theorem jetK2_tendsto : Tendsto (fun κ : ℝ => κ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have hc : Continuous (fun κ : ℝ => κ ^ 2) := by fun_prop
  exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds

/-- The second-order coefficient: `(f - a)/κ² → b`. -/
theorem exp4_second {f : ℝ → ℝ} {a b c : ℝ} (h : Exp4 f a b c) :
    Tendsto (fun κ : ℝ => (f κ - a) / κ ^ 2) (𝓝[≠] 0) (𝓝 b) := by
  unfold Exp4 at h
  have h2 := (jetK2_tendsto.mul h).const_add b
  have hv : b + 0 * c = b := by ring
  rw [hv] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hκ0 : κ ≠ 0 := hκ
  show b + κ ^ 2 * ((f κ - a - b * κ ^ 2) / κ ^ 4) = (f κ - a) / κ ^ 2
  rw [eq_div_iff (pow_ne_zero 2 hκ0)]
  linear_combination div_mul_cancel₀ (f κ - a - b * κ ^ 2) (pow_ne_zero 4 hκ0)

/-- The value: `f → a`. -/
theorem exp4_tendsto {f : ℝ → ℝ} {a b c : ℝ} (h : Exp4 f a b c) : Tendsto f (𝓝[≠] 0) (𝓝 a) := by
  have h2 := (jetK2_tendsto.mul (exp4_second h)).const_add a
  have hv : a + 0 * b = a := by ring
  rw [hv] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hκ0 : κ ≠ 0 := hκ
  show a + κ ^ 2 * ((f κ - a) / κ ^ 2) = f κ
  linear_combination div_mul_cancel₀ (f κ - a) (pow_ne_zero 2 hκ0)

/-- **The expansion's three coefficients are determined by the function.** -/
theorem exp4_unique {f : ℝ → ℝ} {a b c a' b' c' : ℝ} (h : Exp4 f a b c) (h' : Exp4 f a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have ha : a = a' := tendsto_nhds_unique (exp4_tendsto h) (exp4_tendsto h')
  subst ha
  have hb : b = b' := tendsto_nhds_unique (exp4_second h) (exp4_second h')
  subst hb
  exact ⟨rfl, rfl, tendsto_nhds_unique h h'⟩

/-- The cosh of the wave number `κ L`: `cosh(κ L) = 1 + (L²/2) κ² + (L⁴/24) κ⁴ + o(κ⁴)`. -/
theorem cosh_exp4 (L : ℝ) : Exp4 (fun κ => cosh (κ * L)) 1 (L ^ 2 / 2) (L ^ 4 / 24) := by
  unfold Exp4
  refine (quartCosh_tendsto L).congr fun κ => ?_
  unfold quartCosh
  congr 1
  ring

/-- **The cosh of the rate at long waves**, along every direction `n` of length `L`:
`cosh E(κ n) = 1 + (L²/2) κ² + (L⁴/24) κ⁴ + o(κ⁴)`. The coefficients depend on the direction only through its
length. -/
theorem cosh_rate_exp4 (n : K3) (L : ℝ) (hL : L ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) :
    Exp4 (fun κ => cosh (rate (κ • n))) 1 (L ^ 2 / 2) (L ^ 4 / 24) := by
  have h := (cosh_exp4 L).sub (tau_ray_fourth n L hL)
  rw [sub_zero] at h
  unfold Exp4
  refine h.congr fun κ => ?_
  show (cosh (κ * L) - 1 - L ^ 2 / 2 * κ ^ 2) / κ ^ 4 - (cosh (κ * L) - tau (κ • n)) / κ ^ 4 =
    (cosh (rate (κ • n)) - 1 - L ^ 2 / 2 * κ ^ 2) / κ ^ 4
  rw [cosh_rate, ← sub_div]
  congr 1
  ring

/-- **The cosh of the rate agrees with the cosh of the wave number through fourth order**, along every
direction `n` of length `L`: `(cosh E(κ n) - cosh(κ L))/κ⁴ → 0`. -/
theorem cosh_rate_fourth_order (n : K3) (L : ℝ) (hL : L ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) :
    Tendsto (fun κ : ℝ => (cosh (rate (κ • n)) - cosh (κ * L)) / κ ^ 4) (𝓝[≠] 0) (𝓝 0) := by
  have h := (tau_ray_fourth n L hL).neg
  rw [neg_zero] at h
  refine h.congr fun κ => ?_
  rw [cosh_rate, ← neg_div, neg_sub]

/-- The same along a unit direction, where the wave number of `κ n` is `κ`. -/
theorem cosh_rate_fourth_order_unit (n : K3) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun κ : ℝ => (cosh (rate (κ • n)) - cosh κ) / κ ^ 4) (𝓝[≠] 0) (𝓝 0) := by
  have h := cosh_rate_fourth_order n 1 (by rw [hn, one_pow])
  simp only [mul_one] at h
  exact h

/-- **No direction-dependent term through fourth order**: along a direction of length `L`, every expansion of
the cosh of the rate through fourth order has the coefficients `1`, `L²/2` and `L⁴/24`. -/
theorem cosh_rate_coeffs (n : K3) (L : ℝ) (hL : L ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) {a b c : ℝ}
    (h : Exp4 (fun κ => cosh (rate (κ • n))) a b c) : a = 1 ∧ b = L ^ 2 / 2 ∧ c = L ^ 4 / 24 :=
  exp4_unique h (cosh_rate_exp4 n L hL)

/-- **No direction-dependent term stands at second order** (nor at fourth): any two unit directions have the
same expansion coefficients of the cosh of the rate, and the second-order one is `1/2`. -/
theorem second_order_direction_free (n n' : K3) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (hn' : n' 0 ^ 2 + n' 1 ^ 2 + n' 2 ^ 2 = 1) {a b c a' b' c' : ℝ}
    (h : Exp4 (fun κ => cosh (rate (κ • n))) a b c) (h' : Exp4 (fun κ => cosh (rate (κ • n'))) a' b' c') :
    a = a' ∧ b = b' ∧ c = c' ∧ b = 1 / 2 ∧ c = 1 / 24 := by
  obtain ⟨ha, hb, hc⟩ := cosh_rate_coeffs n 1 (by rw [hn, one_pow]) h
  obtain ⟨ha', hb', hc'⟩ := cosh_rate_coeffs n' 1 (by rw [hn', one_pow]) h'
  rw [ha, hb, hc, ha', hb', hc']
  norm_num

/-! ### The rate itself -/

theorem abs_le_abs_sinh (x : ℝ) : |x| ≤ |sinh x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_trans (Real.self_le_sinh_iff.2 hx) (le_abs_self _)
  · rw [abs_of_nonpos hx]
    have h1 : -x ≤ sinh (-x) := Real.self_le_sinh_iff.2 (by linarith)
    rw [Real.sinh_neg] at h1
    exact le_trans h1 (neg_le_abs _)

theorem cosh_sub_cosh_eq (a b : ℝ) : cosh a - cosh b = 2 * sinh ((a + b) / 2) * sinh ((a - b) / 2) := by
  have ha : cosh a = cosh ((a + b) / 2 + (a - b) / 2) := by
    congr 1
    ring
  have hb : cosh b = cosh ((a + b) / 2 - (a - b) / 2) := by
    congr 1
    ring
  rw [ha, hb, Real.cosh_add, Real.cosh_sub]
  ring

/-- Two numbers whose hyperbolic cosines are close have close squares. -/
theorem sq_sub_sq_le (a b : ℝ) : |a ^ 2 - b ^ 2| ≤ 2 * |cosh a - cosh b| := by
  have h1 := abs_le_abs_sinh ((a + b) / 2)
  have h2 := abs_le_abs_sinh ((a - b) / 2)
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
  have e : a ^ 2 - b ^ 2 = 4 * ((a + b) / 2 * ((a - b) / 2)) := by ring
  rw [cosh_sub_cosh_eq, e, abs_mul, abs_mul, abs_mul, abs_mul]
  have e4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
  have e2 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  rw [e4, e2]
  linarith

/-- **The rate squared equals the wave number squared through fourth order**, along every direction `n` of
length `L`: `(E(κ n)² - (κ L)²)/κ⁴ → 0`. -/
theorem rate_sq_fourth_order (n : K3) (L : ℝ) (hL : L ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) :
    Tendsto (fun κ : ℝ => (rate (κ • n) ^ 2 - (κ * L) ^ 2) / κ ^ 4) (𝓝[≠] 0) (𝓝 0) := by
  have h := ((cosh_rate_fourth_order n L hL).abs).const_mul 2
  rw [abs_zero, mul_zero] at h
  refine squeeze_zero_norm' (Filter.Eventually.of_forall fun κ => ?_) h
  rw [Real.norm_eq_abs, abs_div, abs_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (sq_sub_sq_le _ _) (abs_nonneg _)

/-- **The rate over the wave number**: `E(κ n)²/κ² → L²`, so along a unit direction the rate squared over the
wave number squared tends to one, whatever the direction. -/
theorem rate_sq_div_sq (n : K3) (L : ℝ) (hL : L ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) :
    Tendsto (fun κ : ℝ => rate (κ • n) ^ 2 / κ ^ 2) (𝓝[≠] 0) (𝓝 (L ^ 2)) := by
  have h := (jetK2_tendsto.mul (rate_sq_fourth_order n L hL)).const_add (L ^ 2)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hκ0 : κ ≠ 0 := hκ
  rw [eq_div_iff (pow_ne_zero 2 hκ0)]
  linear_combination div_mul_cancel₀ (rate (κ • n) ^ 2 - (κ * L) ^ 2) (pow_ne_zero 4 hκ0)

/-! ## 9. The one polynomial inequality behind the speed limit, proved on the whole shell

The inequality is `SpeedIneq` below. On the shell it reduces, in the squared sines `u, v, w` of the three
components of the wave vector, to three polynomial facts on the unit cube: `spM ≥ 3`, `spK ≥ 0` and `spPhi ≥ 0`.
Each is proved by writing the polynomial with nonnegative coefficients in `u, 1 - u, v, 1 - v, w, 1 - w`
(`bernM`, `bernK`, `bernPhi`); the three rewritings are checked by `ring`. -/

/-- The multiplier of the time factor in the gap of the inequality, in the squared sines `u, v, w`. -/
def spM (u v w : ℝ) : ℝ := 9 - 6 * (u + v + w) + 12 * (u * v + v * w + w * u) - 16 * (u * v * w)

/-- The companion of `spM` and `spK`: `spN = (5 + u + v + w) · spM - spK` (`spN_eq`). -/
def spN (u v w : ℝ) : ℝ := 9 + 3 * (u + v + w) + 6 * (u * v + v * w + w * u) - 4 * (u * v * w)

/-- The part of the gap of the inequality that is free of the time factor, in the squared sines `u, v, w`. -/
def spK (u v w : ℝ) : ℝ :=
  36 - 24 * (u + v + w) - 6 * (u + v + w) ^ 2 + 54 * (u * v + v * w + w * u) +
    12 * (u + v + w) * (u * v + v * w + w * u) - 76 * (u * v * w) - 16 * (u + v + w) * (u * v * w)

/-- The polynomial whose sign decides the inequality where the three cosines have a positive product:
`spK² - 16 (1 - u)(1 - v)(1 - w) · spM · spN`. -/
def spPhi (u v w : ℝ) : ℝ :=
  spK u v w ^ 2 - 16 * ((1 - u) * (1 - v) * (1 - w)) * spM u v w * spN u v w

/-- `spM - 3` written with nonnegative coefficients in `u, x = 1 - u, v, y = 1 - v, w, z = 1 - w`. -/
def bernM (u x v y w z : ℝ) : ℝ :=
  6 * x * y * z + 6 * x * v * w + 6 * u * y * w + 6 * u * v * z + 8 * u * v * w

/-- `spK` written with nonnegative coefficients in `u, x = 1 - u, v, y = 1 - v, w, z = 1 - w`. -/
def bernK (u x v y w z : ℝ) : ℝ :=
  36 * x ^ 2 * y ^ 2 * z ^ 2 + 48 * x ^ 2 * y ^ 2 * w * z + 6 * x ^ 2 * y ^ 2 * w ^ 2 +
    48 * x ^ 2 * v * y * z ^ 2 + 90 * x ^ 2 * v * y * w * z + 42 * x ^ 2 * v * y * w ^ 2 +
    6 * x ^ 2 * v ^ 2 * z ^ 2 + 42 * x ^ 2 * v ^ 2 * w * z + 42 * x ^ 2 * v ^ 2 * w ^ 2 +
    48 * u * x * y ^ 2 * z ^ 2 + 90 * u * x * y ^ 2 * w * z + 42 * u * x * y ^ 2 * w ^ 2 +
    90 * u * x * v * y * z ^ 2 + 212 * u * x * v * y * w * z + 130 * u * x * v * y * w ^ 2 +
    42 * u * x * v ^ 2 * z ^ 2 + 130 * u * x * v ^ 2 * w * z + 96 * u * x * v ^ 2 * w ^ 2 +
    6 * u ^ 2 * y ^ 2 * z ^ 2 + 42 * u ^ 2 * y ^ 2 * w * z + 42 * u ^ 2 * y ^ 2 * w ^ 2 +
    42 * u ^ 2 * v * y * z ^ 2 + 130 * u ^ 2 * v * y * w * z + 96 * u ^ 2 * v * y * w ^ 2 +
    42 * u ^ 2 * v ^ 2 * z ^ 2 + 96 * u ^ 2 * v ^ 2 * w * z + 56 * u ^ 2 * v ^ 2 * w ^ 2

/-- The coefficient of `x⁴` in `bernPhi`. -/
def bernPhi0 (v y w z : ℝ) : ℝ :=
  36 * y ^ 4 * w ^ 4 + 1296 * v * y ^ 3 * w ^ 2 * z ^ 2 + 1800 * v * y ^ 3 * w ^ 3 * z +
    504 * v * y ^ 3 * w ^ 4 + 1296 * v ^ 2 * y ^ 2 * w * z ^ 3 + 5292 * v ^ 2 * y ^ 2 * w ^ 2 * z ^ 2 +
    6336 * v ^ 2 * y ^ 2 * w ^ 3 * z + 2268 * v ^ 2 * y ^ 2 * w ^ 4 + 1800 * v ^ 3 * y * w * z ^ 3 +
    6336 * v ^ 3 * y * w ^ 2 * z ^ 2 + 8064 * v ^ 3 * y * w ^ 3 * z + 3528 * v ^ 3 * y * w ^ 4 +
    36 * v ^ 4 * z ^ 4 + 504 * v ^ 4 * w * z ^ 3 + 2268 * v ^ 4 * w ^ 2 * z ^ 2 + 3528 * v ^ 4 * w ^ 3 * z +
    1764 * v ^ 4 * w ^ 4

/-- The coefficient of `u x³` in `bernPhi`. -/
def bernPhi1 (v y w z : ℝ) : ℝ :=
  1296 * y ^ 4 * w ^ 2 * z ^ 2 + 1800 * y ^ 4 * w ^ 3 * z + 504 * y ^ 4 * w ^ 4 +
    2592 * v * y ^ 3 * w * z ^ 3 + 11808 * v * y ^ 3 * w ^ 2 * z ^ 2 + 14400 * v * y ^ 3 * w ^ 3 * z +
    5088 * v * y ^ 3 * w ^ 4 + 1296 * v ^ 2 * y ^ 2 * z ^ 4 + 11808 * v ^ 2 * y ^ 2 * w * z ^ 3 +
    34128 * v ^ 2 * y ^ 2 * w ^ 2 * z ^ 2 + 39312 * v ^ 2 * y ^ 2 * w ^ 3 * z + 15600 * v ^ 2 * y ^ 2 * w ^ 4 +
    1800 * v ^ 3 * y * z ^ 4 + 14400 * v ^ 3 * y * w * z ^ 3 + 39312 * v ^ 3 * y * w ^ 2 * z ^ 2 +
    45600 * v ^ 3 * y * w ^ 3 * z + 18984 * v ^ 3 * y * w ^ 4 + 504 * v ^ 4 * z ^ 4 +
    5088 * v ^ 4 * w * z ^ 3 + 15600 * v ^ 4 * w ^ 2 * z ^ 2 + 18984 * v ^ 4 * w ^ 3 * z + 8064 * v ^ 4 * w ^ 4

/-- The coefficient of `u² x²` in `bernPhi`. -/
def bernPhi2 (v y w z : ℝ) : ℝ :=
  1296 * y ^ 4 * w * z ^ 3 + 5292 * y ^ 4 * w ^ 2 * z ^ 2 + 6336 * y ^ 4 * w ^ 3 * z + 2268 * y ^ 4 * w ^ 4 +
    1296 * v * y ^ 3 * z ^ 4 + 11808 * v * y ^ 3 * w * z ^ 3 + 34128 * v * y ^ 3 * w ^ 2 * z ^ 2 +
    39312 * v * y ^ 3 * w ^ 3 * z + 15600 * v * y ^ 3 * w ^ 4 + 5292 * v ^ 2 * y ^ 2 * z ^ 4 +
    34128 * v ^ 2 * y ^ 2 * w * z ^ 3 + 84888 * v ^ 2 * y ^ 2 * w ^ 2 * z ^ 2 +
    93168 * v ^ 2 * y ^ 2 * w ^ 3 * z + 37228 * v ^ 2 * y ^ 2 * w ^ 4 + 6336 * v ^ 3 * y * z ^ 4 +
    39312 * v ^ 3 * y * w * z ^ 3 + 93168 * v ^ 3 * y * w ^ 2 * z ^ 2 + 97696 * v ^ 3 * y * w ^ 3 * z +
    37728 * v ^ 3 * y * w ^ 4 + 2268 * v ^ 4 * z ^ 4 + 15600 * v ^ 4 * w * z ^ 3 +
    37228 * v ^ 4 * w ^ 2 * z ^ 2 + 37728 * v ^ 4 * w ^ 3 * z + 13920 * v ^ 4 * w ^ 4

/-- The coefficient of `u³ x` in `bernPhi`. -/
def bernPhi3 (v y w z : ℝ) : ℝ :=
  1800 * y ^ 4 * w * z ^ 3 + 6336 * y ^ 4 * w ^ 2 * z ^ 2 + 8064 * y ^ 4 * w ^ 3 * z + 3528 * y ^ 4 * w ^ 4 +
    1800 * v * y ^ 3 * z ^ 4 + 14400 * v * y ^ 3 * w * z ^ 3 + 39312 * v * y ^ 3 * w ^ 2 * z ^ 2 +
    45600 * v * y ^ 3 * w ^ 3 * z + 18984 * v * y ^ 3 * w ^ 4 + 6336 * v ^ 2 * y ^ 2 * z ^ 4 +
    39312 * v ^ 2 * y ^ 2 * w * z ^ 3 + 93168 * v ^ 2 * y ^ 2 * w ^ 2 * z ^ 2 +
    97696 * v ^ 2 * y ^ 2 * w ^ 3 * z + 37728 * v ^ 2 * y ^ 2 * w ^ 4 + 8064 * v ^ 3 * y * z ^ 4 +
    45600 * v ^ 3 * y * w * z ^ 3 + 97696 * v ^ 3 * y * w ^ 2 * z ^ 2 + 92992 * v ^ 3 * y * w ^ 3 * z +
    32992 * v ^ 3 * y * w ^ 4 + 3528 * v ^ 4 * z ^ 4 + 18984 * v ^ 4 * w * z ^ 3 +
    37728 * v ^ 4 * w ^ 2 * z ^ 2 + 32992 * v ^ 4 * w ^ 3 * z + 10752 * v ^ 4 * w ^ 4

/-- The coefficient of `u⁴` in `bernPhi`. -/
def bernPhi4 (v y w z : ℝ) : ℝ :=
  36 * y ^ 4 * z ^ 4 + 504 * y ^ 4 * w * z ^ 3 + 2268 * y ^ 4 * w ^ 2 * z ^ 2 + 3528 * y ^ 4 * w ^ 3 * z +
    1764 * y ^ 4 * w ^ 4 + 504 * v * y ^ 3 * z ^ 4 + 5088 * v * y ^ 3 * w * z ^ 3 +
    15600 * v * y ^ 3 * w ^ 2 * z ^ 2 + 18984 * v * y ^ 3 * w ^ 3 * z + 8064 * v * y ^ 3 * w ^ 4 +
    2268 * v ^ 2 * y ^ 2 * z ^ 4 + 15600 * v ^ 2 * y ^ 2 * w * z ^ 3 + 37228 * v ^ 2 * y ^ 2 * w ^ 2 * z ^ 2 +
    37728 * v ^ 2 * y ^ 2 * w ^ 3 * z + 13920 * v ^ 2 * y ^ 2 * w ^ 4 + 3528 * v ^ 3 * y * z ^ 4 +
    18984 * v ^ 3 * y * w * z ^ 3 + 37728 * v ^ 3 * y * w ^ 2 * z ^ 2 + 32992 * v ^ 3 * y * w ^ 3 * z +
    10752 * v ^ 3 * y * w ^ 4 + 1764 * v ^ 4 * z ^ 4 + 8064 * v ^ 4 * w * z ^ 3 +
    13920 * v ^ 4 * w ^ 2 * z ^ 2 + 10752 * v ^ 4 * w ^ 3 * z + 3136 * v ^ 4 * w ^ 4

/-- `spPhi` written with nonnegative coefficients in `u, x = 1 - u, v, y = 1 - v, w, z = 1 - w`. -/
def bernPhi (u x v y w z : ℝ) : ℝ :=
  x ^ 4 * bernPhi0 v y w z +
    u * x ^ 3 * bernPhi1 v y w z +
    u ^ 2 * x ^ 2 * bernPhi2 v y w z +
    u ^ 3 * x * bernPhi3 v y w z +
    u ^ 4 * bernPhi4 v y w z

theorem spM_bern (u v w : ℝ) : spM u v w = 3 + bernM u (1 - u) v (1 - v) w (1 - w) := by
  unfold spM bernM
  ring

theorem spK_bern (u v w : ℝ) : spK u v w = bernK u (1 - u) v (1 - v) w (1 - w) := by
  unfold spK bernK
  ring

theorem spPhi_bern (u v w : ℝ) : spPhi u v w = bernPhi u (1 - u) v (1 - v) w (1 - w) := by
  unfold spPhi spK spM spN bernPhi bernPhi0 bernPhi1 bernPhi2 bernPhi3 bernPhi4
  ring

theorem bernM_nonneg (u x v y w z : ℝ) (hu : 0 ≤ u) (hx : 0 ≤ x) (hv : 0 ≤ v) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hz : 0 ≤ z) : 0 ≤ bernM u x v y w z := by
  unfold bernM
  positivity

theorem bernK_nonneg (u x v y w z : ℝ) (hu : 0 ≤ u) (hx : 0 ≤ x) (hv : 0 ≤ v) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hz : 0 ≤ z) : 0 ≤ bernK u x v y w z := by
  unfold bernK
  positivity

theorem bernPhi0_nonneg (v y w z : ℝ) (hv : 0 ≤ v) (hy : 0 ≤ y) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    0 ≤ bernPhi0 v y w z := by
  unfold bernPhi0
  positivity

theorem bernPhi1_nonneg (v y w z : ℝ) (hv : 0 ≤ v) (hy : 0 ≤ y) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    0 ≤ bernPhi1 v y w z := by
  unfold bernPhi1
  positivity

theorem bernPhi2_nonneg (v y w z : ℝ) (hv : 0 ≤ v) (hy : 0 ≤ y) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    0 ≤ bernPhi2 v y w z := by
  unfold bernPhi2
  positivity

theorem bernPhi3_nonneg (v y w z : ℝ) (hv : 0 ≤ v) (hy : 0 ≤ y) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    0 ≤ bernPhi3 v y w z := by
  unfold bernPhi3
  positivity

theorem bernPhi4_nonneg (v y w z : ℝ) (hv : 0 ≤ v) (hy : 0 ≤ y) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    0 ≤ bernPhi4 v y w z := by
  unfold bernPhi4
  positivity

theorem bernPhi_nonneg (u x v y w z : ℝ) (hu : 0 ≤ u) (hx : 0 ≤ x) (hv : 0 ≤ v) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hz : 0 ≤ z) : 0 ≤ bernPhi u x v y w z := by
  have h0 := bernPhi0_nonneg v y w z hv hy hw hz
  have h1 := bernPhi1_nonneg v y w z hv hy hw hz
  have h2 := bernPhi2_nonneg v y w z hv hy hw hz
  have h3 := bernPhi3_nonneg v y w z hv hy hw hz
  have h4 := bernPhi4_nonneg v y w z hv hy hw hz
  unfold bernPhi
  positivity

theorem spM_ge (u v w : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    3 ≤ spM u v w := by
  rw [spM_bern]
  linarith [bernM_nonneg u (1 - u) v (1 - v) w (1 - w) hu (sub_nonneg.2 hu1) hv (sub_nonneg.2 hv1) hw
    (sub_nonneg.2 hw1)]

theorem spK_nonneg (u v w : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) (hw : 0 ≤ w)
    (hw1 : w ≤ 1) : 0 ≤ spK u v w := by
  rw [spK_bern]
  exact bernK_nonneg u (1 - u) v (1 - v) w (1 - w) hu (sub_nonneg.2 hu1) hv (sub_nonneg.2 hv1) hw
    (sub_nonneg.2 hw1)

theorem spPhi_nonneg (u v w : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) (hw : 0 ≤ w)
    (hw1 : w ≤ 1) : 0 ≤ spPhi u v w := by
  rw [spPhi_bern]
  exact bernPhi_nonneg u (1 - u) v (1 - v) w (1 - w) hu (sub_nonneg.2 hu1) hv (sub_nonneg.2 hv1) hw
    (sub_nonneg.2 hw1)

theorem spN_eq (u v w : ℝ) : spN u v w = (5 + (u + v + w)) * spM u v w - spK u v w := by
  unfold spN spM spK
  ring

/-- The step from the three polynomial facts to the gap of the inequality: with `τ ≥ 1` on the shell,
`K ≥ 0`, `M > 0` and `K² ≥ 16 P² M N` with `N = (8 - S) M - K` give `K - 4 P τ M ≥ 0`. -/
theorem speed_core (K M N P S τ : ℝ) (hK : 0 ≤ K) (hM : 0 < M) (hτ : 1 ≤ τ) (hN : N = (8 - S) * M - K)
    (hΦ : 0 ≤ K ^ 2 - 16 * P ^ 2 * M * N) (hshell : τ ^ 2 + 4 * P * τ + S - 8 = 0) :
    0 ≤ K - 4 * P * τ * M := by
  rcases le_or_gt P 0 with hP | hP
  · have h1 : 0 ≤ -P * τ * M := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hM.le
    linarith
  · by_contra hcon
    have hlt : K < 4 * P * τ * M := by linarith
    have hsq : K ^ 2 < (4 * P * τ * M) ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < 4 * P * τ * M + K)]
    have hpos : 0 < 16 * P ^ 2 * M := by positivity
    have h3 : 16 * P ^ 2 * M * N < 16 * P ^ 2 * M * (τ ^ 2 * M) := by linarith
    have h4 : N < τ ^ 2 * M := lt_of_mul_lt_mul_left h3 hpos.le
    have e : 4 * P * τ * M = (8 - S - τ ^ 2) * M := by linear_combination M * hshell
    rw [hN] at h4
    linarith


/-- **The one polynomial inequality**, in the three cosines `c_j` and the time factor `τ`:
`Σ_j (1 - c_j²)(2 τ c_l c_m + c_j)² ≤ (τ² - 1)(τ + 2 c₀c₁c₂)²`. -/
def SpeedIneq (c0 c1 c2 τ : ℝ) : Prop :=
  (1 - c0 ^ 2) * (2 * τ * (c1 * c2) + c0) ^ 2 + (1 - c1 ^ 2) * (2 * τ * (c0 * c2) + c1) ^ 2 +
      (1 - c2 ^ 2) * (2 * τ * (c0 * c1) + c2) ^ 2 ≤ (τ ^ 2 - 1) * (τ + 2 * (c0 * c1 * c2)) ^ 2

/-- On the shell, the gap of the inequality is `spK - 4 c₀c₁c₂ τ · spM` at the squared sines. -/
theorem speed_gap_eq (c0 c1 c2 τ : ℝ) (hshell : shellRes τ c0 c1 c2 = 0) :
    (τ ^ 2 - 1) * (τ + 2 * (c0 * c1 * c2)) ^ 2 -
        ((1 - c0 ^ 2) * (2 * τ * (c1 * c2) + c0) ^ 2 + (1 - c1 ^ 2) * (2 * τ * (c0 * c2) + c1) ^ 2 +
          (1 - c2 ^ 2) * (2 * τ * (c0 * c1) + c2) ^ 2) =
      spK (1 - c0 ^ 2) (1 - c1 ^ 2) (1 - c2 ^ 2) -
        4 * (c0 * c1 * c2) * τ * spM (1 - c0 ^ 2) (1 - c1 ^ 2) (1 - c2 ^ 2) := by
  unfold shellRes at hshell
  unfold spK spM
  linear_combination (τ ^ 2 - 1 + (16 * (c0 * c1 * c2) ^ 2 + 8 - (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) -
    4 * (c0 ^ 2 * c1 ^ 2 + c1 ^ 2 * c2 ^ 2 + c2 ^ 2 * c0 ^ 2))) * hshell

/-- **The polynomial inequality holds at every point of the shell with time factor at least one.** -/
theorem speedIneq_shell (c0 c1 c2 τ : ℝ) (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) (hτ : 1 ≤ τ)
    (hshell : shellRes τ c0 c1 c2 = 0) : SpeedIneq c0 c1 c2 τ := by
  have hgap := speed_gap_eq c0 c1 c2 τ hshell
  have a0 : (0 : ℝ) ≤ 1 - c0 ^ 2 := by linarith
  have a1 : (0 : ℝ) ≤ 1 - c1 ^ 2 := by linarith
  have a2 : (0 : ℝ) ≤ 1 - c2 ^ 2 := by linarith
  have b0 : 1 - c0 ^ 2 ≤ 1 := by linarith [sq_nonneg c0]
  have b1 : 1 - c1 ^ 2 ≤ 1 := by linarith [sq_nonneg c1]
  have b2 : 1 - c2 ^ 2 ≤ 1 := by linarith [sq_nonneg c2]
  have hK := spK_nonneg _ _ _ a0 b0 a1 b1 a2 b2
  have hM := spM_ge _ _ _ a0 b0 a1 b1 a2 b2
  have hΦ := spPhi_nonneg _ _ _ a0 b0 a1 b1 a2 b2
  have eΦ : spPhi (1 - c0 ^ 2) (1 - c1 ^ 2) (1 - c2 ^ 2) =
      spK (1 - c0 ^ 2) (1 - c1 ^ 2) (1 - c2 ^ 2) ^ 2 -
        16 * (c0 * c1 * c2) ^ 2 * spM (1 - c0 ^ 2) (1 - c1 ^ 2) (1 - c2 ^ 2) *
          spN (1 - c0 ^ 2) (1 - c1 ^ 2) (1 - c2 ^ 2) := by
    unfold spPhi
    ring
  rw [eΦ] at hΦ
  have hN : spN (1 - c0 ^ 2) (1 - c1 ^ 2) (1 - c2 ^ 2) =
      (8 - (c0 ^ 2 + c1 ^ 2 + c2 ^ 2)) * spM (1 - c0 ^ 2) (1 - c1 ^ 2) (1 - c2 ^ 2) -
        spK (1 - c0 ^ 2) (1 - c1 ^ 2) (1 - c2 ^ 2) := by
    rw [spN_eq]
    ring
  have hcore := speed_core _ _ _ (c0 * c1 * c2) (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) τ hK (by linarith) hτ hN hΦ hshell
  unfold SpeedIneq
  linarith

/-! ## 10. The rate has a slope along every line wherever it is positive -/

/-- The chain rule for the closed-form time factor along three differentiable functions with squares at most
one at the point. -/
theorem root_hasDerivAt {f0 f1 f2 : ℝ → ℝ} {g0 g1 g2 s : ℝ} (h0 : HasDerivAt f0 g0 s) (h1 : HasDerivAt f1 g1 s)
    (h2 : HasDerivAt f2 g2 s) (b0 : f0 s ^ 2 ≤ 1) (b1 : f1 s ^ 2 ≤ 1) (b2 : f2 s ^ 2 ≤ 1) :
    HasDerivAt (fun x : ℝ => root (f0 x) (f1 x) (f2 x))
      (-(g0 * (2 * root (f0 s) (f1 s) (f2 s) * (f1 s * f2 s) + f0 s) +
          g1 * (2 * root (f0 s) (f1 s) (f2 s) * (f0 s * f2 s) + f1 s) +
          g2 * (2 * root (f0 s) (f1 s) (f2 s) * (f0 s * f1 s) + f2 s)) / √(disc (f0 s) (f1 s) (f2 s))) s := by
  have hP := (h0.fun_mul h1).fun_mul h2
  have hD := (((hP.fun_mul hP).const_mul 4).add_const 8).fun_sub
    (((h0.fun_mul h0).fun_add (h1.fun_mul h1)).fun_add (h2.fun_mul h2))
  have hpos : 0 < disc (f0 s) (f1 s) (f2 s) := by linarith [disc_ge b0 b1 b2]
  have hr0 : √(disc (f0 s) (f1 s) (f2 s)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have e : (fun x : ℝ => root (f0 x) (f1 x) (f2 x)) = fun x : ℝ =>
      -2 * (f0 x * f1 x * f2 x) + √(4 * (f0 x * f1 x * f2 x * (f0 x * f1 x * f2 x)) + 8 -
        (f0 x * f0 x + f1 x * f1 x + f2 x * f2 x)) := by
    funext x
    have e1 : disc (f0 x) (f1 x) (f2 x) = 4 * (f0 x * f1 x * f2 x * (f0 x * f1 x * f2 x)) + 8 -
        (f0 x * f0 x + f1 x * f1 x + f2 x * f2 x) := by
      unfold disc
      ring
    rw [root, e1]
  have es : 4 * (f0 s * f1 s * f2 s * (f0 s * f1 s * f2 s)) + 8 -
      (f0 s * f0 s + f1 s * f1 s + f2 s * f2 s) = disc (f0 s) (f1 s) (f2 s) := by
    unfold disc
    ring
  have hne : 4 * (f0 s * f1 s * f2 s * (f0 s * f1 s * f2 s)) + 8 -
      (f0 s * f0 s + f1 s * f1 s + f2 s * f2 s) ≠ 0 := by
    rw [es]
    exact hpos.ne'
  have hτ := (hP.const_mul (-2)).fun_add (hD.sqrt hne)
  rw [e]
  refine hτ.congr_deriv ?_
  rw [es, eq_div_iff hr0, root]
  have hq := div_mul_cancel₀
    (8 * (f0 s * f1 s * f2 s) * ((g0 * f1 s + f0 s * g1) * f2 s + f0 s * f1 s * g2) -
      2 * (f0 s * g0 + f1 s * g1 + f2 s * g2)) (mul_ne_zero two_ne_zero hr0)
  linear_combination (1 / 2) * hq

/-- The three terms of the differentiated shell equation at the wave vector `k`. -/
def coneX0 (k : K3) : ℝ := sin (k 0) * (2 * tau k * (cos (k 1) * cos (k 2)) + cos (k 0))

/-- The second term. -/
def coneX1 (k : K3) : ℝ := sin (k 1) * (2 * tau k * (cos (k 0) * cos (k 2)) + cos (k 1))

/-- The third term. -/
def coneX2 (k : K3) : ℝ := sin (k 2) * (2 * tau k * (cos (k 0) * cos (k 1)) + cos (k 2))

/-- **The slope of the time factor at the wave vector `k` along the direction `d`**, in closed form:
`Σ_j d_j sin k_j (2 τ cos k_l cos k_m + cos k_j) / √(4P² + 8 - Σ cos² k_j)`. -/
def tauSlope (k d : K3) : ℝ :=
  (d 0 * coneX0 k + d 1 * coneX1 k + d 2 * coneX2 k) / √(disc (cos (k 0)) (cos (k 1)) (cos (k 2)))

/-- **The slope of the rate at the wave vector `k` along the direction `d`**, in closed form: the slope of
the time factor over `√(τ² - 1)`. -/
def rateSlope (k d : K3) : ℝ := tauSlope k d / √(tau k ^ 2 - 1)

/-- **The time factor has a slope along every line, at every point.** -/
theorem tau_hasDerivAt_line (p d : K3) (s : ℝ) :
    HasDerivAt (fun x : ℝ => tau (p + x • d)) (tauSlope (p + s • d) d) s := by
  have hc : ∀ j : Fin 3, HasDerivAt (fun x : ℝ => cos (p j + x * d j)) (-sin (p j + s * d j) * d j) s :=
    fun j => ((hasDerivAt_mul_const (d j)).const_add (p j)).cos
  have h := root_hasDerivAt (hc 0) (hc 1) (hc 2) (Real.cos_sq_le_one _) (Real.cos_sq_le_one _)
    (Real.cos_sq_le_one _)
  refine h.congr_deriv ?_
  simp only [tauSlope, coneX0, coneX1, coneX2, tau, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The rate has a slope along every line wherever it is positive**, in closed form. -/
theorem rate_hasDerivAt_line (p d : K3) (s : ℝ) (hpos : 0 < rate (p + s • d)) :
    HasDerivAt (fun x : ℝ => rate (p + x • d)) (rateSlope (p + s • d) d) s := by
  have h1 : 1 < tau (p + s • d) := (rate_pos_iff_tau _).1 hpos
  have h := (Real.hasDerivAt_arcosh (Set.mem_Ioi.2 h1)).comp s (tau_hasDerivAt_line p d s)
  refine h.congr_deriv ?_
  rw [rateSlope, div_eq_inv_mul]

/-! ## 11. The speed limit of half a cube edge per tick -/

theorem cauchy3 (a0 a1 a2 b0 b1 b2 : ℝ) :
    (a0 * b0 + a1 * b1 + a2 * b2) ^ 2 ≤ (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
  nlinarith [sq_nonneg (a0 * b1 - a1 * b0), sq_nonneg (a0 * b2 - a2 * b0), sq_nonneg (a1 * b2 - a2 * b1)]

theorem coneX_sq_sum (k : K3) :
    coneX0 k ^ 2 + coneX1 k ^ 2 + coneX2 k ^ 2 =
      (1 - cos (k 0) ^ 2) * (2 * tau k * (cos (k 1) * cos (k 2)) + cos (k 0)) ^ 2 +
        (1 - cos (k 1) ^ 2) * (2 * tau k * (cos (k 0) * cos (k 2)) + cos (k 1)) ^ 2 +
        (1 - cos (k 2) ^ 2) * (2 * tau k * (cos (k 0) * cos (k 1)) + cos (k 2)) ^ 2 := by
  unfold coneX0 coneX1 coneX2
  linear_combination
    (2 * tau k * (cos (k 1) * cos (k 2)) + cos (k 0)) ^ 2 * Real.sin_sq_add_cos_sq (k 0) +
      (2 * tau k * (cos (k 0) * cos (k 2)) + cos (k 1)) ^ 2 * Real.sin_sq_add_cos_sq (k 1) +
      (2 * tau k * (cos (k 0) * cos (k 1)) + cos (k 2)) ^ 2 * Real.sin_sq_add_cos_sq (k 2)

theorem tau_add_eq_sqrt (k : K3) :
    tau k + 2 * (cos (k 0) * cos (k 1) * cos (k 2)) = √(disc (cos (k 0)) (cos (k 1)) (cos (k 2))) := by
  unfold tau root
  ring

/-- The polynomial inequality at the wave vector `k`, read on the three terms of the differentiated shell
equation. -/
theorem speedIneq_iff_cone (k : K3) :
    SpeedIneq (cos (k 0)) (cos (k 1)) (cos (k 2)) (tau k) ↔
      coneX0 k ^ 2 + coneX1 k ^ 2 + coneX2 k ^ 2 ≤
        (tau k ^ 2 - 1) * disc (cos (k 0)) (cos (k 1)) (cos (k 2)) := by
  have hD : 0 ≤ disc (cos (k 0)) (cos (k 1)) (cos (k 2)) := by
    linarith [disc_ge (Real.cos_sq_le_one (k 0)) (Real.cos_sq_le_one (k 1)) (Real.cos_sq_le_one (k 2))]
  have e : disc (cos (k 0)) (cos (k 1)) (cos (k 2)) = (tau k + 2 * (cos (k 0) * cos (k 1) * cos (k 2))) ^ 2 := by
    rw [tau_add_eq_sqrt, Real.sq_sqrt hD]
  rw [coneX_sq_sum, e]
  exact Iff.rfl

/-- **The speed limit at a wave vector follows from the one polynomial inequality there**: where the rate is
positive, the square of its slope along any direction `d` is at most the squared length of `d`. The wave
vector counts per half cube edge and the rate per tick, so this is half a cube edge per tick. -/
theorem slope_sq_le_of_speedIneq (k d : K3) (hpos : 0 < rate k)
    (h : SpeedIneq (cos (k 0)) (cos (k 1)) (cos (k 2)) (tau k)) :
    rateSlope k d ^ 2 ≤ d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
  have h1 : 1 < tau k := (rate_pos_iff_tau k).1 hpos
  have hτ : 0 < tau k ^ 2 - 1 := by nlinarith
  have hD : 0 < disc (cos (k 0)) (cos (k 1)) (cos (k 2)) := by
    linarith [disc_ge (Real.cos_sq_le_one (k 0)) (Real.cos_sq_le_one (k 1)) (Real.cos_sq_le_one (k 2))]
  have hX := (speedIneq_iff_cone k).1 h
  have hcs := cauchy3 (d 0) (d 1) (d 2) (coneX0 k) (coneX1 k) (coneX2 k)
  have h3 := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)
  rw [rateSlope, tauSlope, div_div, div_pow, mul_pow, Real.sq_sqrt hD.le, Real.sq_sqrt hτ.le,
    div_le_iff₀ (mul_pos hD hτ)]
  linarith

/-- **The converse**: a speed limit at a wave vector where the rate is positive gives the polynomial
inequality there. -/
theorem speedIneq_of_slope_bound (k : K3) (hpos : 0 < rate k)
    (h : ∀ d : K3, rateSlope k d ^ 2 ≤ d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) :
    SpeedIneq (cos (k 0)) (cos (k 1)) (cos (k 2)) (tau k) := by
  have h1 : 1 < tau k := (rate_pos_iff_tau k).1 hpos
  have hτ : 0 < tau k ^ 2 - 1 := by nlinarith
  have hD : 0 < disc (cos (k 0)) (cos (k 1)) (cos (k 2)) := by
    linarith [disc_ge (Real.cos_sq_le_one (k 0)) (Real.cos_sq_le_one (k 1)) (Real.cos_sq_le_one (k 2))]
  rw [speedIneq_iff_cone]
  have hd := h ![coneX0 k, coneX1 k, coneX2 k]
  have e : rateSlope k ![coneX0 k, coneX1 k, coneX2 k] ^ 2 =
      (coneX0 k ^ 2 + coneX1 k ^ 2 + coneX2 k ^ 2) ^ 2 /
        (disc (cos (k 0)) (cos (k 1)) (cos (k 2)) * (tau k ^ 2 - 1)) := by
    rw [rateSlope, tauSlope, div_div, div_pow, mul_pow, Real.sq_sqrt hD.le, Real.sq_sqrt hτ.le]
    congr 1
    show (coneX0 k * coneX0 k + coneX1 k * coneX1 k + coneX2 k * coneX2 k) ^ 2 = _
    ring
  have hd' : (coneX0 k ^ 2 + coneX1 k ^ 2 + coneX2 k ^ 2) ^ 2 /
      (disc (cos (k 0)) (cos (k 1)) (cos (k 2)) * (tau k ^ 2 - 1)) ≤
        coneX0 k ^ 2 + coneX1 k ^ 2 + coneX2 k ^ 2 := by
    rw [← e]
    exact hd
  rw [div_le_iff₀ (mul_pos hD hτ)] at hd'
  by_contra hcon
  push_neg at hcon
  have hQ : 0 < coneX0 k ^ 2 + coneX1 k ^ 2 + coneX2 k ^ 2 := lt_of_le_of_lt (mul_nonneg hτ.le hD.le) hcon
  nlinarith [mul_lt_mul_of_pos_left hcon hQ]

/-- **At a wave vector where the rate is positive, the speed limit is the one polynomial inequality.** -/
theorem slope_bound_iff_speedIneq (k : K3) (hpos : 0 < rate k) :
    (∀ d : K3, rateSlope k d ^ 2 ≤ d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) ↔
      SpeedIneq (cos (k 0)) (cos (k 1)) (cos (k 2)) (tau k) :=
  ⟨speedIneq_of_slope_bound k hpos, fun h d => slope_sq_le_of_speedIneq k d hpos h⟩

/-- **The polynomial inequality holds at every wave vector.** -/
theorem speedIneq_tau (k : K3) : SpeedIneq (cos (k 0)) (cos (k 1)) (cos (k 2)) (tau k) :=
  speedIneq_shell _ _ _ _ (Real.cos_sq_le_one _) (Real.cos_sq_le_one _) (Real.cos_sq_le_one _) (tau_ge_one k)
    (shellRes_root (Real.cos_sq_le_one _) (Real.cos_sq_le_one _) (Real.cos_sq_le_one _))

/-- **The speed limit of half a cube edge per tick**: wherever the rate is positive, the square of its slope
along any direction is at most the squared length of the direction. -/
theorem speed_limit (k d : K3) (hpos : 0 < rate k) : rateSlope k d ^ 2 ≤ d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 :=
  slope_sq_le_of_speedIneq k d hpos (speedIneq_tau k)

/-- **Two wave vectors**: on a segment of wave vectors along which the rate stays positive, the rates at the
two ends differ by at most the distance of the wave vectors. -/
theorem rate_segment_bound (p q : K3) (hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < rate (p + s • (q - p))) :
    (rate q - rate p) ^ 2 ≤ (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 := by
  have hC : 0 ≤ (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 := by positivity
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖rateSlope (p + t • (q - p)) (q - p)‖ ≤
      √((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2) := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (speed_limit (p + t • (q - p)) (q - p) (hpos t ht))
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (rate_hasDerivAt_line p (q - p) t (hpos t ht)).hasDerivWithinAt) hb
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have e1 : p + (1 : ℝ) • (q - p) = q := by simp
  have e0 : p + (0 : ℝ) • (q - p) = p := by simp
  rw [e1, e0, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at hmvt
  have hab := abs_le.mp hmvt
  have hsq := sq_le_sq' hab.1 hab.2
  rwa [Real.sq_sqrt hC] at hsq

/-! ## 12. The square, whole -/

/-- **F-0202.** For the scalar wave law giving the 24 bonds equal weight:
1. at every wave vector there is exactly one decay rate;
2. along every unit direction the cosh of this rate agrees with the cosh of the wave number through fourth
   order, its expansion through fourth order is `1 + κ²/2 + κ⁴/24` whatever the direction, and every expansion
   of it through fourth order has these coefficients, so no direction-dependent term stands at second order;
3. the rate has a slope along every line wherever it is positive, in closed form;
4. wherever the rate is positive, the speed limit (slope squared at most the squared length of the direction,
   half a cube edge per tick) is equivalent to one polynomial inequality there; that inequality holds; so the
   speed limit holds. -/
theorem F0202 :
    (∀ k : K3, ∃! E : ℝ, IsDecayRate k E) ∧
    (∀ n : K3, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 →
      Tendsto (fun κ : ℝ => (cosh (rate (κ • n)) - cosh κ) / κ ^ 4) (𝓝[≠] 0) (𝓝 0) ∧
      Exp4 (fun κ => cosh (rate (κ • n))) 1 (1 / 2) (1 / 24) ∧
      ∀ a b c : ℝ, Exp4 (fun κ => cosh (rate (κ • n))) a b c → a = 1 ∧ b = 1 / 2 ∧ c = 1 / 24) ∧
    (∀ (p d : K3) (s : ℝ), 0 < rate (p + s • d) →
      HasDerivAt (fun x : ℝ => rate (p + x • d)) (rateSlope (p + s • d) d) s) ∧
    (∀ k : K3, 0 < rate k →
      ((∀ d : K3, rateSlope k d ^ 2 ≤ d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) ↔
        SpeedIneq (cos (k 0)) (cos (k 1)) (cos (k 2)) (tau k)) ∧
      SpeedIneq (cos (k 0)) (cos (k 1)) (cos (k 2)) (tau k) ∧
      ∀ d : K3, rateSlope k d ^ 2 ≤ d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) := by
  refine ⟨existsUnique_decayRate, fun n hn => ?_, rate_hasDerivAt_line, fun k hpos =>
    ⟨slope_bound_iff_speedIneq k hpos, speedIneq_tau k, fun d => speed_limit k d hpos⟩⟩
  have hL : (1 : ℝ) ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by rw [hn, one_pow]
  have h4 := cosh_rate_exp4 n 1 hL
  have e2 : (1 : ℝ) ^ 2 / 2 = 1 / 2 := by norm_num
  have e4 : (1 : ℝ) ^ 4 / 24 = 1 / 24 := by norm_num
  rw [e2, e4] at h4
  exact ⟨cosh_rate_fourth_order_unit n hn, h4, fun a b c h => exp4_unique h h4⟩

end

end W44_F0202

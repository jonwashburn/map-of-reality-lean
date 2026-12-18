import Mathlib

/-!
# W42 F-0200: one frequency for a body on the 24 bonds, and a direction term that vanishes with its mass

## The setting, built from its own definitions

* **The 24 bonds** (`bonds24`), in doubled coordinates with the tick first: the two steps of two ticks with no
  change of place (`unitBonds`), the sixteen steps of one tick forward or back with one of the eight half-steps
  of a move (`toneBonds`), and the six steps of one cube edge with no tick (`edgeBonds`). `bonds24_count` and
  `bonds24_shape` give the class sizes 2, 16, 6, no repeats, and the shape of every bond in each class; with the
  sizes these shapes determine the three classes.
* **The class weight** (`classWeight wu wt we`): `wu` on the two-tick steps, `wt` on the one-tick steps, `we`
  on the cube edges.
* **The four-state law** (`Law4 m wu wt we ψL ψR`), for two fields with values in the quaternions over `ℂ`:
  at every place `X`, `D ψL + (2m + W) ψR = 0` and `D' ψR + (2m + W) ψL = 0`, where
  `(D ψ)(X) = Σ_b b ψ(X + b)` (`hop`: the bond acts as the quaternion `(b₀ + b₁ i + b₂ j + b₃ k)/2`),
  `D'` uses the conjugate quaternion (`hopMirror`), and `(W ψ)(X) = Σ_b w(b) (ψ(X) - ψ(X + b))` (`bondSum`).
  The mass enters the law as `2m`; the numbers `1/72` and `-1/108` below are in this `m`.
* **Decaying waves** (`wave E θ q`): `X = (t, Y) ↦ e^{E t} e^{i θ·Y} q`, with decay rate `E` per tick, wave
  vector `θ` per half cube edge, and a constant quaternion `q`.
* **The body** (`BodyWave m E θ`): the law at the class weights `(1, 1/2, 1)` has a nonzero pair of decaying
  waves at rate `E` and wave vector `θ`.
* **The reading** (`IsFrequency m θ ω`): a frequency of the body at `θ` is a nonnegative decay rate `ω` of such
  a pair. This is a definition. The file does not derive that a decay rate is a frequency in time.

## What is proved

* `law_decaying_wave_iff`: at every mass and every class weights, the law has a nonzero pair of decaying waves
  at `(E, θ)` exactly when the explicit polynomial `bodyDet` vanishes at `w = cosh E`. This is computed from
  the 24 bonds; nothing about the determinant is taken as a hypothesis.
* `bodyDet_quadratic`, `bodyTau`, `bodyWave_iff`: at `(1, 1/2, 1)` the determinant is a quadratic in `w`; for
  every mass above `-3` it has the root `bodyTau m θ ≥ 1` in closed form and no other root `w ≥ 0`; so the
  rates of the law at `θ` are exactly the `E` with `cosh E = bodyTau m θ`.
* `exists_unique_frequency`: for every mass above `-3` and every wave vector, exactly one frequency.
* `cosh_frequency_expansion`: along every direction `n`, for any `ω` that is the frequency at `κ n` for all
  long enough waves, `cosh (ω κ) = w₀ + isoSecond m |n|² κ² + (isoFourth m |n|⁴ + dirFourth m Σ n_j⁴) κ⁴ + o(κ⁴)`
  as `κ → 0` (`Exp4`), where `w₀ = restTau m`, `isoSecond m`, `isoFourth m`, `dirFourth m` depend on the mass
  only. `exp4_unique`: such coefficients are determined by the function.
* `dirFourth_neg`: `dirFourth m < 0` for `0 < m ≤ 1`. `dirFourth_div_tendsto`: `dirFourth m / m → -1/108` as
  `m → 0⁺`. `dirFourth_zero`: `dirFourth 0 = 0`. `dirFourth_closed`: its closed form in `m` and `w₀`.
* `fourth_order_sees_direction`: for `0 < m ≤ 1` the directions `(3, 4, 0)` and `(5, 0, 0)`, of one length,
  have equal second-order coefficients and different fourth-order coefficients.
* `F0200`: the four clauses of the square together.
* `restTau_small_mass`: `(cosh E₀ - 1)/m² → 1/72` as `m → 0⁺`.

## Scope

* The waves are the pairs `e^{E t} e^{i θ·Y} (qL, qR)` with constant `qL, qR`, not both zero. Rates come in
  pairs `E, -E` (`bodyWave_iff_abs`); the frequency is the nonnegative one.
* The expansion is along each ray `κ ↦ κ n` separately, as `κ → 0` with `κ ≠ 0`; no uniformity in `n` is
  claimed.
* The sign of the direction term is proved for `0 < m ≤ 1` only.
* The class weights `(1, 1/2, 1)` and the reading of a decay rate as a frequency are part of the statement's
  setting (definitions `BodyWave`, `IsFrequency`); they are not derived here from anything else.
-/

open Real Filter Topology Quaternion

namespace W42_F0200

noncomputable section

/-! ## 1. The 24 bonds and their three classes -/

/-- Lattice vectors in doubled coordinates, tick first: entry `0` counts ticks, entries `1, 2, 3` count half cube
edges along the three axes of space. -/
abbrev V4 := Fin 4 → ℤ

/-- The two steps of two ticks with no change of place. -/
def unitBonds : List V4 := [![2, 0, 0, 0], ![-2, 0, 0, 0]]

/-- The sixteen steps of one tick forward or back, each with one of the eight half-steps of a move (half a cube
diagonal). -/
def toneBonds : List V4 :=
  [![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1],
   ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, -1],
   ![-1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, 1, -1, 1], ![-1, 1, -1, -1],
   ![-1, -1, 1, 1], ![-1, -1, 1, -1], ![-1, -1, -1, 1], ![-1, -1, -1, -1]]

/-- The six steps of one cube edge with no tick. -/
def edgeBonds : List V4 :=
  [![0, 2, 0, 0], ![0, -2, 0, 0], ![0, 0, 2, 0], ![0, 0, -2, 0], ![0, 0, 0, 2], ![0, 0, 0, -2]]

/-- **The 24 bonds**: the two-tick steps, the one-tick steps and the cube edges. -/
def bonds24 : List V4 := unitBonds ++ toneBonds ++ edgeBonds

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

/-- Every bond has squared length `4` in the doubled coordinates, and the reverse of a bond is a bond. -/
theorem bonds24_sphere :
    (∀ b ∈ bonds24, b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2 = 4) ∧ (∀ b ∈ bonds24, -b ∈ bonds24) := by
  decide

/-- **The class weight of a bond, by its tick span**: `wu` on the two-tick steps, `wt` on the one-tick steps and
`we` on the cube edges. -/
def classWeight (wu wt we : ℝ) (b : V4) : ℝ :=
  if b 0 = 2 ∨ b 0 = -2 then wu else if b 0 = 0 then we else wt

theorem classWeight_unit (wu wt we : ℝ) : ∀ b ∈ unitBonds, classWeight wu wt we b = wu := by
  have h : ∀ b ∈ unitBonds, b 0 = 2 ∨ b 0 = -2 := by decide
  intro b hb
  rw [classWeight, if_pos (h b hb)]

theorem classWeight_tone (wu wt we : ℝ) : ∀ b ∈ toneBonds, classWeight wu wt we b = wt := by
  have h : ∀ b ∈ toneBonds, ¬(b 0 = 2 ∨ b 0 = -2) ∧ ¬(b 0 = 0) := by decide
  intro b hb
  rw [classWeight, if_neg (h b hb).1, if_neg (h b hb).2]

theorem classWeight_edge (wu wt we : ℝ) : ∀ b ∈ edgeBonds, classWeight wu wt we b = we := by
  have h : ∀ b ∈ edgeBonds, ¬(b 0 = 2 ∨ b 0 = -2) ∧ b 0 = 0 := by decide
  intro b hb
  rw [classWeight, if_neg (h b hb).1, if_pos (h b hb).2]

/-! ## 2. The four-state law on the 24 bonds -/

/-- A bond read as a quaternion: half the doubled vector, `(b 0 + b 1 i + b 2 j + b 3 k) / 2`. -/
def toQ (b : V4) : ℍ[ℂ] := ⟨(b 0 : ℂ) / 2, (b 1 : ℂ) / 2, (b 2 : ℂ) / 2, (b 3 : ℂ) / 2⟩

/-- The hop over the 24 bonds: `(D ψ)(X) = Σ_b b · ψ(X + b)`, the bond acting as a quaternion from the left. -/
def hop (ψ : V4 → ℍ[ℂ]) (X : V4) : ℍ[ℂ] := (bonds24.map fun b => toQ b * ψ (X + b)).sum

/-- The mirror hop: `(D' ψ)(X) = Σ_b b* · ψ(X + b)`, with the conjugate quaternion of the bond. -/
def hopMirror (ψ : V4 → ℍ[ℂ]) (X : V4) : ℍ[ℂ] := (bonds24.map fun b => star (toQ b) * ψ (X + b)).sum

/-- The weighted bond sum: `(W ψ)(X) = Σ_b w(b) · (ψ(X) - ψ(X + b))`, `w` the class weight of the bond. -/
def bondSum (wu wt we : ℝ) (ψ : V4 → ℍ[ℂ]) (X : V4) : ℍ[ℂ] :=
  (bonds24.map fun b => (((classWeight wu wt we b : ℝ) : ℂ) : ℍ[ℂ]) * (ψ X - ψ (X + b))).sum

/-- **The weighted four-state law on the 24 bonds**, for a pair of quaternion fields `ψL, ψR`, with mass `m`
and class weights `wu, wt, we`: at every place `X`,
`D ψL + (2m + W) ψR = 0` and `D' ψR + (2m + W) ψL = 0`. -/
def Law4 (m wu wt we : ℝ) (ψL ψR : V4 → ℍ[ℂ]) : Prop :=
  ∀ X : V4,
    hop ψL X + ((((2 * m : ℝ) : ℂ) : ℍ[ℂ]) * ψR X + bondSum wu wt we ψR X) = 0 ∧
    hopMirror ψR X + ((((2 * m : ℝ) : ℂ) : ℍ[ℂ]) * ψL X + bondSum wu wt we ψL X) = 0

/-! ## 3. Decaying waves -/

/-- The factor of a decaying wave at the place `X = (t, Y)`: `e^{E t} e^{i θ·Y}`, with decay rate `E` per tick
and wave vector `θ` per half cube edge. -/
def phase (E : ℝ) (θ : Fin 3 → ℝ) (X : V4) : ℂ :=
  Complex.exp ((E : ℂ) * (X 0 : ℂ) +
    Complex.I * ((θ 0 : ℂ) * (X 1 : ℂ) + (θ 1 : ℂ) * (X 2 : ℂ) + (θ 2 : ℂ) * (X 3 : ℂ)))

/-- The decaying wave `X ↦ e^{E t} e^{i θ·Y} q` with constant quaternion `q`. -/
def wave (E : ℝ) (θ : Fin 3 → ℝ) (q : ℍ[ℂ]) (X : V4) : ℍ[ℂ] := ((phase E θ X : ℂ) : ℍ[ℂ]) * q

theorem phase_add (E : ℝ) (θ : Fin 3 → ℝ) (X b : V4) : phase E θ (X + b) = phase E θ X * phase E θ b := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add]
  ring

theorem phase_ne_zero (E : ℝ) (θ : Fin 3 → ℝ) (X : V4) : phase E θ X ≠ 0 := Complex.exp_ne_zero _

/-- `e^{E n}`: the factor of `n` ticks. -/
def tick (E : ℝ) (n : ℤ) : ℂ := Complex.exp ((E : ℂ) * (n : ℂ))

/-- `e^{i t n}`: the factor of `n` half edges along one axis. -/
def turn (t : ℝ) (n : ℤ) : ℂ := Complex.exp (Complex.I * ((t : ℂ) * (n : ℂ)))

theorem phase_vec (E : ℝ) (θ : Fin 3 → ℝ) (a b c d : ℤ) :
    phase E θ ![a, b, c, d] = tick E a * turn (θ 0) b * turn (θ 1) c * turn (θ 2) d := by
  show Complex.exp ((E : ℂ) * (a : ℂ) +
    Complex.I * ((θ 0 : ℂ) * (b : ℂ) + (θ 1 : ℂ) * (c : ℂ) + (θ 2 : ℂ) * (d : ℂ))) = _
  rw [tick, turn, turn, turn, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

theorem vec4_0 (a b c d : ℤ) : (![a, b, c, d] : V4) 0 = a := rfl

theorem vec4_1 (a b c d : ℤ) : (![a, b, c, d] : V4) 1 = b := rfl

theorem vec4_2 (a b c d : ℤ) : (![a, b, c, d] : V4) 2 = c := rfl

theorem vec4_3 (a b c d : ℤ) : (![a, b, c, d] : V4) 3 = d := rfl

theorem tick_zero (E : ℝ) : tick E 0 = 1 := by
  rw [tick, Int.cast_zero, mul_zero, Complex.exp_zero]

theorem tick_one (E : ℝ) : tick E 1 = (Real.cosh E : ℂ) + (Real.sinh E : ℂ) := by
  rw [tick, Int.cast_one, mul_one, Complex.ofReal_cosh, Complex.ofReal_sinh, Complex.cosh_add_sinh]

theorem tick_neg_one (E : ℝ) : tick E (-1) = (Real.cosh E : ℂ) - (Real.sinh E : ℂ) := by
  rw [tick, Int.cast_neg, Int.cast_one, mul_neg, mul_one, Complex.ofReal_cosh, Complex.ofReal_sinh,
    Complex.cosh_sub_sinh]

theorem tick_two (E : ℝ) : tick E 2 = ((Real.cosh E : ℂ) + (Real.sinh E : ℂ)) ^ 2 := by
  rw [← tick_one, tick, tick, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem tick_neg_two (E : ℝ) : tick E (-2) = ((Real.cosh E : ℂ) - (Real.sinh E : ℂ)) ^ 2 := by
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

/-! ## 4. The law on a decaying wave is a two by two quaternion system -/

/-- A complex scalar moves through a quaternion product. -/
theorem coe_mul_swap (z : ℂ) (h q : ℍ[ℂ]) : h * ((z : ℍ[ℂ]) * q) = (z : ℍ[ℂ]) * (h * q) := by
  rw [← mul_assoc, ← Quaternion.coe_commutes, mul_assoc]

theorem coe_mul_eq_zero (z : ℂ) (q : ℍ[ℂ]) : (z : ℍ[ℂ]) * q = 0 ↔ z = 0 ∨ q = 0 := by
  rw [Quaternion.coe_mul_eq_smul, smul_eq_zero]

theorem coe_list_sum (l : List V4) (f : V4 → ℂ) :
    (((l.map f).sum : ℂ) : ℍ[ℂ]) = (l.map fun x => ((f x : ℂ) : ℍ[ℂ])).sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Quaternion.coe_add, ih]

theorem star_list_sum (l : List V4) (f : V4 → ℍ[ℂ]) :
    star (l.map f).sum = (l.map fun x => star (f x)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, star_add, ih]

/-- **The two by two quaternion system** `A qL + α qR = 0`, `A* qR + α qL = 0` has a nonzero solution exactly
when `A* A = α ^ 2`. -/
theorem four_solvable (A : ℍ[ℂ]) (α : ℂ) :
    (∃ qL qR : ℍ[ℂ], (qL ≠ 0 ∨ qR ≠ 0) ∧ A * qL + (α : ℍ[ℂ]) * qR = 0 ∧
        star A * qR + (α : ℍ[ℂ]) * qL = 0) ↔ normSq A = α ^ 2 := by
  have idL : ∀ qL qR : ℍ[ℂ], ((normSq A - α ^ 2 : ℂ) : ℍ[ℂ]) * qL =
      star A * (A * qL + (α : ℍ[ℂ]) * qR) - (α : ℍ[ℂ]) * (star A * qR + (α : ℍ[ℂ]) * qL) := by
    intro qL qR
    rw [Quaternion.coe_sub, Quaternion.coe_pow, ← Quaternion.star_mul_self, mul_add, mul_add,
      coe_mul_swap α (star A) qR]
    noncomm_ring
  have idR : ∀ qL qR : ℍ[ℂ], ((normSq A - α ^ 2 : ℂ) : ℍ[ℂ]) * qR =
      A * (star A * qR + (α : ℍ[ℂ]) * qL) - (α : ℍ[ℂ]) * (A * qL + (α : ℍ[ℂ]) * qR) := by
    intro qL qR
    rw [Quaternion.coe_sub, Quaternion.coe_pow, ← Quaternion.self_mul_star, mul_add, mul_add,
      coe_mul_swap α A qL]
    noncomm_ring
  constructor
  · rintro ⟨qL, qR, hne, h1, h2⟩
    have hL : ((normSq A - α ^ 2 : ℂ) : ℍ[ℂ]) * qL = 0 := by
      rw [idL qL qR, h1, h2, mul_zero, mul_zero, sub_zero]
    have hR : ((normSq A - α ^ 2 : ℂ) : ℍ[ℂ]) * qR = 0 := by
      rw [idR qL qR, h1, h2, mul_zero, mul_zero, sub_zero]
    rcases hne with h | h
    · exact sub_eq_zero.1 (((coe_mul_eq_zero _ _).1 hL).resolve_right h)
    · exact sub_eq_zero.1 (((coe_mul_eq_zero _ _).1 hR).resolve_right h)
  · intro h
    by_cases hα : α = 0
    · by_cases hA : A = 0
      · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
        · rw [hA, zero_mul, mul_zero, add_zero]
        · rw [mul_zero, hα, Quaternion.coe_zero, zero_mul, add_zero]
      · refine ⟨star A, 0, Or.inl (star_ne_zero.2 hA), ?_, ?_⟩
        · rw [Quaternion.self_mul_star, h, hα, mul_zero, add_zero, zero_pow two_ne_zero, Quaternion.coe_zero]
        · rw [mul_zero, hα, Quaternion.coe_zero, zero_mul, add_zero]
    · refine ⟨star A, ((-α : ℂ) : ℍ[ℂ]), Or.inr ?_, ?_, ?_⟩
      · intro h1
        exact hα (neg_eq_zero.1 (Quaternion.coe_injective (by rw [h1, Quaternion.coe_zero])))
      · rw [Quaternion.self_mul_star, h, ← Quaternion.coe_mul, ← Quaternion.coe_add]
        have e : α ^ 2 + α * -α = 0 := by ring
        rw [e, Quaternion.coe_zero]
      · rw [← Quaternion.coe_commutes (-α) (star A), ← add_mul, ← Quaternion.coe_add, neg_add_cancel,
          Quaternion.coe_zero, zero_mul]

/-- The multiplier of the hop on a decaying wave: `Σ_b e(b) · b`, with `e(b)` the wave's factor on the bond. -/
def hopSymbol (E : ℝ) (θ : Fin 3 → ℝ) : ℍ[ℂ] := (bonds24.map fun b => ((phase E θ b : ℂ) : ℍ[ℂ]) * toQ b).sum

/-- The multiplier of the weighted bond sum on a decaying wave: `Σ_b w(b) (1 - e(b))`. -/
def sumSymbol (wu wt we E : ℝ) (θ : Fin 3 → ℝ) : ℂ :=
  (bonds24.map fun b => ((classWeight wu wt we b : ℝ) : ℂ) * (1 - phase E θ b)).sum

theorem sum_wave (E : ℝ) (θ : Fin 3 → ℝ) (l : List V4) (h : V4 → ℍ[ℂ]) (q : ℍ[ℂ]) (X : V4) :
    (l.map fun b => h b * wave E θ q (X + b)).sum =
      ((phase E θ X : ℂ) : ℍ[ℂ]) * ((l.map fun b => ((phase E θ b : ℂ) : ℍ[ℂ]) * h b).sum * q) := by
  have e : (fun b => h b * wave E θ q (X + b)) =
      fun b => ((phase E θ X : ℂ) : ℍ[ℂ]) * (((phase E θ b : ℂ) : ℍ[ℂ]) * h b * q) := by
    funext b
    rw [wave, phase_add, coe_mul_swap, Quaternion.coe_mul, mul_assoc, mul_assoc]
  rw [e, List.sum_map_mul_left, List.sum_map_mul_right]

/-- **On a decaying wave the hop multiplies by its symbol.** -/
theorem hop_wave (E : ℝ) (θ : Fin 3 → ℝ) (q : ℍ[ℂ]) (X : V4) :
    hop (wave E θ q) X = ((phase E θ X : ℂ) : ℍ[ℂ]) * (hopSymbol E θ * q) :=
  sum_wave E θ bonds24 toQ q X

/-- **On a decaying wave the mirror hop multiplies by the conjugate symbol.** -/
theorem hopMirror_wave (E : ℝ) (θ : Fin 3 → ℝ) (q : ℍ[ℂ]) (X : V4) :
    hopMirror (wave E θ q) X = ((phase E θ X : ℂ) : ℍ[ℂ]) * (star (hopSymbol E θ) * q) := by
  have e : star (hopSymbol E θ) = (bonds24.map fun b => ((phase E θ b : ℂ) : ℍ[ℂ]) * star (toQ b)).sum := by
    rw [hopSymbol, star_list_sum]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    rw [star_mul, Quaternion.star_coe, Quaternion.coe_commutes]
  rw [e]
  exact sum_wave E θ bonds24 (fun b => star (toQ b)) q X

/-- **On a decaying wave the weighted bond sum multiplies by its symbol.** -/
theorem bondSum_wave (wu wt we E : ℝ) (θ : Fin 3 → ℝ) (q : ℍ[ℂ]) (X : V4) :
    bondSum wu wt we (wave E θ q) X =
      ((phase E θ X : ℂ) : ℍ[ℂ]) * (((sumSymbol wu wt we E θ : ℂ) : ℍ[ℂ]) * q) := by
  have e : (fun b => (((classWeight wu wt we b : ℝ) : ℂ) : ℍ[ℂ]) * (wave E θ q X - wave E θ q (X + b))) =
      fun b => ((((classWeight wu wt we b : ℝ) : ℂ) * (1 - phase E θ b) : ℂ) : ℍ[ℂ]) *
        (((phase E θ X : ℂ) : ℍ[ℂ]) * q) := by
    funext b
    rw [wave, wave, phase_add, ← sub_mul, ← Quaternion.coe_sub, ← mul_assoc, ← Quaternion.coe_mul,
      ← mul_assoc, ← Quaternion.coe_mul]
    congr 2
    ring
  rw [bondSum, e, List.sum_map_mul_right, ← coe_list_sum, coe_mul_swap]
  rfl

/-- **The law on a pair of decaying waves** is the two by two system with `A` the hop's symbol and
`α = 2m + ` the bond sum's symbol. -/
theorem law_wave_iff (m wu wt we E : ℝ) (θ : Fin 3 → ℝ) (qL qR : ℍ[ℂ]) :
    Law4 m wu wt we (wave E θ qL) (wave E θ qR) ↔
      hopSymbol E θ * qL + ((((2 * m : ℝ) : ℂ) + sumSymbol wu wt we E θ : ℂ) : ℍ[ℂ]) * qR = 0 ∧
      star (hopSymbol E θ) * qR + ((((2 * m : ℝ) : ℂ) + sumSymbol wu wt we E θ : ℂ) : ℍ[ℂ]) * qL = 0 := by
  have key : ∀ (A q q' : ℍ[ℂ]) (X : V4),
      ((phase E θ X : ℂ) : ℍ[ℂ]) * (A * q) + ((((2 * m : ℝ) : ℂ) : ℍ[ℂ]) * wave E θ q' X +
        ((phase E θ X : ℂ) : ℍ[ℂ]) * (((sumSymbol wu wt we E θ : ℂ) : ℍ[ℂ]) * q')) =
      ((phase E θ X : ℂ) : ℍ[ℂ]) *
        (A * q + ((((2 * m : ℝ) : ℂ) + sumSymbol wu wt we E θ : ℂ) : ℍ[ℂ]) * q') := by
    intro A q q' X
    rw [wave, coe_mul_swap, Quaternion.coe_add, add_mul, mul_add, mul_add]
  have red : ∀ X : V4,
      (hop (wave E θ qL) X + ((((2 * m : ℝ) : ℂ) : ℍ[ℂ]) * wave E θ qR X +
          bondSum wu wt we (wave E θ qR) X) = 0 ∧
        hopMirror (wave E θ qR) X + ((((2 * m : ℝ) : ℂ) : ℍ[ℂ]) * wave E θ qL X +
          bondSum wu wt we (wave E θ qL) X) = 0) ↔
      (hopSymbol E θ * qL + ((((2 * m : ℝ) : ℂ) + sumSymbol wu wt we E θ : ℂ) : ℍ[ℂ]) * qR = 0 ∧
        star (hopSymbol E θ) * qR +
          ((((2 * m : ℝ) : ℂ) + sumSymbol wu wt we E θ : ℂ) : ℍ[ℂ]) * qL = 0) := by
    intro X
    rw [hop_wave, hopMirror_wave, bondSum_wave, bondSum_wave, key, key, coe_mul_eq_zero, coe_mul_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.resolve_left (phase_ne_zero E θ X), h2.resolve_left (phase_ne_zero E θ X)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr h1, Or.inr h2⟩
  constructor
  · intro h
    exact (red 0).1 (h 0)
  · intro h X
    exact (red X).2 h

/-- **A nonzero pair of decaying waves solves the law exactly when the symbols satisfy one equation.** -/
theorem wave_exists_iff (m wu wt we E : ℝ) (θ : Fin 3 → ℝ) :
    (∃ qL qR : ℍ[ℂ], (qL ≠ 0 ∨ qR ≠ 0) ∧ Law4 m wu wt we (wave E θ qL) (wave E θ qR)) ↔
      normSq (hopSymbol E θ) = (((2 * m : ℝ) : ℂ) + sumSymbol wu wt we E θ) ^ 2 := by
  rw [← four_solvable]
  constructor
  · rintro ⟨qL, qR, hne, h⟩
    exact ⟨qL, qR, hne, (law_wave_iff m wu wt we E θ qL qR).1 h⟩
  · rintro ⟨qL, qR, hne, h⟩
    exact ⟨qL, qR, hne, (law_wave_iff m wu wt we E θ qL qR).2 h⟩

/-! ## 5. The symbols in closed form, and the law's determinant -/

/-- `P = cos θ₀ cos θ₁ cos θ₂`. -/
def bdP (θ : Fin 3 → ℝ) : ℝ := cos (θ 0) * cos (θ 1) * cos (θ 2)

/-- `C = cos 2θ₀ + cos 2θ₁ + cos 2θ₂`. -/
def bdC (θ : Fin 3 → ℝ) : ℝ := cos (2 * θ 0) + cos (2 * θ 1) + cos (2 * θ 2)

/-- `a₀ = sin θ₀ cos θ₁ cos θ₂`. -/
def bdA0 (θ : Fin 3 → ℝ) : ℝ := sin (θ 0) * (cos (θ 1) * cos (θ 2))

/-- `a₁ = sin θ₁ cos θ₀ cos θ₂`. -/
def bdA1 (θ : Fin 3 → ℝ) : ℝ := sin (θ 1) * (cos (θ 0) * cos (θ 2))

/-- `a₂ = sin θ₂ cos θ₀ cos θ₁`. -/
def bdA2 (θ : Fin 3 → ℝ) : ℝ := sin (θ 2) * (cos (θ 0) * cos (θ 1))

/-- `s₀ = sin 2θ₀`. -/
def bdS0 (θ : Fin 3 → ℝ) : ℝ := sin (2 * θ 0)

/-- `s₁ = sin 2θ₁`. -/
def bdS1 (θ : Fin 3 → ℝ) : ℝ := sin (2 * θ 1)

/-- `s₂ = sin 2θ₂`. -/
def bdS2 (θ : Fin 3 → ℝ) : ℝ := sin (2 * θ 2)

/-- **The determinant of the weighted four-state law on a decaying wave**, as a polynomial in the time factor
`w = cosh E`: class weights `ru, rt, re`, mass `m`, and the wave vector's data `P`, `C`, `a_j`, `s_j`.
`law_decaying_wave_iff` proves that this is the law's determinant. -/
def bodyDet (ru rt re m P C a1 a2 a3 s1 s2 s3 w : ℝ) : ℝ :=
  (m + 2 * ru * (1 - w ^ 2) + 8 * rt * (1 - P * w) + re * (3 - C)) ^ 2 - 4 * (w ^ 2 - 1) * (w + 2 * P) ^ 2 +
    ((4 * a1 * w + s1) ^ 2 + (4 * a2 * w + s2) ^ 2 + (4 * a3 * w + s3) ^ 2)

/-- The four components of `Σ_b φ(b) · b` are the four sums `Σ_b φ(b) b_a / 2`. -/
theorem sum_coe_mul_toQ (φ : V4 → ℂ) (l : List V4) :
    (l.map fun b => ((φ b : ℂ) : ℍ[ℂ]) * toQ b).sum =
      ⟨(l.map fun b => φ b * ((b 0 : ℂ) / 2)).sum, (l.map fun b => φ b * ((b 1 : ℂ) / 2)).sum,
       (l.map fun b => φ b * ((b 2 : ℂ) / 2)).sum, (l.map fun b => φ b * ((b 3 : ℂ) / 2)).sum⟩ := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    ext <;> simp [toQ]

/-- The tick component of the hop's symbol: `4 sinh E (cosh E + 2P)`. -/
theorem hop_comp0 (E : ℝ) (θ : Fin 3 → ℝ) :
    (bonds24.map fun b => phase E θ b * ((b 0 : ℂ) / 2)).sum =
      ((4 * sinh E * (cosh E + 2 * bdP θ) : ℝ) : ℂ) := by
  simp only [bonds24, unitBonds, toneBonds, edgeBonds, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, phase_vec, vec4_0, tick_zero, tick_one, tick_neg_one, tick_two,
    tick_neg_two, turn_zero, turn_one, turn_neg_one, turn_two, turn_neg_two, bdP]
  push_cast
  ring

/-- The first place component of the hop's symbol: `2i (4 a₀ cosh E + s₀)`. -/
theorem hop_comp1 (E : ℝ) (θ : Fin 3 → ℝ) :
    (bonds24.map fun b => phase E θ b * ((b 1 : ℂ) / 2)).sum =
      Complex.I * ((2 * (4 * bdA0 θ * cosh E + bdS0 θ) : ℝ) : ℂ) := by
  simp only [bonds24, unitBonds, toneBonds, edgeBonds, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, phase_vec, vec4_1, tick_zero, tick_one, tick_neg_one, tick_two,
    tick_neg_two, turn_zero, turn_one, turn_neg_one, turn_two, turn_neg_two, bdA0, bdS0, Real.sin_two_mul]
  push_cast
  ring

/-- The second place component of the hop's symbol: `2i (4 a₁ cosh E + s₁)`. -/
theorem hop_comp2 (E : ℝ) (θ : Fin 3 → ℝ) :
    (bonds24.map fun b => phase E θ b * ((b 2 : ℂ) / 2)).sum =
      Complex.I * ((2 * (4 * bdA1 θ * cosh E + bdS1 θ) : ℝ) : ℂ) := by
  simp only [bonds24, unitBonds, toneBonds, edgeBonds, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, phase_vec, vec4_2, tick_zero, tick_one, tick_neg_one, tick_two,
    tick_neg_two, turn_zero, turn_one, turn_neg_one, turn_two, turn_neg_two, bdA1, bdS1, Real.sin_two_mul]
  push_cast
  ring

/-- The third place component of the hop's symbol: `2i (4 a₂ cosh E + s₂)`. -/
theorem hop_comp3 (E : ℝ) (θ : Fin 3 → ℝ) :
    (bonds24.map fun b => phase E θ b * ((b 3 : ℂ) / 2)).sum =
      Complex.I * ((2 * (4 * bdA2 θ * cosh E + bdS2 θ) : ℝ) : ℂ) := by
  simp only [bonds24, unitBonds, toneBonds, edgeBonds, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, phase_vec, vec4_3, tick_zero, tick_one, tick_neg_one, tick_two,
    tick_neg_two, turn_zero, turn_one, turn_neg_one, turn_two, turn_neg_two, bdA2, bdS2, Real.sin_two_mul]
  push_cast
  ring

/-- The two-tick steps: `Σ (1 - e(b)) = 4 (1 - cosh² E)`. -/
theorem unit_sum (E : ℝ) (θ : Fin 3 → ℝ) :
    (unitBonds.map fun b => 1 - phase E θ b).sum = ((4 * (1 - cosh E ^ 2) : ℝ) : ℂ) := by
  simp only [unitBonds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, phase_vec, tick_two,
    tick_neg_two, turn_zero]
  push_cast
  linear_combination (2 : ℂ) * Complex.cosh_sq (E : ℂ)

/-- The one-tick steps: `Σ (1 - e(b)) = 16 (1 - P cosh E)`. -/
theorem tone_sum (E : ℝ) (θ : Fin 3 → ℝ) :
    (toneBonds.map fun b => 1 - phase E θ b).sum = ((16 * (1 - bdP θ * cosh E) : ℝ) : ℂ) := by
  simp only [toneBonds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, phase_vec, tick_one,
    tick_neg_one, turn_one, turn_neg_one, bdP]
  push_cast
  ring

/-- The cube edges: `Σ (1 - e(b)) = 2 (3 - C)`. -/
theorem edge_sum (E : ℝ) (θ : Fin 3 → ℝ) :
    (edgeBonds.map fun b => 1 - phase E θ b).sum = ((2 * (3 - bdC θ) : ℝ) : ℂ) := by
  simp only [edgeBonds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, phase_vec, tick_zero,
    turn_zero, turn_two, turn_neg_two, bdC, Real.cos_two_mul]
  push_cast
  linear_combination
    (-2 * (Complex.sin (θ 0 : ℂ) ^ 2 + Complex.sin (θ 1 : ℂ) ^ 2 + Complex.sin (θ 2 : ℂ) ^ 2)) * Complex.I_sq +
      2 * Complex.sin_sq_add_cos_sq (θ 0 : ℂ) + 2 * Complex.sin_sq_add_cos_sq (θ 1 : ℂ) +
      2 * Complex.sin_sq_add_cos_sq (θ 2 : ℂ)

/-- **The bond sum's symbol in closed form**: `2 (2 wu (1 - w²) + 8 wt (1 - P w) + we (3 - C))`, `w = cosh E`. -/
theorem sumSymbol_eq (wu wt we E : ℝ) (θ : Fin 3 → ℝ) :
    sumSymbol wu wt we E θ =
      ((2 * (2 * wu * (1 - cosh E ^ 2) + 8 * wt * (1 - bdP θ * cosh E) + we * (3 - bdC θ)) : ℝ) : ℂ) := by
  have hu : (unitBonds.map fun b => ((classWeight wu wt we b : ℝ) : ℂ) * (1 - phase E θ b)).sum =
      (wu : ℂ) * (unitBonds.map fun b => 1 - phase E θ b).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun b hb => by rw [classWeight_unit wu wt we b hb])
  have ht : (toneBonds.map fun b => ((classWeight wu wt we b : ℝ) : ℂ) * (1 - phase E θ b)).sum =
      (wt : ℂ) * (toneBonds.map fun b => 1 - phase E θ b).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun b hb => by rw [classWeight_tone wu wt we b hb])
  have he : (edgeBonds.map fun b => ((classWeight wu wt we b : ℝ) : ℂ) * (1 - phase E θ b)).sum =
      (we : ℂ) * (edgeBonds.map fun b => 1 - phase E θ b).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun b hb => by rw [classWeight_edge wu wt we b hb])
  rw [sumSymbol, bonds24, List.map_append, List.map_append, List.sum_append, List.sum_append, hu, ht, he,
    unit_sum, tone_sum, edge_sum]
  push_cast
  ring

/-- **The hop's symbol has `A* A = 16 (w² - 1)(w + 2P)² - 4 Σ (4 a_j w + s_j)²`**, `w = cosh E`. -/
theorem normSq_hopSymbol (E : ℝ) (θ : Fin 3 → ℝ) :
    normSq (hopSymbol E θ) =
      ((16 * (cosh E ^ 2 - 1) * (cosh E + 2 * bdP θ) ^ 2 -
        4 * ((4 * bdA0 θ * cosh E + bdS0 θ) ^ 2 + (4 * bdA1 θ * cosh E + bdS1 θ) ^ 2 +
          (4 * bdA2 θ * cosh E + bdS2 θ) ^ 2) : ℝ) : ℂ) := by
  rw [hopSymbol, sum_coe_mul_toQ, hop_comp0, hop_comp1, hop_comp2, hop_comp3, Quaternion.normSq_def']
  show ((4 * sinh E * (cosh E + 2 * bdP θ) : ℝ) : ℂ) ^ 2 +
      (Complex.I * ((2 * (4 * bdA0 θ * cosh E + bdS0 θ) : ℝ) : ℂ)) ^ 2 +
      (Complex.I * ((2 * (4 * bdA1 θ * cosh E + bdS1 θ) : ℝ) : ℂ)) ^ 2 +
      (Complex.I * ((2 * (4 * bdA2 θ * cosh E + bdS2 θ) : ℝ) : ℂ)) ^ 2 = _
  push_cast
  linear_combination
    (-16 * (Complex.cosh (E : ℂ) + 2 * (bdP θ : ℂ)) ^ 2) * Complex.cosh_sq (E : ℂ) +
      (4 * ((4 * (bdA0 θ : ℂ) * Complex.cosh (E : ℂ) + (bdS0 θ : ℂ)) ^ 2 +
        (4 * (bdA1 θ : ℂ) * Complex.cosh (E : ℂ) + (bdS1 θ : ℂ)) ^ 2 +
        (4 * (bdA2 θ : ℂ) * Complex.cosh (E : ℂ) + (bdS2 θ : ℂ)) ^ 2)) * Complex.I_sq

/-- **`bodyDet` is the four-state law's determinant.** At every mass and every class weights, the law has a
nonzero pair of decaying waves `e^{E t} e^{i θ·Y} (qL, qR)` exactly when `bodyDet` vanishes at the time factor
`w = cosh E`. -/
theorem law_decaying_wave_iff (m wu wt we E : ℝ) (θ : Fin 3 → ℝ) :
    (∃ qL qR : ℍ[ℂ], (qL ≠ 0 ∨ qR ≠ 0) ∧ Law4 m wu wt we (wave E θ qL) (wave E θ qR)) ↔
      bodyDet wu wt we m (bdP θ) (bdC θ) (bdA0 θ) (bdA1 θ) (bdA2 θ) (bdS0 θ) (bdS1 θ) (bdS2 θ) (cosh E) = 0 := by
  rw [wave_exists_iff, normSq_hopSymbol, sumSymbol_eq, ← Complex.ofReal_add, ← Complex.ofReal_pow,
    Complex.ofReal_inj]
  unfold bodyDet
  constructor
  · intro h
    linear_combination (-1 / 4 : ℝ) * h
  · intro h
    linear_combination (-4 : ℝ) * h

/-! ## 6. At the weights `(1, 1/2, 1)` the determinant is a quadratic in the time factor -/

/-- **The determinant as a polynomial in `w`, at every class weights**: a quartic with top coefficients
`4 (ru² - 1)` on `w⁴` and `16 P (2 ru rt - 1)` on `w³`. -/
theorem bodyDet_poly (ru rt re m P C a1 a2 a3 s1 s2 s3 w : ℝ) :
    bodyDet ru rt re m P C a1 a2 a3 s1 s2 s3 w =
      4 * (ru ^ 2 - 1) * w ^ 4 + 16 * P * (2 * ru * rt - 1) * w ^ 3 +
        4 * (C * re * ru + 16 * P ^ 2 * rt ^ 2 - 4 * P ^ 2 + 4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - m * ru - 3 * re * ru -
          8 * rt * ru - 2 * ru ^ 2 + 1) * w ^ 2 +
        8 * (2 * C * P * re * rt - 2 * P * m * rt - 6 * P * re * rt - 16 * P * rt ^ 2 - 4 * P * rt * ru + 2 * P +
          (a1 * s1 + a2 * s2 + a3 * s3)) * w +
        ((m + 2 * ru + 8 * rt + re * (3 - C)) ^ 2 + 16 * P ^ 2 + (s1 ^ 2 + s2 ^ 2 + s3 ^ 2)) := by
  unfold bodyDet
  ring

/-- The coefficient of `w²` at the weights `(1, 1/2, 1)`. -/
def bodyA (m C a1 a2 a3 : ℝ) : ℝ := 4 * (C + 4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - m - 8)

/-- The coefficient of `w` at the weights `(1, 1/2, 1)`. -/
def bodyB (m P C a1 a2 a3 s1 s2 s3 : ℝ) : ℝ := 8 * (C * P - P * m - 7 * P + (a1 * s1 + a2 * s2 + a3 * s3))

/-- The constant coefficient at the weights `(1, 1/2, 1)`. -/
def bodyC0 (m P C s1 s2 s3 : ℝ) : ℝ := (m + 9 - C) ^ 2 + 16 * P ^ 2 + (s1 ^ 2 + s2 ^ 2 + s3 ^ 2)

/-- **At the weights `(1, 1/2, 1)` the determinant is a quadratic in `w = cosh E`**, at every wave vector and
mass. -/
theorem bodyDet_quadratic (m P C a1 a2 a3 s1 s2 s3 w : ℝ) :
    bodyDet 1 (1 / 2) 1 m P C a1 a2 a3 s1 s2 s3 w =
      bodyA m C a1 a2 a3 * w ^ 2 + bodyB m P C a1 a2 a3 s1 s2 s3 * w + bodyC0 m P C s1 s2 s3 := by
  unfold bodyDet bodyA bodyB bodyC0
  ring

/-- At `w = 1` the determinant is a sum of squares, for every weight. -/
theorem bodyDet_one_nonneg (ru rt re m P C a1 a2 a3 s1 s2 s3 : ℝ) :
    0 ≤ bodyDet ru rt re m P C a1 a2 a3 s1 s2 s3 1 := by
  unfold bodyDet
  have e : (4 : ℝ) * (1 ^ 2 - 1) * (1 + 2 * P) ^ 2 = 0 := by ring
  rw [e, sub_zero]
  positivity

/-- The positive root of `A w² + B w + C` for `A < 0 < C`. -/
def posRoot (A B C : ℝ) : ℝ := (B + √(B ^ 2 - 4 * A * C)) / (-(2 * A))

theorem posRoot_disc_pos {A B C : ℝ} (hA : A < 0) (hC : 0 < C) : B ^ 2 < B ^ 2 - 4 * A * C := by
  nlinarith [mul_pos (neg_pos.mpr hA) hC]

theorem posRoot_sqrt_gt {A B C : ℝ} (hA : A < 0) (hC : 0 < C) : |B| < √(B ^ 2 - 4 * A * C) := by
  have h := posRoot_disc_pos (B := B) hA hC
  have hD : 0 ≤ B ^ 2 - 4 * A * C := by linarith [sq_nonneg B]
  have hs := Real.sq_sqrt hD
  have hr := Real.sqrt_nonneg (B ^ 2 - 4 * A * C)
  by_contra hcon
  push_neg at hcon
  have h2 : √(B ^ 2 - 4 * A * C) ^ 2 ≤ |B| ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcon) (add_nonneg (abs_nonneg B) hr)]
  rw [sq_abs] at h2
  linarith

theorem posRoot_mul {A B C : ℝ} (hA : A < 0) :
    posRoot A B C * (-(2 * A)) = B + √(B ^ 2 - 4 * A * C) := by
  unfold posRoot
  exact div_mul_cancel₀ _ (by linarith : -(2 * A) ≠ 0)

theorem posRoot_root {A B C : ℝ} (hA : A < 0) (hC : 0 < C) :
    A * posRoot A B C ^ 2 + B * posRoot A B C + C = 0 := by
  have hD : 0 ≤ B ^ 2 - 4 * A * C := by linarith [posRoot_disc_pos (B := B) hA hC, sq_nonneg B]
  have hs := Real.sq_sqrt hD
  have hu := posRoot_mul (B := B) (C := C) hA
  have h4 : 4 * A * (A * posRoot A B C ^ 2 + B * posRoot A B C + C) = 0 := by
    linear_combination (-(2 * A) * posRoot A B C - B + √(B ^ 2 - 4 * A * C)) * hu + hs
  rcases mul_eq_zero.mp h4 with h | h
  · exfalso
    linarith
  · exact h

/-- **The quadratic factors through its positive root.** -/
theorem posRoot_factor {A B C : ℝ} (hA : A < 0) (hC : 0 < C) (w : ℝ) :
    A * w ^ 2 + B * w + C = (w - posRoot A B C) * (A * (w + posRoot A B C) + B) := by
  linear_combination posRoot_root (B := B) hA hC

/-- The other factor is negative at every `w ≥ 0`. -/
theorem posRoot_cofactor_neg {A B C : ℝ} (hA : A < 0) (hC : 0 < C) {w : ℝ} (hw : 0 ≤ w) :
    A * (w + posRoot A B C) + B < 0 := by
  have h := posRoot_sqrt_gt (B := B) hA hC
  have hb := le_abs_self B
  have hu := posRoot_mul (B := B) (C := C) hA
  have hAw : A * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA.le hw
  nlinarith [hu, h, hb, hAw]

/-- **The positive root is the only root at `w ≥ 0`.** -/
theorem posRoot_unique {A B C : ℝ} (hA : A < 0) (hC : 0 < C) {w : ℝ} (hw : 0 ≤ w)
    (h : A * w ^ 2 + B * w + C = 0) : w = posRoot A B C := by
  rw [posRoot_factor hA hC] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · linarith
  · exact absurd h1 (posRoot_cofactor_neg hA hC hw).ne

/-- If the quadratic is nonnegative at 1, the positive root is at least 1. -/
theorem posRoot_ge_one {A B C : ℝ} (hA : A < 0) (hC : 0 < C) (h1 : 0 ≤ A * 1 ^ 2 + B * 1 + C) :
    1 ≤ posRoot A B C := by
  rw [posRoot_factor hA hC] at h1
  have hneg := posRoot_cofactor_neg (B := B) hA hC (zero_le_one : (0 : ℝ) ≤ 1)
  by_contra hcon
  push_neg at hcon
  nlinarith [mul_pos_of_neg_of_neg (by linarith : posRoot A B C - 1 < 0) hneg]

/-- With `x, y, z` in `[0, 1]`: `2(x + y + z) - 3 + 4[(1 - x)yz + (1 - y)xz + (1 - z)xy] ≤ 5`. -/
theorem bodyCorner_bound {x y z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) : 2 * (x + y + z) - 3 + 4 * ((1 - x) * (y * z) + (1 - y) * (x * z) + (1 - z) * (x * y)) ≤ 5 := by
  have b0 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)) (sub_nonneg.mpr hz1)
  have b1 := mul_nonneg (mul_nonneg hx0 (sub_nonneg.mpr hy1)) (sub_nonneg.mpr hz1)
  have b2 := mul_nonneg (mul_nonneg hy0 (sub_nonneg.mpr hx1)) (sub_nonneg.mpr hz1)
  have b3 := mul_nonneg (mul_nonneg hz0 (sub_nonneg.mpr hx1)) (sub_nonneg.mpr hy1)
  have b4 := mul_nonneg (mul_nonneg hx0 hy0) hz0
  nlinarith [b0, b1, b2, b3, b4]

/-- `C + 4 Σ a_j² ≤ 5` at every wave vector. -/
theorem bd_corner (θ : Fin 3 → ℝ) : bdC θ + 4 * (bdA0 θ ^ 2 + bdA1 θ ^ 2 + bdA2 θ ^ 2) ≤ 5 := by
  have h0 : sin (θ 0) ^ 2 = 1 - cos (θ 0) ^ 2 := Real.sin_sq (θ 0)
  have h1 : sin (θ 1) ^ 2 = 1 - cos (θ 1) ^ 2 := Real.sin_sq (θ 1)
  have h2 : sin (θ 2) ^ 2 = 1 - cos (θ 2) ^ 2 := Real.sin_sq (θ 2)
  have key := bodyCorner_bound (sq_nonneg (cos (θ 0))) (Real.cos_sq_le_one (θ 0)) (sq_nonneg (cos (θ 1)))
    (Real.cos_sq_le_one (θ 1)) (sq_nonneg (cos (θ 2))) (Real.cos_sq_le_one (θ 2))
  have e : bdC θ + 4 * (bdA0 θ ^ 2 + bdA1 θ ^ 2 + bdA2 θ ^ 2) =
      2 * (cos (θ 0) ^ 2 + cos (θ 1) ^ 2 + cos (θ 2) ^ 2) - 3 +
        4 * ((1 - cos (θ 0) ^ 2) * (cos (θ 1) ^ 2 * cos (θ 2) ^ 2) +
          (1 - cos (θ 1) ^ 2) * (cos (θ 0) ^ 2 * cos (θ 2) ^ 2) +
          (1 - cos (θ 2) ^ 2) * (cos (θ 0) ^ 2 * cos (θ 1) ^ 2)) := by
    unfold bdC bdA0 bdA1 bdA2
    rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_mul]
    linear_combination (4 * (cos (θ 1) * cos (θ 2)) ^ 2) * h0 + (4 * (cos (θ 0) * cos (θ 2)) ^ 2) * h1 +
      (4 * (cos (θ 0) * cos (θ 1)) ^ 2) * h2
  rw [e]
  exact key

theorem bdC_le (θ : Fin 3 → ℝ) : bdC θ ≤ 3 := by
  unfold bdC
  linarith [Real.cos_le_one (2 * θ 0), Real.cos_le_one (2 * θ 1), Real.cos_le_one (2 * θ 2)]

/-- The quadratic opens downward for every mass above `-3`. -/
theorem bodyA_neg {m : ℝ} (hm : -3 < m) (θ : Fin 3 → ℝ) : bodyA m (bdC θ) (bdA0 θ) (bdA1 θ) (bdA2 θ) < 0 := by
  unfold bodyA
  linarith [bd_corner θ]

theorem bodyC0_pos {m : ℝ} (hm : -6 < m) (θ : Fin 3 → ℝ) :
    0 < bodyC0 m (bdP θ) (bdC θ) (bdS0 θ) (bdS1 θ) (bdS2 θ) := by
  unfold bodyC0
  have h := bdC_le θ
  have hp : 0 < m + 9 - bdC θ := by linarith
  nlinarith [pow_pos hp 2, sq_nonneg (bdP θ), sq_nonneg (bdS0 θ), sq_nonneg (bdS1 θ), sq_nonneg (bdS2 θ)]

/-- **The body's time factor** `cosh E` at mass `m` and wave vector `θ`, weights `(1, 1/2, 1)`: the positive
root of the quadratic, in closed form. -/
def bodyTau (m : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  posRoot (bodyA m (bdC θ) (bdA0 θ) (bdA1 θ) (bdA2 θ))
    (bodyB m (bdP θ) (bdC θ) (bdA0 θ) (bdA1 θ) (bdA2 θ) (bdS0 θ) (bdS1 θ) (bdS2 θ))
    (bodyC0 m (bdP θ) (bdC θ) (bdS0 θ) (bdS1 θ) (bdS2 θ))

/-- **It solves the determinant.** -/
theorem bodyTau_root {m : ℝ} (hm : -3 < m) (θ : Fin 3 → ℝ) :
    bodyDet 1 (1 / 2) 1 m (bdP θ) (bdC θ) (bdA0 θ) (bdA1 θ) (bdA2 θ) (bdS0 θ) (bdS1 θ) (bdS2 θ) (bodyTau m θ) =
      0 := by
  rw [bodyDet_quadratic]
  exact posRoot_root (bodyA_neg hm θ) (bodyC0_pos (by linarith) θ)

/-- **It is at least one**, so it is the hyperbolic cosine of a decay rate. -/
theorem bodyTau_ge_one {m : ℝ} (hm : -3 < m) (θ : Fin 3 → ℝ) : 1 ≤ bodyTau m θ := by
  refine posRoot_ge_one (bodyA_neg hm θ) (bodyC0_pos (by linarith) θ) ?_
  rw [← bodyDet_quadratic]
  exact bodyDet_one_nonneg _ _ _ _ _ _ _ _ _ _ _ _

/-- **It is the only time factor**: a nonnegative `w` that solves the determinant is `bodyTau`. -/
theorem bodyTau_unique {m : ℝ} (hm : -3 < m) (θ : Fin 3 → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (h : bodyDet 1 (1 / 2) 1 m (bdP θ) (bdC θ) (bdA0 θ) (bdA1 θ) (bdA2 θ) (bdS0 θ) (bdS1 θ) (bdS2 θ) w = 0) :
    w = bodyTau m θ := by
  rw [bodyDet_quadratic] at h
  exact posRoot_unique (bodyA_neg hm θ) (bodyC0_pos (by linarith) θ) hw h

/-! ## 7. One frequency at every wave vector -/

/-- **The body's decaying waves.** The four-state law on the 24 bonds at the body's class weights `(1, 1/2, 1)`
and mass `m` has a nonzero pair of decaying waves at rate `E` and wave vector `θ`. -/
def BodyWave (m E : ℝ) (θ : Fin 3 → ℝ) : Prop :=
  ∃ qL qR : ℍ[ℂ], (qL ≠ 0 ∨ qR ≠ 0) ∧ Law4 m 1 (1 / 2) 1 (wave E θ qL) (wave E θ qR)

/-- **The law has exactly the rates with one time factor**: a rate `E` is a rate of the body's law at `θ`
exactly when `cosh E = bodyTau m θ`. -/
theorem bodyWave_iff {m : ℝ} (hm : -3 < m) (E : ℝ) (θ : Fin 3 → ℝ) :
    BodyWave m E θ ↔ cosh E = bodyTau m θ := by
  unfold BodyWave
  rw [law_decaying_wave_iff]
  constructor
  · intro h
    exact bodyTau_unique hm θ (le_of_lt (Real.cosh_pos E)) h
  · intro h
    rw [h]
    exact bodyTau_root hm θ

/-- **The body's frequency**: the inverse hyperbolic cosine of its time factor. -/
def bodyFreq (m : ℝ) (θ : Fin 3 → ℝ) : ℝ := Real.arcosh (bodyTau m θ)

theorem cosh_bodyFreq {m : ℝ} (hm : -3 < m) (θ : Fin 3 → ℝ) : cosh (bodyFreq m θ) = bodyTau m θ :=
  Real.cosh_arcosh (bodyTau_ge_one hm θ)

theorem bodyFreq_nonneg {m : ℝ} (hm : -3 < m) (θ : Fin 3 → ℝ) : 0 ≤ bodyFreq m θ :=
  Real.arcosh_nonneg (bodyTau_ge_one hm θ)

/-- **The reading: the decay rate is the frequency in time.** A frequency of the body at the wave vector `θ`
is a nonnegative decay rate of a nonzero pair of decaying waves of its law. (The rates come in pairs `E, -E`;
the frequency is the nonnegative one.) -/
def IsFrequency (m : ℝ) (θ : Fin 3 → ℝ) (ω : ℝ) : Prop := 0 ≤ ω ∧ BodyWave m ω θ

/-- The body's frequencies at `θ` are exactly the one number `bodyFreq m θ`. -/
theorem isFrequency_iff {m : ℝ} (hm : -3 < m) (θ : Fin 3 → ℝ) (ω : ℝ) :
    IsFrequency m θ ω ↔ ω = bodyFreq m θ := by
  unfold IsFrequency
  rw [bodyWave_iff hm]
  constructor
  · rintro ⟨h0, h⟩
    rw [bodyFreq, ← h, Real.arcosh_cosh h0]
  · intro h
    rw [h]
    exact ⟨bodyFreq_nonneg hm θ, cosh_bodyFreq hm θ⟩

/-- **ONE FREQUENCY AT EVERY WAVE VECTOR.** For every mass above `-3` and every wave vector the body has
exactly one frequency. -/
theorem exists_unique_frequency {m : ℝ} (hm : -3 < m) (θ : Fin 3 → ℝ) : ∃! ω : ℝ, IsFrequency m θ ω :=
  ⟨bodyFreq m θ, (isFrequency_iff hm θ _).2 rfl, fun ω h => (isFrequency_iff hm θ ω).1 h⟩

/-- Every rate of the body's law at `θ`, of either sign, is the frequency up to sign. -/
theorem bodyWave_iff_abs {m : ℝ} (hm : -3 < m) (E : ℝ) (θ : Fin 3 → ℝ) :
    BodyWave m E θ ↔ |E| = bodyFreq m θ := by
  rw [← isFrequency_iff hm θ |E|, IsFrequency, bodyWave_iff hm, bodyWave_iff hm, Real.cosh_abs]
  exact ⟨fun h => ⟨abs_nonneg E, h⟩, fun h => h.2⟩

/-! ## 8. The frequency at rest -/

/-- **The rest equation**: with `e = cosh E₀ - 1`, `(4m + 20) e² + (16m + 72) e = m²`. -/
theorem rest_equation {m : ℝ} (hm : -3 < m) :
    (4 * m + 20) * (bodyTau m (fun _ => 0) - 1) ^ 2 + (16 * m + 72) * (bodyTau m (fun _ => 0) - 1) = m ^ 2 := by
  have h := bodyTau_root hm (fun _ => 0)
  have eP : bdP (fun _ => 0) = 1 := by
    unfold bdP
    norm_num
  have eC : bdC (fun _ => 0) = 3 := by
    unfold bdC
    norm_num
  have eA0 : bdA0 (fun _ => 0) = 0 := by
    unfold bdA0
    norm_num
  have eA1 : bdA1 (fun _ => 0) = 0 := by
    unfold bdA1
    norm_num
  have eA2 : bdA2 (fun _ => 0) = 0 := by
    unfold bdA2
    norm_num
  have eS0 : bdS0 (fun _ => 0) = 0 := by
    unfold bdS0
    norm_num
  have eS1 : bdS1 (fun _ => 0) = 0 := by
    unfold bdS1
    norm_num
  have eS2 : bdS2 (fun _ => 0) = 0 := by
    unfold bdS2
    norm_num
  rw [eP, eC, eA0, eA1, eA2, eS0, eS1, eS2] at h
  unfold bodyDet at h
  linear_combination -h

/-- **The rest frequency's window** for `m ≥ 0`:
`m²/(72 + 16m + (4m + 20) m²/72) ≤ cosh E₀ - 1 ≤ m²/(72 + 16m)`. -/
theorem rest_window {m : ℝ} (hm : 0 ≤ m) :
    m ^ 2 / (72 + 16 * m + (4 * m + 20) * m ^ 2 / 72) ≤ bodyTau m (fun _ => 0) - 1 ∧
      bodyTau m (fun _ => 0) - 1 ≤ m ^ 2 / (72 + 16 * m) := by
  have hm3 : -3 < m := by linarith
  have he := rest_equation hm3
  have h1 := bodyTau_ge_one hm3 (fun _ => 0)
  have he0 : 0 ≤ bodyTau m (fun _ => 0) - 1 := by linarith
  have h20 : (0 : ℝ) ≤ 4 * m + 20 := by linarith
  have hup : bodyTau m (fun _ => 0) - 1 ≤ m ^ 2 / (72 + 16 * m) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 72 + 16 * m)]
    nlinarith [mul_nonneg h20 (sq_nonneg (bodyTau m (fun _ => 0) - 1))]
  refine ⟨?_, hup⟩
  have h72 : bodyTau m (fun _ => 0) - 1 ≤ m ^ 2 / 72 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_nonneg h20 (sq_nonneg (bodyTau m (fun _ => 0) - 1)),
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hm) he0]
  have hd : (0 : ℝ) < 72 + 16 * m + (4 * m + 20) * m ^ 2 / 72 := by
    have := mul_nonneg h20 (sq_nonneg m)
    linarith
  rw [div_le_iff₀ hd]
  have hprod : (4 * m + 20) * (bodyTau m (fun _ => 0) - 1) ^ 2 ≤
      (4 * m + 20) * (m ^ 2 / 72) * (bodyTau m (fun _ => 0) - 1) := by
    have := mul_le_mul_of_nonneg_left h72 (mul_nonneg h20 he0)
    nlinarith [this]
  nlinarith [hprod, he]

/-- At zero mass the body rests at `cosh E₀ = 1`. -/
theorem bodyTau_massless_rest : bodyTau 0 (fun _ => 0) = 1 := by
  have h2 := (rest_window (le_refl (0 : ℝ))).2
  have e : (0 : ℝ) ^ 2 / (72 + 16 * 0) = 0 := by norm_num
  rw [e] at h2
  have h1 := bodyTau_ge_one (by norm_num : (-3 : ℝ) < 0) (fun _ => 0)
  linarith

/-- **The rest frequency at small mass**: `(cosh E₀ - 1)/m² → 1/72` as `m → 0⁺`. -/
theorem rest_small_mass :
    Tendsto (fun m : ℝ => (bodyTau m (fun _ => 0) - 1) / m ^ 2) (𝓝[>] 0) (𝓝 (1 / 72)) := by
  have hlin : Tendsto (fun m : ℝ => 72 + 16 * m) (𝓝[>] 0) (𝓝 72) := by
    have hc : Continuous fun m : ℝ => 72 + 16 * m := by fun_prop
    exact (hc.tendsto' 0 72 (by norm_num)).mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun m : ℝ => 72 + 16 * m + (4 * m + 20) * m ^ 2 / 72) (𝓝[>] 0) (𝓝 72) := by
    have hc : Continuous fun m : ℝ => 72 + 16 * m + (4 * m + 20) * m ^ 2 / 72 := by fun_prop
    exact (hc.tendsto' 0 72 (by norm_num)).mono_left nhdsWithin_le_nhds
  have hup : Tendsto (fun m : ℝ => 1 / (72 + 16 * m)) (𝓝[>] 0) (𝓝 (1 / 72)) :=
    tendsto_const_nhds.div hlin (by norm_num)
  have hlo : Tendsto (fun m : ℝ => 1 / (72 + 16 * m + (4 * m + 20) * m ^ 2 / 72)) (𝓝[>] 0) (𝓝 (1 / 72)) :=
    tendsto_const_nhds.div hq (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with m hm
    have hm0 : (0 : ℝ) < m := hm
    have hw := (rest_window hm0.le).1
    have hm2 : (0 : ℝ) < m ^ 2 := by positivity
    rw [le_div_iff₀ hm2]
    calc 1 / (72 + 16 * m + (4 * m + 20) * m ^ 2 / 72) * m ^ 2 =
          m ^ 2 / (72 + 16 * m + (4 * m + 20) * m ^ 2 / 72) := by ring
      _ ≤ bodyTau m (fun _ => 0) - 1 := hw
  · filter_upwards [self_mem_nhdsWithin] with m hm
    have hm0 : (0 : ℝ) < m := hm
    have hw := (rest_window hm0.le).2
    have hm2 : (0 : ℝ) < m ^ 2 := by positivity
    rw [div_le_iff₀ hm2]
    calc bodyTau m (fun _ => 0) - 1 ≤ m ^ 2 / (72 + 16 * m) := hw
      _ = 1 / (72 + 16 * m) * m ^ 2 := by ring

/-! ## 9. A fourth-order calculus along a ray -/

/-- The ray `κ n` through the direction `n`: the wave vector at wave number `κ` along `n`. -/
def ray (κ : ℝ) (n : Fin 3 → ℝ) : Fin 3 → ℝ := fun j => κ * n j

/-- `S2 = Σ n_j²`: the squared length of the direction. -/
def dirS2 (n : Fin 3 → ℝ) : ℝ := n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2

/-- `S4 = Σ n_j⁴`: the quantity that tells directions of one length apart. -/
def dirS4 (n : Fin 3 → ℝ) : ℝ := n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4

/-- `f(κ) = a + b κ² + c κ⁴ + o(κ⁴)` as `κ → 0`: the expansion of `f` at long waves through fourth order. -/
def Exp4 (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  Tendsto (fun κ : ℝ => (f κ - a - b * κ ^ 2) / κ ^ 4) (𝓝[≠] 0) (𝓝 c)

/-- Change the stated limit of a convergence to an equal value. -/
theorem tendsto_val {f : ℝ → ℝ} {l : Filter ℝ} {a b : ℝ} (h : Tendsto f l (𝓝 a)) (e : a = b) :
    Tendsto f l (𝓝 b) := by
  subst e
  exact h

theorem exp4_vals {f : ℝ → ℝ} {a b c a' b' c' : ℝ} (h : Exp4 f a b c) (ha : a = a') (hb : b = b') (hc : c = c') :
    Exp4 f a' b' c' := by
  subst ha hb hc
  exact h

theorem exp4_of_eq {f g : ℝ → ℝ} {a b c : ℝ} (h : Exp4 f a b c) (hfg : ∀ κ, f κ = g κ) : Exp4 g a b c := by
  have e : g = f := funext fun κ => (hfg κ).symm
  rw [e]
  exact h

/-- Two functions that agree at all long enough waves have the same expansion. -/
theorem exp4_congr {f g : ℝ → ℝ} {a b c : ℝ} (h : Exp4 f a b c) (hfg : ∀ᶠ κ in 𝓝[≠] (0 : ℝ), f κ = g κ) :
    Exp4 g a b c := by
  unfold Exp4 at h ⊢
  refine h.congr' ?_
  filter_upwards [hfg] with κ hκ
  rw [hκ]

theorem jetK2_tendsto : Tendsto (fun κ : ℝ => κ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have hc : Continuous (fun κ : ℝ => κ ^ 2) := by fun_prop
  exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds

theorem jetK4_tendsto : Tendsto (fun κ : ℝ => κ ^ 4) (𝓝[≠] 0) (𝓝 0) := by
  have hc : Continuous (fun κ : ℝ => κ ^ 4) := by fun_prop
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

theorem exp4_const (a : ℝ) : Exp4 (fun _ => a) a 0 0 := by
  unfold Exp4
  have e : (fun κ : ℝ => (a - a - 0 * κ ^ 2) / κ ^ 4) = fun _ => (0 : ℝ) := by
    funext κ
    rw [sub_self, zero_mul, sub_zero, zero_div]
  rw [e]
  exact tendsto_const_nhds

theorem exp4_add {f g : ℝ → ℝ} {a b c a' b' c' : ℝ} (hf : Exp4 f a b c) (hg : Exp4 g a' b' c') :
    Exp4 (fun κ => f κ + g κ) (a + a') (b + b') (c + c') := by
  unfold Exp4 at hf hg ⊢
  refine (hf.add hg).congr fun κ => ?_
  show (f κ - a - b * κ ^ 2) / κ ^ 4 + (g κ - a' - b' * κ ^ 2) / κ ^ 4 =
    (f κ + g κ - (a + a') - (b + b') * κ ^ 2) / κ ^ 4
  ring

theorem exp4_sub {f g : ℝ → ℝ} {a b c a' b' c' : ℝ} (hf : Exp4 f a b c) (hg : Exp4 g a' b' c') :
    Exp4 (fun κ => f κ - g κ) (a - a') (b - b') (c - c') := by
  unfold Exp4 at hf hg ⊢
  refine (hf.sub hg).congr fun κ => ?_
  show (f κ - a - b * κ ^ 2) / κ ^ 4 - (g κ - a' - b' * κ ^ 2) / κ ^ 4 =
    (f κ - g κ - (a - a') - (b - b') * κ ^ 2) / κ ^ 4
  ring

theorem exp4_const_mul {f : ℝ → ℝ} {a b c : ℝ} (k : ℝ) (hf : Exp4 f a b c) :
    Exp4 (fun κ => k * f κ) (k * a) (k * b) (k * c) := by
  unfold Exp4 at hf ⊢
  refine (hf.const_mul k).congr fun κ => ?_
  show k * ((f κ - a - b * κ ^ 2) / κ ^ 4) = (k * f κ - k * a - k * b * κ ^ 2) / κ ^ 4
  ring

theorem exp4_mul {f g : ℝ → ℝ} {a b c a' b' c' : ℝ} (hf : Exp4 f a b c) (hg : Exp4 g a' b' c') :
    Exp4 (fun κ => f κ * g κ) (a * a') (a * b' + a' * b) (a * c' + a' * c + b * b') := by
  unfold Exp4 at hf hg ⊢
  have hbb : Tendsto (fun _ : ℝ => b * b') (𝓝[≠] 0) (𝓝 (b * b')) := tendsto_const_nhds
  have h1 := ((hg.const_mul a).add (hf.const_mul a')).add hbb
  have h2 := jetK2_tendsto.mul ((hg.const_mul b).add (hf.const_mul b'))
  have h3 := jetK4_tendsto.mul (hf.mul hg)
  have hsum := (h1.add h2).add h3
  have hv : a * c' + a' * c + b * b' + 0 * (b * c' + b' * c) + 0 * (c * c') = a * c' + a' * c + b * b' := by ring
  rw [hv] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hκ0 : κ ≠ 0 := hκ
  have h4 : κ ^ 4 ≠ 0 := pow_ne_zero 4 hκ0
  have hF := div_mul_cancel₀ (f κ - a - b * κ ^ 2) h4
  have hG := div_mul_cancel₀ (g κ - a' - b' * κ ^ 2) h4
  show a * ((g κ - a' - b' * κ ^ 2) / κ ^ 4) + a' * ((f κ - a - b * κ ^ 2) / κ ^ 4) + b * b' +
      κ ^ 2 * (b * ((g κ - a' - b' * κ ^ 2) / κ ^ 4) + b' * ((f κ - a - b * κ ^ 2) / κ ^ 4)) +
      κ ^ 4 * ((f κ - a - b * κ ^ 2) / κ ^ 4 * ((g κ - a' - b' * κ ^ 2) / κ ^ 4)) =
    (f κ * g κ - a * a' - (a * b' + a' * b) * κ ^ 2) / κ ^ 4
  rw [eq_div_iff h4]
  linear_combination (a' + b' * κ ^ 2 + (g κ - a' - b' * κ ^ 2) / κ ^ 4 * κ ^ 4) * hF + f κ * hG

/-! ## 10. The cosine through fourth order -/

theorem exp_I_sum6 (t : ℝ) :
    ∑ k ∈ Finset.range 6, ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) =
      ((1 - t ^ 2 / 2 + t ^ 4 / 24 : ℝ) : ℂ) + ((t - t ^ 3 / 6 + t ^ 5 / 120 : ℝ) : ℂ) * Complex.I := by
  have i2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, i2]; ring
  have i4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have i5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, i4, one_mul]
  have f0 : Nat.factorial 0 = 1 := rfl
  have f1 : Nat.factorial 1 = 1 := rfl
  have f2 : Nat.factorial 2 = 2 := rfl
  have f3 : Nat.factorial 3 = 6 := rfl
  have f4 : Nat.factorial 4 = 24 := rfl
  have f5 : Nat.factorial 5 = 120 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, f0, f1, f2, f3, f4, f5]
  rw [i2, i3, i4, i5]
  push_cast
  ring

/-- The cosine against its Taylor polynomial through `x⁴`, within `7 |x|⁶ / 4320` for `|x| ≤ 1`. -/
theorem cos_taylor4 {x : ℝ} (hx : |x| ≤ 1) :
    |cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ |x| ^ 6 * (7 / 4320) := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hx' : ‖(x : ℂ) * Complex.I‖ ≤ 1 := by
    rw [hn]
    exact hx
  have hb := Complex.exp_bound hx' (n := 6) (by norm_num)
  rw [exp_I_sum6, hn] at hb
  have f6 : Nat.factorial 6 = 720 := rfl
  have hc : |x| ^ 6 * (((Nat.succ 6 : ℕ) : ℝ) * (((Nat.factorial 6 : ℕ) : ℝ) * ((6 : ℕ) : ℝ))⁻¹) =
      |x| ^ 6 * (7 / 4320) := by
    rw [f6]
    norm_num
  rw [hc] at hb
  have hre : (Complex.exp ((x : ℂ) * Complex.I) - (((1 - x ^ 2 / 2 + x ^ 4 / 24 : ℝ) : ℂ) +
      ((x - x ^ 3 / 6 + x ^ 5 / 120 : ℝ) : ℂ) * Complex.I)).re = cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24) := by
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.I_re, mul_zero, add_zero]
  rw [← hre]
  exact (Complex.abs_re_le_norm _).trans hb

theorem cos4_core {κ c : ℝ} (hκ0 : κ ≠ 0) (hy : |κ * c| ≤ 1) :
    |(cos (κ * c) - 1 - -(c ^ 2 / 2) * κ ^ 2) / κ ^ 4 - c ^ 4 / 24| ≤ 7 / 4320 * c ^ 6 * κ ^ 2 := by
  have hr := cos_taylor4 hy
  have h4ne : κ ^ 4 ≠ 0 := pow_ne_zero 4 hκ0
  have h4 : 0 < κ ^ 4 := lt_of_le_of_ne (by positivity) (Ne.symm h4ne)
  have hX := div_mul_cancel₀ (cos (κ * c) - 1 - -(c ^ 2 / 2) * κ ^ 2) h4ne
  have key : ((cos (κ * c) - 1 - -(c ^ 2 / 2) * κ ^ 2) / κ ^ 4 - c ^ 4 / 24) * κ ^ 4 =
      cos (κ * c) - (1 - (κ * c) ^ 2 / 2 + (κ * c) ^ 4 / 24) := by
    linear_combination hX
  have e6 : |κ * c| ^ 6 = c ^ 6 * κ ^ 6 := by
    have e : |κ * c| ^ 6 = (|κ * c| ^ 2) ^ 3 := by ring
    rw [e, sq_abs]
    ring
  rw [e6] at hr
  have hmul : |(cos (κ * c) - 1 - -(c ^ 2 / 2) * κ ^ 2) / κ ^ 4 - c ^ 4 / 24| * κ ^ 4 =
      |((cos (κ * c) - 1 - -(c ^ 2 / 2) * κ ^ 2) / κ ^ 4 - c ^ 4 / 24) * κ ^ 4| := by
    rw [abs_mul, abs_of_pos h4]
  have habs : |(cos (κ * c) - 1 - -(c ^ 2 / 2) * κ ^ 2) / κ ^ 4 - c ^ 4 / 24| * κ ^ 4 ≤
      7 / 4320 * c ^ 6 * κ ^ 2 * κ ^ 4 := by
    rw [hmul, key]
    have e : 7 / 4320 * c ^ 6 * κ ^ 2 * κ ^ 4 = c ^ 6 * κ ^ 6 * (7 / 4320) := by ring
    rw [e]
    exact hr
  exact le_of_mul_le_mul_right habs h4

/-- **`cos(κ c) = 1 - c² κ²/2 + c⁴ κ⁴/24 + o(κ⁴)`.** -/
theorem exp4_cos (c : ℝ) : Exp4 (fun κ => cos (κ * c)) 1 (-(c ^ 2 / 2)) (c ^ 4 / 24) := by
  unfold Exp4
  have hcont : Tendsto (fun κ : ℝ => κ * c) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun κ : ℝ => κ * c) := by fun_prop
    exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hlt : ∀ᶠ κ in 𝓝[≠] (0 : ℝ), κ * c < 1 := hcont.eventually (gt_mem_nhds (by norm_num))
  have hgt : ∀ᶠ κ in 𝓝[≠] (0 : ℝ), -1 < κ * c := hcont.eventually (lt_mem_nhds (by norm_num))
  have hz : Tendsto (fun κ : ℝ => 7 / 4320 * c ^ 6 * κ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h := jetK2_tendsto.const_mul (7 / 4320 * c ^ 6)
    rw [mul_zero] at h
    exact h
  have h0 : Tendsto (fun κ : ℝ => (cos (κ * c) - 1 - -(c ^ 2 / 2) * κ ^ 2) / κ ^ 4 - c ^ 4 / 24)
      (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hlt, hgt, self_mem_nhdsWithin] with κ h1 h2 hκ
    have hκ0 : κ ≠ 0 := hκ
    rw [Real.norm_eq_abs]
    exact cos4_core hκ0 (abs_le.2 ⟨by linarith, by linarith⟩)
  have h := h0.add_const (c ^ 4 / 24)
  rw [zero_add] at h
  refine h.congr fun κ => ?_
  show (cos (κ * c) - 1 - -(c ^ 2 / 2) * κ ^ 2) / κ ^ 4 - c ^ 4 / 24 + c ^ 4 / 24 =
    (cos (κ * c) - 1 - -(c ^ 2 / 2) * κ ^ 2) / κ ^ 4
  ring

/-- A symmetric polynomial of three functions that vanish at second order. -/
theorem exp4_sym3 {y0 y1 y2 : ℝ → ℝ} {b0 b1 b2 c0 c1 c2 : ℝ} (h0 : Exp4 y0 0 b0 c0) (h1 : Exp4 y1 0 b1 c1)
    (h2 : Exp4 y2 0 b2 c2) (p q r s : ℝ) :
    Exp4 (fun κ => p + q * (y0 κ + y1 κ + y2 κ) + r * (y0 κ * y1 κ + y0 κ * y2 κ + y1 κ * y2 κ) +
        s * (y0 κ * y1 κ * y2 κ))
      p (q * (b0 + b1 + b2)) (q * (c0 + c1 + c2) + r * (b0 * b1 + b0 * b2 + b1 * b2)) := by
  have e1 := exp4_add (exp4_add h0 h1) h2
  have p01 := exp4_mul h0 h1
  have p02 := exp4_mul h0 h2
  have p12 := exp4_mul h1 h2
  have e2 := exp4_add (exp4_add p01 p02) p12
  have e3 := exp4_mul p01 h2
  have hsum := exp4_add (exp4_add (exp4_add (exp4_const p) (exp4_const_mul q e1)) (exp4_const_mul r e2))
    (exp4_const_mul s e3)
  refine exp4_vals hsum ?_ ?_ ?_ <;> ring

/-- `1 - cos²(κc)`. -/
def cosSqDef (c κ : ℝ) : ℝ := 1 - cos (κ * c) ^ 2

theorem exp4_cosSqDef (c : ℝ) : Exp4 (cosSqDef c) 0 (c ^ 2) (-(c ^ 4 / 3)) := by
  have h := exp4_sub (exp4_const 1) (exp4_mul (exp4_cos c) (exp4_cos c))
  refine exp4_vals (exp4_of_eq h fun κ => ?_) ?_ ?_ ?_
  · show 1 - cos (κ * c) * cos (κ * c) = 1 - cos (κ * c) ^ 2
    ring
  · ring
  · ring
  · ring

/-! ## 11. The quadratic's coefficients along a ray -/

/-- **`B = -8(m + 4) cos θ₀ cos θ₁ cos θ₂` exactly.** -/
theorem bodyB_eq (m : ℝ) (θ : Fin 3 → ℝ) :
    bodyB m (bdP θ) (bdC θ) (bdA0 θ) (bdA1 θ) (bdA2 θ) (bdS0 θ) (bdS1 θ) (bdS2 θ) = -8 * (m + 4) * bdP θ := by
  have h0 := Real.sin_sq (θ 0)
  have h1 := Real.sin_sq (θ 1)
  have h2 := Real.sin_sq (θ 2)
  unfold bodyB bdP bdC bdA0 bdA1 bdA2 bdS0 bdS1 bdS2
  rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul]
  linear_combination (16 * (cos (θ 0) * cos (θ 1) * cos (θ 2))) * h0 +
    (16 * (cos (θ 0) * cos (θ 1) * cos (θ 2))) * h1 + (16 * (cos (θ 0) * cos (θ 1) * cos (θ 2))) * h2

/-- The coefficient of `w²` along the ray `θ = κ n`. -/
def rayA (m : ℝ) (n : Fin 3 → ℝ) (κ : ℝ) : ℝ :=
  bodyA m (bdC (ray κ n)) (bdA0 (ray κ n)) (bdA1 (ray κ n)) (bdA2 (ray κ n))

/-- The coefficient of `w` along the ray `θ = κ n`. -/
def rayB (m : ℝ) (n : Fin 3 → ℝ) (κ : ℝ) : ℝ :=
  bodyB m (bdP (ray κ n)) (bdC (ray κ n)) (bdA0 (ray κ n)) (bdA1 (ray κ n)) (bdA2 (ray κ n)) (bdS0 (ray κ n))
    (bdS1 (ray κ n)) (bdS2 (ray κ n))

/-- The constant coefficient along the ray `θ = κ n`. -/
def rayC (m : ℝ) (n : Fin 3 → ℝ) (κ : ℝ) : ℝ :=
  bodyC0 m (bdP (ray κ n)) (bdC (ray κ n)) (bdS0 (ray κ n)) (bdS1 (ray κ n)) (bdS2 (ray κ n))

theorem rayA_form (m : ℝ) (n : Fin 3 → ℝ) (κ : ℝ) :
    rayA m n κ = -4 * (m + 5) + 8 * (cosSqDef (n 0) κ + cosSqDef (n 1) κ + cosSqDef (n 2) κ) +
      (-32) * (cosSqDef (n 0) κ * cosSqDef (n 1) κ + cosSqDef (n 0) κ * cosSqDef (n 2) κ +
        cosSqDef (n 1) κ * cosSqDef (n 2) κ) +
      48 * (cosSqDef (n 0) κ * cosSqDef (n 1) κ * cosSqDef (n 2) κ) := by
  have h0 := Real.sin_sq (κ * n 0)
  have h1 := Real.sin_sq (κ * n 1)
  have h2 := Real.sin_sq (κ * n 2)
  show 4 * ((cos (2 * (κ * n 0)) + cos (2 * (κ * n 1)) + cos (2 * (κ * n 2))) +
      4 * ((sin (κ * n 0) * (cos (κ * n 1) * cos (κ * n 2))) ^ 2 +
        (sin (κ * n 1) * (cos (κ * n 0) * cos (κ * n 2))) ^ 2 +
        (sin (κ * n 2) * (cos (κ * n 0) * cos (κ * n 1))) ^ 2) - m - 8) = _
  unfold cosSqDef
  rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_mul]
  linear_combination (16 * (cos (κ * n 1) * cos (κ * n 2)) ^ 2) * h0 +
    (16 * (cos (κ * n 0) * cos (κ * n 2)) ^ 2) * h1 + (16 * (cos (κ * n 0) * cos (κ * n 1)) ^ 2) * h2

theorem rayC_form (m : ℝ) (n : Fin 3 → ℝ) (κ : ℝ) :
    rayC m n κ = (m ^ 2 + 12 * m + 52) + 4 * (m + 3) * (cosSqDef (n 0) κ + cosSqDef (n 1) κ + cosSqDef (n 2) κ) +
      24 * (cosSqDef (n 0) κ * cosSqDef (n 1) κ + cosSqDef (n 0) κ * cosSqDef (n 2) κ +
        cosSqDef (n 1) κ * cosSqDef (n 2) κ) +
      (-16) * (cosSqDef (n 0) κ * cosSqDef (n 1) κ * cosSqDef (n 2) κ) := by
  have h0 := Real.sin_sq (κ * n 0)
  have h1 := Real.sin_sq (κ * n 1)
  have h2 := Real.sin_sq (κ * n 2)
  show (m + 9 - (cos (2 * (κ * n 0)) + cos (2 * (κ * n 1)) + cos (2 * (κ * n 2)))) ^ 2 +
      16 * (cos (κ * n 0) * cos (κ * n 1) * cos (κ * n 2)) ^ 2 +
      (sin (2 * (κ * n 0)) ^ 2 + sin (2 * (κ * n 1)) ^ 2 + sin (2 * (κ * n 2)) ^ 2) = _
  unfold cosSqDef
  rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul]
  linear_combination (4 * cos (κ * n 0) ^ 2) * h0 + (4 * cos (κ * n 1) ^ 2) * h1 + (4 * cos (κ * n 2) ^ 2) * h2

theorem exp4_rayA (m : ℝ) (n : Fin 3 → ℝ) :
    Exp4 (rayA m n) (-4 * (m + 5)) (8 * dirS2 n) (-16 * dirS2 n ^ 2 + 40 / 3 * dirS4 n) := by
  have h := exp4_sym3 (exp4_cosSqDef (n 0)) (exp4_cosSqDef (n 1)) (exp4_cosSqDef (n 2)) (-4 * (m + 5)) 8 (-32) 48
  refine exp4_vals (exp4_of_eq h fun κ => (rayA_form m n κ).symm) rfl ?_ ?_
  · unfold dirS2
    ring
  · unfold dirS2 dirS4
    ring

theorem exp4_rayC (m : ℝ) (n : Fin 3 → ℝ) :
    Exp4 (rayC m n) (m ^ 2 + 12 * m + 52) (4 * (m + 3) * dirS2 n)
      (12 * dirS2 n ^ 2 - 4 * (m + 12) / 3 * dirS4 n) := by
  have h := exp4_sym3 (exp4_cosSqDef (n 0)) (exp4_cosSqDef (n 1)) (exp4_cosSqDef (n 2)) (m ^ 2 + 12 * m + 52)
    (4 * (m + 3)) 24 (-16)
  refine exp4_vals (exp4_of_eq h fun κ => (rayC_form m n κ).symm) rfl ?_ ?_
  · unfold dirS2
    ring
  · unfold dirS2 dirS4
    ring

theorem exp4_rayB (m : ℝ) (n : Fin 3 → ℝ) :
    Exp4 (rayB m n) (-8 * (m + 4)) (4 * (m + 4) * dirS2 n)
      (-(m + 4) * dirS2 n ^ 2 + 2 * (m + 4) / 3 * dirS4 n) := by
  have hP := exp4_mul (exp4_mul (exp4_cos (n 0)) (exp4_cos (n 1))) (exp4_cos (n 2))
  have h := exp4_const_mul (-8 * (m + 4)) hP
  refine exp4_vals (exp4_of_eq h fun κ => ?_) ?_ ?_ ?_
  · show -8 * (m + 4) * (cos (κ * n 0) * cos (κ * n 1) * cos (κ * n 2)) = rayB m n κ
    exact (bodyB_eq m (ray κ n)).symm
  · ring
  · unfold dirS2
    ring
  · unfold dirS2 dirS4
    ring

theorem rayA_neg {m : ℝ} (hm : -3 < m) (n : Fin 3 → ℝ) (κ : ℝ) : rayA m n κ < 0 := bodyA_neg hm (ray κ n)

theorem rayC_pos {m : ℝ} (hm : -3 < m) (n : Fin 3 → ℝ) (κ : ℝ) : 0 < rayC m n κ :=
  bodyC0_pos (by linarith) (ray κ n)

theorem rayA_le (m : ℝ) (n : Fin 3 → ℝ) (κ : ℝ) : rayA m n κ ≤ -4 * (m + 3) := by
  have h := bd_corner (ray κ n)
  show 4 * (bdC (ray κ n) + 4 * (bdA0 (ray κ n) ^ 2 + bdA1 (ray κ n) ^ 2 + bdA2 (ray κ n) ^ 2) - m - 8) ≤
    -4 * (m + 3)
  linarith

/-! ## 12. The time factor along the ray, through fourth order -/

/-- **The body's time factor at rest**: the hyperbolic cosine of its frequency at wave vector zero. -/
def restTau (m : ℝ) : ℝ := bodyTau m (fun _ => 0)

theorem restTau_ge_one {m : ℝ} (hm : -3 < m) : 1 ≤ restTau m := bodyTau_ge_one hm _

theorem rest_quadratic {m : ℝ} (hm : -3 < m) :
    -4 * (m + 5) * restTau m ^ 2 + -8 * (m + 4) * restTau m + (m ^ 2 + 12 * m + 52) = 0 := by
  have h := rest_equation hm
  unfold restTau
  linear_combination -h

/-- The quadratic at `κ` along the ray, evaluated at the rest factor. -/
def jetR (m : ℝ) (n : Fin 3 → ℝ) (κ : ℝ) : ℝ :=
  restTau m ^ 2 * rayA m n κ + restTau m * rayB m n κ + rayC m n κ

/-- The cofactor at rest: `-8 (m+5) w₀ - 8 (m+4)`. -/
def jetD0 (m w0 : ℝ) : ℝ := -4 * (m + 5) * (w0 + w0) + -8 * (m + 4)

/-- The second-order coefficient of the quadratic at the rest factor along a ray. -/
def jetR2 (m w0 s2 : ℝ) : ℝ := w0 ^ 2 * (8 * s2) + w0 * (4 * (m + 4) * s2) + 4 * (m + 3) * s2

/-- The fourth-order coefficient of the quadratic at the rest factor along a ray. -/
def jetR4 (m w0 s2 s4 : ℝ) : ℝ :=
  w0 ^ 2 * (-16 * s2 ^ 2 + 40 / 3 * s4) + w0 * (-(m + 4) * s2 ^ 2 + 2 * (m + 4) / 3 * s4) +
    (12 * s2 ^ 2 - 4 * (m + 12) / 3 * s4)

/-- **The second-order coefficient of `cosh E`**, as a function of the mass, the rest factor and `S2` only. -/
def jetW2 (m w0 s2 : ℝ) : ℝ := -(jetR2 m w0 s2 / jetD0 m w0)

/-- The second-order coefficient of the cofactor along a ray. -/
def jetD2 (m w0 s2 : ℝ) : ℝ := 8 * s2 * (w0 + w0) + -4 * (m + 5) * jetW2 m w0 s2 + 4 * (m + 4) * s2

/-- **The fourth-order coefficient of `cosh E`**, as a function of the mass, the rest factor, `S2` and `S4`. -/
def jetW4 (m w0 s2 s4 : ℝ) : ℝ := -(jetR4 m w0 s2 s4 + jetW2 m w0 s2 * jetD2 m w0 s2) / jetD0 m w0

/-- **The direction term's coefficient**: the factor of `S4` in the fourth-order coefficient. -/
def jetDir (m w0 : ℝ) : ℝ := -(40 / 3 * w0 ^ 2 + 2 * (m + 4) / 3 * w0 - 4 * (m + 12) / 3) / jetD0 m w0

theorem exp4_jetR {m : ℝ} (hm : -3 < m) (n : Fin 3 → ℝ) :
    Exp4 (jetR m n) 0 (jetR2 m (restTau m) (dirS2 n)) (jetR4 m (restTau m) (dirS2 n) (dirS4 n)) := by
  have h := exp4_add (exp4_add (exp4_const_mul (restTau m ^ 2) (exp4_rayA m n))
    (exp4_const_mul (restTau m) (exp4_rayB m n))) (exp4_rayC m n)
  refine exp4_vals (exp4_of_eq h fun κ => rfl) ?_ ?_ ?_
  · linear_combination rest_quadratic hm
  · unfold jetR2
    ring
  · unfold jetR4
    ring

/-- **The quadratic at `κ`, evaluated at the rest factor, factors through the root at `κ`.** -/
theorem jet_factor {m : ℝ} (hm : -3 < m) (n : Fin 3 → ℝ) (κ : ℝ) :
    jetR m n κ = (restTau m - bodyTau m (ray κ n)) *
      (rayA m n κ * (restTau m + bodyTau m (ray κ n)) + rayB m n κ) := by
  have h := posRoot_factor (B := rayB m n κ) (rayA_neg hm n κ) (rayC_pos hm n κ) (restTau m)
  have e : bodyTau m (ray κ n) = posRoot (rayA m n κ) (rayB m n κ) (rayC m n κ) := rfl
  rw [e]
  unfold jetR
  linear_combination h

/-- The other factor is below `-4(m + 3)` at every `κ`. -/
theorem jetD_lt {m : ℝ} (hm : -3 < m) (n : Fin 3 → ℝ) (κ : ℝ) :
    rayA m n κ * (restTau m + bodyTau m (ray κ n)) + rayB m n κ < -4 * (m + 3) := by
  have hc := posRoot_cofactor_neg (B := rayB m n κ) (rayA_neg hm n κ) (rayC_pos hm n κ) (le_refl (0 : ℝ))
  have e : bodyTau m (ray κ n) = posRoot (rayA m n κ) (rayB m n κ) (rayC m n κ) := rfl
  rw [← e] at hc
  have hA := rayA_le m n κ
  have h1 := restTau_ge_one hm
  have hA0 := rayA_neg hm n κ
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -(rayA m n κ)) (by linarith : (0 : ℝ) ≤ restTau m - 1)]

theorem jetD0_neg {m : ℝ} (hm : -3 < m) : jetD0 m (restTau m) < 0 := by
  have h1 := restTau_ge_one hm
  unfold jetD0
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m + 5) (by linarith : (0 : ℝ) ≤ restTau m - 1)]

/-- **The time factor is continuous at long waves.** -/
theorem body_tau_tendsto {m : ℝ} (hm : -3 < m) (n : Fin 3 → ℝ) :
    Tendsto (fun κ => bodyTau m (ray κ n)) (𝓝[≠] 0) (𝓝 (restTau m)) := by
  have hR := exp4_tendsto (exp4_jetR hm n)
  have hδ : (0 : ℝ) < 4 * (m + 3) := by linarith
  have habs : Tendsto (fun κ => |jetR m n κ| / (4 * (m + 3))) (𝓝[≠] 0) (𝓝 0) := by
    have h := (hR.abs).div_const (4 * (m + 3))
    rw [abs_zero, zero_div] at h
    exact h
  have hdiff : Tendsto (fun κ => bodyTau m (ray κ n) - restTau m) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm (fun κ => ?_) habs
    show |bodyTau m (ray κ n) - restTau m| ≤ |jetR m n κ| / (4 * (m + 3))
    rw [le_div_iff₀ hδ]
    have hD := jetD_lt hm n κ
    have hDabs : 4 * (m + 3) ≤ |rayA m n κ * (restTau m + bodyTau m (ray κ n)) + rayB m n κ| := by
      rw [abs_of_neg (by linarith)]
      linarith
    rw [jet_factor hm n κ, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hDabs (abs_nonneg _)
  have h := hdiff.add_const (restTau m)
  rw [zero_add] at h
  refine h.congr fun κ => ?_
  show bodyTau m (ray κ n) - restTau m + restTau m = bodyTau m (ray κ n)
  ring

theorem jetD_tendsto {m : ℝ} (hm : -3 < m) (n : Fin 3 → ℝ) :
    Tendsto (fun κ => rayA m n κ * (restTau m + bodyTau m (ray κ n)) + rayB m n κ) (𝓝[≠] 0)
      (𝓝 (jetD0 m (restTau m))) := by
  have hA := exp4_tendsto (exp4_rayA m n)
  have hB := exp4_tendsto (exp4_rayB m n)
  have hw := body_tau_tendsto hm n
  have hc : Tendsto (fun _ : ℝ => restTau m) (𝓝[≠] 0) (𝓝 (restTau m)) := tendsto_const_nhds
  exact (hA.mul (hc.add hw)).add hB

/-- **Second order**: `(cosh E - cosh E₀)/κ² → W2`. -/
theorem body_second {m : ℝ} (hm : -3 < m) (n : Fin 3 → ℝ) :
    Tendsto (fun κ => (bodyTau m (ray κ n) - restTau m) / κ ^ 2) (𝓝[≠] 0)
      (𝓝 (jetW2 m (restTau m) (dirS2 n))) := by
  have hR2 := exp4_second (exp4_jetR hm n)
  have hD := jetD_tendsto hm n
  have hD0 : jetD0 m (restTau m) ≠ 0 := (jetD0_neg hm).ne
  have h := (hR2.div hD hD0).neg
  refine h.congr fun κ => ?_
  have hDne : rayA m n κ * (restTau m + bodyTau m (ray κ n)) + rayB m n κ ≠ 0 :=
    (lt_trans (jetD_lt hm n κ) (by linarith)).ne
  show -((jetR m n κ - 0) / κ ^ 2 / (rayA m n κ * (restTau m + bodyTau m (ray κ n)) + rayB m n κ)) =
    (bodyTau m (ray κ n) - restTau m) / κ ^ 2
  rw [jet_factor hm n κ, sub_zero, div_right_comm, mul_div_assoc, div_self hDne, mul_one]
  ring

theorem jetD_second {m : ℝ} (hm : -3 < m) (n : Fin 3 → ℝ) :
    Tendsto (fun κ => (rayA m n κ * (restTau m + bodyTau m (ray κ n)) + rayB m n κ - jetD0 m (restTau m)) / κ ^ 2)
      (𝓝[≠] 0) (𝓝 (jetD2 m (restTau m) (dirS2 n))) := by
  have hA2 := exp4_second (exp4_rayA m n)
  have hB2 := exp4_second (exp4_rayB m n)
  have hw := body_tau_tendsto hm n
  have hw2 := body_second hm n
  have hc : Tendsto (fun _ : ℝ => restTau m) (𝓝[≠] 0) (𝓝 (restTau m)) := tendsto_const_nhds
  have h := ((hA2.mul (hc.add hw)).add (hw2.const_mul (-4 * (m + 5)))).add hB2
  refine h.congr fun κ => ?_
  show (rayA m n κ - -4 * (m + 5)) / κ ^ 2 * (restTau m + bodyTau m (ray κ n)) +
      -4 * (m + 5) * ((bodyTau m (ray κ n) - restTau m) / κ ^ 2) + (rayB m n κ - -8 * (m + 4)) / κ ^ 2 =
    (rayA m n κ * (restTau m + bodyTau m (ray κ n)) + rayB m n κ - jetD0 m (restTau m)) / κ ^ 2
  unfold jetD0
  ring

theorem jetW2_mul {m : ℝ} (hm : -3 < m) (s2 : ℝ) :
    jetW2 m (restTau m) s2 * jetD0 m (restTau m) = -jetR2 m (restTau m) s2 := by
  unfold jetW2
  rw [neg_mul, div_mul_cancel₀ _ (jetD0_neg hm).ne]

/-- **THE BODY'S TIME FACTOR THROUGH FOURTH ORDER, ALONG EVERY RAY**:
`cosh E = w₀ + W2 κ² + W4 κ⁴ + o(κ⁴)`. -/
theorem body_jet {m : ℝ} (hm : -3 < m) (n : Fin 3 → ℝ) :
    Exp4 (fun κ => bodyTau m (ray κ n)) (restTau m) (jetW2 m (restTau m) (dirS2 n))
      (jetW4 m (restTau m) (dirS2 n) (dirS4 n)) := by
  have hR := exp4_jetR hm n
  have hD := jetD_tendsto hm n
  have hD2 := jetD_second hm n
  have hD0 : jetD0 m (restTau m) ≠ 0 := (jetD0_neg hm).ne
  unfold Exp4 at hR ⊢
  have h := ((hR.add (hD2.const_mul (jetW2 m (restTau m) (dirS2 n)))).neg).div hD hD0
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hκ0 : κ ≠ 0 := hκ
  have hk2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ0
  have hk4 : κ ^ 4 ≠ 0 := pow_ne_zero 4 hκ0
  have hf := jet_factor hm n κ
  have hW := jetW2_mul hm (dirS2 n)
  have hDne : rayA m n κ * (restTau m + bodyTau m (ray κ n)) + rayB m n κ ≠ 0 :=
    (lt_trans (jetD_lt hm n κ) (by linarith)).ne
  have h1 := div_mul_cancel₀ (jetR m n κ - 0 - jetR2 m (restTau m) (dirS2 n) * κ ^ 2) hk4
  have h2 := div_mul_cancel₀
    (rayA m n κ * (restTau m + bodyTau m (ray κ n)) + rayB m n κ - jetD0 m (restTau m)) hk2
  show -((jetR m n κ - 0 - jetR2 m (restTau m) (dirS2 n) * κ ^ 2) / κ ^ 4 +
        jetW2 m (restTau m) (dirS2 n) *
          ((rayA m n κ * (restTau m + bodyTau m (ray κ n)) + rayB m n κ - jetD0 m (restTau m)) / κ ^ 2)) /
      (rayA m n κ * (restTau m + bodyTau m (ray κ n)) + rayB m n κ) =
    (bodyTau m (ray κ n) - restTau m - jetW2 m (restTau m) (dirS2 n) * κ ^ 2) / κ ^ 4
  rw [div_eq_div_iff hDne hk4]
  linear_combination (-1 : ℝ) * h1 + (-(jetW2 m (restTau m) (dirS2 n) * κ ^ 2)) * h2 + (-1 : ℝ) * hf + κ ^ 2 * hW

/-! ## 13. The direction term -/

/-- The fourth-order coefficient is its direction-free part plus `S4` times `jetDir`. -/
theorem jetW4_split (m w0 s2 s4 : ℝ) : jetW4 m w0 s2 s4 = jetW4 m w0 s2 0 + s4 * jetDir m w0 := by
  unfold jetW4 jetR4 jetDir
  ring

/-- The second-order coefficient is a multiple of `S2`. -/
theorem jetW2_scale (m w0 s2 : ℝ) : jetW2 m w0 s2 = jetW2 m w0 1 * s2 := by
  unfold jetW2 jetR2
  ring

/-- The direction-free part of the fourth-order coefficient is a multiple of `S2²`. -/
theorem jetW4_scale (m w0 s2 : ℝ) : jetW4 m w0 s2 0 = jetW4 m w0 1 0 * s2 ^ 2 := by
  unfold jetW4 jetR4 jetD2 jetW2 jetR2
  ring

/-- **The second-order coefficient of the cosh of the frequency, per unit `|n|²`**: a function of the mass
alone. -/
def isoSecond (m : ℝ) : ℝ := jetW2 m (restTau m) 1

/-- **The direction-free fourth-order coefficient, per unit `|n|⁴`**: a function of the mass alone. -/
def isoFourth (m : ℝ) : ℝ := jetW4 m (restTau m) 1 0

/-- **The direction term's coefficient at fourth order**: the factor of `Σ n_j⁴`, a function of the mass
alone. In closed form, with `w₀ = restTau m`:
`(20 w₀² + (m + 4) w₀ - 2 (m + 12)) / (12 ((m + 5) w₀ + m + 4))`. -/
def dirFourth (m : ℝ) : ℝ := jetDir m (restTau m)

theorem dirFourth_closed {m : ℝ} (hm : -3 < m) :
    dirFourth m =
      (20 * restTau m ^ 2 + (m + 4) * restTau m - 2 * (m + 12)) / (12 * ((m + 5) * restTau m + m + 4)) := by
  have hD := jetD0_neg hm
  unfold jetD0 at hD
  have hne : (12 : ℝ) * ((m + 5) * restTau m + m + 4) ≠ 0 := by
    intro h
    linarith
  have hne2 : -4 * (m + 5) * (restTau m + restTau m) + -8 * (m + 4) ≠ 0 := hD.ne
  unfold dirFourth jetDir jetD0
  rw [div_eq_div_iff hne2 hne]
  ring

/-- **THE DIRECTION TERM IS NEGATIVE FOR A BODY WITH MASS**: for `0 < m ≤ 1` its coefficient is negative. -/
theorem dirFourth_neg {m : ℝ} (h0 : 0 < m) (h1 : m ≤ 1) : dirFourth m < 0 := by
  have hm3 : -3 < m := by linarith
  have hD0 := jetD0_neg hm3
  have hge := restTau_ge_one hm3
  have hw := (rest_window h0.le).2
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 72 + 16 * m)] at hw
  have hw' : (restTau m - 1) * (72 + 16 * m) ≤ m ^ 2 := hw
  have he0 : 0 ≤ restTau m - 1 := by linarith
  have h72 : 72 * (restTau m - 1) ≤ m ^ 2 := by nlinarith [mul_nonneg h0.le he0]
  have hmm : m ^ 2 ≤ m := by nlinarith [mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ 1 - m)]
  have he72 : restTau m - 1 ≤ 1 / 72 := by linarith
  have he2 : (restTau m - 1) ^ 2 ≤ (restTau m - 1) / 72 := by
    nlinarith [mul_nonneg he0 (by linarith : (0 : ℝ) ≤ 1 / 72 - (restTau m - 1))]
  have hme : m * (restTau m - 1) ≤ restTau m - 1 := by
    nlinarith [mul_nonneg he0 (by linarith : (0 : ℝ) ≤ 1 - m)]
  have hK : 40 / 3 * restTau m ^ 2 + 2 * (m + 4) / 3 * restTau m - 4 * (m + 12) / 3 < 0 := by
    have eK : 40 / 3 * restTau m ^ 2 + 2 * (m + 4) / 3 * restTau m - 4 * (m + 12) / 3 =
        2 / 3 * (20 * (restTau m - 1) ^ 2 + m * (restTau m - 1) + 44 * (restTau m - 1) - m) := by ring
    rw [eK]
    nlinarith [he2, hme, h72, hmm, h0]
  unfold dirFourth jetDir
  exact div_neg_of_pos_of_neg (by linarith) hD0

theorem restTau_zero : restTau 0 = 1 := bodyTau_massless_rest

/-- **THE DIRECTION TERM VANISHES WITH THE MASS**: at mass zero its coefficient is zero. -/
theorem dirFourth_zero : dirFourth 0 = 0 := by
  unfold dirFourth
  rw [restTau_zero]
  unfold jetDir jetD0
  norm_num

theorem tendsto_id_pos : Tendsto (fun m : ℝ => m) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun m : ℝ => m := continuous_id
  exact (hc.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds

/-- `(cosh E₀ - 1)/m → 0` as the mass goes to zero. -/
theorem restTau_sub_div_tendsto : Tendsto (fun m : ℝ => (restTau m - 1) / m) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_id_pos.mul rest_small_mass
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm0
  have hne : m ≠ 0 := (hm0 : (0 : ℝ) < m).ne'
  show m * ((bodyTau m (fun _ => 0) - 1) / m ^ 2) = (restTau m - 1) / m
  unfold restTau
  rw [eq_div_iff hne]
  linear_combination div_mul_cancel₀ (bodyTau m (fun _ => 0) - 1) (pow_ne_zero 2 hne)

/-- The rest factor tends to `1` as the mass goes to zero. -/
theorem restTau_tendsto_one : Tendsto restTau (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_id_pos.mul restTau_sub_div_tendsto).add_const 1
  refine (tendsto_val h (by ring)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm0
  have hne : m ≠ 0 := (hm0 : (0 : ℝ) < m).ne'
  show m * ((restTau m - 1) / m) + 1 = restTau m
  linear_combination div_mul_cancel₀ (restTau m - 1) hne

/-- **THE DIRECTION TERM OVER THE MASS TENDS TO A FIXED NUMBER**: `dirFourth m / m → -1/108` as `m → 0⁺`. -/
theorem dirFourth_div_tendsto :
    Tendsto (fun m : ℝ => dirFourth m / m) (𝓝[>] 0) (𝓝 (-(1 / 108))) := by
  have hm := tendsto_id_pos
  have hq := restTau_sub_div_tendsto
  have hw := restTau_tendsto_one
  have he : Tendsto (fun m : ℝ => restTau m - 1) (𝓝[>] 0) (𝓝 0) := tendsto_val (hw.sub_const 1) (by ring)
  have hN : Tendsto (fun m : ℝ => 2 / 3 * (20 * ((restTau m - 1) * ((restTau m - 1) / m)) +
      m * ((restTau m - 1) / m) + 44 * ((restTau m - 1) / m) - 1)) (𝓝[>] 0) (𝓝 (-(2 / 3))) :=
    tendsto_val ((((((he.mul hq).const_mul 20).add (hm.mul hq)).add (hq.const_mul 44)).sub_const 1).const_mul
      (2 / 3)) (by ring)
  have hD : Tendsto (fun m : ℝ => -4 * (m + 5) * (restTau m + restTau m) + -8 * (m + 4)) (𝓝[>] 0) (𝓝 (-72)) :=
    tendsto_val ((((hm.add_const 5).const_mul (-4)).mul (hw.add hw)).add ((hm.add_const 4).const_mul (-8)))
      (by ring)
  have h := tendsto_val ((hN.div hD (by norm_num : (-72 : ℝ) ≠ 0)).neg)
    (by norm_num : -(-(2 / 3) / (-72 : ℝ)) = -(1 / 108))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm0
  have hne : m ≠ 0 := (hm0 : (0 : ℝ) < m).ne'
  have eN : 2 / 3 * (20 * ((restTau m - 1) * ((restTau m - 1) / m)) + m * ((restTau m - 1) / m) +
      44 * ((restTau m - 1) / m) - 1) =
      (40 / 3 * restTau m ^ 2 + 2 * (m + 4) / 3 * restTau m - 4 * (m + 12) / 3) / m := by
    rw [eq_div_iff hne]
    linear_combination (2 / 3 * (20 * (restTau m - 1) + m + 44)) * div_mul_cancel₀ (restTau m - 1) hne
  show -(2 / 3 * (20 * ((restTau m - 1) * ((restTau m - 1) / m)) + m * ((restTau m - 1) / m) +
      44 * ((restTau m - 1) / m) - 1) / (-4 * (m + 5) * (restTau m + restTau m) + -8 * (m + 4))) =
    dirFourth m / m
  rw [eN]
  unfold dirFourth jetDir jetD0
  ring

/-! ## 14. The square's statement -/

/-- **THE COSH OF THE FREQUENCY AT LONG WAVES.** For every mass above `-3` and every direction `n`, let `ω κ` be
the body's frequency at the wave vector `κ n` for all long enough waves. Then
`cosh (ω κ) = w₀ + isoSecond m |n|² κ² + (isoFourth m |n|⁴ + dirFourth m Σ n_j⁴) κ⁴ + o(κ⁴)`:
the second-order coefficient sees the direction only through its length, and the direction enters at fourth
order through `Σ n_j⁴` with the coefficient `dirFourth m`. -/
theorem cosh_frequency_expansion {m : ℝ} (hm : -3 < m) (n : Fin 3 → ℝ) (ω : ℝ → ℝ)
    (hω : ∀ᶠ κ in 𝓝[≠] (0 : ℝ), IsFrequency m (ray κ n) (ω κ)) :
    Exp4 (fun κ => cosh (ω κ)) (restTau m) (isoSecond m * dirS2 n)
      (isoFourth m * dirS2 n ^ 2 + dirFourth m * dirS4 n) := by
  have h := body_jet hm n
  have hv : jetW4 m (restTau m) (dirS2 n) (dirS4 n) = isoFourth m * dirS2 n ^ 2 + dirFourth m * dirS4 n := by
    rw [jetW4_split, jetW4_scale]
    unfold isoFourth dirFourth
    ring
  refine exp4_congr (exp4_vals h rfl (jetW2_scale m (restTau m) (dirS2 n)) hv) ?_
  filter_upwards [hω] with κ hκ
  exact ((bodyWave_iff hm (ω κ) (ray κ n)).1 hκ.2).symm

/-- The directions `(3, 4, 0)` and `(5, 0, 0)` have one length and different `Σ n_j⁴`. -/
theorem directions_of_one_length :
    dirS2 ![3, 4, 0] = dirS2 ![5, 0, 0] ∧ dirS4 ![3, 4, 0] = 337 ∧ dirS4 ![5, 0, 0] = 625 := by
  refine ⟨?_, ?_, ?_⟩
  · show (3 : ℝ) ^ 2 + 4 ^ 2 + 0 ^ 2 = 5 ^ 2 + 0 ^ 2 + 0 ^ 2
    norm_num
  · show (3 : ℝ) ^ 4 + 4 ^ 4 + 0 ^ 4 = 337
    norm_num
  · show (5 : ℝ) ^ 4 + 0 ^ 4 + 0 ^ 4 = 625
    norm_num

/-- **The fourth-order term does depend on the direction for a body with mass.** For `0 < m ≤ 1`, along
`(3, 4, 0)` and `(5, 0, 0)`, two directions of one length, the second-order coefficients of the cosh of the
frequency are equal and the fourth-order coefficients differ. -/
theorem fourth_order_sees_direction {m : ℝ} (h0 : 0 < m) (h1 : m ≤ 1) :
    isoSecond m * dirS2 ![3, 4, 0] = isoSecond m * dirS2 ![5, 0, 0] ∧
      isoFourth m * dirS2 ![3, 4, 0] ^ 2 + dirFourth m * dirS4 ![3, 4, 0] ≠
        isoFourth m * dirS2 ![5, 0, 0] ^ 2 + dirFourth m * dirS4 ![5, 0, 0] := by
  obtain ⟨e2, e4a, e4b⟩ := directions_of_one_length
  have hneg := dirFourth_neg h0 h1
  rw [e2, e4a, e4b]
  refine ⟨rfl, fun h => ?_⟩
  linarith

/-- **MAP SQUARE F-0200.** For the four-state law on the 24 bonds at the class weights `(1, 1/2, 1)` (two-tick
steps, one-tick steps, cube edges), with a decay rate of its decaying waves read as a frequency in time:

1. for every mass above `-3` and every wave vector the body has exactly one frequency;
2. for every mass above `-3`, along every direction `n`, the cosh of the frequency at the wave vector `κ n`
   is `w₀ + isoSecond m |n|² κ² + (isoFourth m |n|⁴ + dirFourth m Σ n_j⁴) κ⁴ + o(κ⁴)` as `κ → 0`, with
   `w₀`, `isoSecond m`, `isoFourth m`, `dirFourth m` functions of the mass alone: the second-order term sees
   the direction only through its length, and the direction-dependent term at fourth order is
   `dirFourth m Σ n_j⁴`;
3. `dirFourth m < 0` for every mass `0 < m ≤ 1`;
4. `dirFourth m / m → -1/108` as `m → 0⁺`, and `dirFourth 0 = 0`. -/
theorem F0200 :
    (∀ m : ℝ, -3 < m → ∀ θ : Fin 3 → ℝ, ∃! ω : ℝ, IsFrequency m θ ω) ∧
    (∀ m : ℝ, -3 < m → ∀ (n : Fin 3 → ℝ) (ω : ℝ → ℝ),
      (∀ᶠ κ in 𝓝[≠] (0 : ℝ), IsFrequency m (ray κ n) (ω κ)) →
        Exp4 (fun κ => cosh (ω κ)) (restTau m) (isoSecond m * dirS2 n)
          (isoFourth m * dirS2 n ^ 2 + dirFourth m * dirS4 n)) ∧
    (∀ m : ℝ, 0 < m → m ≤ 1 → dirFourth m < 0) ∧
    Tendsto (fun m : ℝ => dirFourth m / m) (𝓝[>] 0) (𝓝 (-(1 / 108))) ∧
    dirFourth 0 = 0 :=
  ⟨fun _ hm θ => exists_unique_frequency hm θ, fun _ hm n ω hω => cosh_frequency_expansion hm n ω hω,
    fun _ h0 h1 => dirFourth_neg h0 h1, dirFourth_div_tendsto, dirFourth_zero⟩

/-! ## 15. Corollaries: the frequency along a ray exists, and the rest factor -/

/-- The body's frequency `bodyFreq m θ` is a frequency at `θ`: the hypothesis of `cosh_frequency_expansion`
is met at every wave number by `κ ↦ bodyFreq m (κ n)`. -/
theorem bodyFreq_isFrequency {m : ℝ} (hm : -3 < m) (θ : Fin 3 → ℝ) : IsFrequency m θ (bodyFreq m θ) :=
  (isFrequency_iff hm θ _).2 rfl

/-- The expansion for the body's own frequency along every ray. -/
theorem cosh_bodyFreq_expansion {m : ℝ} (hm : -3 < m) (n : Fin 3 → ℝ) :
    Exp4 (fun κ => cosh (bodyFreq m (ray κ n))) (restTau m) (isoSecond m * dirS2 n)
      (isoFourth m * dirS2 n ^ 2 + dirFourth m * dirS4 n) :=
  cosh_frequency_expansion hm n _ (Filter.Eventually.of_forall fun κ => bodyFreq_isFrequency hm (ray κ n))

/-- The rest factor is the cosh of the frequency at wave vector zero. -/
theorem cosh_rest_frequency {m : ℝ} (hm : -3 < m) : cosh (bodyFreq m (fun _ => 0)) = restTau m :=
  cosh_bodyFreq hm _

/-- For a positive mass the rest factor is above one: the body at rest has a nonzero frequency. -/
theorem restTau_gt_one {m : ℝ} (hm : 0 < m) : 1 < restTau m := by
  have hw := (rest_window hm.le).1
  have hd : (0 : ℝ) < 72 + 16 * m + (4 * m + 20) * m ^ 2 / 72 := by
    have h1 : (0 : ℝ) ≤ (4 * m + 20) * m ^ 2 / 72 := by positivity
    linarith
  have hpos : 0 < m ^ 2 / (72 + 16 * m + (4 * m + 20) * m ^ 2 / 72) := div_pos (pow_pos hm 2) hd
  unfold restTau
  linarith

/-- **At rest**: `(cosh E₀ - 1)/m² → 1/72` as the mass goes to zero. -/
theorem restTau_small_mass : Tendsto (fun m : ℝ => (restTau m - 1) / m ^ 2) (𝓝[>] 0) (𝓝 (1 / 72)) :=
  rest_small_mass

end

end W42_F0200

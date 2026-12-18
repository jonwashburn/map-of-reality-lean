import Mathlib

/-!
# S-0043: Relativistic momentum of a moving body

Catalog statement: derive the relativistic momentum `p = γ m v` from conservation in collisions
viewed from all inertial frames.

## The result

Space is a real inner product space `E`. Section 10 is about physical space, of dimension three
(`EuclideanSpace ℝ (Fin 3)` is one model of it); sections 1 to 9 hold whenever `E` has two
perpendicular directions. The limiting speed is a real number `c`. The momentum of the body is an
arbitrary function `P` from velocities to vectors, and `γ(v) = 1 / sqrt (1 - |v|^2 / c^2)`.

* `relativistic_momentum_space_iff`. In three-dimensional space, with no assumption on `P` at
  all: the law `P` is the same in every rotated frame and is conserved in every symmetric elastic
  collision seen from every inertial frame, if and only if there is a constant `m` with
  `P v = γ(v) m v` at every velocity below `c`.
* `relativistic_momentum_space`. The derivation from less: rotated frames and boosted frames are
  enough, and the constant `m` is the only one.
* `newtonian_limit`. The constant is the mass of the body: at low speed `P v` is `m v` up to a
  term that is negligible against `v`.
* `fourMomentum_all_frames`, `momentum_all_frames`. With this momentum, conservation does not
  depend on the frame in any collision of any number of bodies.

## Where each clause comes from

Every clause of the main theorems is a phrase of the catalog statement.

* "relativistic", "inertial frames". The frames are those of special relativity. A change of
  frame is a map of spacetime that is additive and homogeneous and keeps the interval
  `c^2 t^2 - |x|^2` and the direction of time (`IsFrameChange`). The boost with velocity `β` is
  written out (`boost`) and proved to be one (`boost_isFrameChange`), and so is every rotation
  (`rotation_isFrameChange`). The velocity of a body in the new frame is read off the image of
  its world line (`seenFrom`, `boost_worldline`). The composition rule for velocities is a
  theorem here (`seenFrom_collinear`); it is not assumed.
* "conservation in collisions viewed from all inertial frames". This is `Conserved` (all boosted
  frames) and `ConservedInAllFrames` (all changes of frame). The collisions are the symmetric
  elastic collisions of two copies of the body: in one frame the bodies come in with velocities
  `u` and `-u` and leave with velocities `w` and `-w` of the same speed, in any direction. No
  other collision is needed to force the law.
* "momentum of a moving body", "all inertial frames". The momentum is a vector that belongs to
  the motion, by the same law in every inertial frame. For the frames that differ by a rotation
  this reads `P (R v) = R (P v)` (`RotationCovariant`). Sections 1 to 9 use the weaker clause
  that follows from it (`along_velocity_of_rotations`, `along_velocity_of_isotropic`): the
  momentum points along the velocity, `P v = μ v` for a number `μ` that may depend on `v` in any
  way. A clause of this kind cannot be dropped, and that is proved: by
  `direction_clause_needed` the vector `γ(v) k`, for a fixed vector `k`, is conserved in the
  same collisions in every inertial frame and is not `γ m v`.

Both clauses are also consequences of the formula (`rotationCovariant_of_formula`,
`all_frames_of_formula`), which is why the main theorem is an equivalence.

Nothing else is assumed. The law `P` is not assumed continuous, is not assumed to depend on the
speed alone, and nothing is assumed about low speeds: the inertia `μ` is an arbitrary real
function of the velocity vector, and the theorem shows that it equals `γ(v) m`.

## The argument

1. In the symmetric frame, scattering through a right angle gives `μ(-v) = μ(v)`
   (`inertia_even`).
2. The glancing collision of Lewis and Tolman. In the symmetric frame the bodies have velocities
   `β + d`, `-(β + d)` before and `β - d`, `-(β - d)` after, with `d` across `β`. Seen from the
   frame moving with velocity `β` the first body moves across only, with velocity `γ(β) d`.
   Conservation of the momentum along `β` and across `β` in that frame ties the inertia of the
   first body to the inertia of the second (`collision_raw`, `collision_lab`, `inertia_step`):
   `μ(a) = s μ(x + s a)` with `s = sqrt (1 - |x|^2 / c^2)` for perpendicular `x` and `a`.
3. So `μ(v) / γ(v)` has the same value at `a` and at `x + s a` (`reduced_step`), hence at any two
   perpendicular velocities (`reduced_perp`), hence at any two nonzero velocities
   (`reduced_const`). No limit is taken, which is why no continuity is needed.
-/

namespace W47_S0043

open scoped RealInnerProductSpace

/-! ## 1. The Lorentz factor -/

section LorentzFactor

variable {E : Type*} [NormedAddCommGroup E]

/-- The contraction factor `sqrt (1 - |v|^2 / c^2)` of a velocity `v` at limiting speed `c`. -/
noncomputable def rho (c : ℝ) (v : E) : ℝ := Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2)

/-- The Lorentz factor `γ = 1 / sqrt (1 - |v|^2 / c^2)` of a velocity `v` at limiting speed `c`. -/
noncomputable def gam (c : ℝ) (v : E) : ℝ := 1 / Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2)

theorem one_sub_pos {c : ℝ} {v : E} (hv : ‖v‖ < c) : 0 < 1 - ‖v‖ ^ 2 / c ^ 2 := by
  have hc : 0 < c := lt_of_le_of_lt (norm_nonneg v) hv
  have h1 : ‖v‖ ^ 2 < c ^ 2 := pow_lt_pow_left₀ hv (norm_nonneg v) two_ne_zero
  have h2 : ‖v‖ ^ 2 / c ^ 2 < 1 := (div_lt_one (pow_pos hc 2)).mpr h1
  linarith

theorem rho_pos {c : ℝ} {v : E} (hv : ‖v‖ < c) : 0 < rho c v :=
  Real.sqrt_pos.mpr (one_sub_pos hv)

theorem rho_sq {c : ℝ} {v : E} (hv : ‖v‖ < c) : rho c v ^ 2 = 1 - ‖v‖ ^ 2 / c ^ 2 :=
  Real.sq_sqrt (one_sub_pos hv).le

theorem gam_eq_inv_rho (c : ℝ) (v : E) : gam c v = (rho c v)⁻¹ := by
  rw [gam, rho, one_div]

theorem gam_zero (c : ℝ) : gam c (0 : E) = 1 := by
  simp [gam]

theorem gam_neg (c : ℝ) (v : E) : gam c (-v) = gam c v := by
  rw [gam, gam, norm_neg]

theorem gam_pos {c : ℝ} {v : E} (hv : ‖v‖ < c) : 0 < gam c v :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (one_sub_pos hv))

theorem gam_sq_mul {c : ℝ} {v : E} (hv : ‖v‖ < c) :
    gam c v ^ 2 * (1 - ‖v‖ ^ 2 / c ^ 2) = 1 := by
  rw [gam, div_pow, one_pow, Real.sq_sqrt (one_sub_pos hv).le]
  exact one_div_mul_cancel (one_sub_pos hv).ne'

theorem gam_sq_norm {c : ℝ} {v : E} (hv : ‖v‖ < c) :
    gam c v ^ 2 * ‖v‖ ^ 2 = c ^ 2 * (gam c v ^ 2 - 1) := by
  have hc : 0 < c := lt_of_le_of_lt (norm_nonneg v) hv
  have h := gam_sq_mul hv
  have h2 : ‖v‖ ^ 2 / c ^ 2 * c ^ 2 = ‖v‖ ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hc.ne')
  linear_combination (-(c ^ 2)) * h - gam c v ^ 2 * h2

theorem kap_mul {c : ℝ} {v : E} (hv : ‖v‖ < c) :
    gam c v ^ 2 / (c ^ 2 * (gam c v + 1)) * ‖v‖ ^ 2 = gam c v - 1 := by
  have hc : 0 < c := lt_of_le_of_lt (norm_nonneg v) hv
  have hg : 0 < gam c v := gam_pos hv
  have h := gam_sq_norm hv
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  linear_combination h

theorem interval_one {c : ℝ} {u : E} (hu : ‖u‖ < c) :
    c ^ 2 * (1 : ℝ) ^ 2 - ‖u‖ ^ 2 = c ^ 2 * rho c u ^ 2 := by
  have hc : 0 < c := lt_of_le_of_lt (norm_nonneg u) hu
  have hrc : ‖u‖ ^ 2 / c ^ 2 * c ^ 2 = ‖u‖ ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hc.ne')
  rw [rho_sq hu]
  linear_combination hrc

/-- The Lorentz factor tends to one at low speed. -/
theorem tendsto_gam (c : ℝ) : Filter.Tendsto (fun v : E => gam c v) (nhds 0) (nhds 1) := by
  have h : ContinuousAt (fun v : E => gam c v) 0 := by
    unfold gam
    refine ContinuousAt.div continuousAt_const ?_ ?_
    · fun_prop
    · simp
  have h2 : Filter.Tendsto (fun v : E => gam c v) (nhds 0) (nhds (gam c (0 : E))) := h.tendsto
  rwa [gam_zero] at h2

end LorentzFactor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## 2. Inertial frames: the Lorentz boost -/

theorem norm_add_smul_sq (x β : E) (k : ℝ) :
    ‖x + k • β‖ ^ 2 = ‖x‖ ^ 2 + 2 * (k * ⟪β, x⟫) + k ^ 2 * ‖β‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm β x]

/-- The Lorentz boost. An event with time `X.1` and position `X.2` in one inertial frame has time
and position `boost c β X` in the inertial frame that moves with velocity `β` relative to it. -/
noncomputable def boost (c : ℝ) (β : E) (X : ℝ × E) : ℝ × E :=
  (gam c β * (X.1 - ⟪β, X.2⟫ / c ^ 2),
   X.2 + (gam c β ^ 2 / (c ^ 2 * (gam c β + 1)) * ⟪β, X.2⟫ - gam c β * X.1) • β)

theorem boost_add (c : ℝ) (β : E) (X Y : ℝ × E) :
    boost c β (X + Y) = boost c β X + boost c β Y := by
  refine Prod.ext ?_ ?_
  · simp only [boost, Prod.fst_add, Prod.snd_add, inner_add_right]
    ring
  · simp only [boost, Prod.fst_add, Prod.snd_add, inner_add_right]
    module

theorem boost_smul (c : ℝ) (β : E) (a : ℝ) (X : ℝ × E) :
    boost c β (a • X) = a • boost c β X := by
  refine Prod.ext ?_ ?_
  · simp only [boost, Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul]
    ring
  · simp only [boost, Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul]
    module

theorem boost_zero (c : ℝ) (X : ℝ × E) : boost c 0 X = X := by
  simp [boost, gam_zero]

/-- The boost preserves the spacetime interval `c^2 t^2 - |x|^2`. -/
theorem boost_interval {c : ℝ} {β : E} (hβ : ‖β‖ < c) (X : ℝ × E) :
    c ^ 2 * (boost c β X).1 ^ 2 - ‖(boost c β X).2‖ ^ 2 = c ^ 2 * X.1 ^ 2 - ‖X.2‖ ^ 2 := by
  have hc : 0 < c := lt_of_le_of_lt (norm_nonneg β) hβ
  have hg : 0 < gam c β := gam_pos hβ
  have hc' : c ≠ 0 := hc.ne'
  have hg' : gam c β ≠ 0 := hg.ne'
  have hg1 : gam c β + 1 ≠ 0 := by positivity
  have hB : ‖β‖ ^ 2 = c ^ 2 * (gam c β ^ 2 - 1) / gam c β ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hg')]
    linear_combination gam_sq_norm hβ
  simp only [boost]
  rw [norm_add_smul_sq, hB]
  field_simp
  ring

/-- Time and position, in the moving frame, of the unit step along a world line that is
orthogonally split along and across the boost direction. -/
theorem boost_line {c : ℝ} {β d : E} (hβ : ‖β‖ < c) (hd : ⟪β, d⟫ = 0) (s : ℝ) :
    boost c β (1, s • β + d) =
      (gam c β * (1 - s * ‖β‖ ^ 2 / c ^ 2), d + (gam c β * (s - 1)) • β) := by
  have hk := kap_mul hβ
  refine Prod.ext ?_ ?_
  · simp only [boost, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hd, add_zero]
  · simp only [boost, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hd, add_zero,
      mul_one]
    linear_combination (norm := module) (s * hk) • β

/-! ## 3. Velocities seen from a moving frame -/

/-- Velocity of the uniform motion whose step in spacetime is `X`: displacement over elapsed time. -/
noncomputable def vel (X : ℝ × E) : E := X.1⁻¹ • X.2

/-- The velocity, seen from the inertial frame that moves with velocity `β`, of a body whose
velocity is `u`. It is read off the boosted world line; no addition rule is assumed. -/
noncomputable def seenFrom (c : ℝ) (β u : E) : E := vel (boost c β (1, u))

theorem seenFrom_zero (c : ℝ) (u : E) : seenFrom c 0 u = u := by
  simp [seenFrom, vel, boost_zero]

theorem inner_lt_sq {c : ℝ} {β u : E} (hβ : ‖β‖ < c) (hu : ‖u‖ < c) : ⟪β, u⟫ < c ^ 2 :=
  calc ⟪β, u⟫ ≤ ‖β‖ * ‖u‖ := real_inner_le_norm β u
    _ < c * c := mul_lt_mul'' hβ hu (norm_nonneg β) (norm_nonneg u)
    _ = c ^ 2 := (sq c).symm

theorem boost_time_pos {c : ℝ} {β u : E} (hβ : ‖β‖ < c) (hu : ‖u‖ < c) :
    0 < (boost c β (1, u)).1 := by
  have hc : 0 < c := lt_of_le_of_lt (norm_nonneg β) hβ
  have h1 : ⟪β, u⟫ / c ^ 2 < 1 := (div_lt_one (pow_pos hc 2)).mpr (inner_lt_sq hβ hu)
  exact mul_pos (gam_pos hβ) (by linarith)

/-- Uniform motion stays uniform: the events `(t, t u)` of a body moving with velocity `u` are, in
the moving frame, events of a body moving with velocity `seenFrom c β u`. -/
theorem boost_worldline {c : ℝ} {β u : E} (hβ : ‖β‖ < c) (hu : ‖u‖ < c) (t : ℝ) :
    (boost c β (t, t • u)).2 = (boost c β (t, t • u)).1 • seenFrom c β u := by
  have hτ : (boost c β (1, u)).1 ≠ 0 := (boost_time_pos hβ hu).ne'
  have h1 : ((t, t • u) : ℝ × E) = t • ((1 : ℝ), u) := by
    refine Prod.ext ?_ ?_ <;> simp
  rw [h1, boost_smul, seenFrom, vel]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_smul]
  rw [mul_assoc, mul_inv_cancel₀ hτ, mul_one]

theorem seenFrom_line {c : ℝ} {β d : E} (hβ : ‖β‖ < c) (hd : ⟪β, d⟫ = 0) (s : ℝ) :
    seenFrom c β (s • β + d) =
      (gam c β * (1 - s * ‖β‖ ^ 2 / c ^ 2))⁻¹ • (d + (gam c β * (s - 1)) • β) := by
  rw [seenFrom, boost_line hβ hd s, vel]

/-- A body that moves along with the frame, plus a sideways velocity `d`: seen from the frame its
velocity is sideways only, and larger by the Lorentz factor. -/
theorem seenFrom_same {c : ℝ} {β d : E} (hβ : ‖β‖ < c) (hd : ⟪β, d⟫ = 0) :
    seenFrom c β (β + d) = gam c β • d := by
  have h := seenFrom_line hβ hd 1
  rw [one_smul] at h
  have h1 : gam c β * (1 - 1 * ‖β‖ ^ 2 / c ^ 2) = (gam c β)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    linear_combination gam_sq_mul hβ
  rw [h, h1, inv_inv, sub_self, mul_zero, zero_smul, add_zero]

/-- The body with the opposite forward velocity. -/
theorem seenFrom_opp {c : ℝ} {β d : E} (hβ : ‖β‖ < c) (hd : ⟪β, d⟫ = 0) :
    seenFrom c β (-β + d) =
      (gam c β * (1 + ‖β‖ ^ 2 / c ^ 2))⁻¹ • (d - (2 * gam c β) • β) := by
  have h := seenFrom_line hβ hd (-1)
  rw [neg_one_smul] at h
  have h1 : gam c β * (1 - -1 * ‖β‖ ^ 2 / c ^ 2) = gam c β * (1 + ‖β‖ ^ 2 / c ^ 2) := by ring
  have h2 : d + (gam c β * (-1 - 1)) • β = d - (2 * gam c β) • β := by module
  rw [h, h1, h2]

/-- A body moving with the frame is at rest in it. -/
theorem seenFrom_self {c : ℝ} {β : E} (hβ : ‖β‖ < c) : seenFrom c β β = 0 := by
  have h := seenFrom_same hβ (inner_zero_right β)
  rwa [add_zero, smul_zero] at h

/-- A body at rest moves with velocity `-β` in the frame that moves with velocity `β`. -/
theorem seenFrom_rest {c : ℝ} {β : E} (hβ : ‖β‖ < c) : seenFrom c β 0 = -β := by
  have hg : gam c β ≠ 0 := (gam_pos hβ).ne'
  have h := seenFrom_line hβ (inner_zero_right β) 0
  rw [zero_smul, add_zero] at h
  have e1 : gam c β * (1 - 0 * ‖β‖ ^ 2 / c ^ 2) = gam c β := by ring
  have e2 : (0 : E) + (gam c β * (0 - 1)) • β = -(gam c β • β) := by module
  rw [h, e1, e2, smul_neg, smul_smul, inv_mul_cancel₀ hg, one_smul]

/-- Einstein's composition of velocities along one line, as a consequence of the boost: a body
moving with velocity `a` along the unit direction `e`, seen from the frame moving with velocity
`b` along `e`, moves with velocity `(a - b) / (1 - a b / c^2)` along `e`. -/
theorem seenFrom_collinear {c : ℝ} {e : E} (he : ‖e‖ = 1) {a b : ℝ} (hb : |b| < c) :
    seenFrom c (b • e) (a • e) = ((a - b) / (1 - a * b / c ^ 2)) • e := by
  have hβ : ‖b • e‖ < c := by rw [norm_smul, he, mul_one]; exact hb
  have hg : gam c (b • e) ≠ 0 := (gam_pos hβ).ne'
  have hk := kap_mul hβ
  have hn : ‖b • e‖ ^ 2 = b ^ 2 := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hn] at hk
  have h1 : a • e + (gam c (b • e) ^ 2 / (c ^ 2 * (gam c (b • e) + 1)) * (a * b) -
      gam c (b • e)) • b • e = (gam c (b • e) * (a - b)) • e := by
    linear_combination (norm := module) (a * hk) • e
  have h2 : (gam c (b • e) * (1 - a * b / c ^ 2))⁻¹ * (gam c (b • e) * (a - b)) =
      (a - b) / (1 - a * b / c ^ 2) :=
    calc (gam c (b • e) * (1 - a * b / c ^ 2))⁻¹ * (gam c (b • e) * (a - b))
        = ((gam c (b • e))⁻¹ * gam c (b • e)) * ((1 - a * b / c ^ 2)⁻¹ * (a - b)) := by
          rw [mul_inv]; ring
      _ = (a - b) / (1 - a * b / c ^ 2) := by
          rw [inv_mul_cancel₀ hg, one_mul]
          exact (div_eq_inv_mul _ _).symm
  simp only [seenFrom, vel, boost, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
    he, one_pow, mul_one, RCLike.conj_to_real]
  rw [h1, smul_smul, h2]

/-! ## 4. The four-velocity -/

/-- The four-velocity `γ (1, v)`. -/
noncomputable def fourVel (c : ℝ) (v : E) : ℝ × E := (gam c v, gam c v • v)

theorem fourVel_eq_smul (c : ℝ) (u : E) : fourVel c u = gam c u • ((1 : ℝ), u) := by
  refine Prod.ext ?_ ?_ <;> simp [fourVel]

/-- A step in spacetime that points forward in time and lies inside the light cone is a step of a
uniform motion slower than `c`, and the four-velocity of that motion is the step scaled to unit
interval. -/
theorem fourVel_vel {c : ℝ} (hc : 0 < c) {Y : ℝ × E} (hτ : 0 < Y.1) {κ : ℝ} (hκ : 0 < κ)
    (hI : c ^ 2 * Y.1 ^ 2 - ‖Y.2‖ ^ 2 = c ^ 2 * κ ^ 2) :
    ‖vel Y‖ < c ∧ fourVel c (vel Y) = κ⁻¹ • Y := by
  have hc' : c ≠ 0 := hc.ne'
  have hτ' : Y.1 ≠ 0 := hτ.ne'
  have hκ' : κ ≠ 0 := hκ.ne'
  have h1 : 1 - ‖vel Y‖ ^ 2 / c ^ 2 = (κ / Y.1) ^ 2 := by
    rw [vel, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs]
    field_simp
    linear_combination hI
  have hpos : 0 < κ / Y.1 := div_pos hκ hτ
  have hlt : ‖vel Y‖ < c := by
    refine lt_of_pow_lt_pow_left₀ 2 hc.le ?_
    have h2 : ‖vel Y‖ ^ 2 / c ^ 2 < 1 := by nlinarith [pow_pos hpos 2]
    rwa [div_lt_one (pow_pos hc 2)] at h2
  have hg : gam c (vel Y) = Y.1 / κ := by
    rw [gam, h1, Real.sqrt_sq hpos.le, one_div, inv_div]
  refine ⟨hlt, ?_⟩
  rw [fourVel, hg]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, smul_eq_mul]
    rw [div_eq_inv_mul]
  · simp only [Prod.smul_snd, vel, smul_smul]
    congr 1
    field_simp

theorem fourVel_pair {c : ℝ} {u w : E} (h : ‖w‖ = ‖u‖) :
    fourVel c u + fourVel c (-u) = fourVel c w + fourVel c (-w) := by
  refine Prod.ext ?_ ?_
  · simp only [fourVel, Prod.fst_add, gam, norm_neg, h]
  · simp only [fourVel, Prod.snd_add, gam, norm_neg, smul_neg, add_neg_cancel]

/-! ## 5. Every inertial frame -/

/-- The spacetime interval `c^2 t^2 - |x|^2`. -/
def interval (c : ℝ) (X : ℝ × E) : ℝ := c ^ 2 * X.1 ^ 2 - ‖X.2‖ ^ 2

/-- A change of inertial frame: a map of spacetime that is additive and homogeneous, preserves the
interval, and keeps the direction of time. Boosts and rotations of space are of this kind. -/
def IsFrameChange (c : ℝ) (L : ℝ × E → ℝ × E) : Prop :=
  (∀ X Y : ℝ × E, L (X + Y) = L X + L Y) ∧ (∀ (a : ℝ) (X : ℝ × E), L (a • X) = a • L X) ∧
    (∀ X : ℝ × E, interval c (L X) = interval c X) ∧ 0 < (L (1, 0)).1

theorem boost_isFrameChange {c : ℝ} {β : E} (hβ : ‖β‖ < c) : IsFrameChange c (boost c β) := by
  refine ⟨boost_add c β, boost_smul c β, boost_interval hβ, ?_⟩
  show 0 < gam c β * (1 - ⟪β, (0 : E)⟫ / c ^ 2)
  rw [inner_zero_right, zero_div, sub_zero, mul_one]
  exact gam_pos hβ

/-- A rotation or reflection of space is a change of inertial frame. -/
theorem rotation_isFrameChange (c : ℝ) (R : E ≃ₗᵢ[ℝ] E) :
    IsFrameChange c (fun X : ℝ × E => (X.1, R X.2)) := by
  refine ⟨fun X Y => ?_, fun a X => ?_, fun X => ?_, ?_⟩
  · refine Prod.ext ?_ ?_ <;> simp
  · refine Prod.ext ?_ ?_ <;> simp
  · simp only [interval, LinearIsometryEquiv.norm_map]
  · exact one_pos

/-- Seen from a rotated frame, a body with velocity `u` has velocity `R u`. -/
theorem vel_rotation (R : E ≃ₗᵢ[ℝ] E) (u : E) :
    vel ((fun X : ℝ × E => (X.1, R X.2)) (1, u)) = R u := by
  simp [vel]

/-- A change of frame preserves the product form that goes with the interval. -/
theorem frame_form {c : ℝ} {L : ℝ × E → ℝ × E} (hL : IsFrameChange c L) (X Y : ℝ × E) :
    c ^ 2 * ((L X).1 * (L Y).1) - ⟪(L X).2, (L Y).2⟫ = c ^ 2 * (X.1 * Y.1) - ⟪X.2, Y.2⟫ := by
  obtain ⟨hadd, -, hint, -⟩ := hL
  have h1 := hint (X + Y)
  have h2 := hint X
  have h3 := hint Y
  rw [hadd] at h1
  simp only [interval, Prod.fst_add, Prod.snd_add, norm_add_sq_real] at h1 h2 h3
  linear_combination (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h2 - (1 / 2 : ℝ) * h3

/-- A change of frame keeps every body slower than `c` moving forward in time. -/
theorem frame_time_pos {c : ℝ} {L : ℝ × E → ℝ × E} (hL : IsFrameChange c L) {u : E}
    (hu : ‖u‖ < c) : 0 < (L (1, u)).1 := by
  have hc : 0 < c := lt_of_le_of_lt (norm_nonneg u) hu
  have hB := frame_form hL ((1 : ℝ), (0 : E)) ((1 : ℝ), u)
  obtain ⟨-, -, hint, h0⟩ := hL
  have I0 := hint ((1 : ℝ), (0 : E))
  have I1 := hint ((1 : ℝ), u)
  simp only [interval, norm_zero, inner_zero_left, mul_one, one_pow, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hB I0 I1
  by_contra hneg
  have hτ : (L (1, u)).1 ≤ 0 := not_lt.mp hneg
  have hu2 : ‖u‖ ^ 2 < c ^ 2 := pow_lt_pow_left₀ hu (norm_nonneg u) two_ne_zero
  have ha : ‖(L (1, 0)).2‖ < c * (L (1, 0)).1 := by
    refine lt_of_pow_lt_pow_left₀ 2 (mul_pos hc h0).le ?_
    rw [mul_pow]
    linarith [pow_pos hc 2]
  have hb : ‖(L (1, u)).2‖ < c * -(L (1, u)).1 := by
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hc.le (neg_nonneg.mpr hτ)) ?_
    rw [mul_pow, neg_sq]
    linarith
  have hab := mul_lt_mul'' ha hb (norm_nonneg _) (norm_nonneg _)
  have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (L (1, 0)).2 (L (1, u)).2)
  nlinarith [pow_pos hc 2]

/-- A change of frame carries the four-velocity of a body to the four-velocity of the same body
in the new frame, and the body is slower than `c` there too. -/
theorem frame_fourVel {c : ℝ} {L : ℝ × E → ℝ × E} (hL : IsFrameChange c L) {u : E}
    (hu : ‖u‖ < c) :
    ‖vel (L (1, u))‖ < c ∧ L (fourVel c u) = fourVel c (vel (L (1, u))) := by
  have hc : 0 < c := lt_of_le_of_lt (norm_nonneg u) hu
  have hI : c ^ 2 * (L (1, u)).1 ^ 2 - ‖(L (1, u)).2‖ ^ 2 = c ^ 2 * rho c u ^ 2 :=
    (hL.2.2.1 (1, u)).trans (interval_one hu)
  obtain ⟨h1, h2⟩ := fourVel_vel hc (frame_time_pos hL hu) (rho_pos hu) hI
  refine ⟨h1, ?_⟩
  rw [h2, ← gam_eq_inv_rho, ← hL.2.1, fourVel_eq_smul]

/-- A body slower than `c` in one frame is slower than `c` in every boosted frame. -/
theorem norm_seenFrom_lt {c : ℝ} {β u : E} (hβ : ‖β‖ < c) (hu : ‖u‖ < c) :
    ‖seenFrom c β u‖ < c :=
  (frame_fourVel (boost_isFrameChange hβ) hu).1

/-! ## 6. Conservation in collisions seen from all inertial frames -/

/-- Momentum conservation in every symmetric elastic collision of two copies of the body, seen
from every boosted frame. In the symmetric frame the two bodies come in with velocities `u` and
`-u` and leave with velocities `w` and `-w` of the same speed. Seen from the frame moving with
velocity `β` the four velocities are `seenFrom c β u`, `seenFrom c β (-u)`, `seenFrom c β w`,
`seenFrom c β (-w)`, and the total momentum before equals the total momentum after. -/
def Conserved (c : ℝ) (P : E → E) : Prop :=
  ∀ β u w : E, ‖β‖ < c → ‖u‖ < c → ‖w‖ = ‖u‖ →
    P (seenFrom c β u) + P (seenFrom c β (-u)) = P (seenFrom c β w) + P (seenFrom c β (-w))

/-- The same conservation statement over every change of inertial frame (boosts, rotations,
reflections and their products). -/
def ConservedInAllFrames (c : ℝ) (P : E → E) : Prop :=
  ∀ L : ℝ × E → ℝ × E, IsFrameChange c L → ∀ u w : E, ‖u‖ < c → ‖w‖ = ‖u‖ →
    P (vel (L (1, u))) + P (vel (L (1, -u))) = P (vel (L (1, w))) + P (vel (L (1, -w)))

/-- Conservation in all inertial frames contains conservation in the boosted frames. -/
theorem conserved_of_all_frames {c : ℝ} {P : E → E} (h : ConservedInAllFrames c P) :
    Conserved c P :=
  fun β u w hβ hu hw => h (boost c β) (boost_isFrameChange hβ) u w hu hw

theorem fourVel_frame_pair {c : ℝ} {L : ℝ × E → ℝ × E} (hL : IsFrameChange c L) {u w : E}
    (hu : ‖u‖ < c) (hw : ‖w‖ = ‖u‖) :
    fourVel c (vel (L (1, u))) + fourVel c (vel (L (1, -u))) =
      fourVel c (vel (L (1, w))) + fourVel c (vel (L (1, -w))) := by
  have hw' : ‖w‖ < c := by rw [hw]; exact hu
  have hu2 : ‖-u‖ < c := by rw [norm_neg]; exact hu
  have hw2 : ‖-w‖ < c := by rw [norm_neg]; exact hw'
  have key := congrArg L (fourVel_pair (c := c) hw)
  rwa [hL.1, hL.1, (frame_fourVel hL hu).2, (frame_fourVel hL hu2).2, (frame_fourVel hL hw').2,
    (frame_fourVel hL hw2).2] at key

/-- Converse: a momentum equal to `γ m v` at the velocities below `c` is conserved in every
symmetric elastic collision seen from every inertial frame. -/
theorem all_frames_of_formula {c : ℝ} {P : E → E} {m : ℝ}
    (h : ∀ v : E, ‖v‖ < c → P v = (gam c v * m) • v) : ConservedInAllFrames c P := by
  intro L hL u w hu hw
  have hw' : ‖w‖ < c := by rw [hw]; exact hu
  have hu2 : ‖-u‖ < c := by rw [norm_neg]; exact hu
  have hw2 : ‖-w‖ < c := by rw [norm_neg]; exact hw'
  have key := congrArg (fun X : ℝ × E => m • X.2) (fourVel_frame_pair hL hu hw)
  simp only [fourVel, Prod.snd_add, smul_add, smul_smul] at key
  rw [h _ (frame_fourVel hL hu).1, h _ (frame_fourVel hL hu2).1, h _ (frame_fourVel hL hw').1,
    h _ (frame_fourVel hL hw2).1]
  simp only [mul_comm (gam c _) m]
  exact key

/-- The vector `γ k`, for any fixed vector `k`, is conserved in the same collisions in every
inertial frame as well. -/
theorem gamma_k_all_frames (c : ℝ) (k : E) :
    ConservedInAllFrames c (fun v : E => gam c v • k) := by
  intro L hL u w hu hw
  have key := congrArg (fun X : ℝ × E => X.1 • k) (fourVel_frame_pair hL hu hw)
  simp only [fourVel, Prod.fst_add, add_smul] at key
  exact key

/-! ## 7. Conservation forces the inertia -/

theorem coeff_unique {β d : E} (hβ0 : β ≠ 0) (hd0 : d ≠ 0) (hd : ⟪β, d⟫ = 0) {a₁ a₂ b₁ b₂ : ℝ}
    (h : a₁ • d + b₁ • β = a₂ • d + b₂ • β) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hd' : ⟪d, β⟫ = 0 := by rw [real_inner_comm]; exact hd
  have h1 := congrArg (fun z : E => ⟪d, z⟫) h
  have h2 := congrArg (fun z : E => ⟪β, z⟫) h
  simp only [inner_add_right, inner_smul_right, hd', real_inner_self_eq_norm_sq, mul_zero,
    add_zero] at h1
  simp only [inner_add_right, inner_smul_right, hd, real_inner_self_eq_norm_sq, mul_zero,
    zero_add] at h2
  exact ⟨mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd0)) h1,
    mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ0)) h2⟩

/-- In the symmetric frame itself, scattering through a right angle shows that the inertia of the
body is the same for a velocity and for the opposite velocity. -/
theorem inertia_even {c : ℝ} {M : E → ℝ} (hcons : Conserved c (fun v => M v • v))
    {u f : E} (hu : ‖u‖ < c) (hu0 : u ≠ 0) (hf : ‖f‖ = 1) (huf : ⟪u, f⟫ = 0) :
    M (-u) = M u := by
  have hc : 0 < c := lt_of_le_of_lt (norm_nonneg u) hu
  have hw : ‖‖u‖ • f‖ = ‖u‖ := by rw [norm_smul, norm_norm, hf, mul_one]
  have h := hcons 0 u (‖u‖ • f) (by rw [norm_zero]; exact hc) hu hw
  simp only [seenFrom_zero] at h
  have h1 := congrArg (fun z : E => ⟪u, z⟫) h
  simp only [inner_add_right, inner_smul_right, inner_neg_right, huf, real_inner_self_eq_norm_sq,
    mul_zero, neg_zero, add_zero] at h1
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
  have h2 : (M (-u) - M u) * ‖u‖ ^ 2 = 0 := by linear_combination (-1 : ℝ) * h1
  have h3 := (mul_eq_zero.mp h2).resolve_right hn
  linarith

/-- The glancing collision of Lewis and Tolman. In the symmetric frame the two bodies have
velocities `β + d` and `-(β + d)` before and `β - d` and `-(β - d)` after, with `d` across `β`.
Seen from the frame moving with velocity `β`, the first body moves across only; momentum
conservation in that frame ties the inertia of the first body to the inertia of the second. -/
theorem collision_raw {c : ℝ} {M : E → ℝ} (hcons : Conserved c (fun v => M v • v))
    (heven : ∀ v : E, v ≠ 0 → ‖v‖ < c → M (-v) = M v)
    {β d : E} (hβ : ‖β‖ < c) (hu : ‖β + d‖ < c) (hβ0 : β ≠ 0) (hd0 : d ≠ 0) (hd : ⟪β, d⟫ = 0) :
    gam c β * M (gam c β • d) =
      (gam c β * (1 + ‖β‖ ^ 2 / c ^ 2))⁻¹ *
        M ((gam c β * (1 + ‖β‖ ^ 2 / c ^ 2))⁻¹ • (d - (2 * gam c β) • β)) := by
  have hg : 0 < gam c β := gam_pos hβ
  have hd' : ⟪β, -d⟫ = 0 := by rw [inner_neg_right, hd, neg_zero]
  have hw : ‖β + -d‖ = ‖β + d‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_add_sq_real, norm_add_sq_real, hd, hd', norm_neg]
  have h := hcons β (β + d) (β + -d) hβ hu hw
  simp only [neg_add, neg_neg, seenFrom_same hβ hd, seenFrom_same hβ hd', seenFrom_opp hβ hd,
    seenFrom_opp hβ hd'] at h
  have hgd0 : gam c β • d ≠ 0 := smul_ne_zero hg.ne' hd0
  have hgd : ‖gam c β • d‖ < c := by
    have h1 := norm_seenFrom_lt hβ hu
    rwa [seenFrom_same hβ hd] at h1
  have he : M (gam c β • -d) = M (gam c β • d) := by
    rw [smul_neg]; exact heven _ hgd0 hgd
  rw [he] at h
  generalize hK : (gam c β * (1 + ‖β‖ ^ 2 / c ^ 2))⁻¹ = K at h ⊢
  have hK0 : K ≠ 0 := by rw [← hK]; positivity
  have h' : (gam c β * M (gam c β • d) + gam c β * M (gam c β • d)
        - K * M (K • (d - (2 * gam c β) • β)) - K * M (K • (-d - (2 * gam c β) • β))) • d
      + (K * (2 * gam c β) * (M (K • (d - (2 * gam c β) • β))
        - M (K • (-d - (2 * gam c β) • β)))) • β = (0 : ℝ) • d + (0 : ℝ) • β := by
    linear_combination (norm := module) h
  obtain ⟨h1, h2⟩ := coeff_unique hβ0 hd0 hd h'
  have h3 : M (K • (d - (2 * gam c β) • β)) - M (K • (-d - (2 * gam c β) • β)) = 0 := by
    rcases mul_eq_zero.mp h2 with h4 | h4
    · exact absurd h4 (mul_ne_zero hK0 (mul_ne_zero two_ne_zero hg.ne'))
    · exact h4
  have h5 : M (K • (-d - (2 * gam c β) • β)) = M (K • (d - (2 * gam c β) • β)) := by linarith
  rw [h5] at h1
  linarith

/-- The same collision in the variables of the frame in which the first body moves across only,
with velocity `a`: the second body then has velocity `-(2 / (1 + r)) β + ((1 - r) / (1 + r)) a`
with `r = |β|^2 / c^2`. -/
theorem collision_lab {c : ℝ} {M : E → ℝ} (hcons : Conserved c (fun v => M v • v))
    (heven : ∀ v : E, v ≠ 0 → ‖v‖ < c → M (-v) = M v)
    {β a : E} (hβ : ‖β‖ < c) (ha : ‖a‖ < c) (hβ0 : β ≠ 0) (ha0 : a ≠ 0) (hβa : ⟪β, a⟫ = 0) :
    M a = (1 - ‖β‖ ^ 2 / c ^ 2) / (1 + ‖β‖ ^ 2 / c ^ 2) *
      M ((-(2 / (1 + ‖β‖ ^ 2 / c ^ 2))) • β +
        ((1 - ‖β‖ ^ 2 / c ^ 2) / (1 + ‖β‖ ^ 2 / c ^ 2)) • a) := by
  have hc : 0 < c := lt_of_le_of_lt (norm_nonneg β) hβ
  have hg : gam c β ≠ 0 := (gam_pos hβ).ne'
  have hr : 0 < 1 - ‖β‖ ^ 2 / c ^ 2 := one_sub_pos hβ
  have hgi : (gam c β ^ 2)⁻¹ = 1 - ‖β‖ ^ 2 / c ^ 2 :=
    (eq_inv_of_mul_eq_one_right (gam_sq_mul hβ)).symm
  have hd : ⟪β, (gam c β)⁻¹ • a⟫ = 0 := by rw [inner_smul_right, hβa, mul_zero]
  have hd0 : (gam c β)⁻¹ • a ≠ 0 := smul_ne_zero (inv_ne_zero hg) ha0
  have hu : ‖β + (gam c β)⁻¹ • a‖ < c := by
    refine lt_of_pow_lt_pow_left₀ 2 hc.le ?_
    have ha2 : ‖a‖ ^ 2 < c ^ 2 := pow_lt_pow_left₀ ha (norm_nonneg a) two_ne_zero
    have hrc : ‖β‖ ^ 2 / c ^ 2 * c ^ 2 = ‖β‖ ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hc.ne')
    rw [norm_add_sq_real, hd, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs,
      hgi]
    nlinarith [mul_pos hr (sub_pos.mpr ha2), hrc]
  have h := collision_raw hcons heven hβ hu hβ0 hd0 hd
  rw [smul_smul, mul_inv_cancel₀ hg, one_smul] at h
  have hs1 : (gam c β * (1 + ‖β‖ ^ 2 / c ^ 2))⁻¹ * (gam c β)⁻¹ =
      (1 - ‖β‖ ^ 2 / c ^ 2) / (1 + ‖β‖ ^ 2 / c ^ 2) :=
    calc (gam c β * (1 + ‖β‖ ^ 2 / c ^ 2))⁻¹ * (gam c β)⁻¹
        = (gam c β ^ 2)⁻¹ * (1 + ‖β‖ ^ 2 / c ^ 2)⁻¹ := by rw [mul_inv]; ring
      _ = (1 - ‖β‖ ^ 2 / c ^ 2) / (1 + ‖β‖ ^ 2 / c ^ 2) := by
          rw [hgi]
          exact (div_eq_mul_inv _ _).symm
  have hs2 : (gam c β * (1 + ‖β‖ ^ 2 / c ^ 2))⁻¹ * (2 * gam c β) =
      2 / (1 + ‖β‖ ^ 2 / c ^ 2) :=
    calc (gam c β * (1 + ‖β‖ ^ 2 / c ^ 2))⁻¹ * (2 * gam c β)
        = ((gam c β)⁻¹ * gam c β) * (2 * (1 + ‖β‖ ^ 2 / c ^ 2)⁻¹) := by rw [mul_inv]; ring
      _ = 2 / (1 + ‖β‖ ^ 2 / c ^ 2) := by
          rw [inv_mul_cancel₀ hg, one_mul]
          exact (div_eq_mul_inv _ _).symm
  have hv : (gam c β * (1 + ‖β‖ ^ 2 / c ^ 2))⁻¹ • ((gam c β)⁻¹ • a - (2 * gam c β) • β) =
      (-(2 / (1 + ‖β‖ ^ 2 / c ^ 2))) • β +
        ((1 - ‖β‖ ^ 2 / c ^ 2) / (1 + ‖β‖ ^ 2 / c ^ 2)) • a := by
    rw [smul_sub, smul_smul, smul_smul, hs1, hs2]
    module
  rw [hv] at h
  calc M a = (gam c β)⁻¹ * (gam c β * M a) := by
        rw [← mul_assoc, inv_mul_cancel₀ hg, one_mul]
    _ = ((gam c β * (1 + ‖β‖ ^ 2 / c ^ 2))⁻¹ * (gam c β)⁻¹) *
          M ((-(2 / (1 + ‖β‖ ^ 2 / c ^ 2))) • β +
            ((1 - ‖β‖ ^ 2 / c ^ 2) / (1 + ‖β‖ ^ 2 / c ^ 2)) • a) := by
        rw [h]; ring
    _ = _ := by rw [hs1]

/-- The collision relation for an arbitrary pair of perpendicular velocities `x` and `a`: the body
moving with velocity `a` and the body moving with velocity `x + sqrt (1 - |x|^2 / c^2) a` are the
two bodies of one glancing collision seen from a suitable frame. -/
theorem inertia_step {c : ℝ} {M : E → ℝ} (hcons : Conserved c (fun v => M v • v))
    (heven : ∀ v : E, v ≠ 0 → ‖v‖ < c → M (-v) = M v)
    {x a : E} (hx : ‖x‖ < c) (ha : ‖a‖ < c) (hx0 : x ≠ 0) (ha0 : a ≠ 0) (hxa : ⟪x, a⟫ = 0) :
    M a = rho c x * M (x + rho c x • a) := by
  have hc : 0 < c := lt_of_le_of_lt (norm_nonneg x) hx
  have hρ : 0 < rho c x := rho_pos hx
  have hρ2 : rho c x ^ 2 = 1 - ‖x‖ ^ 2 / c ^ 2 := rho_sq hx
  have h1 : 1 + rho c x ≠ 0 := by positivity
  have hβn : ‖(-(1 + rho c x)⁻¹) • x‖ ^ 2 / c ^ 2 = (1 - rho c x) / (1 + rho c x) := by
    have hx2 : ‖x‖ ^ 2 / c ^ 2 = 1 - rho c x ^ 2 := by linarith
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_div_assoc, hx2]
    field_simp
    ring
  have hβ : ‖(-(1 + rho c x)⁻¹) • x‖ < c := by
    refine lt_of_pow_lt_pow_left₀ 2 hc.le ?_
    have h2 : (1 - rho c x) / (1 + rho c x) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    rw [← hβn, div_lt_one (pow_pos hc 2)] at h2
    exact h2
  have hβ0 : (-(1 + rho c x)⁻¹) • x ≠ 0 := smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero h1)) hx0
  have hβa : ⟪(-(1 + rho c x)⁻¹) • x, a⟫ = 0 := by rw [real_inner_smul_left, hxa, mul_zero]
  have h := collision_lab hcons heven hβ ha hβ0 ha0 hβa
  have hA : 1 + (1 - rho c x) / (1 + rho c x) = 2 / (1 + rho c x) := by
    field_simp
    ring
  have hB : 1 - (1 - rho c x) / (1 + rho c x) = 2 * rho c x / (1 + rho c x) := by
    field_simp
    ring
  have e1 : 2 * rho c x / (1 + rho c x) / (2 / (1 + rho c x)) = rho c x := by
    field_simp
  have e2 : 2 / (2 / (1 + rho c x)) = 1 + rho c x := by
    field_simp
  rw [hβn, hA, hB, e1, e2, smul_smul, neg_mul_neg, mul_inv_cancel₀ h1, one_smul] at h
  exact h

theorem rho_add_perp {c : ℝ} {x a : E} (hx : ‖x‖ < c) (ha : ‖a‖ < c) (hxa : ⟪x, a⟫ = 0) :
    rho c (x + rho c x • a) = rho c x * rho c a := by
  have hn : ‖x + rho c x • a‖ ^ 2 = ‖x‖ ^ 2 + rho c x ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_add_smul_sq, real_inner_comm x a, hxa]
    ring
  have h1 : 1 - ‖x + rho c x • a‖ ^ 2 / c ^ 2 = (rho c x * rho c a) ^ 2 := by
    rw [hn]
    linear_combination (-1 : ℝ) * rho_sq hx - rho c x ^ 2 * rho_sq ha
  show Real.sqrt (1 - ‖x + rho c x • a‖ ^ 2 / c ^ 2) = rho c x * rho c a
  rw [h1, Real.sqrt_sq (mul_nonneg (rho_pos hx).le (rho_pos ha).le)]

/-- The inertia of the body at velocity `v`, divided by the Lorentz factor of `v`. -/
noncomputable def reduced (c : ℝ) (M : E → ℝ) (v : E) : ℝ := M v * rho c v

theorem reduced_step {c : ℝ} {M : E → ℝ} (hcons : Conserved c (fun v => M v • v))
    (heven : ∀ v : E, v ≠ 0 → ‖v‖ < c → M (-v) = M v)
    {x a : E} (hx : ‖x‖ < c) (ha : ‖a‖ < c) (hx0 : x ≠ 0) (ha0 : a ≠ 0) (hxa : ⟪x, a⟫ = 0) :
    reduced c M a = reduced c M (x + rho c x • a) := by
  have h := inertia_step hcons heven hx ha hx0 ha0 hxa
  rw [reduced, reduced, rho_add_perp hx ha hxa, h]
  ring

theorem rho_smul_eq {c : ℝ} {t : E} (ht : ‖t‖ < c) {σ τ : ℝ} (hτ : 0 ≤ τ)
    (h : σ ^ 2 * (1 - rho c t ^ 2) = 1 - τ ^ 2) : rho c (σ • t) = τ := by
  have h1 : 1 - ‖σ • t‖ ^ 2 / c ^ 2 = τ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linear_combination (-1 : ℝ) * h - σ ^ 2 * rho_sq ht
  show Real.sqrt (1 - ‖σ • t‖ ^ 2 / c ^ 2) = τ
  rw [h1, Real.sqrt_sq hτ]

theorem norm_smul_lt {c : ℝ} {t : E} (ht : ‖t‖ < c) {σ τ : ℝ} (hτ : 0 < τ)
    (h : σ ^ 2 * (1 - rho c t ^ 2) = 1 - τ ^ 2) : ‖σ • t‖ < c := by
  have hc : 0 < c := lt_of_le_of_lt (norm_nonneg t) ht
  refine lt_of_pow_lt_pow_left₀ 2 hc.le ?_
  have hrc : ‖t‖ ^ 2 / c ^ 2 * c ^ 2 = ‖t‖ ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hc.ne')
  have h2 := rho_sq ht
  have key : σ ^ 2 * ‖t‖ ^ 2 = c ^ 2 * (1 - τ ^ 2) := by
    linear_combination c ^ 2 * h - σ ^ 2 * hrc + c ^ 2 * σ ^ 2 * h2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, key]
  nlinarith [mul_pos (pow_pos hc 2) (pow_pos hτ 2)]

/-- Two perpendicular velocities carry the same reduced inertia. -/
theorem reduced_perp {c : ℝ} {M : E → ℝ} (hcons : Conserved c (fun v => M v • v))
    (heven : ∀ v : E, v ≠ 0 → ‖v‖ < c → M (-v) = M v)
    {s t : E} (hs : ‖s‖ < c) (ht : ‖t‖ < c) (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hst : ⟪s, t⟫ = 0) :
    reduced c M s = reduced c M t := by
  have hp : 0 < rho c s := rho_pos hs
  have hq : 0 < rho c t := rho_pos ht
  have hq1 : rho c t ^ 2 ≤ 1 := by
    have h1 := div_nonneg (sq_nonneg ‖t‖) (sq_nonneg c)
    rw [rho_sq ht]
    linarith
  have hR : 0 < rho c s ^ 2 + rho c t ^ 2 - rho c s ^ 2 * rho c t ^ 2 := by
    nlinarith [pow_pos hq 2, mul_nonneg (pow_pos hp 2).le (sub_nonneg.mpr hq1)]
  obtain ⟨R, hR0, hR2⟩ : ∃ R : ℝ, 0 < R ∧
      R ^ 2 = rho c s ^ 2 + rho c t ^ 2 - rho c s ^ 2 * rho c t ^ 2 :=
    ⟨Real.sqrt _, Real.sqrt_pos.mpr hR, Real.sq_sqrt hR.le⟩
  have hσ : 0 < rho c s / R := div_pos hp hR0
  have hτ : 0 < rho c t / R := div_pos hq hR0
  have e1 : (rho c s / R) ^ 2 * (1 - rho c t ^ 2) = 1 - (rho c t / R) ^ 2 := by
    field_simp
    linarith
  have e2 : (rho c t / R) ^ 2 * (1 - rho c s ^ 2) = 1 - (rho c s / R) ^ 2 := by
    field_simp
    linarith
  have hx : ‖(rho c s / R) • t‖ < c := norm_smul_lt ht hτ e1
  have hy : ‖(rho c t / R) • s‖ < c := norm_smul_lt hs hσ e2
  have hρx : rho c ((rho c s / R) • t) = rho c t / R := rho_smul_eq ht hτ.le e1
  have hρy : rho c ((rho c t / R) • s) = rho c s / R := rho_smul_eq hs hσ.le e2
  have hts : ⟪t, s⟫ = 0 := by rw [real_inner_comm]; exact hst
  have h1 := reduced_step hcons heven hx hs (smul_ne_zero hσ.ne' ht0) hs0
    (by rw [real_inner_smul_left, hts, mul_zero])
  have h2 := reduced_step hcons heven hy ht (smul_ne_zero hτ.ne' hs0) ht0
    (by rw [real_inner_smul_left, hst, mul_zero])
  rw [hρx] at h1
  rw [hρy, add_comm] at h2
  rw [h1, h2]

theorem exists_unit_perp (hE : ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0) (v : E) :
    ∃ f : E, ‖f‖ = 1 ∧ ⟪v, f⟫ = 0 := by
  obtain ⟨e₁, e₂, h1, h2, h12⟩ := hE
  by_cases h : ⟪v, e₁⟫ = 0
  · exact ⟨e₁, h1, h⟩
  · have hw : ⟪v, e₂⟫ • e₁ - ⟪v, e₁⟫ • e₂ ≠ 0 := by
      intro h0
      have h3 := congrArg (fun z : E => ⟪z, e₂⟫) h0
      simp only [inner_sub_left, real_inner_smul_left, h12, real_inner_self_eq_norm_sq, h2,
        mul_zero, one_pow, mul_one, zero_sub, inner_zero_left, neg_eq_zero] at h3
      exact h h3
    refine ⟨(‖⟪v, e₂⟫ • e₁ - ⟪v, e₁⟫ • e₂‖)⁻¹ • (⟪v, e₂⟫ • e₁ - ⟪v, e₁⟫ • e₂), ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    · rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]
      ring

theorem exists_slow_perp {c : ℝ} (hc : 0 < c)
    (hE : ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0) (s : E) :
    ∃ u : E, ‖u‖ < c ∧ u ≠ 0 ∧ ⟪s, u⟫ = 0 := by
  obtain ⟨f, hf, hsf⟩ := exists_unit_perp hE s
  have hc2 : (0 : ℝ) < c / 2 := by positivity
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, norm_zero] at hf
    exact zero_ne_one hf
  refine ⟨(c / 2) • f, ?_, smul_ne_zero hc2.ne' hf0, ?_⟩
  · rw [norm_smul, hf, mul_one, Real.norm_eq_abs, abs_of_pos hc2]
    linarith
  · rw [inner_smul_right, hsf, mul_zero]

theorem exists_split {s : E} (hs0 : s ≠ 0) (t : E) :
    ∃ (α : ℝ) (y : E), t = α • s + y ∧ ⟪s, y⟫ = 0 ∧ ⟪s, t⟫ = α * ‖s‖ ^ 2 := by
  have hn : ‖s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hs0)
  refine ⟨⟪s, t⟫ / ‖s‖ ^ 2, t - (⟪s, t⟫ / ‖s‖ ^ 2) • s, ?_, ?_, ?_⟩
  · rw [add_sub_cancel]
  · rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn,
      sub_self]
  · rw [div_mul_cancel₀ _ hn]

/-- The reduced inertia is the same at all nonzero velocities below `c`. -/
theorem reduced_const {c : ℝ} (hE : ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0)
    {M : E → ℝ} (hcons : Conserved c (fun v => M v • v))
    {s t : E} (hs : ‖s‖ < c) (ht : ‖t‖ < c) (hs0 : s ≠ 0) (ht0 : t ≠ 0) :
    reduced c M s = reduced c M t := by
  have hc : 0 < c := lt_of_le_of_lt (norm_nonneg s) hs
  have heven : ∀ v : E, v ≠ 0 → ‖v‖ < c → M (-v) = M v := by
    intro v hv0 hv
    obtain ⟨f, hf, hvf⟩ := exists_unit_perp hE v
    exact inertia_even hcons hv hv0 hf hvf
  obtain ⟨α, y, rfl, hsy, hst⟩ := exists_split hs0 t
  by_cases h0 : ⟪s, α • s + y⟫ = 0
  · exact reduced_perp hcons heven hs ht hs0 ht0 h0
  · have hα : α ≠ 0 := by
      intro h
      apply h0
      rw [hst, h, zero_mul]
    by_cases hy : y = 0
    · obtain ⟨u, hu, hu0, hsu⟩ := exists_slow_perp hc hE s
      have htu : ⟪α • s + y, u⟫ = 0 := by
        rw [hy, add_zero, real_inner_smul_left, hsu, mul_zero]
      rw [reduced_perp hcons heven hs hu hs0 hu0 hsu, reduced_perp hcons heven ht hu ht0 hu0 htu]
    · have hxy : ⟪α • s, y⟫ = 0 := by rw [real_inner_smul_left, hsy, mul_zero]
      have hpy : ‖α • s + y‖ ^ 2 = ‖α • s‖ ^ 2 + ‖y‖ ^ 2 := by
        rw [norm_add_sq_real, hxy, mul_zero, add_zero]
      have ht2 : ‖α • s + y‖ ^ 2 < c ^ 2 := pow_lt_pow_left₀ ht (norm_nonneg _) two_ne_zero
      have hx : ‖α • s‖ < c := by
        refine lt_of_pow_lt_pow_left₀ 2 hc.le ?_
        linarith [sq_nonneg ‖y‖]
      have hx0 : α • s ≠ 0 := smul_ne_zero hα hs0
      have hρ : 0 < rho c (α • s) := rho_pos hx
      have hρc : rho c (α • s) ^ 2 * c ^ 2 = c ^ 2 - ‖α • s‖ ^ 2 := by
        have hrc : ‖α • s‖ ^ 2 / c ^ 2 * c ^ 2 = ‖α • s‖ ^ 2 :=
          div_mul_cancel₀ _ (pow_ne_zero 2 hc.ne')
        rw [rho_sq hx]
        linear_combination (-1 : ℝ) * hrc
      have ha : ‖(rho c (α • s))⁻¹ • y‖ < c := by
        refine lt_of_pow_lt_pow_left₀ 2 hc.le ?_
        rw [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs,
          inv_mul_lt_iff₀ (pow_pos hρ 2)]
        linarith
      have ha0 : (rho c (α • s))⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero hρ.ne') hy
      have hxa : ⟪α • s, (rho c (α • s))⁻¹ • y⟫ = 0 := by rw [inner_smul_right, hxy, mul_zero]
      have hsa : ⟪s, (rho c (α • s))⁻¹ • y⟫ = 0 := by rw [inner_smul_right, hsy, mul_zero]
      have h1 := reduced_step hcons heven hx ha hx0 ha0 hxa
      rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul] at h1
      exact (reduced_perp hcons heven hs ha hs0 ha0 hsa).trans h1

/-- **Conservation forces the inertia.** Let the momentum of a body moving with velocity `v` be
`M v • v`, with `M` an arbitrary real function of the velocity. If this momentum is conserved in
every symmetric elastic collision seen from every inertial frame, then there is a constant `m`
with `M v = γ(v) m` at every nonzero velocity below `c`. -/
theorem inertia_forced {c : ℝ} (hE : ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0)
    {M : E → ℝ} (hcons : Conserved c (fun v => M v • v)) :
    ∃ m : ℝ, ∀ v : E, v ≠ 0 → ‖v‖ < c → M v = gam c v * m := by
  by_cases hc : 0 < c
  · obtain ⟨u, hu, hu0, -⟩ := exists_slow_perp hc hE (0 : E)
    refine ⟨reduced c M u, fun v hv0 hv => ?_⟩
    have hρ : rho c v ≠ 0 := (rho_pos hv).ne'
    rw [← reduced_const hE hcons hv hu hv0 hu0, reduced, gam_eq_inv_rho]
    field_simp
  · exact ⟨0, fun v _ hv => absurd (lt_of_le_of_lt (norm_nonneg v) hv) hc⟩

/-! ## 8. The momentum law -/

/-- Conservation only concerns the velocities below `c`. -/
theorem conserved_congr {c : ℝ} {P Q : E → E} (h : ∀ v : E, ‖v‖ < c → P v = Q v)
    (hP : Conserved c P) : Conserved c Q := by
  intro β u w hβ hu hw
  have hw' : ‖w‖ < c := by rw [hw]; exact hu
  have hu2 : ‖-u‖ < c := by rw [norm_neg]; exact hu
  have hw2 : ‖-w‖ < c := by rw [norm_neg]; exact hw'
  rw [← h _ (norm_seenFrom_lt hβ hu), ← h _ (norm_seenFrom_lt hβ hu2),
    ← h _ (norm_seenFrom_lt hβ hw'), ← h _ (norm_seenFrom_lt hβ hw2)]
  exact hP β u w hβ hu hw

/-- **The momentum of a body is `γ m v`.** Let `P v` be the momentum of the body when its velocity
is `v`, a vector along the velocity (`hdir`; no other property of `P` is assumed: no continuity,
no dependence on the speed alone, no value at low speed). If `P` is conserved in every symmetric
elastic collision seen from every boosted frame, then there is a constant `m` with
`P v = γ(v) m v` at every velocity below `c`. -/
theorem momentum_forced {c : ℝ} (hE : ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0)
    {P : E → E} (hdir : ∀ v : E, ‖v‖ < c → ∃ μ : ℝ, P v = μ • v) (hcons : Conserved c P) :
    ∃ m : ℝ, ∀ v : E, ‖v‖ < c → P v = (gam c v * m) • v := by
  choose M hM using hdir
  have hcons' : Conserved c (fun v : E => (if h : ‖v‖ < c then M v h else 0) • v) := by
    refine conserved_congr (fun v hv => ?_) hcons
    show P v = (if h : ‖v‖ < c then M v h else 0) • v
    rw [dif_pos hv]
    exact hM v hv
  obtain ⟨m, hm⟩ := inertia_forced hE hcons'
  refine ⟨m, fun v hv => ?_⟩
  by_cases hv0 : v = 0
  · subst hv0
    rw [hM 0 hv, smul_zero, smul_zero]
  · have h1 : (if h : ‖v‖ < c then M v h else 0) = gam c v * m := hm v hv0 hv
    rw [dif_pos hv] at h1
    rw [hM v hv, h1]

/-- The constant in `P v = γ m v` is determined by the law. -/
theorem mass_unique {c : ℝ} {u : E} (hu : ‖u‖ < c) (hu0 : u ≠ 0) {P : E → E} {m m' : ℝ}
    (h : ∀ v : E, ‖v‖ < c → P v = (gam c v * m) • v)
    (h' : ∀ v : E, ‖v‖ < c → P v = (gam c v * m') • v) : m = m' := by
  have h1 : (gam c u * m) • u = (gam c u * m') • u := by rw [← h u hu, ← h' u hu]
  have h2 : gam c u * m = gam c u * m' := smul_left_injective ℝ hu0 h1
  exact mul_left_cancel₀ (gam_pos hu).ne' h2

/-- **S-0043, derivation.** Conservation of momentum in collisions seen from all inertial frames
forces `p = γ m v`, with exactly one constant `m`. -/
theorem relativistic_momentum {c : ℝ} (hc : 0 < c)
    (hE : ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0)
    {P : E → E} (hdir : ∀ v : E, ‖v‖ < c → ∃ μ : ℝ, P v = μ • v) (hcons : Conserved c P) :
    ∃! m : ℝ, ∀ v : E, ‖v‖ < c → P v = (gam c v * m) • v := by
  obtain ⟨m, hm⟩ := momentum_forced hE hdir hcons
  obtain ⟨u, hu, hu0, -⟩ := exists_slow_perp hc hE (0 : E)
  exact ⟨m, hm, fun m' hm' => mass_unique hu hu0 hm' hm⟩

/-- **S-0043, both directions, over every inertial frame.** A momentum law points along the
velocity and is conserved in every symmetric elastic collision seen from every inertial frame
exactly when it is `γ m v` for a constant `m`. -/
theorem conserved_in_all_frames_iff {c : ℝ}
    (hE : ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0) {P : E → E} :
    ((∀ v : E, ‖v‖ < c → ∃ μ : ℝ, P v = μ • v) ∧ ConservedInAllFrames c P) ↔
      ∃ m : ℝ, ∀ v : E, ‖v‖ < c → P v = (gam c v * m) • v := by
  constructor
  · rintro ⟨hdir, h⟩
    exact momentum_forced hE hdir (conserved_of_all_frames h)
  · rintro ⟨m, hm⟩
    exact ⟨fun v hv => ⟨gam c v * m, hm v hv⟩, all_frames_of_formula hm⟩

/-- The same equivalence with the boosted frames only. -/
theorem conserved_iff {c : ℝ} (hE : ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0)
    {P : E → E} :
    ((∀ v : E, ‖v‖ < c → ∃ μ : ℝ, P v = μ • v) ∧ Conserved c P) ↔
      ∃ m : ℝ, ∀ v : E, ‖v‖ < c → P v = (gam c v * m) • v := by
  constructor
  · rintro ⟨hdir, h⟩
    exact momentum_forced hE hdir h
  · rintro ⟨m, hm⟩
    exact ⟨fun v hv => ⟨gam c v * m, hm v hv⟩, conserved_of_all_frames (all_frames_of_formula hm)⟩

/-- **The constant `m` is the mass.** At low speed the momentum `γ m v` is `m v` up to a term
that is negligible against `v`: the constant is the Newtonian inertia of the body. Nothing about
low speeds was assumed to obtain the law. -/
theorem newtonian_limit {c : ℝ} (hc : 0 < c) {P : E → E} {m : ℝ}
    (hP : ∀ v : E, ‖v‖ < c → P v = (gam c v * m) • v) :
    (fun v : E => P v - m • v) =o[nhds (0 : E)] (fun v : E => v) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 : ∀ᶠ v : E in nhds 0, ‖v‖ < c := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with v hv
    exact mem_ball_zero_iff.mp hv
  have ht : Filter.Tendsto (fun v : E => (gam c v - 1) * m) (nhds 0) (nhds 0) := by
    have h := ((tendsto_gam (E := E) c).sub_const 1).mul_const m
    rwa [sub_self, zero_mul] at h
  have h2 : ∀ᶠ v : E in nhds 0, |(gam c v - 1) * m| ≤ ε := by
    filter_upwards [ht.eventually (Metric.closedBall_mem_nhds (0 : ℝ) hε)] with v hv
    rwa [Real.dist_eq, sub_zero] at hv
  filter_upwards [h1, h2] with v hv1 hv2
  have h3 : (gam c v * m) • v - m • v = ((gam c v - 1) * m) • v := by module
  rw [hP v hv1, h3, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hv2 (norm_nonneg v)

/-! ## 9. The direction of the momentum and the frames that differ by a rotation -/

/-- The momentum law is the same in every frame turned by a proper rotation `R`: the body whose
velocity is `R v` has the momentum `R (P v)`. Only the velocities below `c` enter. -/
def RotationCovariant (c : ℝ) (P : E → E) : Prop :=
  ∀ R : E ≃ₗᵢ[ℝ] E, LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1 →
    ∀ v : E, ‖v‖ < c → P (R v) = R (P v)

/-- The law `γ m v` is the same in every rotated or reflected frame. -/
theorem isotropic_of_formula {c : ℝ} {P : E → E} {m : ℝ}
    (h : ∀ v : E, ‖v‖ < c → P v = (gam c v * m) • v) (R : E ≃ₗᵢ[ℝ] E) (v : E) (hv : ‖v‖ < c) :
    P (R v) = R (P v) := by
  have hRv : ‖R v‖ < c := by rw [LinearIsometryEquiv.norm_map]; exact hv
  have hg : gam c (R v) = gam c v := by rw [gam, gam, LinearIsometryEquiv.norm_map]
  rw [h v hv, h (R v) hRv, hg, map_smul]

/-- In particular it is the same in every frame turned by a proper rotation. -/
theorem rotationCovariant_of_formula {c : ℝ} {P : E → E} {m : ℝ}
    (h : ∀ v : E, ‖v‖ < c → P v = (gam c v * m) • v) : RotationCovariant c P :=
  fun R _ => isotropic_of_formula h R

/-- A momentum law that is the same in every rotated or reflected frame points along the
velocity. -/
theorem along_velocity_of_isotropic {c : ℝ} {P : E → E}
    (hiso : ∀ (R : E ≃ₗᵢ[ℝ] E) (v : E), ‖v‖ < c → P (R v) = R (P v)) (v : E) (hv : ‖v‖ < c) :
    ∃ μ : ℝ, P v = μ • v := by
  have h := hiso (ℝ ∙ v).reflection v hv
  rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self v)] at h
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.reflection_eq_self_iff (P v)).mp h.symm)
  exact ⟨μ, hμ.symm⟩

/-- **S-0043 for a law that is the same in every inertial frame.** If the momentum law is the same
in every rotated or reflected frame and momentum is conserved in every symmetric elastic collision
seen from every boosted frame, then `p = γ m v`. -/
theorem relativistic_momentum_of_isotropic {c : ℝ} (hc : 0 < c)
    (hE : ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0) {P : E → E}
    (hiso : ∀ (R : E ≃ₗᵢ[ℝ] E) (v : E), ‖v‖ < c → P (R v) = R (P v)) (hcons : Conserved c P) :
    ∃! m : ℝ, ∀ v : E, ‖v‖ < c → P v = (gam c v * m) • v :=
  relativistic_momentum hc hE (along_velocity_of_isotropic hiso) hcons

/-- The direction clause cannot be dropped: for a fixed nonzero vector `k` the vector `γ(v) k` is
conserved in every symmetric elastic collision seen from every inertial frame, and it is not
`γ m v` for any `m`. Conservation alone therefore singles out no direction; the momentum is the
conserved vector that points along the motion. -/
theorem direction_clause_needed {c : ℝ} (hc : 0 < c) {k : E} (hk : k ≠ 0) :
    ConservedInAllFrames c (fun v : E => gam c v • k) ∧
      ¬ ∃ m : ℝ, ∀ v : E, ‖v‖ < c → gam c v • k = (gam c v * m) • v := by
  refine ⟨gamma_k_all_frames c k, ?_⟩
  rintro ⟨m, hm⟩
  have h := hm 0 (by rw [norm_zero]; exact hc)
  rw [gam_zero, one_smul, smul_zero] at h
  exact hk h

/-! ## 10. Physical space

Physical space is a real inner product space of dimension three. Nothing else about it is used,
so the statements below hold for `EuclideanSpace ℝ (Fin 3)` and for every other model of it. -/

/-- A space of dimension at least two has two perpendicular directions. -/
theorem exists_two_directions (h2 : 2 ≤ Module.finrank ℝ E) :
    ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 := by
  haveI : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h0 : 0 < Module.finrank ℝ E := by omega
  have h1 : 1 < Module.finrank ℝ E := by omega
  have hne : (⟨0, h0⟩ : Fin (Module.finrank ℝ E)) ≠ ⟨1, h1⟩ := by
    intro h
    exact zero_ne_one (Fin.mk.inj h)
  exact ⟨stdOrthonormalBasis ℝ E ⟨0, h0⟩, stdOrthonormalBasis ℝ E ⟨1, h1⟩,
    (stdOrthonormalBasis ℝ E).orthonormal.1 _, (stdOrthonormalBasis ℝ E).orthonormal.1 _,
    (stdOrthonormalBasis ℝ E).orthonormal.2 hne⟩

/-- In three-dimensional space the half turn about any axis is a proper rotation, so a momentum
law that is the same in every frame turned by a proper rotation points along the velocity. -/
theorem along_velocity_of_rotations {c : ℝ} (h3 : Module.finrank ℝ E = 3) {P : E → E}
    (hrot : RotationCovariant c P) (v : E) (hv : ‖v‖ < c) : ∃ μ : ℝ, P v = μ • v := by
  haveI : Fact (Module.finrank ℝ E = 2 + 1) := ⟨h3⟩
  have hturn : ∀ w : E, w ≠ 0 →
      ∀ z : E, ‖z‖ < c → P ((ℝ ∙ w).reflection z) = (ℝ ∙ w).reflection (P z) := by
    intro w hw
    refine hrot _ ?_
    rw [Submodule.det_reflection, Submodule.finrank_orthogonal_span_singleton (n := 2) hw]
    norm_num
  by_cases hv0 : v = 0
  · subst hv0
    obtain ⟨e₁, e₂, h1, h2, h12⟩ := exists_two_directions (E := E) (by omega)
    have he1 : e₁ ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have he2 : e₂ ≠ 0 := by
      intro h
      rw [h, norm_zero] at h2
      exact zero_ne_one h2
    have ha := hturn e₁ he1 0 hv
    have hb := hturn e₂ he2 0 hv
    rw [map_zero] at ha hb
    obtain ⟨a, ha'⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.reflection_eq_self_iff (P 0)).mp ha.symm)
    obtain ⟨b, hb'⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.reflection_eq_self_iff (P 0)).mp hb.symm)
    have h := congrArg (fun z : E => ⟪e₁, z⟫) (ha'.trans hb'.symm)
    simp only [inner_smul_right, real_inner_self_eq_norm_sq, h1, h12, one_pow, mul_one,
      mul_zero] at h
    refine ⟨0, ?_⟩
    rw [← ha', h, zero_smul, zero_smul]
  · have h := hturn v hv0 v hv
    rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self v)] at h
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.reflection_eq_self_iff (P v)).mp h.symm)
    exact ⟨μ, hμ.symm⟩

/-- **S-0043 in physical space.** Let `P v` be the momentum of a body moving with velocity `v` in
three-dimensional space, with limiting speed `c`. Suppose the law is the same in every inertial
frame: it is the same in every frame turned by a proper rotation (`hrot`), and momentum is
conserved in every symmetric elastic collision seen from every boosted frame (`hcons`). Then
there is exactly one constant `m`, the mass of the body, with `P v = γ(v) m v` at every velocity
below `c`. -/
theorem relativistic_momentum_space {c : ℝ} (hc : 0 < c) (h3 : Module.finrank ℝ E = 3)
    {P : E → E} (hrot : RotationCovariant c P) (hcons : Conserved c P) :
    ∃! m : ℝ, ∀ v : E, ‖v‖ < c → P v = (gam c v * m) • v :=
  relativistic_momentum hc (exists_two_directions (by omega))
    (along_velocity_of_rotations h3 hrot) hcons

/-- **S-0043 in physical space, both directions, over every inertial frame.** For an arbitrary
function `P` from velocities to vectors in three-dimensional space: the law `P` is the same in
every frame turned by a proper rotation and is conserved in every symmetric elastic collision
seen from every inertial frame, if and only if `P v = γ(v) m v` at every velocity below `c` for a
constant `m`. -/
theorem relativistic_momentum_space_iff {c : ℝ} (h3 : Module.finrank ℝ E = 3) {P : E → E} :
    (RotationCovariant c P ∧ ConservedInAllFrames c P) ↔
      ∃ m : ℝ, ∀ v : E, ‖v‖ < c → P v = (gam c v * m) • v := by
  constructor
  · rintro ⟨hrot, h⟩
    exact momentum_forced (exists_two_directions (by omega))
      (along_velocity_of_rotations h3 hrot) (conserved_of_all_frames h)
  · rintro ⟨m, hm⟩
    exact ⟨rotationCovariant_of_formula hm, all_frames_of_formula hm⟩

/-! ## 11. Any collision, any number of bodies -/

/-- With the momentum `γ m v` and the energy `γ m c^2`, conservation does not depend on the frame
in any collision: if bodies of masses `m i` and velocities `u i` turn into bodies of masses `n j`
and velocities `w j` with the same total of `m γ (1, v)` in one frame, the totals agree in every
inertial frame. -/
theorem fourMomentum_all_frames {c : ℝ} {L : ℝ × E → ℝ × E} (hL : IsFrameChange c L)
    {ι κ : Type*} (s : Finset ι) (t : Finset κ) (m : ι → ℝ) (u : ι → E) (n : κ → ℝ) (w : κ → E)
    (hu : ∀ i ∈ s, ‖u i‖ < c) (hw : ∀ j ∈ t, ‖w j‖ < c)
    (h : ∑ i ∈ s, m i • fourVel c (u i) = ∑ j ∈ t, n j • fourVel c (w j)) :
    ∑ i ∈ s, m i • fourVel c (vel (L (1, u i))) =
      ∑ j ∈ t, n j • fourVel c (vel (L (1, w j))) := by
  have hlin : IsLinearMap ℝ L := ⟨hL.1, hL.2.1⟩
  have e1 : ∀ i ∈ s, m i • fourVel c (vel (L (1, u i))) =
      hlin.mk' L (m i • fourVel c (u i)) := by
    intro i hi
    rw [IsLinearMap.mk'_apply, hL.2.1, (frame_fourVel hL (hu i hi)).2]
  have e2 : ∀ j ∈ t, n j • fourVel c (vel (L (1, w j))) =
      hlin.mk' L (n j • fourVel c (w j)) := by
    intro j hj
    rw [IsLinearMap.mk'_apply, hL.2.1, (frame_fourVel hL (hw j hj)).2]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← map_sum, ← map_sum, h]

/-- The momentum part of the last statement: the total of `γ m v` before equals the total after
in every inertial frame. -/
theorem momentum_all_frames {c : ℝ} {L : ℝ × E → ℝ × E} (hL : IsFrameChange c L)
    {ι κ : Type*} (s : Finset ι) (t : Finset κ) (m : ι → ℝ) (u : ι → E) (n : κ → ℝ) (w : κ → E)
    (hu : ∀ i ∈ s, ‖u i‖ < c) (hw : ∀ j ∈ t, ‖w j‖ < c)
    (h : ∑ i ∈ s, m i • fourVel c (u i) = ∑ j ∈ t, n j • fourVel c (w j)) :
    ∑ i ∈ s, (gam c (vel (L (1, u i))) * m i) • vel (L (1, u i)) =
      ∑ j ∈ t, (gam c (vel (L (1, w j))) * n j) • vel (L (1, w j)) := by
  have h2 := congrArg Prod.snd (fourMomentum_all_frames hL s t m u n w hu hw h)
  simp only [Prod.snd_sum, Prod.smul_snd, fourVel, smul_smul] at h2
  simp only [mul_comm (gam c _)]
  exact h2

end W47_S0043

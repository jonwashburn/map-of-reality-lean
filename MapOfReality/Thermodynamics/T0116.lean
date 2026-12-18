import Mathlib

/-!
# Boltzmann's H-theorem

Catalog statement T-0116: "Derive Boltzmann's H-theorem that the H function never increases under
the Boltzmann equation and reaches its minimum at the Maxwellian."

Everything below is proved from the definitions in this file and Mathlib. Nothing is taken as a
premise about collisions: conservation of momentum and energy, the equality of the kernel for a
collision and its reverse, the invariance of the collision measure, and the classification of
collision invariants are all theorems here.

## Setting

* Velocity space is any finite dimensional real inner product space `E` with its volume. Physical
  space is the case of dimension three.
* A collision along a unit direction `ω` sends the pair `(v, w)` to `post1 v w ω = v - ⟪v - w, ω⟫ ω`
  and `post2 v w ω = w + ⟪v - w, ω⟫ ω`.
* The kernel is `kern B v w ω = B ‖v - w‖ |⟪v - w, ω⟫|`, for a function `B` of the relative speed
  and of the component of the relative velocity along `ω`. Hard spheres are `B r s = s`.
  Hypotheses on `B` are only asked where `0 ≤ s ≤ r`, the only arguments that ever occur.
* The collision operator `collisionOp B f v` is the integral, over the partner velocity `w` and
  the direction `ω` on the unit sphere, of the kernel times `f v' f w' - f v f w`. The pair density
  is the product of the one body densities; that is the form of the Boltzmann collision term.
* The Boltzmann equation is `∂ₜ f = Q(f)` for a gas that is uniform in position, and
  `∂ₜ f + v · ∇ₓ f = Q(f)` on the whole space.
* `Hfun f` is the integral of `f log f` over velocities; `HfunX` is the same over position and
  velocity. `entropyProduction B f` is a quarter of the integral of
  `b (f' f'⁎ - f f⁎) (log (f' f'⁎) - log (f f⁎))`.
* `maxwellian ρ u T v = ρ (2 π T) ^ (-d / 2) exp (-‖v - u‖² / (2 T))`, with `d` the dimension.

## Main results

1. `collision_entropy`, `entropyProduction_nonneg`, `entropyProduction_eq_zero_iff`: the integral
   of `Q(f) (1 + log f)` is minus the entropy production, which is never negative and vanishes
   exactly under detailed balance.
2. `H_theorem`, `H_antitoneOn`: along a positive solution of `∂ₜ f = Q(f)` with finite `H` at the
   start and integrable entropy flux, `H` is finite, changes by minus the time integral of the
   entropy production, and never increases.
3. `H_theorem_transport`: the same for `∂ₜ f + v · ∇ₓ f = Q(f)` on the whole space; the streaming
   term integrates to zero.
4. `H_theorem_of_gaussian_bounds`, `moments_conserved_of_gaussian_bound`: for solutions trapped
   between two Gaussians and kernels of polynomial growth every integrability hypothesis is
   derived, `H` never increases, and mass, momentum and energy are conserved.
5. `maxwellian_stationary`, `collisionOp_maxwellian`, `entropyProduction_maxwellian`: every
   Maxwellian is a stationary solution with zero entropy production.
6. `H_min_at_maxwellian`, `Hfun_maxwellian_le`, `exists_maxwellian_same_moments`,
   `maxwellian_params_unique`: every density of positive mass, finite energy and finite `H` has
   exactly one Maxwellian with its mass, momentum and energy; that Maxwellian has the least `H`,
   and only it attains the minimum.
7. `collision_invariant_iff`, `entropyProduction_eq_zero_iff_maxwellian`: in dimension at least
   two the measurable collision invariants are the combinations of `1`, `v` and `‖v‖²`, so a
   positive continuous integrable density has zero entropy production exactly when it is a
   Maxwellian.
8. `boltzmann_H_theorem`: for a solution trapped between two Gaussians, `H` never increases, the
   conserved mass, momentum and energy are those of one Maxwellian, `H` stays above the `H` of
   that Maxwellian, and equals it only at that Maxwellian.

## Scope

The theorems along solutions are about classical solutions: positive, continuous in time, with
the equation holding at every velocity. Result 2 asks that `H` be finite at the start and that the
entropy flux be integrable; result 4 derives both for solutions between two Gaussians. Existence
of solutions and convergence to equilibrium as time goes to infinity are not treated. Result 3
keeps its integrability hypotheses. The equilibrium characterization in result 7 is for continuous
densities and dimension at least two; in dimension one collisions only exchange the two
velocities and every density is an equilibrium.
-/

namespace W48_T0116

open MeasureTheory Metric
open scoped RealInnerProductSpace

/-! ## Collision geometry, microreversibility and the entropy production identity -/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Velocity of the first body after a collision along the unit direction `ω`:
`v' = v - ⟪v - w, ω⟫ ω`. -/
def post1 (v w ω : E) : E := v - ⟪v - w, ω⟫ • ω

/-- Velocity of the second body after a collision along the unit direction `ω`:
`w' = w + ⟪v - w, ω⟫ ω`. -/
def post2 (v w ω : E) : E := w + ⟪v - w, ω⟫ • ω

/-- A collision keeps the total momentum. -/
theorem post1_add_post2 (v w ω : E) : post1 v w ω + post2 v w ω = v + w := by
  simp only [post1, post2]
  abel

/-- The relative velocity after a collision is the mirror image of the one before. -/
theorem post1_sub_post2 (v w ω : E) :
    post1 v w ω - post2 v w ω = (v - w) - (2 * ⟪v - w, ω⟫) • ω := by
  simp only [post1, post2, two_mul, add_smul]
  abel

theorem inner_post_sub (v w ω : E) (hω : ‖ω‖ = 1) :
    ⟪post1 v w ω - post2 v w ω, ω⟫ = -⟪v - w, ω⟫ := by
  rw [post1_sub_post2, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hω]
  ring

theorem norm_post_sub (v w ω : E) (hω : ‖ω‖ = 1) :
    ‖post1 v w ω - post2 v w ω‖ = ‖v - w‖ := by
  have h : ‖post1 v w ω - post2 v w ω‖ ^ 2 = ‖v - w‖ ^ 2 := by
    rw [post1_sub_post2, norm_sub_sq_real, norm_smul, real_inner_smul_right, hω, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- A collision keeps the total kinetic energy. -/
theorem post_energy (v w ω : E) (hω : ‖ω‖ = 1) :
    ‖post1 v w ω‖ ^ 2 + ‖post2 v w ω‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  simp only [post1, post2]
  rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, real_inner_smul_right, real_inner_smul_right,
    hω, Real.norm_eq_abs, mul_one, sq_abs, inner_sub_left]
  ring

/-- Colliding twice along the same direction restores the first velocity. -/
theorem post1_post (v w ω : E) (hω : ‖ω‖ = 1) :
    post1 (post1 v w ω) (post2 v w ω) ω = v := by
  have h : post1 (post1 v w ω) (post2 v w ω) ω
      = post1 v w ω - ⟪post1 v w ω - post2 v w ω, ω⟫ • ω := rfl
  rw [h, inner_post_sub v w ω hω, post1, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Colliding twice along the same direction restores the second velocity. -/
theorem post2_post (v w ω : E) (hω : ‖ω‖ = 1) :
    post2 (post1 v w ω) (post2 v w ω) ω = w := by
  have h : post2 (post1 v w ω) (post2 v w ω) ω
      = post2 v w ω + ⟪post1 v w ω - post2 v w ω, ω⟫ • ω := rfl
  rw [h, inner_post_sub v w ω hω, post2, neg_smul, ← sub_eq_add_neg, add_sub_cancel_right]

/-- Exchanging the two bodies exchanges the two outgoing velocities. -/
theorem post1_swap (v w ω : E) : post1 w v ω = post2 v w ω := by
  simp only [post1, post2]
  rw [← neg_sub v w, inner_neg_left, neg_smul, sub_neg_eq_add]

/-- Exchanging the two bodies exchanges the two outgoing velocities. -/
theorem post2_swap (v w ω : E) : post2 w v ω = post1 v w ω := by
  simp only [post1, post2]
  rw [← neg_sub v w, inner_neg_left, neg_smul, ← sub_eq_add_neg]

/-- The collision kernel in the ω-form: a function `B` of the relative speed `‖v - w‖` and of the
size `|⟪v - w, ω⟫|` of the component of the relative velocity along the direction `ω`. Hard
spheres are `B r s = s`. -/
def kern (B : ℝ → ℝ → ℝ) (v w ω : E) : ℝ := B ‖v - w‖ |⟪v - w, ω⟫|

/-- The kernel does not see which body is called first. -/
theorem kern_swap (B : ℝ → ℝ → ℝ) (v w ω : E) : kern B w v ω = kern B v w ω := by
  simp only [kern]
  rw [← neg_sub v w, norm_neg, inner_neg_left, abs_neg]

/-- Microreversibility: the kernel is the same for a collision and for its reverse. -/
theorem kern_post (B : ℝ → ℝ → ℝ) (v w ω : E) (hω : ‖ω‖ = 1) :
    kern B (post1 v w ω) (post2 v w ω) ω = kern B v w ω := by
  simp only [kern]
  rw [norm_post_sub v w ω hω, inner_post_sub v w ω hω, abs_neg]

/-- The kernel is only ever evaluated at arguments with `0 ≤ s ≤ r`: the component of the relative
velocity along a unit direction is at most the relative speed. -/
theorem kern_arg_mem (v w ω : E) (hω : ‖ω‖ = 1) :
    0 ≤ |⟪v - w, ω⟫| ∧ |⟪v - w, ω⟫| ≤ ‖v - w‖ := by
  refine ⟨abs_nonneg _, ?_⟩
  have h := abs_real_inner_le_norm (v - w) ω
  rwa [hω, mul_one] at h

/-- A kernel function that is nonnegative where `0 ≤ s ≤ r` gives a nonnegative kernel. -/
theorem kern_nonneg (B : ℝ → ℝ → ℝ) (hB : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) (v w ω : E)
    (hω : ‖ω‖ = 1) : 0 ≤ kern B v w ω :=
  hB _ _ (kern_arg_mem v w ω hω).1 (kern_arg_mem v w ω hω).2

/-- Gain minus loss for one collision: `f v' f w' - f v f w`. The pair density is the product of
the one-body densities; this is the form of the Boltzmann collision term. -/
def gainLoss (f : E → ℝ) (v w ω : E) : ℝ := f (post1 v w ω) * f (post2 v w ω) - f v * f w

theorem gainLoss_swap (f : E → ℝ) (v w ω : E) : gainLoss f w v ω = gainLoss f v w ω := by
  rw [gainLoss, gainLoss, post1_swap v w ω, post2_swap v w ω]
  ring

theorem gainLoss_post (f : E → ℝ) (v w ω : E) (hω : ‖ω‖ = 1) :
    gainLoss f (post1 v w ω) (post2 v w ω) ω = -gainLoss f v w ω := by
  simp only [gainLoss, post1_post v w ω hω, post2_post v w ω hω]
  ring

/-- The collision map for a fixed direction, as a linear map on pairs of velocities. -/
def collLin (ω : E) : (E × E) →ₗ[ℝ] (E × E) where
  toFun p := (post1 p.1 p.2 ω, post2 p.1 p.2 ω)
  map_add' p q := by
    have h : p.1 + q.1 - (p.2 + q.2) = (p.1 - p.2) + (q.1 - q.2) := by abel
    simp only [post1, post2, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq, h,
      inner_add_left, add_smul]
    constructor <;> abel
  map_smul' c p := by
    have h1 : post1 (c • p.1) (c • p.2) ω = c • post1 p.1 p.2 ω := by
      simp only [post1]
      rw [← smul_sub, real_inner_smul_left, mul_smul, ← smul_sub]
    have h2 : post2 (c • p.1) (c • p.2) ω = c • post2 p.1 p.2 ω := by
      simp only [post2]
      rw [← smul_sub, real_inner_smul_left, mul_smul, ← smul_add]
    exact Prod.ext h1 h2

theorem collLin_apply (ω : E) (p : E × E) :
    collLin ω p = (post1 p.1 p.2 ω, post2 p.1 p.2 ω) := rfl

theorem collLin_comp_self (ω : E) (hω : ‖ω‖ = 1) : collLin ω ∘ₗ collLin ω = LinearMap.id := by
  refine LinearMap.ext fun p => ?_
  rw [LinearMap.comp_apply, collLin_apply, collLin_apply, LinearMap.id_apply]
  exact Prod.ext (post1_post p.1 p.2 ω hω) (post2_post p.1 p.2 ω hω)

/-- Exchange of the two bodies in a collision configuration. -/
def swapMap (q : E × E × sphere (0 : E) 1) : E × E × sphere (0 : E) 1 := (q.2.1, q.1, q.2.2)

/-- The collision map on configurations: the two velocities are replaced by the outgoing ones. -/
def collMap (q : E × E × sphere (0 : E) 1) : E × E × sphere (0 : E) 1 :=
  (post1 q.1 q.2.1 q.2.2, post2 q.1 q.2.1 q.2.2, q.2.2)

/-- For positive numbers `(a - b) (log a - log b)` is never negative. -/
theorem sub_mul_log_sub_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) := by
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (Real.log_le_log ha h))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log hb h))

/-- For positive numbers `(a - b) (log a - log b)` vanishes only when `a = b`. -/
theorem sub_mul_log_sub_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * (Real.log a - Real.log b) = 0 ↔ a = b := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact sub_eq_zero.mp h
    · exact Real.log_injOn_pos (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) (sub_eq_zero.mp h)
  · intro h
    rw [h, sub_self, zero_mul]

/-- The entropy flux density `b (f' f'⁎ - f f⁎) (1 + log f)` on collision configurations. Its
integral is the rate of change of `H`. -/
noncomputable def flux (B : ℝ → ℝ → ℝ) (f : E → ℝ) (q : E × E × sphere (0 : E) 1) : ℝ :=
  kern B q.1 q.2.1 q.2.2 * gainLoss f q.1 q.2.1 q.2.2 * (1 + Real.log (f q.1))

/-- The dissipation density `b (f' f'⁎ - f f⁎) (log (f' f'⁎) - log (f f⁎))`. -/
noncomputable def diss (B : ℝ → ℝ → ℝ) (f : E → ℝ) (q : E × E × sphere (0 : E) 1) : ℝ :=
  kern B q.1 q.2.1 q.2.2 * (gainLoss f q.1 q.2.1 q.2.2 *
    (Real.log (f (post1 q.1 q.2.1 q.2.2) * f (post2 q.1 q.2.1 q.2.2))
      - Real.log (f q.1 * f q.2.1)))

theorem flux_swapMap (B : ℝ → ℝ → ℝ) (f : E → ℝ) (q : E × E × sphere (0 : E) 1) :
    flux B f (swapMap q)
      = kern B q.1 q.2.1 q.2.2 * gainLoss f q.1 q.2.1 q.2.2 * (1 + Real.log (f q.2.1)) := by
  simp only [flux, swapMap]
  rw [kern_swap, gainLoss_swap]

theorem flux_collMap (B : ℝ → ℝ → ℝ) (f : E → ℝ) (q : E × E × sphere (0 : E) 1) :
    flux B f (collMap q)
      = -(kern B q.1 q.2.1 q.2.2 * gainLoss f q.1 q.2.1 q.2.2)
        * (1 + Real.log (f (post1 q.1 q.2.1 q.2.2))) := by
  simp only [flux, collMap]
  rw [kern_post _ _ _ _ (norm_eq_of_mem_sphere q.2.2),
    gainLoss_post _ _ _ _ (norm_eq_of_mem_sphere q.2.2)]
  ring

theorem flux_swapMap_collMap (B : ℝ → ℝ → ℝ) (f : E → ℝ) (q : E × E × sphere (0 : E) 1) :
    flux B f (swapMap (collMap q))
      = -(kern B q.1 q.2.1 q.2.2 * gainLoss f q.1 q.2.1 q.2.2)
        * (1 + Real.log (f (post2 q.1 q.2.1 q.2.2))) := by
  rw [flux_swapMap]
  simp only [collMap]
  rw [kern_post _ _ _ _ (norm_eq_of_mem_sphere q.2.2),
    gainLoss_post _ _ _ _ (norm_eq_of_mem_sphere q.2.2)]
  ring

/-- The four images of the entropy flux under the two symmetries add up to minus the dissipation
density. This is where positivity of `f` is used. -/
theorem flux_sum (B : ℝ → ℝ → ℝ) (f : E → ℝ) (hf : ∀ v, 0 < f v)
    (q : E × E × sphere (0 : E) 1) :
    flux B f q + flux B f (swapMap q) + flux B f (collMap q) + flux B f (swapMap (collMap q))
      = -diss B f q := by
  rw [flux_swapMap, flux_collMap, flux_swapMap_collMap, diss,
    Real.log_mul (hf _).ne' (hf _).ne', Real.log_mul (hf _).ne' (hf _).ne', flux]
  ring

/-- The dissipation density is never negative. -/
theorem diss_nonneg (B : ℝ → ℝ → ℝ) (hB : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) (f : E → ℝ)
    (hf : ∀ v, 0 < f v)
    (q : E × E × sphere (0 : E) 1) : 0 ≤ diss B f q :=
  mul_nonneg (kern_nonneg B hB _ _ _ (norm_eq_of_mem_sphere q.2.2))
    (sub_mul_log_sub_nonneg (mul_pos (hf _) (hf _)) (mul_pos (hf _) (hf _)))

end Geometry

section Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a fixed unit direction the collision map keeps the volume of pairs of velocities. It is a
linear map whose square is the identity, so its determinant is `1` or `-1`. -/
theorem measurePreserving_collLin (ω : E) (hω : ‖ω‖ = 1) :
    MeasurePreserving (collLin ω) ((volume : Measure E).prod (volume : Measure E))
      ((volume : Measure E).prod (volume : Measure E)) := by
  have hdet : LinearMap.det (collLin ω) * LinearMap.det (collLin ω) = 1 := by
    rw [← LinearMap.det_comp, collLin_comp_self ω hω, LinearMap.det_id]
  have hne : LinearMap.det (collLin ω) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hdet
    exact zero_ne_one hdet
  have habs : |(LinearMap.det (collLin ω))⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.mp hdet with h | h <;> rw [h] <;> simp
  refine ⟨(collLin ω).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hne, habs, ENNReal.ofReal_one, one_smul]

/-- Transport of an integral along a map that keeps the measure. -/
theorem integral_comp_of_measurePreserving {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → α} (hT : MeasurePreserving T μ μ) {g : α → ℝ} (hg : Integrable g μ) :
    ∫ x, g (T x) ∂μ = ∫ x, g x ∂μ := by
  have hm : AEStronglyMeasurable g (Measure.map T μ) := by
    rw [hT.map_eq]
    exact hg.aestronglyMeasurable
  have h := integral_map hT.measurable.aemeasurable hm
  rw [hT.map_eq] at h
  exact h.symm

/-- The measure on collision configurations `(v, w, ω)`: volume in both velocities and the surface
measure on the sphere of directions. -/
noncomputable abbrev collMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure (E × E × sphere (0 : E) 1) :=
  (volume : Measure E).prod ((volume : Measure E).prod (volume : Measure E).toSphere)

/-- Exchanging the two bodies keeps the collision measure. -/
theorem measurePreserving_swapMap :
    MeasurePreserving (swapMap (E := E)) (collMeasure E) (collMeasure E) := by
  have e1 : MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := E) (β := E) (γ := sphere (0 : E) 1)).symm (collMeasure E)
      (((volume : Measure E).prod (volume : Measure E)).prod (volume : Measure E).toSphere) :=
    (measurePreserving_prodAssoc _ _ _).symm _
  have e2 : MeasurePreserving
      (Prod.map (Prod.swap : E × E → E × E) (id : sphere (0 : E) 1 → sphere (0 : E) 1))
      (((volume : Measure E).prod (volume : Measure E)).prod (volume : Measure E).toSphere)
      (((volume : Measure E).prod (volume : Measure E)).prod (volume : Measure E).toSphere) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
  have e3 := measurePreserving_prodAssoc (volume : Measure E) (volume : Measure E)
    (volume : Measure E).toSphere
  exact e3.comp (e2.comp e1)

/-- Microreversibility at the level of measures: the map from the incoming to the outgoing pair
keeps the collision measure. -/
theorem measurePreserving_collMap :
    MeasurePreserving (collMap (E := E)) (collMeasure E) (collMeasure E) := by
  have e1 : MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := E) (β := E) (γ := sphere (0 : E) 1)).symm (collMeasure E)
      (((volume : Measure E).prod (volume : Measure E)).prod (volume : Measure E).toSphere) :=
    (measurePreserving_prodAssoc _ _ _).symm _
  have e2 : MeasurePreserving
      (Prod.swap : (E × E) × sphere (0 : E) 1 → sphere (0 : E) 1 × (E × E))
      (((volume : Measure E).prod (volume : Measure E)).prod (volume : Measure E).toSphere)
      ((volume : Measure E).toSphere.prod ((volume : Measure E).prod (volume : Measure E))) :=
    Measure.measurePreserving_swap
  have hc : Continuous (fun p : sphere (0 : E) 1 × (E × E) => collLin (p.1 : E) p.2) := by
    simp only [collLin_apply, post1, post2]
    fun_prop
  have mid : MeasurePreserving
      (fun p : sphere (0 : E) 1 × (E × E) => (id p.1, collLin (p.1 : E) p.2))
      ((volume : Measure E).toSphere.prod ((volume : Measure E).prod (volume : Measure E)))
      ((volume : Measure E).toSphere.prod ((volume : Measure E).prod (volume : Measure E))) :=
    (MeasurePreserving.id (volume : Measure E).toSphere).skew_product
      (g := fun (ω : sphere (0 : E) 1) (p : E × E) => collLin (ω : E) p) hc.measurable
      (ae_of_all _ fun ω => (measurePreserving_collLin (ω : E) (norm_eq_of_mem_sphere ω)).map_eq)
  have e2' : MeasurePreserving
      (Prod.swap : sphere (0 : E) 1 × (E × E) → (E × E) × sphere (0 : E) 1)
      ((volume : Measure E).toSphere.prod ((volume : Measure E).prod (volume : Measure E)))
      (((volume : Measure E).prod (volume : Measure E)).prod (volume : Measure E).toSphere) :=
    Measure.measurePreserving_swap
  have e3 := measurePreserving_prodAssoc (volume : Measure E) (volume : Measure E)
    (volume : Measure E).toSphere
  exact e3.comp (e2'.comp (mid.comp (e2.comp e1)))

end Measure

section Production

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Boltzmann collision operator `Q(f)(v)`: the integral over the partner velocity `w` and
the direction `ω` of the kernel times gain minus loss. -/
noncomputable def collisionOp (B : ℝ → ℝ → ℝ) (f : E → ℝ) (v : E) : ℝ :=
  ∫ p : E × sphere (0 : E) 1, kern B v p.1 p.2 * gainLoss f v p.1 p.2
    ∂((volume : Measure E).prod (volume : Measure E).toSphere)

/-- The entropy production `D(f)`: a quarter of the integral of the dissipation density. -/
noncomputable def entropyProduction (B : ℝ → ℝ → ℝ) (f : E → ℝ) : ℝ :=
  (1 / 4) * ∫ q, diss B f q ∂(collMeasure E)

/-- The integral of `Q(f) (1 + log f)` over velocities is the integral of the entropy flux over
collision configurations. -/
theorem integral_collisionOp_mul (B : ℝ → ℝ → ℝ) (f : E → ℝ)
    (hint : Integrable (flux B f) (collMeasure E)) :
    ∫ v, collisionOp B f v * (1 + Real.log (f v)) = ∫ q, flux B f q ∂(collMeasure E) := by
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [collisionOp, flux]
  rw [← integral_mul_const]

/-- The symmetrised form of the entropy flux integral. -/
theorem integral_flux (B : ℝ → ℝ → ℝ) (f : E → ℝ) (hf : ∀ v, 0 < f v)
    (hint : Integrable (flux B f) (collMeasure E)) :
    4 * ∫ q, flux B f q ∂(collMeasure E) = -∫ q, diss B f q ∂(collMeasure E) := by
  have hS := measurePreserving_swapMap (E := E)
  have hC := measurePreserving_collMap (E := E)
  have i1 : Integrable (fun q => flux B f (swapMap q)) (collMeasure E) :=
    hS.integrable_comp_of_integrable hint
  have i2 : Integrable (fun q => flux B f (collMap q)) (collMeasure E) :=
    hC.integrable_comp_of_integrable hint
  have i3 : Integrable (fun q => flux B f (swapMap (collMap q))) (collMeasure E) :=
    hC.integrable_comp_of_integrable i1
  have e1 : ∫ q, flux B f (swapMap q) ∂(collMeasure E) = ∫ q, flux B f q ∂(collMeasure E) :=
    integral_comp_of_measurePreserving hS hint
  have e2 : ∫ q, flux B f (collMap q) ∂(collMeasure E) = ∫ q, flux B f q ∂(collMeasure E) :=
    integral_comp_of_measurePreserving hC hint
  have e3 : ∫ q, flux B f (swapMap (collMap q)) ∂(collMeasure E)
      = ∫ q, flux B f q ∂(collMeasure E) :=
    (integral_comp_of_measurePreserving hC i1).trans e1
  have i12 : Integrable (fun q => flux B f q + flux B f (swapMap q)) (collMeasure E) :=
    hint.add i1
  have i123 : Integrable (fun q => flux B f q + flux B f (swapMap q) + flux B f (collMap q))
      (collMeasure E) := i12.add i2
  have hsum : ∫ q, (flux B f q + flux B f (swapMap q) + flux B f (collMap q)
      + flux B f (swapMap (collMap q))) ∂(collMeasure E) = ∫ q, -diss B f q ∂(collMeasure E) :=
    integral_congr_ae (ae_of_all _ fun q => flux_sum B f hf q)
  rw [integral_add i123 i3, integral_add i12 i2, integral_add hint i1, e1, e2, e3,
    integral_neg] at hsum
  linarith

/-- The dissipation density is integrable as soon as the entropy flux is. -/
theorem integrable_diss (B : ℝ → ℝ → ℝ) (f : E → ℝ) (hf : ∀ v, 0 < f v)
    (hint : Integrable (flux B f) (collMeasure E)) : Integrable (diss B f) (collMeasure E) := by
  have hS := measurePreserving_swapMap (E := E)
  have hC := measurePreserving_collMap (E := E)
  have i1 : Integrable (fun q => flux B f (swapMap q)) (collMeasure E) :=
    hS.integrable_comp_of_integrable hint
  have i2 : Integrable (fun q => flux B f (collMap q)) (collMeasure E) :=
    hC.integrable_comp_of_integrable hint
  have i3 : Integrable (fun q => flux B f (swapMap (collMap q))) (collMeasure E) :=
    hC.integrable_comp_of_integrable i1
  refine ((((hint.add i1).add i2).add i3).neg).congr (ae_of_all _ fun q => ?_)
  simp only [Pi.neg_apply, Pi.add_apply]
  rw [flux_sum B f hf q, neg_neg]

/-- **Entropy production identity.** For a positive density whose entropy flux is integrable, the
integral of `Q(f) (1 + log f)` equals minus the entropy production. -/
theorem collision_entropy (B : ℝ → ℝ → ℝ) (f : E → ℝ) (hf : ∀ v, 0 < f v)
    (hint : Integrable (flux B f) (collMeasure E)) :
    ∫ v, collisionOp B f v * (1 + Real.log (f v)) = -entropyProduction B f := by
  rw [integral_collisionOp_mul B f hint, entropyProduction]
  have h := integral_flux B f hf hint
  linarith

/-- **The entropy production is never negative.** -/
theorem entropyProduction_nonneg (B : ℝ → ℝ → ℝ) (hB : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) (f : E → ℝ)
    (hf : ∀ v, 0 < f v) : 0 ≤ entropyProduction B f :=
  mul_nonneg (by norm_num) (integral_nonneg fun q => diss_nonneg B hB f hf q)

/-- **Equality case.** The entropy production vanishes exactly when detailed balance
`f v' f w' = f v f w` holds for almost every collision that the kernel allows. -/
theorem entropyProduction_eq_zero_iff (B : ℝ → ℝ → ℝ) (hB : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s)
    (f : E → ℝ)
    (hf : ∀ v, 0 < f v) (hint : Integrable (flux B f) (collMeasure E)) :
    entropyProduction B f = 0 ↔ ∀ᵐ q ∂(collMeasure E), kern B q.1 q.2.1 q.2.2 = 0 ∨
      f (post1 q.1 q.2.1 q.2.2) * f (post2 q.1 q.2.1 q.2.2) = f q.1 * f q.2.1 := by
  have h0 : entropyProduction B f = 0 ↔ ∫ q, diss B f q ∂(collMeasure E) = 0 := by
    rw [entropyProduction]
    constructor
    · intro h
      linarith
    · intro h
      rw [h, mul_zero]
  rw [h0, integral_eq_zero_iff_of_nonneg (fun q => diss_nonneg B hB f hf q)
    (integrable_diss B f hf hint)]
  refine Filter.eventually_congr (ae_of_all _ fun q => ?_)
  simp only [Pi.zero_apply, diss, gainLoss, mul_eq_zero]
  rw [← mul_eq_zero, sub_mul_log_sub_eq_zero_iff (mul_pos (hf _) (hf _)) (mul_pos (hf _) (hf _))]

/-- Boltzmann's `H` functional: the integral of `f log f` over velocities. -/
noncomputable def Hfun (f : E → ℝ) : ℝ := ∫ v, f v * Real.log (f v)

end Production

/-! ## The H-theorem along the Boltzmann equation (uniform in position) -/

section TimeLemma

/-- Change of an integral along a family that is differentiable in time: the fundamental theorem
of calculus in `t` at every point, then an exchange of the two integrals. No differentiation
under the integral sign is assumed. -/
theorem integral_sub_of_hasDerivAt {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) (g g' : ℝ → Z → ℝ)
    (hcont : ∀ z, ContinuousOn (fun t => g t z) (Set.Icc t₁ t₂))
    (hderiv : ∀ z, ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt (fun s => g s z) (g' t z) t)
    (hint : Integrable (Function.uncurry g') ((volume.restrict (Set.Ioc t₁ t₂)).prod μ))
    (h1 : Integrable (g t₁) μ) :
    Integrable (g t₂) μ ∧
      ∫ z, g t₂ z ∂μ - ∫ z, g t₁ z ∂μ = ∫ t in Set.Ioc t₁ t₂, ∫ z, g' t z ∂μ := by
  have hsec : ∀ᵐ z ∂μ, Integrable (fun t => g' t z) (volume.restrict (Set.Ioc t₁ t₂)) :=
    hint.prod_left_ae
  have hftc : ∀ᵐ z ∂μ, g t₂ z - g t₁ z = ∫ t in Set.Ioc t₁ t₂, g' t z := by
    filter_upwards [hsec] with z hz
    have hii : IntervalIntegrable (fun t => g' t z) volume t₁ t₂ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mpr hz
    have hz2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12 (hcont z) (hderiv z) hii
    rw [intervalIntegral.integral_of_le h12] at hz2
    exact hz2.symm
  have hI : Integrable (fun z => ∫ t in Set.Ioc t₁ t₂, g' t z) μ := hint.integral_prod_right
  have hdiff : Integrable (fun z => g t₂ z - g t₁ z) μ :=
    hI.congr (hftc.mono fun z hz => hz.symm)
  have h2 : Integrable (g t₂) μ :=
    (hdiff.add h1).congr (ae_of_all _ fun z => sub_add_cancel (g t₂ z) (g t₁ z))
  refine ⟨h2, ?_⟩
  rw [← integral_sub h2 h1, integral_congr_ae hftc]
  exact (integral_integral_swap hint).symm

/-- Chain rule for `x log x` along a positive differentiable function of time. -/
theorem hasDerivAt_mul_log_comp {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' t)
    (hpos : 0 < φ t) :
    HasDerivAt (fun s => φ s * Real.log (φ s)) (φ' * (1 + Real.log (φ t))) t := by
  have h := (Real.hasDerivAt_mul_log hpos.ne').comp t hφ
  exact h.congr_deriv (by ring)

end TimeLemma

section HTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `Q(f)(v) (1 + log f(v))` is the integral of the entropy flux over the partner velocity and
the direction. -/
theorem collisionOp_mul_eq_integral_flux (B : ℝ → ℝ → ℝ) (f : E → ℝ) (v : E) :
    collisionOp B f v * (1 + Real.log (f v))
      = ∫ p : E × sphere (0 : E) 1, flux B f (v, p)
        ∂((volume : Measure E).prod (volume : Measure E).toSphere) := by
  simp only [collisionOp, flux]
  rw [← integral_mul_const]

/-- If the entropy flux is integrable over time and collision configurations, then
`Q(f) (1 + log f)` is integrable over time and velocity. -/
theorem integrable_collisionOp_mul_time (B : ℝ → ℝ → ℝ) (f : ℝ → E → ℝ) {t₁ t₂ : ℝ}
    (hflux : Integrable (fun p : ℝ × (E × E × sphere (0 : E) 1) => flux B (f p.1) p.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E))) :
    Integrable
      (Function.uncurry fun (t : ℝ) (v : E) => collisionOp B (f t) v * (1 + Real.log (f t v)))
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (volume : Measure E)) := by
  have hassoc := measurePreserving_prodAssoc (volume.restrict (Set.Ioc t₁ t₂)) (volume : Measure E)
    ((volume : Measure E).prod (volume : Measure E).toSphere)
  have h2 := (hassoc.integrable_comp_of_integrable hflux).integral_prod_left
  refine h2.congr (ae_of_all _ fun x => ?_)
  exact (collisionOp_mul_eq_integral_flux B (f x.1) x.2).symm

/-- **Boltzmann's H-theorem on a time interval.** Let `f` be positive on `[t₁, t₂]`, continuous
in time there, and satisfy the Boltzmann equation `∂ₜ f = Q(f)` at every velocity and every time
of `(t₁, t₂)`. If `H` is finite at `t₁` and the entropy flux is integrable over the interval and
the collision configurations, then `H` is finite at `t₂`, it changes by minus the time integral of
the entropy production, and `H(t₂) ≤ H(t₁)`. -/
theorem H_theorem (B : ℝ → ℝ → ℝ) (hB : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) (f : ℝ → E → ℝ)
    {t₁ t₂ : ℝ}
    (h12 : t₁ ≤ t₂) (hpos : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, 0 < f t v)
    (hcont : ∀ v, ContinuousOn (fun t => f t v) (Set.Icc t₁ t₂))
    (hsol : ∀ t ∈ Set.Ioo t₁ t₂, ∀ v, HasDerivAt (fun s => f s v) (collisionOp B (f t) v) t)
    (hH : Integrable (fun v => f t₁ v * Real.log (f t₁ v)))
    (hflux : Integrable (fun p : ℝ × (E × E × sphere (0 : E) 1) => flux B (f p.1) p.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E))) :
    Integrable (fun v => f t₂ v * Real.log (f t₂ v)) ∧
      Hfun (f t₂) - Hfun (f t₁) = -∫ t in Set.Ioc t₁ t₂, entropyProduction B (f t) ∧
      Hfun (f t₂) ≤ Hfun (f t₁) := by
  have key := integral_sub_of_hasDerivAt (μ := (volume : Measure E)) h12
    (fun t v => f t v * Real.log (f t v))
    (fun t v => collisionOp B (f t) v * (1 + Real.log (f t v)))
    (fun v => Real.continuous_mul_log.comp_continuousOn (hcont v))
    (fun v t ht => hasDerivAt_mul_log_comp (hsol t ht v)
      (hpos t (Set.Ioo_subset_Icc_self ht) v))
    (integrable_collisionOp_mul_time B f hflux) hH
  have hsec : ∀ᵐ t ∂(volume.restrict (Set.Ioc t₁ t₂)),
      Integrable (flux B (f t)) (collMeasure E) := hflux.prod_right_ae
  have hmem : ∀ᵐ t ∂(volume.restrict (Set.Ioc t₁ t₂)), t ∈ Set.Ioc t₁ t₂ :=
    ae_restrict_mem measurableSet_Ioc
  have hrate : ∀ᵐ t ∂(volume.restrict (Set.Ioc t₁ t₂)),
      ∫ v, collisionOp B (f t) v * (1 + Real.log (f t v)) = -entropyProduction B (f t) := by
    filter_upwards [hsec, hmem] with t ht hm
    exact collision_entropy B (f t) (hpos t (Set.Ioc_subset_Icc_self hm)) ht
  have hbal : Hfun (f t₂) - Hfun (f t₁)
      = -∫ t in Set.Ioc t₁ t₂, entropyProduction B (f t) := by
    rw [← integral_neg]
    exact key.2.trans (integral_congr_ae hrate)
  have hnn : 0 ≤ ∫ t in Set.Ioc t₁ t₂, entropyProduction B (f t) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht =>
      entropyProduction_nonneg B hB (f t) (hpos t (Set.Ioc_subset_Icc_self ht))
  exact ⟨key.1, hbal, by linarith⟩

/-- Restriction of the flux integrability hypothesis to a shorter time interval. -/
theorem integrable_flux_time_mono (B : ℝ → ℝ → ℝ) (f : ℝ → E → ℝ) {t₁ t₂ s₁ s₂ : ℝ}
    (h1 : t₁ ≤ s₁) (h2 : s₂ ≤ t₂)
    (hflux : Integrable (fun p : ℝ × (E × E × sphere (0 : E) 1) => flux B (f p.1) p.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E))) :
    Integrable (fun p : ℝ × (E × E × sphere (0 : E) 1) => flux B (f p.1) p.2)
      ((volume.restrict (Set.Ioc s₁ s₂)).prod (collMeasure E)) := by
  have hle : (volume.restrict (Set.Ioc s₁ s₂)).prod (collMeasure E)
      ≤ (volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E) := by
    rw [← Measure.restrict_univ (μ := collMeasure E), Measure.prod_restrict,
      Measure.prod_restrict]
    exact Measure.restrict_mono (Set.prod_mono (Set.Ioc_subset_Ioc h1 h2) subset_rfl) le_rfl
  exact hflux.mono_measure hle

/-- **`H` never increases.** Under the hypotheses of the H-theorem, `t ↦ H(f t)` is antitone on
the whole interval `[t₁, t₂]`. -/
theorem H_antitoneOn (B : ℝ → ℝ → ℝ) (hB : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) (f : ℝ → E → ℝ)
    {t₁ t₂ : ℝ}
    (hpos : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, 0 < f t v)
    (hcont : ∀ v, ContinuousOn (fun t => f t v) (Set.Icc t₁ t₂))
    (hsol : ∀ t ∈ Set.Ioo t₁ t₂, ∀ v, HasDerivAt (fun s => f s v) (collisionOp B (f t) v) t)
    (hH : Integrable (fun v => f t₁ v * Real.log (f t₁ v)))
    (hflux : Integrable (fun p : ℝ × (E × E × sphere (0 : E) 1) => flux B (f p.1) p.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E))) :
    AntitoneOn (fun t => Hfun (f t)) (Set.Icc t₁ t₂) := by
  intro s₁ hs₁ s₂ hs₂ h
  have hH1 : Integrable (fun v => f s₁ v * Real.log (f s₁ v)) :=
    (H_theorem B hB f hs₁.1
      (fun t ht => hpos t ⟨ht.1, ht.2.trans hs₁.2⟩)
      (fun v => (hcont v).mono (Set.Icc_subset_Icc le_rfl hs₁.2))
      (fun t ht => hsol t ⟨ht.1, ht.2.trans_le hs₁.2⟩) hH
      (integrable_flux_time_mono B f le_rfl hs₁.2 hflux)).1
  exact (H_theorem B hB f h
    (fun t ht => hpos t ⟨hs₁.1.trans ht.1, ht.2.trans hs₂.2⟩)
    (fun v => (hcont v).mono (Set.Icc_subset_Icc hs₁.1 hs₂.2))
    (fun t ht => hsol t ⟨hs₁.1.trans_lt ht.1, ht.2.trans_le hs₂.2⟩) hH1
    (integrable_flux_time_mono B f hs₁.1 hs₂.2 hflux)).2.2

end HTheorem

/-! ## Collision invariants and detailed balance -/

/-- Kernel positivity step: where the kernel vanishes the collision changes nothing, so detailed
balance holds there for every density, as soon as the kernel function is positive where
`0 < s ≤ r`. -/
theorem balance_of_kern_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : ℝ → ℝ → ℝ) (hBpos : ∀ r s, 0 < s → s ≤ r → 0 < B r s) (f : E → ℝ) (v w ω : E)
    (hω : ‖ω‖ = 1) (h : kern B v w ω = 0) :
    f (post1 v w ω) * f (post2 v w ω) = f v * f w := by
  by_cases hi : ⟪v - w, ω⟫ = 0
  · have e1 : post1 v w ω = v := by rw [post1, hi, zero_smul, sub_zero]
    have e2 : post2 v w ω = w := by rw [post2, hi, zero_smul, add_zero]
    rw [e1, e2]
  · exact absurd h (hBpos _ _ (abs_pos.mpr hi) (kern_arg_mem v w ω hω).2).ne'

/-- Functions of the form `a + ⟪b, v⟫ + c ‖v‖²` are conserved by every collision, because a
collision keeps the total momentum and the total kinetic energy. -/
theorem ci_invariant_of_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (a : ℝ) (b : E) (c : ℝ) (hφ : ∀ v, φ v = a + ⟪b, v⟫ + c * ‖v‖ ^ 2)
    (v w ω : E) (hω : ‖ω‖ = 1) : φ v + φ w = φ (post1 v w ω) + φ (post2 v w ω) := by
  have h3 : ⟪b, post1 v w ω⟫ + ⟪b, post2 v w ω⟫ = ⟪b, v⟫ + ⟪b, w⟫ := by
    rw [← inner_add_right, post1_add_post2, inner_add_right]
  rw [hφ v, hφ w, hφ (post1 v w ω), hφ (post2 v w ω)]
  linear_combination -h3 - c * post_energy v w ω hω

/-- Reflection reach: two pairs of velocities with the same midpoint `m` and the same relative
speed are joined by one collision, so a collision invariant takes the same total on both. -/
theorem ci_reach {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ : E → ℝ)
    (h : ∀ v w ω : E, ‖ω‖ = 1 → φ v + φ w = φ (post1 v w ω) + φ (post2 v w ω))
    (m p q : E) (hpq : ‖p‖ = ‖q‖) :
    φ (m + p) + φ (m - p) = φ (m + q) + φ (m - q) := by
  by_cases hne : p = q
  · rw [hne]
  · have hd : p - q ≠ 0 := sub_ne_zero.mpr hne
    have hn : ‖p - q‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    have hω : ‖‖p - q‖⁻¹ • (p - q)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have hin : ⟪m + p - (m - p), ‖p - q‖⁻¹ • (p - q)⟫ = ‖p - q‖ := by
      have h1 : m + p - (m - p) = p + p := by abel
      have h2 : ‖p - q‖ ^ 2 = 2 * (‖p‖ ^ 2 - ⟪p, q⟫) := by
        rw [norm_sub_sq_real, ← hpq]
        ring
      rw [h1, real_inner_smul_right, inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq,
        ← two_mul, ← h2, pow_two, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    have e1 : post1 (m + p) (m - p) (‖p - q‖⁻¹ • (p - q)) = m + q := by
      rw [post1, hin, smul_smul, mul_inv_cancel₀ hn, one_smul]
      abel
    have e2 : post2 (m + p) (m - p) (‖p - q‖⁻¹ • (p - q)) = m - q := by
      rw [post2, hin, smul_smul, mul_inv_cancel₀ hn, one_smul]
      abel
    have key := h (m + p) (m - p) (‖p - q‖⁻¹ • (p - q)) hω
    rw [e1, e2] at key
    exact key

/-- Orthogonal additivity: a function with the midpoint property is additive on orthogonal
pairs, up to its value at the origin. -/
theorem ci_orth_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ψ : E → ℝ)
    (hce : ∀ m p q : E, ‖p‖ = ‖q‖ → ψ (m + p) + ψ (m - p) = ψ (m + q) + ψ (m - q))
    (x y : E) (hxy : ⟪x, y⟫ = 0) : ψ (x + y) + ψ 0 = ψ x + ψ y := by
  have hn : ‖x + y‖ = ‖x - y‖ := by
    have h2 : ‖x + y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, hxy]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have hq : ‖(1 / 2 : ℝ) • (x + y)‖ = ‖(1 / 2 : ℝ) • (x - y)‖ := by
    rw [norm_smul, norm_smul, hn]
  have key := hce ((1 / 2 : ℝ) • (x + y)) ((1 / 2 : ℝ) • (x + y)) ((1 / 2 : ℝ) • (x - y)) hq
  have e1 : (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x + y) = x + y := by module
  have e3 : (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x - y) = x := by module
  have e4 : (1 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • (x - y) = y := by module
  rw [e1, sub_self, e3, e4] at key
  exact key

/-- In dimension at least two, every vector has an orthogonal vector of any prescribed length. -/
theorem ci_exists_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E) (s : E) (c : ℝ) (hc : 0 ≤ c) :
    ∃ r : E, ⟪s, r⟫ = 0 ∧ ‖r‖ = c := by
  have hlt : Module.finrank ℝ ℝ < Module.finrank ℝ E := by
    rw [Module.finrank_self]
    exact hd
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := innerₛₗ ℝ s) hlt)
  have hsu : ⟪s, u⟫ = 0 := LinearMap.mem_ker.mp hu
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  refine ⟨(c * ‖u‖⁻¹) • u, ?_, ?_⟩
  · rw [real_inner_smul_right, hsu, mul_zero]
  · rw [norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg hc, mul_assoc,
      inv_mul_cancel₀ hn, mul_one]

/-- An odd function with the midpoint property is additive, in dimension at least two. -/
theorem ci_odd_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E) (ψ : E → ℝ)
    (hce : ∀ m p q : E, ‖p‖ = ‖q‖ → ψ (m + p) + ψ (m - p) = ψ (m + q) + ψ (m - q))
    (hodd : ∀ x, ψ (-x) = -ψ x) (x y : E) : ψ (x + y) = ψ x + ψ y := by
  have h0 : ψ 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linear_combination (1 / 2 : ℝ) * h
  have key : ∀ a b : E, ψ (a + a) + ψ (b + b) = 2 * ψ (a + b) := by
    intro a b
    obtain ⟨r, hr, hnr⟩ := ci_exists_orth hd (a + b) ‖a - b‖ (norm_nonneg _)
    have h1 := hce (a + b) (a - b) r hnr.symm
    have e1 : a + b + (a - b) = a + a := by abel
    have e2 : a + b - (a - b) = b + b := by abel
    rw [e1, e2] at h1
    have h2 := ci_orth_add ψ hce (a + b) r hr
    have h3 := ci_orth_add ψ hce (a + b) (-r) (by rw [inner_neg_right, hr, neg_zero])
    rw [← sub_eq_add_neg, hodd] at h3
    linear_combination h1 + h2 + h3 - 2 * h0
  have hx := key x 0
  have hy := key y 0
  have hxy := key x y
  rw [add_zero, add_zero, h0, add_zero] at hx hy
  linear_combination -(1 / 2 : ℝ) * hxy + (1 / 2 : ℝ) * hx + (1 / 2 : ℝ) * hy

/-- A measurable odd function with the midpoint property is a continuous linear functional. -/
theorem ci_odd_linear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) (ψ : E → ℝ) (hm : Measurable ψ)
    (hce : ∀ m p q : E, ‖p‖ = ‖q‖ → ψ (m + p) + ψ (m - p) = ψ (m + q) + ψ (m - q))
    (hodd : ∀ x, ψ (-x) = -ψ x) : ∃ L : E →L[ℝ] ℝ, ∀ x, L x = ψ x :=
  ⟨(AddMonoidHom.mk' ψ (ci_odd_add hd ψ hce hodd)).toRealLinearMap
      (MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable
        (AddMonoidHom.mk' ψ (ci_odd_add hd ψ hce hodd)) hm),
    fun _ => rfl⟩

/-- A measurable odd function with the midpoint property is the inner product with a fixed
vector. -/
theorem ci_odd_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) (ψ : E → ℝ) (hm : Measurable ψ)
    (hce : ∀ m p q : E, ‖p‖ = ‖q‖ → ψ (m + p) + ψ (m - p) = ψ (m + q) + ψ (m - q))
    (hodd : ∀ x, ψ (-x) = -ψ x) : ∃ b : E, ∀ x, ψ x = ⟪b, x⟫ := by
  obtain ⟨L, hL⟩ := ci_odd_linear hd ψ hm hce hodd
  exact ⟨(InnerProductSpace.toDual ℝ E).symm L, fun x => by
    rw [InnerProductSpace.toDual_symm_apply, hL]⟩

/-- The midpoint property passes to the reflected function `x ↦ φ (-x)`. -/
theorem ci_ce_neg {E : Type*} [NormedAddCommGroup E] (φ : E → ℝ)
    (hce : ∀ m p q : E, ‖p‖ = ‖q‖ → φ (m + p) + φ (m - p) = φ (m + q) + φ (m - q))
    (m p q : E) (hpq : ‖p‖ = ‖q‖) :
    φ (-(m + p)) + φ (-(m - p)) = φ (-(m + q)) + φ (-(m - q)) := by
  have h := hce (-m) p q hpq
  have e1 : -(m + p) = -m - p := by abel
  have e2 : -(m - p) = -m + p := by abel
  have e3 : -(m + q) = -m - q := by abel
  have e4 : -(m - q) = -m + q := by abel
  rw [e1, e2, e3, e4]
  linear_combination h

/-- An even function with the midpoint property depends only on the length of its argument. -/
theorem ci_even_radial {E : Type*} [NormedAddCommGroup E] (ψ : E → ℝ)
    (hce : ∀ m p q : E, ‖p‖ = ‖q‖ → ψ (m + p) + ψ (m - p) = ψ (m + q) + ψ (m - q))
    (hev : ∀ x, ψ (-x) = ψ x) (x y : E) (hxy : ‖x‖ = ‖y‖) : ψ x = ψ y := by
  have h := hce 0 x y hxy
  simp only [zero_add, zero_sub, hev] at h
  linear_combination (1 / 2 : ℝ) * h

/-- For an even measurable function with the midpoint property, the difference
`ψ (x + y) - ψ (x - y)` is homogeneous in `x`. -/
theorem ci_even_diff_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) (ψ : E → ℝ) (hm : Measurable ψ)
    (hce : ∀ m p q : E, ‖p‖ = ‖q‖ → ψ (m + p) + ψ (m - p) = ψ (m + q) + ψ (m - q))
    (hev : ∀ x, ψ (-x) = ψ x) (y x : E) (t : ℝ) :
    ψ (t • x + y) - ψ (t • x - y) = t * (ψ (x + y) - ψ (x - y)) := by
  have hceD : ∀ m p q : E, ‖p‖ = ‖q‖ →
      (ψ (m + p + y) - ψ (m + p - y)) + (ψ (m - p + y) - ψ (m - p - y))
        = (ψ (m + q + y) - ψ (m + q - y)) + (ψ (m - q + y) - ψ (m - q - y)) := by
    intro m p q hpq
    have h1 := hce (m + y) p q hpq
    have h2 := hce (m - y) p q hpq
    rw [add_right_comm m p y, sub_add_eq_add_sub m p y, add_sub_right_comm m p y,
      sub_right_comm m p y, add_right_comm m q y, sub_add_eq_add_sub m q y,
      add_sub_right_comm m q y, sub_right_comm m q y]
    linear_combination h1 - h2
  have hoddD : ∀ z : E, ψ (-z + y) - ψ (-z - y) = -(ψ (z + y) - ψ (z - y)) := by
    intro z
    have e1 : -z + y = -(z - y) := by abel
    have e2 : -z - y = -(z + y) := by abel
    rw [e1, e2, hev, hev]
    ring
  obtain ⟨L, hL⟩ := ci_odd_linear hd (fun z => ψ (z + y) - ψ (z - y))
    ((hm.comp (measurable_add_const y)).sub (hm.comp (measurable_sub_const y))) hceD hoddD
  have h1 : L (t • x) = ψ (t • x + y) - ψ (t • x - y) := hL (t • x)
  have h2 : L x = ψ (x + y) - ψ (x - y) := hL x
  rw [← h1, ← h2, map_smul, smul_eq_mul]

/-- Quadratic scaling along a line for an even measurable function with the midpoint property. -/
theorem ci_even_scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) (ψ : E → ℝ) (hm : Measurable ψ)
    (hce : ∀ m p q : E, ‖p‖ = ‖q‖ → ψ (m + p) + ψ (m - p) = ψ (m + q) + ψ (m - q))
    (hev : ∀ x, ψ (-x) = ψ x) (t : ℝ) (u : E) :
    ψ (t • u + t • u) - ψ 0 = t ^ 2 * (ψ (u + u) - ψ 0) := by
  have h1 := ci_even_diff_smul hd ψ hm hce hev (t • u) u t
  have h2 := ci_even_diff_smul hd ψ hm hce hev u u t
  have h3 : ψ (u - t • u) = ψ (t • u - u) := by
    rw [← neg_sub (t • u) u, hev]
  rw [sub_self] at h1 h2
  rw [add_comm u (t • u), h3] at h1
  linear_combination h1 + t * h2

/-- An even measurable function with the midpoint property is its value at the origin plus a
constant times the squared length. -/
theorem ci_even_quadratic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) (ψ : E → ℝ) (hm : Measurable ψ)
    (hce : ∀ m p q : E, ‖p‖ = ‖q‖ → ψ (m + p) + ψ (m - p) = ψ (m + q) + ψ (m - q))
    (hev : ∀ x, ψ (-x) = ψ x) : ∃ c : ℝ, ∀ x, ψ x = ψ 0 + c * ‖x‖ ^ 2 := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 := (ci_exists_orth hd 0 1 zero_le_one).imp fun _ h => h.2
  refine ⟨(ψ (e + e) - ψ 0) / 4, fun x => ?_⟩
  have hn : ‖x‖ = ‖(‖x‖ / 2) • e + (‖x‖ / 2) • e‖ := by
    rw [← add_smul, add_halves, norm_smul, norm_norm, he, mul_one]
  have h1 := ci_even_radial ψ hce hev x ((‖x‖ / 2) • e + (‖x‖ / 2) • e) hn
  have h2 := ci_even_scale hd ψ hm hce hev (‖x‖ / 2) e
  linear_combination h1 + h2

/-- **Classification of collision invariants.** In dimension at least two, a measurable function
is conserved by every binary collision exactly when it is a combination of `1`, `v` and `‖v‖²`. -/
theorem collision_invariant_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) (φ : E → ℝ) (hφ : Measurable φ) :
    (∀ v w ω : E, ‖ω‖ = 1 → φ v + φ w = φ (post1 v w ω) + φ (post2 v w ω)) ↔
      ∃ (a : ℝ) (b : E) (c : ℝ), ∀ v, φ v = a + ⟪b, v⟫ + c * ‖v‖ ^ 2 := by
  constructor
  · intro h
    have hce := ci_reach φ h
    have hceE : ∀ m p q : E, ‖p‖ = ‖q‖ →
        (φ (m + p) + φ (-(m + p))) / 2 + (φ (m - p) + φ (-(m - p))) / 2
          = (φ (m + q) + φ (-(m + q))) / 2 + (φ (m - q) + φ (-(m - q))) / 2 := by
      intro m p q hpq
      linear_combination (1 / 2 : ℝ) * hce m p q hpq + (1 / 2 : ℝ) * ci_ce_neg φ hce m p q hpq
    have hceO : ∀ m p q : E, ‖p‖ = ‖q‖ →
        (φ (m + p) - φ (-(m + p))) / 2 + (φ (m - p) - φ (-(m - p))) / 2
          = (φ (m + q) - φ (-(m + q))) / 2 + (φ (m - q) - φ (-(m - q))) / 2 := by
      intro m p q hpq
      linear_combination (1 / 2 : ℝ) * hce m p q hpq - (1 / 2 : ℝ) * ci_ce_neg φ hce m p q hpq
    have hevE : ∀ x : E, (φ (-x) + φ (-(-x))) / 2 = (φ x + φ (-x)) / 2 := by
      intro x
      rw [neg_neg]
      ring
    have hoddO : ∀ x : E, (φ (-x) - φ (-(-x))) / 2 = -((φ x - φ (-x)) / 2) := by
      intro x
      rw [neg_neg]
      ring
    obtain ⟨c, hc⟩ := ci_even_quadratic hd (fun x => (φ x + φ (-x)) / 2)
      ((hφ.add (hφ.comp measurable_neg)).div_const 2) hceE hevE
    obtain ⟨b, hb⟩ := ci_odd_inner hd (fun x => (φ x - φ (-x)) / 2)
      ((hφ.sub (hφ.comp measurable_neg)).div_const 2) hceO hoddO
    refine ⟨φ 0, b, c, fun v => ?_⟩
    have h1 : (φ v + φ (-v)) / 2 = (φ 0 + φ (-0)) / 2 + c * ‖v‖ ^ 2 := hc v
    have h2 : (φ v - φ (-v)) / 2 = ⟪b, v⟫ := hb v
    rw [neg_zero] at h1
    linear_combination h1 + h2
  · rintro ⟨a, b, c, hform⟩ v w ω hω
    exact ci_invariant_of_form φ a b c hform v w ω hω

/-- **Exponential form.** A positive measurable density in detailed balance for every collision
is the exponential of a combination of `1`, `v` and `‖v‖²`, that is, a Maxwellian. -/
theorem exp_form_of_detailed_balance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) (f : E → ℝ) (hf : ∀ v, 0 < f v) (hfm : Measurable f)
    (h : ∀ v w ω : E, ‖ω‖ = 1 → f (post1 v w ω) * f (post2 v w ω) = f v * f w) :
    ∃ (a : ℝ) (b : E) (c : ℝ), ∀ v, f v = Real.exp (a + ⟪b, v⟫ + c * ‖v‖ ^ 2) := by
  have hlog : ∀ v w ω : E, ‖ω‖ = 1 →
      Real.log (f v) + Real.log (f w)
        = Real.log (f (post1 v w ω)) + Real.log (f (post2 v w ω)) := by
    intro v w ω hω
    rw [← Real.log_mul (hf v).ne' (hf w).ne', ← Real.log_mul (hf _).ne' (hf _).ne', h v w ω hω]
  obtain ⟨a, b, c, habc⟩ :=
    (collision_invariant_iff hd (fun v => Real.log (f v)) (Real.measurable_log.comp hfm)).mp hlog
  exact ⟨a, b, c, fun v => by
    have hv : Real.log (f v) = a + ⟪b, v⟫ + c * ‖v‖ ^ 2 := habc v
    rw [← hv, Real.exp_log (hf v)]⟩

/-- For a continuous density, detailed balance for almost every collision is detailed balance
for every collision, because the collision measure is positive on nonempty open sets. -/
theorem detailed_balance_of_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) (hfc : Continuous f)
    (h : ∀ᵐ q ∂(collMeasure E),
      f (post1 q.1 q.2.1 q.2.2) * f (post2 q.1 q.2.1 q.2.2) = f q.1 * f q.2.1) :
    ∀ (v w : E) (ω : sphere (0 : E) 1), f (post1 v w ω) * f (post2 v w ω) = f v * f w := by
  have hp1 : Continuous (fun q : E × E × sphere (0 : E) 1 => post1 q.1 q.2.1 (q.2.2 : E)) := by
    simp only [post1]
    fun_prop
  have hp2 : Continuous (fun q : E × E × sphere (0 : E) 1 => post2 q.1 q.2.1 (q.2.2 : E)) := by
    simp only [post2]
    fun_prop
  have hc1 : Continuous (fun q : E × E × sphere (0 : E) 1 =>
      f (post1 q.1 q.2.1 q.2.2) * f (post2 q.1 q.2.1 q.2.2)) :=
    (hfc.comp hp1).mul (hfc.comp hp2)
  have hc2 : Continuous (fun q : E × E × sphere (0 : E) 1 => f q.1 * f q.2.1) :=
    (hfc.comp continuous_fst).mul (hfc.comp (continuous_fst.comp continuous_snd))
  have hop : (collMeasure E).IsOpenPosMeasure := Measure.prod.instIsOpenPosMeasure
  have heq := Measure.eq_of_ae_eq h hc1 hc2
  intro v w ω
  exact congrFun heq (v, w, ω)

/-! ## Integrability from Gaussian bounds -/

/-!
# Integrability of the entropy flux and of `f log f` under Gaussian bounds

A density trapped between two Gaussians, `c₁ exp (-a₁ ‖v‖²) ≤ f v ≤ c₂ exp (-a₂ ‖v‖²)`, has a
logarithm of at most quadratic size. Hence `f log f` and the entropy flux of a collision kernel of
polynomial growth are dominated by a polynomial times a Gaussian, which is integrable.
-/

section GbScalar

/-- For nonnegative `L`, `a` and `r`, the number `L + a * r ^ 2` is at most
`(L + a) * (1 + r) ^ 2`. -/
theorem gb_add_mul_sq_le {L a r : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    L + a * r ^ 2 ≤ (L + a) * (1 + r) ^ 2 := by
  nlinarith [mul_nonneg hL hr, mul_nonneg hL (sq_nonneg r), mul_nonneg ha hr]

/-- A number trapped between two Gaussian values has a logarithm of at most quadratic size. -/
theorem gb_abs_log_le {c₁ a₁ c₂ a₂ x r : ℝ} (hc₁ : 0 < c₁) (ha₁ : 0 < a₁) (hc₂ : 0 < c₂)
    (ha₂ : 0 < a₂) (hlo : c₁ * Real.exp (-a₁ * r ^ 2) ≤ x)
    (hhi : x ≤ c₂ * Real.exp (-a₂ * r ^ 2)) :
    |Real.log x| ≤ |Real.log c₁| + |Real.log c₂| + a₁ * r ^ 2 := by
  have hpos : 0 < c₁ * Real.exp (-a₁ * r ^ 2) := mul_pos hc₁ (Real.exp_pos _)
  have e1 := Real.log_le_log hpos hlo
  have e2 := Real.log_le_log (hpos.trans_le hlo) hhi
  rw [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp] at e1
  rw [Real.log_mul hc₂.ne' (Real.exp_pos _).ne', Real.log_exp] at e2
  have h3 : 0 ≤ a₁ * r ^ 2 := mul_nonneg ha₁.le (sq_nonneg r)
  have h4 : 0 ≤ a₂ * r ^ 2 := mul_nonneg ha₂.le (sq_nonneg r)
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [neg_abs_le (Real.log c₁), abs_nonneg (Real.log c₂)]
  · linarith [le_abs_self (Real.log c₂), abs_nonneg (Real.log c₁)]

/-- For a number trapped between two Gaussian values, `1 + log` is bounded by a constant times
`(1 + r) ^ 2`. -/
theorem gb_one_add_log_abs_le {c₁ a₁ c₂ a₂ x r : ℝ} (hc₁ : 0 < c₁) (ha₁ : 0 < a₁) (hc₂ : 0 < c₂)
    (ha₂ : 0 < a₂) (hr : 0 ≤ r) (hlo : c₁ * Real.exp (-a₁ * r ^ 2) ≤ x)
    (hhi : x ≤ c₂ * Real.exp (-a₂ * r ^ 2)) :
    |1 + Real.log x| ≤ (1 + |Real.log c₁| + |Real.log c₂| + a₁) * (1 + r) ^ 2 := by
  have h1 := abs_add_le 1 (Real.log x)
  rw [abs_one] at h1
  have h2 := gb_abs_log_le hc₁ ha₁ hc₂ ha₂ hlo hhi
  have h3 := gb_add_mul_sq_le (L := 1 + |Real.log c₁| + |Real.log c₂|)
    (add_nonneg (add_nonneg zero_le_one (abs_nonneg _)) (abs_nonneg _)) ha₁.le hr
  linarith

/-- For a number `x` trapped between two Gaussian values, `x log x` is bounded by a constant times
`(1 + r) ^ 2` times the upper Gaussian. -/
theorem gb_mul_log_abs_le {c₁ a₁ c₂ a₂ x r : ℝ} (hc₁ : 0 < c₁) (ha₁ : 0 < a₁) (hc₂ : 0 < c₂)
    (ha₂ : 0 < a₂) (hr : 0 ≤ r) (hlo : c₁ * Real.exp (-a₁ * r ^ 2) ≤ x)
    (hhi : x ≤ c₂ * Real.exp (-a₂ * r ^ 2)) :
    |x * Real.log x| ≤ c₂ * (|Real.log c₁| + |Real.log c₂| + a₁)
      * ((1 + r) ^ 2 * Real.exp (-a₂ * r ^ 2)) := by
  have hx : 0 ≤ x := (mul_pos hc₁ (Real.exp_pos _)).le.trans hlo
  have h2 : |Real.log x| ≤ (|Real.log c₁| + |Real.log c₂| + a₁) * (1 + r) ^ 2 :=
    (gb_abs_log_le hc₁ ha₁ hc₂ ha₂ hlo hhi).trans
      (gb_add_mul_sq_le (add_nonneg (abs_nonneg _) (abs_nonneg _)) ha₁.le hr)
  have h3 := mul_le_mul hhi h2 (abs_nonneg _) (hx.trans hhi)
  rw [abs_mul, abs_of_nonneg hx]
  exact h3.trans_eq (by ring)

/-- A power of `1 + r` times a Gaussian is bounded by a constant times a wider Gaussian. -/
theorem gb_pow_mul_exp_le (n : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    (1 + r) ^ n * Real.exp (-a * r ^ 2)
      ≤ Real.exp ((n : ℝ) ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2) := by
  have h2a : 0 < 2 * a := mul_pos two_pos ha
  have h1 : (1 + r) ^ n ≤ Real.exp (n * r) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (add_nonneg zero_le_one hr)
      ((add_comm 1 r).le.trans (Real.add_one_le_exp r)) n
  have h2 : (n : ℝ) * r + -a * r ^ 2 ≤ (n : ℝ) ^ 2 / (2 * a) + -(a / 2) * r ^ 2 := by
    refine le_of_mul_le_mul_left ?_ h2a
    nlinarith [sq_nonneg ((n : ℝ) - a * r), div_mul_cancel₀ ((n : ℝ) ^ 2) h2a.ne']
  calc (1 + r) ^ n * Real.exp (-a * r ^ 2)
      ≤ Real.exp (n * r) * Real.exp (-a * r ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (n * r + -a * r ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((n : ℝ) ^ 2 / (2 * a) + -(a / 2) * r ^ 2) := Real.exp_le_exp.mpr h2
    _ = Real.exp ((n : ℝ) ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2) := Real.exp_add _ _

end GbScalar

section GbProduct

/-- For a product measure whose first factor is restricted to a set, almost every point has its
first coordinate in that set. -/
theorem gb_ae_fst_mem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) {s : Set α} (hs : MeasurableSet s) :
    ∀ᵐ p ∂((μ.restrict s).prod ν), p.1 ∈ s :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hs)

end GbProduct

section GbPointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A kernel of polynomial growth in the relative speed (where `0 ≤ s ≤ r`) is bounded by a
constant times a product of powers of `1 + ‖v‖` and `1 + ‖w‖`. -/
theorem gb_kern_le (B : ℝ → ℝ → ℝ) (hB0 : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) {C : ℝ} {k : ℕ}
    (hBk : ∀ r s, 0 ≤ s → s ≤ r → B r s ≤ C * (1 + r) ^ k) (v w ω : E) (hω : ‖ω‖ = 1) :
    kern B v w ω ≤ C * ((1 + ‖v‖) ^ k * (1 + ‖w‖) ^ k) := by
  have hC : 0 ≤ C := by
    have h := (hB0 0 0 le_rfl le_rfl).trans (hBk 0 0 le_rfl le_rfl)
    rwa [add_zero, one_pow, mul_one] at h
  have h1 : 1 + ‖v - w‖ ≤ (1 + ‖v‖) * (1 + ‖w‖) := by
    nlinarith [norm_sub_le v w, mul_nonneg (norm_nonneg v) (norm_nonneg w)]
  have h2 : (1 + ‖v - w‖) ^ k ≤ (1 + ‖v‖) ^ k * (1 + ‖w‖) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) h1 k
  rw [kern]
  exact (hBk _ _ (kern_arg_mem v w ω hω).1 (kern_arg_mem v w ω hω).2).trans
    (mul_le_mul_of_nonneg_left h2 hC)

/-- For a nonnegative density below a Gaussian, gain minus loss is bounded by twice the product
of the Gaussian values at the two incoming velocities. Conservation of energy is used here. -/
theorem gb_gainLoss_abs_le (f : E → ℝ) (hf0 : ∀ v, 0 ≤ f v) {c a : ℝ}
    (hhi : ∀ v, f v ≤ c * Real.exp (-a * ‖v‖ ^ 2)) (v w ω : E) (hω : ‖ω‖ = 1) :
    |gainLoss f v w ω|
      ≤ 2 * (c ^ 2 * (Real.exp (-a * ‖v‖ ^ 2) * Real.exp (-a * ‖w‖ ^ 2))) := by
  have key : Real.exp (-a * ‖post1 v w ω‖ ^ 2) * Real.exp (-a * ‖post2 v w ω‖ ^ 2)
      = Real.exp (-a * ‖v‖ ^ 2) * Real.exp (-a * ‖w‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add, post_energy v w ω hω]
  have h1 : f (post1 v w ω) * f (post2 v w ω)
      ≤ c ^ 2 * (Real.exp (-a * ‖v‖ ^ 2) * Real.exp (-a * ‖w‖ ^ 2)) := by
    rw [← key]
    exact (mul_le_mul (hhi (post1 v w ω)) (hhi (post2 v w ω)) (hf0 _)
      ((hf0 _).trans (hhi _))).trans_eq (by ring)
  have h2 : f v * f w ≤ c ^ 2 * (Real.exp (-a * ‖v‖ ^ 2) * Real.exp (-a * ‖w‖ ^ 2)) :=
    (mul_le_mul (hhi v) (hhi w) (hf0 _) ((hf0 _).trans (hhi _))).trans_eq (by ring)
  have h3 : 0 ≤ f (post1 v w ω) * f (post2 v w ω) := mul_nonneg (hf0 _) (hf0 _)
  have h4 : 0 ≤ f v * f w := mul_nonneg (hf0 _) (hf0 _)
  rw [gainLoss, abs_le]
  constructor <;> linarith

/-- Pointwise bound of the entropy flux by a polynomial times a Gaussian in the two velocities,
uniformly in the direction of the collision. -/
theorem gb_flux_abs_le (B : ℝ → ℝ → ℝ) (hB0 : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) {C : ℝ} {k : ℕ}
    (hBk : ∀ r s, 0 ≤ s → s ≤ r → B r s ≤ C * (1 + r) ^ k) (f : E → ℝ)
    {c₁ a₁ c₂ a₂ : ℝ} (hc₁ : 0 < c₁) (ha₁ : 0 < a₁) (hc₂ : 0 < c₂) (ha₂ : 0 < a₂)
    (hlo : ∀ v, c₁ * Real.exp (-a₁ * ‖v‖ ^ 2) ≤ f v)
    (hhi : ∀ v, f v ≤ c₂ * Real.exp (-a₂ * ‖v‖ ^ 2)) (q : E × E × sphere (0 : E) 1) :
    |flux B f q| ≤ 2 * C * c₂ ^ 2 * (1 + |Real.log c₁| + |Real.log c₂| + a₁)
      * ((1 + ‖q.1‖) ^ (k + 2) * Real.exp (-a₂ * ‖q.1‖ ^ 2)
        * ((1 + ‖q.2.1‖) ^ k * Real.exp (-a₂ * ‖q.2.1‖ ^ 2))) := by
  have hf0 : ∀ v, 0 ≤ f v := fun v => (mul_pos hc₁ (Real.exp_pos _)).le.trans (hlo v)
  have hK0 : 0 ≤ kern B q.1 q.2.1 (q.2.2 : E) :=
    kern_nonneg B hB0 _ _ _ (norm_eq_of_mem_sphere q.2.2)
  have hK := gb_kern_le B hB0 hBk q.1 q.2.1 (q.2.2 : E) (norm_eq_of_mem_sphere q.2.2)
  have hG := gb_gainLoss_abs_le f hf0 hhi q.1 q.2.1 (q.2.2 : E) (norm_eq_of_mem_sphere q.2.2)
  have hL := gb_one_add_log_abs_le hc₁ ha₁ hc₂ ha₂ (norm_nonneg q.1) (hlo q.1) (hhi q.1)
  have hKb : 0 ≤ C * ((1 + ‖q.1‖) ^ k * (1 + ‖q.2.1‖) ^ k) := hK0.trans hK
  rw [flux, abs_mul, abs_mul, abs_of_nonneg hK0]
  exact (mul_le_mul (mul_le_mul hK hG (abs_nonneg _) hKb) hL (abs_nonneg _)
    (mul_nonneg hKb ((abs_nonneg _).trans hG))).trans_eq (by ring)

end GbPointwise

section GbMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The entropy flux of a jointly measurable family of densities is jointly measurable in the
parameter and the collision configuration. -/
theorem gb_measurable_flux {T : Type*} [MeasurableSpace T] (B : ℝ → ℝ → ℝ)
    (hBm : Measurable (Function.uncurry B)) (g : T → E → ℝ)
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : T × (E × E × sphere (0 : E) 1) => flux B (g p.1) p.2) := by
  have c1 : Continuous (fun q : E × E × sphere (0 : E) 1 =>
      (‖q.1 - q.2.1‖, |⟪q.1 - q.2.1, (q.2.2 : E)⟫|)) := by fun_prop
  have c3 : Continuous (fun q : E × E × sphere (0 : E) 1 => post1 q.1 q.2.1 (q.2.2 : E)) := by
    simp only [post1]
    fun_prop
  have c4 : Continuous (fun q : E × E × sphere (0 : E) 1 => post2 q.1 q.2.1 (q.2.2 : E)) := by
    simp only [post2]
    fun_prop
  have mk : Measurable (fun p : T × (E × E × sphere (0 : E) 1) =>
      kern B p.2.1 p.2.2.1 (p.2.2.2 : E)) :=
    hBm.comp (c1.measurable.comp measurable_snd)
  have m1 : Measurable (fun p : T × (E × E × sphere (0 : E) 1) =>
      g p.1 (post1 p.2.1 p.2.2.1 (p.2.2.2 : E))) :=
    hg.comp (measurable_fst.prodMk (c3.measurable.comp measurable_snd))
  have m2 : Measurable (fun p : T × (E × E × sphere (0 : E) 1) =>
      g p.1 (post2 p.2.1 p.2.2.1 (p.2.2.2 : E))) :=
    hg.comp (measurable_fst.prodMk (c4.measurable.comp measurable_snd))
  have m3 : Measurable (fun p : T × (E × E × sphere (0 : E) 1) => g p.1 p.2.1) :=
    hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have m4 : Measurable (fun p : T × (E × E × sphere (0 : E) 1) => g p.1 p.2.2.1) :=
    hg.comp (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  exact (mk.mul ((m1.mul m2).sub (m3.mul m4))).mul
    (measurable_const.add (Real.measurable_log.comp m3))

/-- A centered Gaussian is integrable on a finite dimensional inner product space. -/
theorem gb_integrable_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : E => Real.exp (-b * ‖v‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

/-- A power of `1 + ‖v‖` times a Gaussian is integrable. -/
theorem gb_integrable_pow_mul_gaussian (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : E => (1 + ‖v‖) ^ n * Real.exp (-a * ‖v‖ ^ 2)) := by
  have hc : Continuous (fun v : E => (1 + ‖v‖) ^ n * Real.exp (-a * ‖v‖ ^ 2)) := by fun_prop
  refine ((gb_integrable_gaussian (E := E) (half_pos ha)).const_mul
    (Real.exp ((n : ℝ) ^ 2 / (2 * a)))).mono' hc.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg v)) n) (Real.exp_pos _).le)]
  exact gb_pow_mul_exp_le n ha (norm_nonneg v)

/-- The common dominating function of the entropy flux, a polynomial times a Gaussian in the two
velocities and constant in the direction, is integrable for the collision measure. -/
theorem gb_integrable_dom (M : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun q : E × E × sphere (0 : E) 1 =>
      M * ((1 + ‖q.1‖) ^ (k + 2) * Real.exp (-a * ‖q.1‖ ^ 2)
        * ((1 + ‖q.2.1‖) ^ k * Real.exp (-a * ‖q.2.1‖ ^ 2)))) (collMeasure E) :=
  ((gb_integrable_pow_mul_gaussian (E := E) (k + 2) ha).mul_prod
    ((gb_integrable_pow_mul_gaussian (E := E) k ha).comp_fst
      (volume : Measure E).toSphere)).const_mul M

/-- **Finite entropy.** A measurable density trapped between two Gaussians has an integrable
`f log f`. -/
theorem integrable_mul_log_of_gaussian_bounds (f : E → ℝ) (hfm : Measurable f)
    {c₁ a₁ c₂ a₂ : ℝ} (hc₁ : 0 < c₁) (ha₁ : 0 < a₁) (hc₂ : 0 < c₂) (ha₂ : 0 < a₂)
    (hlo : ∀ v, c₁ * Real.exp (-a₁ * ‖v‖ ^ 2) ≤ f v)
    (hhi : ∀ v, f v ≤ c₂ * Real.exp (-a₂ * ‖v‖ ^ 2)) :
    Integrable (fun v => f v * Real.log (f v)) := by
  refine ((gb_integrable_pow_mul_gaussian (E := E) 2 ha₂).const_mul
    (c₂ * (|Real.log c₁| + |Real.log c₂| + a₁))).mono'
    (hfm.mul (Real.measurable_log.comp hfm)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs]
  exact gb_mul_log_abs_le hc₁ ha₁ hc₂ ha₂ (norm_nonneg v) (hlo v) (hhi v)

/-- **Integrable entropy flux.** For a measurable kernel of polynomial growth and a measurable
density trapped between two Gaussians, the entropy flux is integrable for the collision measure. -/
theorem integrable_flux_of_gaussian_bounds (B : ℝ → ℝ → ℝ) (hBm : Measurable (Function.uncurry B))
    (hB0 : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) {C : ℝ} {k : ℕ}
    (hBk : ∀ r s, 0 ≤ s → s ≤ r → B r s ≤ C * (1 + r) ^ k)
    (f : E → ℝ) (hfm : Measurable f)
    {c₁ a₁ c₂ a₂ : ℝ} (hc₁ : 0 < c₁) (ha₁ : 0 < a₁) (hc₂ : 0 < c₂) (ha₂ : 0 < a₂)
    (hlo : ∀ v, c₁ * Real.exp (-a₁ * ‖v‖ ^ 2) ≤ f v)
    (hhi : ∀ v, f v ≤ c₂ * Real.exp (-a₂ * ‖v‖ ^ 2)) :
    Integrable (flux B f) (collMeasure E) := by
  have hm : Measurable (fun p : Unit × (E × E × sphere (0 : E) 1) => flux B f p.2) :=
    gb_measurable_flux B hBm (fun _ : Unit => f) (hfm.comp measurable_snd)
  have hm' : Measurable (flux B f) :=
    hm.comp ((measurable_const (a := (() : Unit))).prodMk measurable_id)
  refine (gb_integrable_dom (E := E)
    (2 * C * c₂ ^ 2 * (1 + |Real.log c₁| + |Real.log c₂| + a₁)) k ha₂).mono'
    hm'.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs]
  exact gb_flux_abs_le B hB0 hBk f hc₁ ha₁ hc₂ ha₂ hlo hhi q

/-- Shared core of the time dependent statements: an almost everywhere strongly measurable
entropy flux of a family trapped between two fixed Gaussians is integrable in time and
collision configuration. -/
theorem gb_integrable_flux_time (B : ℝ → ℝ → ℝ) (hB0 : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) {C : ℝ}
    {k : ℕ}
    (hBk : ∀ r s, 0 ≤ s → s ≤ r → B r s ≤ C * (1 + r) ^ k) (f : ℝ → E → ℝ) {t₁ t₂ : ℝ}
    (hF : AEStronglyMeasurable
      (fun p : ℝ × (E × E × sphere (0 : E) 1) => flux B (f p.1) p.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E)))
    {c₁ a₁ c₂ a₂ : ℝ} (hc₁ : 0 < c₁) (ha₁ : 0 < a₁) (hc₂ : 0 < c₂) (ha₂ : 0 < a₂)
    (hlo : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, c₁ * Real.exp (-a₁ * ‖v‖ ^ 2) ≤ f t v)
    (hhi : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, f t v ≤ c₂ * Real.exp (-a₂ * ‖v‖ ^ 2)) :
    Integrable (fun p : ℝ × (E × E × sphere (0 : E) 1) => flux B (f p.1) p.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E)) := by
  refine ((gb_integrable_dom (E := E)
    (2 * C * c₂ ^ 2 * (1 + |Real.log c₁| + |Real.log c₂| + a₁)) k ha₂).comp_snd
    (volume.restrict (Set.Ioc t₁ t₂))).mono' hF ?_
  filter_upwards [gb_ae_fst_mem (volume : Measure ℝ) (collMeasure E)
    (measurableSet_Ioc (a := t₁) (b := t₂))] with p hp
  rw [Real.norm_eq_abs]
  exact gb_flux_abs_le B hB0 hBk (f p.1) hc₁ ha₁ hc₂ ha₂
    (hlo p.1 (Set.Ioc_subset_Icc_self hp)) (hhi p.1 (Set.Ioc_subset_Icc_self hp)) p.2

/-- **Integrable entropy flux over a time interval.** For a jointly measurable family of densities
trapped between two fixed Gaussians on the interval, the entropy flux is integrable in time and
collision configuration. -/
theorem integrable_flux_time_of_gaussian_bounds (B : ℝ → ℝ → ℝ)
    (hBm : Measurable (Function.uncurry B)) (hB0 : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) {C : ℝ} {k : ℕ}
    (hBk : ∀ r s, 0 ≤ s → s ≤ r → B r s ≤ C * (1 + r) ^ k) (f : ℝ → E → ℝ)
    (hfm : Measurable (Function.uncurry f)) {t₁ t₂ : ℝ}
    {c₁ a₁ c₂ a₂ : ℝ} (hc₁ : 0 < c₁) (ha₁ : 0 < a₁) (hc₂ : 0 < c₂) (ha₂ : 0 < a₂)
    (hlo : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, c₁ * Real.exp (-a₁ * ‖v‖ ^ 2) ≤ f t v)
    (hhi : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, f t v ≤ c₂ * Real.exp (-a₂ * ‖v‖ ^ 2)) :
    Integrable (fun p : ℝ × (E × E × sphere (0 : E) 1) => flux B (f p.1) p.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E)) :=
  gb_integrable_flux_time B hB0 hBk f (gb_measurable_flux B hBm f hfm).aestronglyMeasurable
    hc₁ ha₁ hc₂ ha₂ hlo hhi

/-- **Joint measurability from continuity in time.** If the densities are continuous in time on
the closed interval and measurable in velocity, the entropy flux is almost everywhere strongly
measurable in time and collision configuration. -/
theorem aestronglyMeasurable_flux_time (B : ℝ → ℝ → ℝ) (hBm : Measurable (Function.uncurry B))
    (f : ℝ → E → ℝ) {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂)
    (hcont : ∀ v, ContinuousOn (fun t => f t v) (Set.Icc t₁ t₂))
    (hmeas : ∀ t ∈ Set.Icc t₁ t₂, Measurable (f t)) :
    AEStronglyMeasurable (fun p : ℝ × (E × E × sphere (0 : E) 1) => flux B (f p.1) p.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E)) := by
  have hclamp : ∀ t : ℝ, max t₁ (min t t₂) ∈ Set.Icc t₁ t₂ := fun t =>
    ⟨le_max_left _ _, max_le h12 (min_le_right _ _)⟩
  have hc : ∀ v, Continuous (fun t => f (max t₁ (min t t₂)) v) := fun v =>
    (hcont v).comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclamp
  have hm : Measurable (Function.uncurry (fun t => f (max t₁ (min t t₂)))) :=
    measurable_uncurry_of_continuous_of_measurable hc
      (fun t => hmeas (max t₁ (min t t₂)) (hclamp t))
  have hF : Measurable (fun p : ℝ × (E × E × sphere (0 : E) 1) =>
      flux B (f (max t₁ (min p.1 t₂))) p.2) :=
    gb_measurable_flux B hBm (fun t => f (max t₁ (min t t₂))) hm
  refine hF.aestronglyMeasurable.congr ?_
  filter_upwards [gb_ae_fst_mem (volume : Measure ℝ) (collMeasure E)
    (measurableSet_Ioc (a := t₁) (b := t₂))] with p hp
  have e : max t₁ (min p.1 t₂) = p.1 := by
    rw [min_eq_left hp.2, max_eq_right hp.1.le]
  rw [e]

/-- **Integrable entropy flux over a time interval, continuous in time.** The same conclusion for
densities that are continuous in time on the closed interval and measurable in velocity there. -/
theorem integrable_flux_time_of_gaussian_bounds' (B : ℝ → ℝ → ℝ)
    (hBm : Measurable (Function.uncurry B)) (hB0 : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) {C : ℝ} {k : ℕ}
    (hBk : ∀ r s, 0 ≤ s → s ≤ r → B r s ≤ C * (1 + r) ^ k) (f : ℝ → E → ℝ) {t₁ t₂ : ℝ}
    (hcont : ∀ v, ContinuousOn (fun t => f t v) (Set.Icc t₁ t₂))
    (hmeas : ∀ t ∈ Set.Icc t₁ t₂, Measurable (f t))
    {c₁ a₁ c₂ a₂ : ℝ} (hc₁ : 0 < c₁) (ha₁ : 0 < a₁) (hc₂ : 0 < c₂) (ha₂ : 0 < a₂)
    (hlo : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, c₁ * Real.exp (-a₁ * ‖v‖ ^ 2) ≤ f t v)
    (hhi : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, f t v ≤ c₂ * Real.exp (-a₂ * ‖v‖ ^ 2)) :
    Integrable (fun p : ℝ × (E × E × sphere (0 : E) 1) => flux B (f p.1) p.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E)) := by
  rcases le_or_gt t₁ t₂ with h12 | h12
  · exact gb_integrable_flux_time B hB0 hBk f
      (aestronglyMeasurable_flux_time B hBm f h12 hcont hmeas) hc₁ ha₁ hc₂ ha₂ hlo hhi
  · have h0 : (volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E) = 0 := by
      rw [Set.Ioc_eq_empty (not_lt.mpr h12.le), Measure.restrict_empty, Measure.zero_prod]
    rw [h0]
    exact integrable_zero_measure

end GbMeasure

/-! ## The Maxwellian and the minimum of H -/

section MxScalar

/-- For `x ≥ 0` and `y > 0` the number `x log x - x log y - x + y` is never negative. -/
theorem mx_gibbs_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * Real.log x - x * Real.log y - x + y := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul, sub_zero, sub_zero, zero_add]
    exact hy.le
  · have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy h)
    rw [Real.log_div hy.ne' h.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ y h.ne', mul_one] at h2
    linarith

/-- For `x ≥ 0` and `y > 0` the number `x log x - x log y - x + y` vanishes only when `x = y`. -/
theorem mx_gibbs_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log x - x * Real.log y - x + y = 0 ↔ x = y := by
  constructor
  · intro h0
    rcases hx.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul, sub_zero, sub_zero, zero_add] at h0
      exact absurd h0 hy.ne'
    · by_contra hne
      have hne1 : y / x ≠ 1 := fun hd => hne ((div_eq_one_iff_eq h.ne').mp hd).symm
      have h1 : Real.log (y / x) < y / x - 1 := Real.log_lt_sub_one_of_pos (div_pos hy h) hne1
      rw [Real.log_div hy.ne' h.ne'] at h1
      have h2 := mul_lt_mul_of_pos_left h1 h
      rw [mul_sub, mul_sub, mul_div_cancel₀ y h.ne', mul_one] at h2
      linarith
  · intro h
    rw [h]
    ring

/-- The normalising constant of a Maxwellian times the Gaussian integral gives back the density
parameter. -/
theorem mx_const_mul_rpow (ρ : ℝ) {T : ℝ} (hT : 0 < T) (n : ℝ) :
    ρ * (2 * Real.pi * T) ^ (-n / 2) * (Real.pi / (2 * T)⁻¹) ^ (n / 2) = ρ := by
  have hpos : 0 < 2 * Real.pi * T := mul_pos (mul_pos two_pos Real.pi_pos) hT
  have h : Real.pi / (2 * T)⁻¹ = 2 * Real.pi * T := by
    rw [div_inv_eq_mul]
    ring
  rw [h, mul_assoc, ← Real.rpow_add hpos, neg_div, neg_add_cancel, Real.rpow_zero, mul_one]

/-- The derivative of `x ↦ (π / x) ^ p` at a positive point. -/
theorem mx_hasDerivAt_rpow {b : ℝ} (hb : 0 < b) (p : ℝ) :
    HasDerivAt (fun x : ℝ => (Real.pi / x) ^ p) (-(p / b * (Real.pi / b) ^ p)) b := by
  have h1 : HasDerivAt (fun x : ℝ => Real.pi / x) (Real.pi * -(b ^ 2)⁻¹) b := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hb.ne').const_mul Real.pi
  refine (h1.rpow_const (p := p) (Or.inl (div_pos Real.pi_pos hb).ne')).congr_deriv ?_
  rw [Real.rpow_sub_one (div_pos Real.pi_pos hb).ne']
  field_simp

/-- If a nonzero square times a number vanishes, the number vanishes. -/
theorem mx_eq_zero_of_sq_mul {t a : ℝ} (h : t ^ 2 * a = 0) (ht : t ≠ 0) : a = 0 :=
  (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 ht)

end MxScalar

section MxAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Maxwellian with density `ρ`, mean velocity `u` and temperature `T`. -/
noncomputable def maxwellian (ρ : ℝ) (u : E) (T : ℝ) (v : E) : ℝ :=
  ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * T))

/-- A Maxwellian with positive density and positive temperature is positive at every velocity. -/
theorem maxwellian_pos {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u v : E) :
    0 < maxwellian ρ u T v := by
  rw [maxwellian]
  exact mul_pos (mul_pos hρ (Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hT) _))
    (Real.exp_pos _)

/-- A collision keeps the sum of the squared distances of the two velocities to a fixed vector. -/
theorem mx_post_sq (u v w ω : E) (hω : ‖ω‖ = 1) :
    ‖post1 v w ω - u‖ ^ 2 + ‖post2 v w ω - u‖ ^ 2 = ‖v - u‖ ^ 2 + ‖w - u‖ ^ 2 := by
  have h1 := post_energy v w ω hω
  have h2 : ⟪post1 v w ω, u⟫ + ⟪post2 v w ω, u⟫ = ⟪v, u⟫ + ⟪w, u⟫ := by
    rw [← inner_add_left, ← inner_add_left, post1_add_post2]
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  linarith

/-- Detailed balance: the product of two Maxwellian values is the same before and after a
collision. -/
theorem maxwellian_post (ρ : ℝ) (u : E) (T : ℝ) (v w ω : E) (hω : ‖ω‖ = 1) :
    maxwellian ρ u T (post1 v w ω) * maxwellian ρ u T (post2 v w ω)
      = maxwellian ρ u T v * maxwellian ρ u T w := by
  have h : Real.exp (-‖post1 v w ω - u‖ ^ 2 / (2 * T))
        * Real.exp (-‖post2 v w ω - u‖ ^ 2 / (2 * T))
      = Real.exp (-‖v - u‖ ^ 2 / (2 * T)) * Real.exp (-‖w - u‖ ^ 2 / (2 * T)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← add_div, ← add_div, ← neg_add, ← neg_add,
      mx_post_sq u v w ω hω]
  simp only [maxwellian]
  linear_combination (ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)) ^ 2 * h

/-- Gain minus loss vanishes for a Maxwellian, for every collision along a unit direction. -/
theorem gainLoss_maxwellian (ρ : ℝ) (u : E) (T : ℝ) (v w ω : E) (hω : ‖ω‖ = 1) :
    gainLoss (maxwellian ρ u T) v w ω = 0 := by
  rw [gainLoss, maxwellian_post ρ u T v w ω hω, sub_self]

/-- The entropy flux density of a Maxwellian vanishes at every collision configuration. -/
theorem flux_maxwellian (B : ℝ → ℝ → ℝ) (ρ : ℝ) (u : E) (T : ℝ)
    (q : E × E × sphere (0 : E) 1) : flux B (maxwellian ρ u T) q = 0 := by
  rw [flux, gainLoss_maxwellian ρ u T q.1 q.2.1 q.2.2 (norm_eq_of_mem_sphere q.2.2), mul_zero,
    zero_mul]

/-- The dissipation density of a Maxwellian vanishes at every collision configuration. -/
theorem mx_diss_maxwellian (B : ℝ → ℝ → ℝ) (ρ : ℝ) (u : E) (T : ℝ)
    (q : E × E × sphere (0 : E) 1) : diss B (maxwellian ρ u T) q = 0 := by
  rw [diss, gainLoss_maxwellian ρ u T q.1 q.2.1 q.2.2 (norm_eq_of_mem_sphere q.2.2), zero_mul,
    mul_zero]

/-- The logarithm of a Maxwellian is a quadratic function of the velocity. -/
theorem mx_log_maxwellian {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u v : E) :
    Real.log (maxwellian ρ u T v)
      = Real.log (ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2))
        - ‖v - u‖ ^ 2 / (2 * T) := by
  have hc : ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2) ≠ 0 :=
    (mul_pos hρ (Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hT) _)).ne'
  rw [maxwellian, Real.log_mul hc (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- A number times the logarithm of a Maxwellian, written out as a quadratic expression. -/
theorem mx_mul_log_maxwellian {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u v : E) (a : ℝ) :
    a * Real.log (maxwellian ρ u T v)
      = Real.log (ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)) * a
        - (2 * T)⁻¹ * (‖v - u‖ ^ 2 * a) := by
  rw [mx_log_maxwellian hρ hT u v]
  ring

/-- The squared distance to `u` times a number, expanded around the origin. -/
theorem mx_norm_sub_sq_mul (a : ℝ) (u v : E) :
    ‖v - u‖ ^ 2 * a = ‖v‖ ^ 2 * a - 2 * ⟪u, a • v⟫ + ‖u‖ ^ 2 * a := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v u]
  ring

/-- A Maxwellian is its normalising constant times a Gaussian in the distance to the mean. -/
theorem mx_maxwellian_eq (ρ : ℝ) (u : E) (T : ℝ) (v : E) :
    maxwellian ρ u T v = ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)
      * Real.exp (-(2 * T)⁻¹ * ‖v - u‖ ^ 2) := by
  have h : -‖v - u‖ ^ 2 / (2 * T) = -(2 * T)⁻¹ * ‖v - u‖ ^ 2 := by ring
  rw [maxwellian, h]

/-- The centred Maxwellian is its normalising constant times a centred Gaussian. -/
theorem mx_maxwellian_zero (ρ T : ℝ) (w : E) :
    maxwellian ρ 0 T w = ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)
      * Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2) := by
  rw [mx_maxwellian_eq, sub_zero]

/-- A Maxwellian with mean `u` is the centred one shifted by `u`. -/
theorem mx_maxwellian_sub (ρ : ℝ) (u : E) (T : ℝ) (v : E) :
    maxwellian ρ 0 T (v - u) = maxwellian ρ u T v := by
  rw [maxwellian, maxwellian, sub_zero]

/-- The centred Maxwellian is an even function. -/
theorem mx_maxwellian_zero_neg (ρ T : ℝ) (w : E) :
    maxwellian ρ 0 T (-w) = maxwellian ρ 0 T w := by
  rw [maxwellian, maxwellian, sub_zero, sub_zero, norm_neg]

/-- The energy density of the centred Maxwellian, with the normalising constant in front. -/
theorem mx_sq_mul_maxwellian_zero (ρ T : ℝ) (w : E) :
    ‖w‖ ^ 2 * maxwellian ρ 0 T w = ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)
      * (‖w‖ ^ 2 * Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2)) := by
  rw [mx_maxwellian_zero]
  ring

/-- The momentum density of a Maxwellian in terms of the centred one. -/
theorem mx_maxwellian_smul_shift (ρ : ℝ) (u : E) (T : ℝ) (v : E) :
    maxwellian ρ u T v • v
      = maxwellian ρ 0 T (v - u) • (v - u) + maxwellian ρ 0 T (v - u) • u := by
  rw [mx_maxwellian_sub, ← smul_add, sub_add_cancel]

/-- The energy density of a Maxwellian in terms of the centred one. -/
theorem mx_sq_mul_maxwellian_shift (ρ : ℝ) (u : E) (T : ℝ) (v : E) :
    ‖v - u - -u‖ ^ 2 * maxwellian ρ 0 T (v - u) = ‖v‖ ^ 2 * maxwellian ρ u T v := by
  rw [sub_neg_eq_add, sub_add_cancel, mx_maxwellian_sub]

/-- Solving the moment equations for the temperature, once the mean velocity is known. -/
theorem mx_moment_solve {d ρ K V : ℝ} (hd : 0 < d) (hρ : 0 < ρ) (u : E) (hV : 0 < V)
    (hVeq : V = K - 2 * ⟪u, ρ • u⟫ + ‖u‖ ^ 2 * ρ) :
    ∃ T : ℝ, 0 < T ∧ K = ρ * (‖u‖ ^ 2 + d * T) := by
  refine ⟨V / (d * ρ), div_pos hV (mul_pos hd hρ), ?_⟩
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hVeq
  rw [← mul_div_assoc, mul_div_mul_left _ _ hd.ne', mul_add, mul_div_cancel₀ V hρ.ne', hVeq]
  ring

end MxAlgebra

section MxMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The collision operator vanishes on every Maxwellian: a Maxwellian is an equilibrium. -/
theorem collisionOp_maxwellian (B : ℝ → ℝ → ℝ) (ρ : ℝ) (u : E) (T : ℝ) (v : E) :
    collisionOp B (maxwellian ρ u T) v = 0 := by
  rw [collisionOp]
  refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
  show kern B v p.1 p.2 * gainLoss (maxwellian ρ u T) v p.1 p.2 = 0
  rw [gainLoss_maxwellian ρ u T v p.1 p.2 (norm_eq_of_mem_sphere p.2), mul_zero]

/-- The entropy production of a Maxwellian vanishes. -/
theorem entropyProduction_maxwellian (B : ℝ → ℝ → ℝ) (ρ : ℝ) (u : E) (T : ℝ) :
    entropyProduction B (maxwellian ρ u T) = 0 := by
  have h : ∫ q, diss B (maxwellian ρ u T) q ∂(collMeasure E) = 0 :=
    integral_eq_zero_of_ae (ae_of_all _ fun q => mx_diss_maxwellian B ρ u T q)
  rw [entropyProduction, h, mul_zero]

/-- A density with finite mass and finite energy has a finite momentum. -/
theorem mx_integrable_smul_self (g : E → ℝ) (hg : Integrable g)
    (hg2 : Integrable (fun v => ‖v‖ ^ 2 * g v)) : Integrable (fun v => g v • v) := by
  have hb : Integrable (fun v => ‖g v‖ + ‖‖v‖ ^ 2 * g v‖) := hg.norm.add hg2.norm
  refine hb.mono' (hg.aestronglyMeasurable.smul aestronglyMeasurable_id)
    (ae_of_all _ fun v => ?_)
  have h1 : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]
  calc ‖g v • v‖ = ‖g v‖ * ‖v‖ := norm_smul _ _
    _ ≤ ‖g v‖ * (1 + ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖g v‖ + ‖‖v‖ ^ 2 * g v‖ := by
        rw [norm_mul, norm_pow, norm_norm]
        ring

/-- The squared distance to a point times a density of finite mass and energy is integrable. -/
theorem mx_integrable_norm_sub_sq_mul (g : E → ℝ) (u : E) (hg : Integrable g)
    (hg2 : Integrable (fun v => ‖v‖ ^ 2 * g v)) :
    Integrable (fun v => ‖v - u‖ ^ 2 * g v) := by
  have h : Integrable (fun v => ‖v‖ ^ 2 * g v - 2 * ⟪u, g v • v⟫ + ‖u‖ ^ 2 * g v) :=
    (hg2.sub ((Integrable.const_inner (𝕜 := ℝ) u (mx_integrable_smul_self g hg hg2)).const_mul
      2)).add (hg.const_mul (‖u‖ ^ 2))
  exact h.congr (ae_of_all _ fun v => (mx_norm_sub_sq_mul (g v) u v).symm)

/-- The second moment about a point, expressed through mass, momentum and energy. -/
theorem mx_integral_norm_sub_sq_mul (g : E → ℝ) (u : E) (hg : Integrable g)
    (hg2 : Integrable (fun v => ‖v‖ ^ 2 * g v)) :
    ∫ v, ‖v - u‖ ^ 2 * g v
      = (∫ v, ‖v‖ ^ 2 * g v) - 2 * ⟪u, ∫ v, g v • v⟫ + ‖u‖ ^ 2 * ∫ v, g v := by
  have h1 : Integrable (fun v => g v • v) := mx_integrable_smul_self g hg hg2
  have h2 : Integrable (fun v => 2 * ⟪u, g v • v⟫) :=
    (Integrable.const_inner (𝕜 := ℝ) u h1).const_mul 2
  have h3 : Integrable (fun v => ‖u‖ ^ 2 * g v) := hg.const_mul (‖u‖ ^ 2)
  have h4 : Integrable (fun v => ‖v‖ ^ 2 * g v - 2 * ⟪u, g v • v⟫) := hg2.sub h2
  calc ∫ v, ‖v - u‖ ^ 2 * g v
      = ∫ v, (‖v‖ ^ 2 * g v - 2 * ⟪u, g v • v⟫ + ‖u‖ ^ 2 * g v) :=
        integral_congr_ae (ae_of_all _ fun v => mx_norm_sub_sq_mul (g v) u v)
    _ = (∫ v, ‖v‖ ^ 2 * g v) - 2 * ⟪u, ∫ v, g v • v⟫ + ‖u‖ ^ 2 * ∫ v, g v := by
        rw [integral_add h4 h3, integral_sub hg2 h2, integral_const_mul, integral_const_mul,
          integral_inner (𝕜 := ℝ) h1 u]

/-- A density of finite mass and energy times the logarithm of a Maxwellian is integrable. -/
theorem mx_integrable_mul_log_maxwellian {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u : E)
    (g : E → ℝ) (hg : Integrable g) (hg2 : Integrable (fun v => ‖v‖ ^ 2 * g v)) :
    Integrable (fun v => g v * Real.log (maxwellian ρ u T v)) := by
  have h : Integrable (fun v =>
      Real.log (ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)) * g v
        - (2 * T)⁻¹ * (‖v - u‖ ^ 2 * g v)) :=
    (hg.const_mul (Real.log (ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)))).sub
      ((mx_integrable_norm_sub_sq_mul g u hg hg2).const_mul (2 * T)⁻¹)
  exact h.congr (ae_of_all _ fun v => (mx_mul_log_maxwellian hρ hT u v (g v)).symm)

/-- The integral of a density against the logarithm of a Maxwellian only sees the mass, the
momentum and the energy of the density. -/
theorem mx_integral_mul_log_maxwellian {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u : E)
    (g : E → ℝ) (hg : Integrable g) (hg2 : Integrable (fun v => ‖v‖ ^ 2 * g v)) :
    ∫ v, g v * Real.log (maxwellian ρ u T v)
      = Real.log (ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)) * (∫ v, g v)
        - (2 * T)⁻¹
          * ((∫ v, ‖v‖ ^ 2 * g v) - 2 * ⟪u, ∫ v, g v • v⟫ + ‖u‖ ^ 2 * ∫ v, g v) := by
  have h1 : Integrable (fun v =>
      Real.log (ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)) * g v) :=
    hg.const_mul (Real.log (ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)))
  have h2 : Integrable (fun v => (2 * T)⁻¹ * (‖v - u‖ ^ 2 * g v)) :=
    (mx_integrable_norm_sub_sq_mul g u hg hg2).const_mul (2 * T)⁻¹
  calc ∫ v, g v * Real.log (maxwellian ρ u T v)
      = ∫ v, (Real.log (ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)) * g v
          - (2 * T)⁻¹ * (‖v - u‖ ^ 2 * g v)) :=
        integral_congr_ae (ae_of_all _ fun v => mx_mul_log_maxwellian hρ hT u v (g v))
    _ = Real.log (ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)) * (∫ v, g v)
        - (2 * T)⁻¹
          * ((∫ v, ‖v‖ ^ 2 * g v) - 2 * ⟪u, ∫ v, g v • v⟫ + ‖u‖ ^ 2 * ∫ v, g v) := by
        rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
          mx_integral_norm_sub_sq_mul g u hg hg2]

/-- A centred Gaussian times the squared norm is integrable. -/
theorem mx_integrable_sq_gauss {b : ℝ} (hb : 0 < b) :
    Integrable (fun w : E => ‖w‖ ^ 2 * Real.exp (-b * ‖w‖ ^ 2)) := by
  have hc : Continuous (fun w : E => ‖w‖ ^ 2 * Real.exp (-b * ‖w‖ ^ 2)) := by fun_prop
  refine (gb_integrable_pow_mul_gaussian (E := E) 2 hb).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg w) (le_add_of_nonneg_left zero_le_one) 2) (Real.exp_pos _).le

/-- A Maxwellian of positive temperature is integrable. -/
theorem integrable_maxwellian (ρ : ℝ) (u : E) {T : ℝ} (hT : 0 < T) :
    Integrable (maxwellian ρ u T) := by
  have h := ((gb_integrable_gaussian (E := E) (inv_pos.mpr (mul_pos two_pos hT))).comp_sub_right
    u).const_mul (ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  exact h.congr (ae_of_all _ fun v => (mx_maxwellian_eq ρ u T v).symm)

/-- A centred Maxwellian of positive temperature has finite energy. -/
theorem mx_integrable_norm_sq_maxwellian_zero (ρ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun w : E => ‖w‖ ^ 2 * maxwellian ρ 0 T w) := by
  have h := (mx_integrable_sq_gauss (E := E) (inv_pos.mpr (mul_pos two_pos hT))).const_mul
    (ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  exact h.congr (ae_of_all _ fun w => (mx_sq_mul_maxwellian_zero ρ T w).symm)

/-- A Maxwellian of positive temperature has finite energy. -/
theorem mx_integrable_norm_sq_maxwellian (ρ : ℝ) (u : E) {T : ℝ} (hT : 0 < T) :
    Integrable (fun v => ‖v‖ ^ 2 * maxwellian ρ u T v) := by
  have h1 : Integrable (fun w : E => ‖w - -u‖ ^ 2 * maxwellian ρ 0 T w) :=
    mx_integrable_norm_sub_sq_mul (maxwellian ρ 0 T) (-u) (integrable_maxwellian ρ 0 hT)
      (mx_integrable_norm_sq_maxwellian_zero ρ hT)
  exact (h1.comp_sub_right u).congr
    (ae_of_all _ fun v => mx_sq_mul_maxwellian_shift ρ u T v)

/-- Under equal mass, momentum and energy, the difference of the two `H` values is the integral of
the relative entropy density, which is integrable. -/
theorem mx_Hfun_sub {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u : E) (f : E → ℝ)
    (hf : Integrable f) (hf2 : Integrable (fun v => ‖v‖ ^ 2 * f v))
    (hfH : Integrable (fun v => f v * Real.log (f v)))
    (hmass : ∫ v, f v = ∫ v, maxwellian ρ u T v)
    (hmom : ∫ v, f v • v = ∫ v, maxwellian ρ u T v • v)
    (hen : ∫ v, ‖v‖ ^ 2 * f v = ∫ v, ‖v‖ ^ 2 * maxwellian ρ u T v) :
    Integrable (fun v => f v * Real.log (f v) - f v * Real.log (maxwellian ρ u T v) - f v
        + maxwellian ρ u T v) ∧
      ∫ v, (f v * Real.log (f v) - f v * Real.log (maxwellian ρ u T v) - f v
        + maxwellian ρ u T v) = Hfun f - Hfun (maxwellian ρ u T) := by
  have hM : Integrable (maxwellian ρ u T) := integrable_maxwellian ρ u hT
  have hM2 := mx_integrable_norm_sq_maxwellian ρ u hT
  have hfM := mx_integrable_mul_log_maxwellian hρ hT u f hf hf2
  have key : ∫ v, f v * Real.log (maxwellian ρ u T v)
      = ∫ v, maxwellian ρ u T v * Real.log (maxwellian ρ u T v) := by
    rw [mx_integral_mul_log_maxwellian hρ hT u f hf hf2,
      mx_integral_mul_log_maxwellian hρ hT u (maxwellian ρ u T) hM hM2, hmass, hmom, hen]
  have i1 : Integrable (fun v =>
      f v * Real.log (f v) - f v * Real.log (maxwellian ρ u T v)) := hfH.sub hfM
  have i2 : Integrable (fun v =>
      f v * Real.log (f v) - f v * Real.log (maxwellian ρ u T v) - f v) := i1.sub hf
  refine ⟨i2.add hM, ?_⟩
  rw [integral_add i2 hM, integral_sub i1 hf, integral_sub hfH hfM, key, hmass, Hfun, Hfun]
  ring

/-- **Gibbs inequality, same moments form.** Among nonnegative densities with the mass, momentum
and energy of a Maxwellian, the Maxwellian has the least `H`, and only it attains the minimum. -/
theorem Hfun_maxwellian_le_of_same_moments {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u : E)
    (f : E → ℝ) (hf0 : ∀ v, 0 ≤ f v) (hf : Integrable f)
    (hf2 : Integrable (fun v => ‖v‖ ^ 2 * f v))
    (hfH : Integrable (fun v => f v * Real.log (f v)))
    (hmass : ∫ v, f v = ∫ v, maxwellian ρ u T v)
    (hmom : ∫ v, f v • v = ∫ v, maxwellian ρ u T v • v)
    (hen : ∫ v, ‖v‖ ^ 2 * f v = ∫ v, ‖v‖ ^ 2 * maxwellian ρ u T v) :
    Hfun (maxwellian ρ u T) ≤ Hfun f ∧
      (Hfun f = Hfun (maxwellian ρ u T) ↔ f =ᵐ[volume] maxwellian ρ u T) := by
  obtain ⟨hint, heq⟩ := mx_Hfun_sub hρ hT u f hf hf2 hfH hmass hmom hen
  have hnn : (0 : E → ℝ) ≤ fun v => f v * Real.log (f v)
      - f v * Real.log (maxwellian ρ u T v) - f v + maxwellian ρ u T v :=
    fun v => mx_gibbs_nonneg (hf0 v) (maxwellian_pos hρ hT u v)
  constructor
  · exact sub_nonneg.mp ((integral_nonneg hnn).trans_eq heq)
  · rw [← sub_eq_zero, ← heq, integral_eq_zero_iff_of_nonneg hnn hint]
    exact Filter.eventually_congr (ae_of_all _ fun v =>
      mx_gibbs_eq_zero_iff (hf0 v) (maxwellian_pos hρ hT u v))

/-- Differentiating the Gaussian integral under the integral sign in the width parameter. -/
theorem mx_hasDerivAt_gauss {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun x : ℝ => ∫ w : E, Real.exp (-x * ‖w‖ ^ 2))
      (∫ w : E, -‖w‖ ^ 2 * Real.exp (-b * ‖w‖ ^ 2)) b := by
  have hball : ∀ x ∈ ball b (b / 2), b / 2 < x := by
    intro x hx
    rw [Real.ball_eq_Ioo] at hx
    linarith [hx.1]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (x : ℝ) (w : E) => Real.exp (-x * ‖w‖ ^ 2))
    (F' := fun (x : ℝ) (w : E) => -‖w‖ ^ 2 * Real.exp (-x * ‖w‖ ^ 2))
    (bound := fun w : E => ‖w‖ ^ 2 * Real.exp (-(b / 2) * ‖w‖ ^ 2))
    (half_pos hb) ?_ (gb_integrable_gaussian hb) ?_ ?_ (mx_integrable_sq_gauss (half_pos hb))
    ?_).2
  · exact Filter.Eventually.of_forall fun x =>
      (by fun_prop : Continuous fun w : E => Real.exp (-x * ‖w‖ ^ 2)).aestronglyMeasurable
  · exact (by fun_prop :
      Continuous fun w : E => -‖w‖ ^ 2 * Real.exp (-b * ‖w‖ ^ 2)).aestronglyMeasurable
  · refine ae_of_all _ fun w x hx => ?_
    show ‖-‖w‖ ^ 2 * Real.exp (-x * ‖w‖ ^ 2)‖ ≤ ‖w‖ ^ 2 * Real.exp (-(b / 2) * ‖w‖ ^ 2)
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (sq_nonneg ‖w‖),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (hball x hx).le) (sq_nonneg ‖w‖))) (sq_nonneg ‖w‖)
  · exact ae_of_all _ fun w x _ =>
      (((hasDerivAt_neg x).mul_const (‖w‖ ^ 2)).exp).congr_deriv (by ring)

/-- The second moment of a centred Gaussian. -/
theorem mx_integral_sq_gauss {b : ℝ} (hb : 0 < b) :
    ∫ w : E, ‖w‖ ^ 2 * Real.exp (-b * ‖w‖ ^ 2)
      = (Module.finrank ℝ E : ℝ) / 2 / b
        * (Real.pi / b) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  have heq : (fun x : ℝ => ∫ w : E, Real.exp (-x * ‖w‖ ^ 2))
      =ᶠ[nhds b] fun x => (Real.pi / x) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    filter_upwards [Ioi_mem_nhds hb] with x hx
    exact GaussianFourier.integral_rexp_neg_mul_sq_norm hx
  have h := ((mx_hasDerivAt_rpow hb ((Module.finrank ℝ E : ℝ) / 2)).congr_of_eventuallyEq
    heq).unique (mx_hasDerivAt_gauss (E := E) hb)
  have h2 : ∫ w : E, -‖w‖ ^ 2 * Real.exp (-b * ‖w‖ ^ 2)
      = -∫ w : E, ‖w‖ ^ 2 * Real.exp (-b * ‖w‖ ^ 2) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun w => neg_mul _ _)
  rw [h2] at h
  exact (neg_injective h).symm

/-- The first moment of an even density vanishes. -/
theorem mx_integral_smul_self_of_even (g : E → ℝ) (hg : ∀ w, g (-w) = g w) :
    ∫ w, g w • w = 0 := by
  have h1 : ∫ w : E, g (-w) • (-w) = ∫ w, g w • w :=
    integral_neg_eq_self (fun w : E => g w • w) volume
  have h2 : ∫ w : E, g (-w) • (-w) = -∫ w, g w • w := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show g (-w) • (-w) = -(g w • w)
    rw [hg w, smul_neg]
  have h3 : (2 : ℝ) • ∫ w, g w • w = 0 :=
    (two_smul ℝ _).trans (eq_neg_iff_add_eq_zero.mp (h1.symm.trans h2))
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- The mass of a centred Maxwellian is its density parameter. -/
theorem mx_integral_maxwellian_zero (ρ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ w : E, maxwellian ρ 0 T w = ρ := by
  calc ∫ w : E, maxwellian ρ 0 T w
      = ∫ w : E, ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)
          * Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2) :=
        integral_congr_ae (ae_of_all _ fun w => mx_maxwellian_zero ρ T w)
    _ = ρ := by
        rw [integral_const_mul,
          GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.mpr (mul_pos two_pos hT)),
          mx_const_mul_rpow ρ hT]

/-- The energy of a centred Maxwellian. -/
theorem mx_integral_norm_sq_maxwellian_zero (ρ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ w : E, ‖w‖ ^ 2 * maxwellian ρ 0 T w = ρ * ((Module.finrank ℝ E : ℝ) * T) := by
  have hd : (Module.finrank ℝ E : ℝ) / 2 / (2 * T)⁻¹ = (Module.finrank ℝ E : ℝ) * T := by
    rw [div_inv_eq_mul]
    ring
  calc ∫ w : E, ‖w‖ ^ 2 * maxwellian ρ 0 T w
      = ∫ w : E, ρ * (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)
          * (‖w‖ ^ 2 * Real.exp (-(2 * T)⁻¹ * ‖w‖ ^ 2)) :=
        integral_congr_ae (ae_of_all _ fun w => mx_sq_mul_maxwellian_zero ρ T w)
    _ = ρ * ((Module.finrank ℝ E : ℝ) * T) := by
        rw [integral_const_mul, mx_integral_sq_gauss (inv_pos.mpr (mul_pos two_pos hT)), hd]
        linear_combination ((Module.finrank ℝ E : ℝ) * T)
          * mx_const_mul_rpow ρ hT (Module.finrank ℝ E : ℝ)

/-- **Mass of a Maxwellian.** The integral of a Maxwellian is its density parameter. -/
theorem integral_maxwellian (ρ : ℝ) (u : E) {T : ℝ} (hT : 0 < T) :
    ∫ v, maxwellian ρ u T v = ρ := by
  calc ∫ v, maxwellian ρ u T v = ∫ v, maxwellian ρ 0 T (v - u) :=
        integral_congr_ae (ae_of_all _ fun v => (mx_maxwellian_sub ρ u T v).symm)
    _ = ∫ w, maxwellian ρ 0 T w := integral_sub_right_eq_self (maxwellian ρ 0 T) u
    _ = ρ := mx_integral_maxwellian_zero ρ hT

/-- **Momentum of a Maxwellian.** It is the density times the mean velocity. -/
theorem integral_maxwellian_smul (ρ : ℝ) (u : E) {T : ℝ} (hT : 0 < T) :
    ∫ v, maxwellian ρ u T v • v = ρ • u := by
  have h0 : Integrable (maxwellian ρ (0 : E) T) := integrable_maxwellian ρ 0 hT
  have h1 : Integrable (fun w : E => maxwellian ρ 0 T w • w) :=
    mx_integrable_smul_self (maxwellian ρ 0 T) h0 (mx_integrable_norm_sq_maxwellian_zero ρ hT)
  have h2 : Integrable (fun w : E => maxwellian ρ 0 T w • u) := h0.smul_const u
  calc ∫ v, maxwellian ρ u T v • v
      = ∫ v, (maxwellian ρ 0 T (v - u) • (v - u) + maxwellian ρ 0 T (v - u) • u) :=
        integral_congr_ae (ae_of_all _ fun v => mx_maxwellian_smul_shift ρ u T v)
    _ = ∫ w, (maxwellian ρ 0 T w • w + maxwellian ρ 0 T w • u) :=
        integral_sub_right_eq_self
          (fun w : E => maxwellian ρ 0 T w • w + maxwellian ρ 0 T w • u) u
    _ = ρ • u := by
        rw [integral_add h1 h2, integral_smul_const, mx_integral_maxwellian_zero ρ hT,
          mx_integral_smul_self_of_even (maxwellian ρ 0 T)
            (fun w => mx_maxwellian_zero_neg ρ T w), zero_add]

/-- **Energy of a Maxwellian.** The second moment is the density times the squared mean speed
plus the dimension times the temperature. -/
theorem integral_norm_sq_maxwellian (ρ : ℝ) (u : E) {T : ℝ} (hT : 0 < T) :
    ∫ v, ‖v‖ ^ 2 * maxwellian ρ u T v
      = ρ * (‖u‖ ^ 2 + (Module.finrank ℝ E : ℝ) * T) := by
  calc ∫ v, ‖v‖ ^ 2 * maxwellian ρ u T v
      = ∫ v, ‖v - u - -u‖ ^ 2 * maxwellian ρ 0 T (v - u) :=
        integral_congr_ae (ae_of_all _ fun v => (mx_sq_mul_maxwellian_shift ρ u T v).symm)
    _ = ∫ w, ‖w - -u‖ ^ 2 * maxwellian ρ 0 T w :=
        integral_sub_right_eq_self (fun w : E => ‖w - -u‖ ^ 2 * maxwellian ρ 0 T w) u
    _ = ρ * (‖u‖ ^ 2 + (Module.finrank ℝ E : ℝ) * T) := by
        rw [mx_integral_norm_sub_sq_mul (maxwellian ρ 0 T) (-u) (integrable_maxwellian ρ 0 hT)
            (mx_integrable_norm_sq_maxwellian_zero ρ hT),
          mx_integral_norm_sq_maxwellian_zero ρ hT,
          mx_integral_smul_self_of_even (maxwellian ρ 0 T)
            (fun w => mx_maxwellian_zero_neg ρ T w),
          mx_integral_maxwellian_zero ρ hT, inner_zero_right, norm_neg]
        ring

/-- **Gibbs inequality.** Among nonnegative densities with mass `ρ`, momentum `ρ u` and energy
`ρ (‖u‖² + d T)`, the Maxwellian has the least `H`, and only it attains the minimum. -/
theorem Hfun_maxwellian_le {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u : E) (f : E → ℝ)
    (hf0 : ∀ v, 0 ≤ f v) (hf : Integrable f) (hf2 : Integrable (fun v => ‖v‖ ^ 2 * f v))
    (hfH : Integrable (fun v => f v * Real.log (f v)))
    (hmass : ∫ v, f v = ρ) (hmom : ∫ v, f v • v = ρ • u)
    (hen : ∫ v, ‖v‖ ^ 2 * f v = ρ * (‖u‖ ^ 2 + (Module.finrank ℝ E : ℝ) * T)) :
    Hfun (maxwellian ρ u T) ≤ Hfun f ∧
      (Hfun f = Hfun (maxwellian ρ u T) ↔ f =ᵐ[volume] maxwellian ρ u T) :=
  Hfun_maxwellian_le_of_same_moments hρ hT u f hf0 hf hf2 hfH
    (hmass.trans (integral_maxwellian ρ u hT).symm)
    (hmom.trans (integral_maxwellian_smul ρ u hT).symm)
    (hen.trans (integral_norm_sq_maxwellian ρ u hT).symm)

end MxMeasure

section MxParams

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniqueness of the parameters.** Two parameter triples with positive density and the same
mass, momentum and energy values are equal. -/
theorem maxwellian_params_unique [Nontrivial E] {ρ ρ' T T' : ℝ} {u u' : E} (hρ : 0 < ρ)
    (h0 : ρ = ρ') (h1 : ρ • u = ρ' • u')
    (h2 : ρ * (‖u‖ ^ 2 + (Module.finrank ℝ E : ℝ) * T)
      = ρ' * (‖u'‖ ^ 2 + (Module.finrank ℝ E : ℝ) * T')) :
    ρ = ρ' ∧ u = u' ∧ T = T' := by
  have hu : u = u' := by
    rw [← h0] at h1
    exact smul_right_injective E hρ.ne' h1
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := E)).ne'
  rw [← h0, ← hu] at h2
  exact ⟨h0, hu, mul_left_cancel₀ hd (add_left_cancel (mul_left_cancel₀ hρ.ne' h2))⟩

end MxParams

section MxExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A nonnegative density of positive mass has a positive second moment about every point, since
a single point carries no volume. -/
theorem mx_integral_norm_sub_sq_pos [Nontrivial E] (f : E → ℝ) (hf0 : ∀ v, 0 ≤ f v)
    (hf : Integrable f) (hf2 : Integrable (fun v => ‖v‖ ^ 2 * f v)) (hmass : 0 < ∫ v, f v)
    (u : E) : 0 < ∫ v, ‖v - u‖ ^ 2 * f v := by
  have hnn : ∀ v, 0 ≤ ‖v - u‖ ^ 2 * f v := fun v => mul_nonneg (sq_nonneg _) (hf0 v)
  have hsupp : 0 < volume (Function.support f) :=
    (integral_pos_iff_support_of_nonneg (f := f) hf0 hf).mp hmass
  have hsub : Function.support f \ {u} ⊆ Function.support (fun v => ‖v - u‖ ^ 2 * f v) := by
    intro v hv
    have hvu : v ≠ u := fun h => hv.2 (Set.mem_singleton_iff.mpr h)
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvu))) hv.1
  have hpos : 0 < volume (Function.support f \ {u}) := by
    rw [measure_diff_null (measure_singleton u)]
    exact hsupp
  exact (integral_pos_iff_support_of_nonneg (f := fun v => ‖v - u‖ ^ 2 * f v) hnn
    (mx_integrable_norm_sub_sq_mul f u hf hf2)).mpr (hpos.trans_le (measure_mono hsub))

/-- **Existence.** A nonnegative density of positive mass and finite energy shares its mass,
momentum and energy with a Maxwellian of positive density and positive temperature. -/
theorem exists_maxwellian_same_moments [Nontrivial E] (f : E → ℝ) (hf0 : ∀ v, 0 ≤ f v)
    (hf : Integrable f) (hf2 : Integrable (fun v => ‖v‖ ^ 2 * f v)) (hmass : 0 < ∫ v, f v) :
    ∃ (ρ : ℝ) (u : E) (T : ℝ), 0 < ρ ∧ 0 < T ∧ ∫ v, f v = ρ ∧ ∫ v, f v • v = ρ • u ∧
      ∫ v, ‖v‖ ^ 2 * f v = ρ * (‖u‖ ^ 2 + (Module.finrank ℝ E : ℝ) * T) := by
  obtain ⟨u, hu⟩ : ∃ u : E, ∫ v, f v • v = (∫ v, f v) • u :=
    ⟨(∫ v, f v)⁻¹ • ∫ v, f v • v, (smul_inv_smul₀ hmass.ne' _).symm⟩
  have hV := mx_integral_norm_sub_sq_pos f hf0 hf hf2 hmass u
  have hVeq := mx_integral_norm_sub_sq_mul f u hf hf2
  rw [hu] at hVeq
  obtain ⟨T, hT, hK⟩ := mx_moment_solve
    (Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))) hmass u hV hVeq
  exact ⟨∫ v, f v, u, T, hmass, hT, rfl, hu, hK⟩

/-- **Minimum of `H`.** A nonnegative density of positive mass, finite energy and finite `H` shares
its mass, momentum and energy with a Maxwellian, which has the least `H` and alone attains it. -/
theorem H_min_at_maxwellian [Nontrivial E] (f : E → ℝ) (hf0 : ∀ v, 0 ≤ f v) (hf : Integrable f)
    (hf2 : Integrable (fun v => ‖v‖ ^ 2 * f v))
    (hfH : Integrable (fun v => f v * Real.log (f v))) (hmass : 0 < ∫ v, f v) :
    ∃ (ρ : ℝ) (u : E) (T : ℝ), 0 < ρ ∧ 0 < T ∧
      ∫ v, maxwellian ρ u T v = ∫ v, f v ∧
      ∫ v, maxwellian ρ u T v • v = ∫ v, f v • v ∧
      ∫ v, ‖v‖ ^ 2 * maxwellian ρ u T v = ∫ v, ‖v‖ ^ 2 * f v ∧
      Hfun (maxwellian ρ u T) ≤ Hfun f ∧
      (Hfun f = Hfun (maxwellian ρ u T) ↔ f =ᵐ[volume] maxwellian ρ u T) := by
  obtain ⟨ρ, u, T, hρ, hT, h0, h1, h2⟩ := exists_maxwellian_same_moments f hf0 hf hf2 hmass
  obtain ⟨hle, heq⟩ := Hfun_maxwellian_le hρ hT u f hf0 hf hf2 hfH h0 h1 h2
  exact ⟨ρ, u, T, hρ, hT, (integral_maxwellian ρ u hT).trans h0.symm,
    (integral_maxwellian_smul ρ u hT).trans h1.symm,
    (integral_norm_sq_maxwellian ρ u hT).trans h2.symm, hle, heq⟩

end MxExistence

/-! ## The H-theorem for the full equation on the whole space -/

section ProductHelpers

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ] {μa : Measure α} {μb : Measure β} {μc : Measure γ} {μd : Measure δ}
  [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd]

/-- Sections in the first variable of a function integrable on a triple product. -/
theorem integrable_section_prod {F : α × β × γ → ℝ}
    (hF : Integrable F (μa.prod (μb.prod μc))) :
    ∀ᵐ a ∂μa, Integrable (fun y : β × γ => F (a, y)) (μb.prod μc) :=
  hF.prod_right_ae

/-- Integrating out the last of four variables keeps integrability in the first three. -/
theorem integrable_integral_last {F : α × β × γ × δ → ℝ}
    (hF : Integrable F (μa.prod (μb.prod (μc.prod μd)))) :
    Integrable (fun p : α × β × γ => ∫ y, F (p.1, p.2.1, p.2.2, y) ∂μd)
      (μa.prod (μb.prod μc)) := by
  have a1 := measurePreserving_prodAssoc μb μc μd
  have a2 := (MeasurePreserving.id μa).prod a1
  have a3 := measurePreserving_prodAssoc μa (μb.prod μc) μd
  exact ((a2.comp a3).integrable_comp_of_integrable hF).integral_prod_left

end ProductHelpers

section LineDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative of `φ log φ` along a direction, for a positive `φ` differentiable along it. -/
theorem hasLineDerivAt_mul_log {φ : E → ℝ} {x v : E} (hd : LineDifferentiableAt ℝ φ x v)
    (hpos : 0 < φ x) :
    HasLineDerivAt ℝ (fun y => φ y * Real.log (φ y))
      (lineDeriv ℝ φ x v * (1 + Real.log (φ x))) x v := by
  have e : x + (0 : ℝ) • v = x := by rw [zero_smul, add_zero]
  have h1 : HasDerivAt (fun s : ℝ => φ (x + s • v)) (lineDeriv ℝ φ x v) 0 := hd.hasLineDerivAt
  have hp : 0 < φ (x + (0 : ℝ) • v) := by
    rw [e]
    exact hpos
  have h2 := hasDerivAt_mul_log_comp h1 hp
  rw [e] at h2
  exact h2

end LineDerivative

section Transport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The integral over the whole space of a derivative along a fixed direction vanishes when the
function and that derivative are integrable. This is the vanishing of the streaming term; no
decay at infinity is assumed beyond integrability. -/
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

/-- Boltzmann's `H` functional on phase space: the integral of `f log f` over position and
velocity. -/
noncomputable def HfunX (F : E → E → ℝ) : ℝ :=
  ∫ z : E × E, F z.1 z.2 * Real.log (F z.1 z.2) ∂((volume : Measure E).prod (volume : Measure E))

/-- If the entropy flux is integrable over time, position and collision configurations, then
`Q(f) (1 + log f)` is integrable over time, position and velocity. -/
theorem integrable_collisionOp_mul_time_space (B : ℝ → ℝ → ℝ) (f : ℝ → E → E → ℝ) {t₁ t₂ : ℝ}
    (hflux : Integrable
      (fun p : ℝ × E × (E × E × sphere (0 : E) 1) => flux B (f p.1 p.2.1) p.2.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod ((volume : Measure E).prod (collMeasure E)))) :
    Integrable (fun p : ℝ × E × E =>
        collisionOp B (f p.1 p.2.1) p.2.2 * (1 + Real.log (f p.1 p.2.1 p.2.2)))
      ((volume.restrict (Set.Ioc t₁ t₂)).prod ((volume : Measure E).prod
      (volume : Measure E))) := by
  refine (integrable_integral_last hflux).congr (ae_of_all _ fun x => ?_)
  exact (collisionOp_mul_eq_integral_flux B (f x.1 x.2.1) x.2.2).symm

/-- At one time: the phase-space integral of the collision part of the `H` rate is minus the
entropy production integrated over position. -/
theorem integral_collision_part (B : ℝ → ℝ → ℝ) (F : E → E → ℝ) (hpos : ∀ x v, 0 < F x v)
    (hQ : Integrable (fun z : E × E => collisionOp B (F z.1) z.2 * (1 + Real.log (F z.1 z.2)))
      ((volume : Measure E).prod (volume : Measure E)))
    (hfl : Integrable (fun y : E × (E × E × sphere (0 : E) 1) => flux B (F y.1) y.2)
      ((volume : Measure E).prod (collMeasure E))) :
    ∫ z : E × E, collisionOp B (F z.1) z.2 * (1 + Real.log (F z.1 z.2))
        ∂((volume : Measure E).prod (volume : Measure E))
      = -∫ x, entropyProduction B (F x) := by
  rw [integral_prod _ hQ, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hfl.prod_right_ae] with x hx
  exact collision_entropy B (F x) (hpos x) hx

/-- At one time: the phase-space integral of the streaming part of the `H` rate vanishes. -/
theorem integral_transport_part (F : E → E → ℝ) (hpos : ∀ x v, 0 < F x v)
    (hdx : ∀ x v, LineDifferentiableAt ℝ (fun y => F y v) x v)
    (hF : Integrable (fun z : E × E => F z.1 z.2 * Real.log (F z.1 z.2))
      ((volume : Measure E).prod (volume : Measure E)))
    (htr : Integrable (fun z : E × E =>
        lineDeriv ℝ (fun y => F y z.2) z.1 z.2 * (1 + Real.log (F z.1 z.2)))
      ((volume : Measure E).prod (volume : Measure E))) :
    ∫ z : E × E, lineDeriv ℝ (fun y => F y z.2) z.1 z.2 * (1 + Real.log (F z.1 z.2))
        ∂((volume : Measure E).prod (volume : Measure E)) = 0 := by
  rw [integral_prod_symm _ htr]
  have h0 : ∀ᵐ v ∂(volume : Measure E),
      ∫ x, lineDeriv ℝ (fun y => F y v) x v * (1 + Real.log (F x v)) = 0 := by
    filter_upwards [hF.prod_left_ae, htr.prod_left_ae] with v h1 h2
    exact integral_lineDeriv_eq_zero (fun x => F x v * Real.log (F x v))
      (fun x => lineDeriv ℝ (fun y => F y v) x v * (1 + Real.log (F x v))) v h1 h2
      (fun x => hasLineDerivAt_mul_log (hdx x v) (hpos x v))
  rw [integral_congr_ae h0, integral_zero]

/-- **Boltzmann's H-theorem for the full equation on the whole space.** Let `f t x v` be positive
on `[t₁, t₂]`, continuous in time there, differentiable in position along the velocity, and
satisfy `∂ₜ f + v · ∇ₓ f = Q(f)` at every time of `(t₁, t₂)`, every position and every velocity.
If `H` is finite at `t₁`, and `f log f`, its streaming term and the entropy flux are integrable
over the interval, then `H` is finite at `t₂`, it changes by minus the entropy production
integrated over position and time, and `H(t₂) ≤ H(t₁)`. -/
theorem H_theorem_transport (B : ℝ → ℝ → ℝ) (hB : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s)
    (f : ℝ → E → E → ℝ)
    {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) (hpos : ∀ t ∈ Set.Icc t₁ t₂, ∀ x v, 0 < f t x v)
    (hcont : ∀ x v, ContinuousOn (fun t => f t x v) (Set.Icc t₁ t₂))
    (hdx : ∀ t ∈ Set.Ioc t₁ t₂, ∀ x v, LineDifferentiableAt ℝ (fun y => f t y v) x v)
    (hsol : ∀ t ∈ Set.Ioo t₁ t₂, ∀ x v, HasDerivAt (fun s => f s x v)
      (collisionOp B (f t x) v - lineDeriv ℝ (fun y => f t y v) x v) t)
    (hH : Integrable (fun z : E × E => f t₁ z.1 z.2 * Real.log (f t₁ z.1 z.2))
      ((volume : Measure E).prod (volume : Measure E)))
    (hHt : Integrable (fun p : ℝ × E × E => f p.1 p.2.1 p.2.2 * Real.log (f p.1 p.2.1 p.2.2))
      ((volume.restrict (Set.Ioc t₁ t₂)).prod ((volume : Measure E).prod (volume : Measure E))))
    (htr : Integrable (fun p : ℝ × E × E =>
        lineDeriv ℝ (fun y => f p.1 y p.2.2) p.2.1 p.2.2 * (1 + Real.log (f p.1 p.2.1 p.2.2)))
      ((volume.restrict (Set.Ioc t₁ t₂)).prod ((volume : Measure E).prod (volume : Measure E))))
    (hflux : Integrable
      (fun p : ℝ × E × (E × E × sphere (0 : E) 1) => flux B (f p.1 p.2.1) p.2.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod ((volume : Measure E).prod (collMeasure E)))) :
    Integrable (fun z : E × E => f t₂ z.1 z.2 * Real.log (f t₂ z.1 z.2))
        ((volume : Measure E).prod (volume : Measure E)) ∧
      HfunX (f t₂) - HfunX (f t₁)
        = -∫ t in Set.Ioc t₁ t₂, ∫ x, entropyProduction B (f t x) ∧
      HfunX (f t₂) ≤ HfunX (f t₁) := by
  have hQ := integrable_collisionOp_mul_time_space B f hflux
  have hg' : Integrable (Function.uncurry fun (t : ℝ) (z : E × E) =>
      (collisionOp B (f t z.1) z.2 - lineDeriv ℝ (fun y => f t y z.2) z.1 z.2)
        * (1 + Real.log (f t z.1 z.2)))
      ((volume.restrict (Set.Ioc t₁ t₂)).prod ((volume : Measure E).prod (volume : Measure E))) :=
    (hQ.sub htr).congr (ae_of_all _ fun p => (sub_mul _ _ _).symm)
  have key := integral_sub_of_hasDerivAt
    (μ := (volume : Measure E).prod (volume : Measure E)) h12
    (fun t z => f t z.1 z.2 * Real.log (f t z.1 z.2))
    (fun t z => (collisionOp B (f t z.1) z.2 - lineDeriv ℝ (fun y => f t y z.2) z.1 z.2)
      * (1 + Real.log (f t z.1 z.2)))
    (fun z => Real.continuous_mul_log.comp_continuousOn (hcont z.1 z.2))
    (fun z t ht => hasDerivAt_mul_log_comp (hsol t ht z.1 z.2)
      (hpos t (Set.Ioo_subset_Icc_self ht) z.1 z.2))
    hg' hH
  have hmem : ∀ᵐ t ∂(volume.restrict (Set.Ioc t₁ t₂)), t ∈ Set.Ioc t₁ t₂ :=
    ae_restrict_mem measurableSet_Ioc
  have hrate : ∀ᵐ t ∂(volume.restrict (Set.Ioc t₁ t₂)),
      ∫ z : E × E, (collisionOp B (f t z.1) z.2 - lineDeriv ℝ (fun y => f t y z.2) z.1 z.2)
          * (1 + Real.log (f t z.1 z.2)) ∂((volume : Measure E).prod (volume : Measure E))
        = -∫ x, entropyProduction B (f t x) := by
    filter_upwards [hmem, integrable_section_prod hQ, integrable_section_prod htr,
      integrable_section_prod hHt, integrable_section_prod hflux] with t hm hQt htrt hHtt hflt
    have hp : ∀ x v, 0 < f t x v := hpos t (Set.Ioc_subset_Icc_self hm)
    have hsplit : ∫ z : E × E,
        (collisionOp B (f t z.1) z.2 - lineDeriv ℝ (fun y => f t y z.2) z.1 z.2)
          * (1 + Real.log (f t z.1 z.2)) ∂((volume : Measure E).prod (volume : Measure E))
        = ∫ z : E × E, collisionOp B (f t z.1) z.2 * (1 + Real.log (f t z.1 z.2))
            ∂((volume : Measure E).prod (volume : Measure E))
          - ∫ z : E × E, lineDeriv ℝ (fun y => f t y z.2) z.1 z.2
              * (1 + Real.log (f t z.1 z.2))
            ∂((volume : Measure E).prod (volume : Measure E)) := by
      rw [← integral_sub hQt htrt]
      exact integral_congr_ae (ae_of_all _ fun z => sub_mul _ _ _)
    rw [hsplit, integral_collision_part B (f t) hp hQt hflt,
      integral_transport_part (f t) hp (hdx t hm) hHtt htrt, sub_zero]
  have hbal : HfunX (f t₂) - HfunX (f t₁)
      = -∫ t in Set.Ioc t₁ t₂, ∫ x, entropyProduction B (f t x) := by
    rw [← integral_neg]
    exact key.2.trans (integral_congr_ae hrate)
  have hnn : 0 ≤ ∫ t in Set.Ioc t₁ t₂, ∫ x, entropyProduction B (f t x) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht => integral_nonneg fun x =>
      entropyProduction_nonneg B hB (f t x) (hpos t (Set.Ioc_subset_Icc_self ht) x)
  exact ⟨key.1, hbal, by linarith⟩

end Transport

/-! ## Conservation laws -/

section WeightedAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A collision invariant: a function `φ` of the velocity with `φ v + φ w = φ v' + φ w'` in every
collision. -/
def CollisionInvariant (φ : E → ℝ) : Prop :=
  ∀ v w ω : E, ‖ω‖ = 1 → φ v + φ w = φ (post1 v w ω) + φ (post2 v w ω)

/-- The constant `1` is a collision invariant (mass). -/
theorem collisionInvariant_one : CollisionInvariant (fun _ : E => (1 : ℝ)) :=
  fun _ _ _ _ => (rfl : (1 : ℝ) + 1 = 1 + 1)

/-- Each component `⟪e, v⟫` of the velocity is a collision invariant (momentum). -/
theorem collisionInvariant_inner (e : E) : CollisionInvariant (fun v : E => ⟪e, v⟫) := by
  intro v w ω _
  rw [← inner_add_right, ← inner_add_right, post1_add_post2]

/-- `‖v‖²` is a collision invariant (kinetic energy). -/
theorem collisionInvariant_norm_sq : CollisionInvariant (fun v : E => ‖v‖ ^ 2) :=
  fun v w ω hω => (post_energy v w ω hω).symm

/-- The collision rate density weighted by a function `φ` of the first velocity. -/
def wflux (B : ℝ → ℝ → ℝ) (f φ : E → ℝ) (q : E × E × sphere (0 : E) 1) : ℝ :=
  kern B q.1 q.2.1 q.2.2 * gainLoss f q.1 q.2.1 q.2.2 * φ q.1

theorem wflux_swapMap (B : ℝ → ℝ → ℝ) (f φ : E → ℝ) (q : E × E × sphere (0 : E) 1) :
    wflux B f φ (swapMap q)
      = kern B q.1 q.2.1 q.2.2 * gainLoss f q.1 q.2.1 q.2.2 * φ q.2.1 := by
  simp only [wflux, swapMap]
  rw [kern_swap, gainLoss_swap]

theorem wflux_collMap (B : ℝ → ℝ → ℝ) (f φ : E → ℝ) (q : E × E × sphere (0 : E) 1) :
    wflux B f φ (collMap q)
      = -(kern B q.1 q.2.1 q.2.2 * gainLoss f q.1 q.2.1 q.2.2)
        * φ (post1 q.1 q.2.1 q.2.2) := by
  simp only [wflux, collMap]
  rw [kern_post _ _ _ _ (norm_eq_of_mem_sphere q.2.2),
    gainLoss_post _ _ _ _ (norm_eq_of_mem_sphere q.2.2)]
  ring

theorem wflux_swapMap_collMap (B : ℝ → ℝ → ℝ) (f φ : E → ℝ) (q : E × E × sphere (0 : E) 1) :
    wflux B f φ (swapMap (collMap q))
      = -(kern B q.1 q.2.1 q.2.2 * gainLoss f q.1 q.2.1 q.2.2)
        * φ (post2 q.1 q.2.1 q.2.2) := by
  rw [wflux_swapMap]
  simp only [collMap]
  rw [kern_post _ _ _ _ (norm_eq_of_mem_sphere q.2.2),
    gainLoss_post _ _ _ _ (norm_eq_of_mem_sphere q.2.2)]
  ring

/-- For a collision invariant the four images of the weighted rate under the two symmetries
cancel. -/
theorem wflux_sum (B : ℝ → ℝ → ℝ) (f φ : E → ℝ) (hφ : CollisionInvariant φ)
    (q : E × E × sphere (0 : E) 1) :
    wflux B f φ q + wflux B f φ (swapMap q) + wflux B f φ (collMap q)
      + wflux B f φ (swapMap (collMap q)) = 0 := by
  rw [wflux_swapMap, wflux_collMap, wflux_swapMap_collMap, wflux]
  have h := hφ q.1 q.2.1 q.2.2 (norm_eq_of_mem_sphere q.2.2)
  linear_combination (kern B q.1 q.2.1 q.2.2 * gainLoss f q.1 q.2.1 q.2.2) * h

end WeightedAlgebra

section Conservation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `Q(f)(v) φ(v)` is the integral of the weighted collision rate over the partner velocity and
the direction. -/
theorem collisionOp_mul_eq_integral_wflux (B : ℝ → ℝ → ℝ) (f φ : E → ℝ) (v : E) :
    collisionOp B f v * φ v
      = ∫ p : E × sphere (0 : E) 1, wflux B f φ (v, p)
        ∂((volume : Measure E).prod (volume : Measure E).toSphere) := by
  simp only [collisionOp, wflux]
  rw [← integral_mul_const]

/-- **Collision invariants are conserved by the collision operator**: the integral of `Q(f) φ`
over velocities vanishes for every collision invariant `φ` whose weighted rate is integrable. -/
theorem integral_collisionOp_mul_invariant (B : ℝ → ℝ → ℝ) (f φ : E → ℝ)
    (hφ : CollisionInvariant φ) (hint : Integrable (wflux B f φ) (collMeasure E)) :
    ∫ v, collisionOp B f v * φ v = 0 := by
  have h0 : ∫ v, collisionOp B f v * φ v = ∫ q, wflux B f φ q ∂(collMeasure E) := by
    rw [integral_prod _ hint]
    exact integral_congr_ae (ae_of_all _ fun v => collisionOp_mul_eq_integral_wflux B f φ v)
  have hS := measurePreserving_swapMap (E := E)
  have hC := measurePreserving_collMap (E := E)
  have i1 : Integrable (fun q => wflux B f φ (swapMap q)) (collMeasure E) :=
    hS.integrable_comp_of_integrable hint
  have i2 : Integrable (fun q => wflux B f φ (collMap q)) (collMeasure E) :=
    hC.integrable_comp_of_integrable hint
  have i3 : Integrable (fun q => wflux B f φ (swapMap (collMap q))) (collMeasure E) :=
    hC.integrable_comp_of_integrable i1
  have e1 : ∫ q, wflux B f φ (swapMap q) ∂(collMeasure E)
      = ∫ q, wflux B f φ q ∂(collMeasure E) := integral_comp_of_measurePreserving hS hint
  have e2 : ∫ q, wflux B f φ (collMap q) ∂(collMeasure E)
      = ∫ q, wflux B f φ q ∂(collMeasure E) := integral_comp_of_measurePreserving hC hint
  have e3 : ∫ q, wflux B f φ (swapMap (collMap q)) ∂(collMeasure E)
      = ∫ q, wflux B f φ q ∂(collMeasure E) :=
    (integral_comp_of_measurePreserving hC i1).trans e1
  have i12 : Integrable (fun q => wflux B f φ q + wflux B f φ (swapMap q)) (collMeasure E) :=
    hint.add i1
  have i123 : Integrable
      (fun q => wflux B f φ q + wflux B f φ (swapMap q) + wflux B f φ (collMap q))
      (collMeasure E) := i12.add i2
  have hsum : ∫ q, (wflux B f φ q + wflux B f φ (swapMap q) + wflux B f φ (collMap q)
      + wflux B f φ (swapMap (collMap q))) ∂(collMeasure E) = 0 :=
    integral_eq_zero_of_ae (ae_of_all _ fun q => wflux_sum B f φ hφ q)
  rw [integral_add i123 i3, integral_add i12 i2, integral_add hint i1, e1, e2, e3] at hsum
  rw [h0]
  linarith

/-- If the weighted collision rate is integrable over time and collision configurations, then
`Q(f) φ` is integrable over time and velocity. -/
theorem integrable_collisionOp_mul_weight_time (B : ℝ → ℝ → ℝ) (f : ℝ → E → ℝ) (φ : E → ℝ)
    {t₁ t₂ : ℝ}
    (hw : Integrable (fun p : ℝ × (E × E × sphere (0 : E) 1) => wflux B (f p.1) φ p.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E))) :
    Integrable (Function.uncurry fun (t : ℝ) (v : E) => collisionOp B (f t) v * φ v)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (volume : Measure E)) := by
  have hassoc := measurePreserving_prodAssoc (volume.restrict (Set.Ioc t₁ t₂)) (volume : Measure E)
    ((volume : Measure E).prod (volume : Measure E).toSphere)
  have h2 := (hassoc.integrable_comp_of_integrable hw).integral_prod_left
  refine h2.congr (ae_of_all _ fun x => ?_)
  exact (collisionOp_mul_eq_integral_wflux B (f x.1) φ x.2).symm

/-- **Conservation law along the Boltzmann equation.** For a collision invariant `φ`, the moment
`∫ f φ` of a solution is the same at `t₂` as at `t₁`, as soon as it is finite at `t₁` and the
weighted collision rate is integrable over the interval. -/
theorem conservation (B : ℝ → ℝ → ℝ) (f : ℝ → E → ℝ) (φ : E → ℝ) (hφ : CollisionInvariant φ)
    {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂)
    (hcont : ∀ v, ContinuousOn (fun t => f t v) (Set.Icc t₁ t₂))
    (hsol : ∀ t ∈ Set.Ioo t₁ t₂, ∀ v, HasDerivAt (fun s => f s v) (collisionOp B (f t) v) t)
    (h1 : Integrable (fun v => f t₁ v * φ v))
    (hw : Integrable (fun p : ℝ × (E × E × sphere (0 : E) 1) => wflux B (f p.1) φ p.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E))) :
    Integrable (fun v => f t₂ v * φ v) ∧ ∫ v, f t₂ v * φ v = ∫ v, f t₁ v * φ v := by
  have key := integral_sub_of_hasDerivAt (μ := (volume : Measure E)) h12
    (fun t v => f t v * φ v) (fun t v => collisionOp B (f t) v * φ v)
    (fun v => (hcont v).mul continuousOn_const)
    (fun v t ht => (hsol t ht v).mul_const (φ v))
    (integrable_collisionOp_mul_weight_time B f φ hw) h1
  have hsec : ∀ᵐ t ∂(volume.restrict (Set.Ioc t₁ t₂)),
      Integrable (wflux B (f t) φ) (collMeasure E) := hw.prod_right_ae
  have hrate : (fun t => ∫ v, collisionOp B (f t) v * φ v)
      =ᵐ[volume.restrict (Set.Ioc t₁ t₂)] 0 := by
    filter_upwards [hsec] with t ht
    exact integral_collisionOp_mul_invariant B (f t) φ hφ ht
  have h0 : (∫ v, f t₂ v * φ v) - ∫ v, f t₁ v * φ v = 0 :=
    key.2.trans (integral_eq_zero_of_ae hrate)
  exact ⟨key.1, sub_eq_zero.mp h0⟩

end Conservation

/-! ## Solutions trapped between two Gaussians -/

section GaussianClassWeights

variable {E : Type*} [NormedAddCommGroup E]

/-- The weight `1` has quadratic growth. -/
theorem weight_one_le (v : E) : |(1 : ℝ)| ≤ 1 * (1 + ‖v‖) ^ 2 := by
  rw [abs_one, one_mul]
  nlinarith [norm_nonneg v]

/-- The weight `‖v‖²` has quadratic growth. -/
theorem weight_norm_sq_le (v : E) : |‖v‖ ^ 2| ≤ 1 * (1 + ‖v‖) ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), one_mul]
  nlinarith [norm_nonneg v]

end GaussianClassWeights

section GaussianClassPointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise bound of a weighted collision rate by a polynomial times a Gaussian in the two
velocities, for a nonnegative density below a Gaussian and a weight of quadratic growth. -/
theorem wflux_abs_le (B : ℝ → ℝ → ℝ) (hB0 : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) {C : ℝ} {k : ℕ}
    (hBk : ∀ r s, 0 ≤ s → s ≤ r → B r s ≤ C * (1 + r) ^ k) (f : E → ℝ) (hf0 : ∀ v, 0 ≤ f v)
    {c a : ℝ}
    (hhi : ∀ v, f v ≤ c * Real.exp (-a * ‖v‖ ^ 2)) (φ : E → ℝ) {K : ℝ}
    (hφ : ∀ v, |φ v| ≤ K * (1 + ‖v‖) ^ 2) (q : E × E × sphere (0 : E) 1) :
    |wflux B f φ q| ≤ 2 * C * c ^ 2 * K
      * ((1 + ‖q.1‖) ^ (k + 2) * Real.exp (-a * ‖q.1‖ ^ 2)
        * ((1 + ‖q.2.1‖) ^ k * Real.exp (-a * ‖q.2.1‖ ^ 2))) := by
  have hK0 : 0 ≤ kern B q.1 q.2.1 (q.2.2 : E) :=
    kern_nonneg B hB0 _ _ _ (norm_eq_of_mem_sphere q.2.2)
  have hK := gb_kern_le B hB0 hBk q.1 q.2.1 (q.2.2 : E) (norm_eq_of_mem_sphere q.2.2)
  have hG := gb_gainLoss_abs_le f hf0 hhi q.1 q.2.1 (q.2.2 : E) (norm_eq_of_mem_sphere q.2.2)
  have hKb : 0 ≤ C * ((1 + ‖q.1‖) ^ k * (1 + ‖q.2.1‖) ^ k) := hK0.trans hK
  rw [wflux, abs_mul, abs_mul, abs_of_nonneg hK0]
  exact (mul_le_mul (mul_le_mul hK hG (abs_nonneg _) hKb) (hφ q.1) (abs_nonneg _)
    (mul_nonneg hKb ((abs_nonneg _).trans hG))).trans_eq (by ring)

/-- The weight `⟪e, v⟫` has quadratic growth. -/
theorem weight_inner_le (e v : E) : |⟪e, v⟫| ≤ ‖e‖ * (1 + ‖v‖) ^ 2 := by
  have h1 := abs_real_inner_le_norm e v
  have h2 : ‖e‖ * ‖v‖ ≤ ‖e‖ * (1 + ‖v‖) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg v]) (norm_nonneg e)
  exact h1.trans h2

end GaussianClassPointwise

section GaussianClass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A weighted collision rate of a jointly measurable family of densities is jointly measurable
in the parameter and the collision configuration. -/
theorem measurable_wflux {T : Type*} [MeasurableSpace T] (B : ℝ → ℝ → ℝ)
    (hBm : Measurable (Function.uncurry B)) (g : T → E → ℝ)
    (hg : Measurable (Function.uncurry g)) (φ : E → ℝ) (hφ : Measurable φ) :
    Measurable (fun p : T × (E × E × sphere (0 : E) 1) => wflux B (g p.1) φ p.2) := by
  have c1 : Continuous (fun q : E × E × sphere (0 : E) 1 =>
      (‖q.1 - q.2.1‖, |⟪q.1 - q.2.1, (q.2.2 : E)⟫|)) := by fun_prop
  have c3 : Continuous (fun q : E × E × sphere (0 : E) 1 => post1 q.1 q.2.1 (q.2.2 : E)) := by
    simp only [post1]
    fun_prop
  have c4 : Continuous (fun q : E × E × sphere (0 : E) 1 => post2 q.1 q.2.1 (q.2.2 : E)) := by
    simp only [post2]
    fun_prop
  have mk : Measurable (fun p : T × (E × E × sphere (0 : E) 1) =>
      kern B p.2.1 p.2.2.1 (p.2.2.2 : E)) :=
    hBm.comp (c1.measurable.comp measurable_snd)
  have m1 : Measurable (fun p : T × (E × E × sphere (0 : E) 1) =>
      g p.1 (post1 p.2.1 p.2.2.1 (p.2.2.2 : E))) :=
    hg.comp (measurable_fst.prodMk (c3.measurable.comp measurable_snd))
  have m2 : Measurable (fun p : T × (E × E × sphere (0 : E) 1) =>
      g p.1 (post2 p.2.1 p.2.2.1 (p.2.2.2 : E))) :=
    hg.comp (measurable_fst.prodMk (c4.measurable.comp measurable_snd))
  have m3 : Measurable (fun p : T × (E × E × sphere (0 : E) 1) => g p.1 p.2.1) :=
    hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have m4 : Measurable (fun p : T × (E × E × sphere (0 : E) 1) => g p.1 p.2.2.1) :=
    hg.comp (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  exact (mk.mul ((m1.mul m2).sub (m3.mul m4))).mul
    (hφ.comp (measurable_fst.comp measurable_snd))

/-- Joint measurability of a weighted collision rate from continuity in time. -/
theorem aestronglyMeasurable_wflux_time (B : ℝ → ℝ → ℝ)
    (hBm : Measurable (Function.uncurry B)) (f : ℝ → E → ℝ) {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂)
    (hcont : ∀ v, ContinuousOn (fun t => f t v) (Set.Icc t₁ t₂))
    (hmeas : ∀ t ∈ Set.Icc t₁ t₂, Measurable (f t)) (φ : E → ℝ) (hφ : Measurable φ) :
    AEStronglyMeasurable (fun p : ℝ × (E × E × sphere (0 : E) 1) => wflux B (f p.1) φ p.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E)) := by
  have hclamp : ∀ t : ℝ, max t₁ (min t t₂) ∈ Set.Icc t₁ t₂ := fun t =>
    ⟨le_max_left _ _, max_le h12 (min_le_right _ _)⟩
  have hc : ∀ v, Continuous (fun t => f (max t₁ (min t t₂)) v) := fun v =>
    (hcont v).comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclamp
  have hm : Measurable (Function.uncurry (fun t => f (max t₁ (min t t₂)))) :=
    measurable_uncurry_of_continuous_of_measurable hc
      (fun t => hmeas (max t₁ (min t t₂)) (hclamp t))
  have hF : Measurable (fun p : ℝ × (E × E × sphere (0 : E) 1) =>
      wflux B (f (max t₁ (min p.1 t₂))) φ p.2) :=
    measurable_wflux B hBm (fun t => f (max t₁ (min t t₂))) hm φ hφ
  refine hF.aestronglyMeasurable.congr ?_
  filter_upwards [gb_ae_fst_mem (volume : Measure ℝ) (collMeasure E)
    (measurableSet_Ioc (a := t₁) (b := t₂))] with p hp
  have e : max t₁ (min p.1 t₂) = p.1 := by
    rw [min_eq_left hp.2, max_eq_right hp.1.le]
  rw [e]

/-- A weighted collision rate is integrable in time and collision configuration, for nonnegative
densities below a fixed Gaussian, a kernel of polynomial growth and a weight of quadratic
growth. -/
theorem integrable_wflux_time (B : ℝ → ℝ → ℝ) (hBm : Measurable (Function.uncurry B))
    (hB0 : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) {C : ℝ} {k : ℕ}
    (hBk : ∀ r s, 0 ≤ s → s ≤ r → B r s ≤ C * (1 + r) ^ k)
    (f : ℝ → E → ℝ) {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂)
    (hcont : ∀ v, ContinuousOn (fun t => f t v) (Set.Icc t₁ t₂))
    (hmeas : ∀ t ∈ Set.Icc t₁ t₂, Measurable (f t)) {c a : ℝ} (ha : 0 < a)
    (hf0 : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, 0 ≤ f t v)
    (hhi : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, f t v ≤ c * Real.exp (-a * ‖v‖ ^ 2))
    (φ : E → ℝ) (hφm : Measurable φ) {K : ℝ} (hφ : ∀ v, |φ v| ≤ K * (1 + ‖v‖) ^ 2) :
    Integrable (fun p : ℝ × (E × E × sphere (0 : E) 1) => wflux B (f p.1) φ p.2)
      ((volume.restrict (Set.Ioc t₁ t₂)).prod (collMeasure E)) := by
  refine ((gb_integrable_dom (E := E) (2 * C * c ^ 2 * K) k ha).comp_snd
    (volume.restrict (Set.Ioc t₁ t₂))).mono'
    (aestronglyMeasurable_wflux_time B hBm f h12 hcont hmeas φ hφm) ?_
  filter_upwards [gb_ae_fst_mem (volume : Measure ℝ) (collMeasure E)
    (measurableSet_Ioc (a := t₁) (b := t₂))] with p hp
  rw [Real.norm_eq_abs]
  exact wflux_abs_le B hB0 hBk (f p.1) (hf0 p.1 (Set.Ioc_subset_Icc_self hp))
    (hhi p.1 (Set.Ioc_subset_Icc_self hp)) φ hφ p.2

/-- A nonnegative measurable density below a Gaussian has finite moments against weights of
quadratic growth. -/
theorem integrable_mul_weight (g : E → ℝ) (hgm : Measurable g) (hg0 : ∀ v, 0 ≤ g v) {c a : ℝ}
    (ha : 0 < a) (hhi : ∀ v, g v ≤ c * Real.exp (-a * ‖v‖ ^ 2)) (φ : E → ℝ)
    (hφm : Measurable φ) {K : ℝ} (hφ : ∀ v, |φ v| ≤ K * (1 + ‖v‖) ^ 2) :
    Integrable (fun v => g v * φ v) := by
  refine ((gb_integrable_pow_mul_gaussian (E := E) 2 ha).const_mul (c * K)).mono'
    (hgm.mul hφm).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 v)]
  exact (mul_le_mul (hhi v) (hφ v) (abs_nonneg _) ((hg0 v).trans (hhi v))).trans_eq (by ring)

/-- A nonnegative measurable density below a Gaussian has an integrable momentum density. -/
theorem integrable_smul_self (g : E → ℝ) (hgm : Measurable g) (hg0 : ∀ v, 0 ≤ g v) {c a : ℝ}
    (ha : 0 < a) (hhi : ∀ v, g v ≤ c * Real.exp (-a * ‖v‖ ^ 2)) :
    Integrable (fun v => g v • v) := by
  refine ((gb_integrable_pow_mul_gaussian (E := E) 1 ha).const_mul c).mono'
    (hgm.smul measurable_id).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg0 v)]
  have h1 : ‖v‖ ≤ (1 + ‖v‖) ^ 1 := by
    rw [pow_one]
    exact le_add_of_nonneg_left zero_le_one
  exact (mul_le_mul (hhi v) h1 (norm_nonneg v) ((hg0 v).trans (hhi v))).trans_eq (by ring)

/-- Two momentum integrals agree as soon as all their components agree. -/
theorem integral_smul_eq_of_inner {g h : E → ℝ} (hg : Integrable (fun v => g v • v))
    (hh : Integrable (fun v => h v • v))
    (H : ∀ e : E, ∫ v, g v * ⟪e, v⟫ = ∫ v, h v * ⟪e, v⟫) :
    ∫ v, g v • v = ∫ v, h v • v := by
  refine ext_inner_left ℝ fun e => ?_
  rw [← integral_inner hg e, ← integral_inner hh e]
  simp only [real_inner_smul_right]
  exact H e

/-- **Conservation laws for solutions below a Gaussian.** For a nonnegative solution of the
Boltzmann equation that stays below a fixed Gaussian, every measurable collision invariant of
quadratic growth has a finite moment that does not change in time. No integrability is
assumed. -/
theorem conservation_of_gaussian_bound (B : ℝ → ℝ → ℝ) (hBm : Measurable (Function.uncurry B))
    (hB0 : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) {C : ℝ} {k : ℕ}
    (hBk : ∀ r s, 0 ≤ s → s ≤ r → B r s ≤ C * (1 + r) ^ k)
    (f : ℝ → E → ℝ) {t₁ t₂ : ℝ}
    (hcont : ∀ v, ContinuousOn (fun t => f t v) (Set.Icc t₁ t₂))
    (hmeas : ∀ t ∈ Set.Icc t₁ t₂, Measurable (f t))
    (hsol : ∀ t ∈ Set.Ioo t₁ t₂, ∀ v, HasDerivAt (fun s => f s v) (collisionOp B (f t) v) t)
    {c a : ℝ} (ha : 0 < a) (hf0 : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, 0 ≤ f t v)
    (hhi : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, f t v ≤ c * Real.exp (-a * ‖v‖ ^ 2))
    (φ : E → ℝ) (hinv : CollisionInvariant φ) (hφm : Measurable φ) {K : ℝ}
    (hφ : ∀ v, |φ v| ≤ K * (1 + ‖v‖) ^ 2) (t : ℝ) (ht : t ∈ Set.Icc t₁ t₂) :
    ∫ v, f t v * φ v = ∫ v, f t₁ v * φ v := by
  have h1mem : t₁ ∈ Set.Icc t₁ t₂ := ⟨le_rfl, ht.1.trans ht.2⟩
  have h1 : Integrable (fun v => f t₁ v * φ v) :=
    integrable_mul_weight (f t₁) (hmeas t₁ h1mem) (hf0 t₁ h1mem) ha (hhi t₁ h1mem) φ hφm hφ
  exact (conservation B f φ hinv ht.1
    (fun v => (hcont v).mono (Set.Icc_subset_Icc le_rfl ht.2))
    (fun s hs => hsol s ⟨hs.1, hs.2.trans_le ht.2⟩) h1
    (integrable_wflux_time B hBm hB0 hBk f ht.1
      (fun v => (hcont v).mono (Set.Icc_subset_Icc le_rfl ht.2))
      (fun s hs => hmeas s ⟨hs.1, hs.2.trans ht.2⟩) ha
      (fun s hs => hf0 s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hhi s ⟨hs.1, hs.2.trans ht.2⟩) φ hφm hφ)).2

/-- **Mass, momentum and energy are conserved** along a nonnegative solution of the Boltzmann
equation that stays below a fixed Gaussian. -/
theorem moments_conserved_of_gaussian_bound (B : ℝ → ℝ → ℝ)
    (hBm : Measurable (Function.uncurry B)) (hB0 : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) {C : ℝ} {k : ℕ}
    (hBk : ∀ r s, 0 ≤ s → s ≤ r → B r s ≤ C * (1 + r) ^ k) (f : ℝ → E → ℝ) {t₁ t₂ : ℝ}
    (hcont : ∀ v, ContinuousOn (fun t => f t v) (Set.Icc t₁ t₂))
    (hmeas : ∀ t ∈ Set.Icc t₁ t₂, Measurable (f t))
    (hsol : ∀ t ∈ Set.Ioo t₁ t₂, ∀ v, HasDerivAt (fun s => f s v) (collisionOp B (f t) v) t)
    {c a : ℝ} (ha : 0 < a) (hf0 : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, 0 ≤ f t v)
    (hhi : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, f t v ≤ c * Real.exp (-a * ‖v‖ ^ 2))
    (t : ℝ) (ht : t ∈ Set.Icc t₁ t₂) :
    ∫ v, f t v = ∫ v, f t₁ v ∧ ∫ v, f t v • v = ∫ v, f t₁ v • v ∧
      ∫ v, ‖v‖ ^ 2 * f t v = ∫ v, ‖v‖ ^ 2 * f t₁ v := by
  have h1mem : t₁ ∈ Set.Icc t₁ t₂ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hmass : ∫ v, f t v * 1 = ∫ v, f t₁ v * 1 :=
    conservation_of_gaussian_bound B hBm hB0 hBk f hcont hmeas hsol ha hf0 hhi
      (fun _ : E => (1 : ℝ)) collisionInvariant_one measurable_const weight_one_le t ht
  have hmom : ∀ e : E, ∫ v, f t v * ⟪e, v⟫ = ∫ v, f t₁ v * ⟪e, v⟫ := fun e =>
    conservation_of_gaussian_bound B hBm hB0 hBk f hcont hmeas hsol ha hf0 hhi
      (fun v : E => ⟪e, v⟫) (collisionInvariant_inner e)
      (measurable_const.inner measurable_id) (weight_inner_le e) t ht
  have hen := conservation_of_gaussian_bound B hBm hB0 hBk f hcont hmeas hsol ha hf0 hhi
    (fun v : E => ‖v‖ ^ 2) collisionInvariant_norm_sq (measurable_norm.pow_const 2)
    weight_norm_sq_le t ht
  refine ⟨?_, ?_, ?_⟩
  · simp only [mul_one] at hmass
    exact hmass
  · exact integral_smul_eq_of_inner
      (integrable_smul_self (f t) (hmeas t ht) (hf0 t ht) ha (hhi t ht))
      (integrable_smul_self (f t₁) (hmeas t₁ h1mem) (hf0 t₁ h1mem) ha (hhi t₁ h1mem)) hmom
  · simp only [mul_comm (‖_‖ ^ 2)]
    exact hen

/-- **Boltzmann's H-theorem for solutions trapped between two Gaussians.** For a measurable
kernel of polynomial growth and a solution of the Boltzmann equation trapped between two fixed
Gaussians on `[t₁, t₂]`, `H` is finite, antitone on the interval, and changes by minus the time
integral of the entropy production. No integrability is assumed: it is all derived. -/
theorem H_theorem_of_gaussian_bounds (B : ℝ → ℝ → ℝ) (hBm : Measurable (Function.uncurry B))
    (hB0 : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) {C : ℝ} {k : ℕ}
    (hBk : ∀ r s, 0 ≤ s → s ≤ r → B r s ≤ C * (1 + r) ^ k)
    (f : ℝ → E → ℝ) {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂)
    (hcont : ∀ v, ContinuousOn (fun t => f t v) (Set.Icc t₁ t₂))
    (hmeas : ∀ t ∈ Set.Icc t₁ t₂, Measurable (f t))
    (hsol : ∀ t ∈ Set.Ioo t₁ t₂, ∀ v, HasDerivAt (fun s => f s v) (collisionOp B (f t) v) t)
    {c₁ a₁ c₂ a₂ : ℝ} (hc₁ : 0 < c₁) (ha₁ : 0 < a₁) (hc₂ : 0 < c₂) (ha₂ : 0 < a₂)
    (hlo : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, c₁ * Real.exp (-a₁ * ‖v‖ ^ 2) ≤ f t v)
    (hhi : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, f t v ≤ c₂ * Real.exp (-a₂ * ‖v‖ ^ 2)) :
    AntitoneOn (fun t => Hfun (f t)) (Set.Icc t₁ t₂) ∧
      Hfun (f t₂) - Hfun (f t₁) = -∫ t in Set.Ioc t₁ t₂, entropyProduction B (f t) := by
  have hpos : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, 0 < f t v := fun t ht v =>
    (mul_pos hc₁ (Real.exp_pos _)).trans_le (hlo t ht v)
  have h1mem : t₁ ∈ Set.Icc t₁ t₂ := Set.left_mem_Icc.mpr h12
  have hH : Integrable (fun v => f t₁ v * Real.log (f t₁ v)) :=
    integrable_mul_log_of_gaussian_bounds (f t₁) (hmeas t₁ h1mem) hc₁ ha₁ hc₂ ha₂
      (hlo t₁ h1mem) (hhi t₁ h1mem)
  have hflux := integrable_flux_time_of_gaussian_bounds' B hBm hB0 hBk f hcont hmeas
    hc₁ ha₁ hc₂ ha₂ hlo hhi
  exact ⟨H_antitoneOn B hB0 f hpos hcont hsol hH hflux,
    (H_theorem B hB0 f h12 hpos hcont hsol hH hflux).2.1⟩

end GaussianClass

/-! ## Equilibrium, and the H-theorem with its minimum -/

section ExpForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exponential of `a + ⟪b, v⟫ + c ‖v‖²` with `c = -1 / (2 T)` is a Maxwellian of temperature
`T` and mean velocity `T b`. -/
theorem exp_form_eq_maxwellian (a : ℝ) (b : E) {c T : ℝ} (hT : 0 < T) (hTc : 2 * T * c = -1)
    (v : E) :
    Real.exp (a + ⟪b, v⟫ + c * ‖v‖ ^ 2)
      = maxwellian (Real.exp (a + ‖T • b‖ ^ 2 / (2 * T))
          / (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2)) (T • b) T v := by
  have hN : 0 < (2 * Real.pi * T) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hT) _
  have hc : c = -1 / (2 * T) := by
    field_simp
    linarith
  rw [maxwellian, div_mul_cancel₀ _ hN.ne', ← Real.exp_add, norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm v b, hc]
  congr 1
  field_simp
  ring

end ExpForm

section Equilibrium

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Maxwellian is a stationary solution of the Boltzmann equation**, for every kernel: the
family that is constant in time satisfies `∂ₜ f = Q(f)`. -/
theorem maxwellian_stationary (B : ℝ → ℝ → ℝ) (ρ : ℝ) (u : E) (T : ℝ) (t : ℝ) (v : E) :
    HasDerivAt (fun _ : ℝ => maxwellian ρ u T v) (collisionOp B (maxwellian ρ u T) v) t := by
  rw [collisionOp_maxwellian]
  exact hasDerivAt_const t (maxwellian ρ u T v)

/-- An integrable density of the form `exp (a + ⟪b, v⟫ + c ‖v‖²)` has `c < 0`: otherwise it would
be bounded below on a set of infinite volume. -/
theorem exp_form_coeff_neg [Nontrivial E] (f : E → ℝ) (hfi : Integrable f) {a : ℝ} {b : E}
    {c : ℝ} (hform : ∀ v, f v = Real.exp (a + ⟪b, v⟫ + c * ‖v‖ ^ 2)) : c < 0 := by
  by_contra hcn
  have hc : 0 ≤ c := not_lt.mp hcn
  have hsum : Integrable (fun v => f v + f (-v)) := hfi.add hfi.comp_neg
  have hlow : ∀ v : E, Real.exp a ≤ ‖f v + f (-v)‖ := by
    intro v
    have h1 : 0 < f v := by
      rw [hform]
      exact Real.exp_pos _
    have h2 : 0 < f (-v) := by
      rw [hform]
      exact Real.exp_pos _
    have hcv : 0 ≤ c * ‖v‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_pos (add_pos h1 h2)]
    rcases le_total 0 ⟪b, v⟫ with h | h
    · have h3 : Real.exp a ≤ f v := by
        rw [hform]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
    · have h3 : Real.exp a ≤ f (-v) := by
        rw [hform, inner_neg_right, norm_neg]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
  have hfin := hsum.measure_norm_ge_lt_top (Real.exp_pos a)
  have huniv : {v : E | Real.exp a ≤ ‖f v + f (-v)‖} = Set.univ := Set.eq_univ_of_forall hlow
  rw [huniv, measure_univ_of_isAddLeftInvariant] at hfin
  exact lt_irrefl _ hfin

/-- **Zero entropy production exactly at the Maxwellians.** In dimension at least two, for a kernel
that is positive where `0 < s ≤ r`, a positive continuous integrable density with integrable
entropy flux has zero entropy production if and only if it is a Maxwellian. -/
theorem entropyProduction_eq_zero_iff_maxwellian (hd : 2 ≤ Module.finrank ℝ E)
    (B : ℝ → ℝ → ℝ) (hB : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s)
    (hBpos : ∀ r s, 0 < s → s ≤ r → 0 < B r s) (f : E → ℝ) (hf : ∀ v, 0 < f v)
    (hfc : Continuous f) (hfi : Integrable f) (hint : Integrable (flux B f) (collMeasure E)) :
    entropyProduction B f = 0 ↔
      ∃ (ρ : ℝ) (u : E) (T : ℝ), 0 < ρ ∧ 0 < T ∧ f = maxwellian ρ u T := by
  constructor
  · intro h0
    haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (two_pos.trans_le hd)
    have hbal : ∀ᵐ q ∂(collMeasure E),
        f (post1 q.1 q.2.1 q.2.2) * f (post2 q.1 q.2.1 q.2.2) = f q.1 * f q.2.1 :=
      ((entropyProduction_eq_zero_iff B hB f hf hint).mp h0).mono fun q hq =>
        hq.elim (balance_of_kern_eq_zero B hBpos f q.1 q.2.1 q.2.2
          (norm_eq_of_mem_sphere q.2.2)) id
    have hall := detailed_balance_of_ae f hfc hbal
    obtain ⟨a, b, c, hform⟩ := exp_form_of_detailed_balance hd f hf hfc.measurable
      (fun v w ω hω => hall v w ⟨ω, mem_sphere_zero_iff_norm.mpr hω⟩)
    have hc := exp_form_coeff_neg f hfi hform
    have hT : 0 < (-(2 * c))⁻¹ := inv_pos.mpr (by linarith)
    have hc0 : c ≠ 0 := hc.ne
    have hTc : 2 * (-(2 * c))⁻¹ * c = -1 := by
      field_simp
    exact ⟨_, _, _, div_pos (Real.exp_pos _)
      (Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hT) _), hT,
      funext fun v => (hform v).trans (exp_form_eq_maxwellian a b hT hTc v)⟩
  · rintro ⟨ρ, u, T, -, -, h⟩
    rw [h]
    exact entropyProduction_maxwellian B ρ u T

/-- **Strict entropy production away from equilibrium.** Under the same hypotheses, a density that
is not a Maxwellian has strictly positive entropy production. -/
theorem entropyProduction_pos_of_not_maxwellian (hd : 2 ≤ Module.finrank ℝ E)
    (B : ℝ → ℝ → ℝ) (hB : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s)
    (hBpos : ∀ r s, 0 < s → s ≤ r → 0 < B r s) (f : E → ℝ) (hf : ∀ v, 0 < f v)
    (hfc : Continuous f) (hfi : Integrable f) (hint : Integrable (flux B f) (collMeasure E))
    (hne : ¬∃ (ρ : ℝ) (u : E) (T : ℝ), 0 < ρ ∧ 0 < T ∧ f = maxwellian ρ u T) :
    0 < entropyProduction B f :=
  lt_of_le_of_ne (entropyProduction_nonneg B hB f hf) fun h =>
    hne ((entropyProduction_eq_zero_iff_maxwellian hd B hB hBpos f hf hfc hfi hint).mp h.symm)

/-- A nonnegative measurable density below a Gaussian is integrable. -/
theorem integrable_of_gaussian_bound (g : E → ℝ) (hgm : Measurable g) (hg0 : ∀ v, 0 ≤ g v)
    {c a : ℝ} (ha : 0 < a) (hhi : ∀ v, g v ≤ c * Real.exp (-a * ‖v‖ ^ 2)) : Integrable g := by
  refine ((gb_integrable_gaussian (E := E) ha).const_mul c).mono' hgm.aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg0 v)]
  exact hhi v

/-- A nonnegative measurable density below a Gaussian has finite energy. -/
theorem integrable_norm_sq_mul_of_gaussian_bound (g : E → ℝ) (hgm : Measurable g)
    (hg0 : ∀ v, 0 ≤ g v) {c a : ℝ} (ha : 0 < a)
    (hhi : ∀ v, g v ≤ c * Real.exp (-a * ‖v‖ ^ 2)) : Integrable (fun v => ‖v‖ ^ 2 * g v) :=
  (integrable_mul_weight g hgm hg0 ha hhi (fun v : E => ‖v‖ ^ 2) (measurable_norm.pow_const 2)
    weight_norm_sq_le).congr (ae_of_all _ fun v => mul_comm (g v) (‖v‖ ^ 2))

/-- An integrable density above a positive multiple of a Gaussian has positive mass. -/
theorem integral_pos_of_gaussian_lower (g : E → ℝ) (hg : Integrable g) {c a : ℝ} (hc : 0 < c)
    (ha : 0 < a) (hlo : ∀ v, c * Real.exp (-a * ‖v‖ ^ 2) ≤ g v) : 0 < ∫ v, g v := by
  have h1 : 0 < ∫ v : E, c * Real.exp (-a * ‖v‖ ^ 2) := by
    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ha]
    exact mul_pos hc (Real.rpow_pos_of_pos (div_pos Real.pi_pos ha) _)
  exact h1.trans_le (integral_mono ((gb_integrable_gaussian (E := E) ha).const_mul c) hg hlo)

/-- **Boltzmann's H-theorem, with the minimum at the Maxwellian.** Let the kernel be measurable,
nonnegative and of polynomial growth where `0 ≤ s ≤ r`, and let `f` solve the Boltzmann equation
on `[t₁, t₂]`, trapped between two fixed Gaussians. Then `H` never increases on the interval; mass,
momentum and energy keep their values; there is a Maxwellian with exactly these values; its `H`
is a lower bound for `H(f t)` at every time; and `H(f t)` equals that bound only when `f t` is
that Maxwellian almost everywhere. -/
theorem boltzmann_H_theorem [Nontrivial E] (B : ℝ → ℝ → ℝ)
    (hBm : Measurable (Function.uncurry B)) (hB0 : ∀ r s, 0 ≤ s → s ≤ r → 0 ≤ B r s) {C : ℝ}
    {k : ℕ} (hBk : ∀ r s, 0 ≤ s → s ≤ r → B r s ≤ C * (1 + r) ^ k) (f : ℝ → E → ℝ)
    {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂)
    (hcont : ∀ v, ContinuousOn (fun t => f t v) (Set.Icc t₁ t₂))
    (hmeas : ∀ t ∈ Set.Icc t₁ t₂, Measurable (f t))
    (hsol : ∀ t ∈ Set.Ioo t₁ t₂, ∀ v, HasDerivAt (fun s => f s v) (collisionOp B (f t) v) t)
    {c₁ a₁ c₂ a₂ : ℝ} (hc₁ : 0 < c₁) (ha₁ : 0 < a₁) (hc₂ : 0 < c₂) (ha₂ : 0 < a₂)
    (hlo : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, c₁ * Real.exp (-a₁ * ‖v‖ ^ 2) ≤ f t v)
    (hhi : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, f t v ≤ c₂ * Real.exp (-a₂ * ‖v‖ ^ 2)) :
    AntitoneOn (fun t => Hfun (f t)) (Set.Icc t₁ t₂) ∧
      ∃ (ρ : ℝ) (u : E) (T : ℝ), 0 < ρ ∧ 0 < T ∧ ∀ t ∈ Set.Icc t₁ t₂,
        ∫ v, f t v = ρ ∧ ∫ v, f t v • v = ρ • u ∧
        ∫ v, ‖v‖ ^ 2 * f t v = ρ * (‖u‖ ^ 2 + (Module.finrank ℝ E : ℝ) * T) ∧
        Hfun (maxwellian ρ u T) ≤ Hfun (f t) ∧
        (Hfun (f t) = Hfun (maxwellian ρ u T) ↔ f t =ᵐ[volume] maxwellian ρ u T) := by
  have hf0 : ∀ t ∈ Set.Icc t₁ t₂, ∀ v, 0 ≤ f t v := fun t ht v =>
    (mul_pos hc₁ (Real.exp_pos _)).le.trans (hlo t ht v)
  have h1mem : t₁ ∈ Set.Icc t₁ t₂ := Set.left_mem_Icc.mpr h12
  have hint : ∀ t ∈ Set.Icc t₁ t₂, Integrable (f t) := fun t ht =>
    integrable_of_gaussian_bound (f t) (hmeas t ht) (hf0 t ht) ha₂ (hhi t ht)
  have hint2 : ∀ t ∈ Set.Icc t₁ t₂, Integrable (fun v => ‖v‖ ^ 2 * f t v) := fun t ht =>
    integrable_norm_sq_mul_of_gaussian_bound (f t) (hmeas t ht) (hf0 t ht) ha₂ (hhi t ht)
  obtain ⟨ρ, u, T, hρ, hT, m0, m1, m2⟩ := exists_maxwellian_same_moments (f t₁) (hf0 t₁ h1mem)
    (hint t₁ h1mem) (hint2 t₁ h1mem)
    (integral_pos_of_gaussian_lower (f t₁) (hint t₁ h1mem) hc₁ ha₁ (hlo t₁ h1mem))
  refine ⟨(H_theorem_of_gaussian_bounds B hBm hB0 hBk f h12 hcont hmeas hsol hc₁ ha₁ hc₂ ha₂
    hlo hhi).1, ρ, u, T, hρ, hT, fun t ht => ?_⟩
  obtain ⟨e0, e1, e2⟩ := moments_conserved_of_gaussian_bound B hBm hB0 hBk f hcont hmeas hsol
    ha₂ hf0 hhi t ht
  obtain ⟨hle, heq⟩ := Hfun_maxwellian_le hρ hT u (f t) (hf0 t ht) (hint t ht) (hint2 t ht)
    (integrable_mul_log_of_gaussian_bounds (f t) (hmeas t ht) hc₁ ha₁ hc₂ ha₂ (hlo t ht)
      (hhi t ht)) (e0.trans m0) (e1.trans m1) (e2.trans m2)
  exact ⟨e0.trans m0, e1.trans m1, e2.trans m2, hle, heq⟩

end Equilibrium

end W48_T0116

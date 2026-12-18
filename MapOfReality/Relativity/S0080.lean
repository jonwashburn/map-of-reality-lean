import Mathlib

noncomputable section
open scoped RealInnerProductSpace
namespace W35U_S0080
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Plane (f : C(V, Circle)) : Prop :=
  ∀ x y, f (x + y) * f 0 = f x * f y

theorem increments {f : C(V, Circle)} (hf : Plane f) :
    ∃ D : V →L[ℝ] ℝ, ∀ x, f x = f 0 * Circle.exp (D x) := by
  obtain ⟨F, ⟨_, hF⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f 0 _ (Circle.exp_arg (f 0))
  have hw : ∀ x, Circle.exp (F x) = f x := fun x => congrFun hF x
  have h : ∀ x y, F (x + y) + F 0 = F x + F y := by
    intro x y
    have hi : (fun z => F (z + y) + F 0) = (fun z => F z + F y) := by
      refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 ?_
      · funext z
        simpa only [Function.comp_apply, Circle.exp_add, hw] using hf z y
      · simp [add_comm]
    exact congrFun hi x
  let A : V →+ ℝ := {
    toFun := fun x => F x - F 0
    map_zero' := sub_self _
    map_add' := fun x y => by linarith [h x y] }
  have hc : Continuous (A : V → ℝ) := F.continuous.sub continuous_const
  refine ⟨A.toRealLinearMap hc, fun x => ?_⟩
  change f x = f 0 * Circle.exp (F x - F 0)
  rw [← hw 0, ← Circle.exp_add, add_sub_cancel, hw]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def pair (k x : ℝ × E) : ℝ := k.1 * x.1 - ⟪k.2, x.2⟫

def interval (x : ℝ × E) := pair x x

theorem separate {k q : ℝ × E} (h : ∀ x, pair k x = pair q x) : k = q := by
  apply Prod.ext
  · simpa [pair] using h (1, 0)
  · have hx := h (0, k.2 - q.2)
    simp only [pair, mul_zero, zero_sub, neg_inj] at hx
    have hz := sub_eq_zero.mpr hx
    rw [← inner_sub_left, real_inner_self_eq_norm_sq] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

theorem identify {k q : ℝ × E} {a b : Circle}
    (h : ∀ x, a * Circle.exp (pair k x) = b * Circle.exp (pair q x)) :
    a = b ∧ k = q := by
  have ha : a = b := by simpa [pair] using h 0
  subst b
  refine ⟨rfl, separate ?_⟩
  have e : pair k = pair q := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq ?_ ?_ ?_ 0 ?_
    · unfold pair
      fun_prop
    · unfold pair
      fun_prop
    · funext x
      exact mul_left_cancel (h x)
    · simp [pair]
  exact congrFun e

theorem raise [CompleteSpace E] (D : (ℝ × E) →L[ℝ] ℝ) :
    ∃ k : ℝ × E, ∀ x, D x = pair k x := by
  let d := D.comp (ContinuousLinearMap.inr ℝ ℝ E)
  refine ⟨(D (1, 0), -(InnerProductSpace.toDual ℝ E).symm d), ?_⟩
  rintro ⟨t, x⟩
  have z : (t, x) = t • ((1 : ℝ), (0 : E)) + (0, x) := by simp
  simp only [pair, inner_neg_left, InnerProductSpace.toDual_symm_apply, sub_neg_eq_add]
  change D (t, x) = D (1, 0) * t + D (0, x)
  rw [z, map_add, map_smul, smul_eq_mul, mul_comm]

theorem coordinates [CompleteSpace E] {f : C(ℝ × E, Circle)} (hf : Plane f) :
    ∃! k : ℝ × E, ∀ x, f x = f 0 * Circle.exp (pair k x) := by
  obtain ⟨D, hD⟩ := increments hf
  obtain ⟨k, hk⟩ := raise D
  have e : ∀ x, f x = f 0 * Circle.exp (pair k x) := fun x => by rw [hD x, hk x]
  exact ⟨k, e, fun q hq => (identify (fun x => (hq x).symm.trans (e x))).2⟩

theorem polarize (x y : ℝ × E) :
    interval (x + y) = interval x + interval y + 2 * pair x y := by
  simp only [interval, pair, Prod.fst_add, Prod.snd_add, inner_add_left,
    inner_add_right, real_inner_comm x.2 y.2]
  ring

theorem preserve {L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)}
    (hl : ∀ x, interval (L x) = interval x) (k x : ℝ × E) :
    pair (L k) (L x) = pair k x := by
  have h := polarize (L k) (L x)
  rw [← map_add, hl, hl, hl, polarize] at h
  linarith

theorem affine {L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)}
    (hl : ∀ x, interval (L x) = interval x) (a : ℝ) (k b x : ℝ × E) :
    (a - pair (L k) b) + pair (L k) (L x + b) = a + pair k x := by
  have h : pair (L k) (L x + b) = pair (L k) (L x) + pair (L k) b := by
    simp only [pair, Prod.fst_add, Prod.snd_add, inner_add_right]
    ring
  rw [h, preserve hl]
  ring

theorem components (k : ℝ × E) (c t : ℝ) (x : E) :
    pair k (c * t, x) = (c * k.1) * t - ⟪k.2, x⟫ := by
  unfold pair
  dsimp
  ring

theorem head [CompleteSpace E] {f : C(ℝ × E, Circle)} (hf : Plane f)
    (L : (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) (hl : ∀ x, interval (L x) = interval x)
    (b : ℝ × E) (a : ℝ) (ha : Circle.exp a = f 0) :
    ∃ k : ℝ × E, (∀ x, f x = Circle.exp (a + pair k x)) ∧
    (∀ x, a + pair k x = a - pair (L k) b + pair (L k) (L x + b)) ∧
    (∀ q : ℝ × E, ∀ d : ℝ, (∀ x, f x = Circle.exp (d + pair q (L x + b))) →
      q = L k ∧ ∃ m : ℤ, d = a - pair (L k) b + m * (2 * Real.pi)) := by
  obtain ⟨k, hk, _⟩ := coordinates hf
  have h : ∀ x, f x = Circle.exp (a + pair k x) := by
    intro x
    rw [hk x, Circle.exp_add, ha]
  refine ⟨k, h, fun x => (affine hl a k b x).symm, ?_⟩
  intro q d hd
  have e : ∀ y, Circle.exp d * Circle.exp (pair q y) =
      Circle.exp (a - pair (L k) b) * Circle.exp (pair (L k) y) := by
    intro y
    obtain ⟨x, hx⟩ := L.surjective (y - b)
    have hy : y = L x + b := by rw [hx, sub_add_cancel]
    rw [hy, ← Circle.exp_add, ← Circle.exp_add, ← hd, affine hl, h]
  exact ⟨(identify e).2, Circle.exp_eq_exp.mp (identify e).1⟩

end W35U_S0080

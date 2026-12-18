import Mathlib

namespace W36.M0011

noncomputable section

open Real
open scoped RealInnerProductSpace

def shift {E D : Type*} [Add E] (a : E) (f : E → D) : E → D := fun x => f (a + x)

def response {E D : Type*} [Add E] (c : E → D) (R : (E → D) → ((E → ℂ) →ₗ[ℂ] ℂ)) :
    (E → ℂ) →ₗ[ℂ] (E → ℂ) where
  toFun f := fun x => R (shift x c) (shift x f)
  map_add' f g := funext fun x => map_add (R (shift x c)) (shift x f) (shift x g)
  map_smul' r f := funext fun x => map_smul (R (shift x c)) r (shift x f)

theorem covariance {E D : Type*} [AddSemigroup E] (c : E → D)
    (R : (E → D) → ((E → ℂ) →ₗ[ℂ] ℂ)) (a : E) (ha : shift a c = c) (f : E → ℂ) :
    response c R (shift a f) = shift a (response c R f) := by
  funext x
  have e : shift (a + x) c = shift x c := by
    funext v
    simpa [shift, add_assoc] using congrFun ha (x + v)
  have g : shift x (shift a f) = shift (a + x) f := by
    funext v
    simp [shift, add_assoc]
  change R (shift x c) (shift x (shift a f)) = R (shift (a + x) c) (shift (a + x) f)
  rw [e, g]

theorem order_positive {E : Type*} [NormedAddCommGroup E] (k : E) (d θ : ℝ) (m : ℤ)
    (hk : k ≠ 0) (hd : 0 < d) (hs : 0 < sin θ)
    (law : 2 * d * sin θ = (m : ℝ) * (1 / ‖k‖)) : 0 < m := by
  have hc : 0 < 1 / ‖k‖ := one_div_pos.mpr (norm_pos_iff.mpr hk)
  have h1 : 0 < (m : ℝ) * (1 / ‖k‖) := by
    rw [← law]
    positivity
  exact_mod_cast (mul_pos_iff_of_pos_right hc).mp h1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def reciprocal (L : AddSubgroup E) (q : E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪q,x⟫ = (m : ℝ)

def wave (k x : E) : ℂ :=
  Complex.exp ((⟪k,x⟫ : ℂ) * (2 * ↑π * Complex.I))

theorem wave_add (k x y : E) : wave k (x + y) = wave k x * wave k y := by
  simp only [wave, inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem wave_zero (k : E) : wave k 0 = 1 := by simp [wave]

theorem phase_match (k p x : E) :
    wave p x = wave k x ↔ ∃ m : ℤ, ⟪p - k,x⟫ = (m : ℝ) := by
  have nz : (2 * (↑π : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [wave, wave, Complex.exp_eq_exp_iff_exp_sub_eq_one, Complex.exp_eq_one_iff]
  apply exists_congr
  intro m
  rw [← sub_mul, mul_left_inj' nz, inner_sub_left]
  norm_cast

theorem incidence (k x : E) : shift x (wave k) = wave k x • wave k := by
  funext v
  exact wave_add k x v

theorem wave_injective (p k : E) (h : wave p = wave k) : p = k := by
  by_contra hne
  have hpos : 0 < ⟪p - k, p - k⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := (phase_match k p (((2 : ℝ) * ⟪p - k, p - k⟫)⁻¹ • (p - k))).mp (congrFun h _)
  rw [real_inner_smul_right] at hm
  have h2 : (2 : ℝ) * m = 1 := by
    rw [← hm]
    field_simp
  have h3 : (2 : ℤ) * m = 1 := by exact_mod_cast h2
  omega

def character (k : E) : Multiplicative E →* ℂ where
  toFun x := wave k (Multiplicative.toAdd x)
  map_one' := wave_zero k
  map_mul' x y := wave_add k (Multiplicative.toAdd x) (Multiplicative.toAdd y)

theorem independent (P : Finset E) (g : E → ℂ) (h : ∑ p ∈ P, g p • wave p = 0) :
    ∀ p ∈ P, g p = 0 := by
  have inj : Function.Injective (character (E := E)) := by
    intro p k e
    apply wave_injective
    funext x
    exact DFunLike.congr_fun e (Multiplicative.ofAdd x)
  have li := (linearIndependent_monoidHom (Multiplicative E) ℂ).comp _ inj
  refine linearIndependent_iff'.mp li P g ?_
  funext x
  have hx := congrFun h (Multiplicative.toAdd x)
  simpa [character] using hx

theorem beams (L : AddSubgroup E) (F : (E → ℂ) →ₗ[ℂ] (E → ℂ))
    (cov : ∀ a ∈ L, ∀ f, F (shift a f) = shift a (F f)) (k : E)
    (P : Finset E) (c : E → ℂ) (hc : ∀ p ∈ P, c p ≠ 0)
    (out : F (wave k) = ∑ p ∈ P, c p • wave p) :
    ∀ p ∈ P, reciprocal L (p - k) := by
  intro p hp a ha
  apply (phase_match k p a).mp
  have v := cov a ha (wave k)
  rw [incidence, map_smul, out] at v
  have z : ∑ q ∈ P, (c q * (wave k a - wave q a)) • wave q = 0 := by
    funext x
    have vx := congrFun v x
    simp only [shift, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum] at vx
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at vx
    rw [← vx]
    apply Finset.sum_congr rfl
    intro q _
    rw [wave_add]
    ring
  have ind := independent P (fun q => c q * (wave k a - wave q a)) z p hp
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ind).resolve_left (hc p hp))).symm

def channels (L : AddSubgroup E) (k p : E) : Prop :=
  ∃ F : (E → ℂ) →ₗ[ℂ] (E → ℂ),
    (∀ a ∈ L, ∀ f, F (shift a f) = shift a (F f)) ∧ F (wave k) = wave p

theorem laue (L : AddSubgroup E) (k p : E) :
    channels L k p ↔ reciprocal L (p - k) := by
  constructor
  · rintro ⟨F,h,e⟩ a ha
    apply (phase_match k p a).mp
    have v := (h a ha (wave k)).symm
    rw [incidence, map_smul, e, incidence] at v
    simpa [wave_zero] using congrFun v 0
  · intro h
    let F : (E → ℂ) →ₗ[ℂ] (E → ℂ) := LinearMap.mul ℂ (E → ℂ) (wave (p-k))
    refine ⟨F, ?_, ?_⟩
    · intro a ha f
      funext x
      have r : wave (p-k) a = 1 := by
        obtain ⟨n,hn⟩ := h a ha
        exact Complex.exp_eq_one_iff.mpr ⟨n, by rw [hn,Complex.ofReal_intCast]⟩
      change wave (p-k) x * f (a+x) = wave (p-k) (a+x) * f (a+x)
      rw [wave_add, r, one_mul]
    · funext x
      change wave (p-k) x * wave k x = wave p x
      rw [wave,wave,wave,← Complex.exp_add,← add_mul,inner_sub_left,
        Complex.ofReal_sub,sub_add_cancel]

theorem phase_agreement (L : AddSubgroup E) (k p : E) :
    (∀ x ∈ L, wave p x = wave k x) ↔ channels L k p := by
  rw [laue]
  simp only [phase_match,reciprocal]

def layers (L : AddSubgroup E) (q : E) : AddSubgroup ℤ where
  carrier := {m | ∃ x ∈ L, ⟪q,x⟫ = (m : ℝ)}
  zero_mem' := ⟨0, L.zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨x,hx,e⟩ ⟨y,hy,f⟩
    exact ⟨x+y,L.add_mem hx hy, by rw [inner_add_right,e,f,Int.cast_add]⟩
  neg_mem' := by
    rintro a ⟨x,hx,e⟩
    exact ⟨-x,L.neg_mem hx,by rw [inner_neg_right,e,Int.cast_neg]⟩

theorem detects (L : AddSubgroup E) (full : Submodule.span ℝ (L : Set E) = ⊤)
    (q : E) (hq : q ≠ 0) : ∃ x ∈ L, ⟪q,x⟫ ≠ 0 := by
  by_contra! h
  have z : ∀ x ∈ Submodule.span ℝ (L : Set E), ⟪q,x⟫ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right,ha,hb,zero_add]
    | smul r x _ e => rw [real_inner_smul_right,e,mul_zero]
  rw [full] at z
  exact (real_inner_self_pos.mpr hq).ne' (z q Submodule.mem_top)

theorem orders (L : AddSubgroup E) (q : E)
    (r : reciprocal L q) (visible : ∃ x ∈ L, ⟪q,x⟫ ≠ 0) :
    ∃ m : ℕ, 0 < m ∧
      (∀ x ∈ L, ∃ j : ℤ, ⟪q,x⟫ = (m : ℝ) * j) ∧
      (∀ j : ℤ, ∃ x ∈ L, ⟪q,x⟫ = (m : ℝ) * j) := by
  obtain ⟨z,hz⟩ := (layers L q).isAddCyclic_iff_exists_zmultiples_eq_top.mp inferInstance
  have hm : AddSubgroup.zmultiples (z.natAbs : ℤ) = layers L q :=
    (Int.zmultiples_natAbs z).trans hz
  have factor (x : E) (hx : x ∈ L) : ∃ j : ℤ, ⟪q,x⟫ = (z.natAbs : ℝ) * j := by
    obtain ⟨a,ha⟩ := r x hx
    have h : a ∈ layers L q := ⟨x,hx,ha⟩
    rw [← hm,Int.mem_zmultiples_iff] at h
    obtain ⟨j,rfl⟩ := h
    exact ⟨j,by rw [ha,Int.cast_mul,Int.cast_natCast]⟩
  refine ⟨z.natAbs,?_,factor,?_⟩
  · obtain ⟨x,hx,h⟩ := visible
    obtain ⟨j,hj⟩ := factor x hx
    exact Nat.pos_of_ne_zero (fun e => h (by simpa [e] using hj))
  · intro j
    have h : (z.natAbs : ℤ) * j ∈ layers L q := by
      rw [← hm,Int.mem_zmultiples_iff]
      exact dvd_mul_right _ _
    obtain ⟨x,hx,h⟩ := h
    exact ⟨x,hx,by rw [h,Int.cast_mul,Int.cast_natCast]⟩

def family (L : AddSubgroup E) (n : E) (d : ℝ) : Prop :=
  ‖n‖ = 1 ∧ 0 < d ∧ (∀ x ∈ L, ∃ j : ℤ, ⟪n,x⟫ = (j : ℝ) * d) ∧
    ∀ j : ℤ, ∃ x ∈ L, ⟪n,x⟫ = (j : ℝ) * d

def mirror (n k : E) : E := k - (2 * ⟪k,n⟫) • n

theorem mirror_norm (k n : E) (hn : ‖n‖ = 1) : ‖mirror n k‖ = ‖k‖ := by
  have e : ‖k - (2 * ⟪k,n⟫) • n‖ ^ 2 = ‖k‖ ^ 2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hn,mul_one,sq_abs]
    ring
  unfold mirror
  nlinarith [norm_nonneg k, norm_nonneg (k - (2 * ⟪k,n⟫) • n)]

theorem mirror_normal (k n : E) (hn : ‖n‖ = 1) : ⟪mirror n k, n⟫ = -⟪k,n⟫ := by
  unfold mirror
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  ring

theorem mirror_tangent (k n t : E) (ht : ⟪n,t⟫ = 0) : ⟪mirror n k, t⟫ = ⟪k,t⟫ := by
  unfold mirror
  rw [inner_sub_left, real_inner_smul_left, ht, mul_zero, sub_zero]

def path (k p x : E) : ℝ := (⟪k,x⟫ - ⟪p,x⟫) / ‖k‖

theorem path_phase (k p x : E) (hk : k ≠ 0) :
    wave p x = wave k x ↔ ∃ m : ℤ, path k p x = (m : ℝ) * (1 / ‖k‖) := by
  have hkn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  rw [phase_match, inner_sub_left]
  unfold path
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rw [Int.cast_neg]
    field_simp
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rw [Int.cast_neg]
    field_simp at hm
    linarith

theorem path_difference (k n x y : E) (d θ : ℝ) (j : ℤ)
    (hθ : sin θ = -⟪k,n⟫ / ‖k‖)
    (hx : ⟪n,x⟫ = (j : ℝ) * d) (hy : ⟪n,y⟫ = ((j : ℝ) + 1) * d) :
    path k (mirror n k) x - path k (mirror n k) y = 2 * d * sin θ := by
  unfold path mirror
  rw [hθ, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hx, hy]
  ring

theorem in_phase (L : AddSubgroup E) (n : E) (d : ℝ) (hf : family L n d) (k : E) (hk : k ≠ 0)
    (θ : ℝ) (hθ : sin θ = -⟪k,n⟫ / ‖k‖) :
    (∀ x ∈ L, wave (mirror n k) x = wave k x) ↔
      ∃ m : ℤ, 2 * d * sin θ = (m : ℝ) * (1 / ‖k‖) := by
  have hkn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have key : ∀ x : E, ⟪mirror n k - k, x⟫ = -(2 * ⟪k,n⟫ * ⟪n,x⟫) := by
    intro x
    unfold mirror
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left]
  constructor
  · intro h
    obtain ⟨x, hx, hj⟩ := hf.2.2.2 1
    obtain ⟨m, hm⟩ := (phase_match k (mirror n k) x).mp (h x hx)
    refine ⟨m, ?_⟩
    rw [key, hj] at hm
    rw [hθ, ← hm]
    field_simp
    ring
  · rintro ⟨m, hm⟩ x hx
    obtain ⟨j, hj⟩ := hf.2.2.1 x hx
    apply (phase_match k (mirror n k) x).mpr
    refine ⟨j * m, ?_⟩
    rw [hθ] at hm
    field_simp at hm
    rw [key, hj, Int.cast_mul]
    linear_combination (j : ℝ) * hm

theorem bragg_condition (L : AddSubgroup E) (n : E) (d : ℝ) (hf : family L n d) (k : E)
    (hk : k ≠ 0) (θ : ℝ) (hθ : sin θ = -⟪k,n⟫ / ‖k‖) :
    channels L k (mirror n k) ↔ ∃ m : ℤ, 2 * d * sin θ = (m : ℝ) * (1 / ‖k‖) := by
  rw [← phase_agreement]
  exact in_phase L n d hf k hk θ hθ

def bragg (L : AddSubgroup E) (k p : E) : Prop :=
  ∃ (n : E) (d : ℝ) (m : ℕ) (θ : ℝ), family L n d ∧ 0 < m ∧ p = mirror n k ∧
    θ ∈ Set.Icc 0 (π/2) ∧ sin θ = -⟪k,n⟫ / ‖k‖ ∧ 2 * d * sin θ = (m : ℝ) * (1 / ‖k‖)

theorem bragg_elastic (L : AddSubgroup E) (k p : E) (hk : k ≠ 0)
    (h : bragg L k p) : reciprocal L (p-k) ∧ ‖p‖ = ‖k‖ := by
  obtain ⟨n,d,m,θ,⟨hn,_,hs,_⟩,_,hp,_,he,law⟩ := h
  rw [he] at law
  field_simp [norm_ne_zero_iff.mpr hk] at law
  rw [hp]
  refine ⟨?_, mirror_norm k n hn⟩
  intro x hx
  obtain ⟨j,hj⟩ := hs x hx
  refine ⟨(m : ℤ) * j, ?_⟩
  unfold mirror
  rw [inner_sub_left,inner_sub_left,real_inner_smul_left,hj,Int.cast_mul,Int.cast_natCast]
  linear_combination (j : ℝ) * law

theorem elastic_bragg (L : AddSubgroup E) (k p : E) (hk : k ≠ 0)
    (vis : ∃ x ∈ L, ⟪p-k,x⟫ ≠ 0) (recip : reciprocal L (p-k)) (hel : ‖p‖ = ‖k‖) :
    bragg L k p := by
  let q := p-k
  have q0 : q ≠ 0 := by
    obtain ⟨x,_,hx⟩ := vis
    intro e
    exact hx (by change ⟪q,x⟫ = 0; rw [e, inner_zero_left])
  have hq := norm_pos_iff.mpr q0
  have hkn := norm_pos_iff.mpr hk
  obtain ⟨m,hm,all,each⟩ := orders L q recip vis
  let n := ‖q‖⁻¹ • q
  have hn : ‖n‖ = 1 := by
    dsimp [n]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hq),
      inv_mul_cancel₀ hq.ne']
  have hsum := norm_add_sq_real k q
  rw [show k + q = p by dsimp [q]; abel,hel] at hsum
  have a : 2 * ⟪k,n⟫ = -‖q‖ := by
    dsimp [n]
    rw [real_inner_smul_right]
    field_simp
    linarith
  let s := -⟪k,n⟫ / ‖k‖
  have s0 : 0 ≤ s := div_nonneg (by linarith) hkn.le
  have s1 : s ≤ 1 := by
    apply (div_le_iff₀ hkn).mpr
    have b := (abs_le.mp (abs_real_inner_le_norm k n)).1
    rw [hn] at b
    linarith
  have ha := sin_arcsin (show -1 ≤ s by linarith) s1
  refine ⟨n,m / ‖q‖,m,arcsin s,⟨hn,by positivity,?_,?_⟩,hm,?_,
    ⟨arcsin_nonneg.mpr s0,arcsin_le_pi_div_two _⟩,ha,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := all x hx
    refine ⟨j,?_⟩
    dsimp [n]
    rw [real_inner_smul_left,hj]
    ring
  · intro j
    obtain ⟨x,hx,hj⟩ := each j
    refine ⟨x,hx,?_⟩
    dsimp [n]
    rw [real_inner_smul_left,hj]
    ring
  · have b : ‖q‖ • n = q := smul_inv_smul₀ hq.ne' q
    unfold mirror
    rw [a,neg_smul,b]
    dsimp [q]
    abel
  · rw [ha]
    dsimp [s]
    field_simp
    linarith only [a]

theorem bragg_law (L : AddSubgroup E) (full : Submodule.span ℝ (L : Set E) = ⊤)
    (k p : E) (hk : k ≠ 0) (hp : p ≠ k) :
    (channels L k p ∧ ‖p‖ = ‖k‖) ↔ bragg L k p := by
  rw [laue]
  exact ⟨fun h => elastic_bragg L k p hk (detects L full _ (sub_ne_zero.mpr hp)) h.1 h.2,
    bragg_elastic L k p hk⟩

theorem bragg_witness (u : E) (hu : ‖u‖ = 1) :
    bragg (AddSubgroup.zmultiples u) (-(1/2 : ℝ) • u) ((1/2 : ℝ) • u) := by
  refine ⟨u, 1, 1, π/2, ⟨hu, one_pos, ?_, ?_⟩, one_pos, ?_, ⟨by positivity, le_rfl⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    refine ⟨j, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ j u, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  · intro j
    refine ⟨j • u, AddSubgroup.zsmul_mem_zmultiples u j, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ j u, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  · unfold mirror
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
    module
  · rw [sin_pi_div_two, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, hu]
    norm_num
  · rw [sin_pi_div_two, norm_smul, hu]
    norm_num

end

end W36.M0011

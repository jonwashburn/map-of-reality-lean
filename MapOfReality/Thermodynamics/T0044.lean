import Mathlib

-- Derive C_p - C_V = TVα²/κ_T for any substance.

noncomputable section
namespace W36.T0044
open Filter Topology

def temp (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ U x (1, 0)

def pres (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := -fderiv ℝ U x (0, 1)

def rate (f : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) : ℝ := deriv (fun t => f (γ t)) 0

def heat (U : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) : ℝ :=
  rate U γ + pres U (γ 0) * rate Prod.snd γ

def capacity (U : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) : ℝ := heat U γ / rate (temp U) γ

def expansivity (U : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) : ℝ :=
  rate Prod.snd γ / ((γ 0).2 * rate (temp U) γ)

def compressibility (U : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) : ℝ :=
  -rate Prod.snd γ / ((γ 0).2 * rate (pres U) γ)

def hess (U : ℝ × ℝ → ℝ) (x u w : ℝ × ℝ) : ℝ := fderiv ℝ (fderiv ℝ U) x u w

def det (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  hess U x (1, 0) (1, 0) * hess U x (0, 1) (0, 1) - hess U x (1, 0) (0, 1) ^ 2

def Smooth (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Prop :=
  (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ U y) ∧ DifferentiableAt ℝ (fderiv ℝ U) x

def Isochoric (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ γ 0 ∧ γ 0 = x ∧ rate Prod.snd γ = 0 ∧ rate (temp U) γ ≠ 0

def Isobaric (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ γ 0 ∧ γ 0 = x ∧ rate (pres U) γ = 0 ∧ rate (temp U) γ ≠ 0

def Isothermal (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ γ 0 ∧ γ 0 = x ∧ rate (temp U) γ = 0 ∧ rate (pres U) γ ≠ 0

theorem steady {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} (h : ∀ᶠ t in 𝓝 0, f (γ t) = f (γ 0)) :
    rate f γ = 0 :=
  (EventuallyEq.deriv_eq h).trans (deriv_const 0 (f (γ 0)))

theorem hess_symm {U : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : Smooth U x) (u w : ℝ × ℝ) :
    hess U x u w = hess U x w u :=
  second_derivative_symmetric_of_eventually (h.1.mono fun _ hy => hy.hasFDerivAt)
    h.2.hasFDerivAt u w

theorem split (L : ℝ × ℝ →L[ℝ] ℝ) (d : ℝ × ℝ) : L d = d.1 * L (1, 0) + d.2 * L (0, 1) := by
  have e : d = d.1 • ((1 : ℝ), (0 : ℝ)) + d.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [e]
  simp only [map_add, map_smul, smul_eq_mul]

theorem hess_split (U : ℝ × ℝ → ℝ) (x d w : ℝ × ℝ) :
    hess U x d w = d.1 * hess U x (1, 0) w + d.2 * hess U x (0, 1) w := by
  have e : d = d.1 • ((1 : ℝ), (0 : ℝ)) + d.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  unfold hess
  conv_lhs => rw [e]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]

theorem rates {U : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : Smooth U x) {γ : ℝ → ℝ × ℝ}
    (hγ : DifferentiableAt ℝ γ 0) (h0 : γ 0 = x) :
    rate Prod.snd γ = (deriv γ 0).2 ∧ heat U γ = temp U x * (deriv γ 0).1 ∧
    rate (temp U) γ =
      (deriv γ 0).1 * hess U x (1, 0) (1, 0) + (deriv γ 0).2 * hess U x (1, 0) (0, 1) ∧
    rate (pres U) γ =
      -((deriv γ 0).1 * hess U x (1, 0) (0, 1) + (deriv γ 0).2 * hess U x (0, 1) (0, 1)) := by
  have hd := hγ.hasDerivAt
  have hU : HasFDerivAt U (fderiv ℝ U x) (γ 0) := h0 ▸ h.1.self_of_nhds.hasFDerivAt
  have hH : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) (γ 0) := h0 ▸ h.2.hasFDerivAt
  have e1 : rate Prod.snd γ = (deriv γ 0).2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  have e2 : rate U γ = fderiv ℝ U x (deriv γ 0) := (hU.comp_hasDerivAt 0 hd).deriv
  have e3 : rate (temp U) γ = hess U x (deriv γ 0) (1, 0) :=
    (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (γ 0)
      hH).comp_hasDerivAt 0 hd).deriv
  have e4 : rate (pres U) γ = -hess U x (deriv γ 0) (0, 1) :=
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (γ 0)
      hH).neg.comp_hasDerivAt 0 hd).deriv
  refine ⟨e1, ?_, ?_, ?_⟩
  · rw [heat, e1, e2, h0, split (fderiv ℝ U x)]
    simp only [temp, pres]
    ring
  · rw [e3, hess_split, hess_symm h (0, 1) (1, 0)]
  · rw [e4, hess_split]

theorem values {U : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : Smooth U x) {v p i : ℝ → ℝ × ℝ}
    (hv : Isochoric U x v) (hp : Isobaric U x p) (hi : Isothermal U x i) (hV : x.2 ≠ 0) :
    hess U x (1, 0) (1, 0) ≠ 0 ∧ det U x ≠ 0 ∧
      capacity U v = temp U x / hess U x (1, 0) (1, 0) ∧
      capacity U p = temp U x * hess U x (0, 1) (0, 1) / det U x ∧
      expansivity U p = -hess U x (1, 0) (0, 1) / (x.2 * det U x) ∧
      compressibility U i = hess U x (1, 0) (1, 0) / (x.2 * det U x) := by
  obtain ⟨dv, v0, flat, warm⟩ := hv
  obtain ⟨dp, p0, level, warmer⟩ := hp
  obtain ⟨di, i0, even, squeeze⟩ := hi
  obtain ⟨v1, v2, v3, -⟩ := rates h dv v0
  obtain ⟨p1, p2, p3, p4⟩ := rates h dp p0
  obtain ⟨i1, -, i3, i4⟩ := rates h di i0
  rw [v1] at flat
  rw [v3, flat, zero_mul, add_zero] at warm
  rw [p4, neg_eq_zero] at level
  rw [p3] at warmer
  rw [i3] at even
  rw [i4, neg_ne_zero] at squeeze
  have ha : hess U x (1, 0) (1, 0) ≠ 0 := right_ne_zero_of_mul warm
  have hD : det U x ≠ 0 := by
    intro z
    apply squeeze
    have e : hess U x (1, 0) (1, 0) * ((deriv i 0).1 * hess U x (1, 0) (0, 1) +
        (deriv i 0).2 * hess U x (0, 1) (0, 1)) = 0 := by
      unfold det at z
      linear_combination hess U x (1, 0) (0, 1) * even + (deriv i 0).2 * z
    exact (mul_eq_zero.mp e).resolve_left ha
  refine ⟨ha, hD, ?_, ?_, ?_, ?_⟩
  · rw [capacity, v2, v3, flat, zero_mul, add_zero, div_eq_div_iff warm ha]
    ring
  · rw [capacity, p2, p3, div_eq_div_iff warmer hD]
    unfold det
    linear_combination (-(temp U x) * hess U x (1, 0) (0, 1)) * level
  · rw [expansivity, p1, p3, p0, div_eq_div_iff (mul_ne_zero hV warmer) (mul_ne_zero hV hD)]
    unfold det
    linear_combination (x.2 * hess U x (1, 0) (1, 0)) * level
  · rw [compressibility, i1, i4, i0, div_eq_div_iff (mul_ne_zero hV (neg_ne_zero.mpr squeeze))
      (mul_ne_zero hV hD)]
    unfold det
    linear_combination (x.2 * hess U x (1, 0) (0, 1)) * even

theorem difference {U : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : Smooth U x) {v p i : ℝ → ℝ × ℝ}
    (hv : Isochoric U x v) (hp : Isobaric U x p) (hi : Isothermal U x i) (hV : x.2 ≠ 0) :
    capacity U p - capacity U v =
      temp U x * x.2 * expansivity U p ^ 2 / compressibility U i := by
  obtain ⟨ha, hD, cv, cp, al, ka⟩ := values h hv hp hi hV
  rw [cv, cp, al, ka]
  have e : hess U x (1, 0) (1, 0) * hess U x (0, 1) (0, 1) =
      det U x + hess U x (1, 0) (0, 1) ^ 2 := by
    unfold det
    ring
  field_simp
  linear_combination temp U x * e

theorem entropic {U : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : Smooth U x) {γ : ℝ → ℝ × ℝ}
    (hγ : DifferentiableAt ℝ γ 0) (h0 : γ 0 = x) :
    capacity U γ = temp U x * rate Prod.fst γ / rate (temp U) γ := by
  have e : rate Prod.fst γ = (deriv γ 0).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ.hasDerivAt).deriv
  rw [capacity, (rates h hγ h0).2.1, e]

theorem line (x d : ℝ × ℝ) : DifferentiableAt ℝ (fun t : ℝ => x + t • d) 0 ∧
    (fun t : ℝ => x + t • d) 0 = x ∧ deriv (fun t : ℝ => x + t • d) 0 = d := by
  have h : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  exact ⟨h.differentiableAt, by simp, h.deriv⟩

theorem processes {U : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : Smooth U x)
    (ha : hess U x (1, 0) (1, 0) ≠ 0) (hD : det U x ≠ 0) :
    ∃ v p i : ℝ → ℝ × ℝ, Isochoric U x v ∧ Isobaric U x p ∧ Isothermal U x i := by
  obtain ⟨dv, v0, ev⟩ := line x (1, 0)
  obtain ⟨dp, p0, ep⟩ := line x (hess U x (0, 1) (0, 1), -hess U x (1, 0) (0, 1))
  obtain ⟨di, i0, ei⟩ := line x (-hess U x (1, 0) (0, 1), hess U x (1, 0) (1, 0))
  obtain ⟨v1, -, v3, -⟩ := rates h dv v0
  obtain ⟨-, -, p3, p4⟩ := rates h dp p0
  obtain ⟨-, -, i3, i4⟩ := rates h di i0
  unfold det at hD
  refine ⟨_, _, _, ⟨dv, v0, ?_, ?_⟩, ⟨dp, p0, ?_, ?_⟩, ⟨di, i0, ?_, ?_⟩⟩
  · rw [v1, ev]
  · rw [v3, ev]
    simpa using ha
  · rw [p4, ep]
    ring
  · rw [p3, ep]
    intro z
    apply hD
    linear_combination z
  · rw [i3, ei]
    ring
  · rw [i4, ei]
    intro z
    apply hD
    linear_combination -z

theorem head {U : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : Smooth U x)
    (ha : hess U x (1, 0) (1, 0) ≠ 0) (hD : det U x ≠ 0) (hV : x.2 ≠ 0) :
    (∃ v p i : ℝ → ℝ × ℝ, Isochoric U x v ∧ Isobaric U x p ∧ Isothermal U x i) ∧
    ∀ v p i : ℝ → ℝ × ℝ, Isochoric U x v → Isobaric U x p → Isothermal U x i →
      compressibility U i ≠ 0 ∧
      capacity U p - capacity U v =
        temp U x * x.2 * expansivity U p ^ 2 / compressibility U i := by
  refine ⟨processes h ha hD, fun v p i hv hp hi => ⟨?_, difference h hv hp hi hV⟩⟩
  rw [(values h hv hp hi hV).2.2.2.2.2]
  exact div_ne_zero ha (mul_ne_zero hV hD)

def gas (y : ℝ × ℝ) : ℝ := Real.exp y.1 / y.2

theorem gas_slope {y : ℝ × ℝ} (hy : y.2 ≠ 0) :
    HasFDerivAt gas ((Real.exp y.1 / y.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (Real.exp y.1 / y.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => Real.exp z.1)
      (Real.exp y.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) y := hasFDerivAt_fst.exp
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => (z.2)⁻¹)
      (-(y.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
    (hasDerivAt_inv hy).comp_hasFDerivAt y hasFDerivAt_snd
  have key := h1.mul h2
  convert key using 1
  refine ContinuousLinearMap.ext fun d => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

theorem gas_bend {y : ℝ × ℝ} (hy : y.2 ≠ 0) :
    HasFDerivAt (fun z : ℝ × ℝ => Real.exp z.1 / z.2 ^ 2)
      ((Real.exp y.1 / y.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (2 * Real.exp y.1 / y.2 ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => Real.exp z.1)
      (Real.exp y.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) y := hasFDerivAt_fst.exp
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => (z.2)⁻¹)
      (-(y.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
    (hasDerivAt_inv hy).comp_hasFDerivAt y hasFDerivAt_snd
  have key := h1.mul (h2.mul h2)
  have e : (fun z : ℝ × ℝ => Real.exp z.1 / z.2 ^ 2) =
      fun z => Real.exp z.1 * ((z.2)⁻¹ * (z.2)⁻¹) := by
    funext z
    ring
  rw [e]
  convert key using 1
  refine ContinuousLinearMap.ext fun d => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Pi.mul_apply]
  field_simp
  ring

theorem gas_values {x : ℝ × ℝ} (hx : x.2 ≠ 0) :
    Smooth gas x ∧ temp gas x = Real.exp x.1 / x.2 ∧ pres gas x = Real.exp x.1 / x.2 ^ 2 ∧
      hess gas x (1, 0) (1, 0) = Real.exp x.1 / x.2 ∧
      hess gas x (1, 0) (0, 1) = -(Real.exp x.1 / x.2 ^ 2) ∧
      hess gas x (0, 1) (0, 1) = 2 * Real.exp x.1 / x.2 ^ 3 := by
  have ev : ∀ᶠ y : ℝ × ℝ in 𝓝 x, y.2 ≠ 0 := continuous_snd.continuousAt.eventually_ne hx
  have eq : fderiv ℝ gas =ᶠ[𝓝 x] fun y => (Real.exp y.1 / y.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (Real.exp y.1 / y.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    ev.mono fun y hy => (gas_slope hy).fderiv
  have second := (((gas_slope hx).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).sub
    ((gas_bend hx).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).congr_of_eventuallyEq eq
  refine ⟨⟨ev.mono fun y hy => (gas_slope hy).differentiableAt, second.differentiableAt⟩, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp [temp, (gas_slope hx).fderiv]
  · simp [pres, (gas_slope hx).fderiv]
  · simp [hess, second.fderiv]
  · simp [hess, second.fderiv]
  · simp [hess, second.fderiv]

theorem mayer {x : ℝ × ℝ} (hx : x.2 ≠ 0) {v p i : ℝ → ℝ × ℝ} (hv : Isochoric gas x v)
    (hp : Isobaric gas x p) (hi : Isothermal gas x i) :
    pres gas x * x.2 = temp gas x ∧ capacity gas v = 1 ∧ capacity gas p = 2 := by
  obtain ⟨h, t, q, a, b, c⟩ := gas_values hx
  obtain ⟨-, -, cv, cp, -, -⟩ := values h hv hp hi hx
  refine ⟨?_, ?_, ?_⟩
  · rw [t, q]
    field_simp
  · rw [cv, t, a]
    field_simp
  · rw [cp, det, t, a, b, c]
    field_simp
    ring

theorem gas_processes {x : ℝ × ℝ} (hx : x.2 ≠ 0) :
    ∃ v p i : ℝ → ℝ × ℝ, Isochoric gas x v ∧ Isobaric gas x p ∧ Isothermal gas x i := by
  obtain ⟨h, -, -, a, b, c⟩ := gas_values hx
  have e := Real.exp_pos x.1
  refine processes h ?_ ?_
  · rw [a]
    exact div_ne_zero e.ne' hx
  · rw [det, a, b, c]
    field_simp
    ring_nf
    positivity

end W36.T0044

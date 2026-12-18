import Mathlib

-- Derive temperature, pressure and chemical potential as the derivatives of entropy with respect to energy, volume and particle number.

noncomputable section
namespace W35Q.T0017
open Filter Topology

abbrev State := ℝ × ℝ × ℝ

def contact (f : ℝ → ℝ) (T a : ℝ) : Prop :=
  ∃ work : ℝ → ℝ, HasDerivAt work a 0 ∧ IsLocalMin (fun t => work t - T * f t) 0

def readings (S : State → ℝ) (U V N T p μ : ℝ) : Prop :=
  contact (fun t => S (U+t,V,N)) T 1 ∧
  contact (fun t => S (U,V+t,N)) T p ∧
  contact (fun t => S (U,V,N+t)) T (-μ)

variable {f g : ℝ → ℝ} {a b T p μ : ℝ}

theorem balance (h : HasDerivAt f b 0) : contact f T a ↔ a = T * b := by
  constructor
  · rintro ⟨w, hw, hm⟩
    exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hw.fun_sub (h.const_mul T)))
  · rintro rfl
    refine ⟨fun t => T * f t + t * t, ?_, ?_⟩
    · have d := hasDerivAt_id' (0 : ℝ)
      simpa using (h.const_mul T).fun_add (d.fun_mul d)
    · filter_upwards with t
      linarith [mul_self_nonneg t]

theorem exchange (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (hm : IsLocalMax (fun t => f t + g (-t)) 0) : a = b := by
  have d : HasDerivAt (fun t => g (-t)) (b * (-1)) 0 :=
    (show HasDerivAt g b (-(0 : ℝ)) by simpa using hg).comp 0 (hasDerivAt_id' (0 : ℝ)).neg
  linarith [hm.hasDerivAt_eq_zero (hf.fun_add d)]

variable {S : State → ℝ} {U V N β π ν : ℝ}

theorem solve :
    (1 = T * β ∧ p = T * π ∧ -μ = T * ν) ↔
    β ≠ 0 ∧ T = 1 / β ∧ p = π / β ∧ μ = -ν / β := by
  constructor
  · rintro ⟨e, v, n⟩
    have hn : β ≠ 0 := right_ne_zero_of_mul (e.symm.trans_ne one_ne_zero)
    have ht := (eq_div_iff hn).mpr e.symm
    refine ⟨hn, ht, ?_, ?_⟩
    · rw [v, ht]
      ring
    · rw [ht] at n
      linear_combination -n
  · rintro ⟨hn, rfl, rfl, rfl⟩
    constructor
    · field_simp
    constructor <;> ring

theorem intensives (hU : HasDerivAt (fun t => S (U+t,V,N)) β 0)
    (hV : HasDerivAt (fun t => S (U,V+t,N)) π 0)
    (hN : HasDerivAt (fun t => S (U,V,N+t)) ν 0) :
    readings S U V N T p μ ↔ β ≠ 0 ∧ T = 1 / β ∧ p = π / β ∧ μ = -ν / β := by
  rw [readings, balance hU, balance hV, balance hN, solve]

theorem entropy_partials (hU : HasDerivAt (fun t => S (U+t,V,N)) β 0)
    (hV : HasDerivAt (fun t => S (U,V+t,N)) π 0)
    (hN : HasDerivAt (fun t => S (U,V,N+t)) ν 0)
    (r : readings S U V N T p μ) :
    T ≠ 0 ∧ β = 1 / T ∧ π = p / T ∧ ν = -μ / T := by
  rw [readings, balance hU, balance hV, balance hN] at r
  obtain ⟨e, v, n⟩ := r
  have ht : T ≠ 0 := left_ne_zero_of_mul (e.symm.trans_ne one_ne_zero)
  exact ⟨ht, (eq_div_iff ht).mpr ((mul_comm _ _).trans e.symm),
    (eq_div_iff ht).mpr ((mul_comm _ _).trans v.symm),
    (eq_div_iff ht).mpr ((mul_comm _ _).trans n.symm)⟩

theorem differential (D : State →L[ℝ] ℝ) (s v n : ℝ) :
    D (s,v,n) = s * D (1,0,0) + v * D (0,1,0) + n * D (0,0,1) := by
  have e : (s,v,n) = s • ((1,0,0) : State) + v • ((0,1,0) : State) +
      n • ((0,0,1) : State) := by ext <;> simp
  rw [e, map_add, map_add, map_smul, map_smul, map_smul]
  rfl

theorem first_law {D : State →L[ℝ] ℝ} (h : HasFDerivAt S D (U,V,N)) :
    readings S U V N T p μ ↔
      ∀ u v n : ℝ, u = T * D (u,v,n) - p * v + μ * n := by
  have d (u v n : ℝ) : HasDerivAt
      (fun t => S (U+t*u,V+t*v,N+t*n)) (D (u,v,n)) 0 := h.hasLineDerivAt (u,v,n)
  have du := d 1 0 0
  have dv := d 0 1 0
  have dn := d 0 0 1
  simp only [mul_one, mul_zero, add_zero] at du dv dn
  rw [readings, balance du, balance dv, balance dn]
  constructor
  · rintro ⟨e, hv, hn⟩ u v n
    rw [differential D u v n]
    linear_combination u * e + v * hv + n * hn
  · intro eqn
    exact ⟨by simpa using eqn 1 0 0, by linarith [eqn 0 1 0], by linarith [eqn 0 0 1]⟩

theorem energy_chart {E : State → ℝ} {D : State →L[ℝ] ℝ}
    (h : HasFDerivAt E D (S (U,V,N),V,N))
    (inv : ∀ᶠ z : State in 𝓝 (U,V,N), E (S z,z.2) = z.1)
    (hU : HasDerivAt (fun t => S (U+t,V,N)) β 0)
    (hV : HasDerivAt (fun t => S (U,V+t,N)) π 0)
    (hN : HasDerivAt (fun t => S (U,V,N+t)) ν 0) :
    β ≠ 0 ∧ D (1,0,0) = 1 / β ∧ -D (0,1,0) = π / β ∧ D (0,0,1) = -ν / β := by
  have test {u v n : ℝ → ℝ} {x y z s : ℝ}
      (hu : HasDerivAt u x 0) (hv : HasDerivAt v y 0) (hn : HasDerivAt n z 0)
      (e : (u 0,v 0,n 0) = (U,V,N))
      (ds : HasDerivAt (fun t => S (u t,v t,n t)) s 0) : x = D (s,y,z) := by
    have d := hv.prodMk hn
    have q : HasFDerivAt E D (S (u 0,v 0,n 0),v 0,n 0) := by
      obtain ⟨e₁,e₂,e₃⟩ : u 0 = U ∧ v 0 = V ∧ n 0 = N := by simpa using e
      rw [e₁, e₂, e₃]
      exact h
    have w := q.comp_hasDerivAt 0 (ds.prodMk d)
    have c := (hu.prodMk d).continuousAt.tendsto
    rw [e] at c
    exact hu.unique (w.congr_of_eventuallyEq ((c.eventually inv).mono fun _ he => he.symm))
  have d (w : ℝ) := (hasDerivAt_id' (0 : ℝ)).const_add w
  have k (w : ℝ) := hasDerivAt_const (0 : ℝ) w
  have u := test (d U) (k V) (k N) (by simp) hU
  have v := test (k U) (d V) (k N) (by simp) hV
  have n := test (k U) (k V) (d N) (by simp) hN
  rw [differential D β] at u
  rw [differential D π] at v
  rw [differential D ν] at n
  apply solve.mp
  exact ⟨by linarith, by linarith, by linarith⟩

end W35Q.T0017

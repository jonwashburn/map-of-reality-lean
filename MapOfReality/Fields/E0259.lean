import Mathlib

namespace W35S_E0259

open Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def frame (A : Fin 8 → Mat) (a : Option (Fin 8)) : Mat :=
  a.elim 1 A

noncomputable def dual (B : Fin 8 → Mat) (a : Option (Fin 8)) : Mat :=
  a.elim ((1/3 : ℂ) • (1 : Mat)) B

def Paired (A B : Fin 8 → Mat) : Prop :=
  (∀ i, trace (A i) = 0) ∧ (∀ j, trace (B j) = 0) ∧
    ∀ i j, trace (A i * B j) = if i = j then 1 else 0

theorem biorthogonal {A B : Fin 8 → Mat} (h : Paired A B)
    (i j : Option (Fin 8)) :
    trace (frame A i * dual B j) = if i = j then 1 else 0 := by
  obtain ⟨ha,hb,hab⟩ := h
  cases i <;> cases j <;>
    norm_num [frame, dual, Matrix.mul_smul, ha, hb, hab] <;> simp

theorem independent {A B : Fin 8 → Mat} (h : Paired A B) :
    LinearIndependent ℂ (frame A) := by
  rw [Fintype.linearIndependent_iff]
  intro f e i
  have t := congrArg (fun X : Mat => trace (X * dual B i)) e
  simp only [Matrix.sum_mul, Matrix.smul_mul, trace_sum] at t
  simpa [biorthogonal h, -Fintype.sum_option] using t

theorem expand {A B : Fin 8 → Mat} (h : Paired A B) (X : Mat) :
    ∑ a, trace (X * dual B a) • frame A a = X := by
  have full := (independent h).span_eq_top_of_card_eq_finrank (by
    simp [Mat, Module.finrank_matrix])
  have mem : X ∈ Submodule.span ℂ (Set.range (frame A)) := full.symm ▸ Submodule.mem_top
  induction mem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    simp [biorthogonal h, ite_smul]
  | zero => simp
  | add x y _ _ ex ey =>
    simp only [add_mul, trace_add, add_smul, Finset.sum_add_distrib, ex, ey]
  | smul c x _ ex =>
    simp only [Matrix.smul_mul, trace_smul, smul_assoc, ← Finset.smul_sum, ex]

theorem contraction {A B : Fin 8 → Mat} (h : Paired A B) (i j k : Fin 3) :
    ∑ a, A a i k * B a k j =
      (1 : Mat) i j - (1/3 : ℂ) * (1 : Mat) k j * (1 : Mat) i k := by
  have e := congrArg (fun X : Mat => X i k) (expand h (single j k 1))
  simp only [Fintype.sum_option, trace_single_mul, one_mul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dual, frame, Option.elim] at e
  have t : (single j k (1 : ℂ)) i k = (1 : Mat) i j := by
    simp [single, Matrix.one_apply, eq_comm]
  rw [t] at e
  rw [← e, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem intrinsic {A B : Fin 8 → Mat} (h : Paired A B) :
    ∑ a, A a * B a = (8/3 : ℂ) • (1 : Mat) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [contraction h, Finset.sum_sub_distrib]
  have e : ∑ k : Fin 3, (1/3 : ℂ) * (1 : Mat) k j * (1 : Mat) i k =
      (1/3 : ℂ) * (1 : Mat) i j := by
    simp [Matrix.one_apply]
  rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem normalization (T : Fin 8 → Mat) (h : ∀ a, trace (T a) = 0)
    (w : ℂ) (hw : w ≠ 0)
    (g : ∀ a b, trace (T a * T b) = if a = b then w else 0) :
    ∑ a, T a * T a = (8*w/3) • (1 : Mat) := by
  have p : Paired T (fun a => w⁻¹ • T a) := by
    refine ⟨h,fun i => by simp [h],?_⟩
    intro i j
    by_cases e : i = j <;> simp [g, e, hw]
  have t := congrArg (fun X : Mat => w • X) (intrinsic p)
  simp only [Matrix.mul_smul, ← Finset.smul_sum, smul_smul, mul_inv_cancel₀ hw, one_smul] at t
  rw [t]
  congr 1
  ring

theorem head (T : Fin 8 → Mat) (h : ∀ a, trace (T a) = 0)
    (g : ∀ a b, trace (T a * T b) = if a = b then 1/2 else 0)
    (v : Fin 3 → ℂ) :
    ∑ a, T a *ᵥ (T a *ᵥ v) = (4/3 : ℂ) • v := by
  simp only [mulVec_mulVec, ← Matrix.sum_mulVec]
  rw [normalization T h (1/2) (by norm_num) g, smul_mulVec, one_mulVec]
  norm_num

noncomputable def generators (r : ℂ) : Fin 8 → Mat :=
  ![!![0,1/2,0; 1/2,0,0; 0,0,0],
    !![0,-Complex.I/2,0; Complex.I/2,0,0; 0,0,0],
    !![1/2,0,0; 0,-1/2,0; 0,0,0],
    !![0,0,1/2; 0,0,0; 1/2,0,0],
    !![0,0,-Complex.I/2; 0,0,0; Complex.I/2,0,0],
    !![0,0,0; 0,0,1/2; 0,1/2,0],
    !![0,0,0; 0,0,-Complex.I/2; 0,Complex.I/2,0],
    !![r,0,0; 0,r,0; 0,0,-2*r]]

set_option maxHeartbeats 3000000 in
theorem canonical (v : Fin 3 → ℂ) :
    let T := generators (Real.sqrt (1/12))
    (∀ a, (T a)ᴴ = T a) ∧
    (∀ a, trace (T a) = 0) ∧
    (∀ a b, trace (T a * T b) = if a = b then 1/2 else 0) ∧
    ∑ a, T a *ᵥ (T a *ᵥ v) = (4/3 : ℂ) • v := by
  let r : ℂ := Real.sqrt (1/12)
  have r2 : r^2 = 1/12 := by
    unfold r
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h : ∀ a, trace (generators r a) = 0 := by
    intro a
    fin_cases a <;> norm_num [generators, trace, Fin.sum_univ_succ]
    ring
  have g : ∀ a b, trace (generators r a * generators r b) =
      if a = b then 1/2 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      norm_num [generators, trace, Fin.sum_univ_succ, mul_apply] <;>
      ring_nf <;> norm_num [Complex.I_sq, r2]
  refine ⟨?_, h, g, head _ h g v⟩
  intro a
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [generators, conjTranspose_apply]

end W35S_E0259

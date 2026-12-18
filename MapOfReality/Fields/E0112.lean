import Mathlib

noncomputable section
namespace W35V_E0112
open Matrix
open scoped Matrix ComplexConjugate

abbrev Colour := Fin 3 → ℂ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
abbrev Slot (n m : ℕ) := Fin n ⊕ Fin m
abbrev Tensor (n m : ℕ) := MultilinearMap ℂ (fun _ : Slot n m => Colour) ℂ

def act {n m : ℕ} (A : Mat) (x : Slot n m → Colour) : Slot n m → Colour :=
  Sum.elim (fun i => x (.inl i) ᵥ* Aᴴ) (fun j => A *ᵥ x (.inr j))

def Singlet (n m : ℕ) : Prop :=
  ∃ f : Tensor n m, (∃ x, f x ≠ 0) ∧
    ∀ A ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ x, f (act A x) = f x

theorem centre {z : ℂ} (hz : IsPrimitiveRoot z 3) :
    z • (1 : Mat) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧ star z = z⁻¹ := by
  have hn := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide)
  have hu : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    simp
  refine ⟨Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩, (inv_eq_of_mul_eq_one_right hu).symm⟩
  · rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_assoc,
      mul_smul_comm, one_mul, smul_smul, hu, one_smul]
  · rw [Matrix.det_smul, Fintype.card_fin, hz.pow_eq_one, Matrix.det_one, one_mul]

theorem necessary {n m : ℕ} (h : Singlet n m) : (3 : ℤ) ∣ (n : ℤ) - m := by
  obtain ⟨f, ⟨x,hx⟩, hi⟩ := h
  let z := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have hz : IsPrimitiveRoot z 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  obtain ⟨ha, hs⟩ := centre hz
  let c : Slot n m → ℂ := Sum.elim (fun _ => z⁻¹) (fun _ => z)
  have e : act (z • (1 : Mat)) x = fun i => c i • x i := by
    funext i
    rcases i with i | i
    · simp [act, c, Matrix.conjTranspose_smul, hs, Matrix.vecMul_smul]
    · simp [act, c, Matrix.smul_mulVec]
  have he := hi _ ha x
  rw [e, f.map_smul_univ, smul_eq_mul, Fintype.prod_sum_type] at he
  simp only [c, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at he
  have he' : z⁻¹ ^ n * z ^ m = 1 := mul_right_cancel₀ hx (he.trans (one_mul _).symm)
  have hdiv : (3 : ℤ) ∣ (m : ℤ) - n := by
    apply (hz.zpow_eq_one_iff_dvd _).mp
    rw [zpow_sub₀ (hz.ne_zero (by decide)), zpow_natCast, zpow_natCast, div_eq_mul_inv,
      ← inv_pow, mul_comm]
    exact he'
  omega

theorem vacuum : Singlet 0 0 := by
  let f : Tensor 0 0 := MultilinearMap.mk' (fun _ => 1)
    (by intro x i; exact isEmptyElim i) (by intro x i; exact isEmptyElim i)
  exact ⟨f, ⟨0, one_ne_zero⟩, fun _ _ _ => rfl⟩

def pairing : Tensor 1 1 :=
  MultilinearMap.mk' (fun x => x (.inl 0) ⬝ᵥ x (.inr 0))
    (by
      intro x i a b
      rcases i with i | i <;> fin_cases i <;> simp [add_dotProduct, dotProduct_add])
    (by
      intro x i c a
      rcases i with i | i <;> fin_cases i <;> simp [smul_dotProduct, dotProduct_smul])

theorem meson : Singlet 1 1 := by
  refine ⟨pairing, ⟨fun _ => ![1,0,0], ?_⟩, ?_⟩
  · change (![1,0,0] : Colour) ⬝ᵥ ![1,0,0] ≠ 0
    simp [dotProduct, Fin.sum_univ_succ]
  · intro A hA x
    have hu : Aᴴ * A = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hA).1
    change x (.inl 0) ᵥ* Aᴴ ⬝ᵥ A *ᵥ x (.inr 0) = x (.inl 0) ⬝ᵥ x (.inr 0)
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hu, Matrix.vecMul_one]

def qSlots : Fin 3 ≃ Slot 3 0 := Equiv.ofBijective Sum.inl (by
  refine ⟨Sum.inl_injective, ?_⟩
  rintro (i|i)
  · exact ⟨i, rfl⟩
  · exact Fin.elim0 i)

def aSlots : Fin 3 ≃ Slot 0 3 := Equiv.ofBijective Sum.inr (by
  refine ⟨Sum.inr_injective, ?_⟩
  rintro (i|i)
  · exact Fin.elim0 i
  · exact ⟨i, rfl⟩)

def epsilon : MultilinearMap ℂ (fun _ : Fin 3 => Colour) ℂ :=
  Matrix.detRowAlternating.toMultilinearMap

theorem baryon : Singlet 3 0 := by
  refine ⟨epsilon.domDomCongr qSlots, ⟨Sum.elim (1 : Mat) 0, ?_⟩, ?_⟩
  · change (1 : Mat).det ≠ 0
    rw [Matrix.det_one]
    exact one_ne_zero
  · intro A hA x
    have hd := (Matrix.mem_specialUnitaryGroup_iff.mp hA).2
    let M : Mat := Matrix.of fun i => x (.inl i)
    change (M * Aᴴ).det = M.det
    rw [Matrix.det_mul, Matrix.det_conjTranspose, hd, star_one, mul_one]

theorem antibaryon : Singlet 0 3 := by
  refine ⟨epsilon.domDomCongr aSlots, ⟨Sum.elim 0 (1 : Mat), ?_⟩, ?_⟩
  · change (1 : Mat).det ≠ 0
    rw [Matrix.det_one]
    exact one_ne_zero
  · intro A hA x
    have hd := (Matrix.mem_specialUnitaryGroup_iff.mp hA).2
    let M : Mat := Matrix.of fun i => x (.inr i)
    have hrows : (fun i : Fin 3 => A *ᵥ x (.inr i)) = fun i => x (.inr i) ᵥ* Aᵀ := by
      funext i
      rw [Matrix.vecMul_transpose]
    change epsilon (fun i => A *ᵥ x (.inr i)) = M.det
    rw [hrows]
    change (M * Aᵀ).det = M.det
    rw [Matrix.det_mul, Matrix.det_transpose, hd, mul_one]

def join (n m p q : ℕ) : Slot n m ⊕ Slot p q ≃ Slot (n+p) (m+q) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

def product {n m p q : ℕ} (f : Tensor n m) (g : Tensor p q) : Tensor (n+p) (m+q) :=
  ((TensorProduct.lid ℂ ℂ).toLinearMap.compMultilinearMap
    (f.domCoprod g)).domDomCongr (join n m p q)

theorem product_apply {n m p q : ℕ} (f : Tensor n m) (g : Tensor p q)
    (x : Slot (n+p) (m+q) → Colour) :
    product f g x = f (fun i => x (join n m p q (.inl i))) *
      g (fun i => x (join n m p q (.inr i))) := by
  rfl

theorem combine {n m p q : ℕ} (h : Singlet n m) (k : Singlet p q) :
    Singlet (n+p) (m+q) := by
  obtain ⟨f, ⟨u,hu⟩, hf⟩ := h
  obtain ⟨g, ⟨v,hv⟩, hg⟩ := k
  let e := join n m p q
  refine ⟨product f g, ⟨fun i => Sum.elim u v (e.symm i), ?_⟩, ?_⟩
  · rw [product_apply]
    simpa only [e, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] using mul_ne_zero hu hv
  · intro A hA x
    have h₁ : (fun i => act A x (e (.inl i))) = act A (fun i => x (e (.inl i))) := by
      funext i
      rcases i with i | i <;> rfl
    have h₂ : (fun i => act A x (e (.inr i))) = act A (fun i => x (e (.inr i))) := by
      funext i
      rcases i with i | i <;> rfl
    rw [product_apply, product_apply, h₁, h₂, hf _ hA, hg _ hA]

theorem copies {n m : ℕ} (h : Singlet n m) (k : ℕ) : Singlet (n*k) (m*k) := by
  induction k with
  | zero => simpa using vacuum
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact combine ih h

theorem construct (a b d : ℕ) : Singlet (a + 3*b) (a + 3*d) := by
  simpa using combine (combine (copies meson a) (copies baryon b)) (copies antibaryon d)

theorem head (n m : ℕ) : Singlet n m ↔ (3 : ℤ) ∣ (n : ℤ) - m := by
  refine ⟨necessary, fun h => ?_⟩
  have hn : n % 3 + 3 * (n / 3) = n := by omega
  have hm : n % 3 + 3 * (m / 3) = m := by omega
  simpa only [hn, hm] using construct (n % 3) (n / 3) (m / 3)

end W35V_E0112

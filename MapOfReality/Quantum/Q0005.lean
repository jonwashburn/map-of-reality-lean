import Mathlib
-- Derive that the state space of a composite system is the tensor product of its parts' state spaces.

/-!
# The state space of a composite system

Setting. `U`, `V` and `H` are complete complex inner product spaces of any dimension; neither
finite dimension nor separability is assumed. `U` and `V` are the state spaces of two parts and
`H` is the state space of the whole. The bounded operators of the parts act on `H` through two
maps `A` and `B` that preserve sums, products, scalar multiples, the identity and adjoints.
`ket a x` is the rank-one operator `z ↦ ⟪a, z⟫ • x`.

The completed tensor product is `Completion (U ⊗[ℂ] V)`: the completion of the algebraic tensor
product for the inner product with `⟪a ⊗ₜ b, c ⊗ₜ d⟫ = ⟪a, c⟫ * ⟪b, d⟫` (`inner_tmul_coe`).

Main theorem (`composite`). Assume that
* `A` and `B` are injective (different operators of a part act differently on the whole),
* every `A L` commutes with every `B R`,
* no closed subspace of `H` other than zero and `H` is carried into itself by all `A L ∘ B R`.
Then there is a linear isometric bijection `F` from the completed tensor product onto `H` with
`F ((L ⊗ R) t) = A L (B R (F t))` for every algebraic tensor `t`.

Further results.
* `composite_converse`, `composite_iff`: for a nonzero `H` the three conditions follow from the
  existence of such an `F`, so they are equivalent to it.
* `realization`: for all nonzero `U` and `V` the completed tensor product itself, with
  `L ↦ L ⊗ 1` and `R ↦ 1 ⊗ R`, satisfies the three conditions; `L ⊗ R` is bounded for the inner
  product norm (`norm_map_le`) and extends to the completion (`tensorOp`).
* `intertwines_closure`: `F` carries the extended `L ⊗ R` to `A L ∘ B R` on the whole completed
  tensor product.
* `injective_of_ket_ne_zero`: `A` is injective as soon as one `A (ket a a)` is not zero.
  `injective_of_finiteDimensional`: for a finite-dimensional `U` and a nonzero `H` injectivity
  is automatic. `composite_finiteDimensional`, `dimension`: with finite-dimensional parts the
  algebraic tensor product is isometric to `H` and the dimensions multiply; no dimension is
  assumed for `H`.
* `composite_basis`: Hilbert bases of `U` and `V` give a Hilbert basis of `H` indexed by the
  pairs of indices, with matrix elements `⟪bU i, L (bU k)⟫ * ⟪bV j, R (bV l)⟫` for `A L ∘ B R`.
* `joint_unitary`: unitary operators of the parts act together as a linear isometric bijection
  of `H`; this uses none of the three conditions.
* `sharp_commutation`, `sharp_irreducible`, `sharp_injective`: three examples in which exactly
  one of the three conditions fails and the conclusion fails.
* `witness_infinite`, `witness_plane`: an infinite-dimensional example and a dimension count.

Limits. The file does not construct a nonzero `H` on which commutation and irreducibility hold
while injectivity fails, and it does not prove that injectivity is automatic for separable
spaces. Unbounded operators are not treated.
-/

namespace W56_Q0005

open scoped TensorProduct InnerProductSpace
open UniformSpace

noncomputable section

section RankOne

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- The rank-one operator sending `z` to `⟪a, z⟫ • x`. -/
def ket (a x : U) : U →L[ℂ] U := (innerSL ℂ a).smulRight x

theorem ket_apply (a x z : U) : ket a x z = ⟪a, z⟫_ℂ • x := rfl

theorem ket_add (a x y : U) : ket a (x + y) = ket a x + ket a y := by
  ext z
  simp only [ket_apply, ContinuousLinearMap.add_apply, smul_add]

theorem ket_smul (a : U) (c : ℂ) (x : U) : ket a (c • x) = c • ket a x := by
  ext z
  simp only [ket_apply, ContinuousLinearMap.smul_apply]
  exact smul_comm _ _ _

theorem mul_ket (L : U →L[ℂ] U) (a x : U) : L * ket a x = ket a (L x) := by
  ext z
  simp only [ContinuousLinearMap.mul_apply, ket_apply, map_smul]

theorem ket_mul (a x b y : U) : ket a x * ket b y = ⟪a, y⟫_ℂ • ket b x := by
  ext z
  simp only [ContinuousLinearMap.mul_apply, ket_apply, ContinuousLinearMap.smul_apply,
    inner_smul_right, mul_smul]
  exact smul_comm _ _ _

theorem ket_ne_zero {a : U} (ha : a ≠ 0) : ket a a ≠ 0 := by
  intro h
  have h1 : ket a a a = 0 := by rw [h]; rfl
  rw [ket_apply, smul_eq_zero, inner_self_eq_zero] at h1
  exact ha (h1.elim id id)

theorem ket_mul_self {a : U} (ha : ‖a‖ = 1) : ket a a * ket a a = ket a a := by
  rw [ket_mul, inner_self_eq_norm_sq_to_K, ha, RCLike.ofReal_one, one_pow, one_smul]

theorem star_ket [CompleteSpace U] (a x : U) : star (ket a x) = ket x a := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u w
  simp only [ket_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

end RankOne

section Extension

variable {T X : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Two continuous linear maps on the completion that agree on the dense copy of `T` are equal. -/
theorem ext_coe {G₁ G₂ : Completion T →L[ℂ] X} (h : ∀ t : T, G₁ (t : Completion T) = G₂ t) :
    G₁ = G₂ := by
  ext c
  exact Completion.induction_on c (isClosed_eq G₁.continuous G₂.continuous) h

/-- The value on the dense copy of `T` of the extension of a bounded linear map. -/
theorem extend_coe [CompleteSpace X] (f : T →ₗ[ℂ] X) {C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C * ‖t‖) (t : T) :
    f.extendOfNorm (Completion.toComplₗᵢ (𝕜 := ℂ) (E := T)).toLinearMap (t : Completion T) = f t :=
  LinearMap.extendOfNorm_eq (e := (Completion.toComplₗᵢ (𝕜 := ℂ) (E := T)).toLinearMap)
    Completion.denseRange_coe ⟨C, fun s => by simpa using hC s⟩ t

end Extension

section Dense

variable {U V H X : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup X] [NormedSpace ℂ X] in
/-- The inner product of the completed tensor product on product vectors. -/
theorem inner_tmul_coe (a c : U) (b d : V) :
    ⟪((a ⊗ₜ[ℂ] b : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)),
      ((c ⊗ₜ[ℂ] d : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V))⟫_ℂ = ⟪a, c⟫_ℂ * ⟪b, d⟫_ℂ := by
  rw [Completion.inner_coe, TensorProduct.inner_tmul]

/-- Two continuous linear maps on `H` that agree on the images of the product vectors are
equal. -/
theorem hom_ext (F : Completion (U ⊗[ℂ] V) ≃ₗᵢ[ℂ] H) {G₁ G₂ : H →L[ℂ] X}
    (h : ∀ (x : U) (y : V), G₁ (F ((x ⊗ₜ[ℂ] y : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V))) =
      G₂ (F ((x ⊗ₜ[ℂ] y : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)))) : G₁ = G₂ := by
  have h1 : G₁.comp F.toLinearIsometry.toContinuousLinearMap =
      G₂.comp F.toLinearIsometry.toContinuousLinearMap := ext_coe (fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [Completion.coe_zero, map_zero]
    | tmul x y => exact h x y
    | add s t hs ht => simp only [Completion.coe_add, map_add, hs, ht])
  ext z
  have h2 := DFunLike.congr_fun h1 (F.symm z)
  simpa using h2

/-- A closed subspace of `H` that contains the images of all product vectors is all of `H`. -/
theorem eq_top_of_tmul_mem (F : Completion (U ⊗[ℂ] V) ≃ₗᵢ[ℂ] H) {S : Submodule ℂ H}
    (hS : IsClosed (S : Set H))
    (h : ∀ (x : U) (y : V), F ((x ⊗ₜ[ℂ] y : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)) ∈ S) :
    S = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro w
  have h1 : ∀ c : Completion (U ⊗[ℂ] V), F c ∈ S := fun c =>
    Completion.induction_on c (hS.preimage F.continuous) (fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rw [Completion.coe_zero, map_zero]; exact S.zero_mem
      | tmul x y => exact h x y
      | add s t hs ht => rw [Completion.coe_add, map_add]; exact S.add_mem hs ht)
  have h2 := h1 (F.symm w)
  rwa [F.apply_symm_apply] at h2

/-- The completed tensor product of two nonzero spaces is nonzero. -/
theorem nontrivial_completion [Nontrivial U] [Nontrivial V] :
    Nontrivial (Completion (U ⊗[ℂ] V)) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : U)
  obtain ⟨b, hb⟩ := exists_ne (0 : V)
  have hne : ((a ⊗ₜ[ℂ] b : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)) ≠ 0 := by
    rw [← norm_ne_zero_iff, Completion.norm_coe, TensorProduct.norm_tmul]
    exact mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)
  exact ⟨⟨_, _, hne⟩⟩

end Dense

section Composite

variable {U V H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (A : (U →L[ℂ] U) →⋆ₐ[ℂ] (H →L[ℂ] H)) (B : (V →L[ℂ] V) →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem matrix_element (a x y : U) (w z : H) :
    ⟪A (ket a x) w, A (ket a y) z⟫_ℂ = ⟪x, y⟫_ℂ * ⟪w, A (ket a a) z⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    star_ket, ← ContinuousLinearMap.mul_apply, ← map_mul, ket_mul, map_smul,
    ContinuousLinearMap.smul_apply, inner_smul_right]

/-- A homomorphism that does not send one rank-one operator `ket a a` to zero is injective. -/
theorem injective_of_ket_ne_zero {a : U} (h : A (ket a a) ≠ 0) : Function.Injective A := by
  rw [injective_iff_map_eq_zero]
  intro L hL
  by_contra hne
  obtain ⟨z, hz⟩ : ∃ z, L z ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne (ContinuousLinearMap.ext fun z => by simpa using hall z)
  apply h
  have key : ket (L z) a * L * ket a z = ⟪L z, L z⟫_ℂ • ket a a := by
    rw [mul_assoc, mul_ket, ket_mul]
  have hzz : ⟪L z, L z⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hz
  have h0 : A (⟪L z, L z⟫_ℂ • ket a a) = 0 := by
    rw [← key, map_mul, map_mul, hL, mul_zero, zero_mul]
  rw [map_smul, smul_eq_zero] at h0
  exact h0.resolve_left hzz

/-- An injective homomorphism sends no rank-one operator `ket a a` with `a ≠ 0` to zero. -/
theorem ket_ne_zero_of_injective (hA : Function.Injective A) {a : U} (ha : a ≠ 0) :
    A (ket a a) ≠ 0 :=
  fun h => ket_ne_zero ha (hA (h.trans (map_zero A).symm))

theorem apply_ket_self {a : U} (ha : ‖a‖ = 1) (y : H) :
    A (ket a a) (A (ket a a) y) = A (ket a a) y := by
  rw [← ContinuousLinearMap.mul_apply, ← map_mul, ket_mul_self ha]

/-- No closed subspace other than zero and the whole space is carried into itself by every
`A L ∘ B R`. -/
def IrreduciblePair : Prop :=
  ∀ S : Submodule ℂ H, IsClosed (S : Set H) →
    (∀ (L : U →L[ℂ] U) (R : V →L[ℂ] V) (z : H), z ∈ S → A L (B R z) ∈ S) → S = ⊥ ∨ S = ⊤

theorem exists_apply_ne_zero (hc : ∀ L R z, A L (B R z) = B R (A L z)) (hi : IrreduciblePair A B)
    {q : H →L[ℂ] H} (hq : q ≠ 0) {z : H} (hz : z ≠ 0) :
    ∃ (L : U →L[ℂ] U) (R : V →L[ℂ] V), q (A L (B R z)) ≠ 0 := by
  by_contra hall
  push_neg at hall
  rcases hi (⨅ (L : U →L[ℂ] U) (R : V →L[ℂ] V), LinearMap.ker (q * (A L * B R)))
      (by
        rw [Submodule.coe_iInf]
        refine isClosed_iInter fun L => ?_
        rw [Submodule.coe_iInf]
        exact isClosed_iInter fun R => ContinuousLinearMap.isClosed_ker _)
      (by
        intro L R w hw
        simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.mul_apply] at hw ⊢
        intro L' R'
        have h1 := hw (L' * L) (R' * R)
        rwa [map_mul, map_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
          hc L R'] at h1) with h | h
  · apply hz
    refine (Submodule.eq_bot_iff _).1 h z ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.mul_apply]
    exact hall
  · apply hq
    ext w
    have hw : w ∈ (⨅ (L : U →L[ℂ] U) (R : V →L[ℂ] V), LinearMap.ker (q * (A L * B R))) := by
      rw [h]; exact Submodule.mem_top
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.mul_apply] at hw
    have h1 := hw 1 1
    rwa [map_one, map_one] at h1

theorem exists_unit_fixed (hA : Function.Injective A) (hB : Function.Injective B)
    (hc : ∀ L R z, A L (B R z) = B R (A L z)) (hi : IrreduciblePair A B)
    {a : U} {b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ v : H, ‖v‖ = 1 ∧ A (ket a a) v = v ∧ B (ket b b) v = v := by
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    exact zero_ne_one ha
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, norm_zero] at hb
    exact zero_ne_one hb
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, A (ket a a) h₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact ket_ne_zero_of_injective A hA ha0 (ContinuousLinearMap.ext fun z => by simpa using hall z)
  obtain ⟨L, R, hLR⟩ := exists_apply_ne_zero A B hc hi (ket_ne_zero_of_injective B hB hb0) hh₀
  have hw0 : A (ket a a) (B (ket b b) (B R h₀)) ≠ 0 := by
    intro h0
    apply hLR
    rw [← hc (ket a a) R h₀, ← hc L (ket b b), ← hc (ket a a) (ket b b), h0, map_zero]
  refine ⟨(‖A (ket a a) (B (ket b b) (B R h₀))‖⁻¹ : ℂ) • A (ket a a) (B (ket b b) (B R h₀)),
    norm_smul_inv_norm hw0, ?_, ?_⟩
  · rw [map_smul, apply_ket_self A ha]
  · rw [map_smul, ← hc (ket a a) (ket b b), apply_ket_self B hb]

/-- The linear map on the algebraic tensor product sending `x ⊗ₜ y` to
`A (ket a x) (B (ket b y) v)`. -/
def join (a : U) (b : V) (v : H) : U ⊗[ℂ] V →ₗ[ℂ] H :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun x y => A (ket a x) (B (ket b y) v))
    (by intro x x' y; simp only [ket_add, map_add, ContinuousLinearMap.add_apply])
    (by intro c x y; simp only [ket_smul, map_smul, ContinuousLinearMap.smul_apply])
    (by intro x y y'; simp only [ket_add, map_add, ContinuousLinearMap.add_apply])
    (by intro c x y; simp only [ket_smul, map_smul, ContinuousLinearMap.smul_apply]))

theorem join_tmul (a x : U) (b y : V) (v : H) :
    join A B a b v (x ⊗ₜ[ℂ] y) = A (ket a x) (B (ket b y) v) := rfl

theorem join_map (hc : ∀ L R z, A L (B R z) = B R (A L z)) (a : U) (b : V) (v : H)
    (L : U →L[ℂ] U) (R : V →L[ℂ] V) (t : U ⊗[ℂ] V) :
    join A B a b v (TensorProduct.map (L : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t) =
      A L (B R (join A B a b v t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    rw [TensorProduct.map_tmul, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
      join_tmul, join_tmul, ← mul_ket, ← mul_ket, map_mul, map_mul,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hc (ket a x) R]
  | add s t hs ht => simp only [map_add, hs, ht]

theorem inner_join (hc : ∀ L R z, A L (B R z) = B R (A L z)) {a : U} {b : V} {v : H}
    (hv : ‖v‖ = 1) (ha : A (ket a a) v = v) (hb : B (ket b b) v = v) (s t : U ⊗[ℂ] V) :
    ⟪join A B a b v s, join A B a b v t⟫_ℂ = ⟪s, t⟫_ℂ := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, inner_zero_left]
  | add s₁ s₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, inner_zero_right]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | tmul x' y' =>
      rw [join_tmul, join_tmul, matrix_element, hc (ket a a), ha, matrix_element, hb,
        inner_self_eq_norm_sq_to_K, hv, TensorProduct.inner_tmul, RCLike.ofReal_one, one_pow,
        mul_one]

theorem exists_equiv_of_fixed (hc : ∀ L R z, A L (B R z) = B R (A L z))
    (hi : IrreduciblePair A B) {a : U} {b : V} {v : H}
    (hv : ‖v‖ = 1) (ha : A (ket a a) v = v) (hb : B (ket b b) v = v) :
    ∃ F : Completion (U ⊗[ℂ] V) ≃ₗᵢ[ℂ] H, ∀ (L : U →L[ℂ] U) (R : V →L[ℂ] V) (t : U ⊗[ℂ] V),
      F ((TensorProduct.map (L : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t : U ⊗[ℂ] V) :
        Completion (U ⊗[ℂ] V)) = A L (B R (F (t : Completion (U ⊗[ℂ] V)))) := by
  have hiso : ∀ t : U ⊗[ℂ] V, ‖join A B a b v t‖ = ‖t‖ := fun t =>
    ((join A B a b v).isometryOfInner (inner_join A B hc hv ha hb)).norm_map t
  have hG : ∀ t : U ⊗[ℂ] V,
      (join A B a b v).extendOfNorm (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
        (t : Completion (U ⊗[ℂ] V)) = join A B a b v t :=
    extend_coe (join A B a b v) (C := 1) (fun t => by rw [one_mul, hiso])
  have hGn : ∀ c : Completion (U ⊗[ℂ] V),
      ‖(join A B a b v).extendOfNorm (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap c‖ = ‖c‖ :=
    fun c => Completion.induction_on c
      (isClosed_eq (continuous_norm.comp (ContinuousLinearMap.continuous _)) continuous_norm)
      (fun t => by rw [hG, Completion.norm_coe, hiso])
  have hclosed : IsClosed (Set.range
      ((join A B a b v).extendOfNorm
        (Completion.toComplₗᵢ (𝕜 := ℂ) (E := U ⊗[ℂ] V)).toLinearMap)) :=
    (AddMonoidHomClass.isometry_of_norm _ hGn).isClosedEmbedding.isClosed_range
  rcases hi (LinearMap.range
      ((join A B a b v).extendOfNorm
        (Completion.toComplₗᵢ (𝕜 := ℂ) (E := U ⊗[ℂ] V)).toLinearMap).toLinearMap)
      (by rw [LinearMap.coe_range]; exact hclosed)
      (by
        rintro L R _ ⟨c, rfl⟩
        refine Completion.induction_on c (hclosed.preimage
          ((A L).continuous.comp ((B R).continuous.comp (ContinuousLinearMap.continuous _)))) ?_
        intro t
        exact ⟨((TensorProduct.map (L : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t : U ⊗[ℂ] V) :
          Completion (U ⊗[ℂ] V)), by
            rw [ContinuousLinearMap.coe_coe, hG, join_map A B hc, hG]⟩)
    with h | h
  · exfalso
    have hmem : v ∈ LinearMap.range
        ((join A B a b v).extendOfNorm
          (Completion.toComplₗᵢ (𝕜 := ℂ) (E := U ⊗[ℂ] V)).toLinearMap).toLinearMap :=
      ⟨((a ⊗ₜ[ℂ] b : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)), by
        rw [ContinuousLinearMap.coe_coe, hG, join_tmul, hb, ha]⟩
    rw [h, Submodule.mem_bot] at hmem
    rw [hmem, norm_zero] at hv
    exact zero_ne_one hv
  · refine ⟨LinearIsometryEquiv.ofSurjective
      ⟨((join A B a b v).extendOfNorm
        (Completion.toComplₗᵢ (𝕜 := ℂ) (E := U ⊗[ℂ] V)).toLinearMap).toLinearMap, hGn⟩
      (LinearMap.range_eq_top.mp h), ?_⟩
    intro L R t
    change (join A B a b v).extendOfNorm (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap _ =
      A L (B R ((join A B a b v).extendOfNorm (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap _))
    rw [hG, hG, join_map A B hc]

include A in
/-- A nonzero space `H` that carries an identity-preserving homomorphism of the operators on `U`
forces a nonzero vector in `U`. -/
theorem exists_ne_zero_of_hom [Nontrivial H] : ∃ a : U, a ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_ne (0 : H)
  by_contra hall
  push_neg at hall
  apply hz
  have h1 : (1 : U →L[ℂ] U) = 0 :=
    ContinuousLinearMap.ext fun x => by rw [hall x, map_zero, map_zero]
  have h2 : A 1 z = A 0 z := by rw [h1]
  rwa [map_one, map_zero] at h2

/-- `F` carries `L ⊗ R` on the algebraic tensor product to `A L ∘ B R`. -/
def Intertwines (F : Completion (U ⊗[ℂ] V) ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ (L : U →L[ℂ] U) (R : V →L[ℂ] V) (t : U ⊗[ℂ] V),
    F ((TensorProduct.map (L : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t : U ⊗[ℂ] V) :
      Completion (U ⊗[ℂ] V)) = A L (B R (F (t : Completion (U ⊗[ℂ] V))))

/-- **Main theorem.** Let the bounded operators of two complete complex inner product spaces
`U` and `V` (of any dimension) act on a complete complex inner product space `H` through
identity-preserving and adjoint-preserving homomorphisms `A` and `B`. If `A` and `B` are
injective, every `A L` commutes with every `B R`, and no closed subspace other than zero and `H`
is carried into itself by all `A L ∘ B R`, then there is a linear isometric bijection `F` from
the completed tensor product of `U` and `V` onto `H` with `F ((L ⊗ R) t) = A L (B R (F t))` for
every algebraic tensor `t`. -/
theorem composite (hA : Function.Injective A) (hB : Function.Injective B)
    (hc : ∀ (L : U →L[ℂ] U) (R : V →L[ℂ] V) (z : H), A L (B R z) = B R (A L z))
    (hi : IrreduciblePair A B) :
    ∃ F : Completion (U ⊗[ℂ] V) ≃ₗᵢ[ℂ] H,
      ∀ (L : U →L[ℂ] U) (R : V →L[ℂ] V) (t : U ⊗[ℂ] V),
        F ((TensorProduct.map (L : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t : U ⊗[ℂ] V) :
          Completion (U ⊗[ℂ] V)) = A L (B R (F (t : Completion (U ⊗[ℂ] V)))) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have h1 : (1 : U →L[ℂ] U) = 0 :=
      hA (ContinuousLinearMap.ext fun z => Subsingleton.elim _ _)
    have hU : ∀ x : U, x = 0 := fun x => by
      have h2 : (1 : U →L[ℂ] U) x = (0 : U →L[ℂ] U) x := by rw [h1]
      exact h2
    have hT : ∀ t : U ⊗[ℂ] V, t = 0 := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y => rw [hU x, TensorProduct.zero_tmul]
      | add s t hs ht => rw [hs, ht, add_zero]
    have hC : ∀ c : Completion (U ⊗[ℂ] V), c = 0 := fun c =>
      Completion.induction_on c (isClosed_eq continuous_id continuous_const)
        (fun t => by rw [hT t]; rfl)
    exact ⟨LinearIsometryEquiv.ofSurjective
      ⟨0, fun c => by rw [hC c, map_zero, norm_zero, norm_zero]⟩
      (fun z => ⟨0, Subsingleton.elim _ _⟩), fun L R t => Subsingleton.elim _ _⟩
  · obtain ⟨a₀, ha₀⟩ := exists_ne_zero_of_hom A
    obtain ⟨b₀, hb₀⟩ := exists_ne_zero_of_hom B
    obtain ⟨v, hv, hav, hbv⟩ := exists_unit_fixed A B hA hB hc hi
      (norm_smul_inv_norm (𝕜 := ℂ) ha₀) (norm_smul_inv_norm (𝕜 := ℂ) hb₀)
    exact exists_equiv_of_fixed A B hc hi hv hav hbv

theorem apply_tmul (F : Completion (U ⊗[ℂ] V) ≃ₗᵢ[ℂ] H) (hF : Intertwines A B F)
    (L : U →L[ℂ] U) (R : V →L[ℂ] V) (x : U) (y : V) :
    A L (B R (F ((x ⊗ₜ[ℂ] y : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)))) =
      F ((L x ⊗ₜ[ℂ] R y : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)) := by
  rw [← hF, TensorProduct.map_tmul, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]

/-- **Converse.** If a nonzero `H` is, through a linear isometric bijection that carries
`L ⊗ R` to `A L ∘ B R`, the completed tensor product of `U` and `V`, then `A` and `B` are
injective, commute, and leave no closed subspace other than zero and `H` invariant. -/
theorem composite_converse [Nontrivial H] (F : Completion (U ⊗[ℂ] V) ≃ₗᵢ[ℂ] H)
    (hF : ∀ (L : U →L[ℂ] U) (R : V →L[ℂ] V) (t : U ⊗[ℂ] V),
      F ((TensorProduct.map (L : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t : U ⊗[ℂ] V) :
        Completion (U ⊗[ℂ] V)) = A L (B R (F (t : Completion (U ⊗[ℂ] V))))) :
    Function.Injective A ∧ Function.Injective B ∧
      (∀ (L : U →L[ℂ] U) (R : V →L[ℂ] V) (z : H), A L (B R z) = B R (A L z)) ∧
      IrreduciblePair A B := by
  obtain ⟨a, ha⟩ := exists_ne_zero_of_hom A
  obtain ⟨b, hb⟩ := exists_ne_zero_of_hom B
  have hL1 : ∀ (L : U →L[ℂ] U) (x : U) (y : V),
      A L (F ((x ⊗ₜ[ℂ] y : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V))) =
        F ((L x ⊗ₜ[ℂ] y : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)) := fun L x y => by
    have h := apply_tmul A B F hF L 1 x y
    rwa [map_one] at h
  have hR1 : ∀ (R : V →L[ℂ] V) (x : U) (y : V),
      B R (F ((x ⊗ₜ[ℂ] y : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V))) =
        F ((x ⊗ₜ[ℂ] R y : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)) := fun R x y => by
    have h := apply_tmul A B F hF 1 R x y
    rwa [map_one] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply injective_of_ket_ne_zero A (a := a)
    intro h0
    have h1 := hL1 (ket a a) a b
    rw [h0, ContinuousLinearMap.zero_apply, ket_apply] at h1
    have h2 : ‖F (((⟪a, a⟫_ℂ • a) ⊗ₜ[ℂ] b : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V))‖ = 0 := by
      rw [← h1, norm_zero]
    rw [F.norm_map, Completion.norm_coe, TensorProduct.norm_tmul, norm_smul, mul_eq_zero,
      mul_eq_zero, norm_eq_zero, norm_eq_zero, norm_eq_zero, inner_self_eq_zero] at h2
    rcases h2 with (h | h) | h
    · exact ha h
    · exact ha h
    · exact hb h
  · apply injective_of_ket_ne_zero B (a := b)
    intro h0
    have h1 := hR1 (ket b b) a b
    rw [h0, ContinuousLinearMap.zero_apply, ket_apply] at h1
    have h2 : ‖F ((a ⊗ₜ[ℂ] (⟪b, b⟫_ℂ • b) : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V))‖ = 0 := by
      rw [← h1, norm_zero]
    rw [F.norm_map, Completion.norm_coe, TensorProduct.norm_tmul, norm_smul, mul_eq_zero,
      mul_eq_zero, norm_eq_zero, norm_eq_zero, norm_eq_zero, inner_self_eq_zero] at h2
    rcases h2 with h | h | h
    · exact ha h
    · exact hb h
    · exact hb h
  · intro L R z
    have h : A L * B R = B R * A L := hom_ext F (fun x y => by
      rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, apply_tmul A B F hF,
        hL1, hR1])
    exact DFunLike.congr_fun h z
  · intro S hS hinv
    by_cases hbot : S = ⊥
    · exact Or.inl hbot
    right
    obtain ⟨z, hzS, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨a', b', hab⟩ : ∃ (a' : U) (b' : V),
        ⟪F ((a' ⊗ₜ[ℂ] b' : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)), z⟫_ℂ ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hz0
      have h0 : (innerSL ℂ z : H →L[ℂ] ℂ) = 0 := hom_ext F (fun x y => by
        rw [innerSL_apply_apply, ContinuousLinearMap.zero_apply, ← inner_conj_symm, hall x y,
          map_zero])
      have h1 := DFunLike.congr_fun h0 z
      rw [innerSL_apply_apply, ContinuousLinearMap.zero_apply] at h1
      exact inner_self_eq_zero.mp h1
    refine eq_top_of_tmul_mem F hS (fun x y => ?_)
    have h2 : A (ket a' x) * B (ket b' y) =
        (innerSL ℂ (F ((a' ⊗ₜ[ℂ] b' : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)))).smulRight
          (F ((x ⊗ₜ[ℂ] y : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V))) := hom_ext F (fun u w => by
      rw [ContinuousLinearMap.mul_apply, apply_tmul A B F hF, ket_apply, ket_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, F.inner_map_map,
        Completion.inner_coe, TensorProduct.inner_tmul, TensorProduct.smul_tmul_smul,
        Completion.coe_smul, map_smul])
    have h3 := S.smul_mem (⟪F ((a' ⊗ₜ[ℂ] b' : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)), z⟫_ℂ)⁻¹
      (hinv (ket a' x) (ket b' y) z hzS)
    rw [← ContinuousLinearMap.mul_apply, h2, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, smul_smul, inv_mul_cancel₀ hab, one_smul] at h3
    exact h3

/-- For a nonzero `H`: being the completed tensor product compatibly with `A` and `B` is
equivalent to the conditions of the main theorem. -/
theorem composite_iff [Nontrivial H] :
    (∃ F : Completion (U ⊗[ℂ] V) ≃ₗᵢ[ℂ] H, Intertwines A B F) ↔
      (Function.Injective A ∧ Function.Injective B ∧
        (∀ (L : U →L[ℂ] U) (R : V →L[ℂ] V) (z : H), A L (B R z) = B R (A L z)) ∧
        IrreduciblePair A B) :=
  ⟨fun ⟨F, hF⟩ => composite_converse A B F hF,
    fun ⟨hA, hB, hc, hi⟩ => composite A B hA hB hc hi⟩

end Composite

section TensorOperators

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- A linear family `Φ` of linear maps on a normed space that keeps the norm at every unitary
operator satisfies `‖Φ L t‖ ≤ 2 * ‖L‖ * ‖t‖` for every bounded operator `L`. -/
theorem bound_of_unitary {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]
    (Φ : (U →L[ℂ] U) →ₗ[ℂ] (T →ₗ[ℂ] T))
    (hΦ : ∀ (u : unitary (U →L[ℂ] U)) (t : T), ‖Φ (u : U →L[ℂ] U) t‖ = ‖t‖)
    (L : U →L[ℂ] U) (t : T) : ‖Φ L t‖ ≤ 2 * ‖L‖ * ‖t‖ := by
  obtain ⟨u, c, hL, hc⟩ := CStarAlgebra.exists_sum_four_unitary L
  calc ‖Φ L t‖ = ‖∑ i, c i • Φ (u i : U →L[ℂ] U) t‖ := by
        conv_lhs => rw [hL]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ ≤ ∑ i, ‖c i • Φ (u i : U →L[ℂ] U) t‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖L‖ / 2 * ‖t‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, hΦ]
        exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg t)
    _ = 2 * ‖L‖ * ‖t‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

omit [CompleteSpace V] in
theorem norm_map_left_le (L : U →L[ℂ] U) (t : U ⊗[ℂ] V) :
    ‖TensorProduct.map (L : U →ₗ[ℂ] U) (LinearMap.id : V →ₗ[ℂ] V) t‖ ≤ 2 * ‖L‖ * ‖t‖ :=
  bound_of_unitary ((LinearMap.rTensorHom V).comp (ContinuousLinearMap.coeLM ℂ))
    (fun u s => TensorProduct.norm_map (Unitary.linearIsometryEquiv u).toLinearIsometry
      (LinearIsometry.id : V →ₗᵢ[ℂ] V) s) L t

omit [CompleteSpace U] in
theorem norm_map_right_le (R : V →L[ℂ] V) (t : U ⊗[ℂ] V) :
    ‖TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t‖ ≤ 2 * ‖R‖ * ‖t‖ :=
  bound_of_unitary ((LinearMap.lTensorHom U).comp (ContinuousLinearMap.coeLM ℂ))
    (fun w s => TensorProduct.norm_map (LinearIsometry.id : U →ₗᵢ[ℂ] U)
      (Unitary.linearIsometryEquiv w).toLinearIsometry s) R t

/-- On the algebraic tensor product, `L ⊗ R` is bounded for the inner product norm. -/
theorem norm_map_le (L : U →L[ℂ] U) (R : V →L[ℂ] V) (t : U ⊗[ℂ] V) :
    ‖TensorProduct.map (L : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t‖ ≤ 2 * ‖L‖ * (2 * ‖R‖) * ‖t‖ := by
  have h : TensorProduct.map (L : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t =
      TensorProduct.map (L : U →ₗ[ℂ] U) (LinearMap.id : V →ₗ[ℂ] V)
        (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t) := by
    rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
  rw [h]
  calc ‖TensorProduct.map (L : U →ₗ[ℂ] U) (LinearMap.id : V →ₗ[ℂ] V)
        (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t)‖
      ≤ 2 * ‖L‖ * ‖TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t‖ :=
        norm_map_left_le L _
    _ ≤ 2 * ‖L‖ * (2 * ‖R‖ * ‖t‖) :=
        mul_le_mul_of_nonneg_left (norm_map_right_le R t) (by positivity)
    _ = 2 * ‖L‖ * (2 * ‖R‖) * ‖t‖ := by ring

/-- The bounded operator on the completed tensor product that extends `L ⊗ R`. -/
def tensorOp (L : U →L[ℂ] U) (R : V →L[ℂ] V) :
    Completion (U ⊗[ℂ] V) →L[ℂ] Completion (U ⊗[ℂ] V) :=
  ((Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap ∘ₗ
    TensorProduct.map (L : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V)).extendOfNorm
      (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap

theorem tensorOp_coe (L : U →L[ℂ] U) (R : V →L[ℂ] V) (t : U ⊗[ℂ] V) :
    tensorOp L R (t : Completion (U ⊗[ℂ] V)) =
      ((TensorProduct.map (L : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t : U ⊗[ℂ] V) :
        Completion (U ⊗[ℂ] V)) :=
  extend_coe _ (C := 2 * ‖L‖ * (2 * ‖R‖)) (fun s => by
    rw [LinearMap.comp_apply]
    exact (Completion.norm_coe _).le.trans (norm_map_le L R s)) t

theorem tensorOp_one : tensorOp (1 : U →L[ℂ] U) (1 : V →L[ℂ] V) = 1 :=
  ext_coe (fun t => by
    rw [tensorOp_coe, ContinuousLinearMap.one_apply]
    change ((TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) (LinearMap.id : V →ₗ[ℂ] V) t :
      U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)) = t
    rw [TensorProduct.map_id, LinearMap.id_apply])

theorem tensorOp_mul (L L' : U →L[ℂ] U) (R R' : V →L[ℂ] V) :
    tensorOp (L * L') (R * R') = tensorOp L R * tensorOp L' R' :=
  ext_coe (fun t => by
    rw [ContinuousLinearMap.mul_apply, tensorOp_coe, tensorOp_coe, tensorOp_coe,
      TensorProduct.map_map]
    rfl)

theorem tensorOp_add_left (L L' : U →L[ℂ] U) (R : V →L[ℂ] V) :
    tensorOp (L + L') R = tensorOp L R + tensorOp L' R :=
  ext_coe (fun t => by
    rw [ContinuousLinearMap.add_apply, tensorOp_coe, tensorOp_coe, tensorOp_coe,
      ← Completion.coe_add, ContinuousLinearMap.coe_add, TensorProduct.map_add_left,
      LinearMap.add_apply])

theorem tensorOp_smul_left (c : ℂ) (L : U →L[ℂ] U) (R : V →L[ℂ] V) :
    tensorOp (c • L) R = c • tensorOp L R :=
  ext_coe (fun t => by
    rw [ContinuousLinearMap.smul_apply, tensorOp_coe, tensorOp_coe, ← Completion.coe_smul,
      ContinuousLinearMap.coe_smul, TensorProduct.map_smul_left, LinearMap.smul_apply])

theorem tensorOp_add_right (L : U →L[ℂ] U) (R R' : V →L[ℂ] V) :
    tensorOp L (R + R') = tensorOp L R + tensorOp L R' :=
  ext_coe (fun t => by
    rw [ContinuousLinearMap.add_apply, tensorOp_coe, tensorOp_coe, tensorOp_coe,
      ← Completion.coe_add, ContinuousLinearMap.coe_add, TensorProduct.map_add_right,
      LinearMap.add_apply])

theorem tensorOp_smul_right (c : ℂ) (L : U →L[ℂ] U) (R : V →L[ℂ] V) :
    tensorOp L (c • R) = c • tensorOp L R :=
  ext_coe (fun t => by
    rw [ContinuousLinearMap.smul_apply, tensorOp_coe, tensorOp_coe, ← Completion.coe_smul,
      ContinuousLinearMap.coe_smul, TensorProduct.map_smul_right, LinearMap.smul_apply])

theorem tensorOp_zero_left (R : V →L[ℂ] V) : tensorOp (0 : U →L[ℂ] U) R = 0 :=
  ext_coe (fun t => by
    rw [tensorOp_coe, ContinuousLinearMap.zero_apply, ContinuousLinearMap.coe_zero,
      TensorProduct.map_zero_left, LinearMap.zero_apply, Completion.coe_zero])

theorem tensorOp_zero_right (L : U →L[ℂ] U) : tensorOp L (0 : V →L[ℂ] V) = 0 :=
  ext_coe (fun t => by
    rw [tensorOp_coe, ContinuousLinearMap.zero_apply, ContinuousLinearMap.coe_zero,
      TensorProduct.map_zero_right, LinearMap.zero_apply, Completion.coe_zero])

theorem inner_map_star (L : U →L[ℂ] U) (R : V →L[ℂ] V) (s t : U ⊗[ℂ] V) :
    ⟪TensorProduct.map ((star L : U →L[ℂ] U) : U →ₗ[ℂ] U) ((star R : V →L[ℂ] V) : V →ₗ[ℂ] V) s,
      t⟫_ℂ = ⟪s, TensorProduct.map (L : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t⟫_ℂ := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, inner_zero_left]
  | add s₁ s₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, inner_zero_right]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | tmul x' y' =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.inner_tmul,
        TensorProduct.inner_tmul, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

theorem tensorOp_star (L : U →L[ℂ] U) (R : V →L[ℂ] V) :
    star (tensorOp L R) = tensorOp (star L) (star R) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro c d
  refine Completion.induction_on₂ c d (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro s t
  rw [tensorOp_coe, tensorOp_coe, Completion.inner_coe, Completion.inner_coe, inner_map_star]

/-- The operators of the first part on the completed tensor product: `L ↦ L ⊗ 1`. -/
def leftRep :
    (U →L[ℂ] U) →⋆ₐ[ℂ] (Completion (U ⊗[ℂ] V) →L[ℂ] Completion (U ⊗[ℂ] V)) where
  toFun L := tensorOp L 1
  map_one' := tensorOp_one
  map_mul' L L' := by rw [← tensorOp_mul, mul_one]
  map_zero' := tensorOp_zero_left 1
  map_add' L L' := tensorOp_add_left L L' 1
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, tensorOp_smul_left,
      tensorOp_one]
  map_star' L := by rw [tensorOp_star, star_one]

/-- The operators of the second part on the completed tensor product: `R ↦ 1 ⊗ R`. -/
def rightRep :
    (V →L[ℂ] V) →⋆ₐ[ℂ] (Completion (U ⊗[ℂ] V) →L[ℂ] Completion (U ⊗[ℂ] V)) where
  toFun R := tensorOp 1 R
  map_one' := tensorOp_one
  map_mul' R R' := by rw [← tensorOp_mul, mul_one]
  map_zero' := tensorOp_zero_right 1
  map_add' R R' := tensorOp_add_right 1 R R'
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, tensorOp_smul_right,
      tensorOp_one]
  map_star' R := by rw [tensorOp_star, star_one]

theorem leftRep_rightRep_coe (L : U →L[ℂ] U) (R : V →L[ℂ] V) (t : U ⊗[ℂ] V) :
    leftRep L (rightRep R (t : Completion (U ⊗[ℂ] V))) =
      ((TensorProduct.map (L : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t : U ⊗[ℂ] V) :
        Completion (U ⊗[ℂ] V)) := by
  change tensorOp L 1 (tensorOp 1 R (t : Completion (U ⊗[ℂ] V))) = _
  rw [tensorOp_coe, tensorOp_coe, TensorProduct.map_map]
  rfl

/-- **Realization.** For any two nonzero complete complex inner product spaces, of any
dimension, the completed tensor product carries homomorphisms `L ↦ L ⊗ 1` and `R ↦ 1 ⊗ R` that
satisfy every hypothesis of the main theorem. -/
theorem realization [Nontrivial U] [Nontrivial V] :
    Function.Injective (leftRep (U := U) (V := V)) ∧
      Function.Injective (rightRep (U := U) (V := V)) ∧
      (∀ (L : U →L[ℂ] U) (R : V →L[ℂ] V) (c : Completion (U ⊗[ℂ] V)),
        leftRep L (rightRep R c) = rightRep R (leftRep L c)) ∧
      IrreduciblePair (leftRep (U := U) (V := V)) (rightRep (U := U) (V := V)) := by
  haveI := nontrivial_completion (U := U) (V := V)
  exact composite_converse leftRep rightRep (LinearIsometryEquiv.refl ℂ _)
    (fun L R t => (leftRep_rightRep_coe L R t).symm)

end TensorOperators

section ProductVectors

variable {U V H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `x ↦ x ⊗ₜ y` into the completed tensor product, as a continuous linear map. -/
def tmulLeft (y : V) : U →L[ℂ] Completion (U ⊗[ℂ] V) :=
  ((Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap ∘ₗ
    (TensorProduct.mk ℂ U V).flip y).mkContinuous ‖y‖ (fun x => by
      change ‖((x ⊗ₜ[ℂ] y : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V))‖ ≤ ‖y‖ * ‖x‖
      rw [Completion.norm_coe, TensorProduct.norm_tmul, mul_comm])

/-- `y ↦ x ⊗ₜ y` into the completed tensor product, as a continuous linear map. -/
def tmulRight (x : U) : V →L[ℂ] Completion (U ⊗[ℂ] V) :=
  ((Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap ∘ₗ
    TensorProduct.mk ℂ U V x).mkContinuous ‖x‖ (fun y => by
      change ‖((x ⊗ₜ[ℂ] y : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V))‖ ≤ ‖x‖ * ‖y‖
      rw [Completion.norm_coe, TensorProduct.norm_tmul])

omit [CompleteSpace H] in
/-- A closed subspace that contains the images of the vectors of a Hilbert basis under a
continuous linear map contains the whole image. -/
theorem mem_of_basis {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (g : E →L[ℂ] H) {S : Submodule ℂ H} (hS : IsClosed (S : Set H))
    (h : ∀ i, g (b i) ∈ S) (x : E) : g x ∈ S := by
  have hle : (Submodule.span ℂ (Set.range b)).topologicalClosure ≤ S.comap (g : E →ₗ[ℂ] H) :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)) (hS.preimage g.continuous)
  exact hle (by rw [b.dense_span]; exact Submodule.mem_top)

/-- A linear isometric bijection from the completed tensor product onto `H` carries the pairs
of vectors of two Hilbert bases to a Hilbert basis of `H` indexed by the pairs of indices. -/
theorem pairs_hilbertBasis {ι κ : Type*} (bU : HilbertBasis ι ℂ U) (bV : HilbertBasis κ ℂ V)
    (F : Completion (U ⊗[ℂ] V) ≃ₗᵢ[ℂ] H) :
    ∃ b : HilbertBasis (ι × κ) ℂ H, ∀ p : ι × κ,
      b p = F ((bU p.1 ⊗ₜ[ℂ] bV p.2 : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)) := by
  have hon : Orthonormal ℂ (fun p : ι × κ =>
      F ((bU p.1 ⊗ₜ[ℂ] bV p.2 : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V))) := by
    refine ⟨fun p => ?_, fun p q hpq => ?_⟩
    · change ‖F ((bU p.1 ⊗ₜ[ℂ] bV p.2 : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V))‖ = 1
      rw [F.norm_map, Completion.norm_coe, TensorProduct.norm_tmul, bU.orthonormal.1,
        bV.orthonormal.1, mul_one]
    · change ⟪F ((bU p.1 ⊗ₜ[ℂ] bV p.2 : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)),
        F ((bU q.1 ⊗ₜ[ℂ] bV q.2 : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V))⟫_ℂ = 0
      rw [F.inner_map_map, Completion.inner_coe, TensorProduct.inner_tmul]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
        rw [bV.orthonormal.2 h2, mul_zero]
      · rw [bU.orthonormal.2 h1, zero_mul]
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range fun p : ι × κ =>
      F ((bU p.1 ⊗ₜ[ℂ] bV p.2 : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)))).topologicalClosure := by
    rw [top_le_iff]
    refine eq_top_of_tmul_mem F (Submodule.isClosed_topologicalClosure _) (fun x y => ?_)
    have h1 : ∀ (i : ι) (j : κ),
        F ((bU i ⊗ₜ[ℂ] bV j : U ⊗[ℂ] V) : Completion (U ⊗[ℂ] V)) ∈
          (Submodule.span ℂ (Set.range fun p : ι × κ =>
            F ((bU p.1 ⊗ₜ[ℂ] bV p.2 : U ⊗[ℂ] V) :
              Completion (U ⊗[ℂ] V)))).topologicalClosure :=
      fun i j => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    exact mem_of_basis bV (F.toLinearIsometry.toContinuousLinearMap.comp (tmulRight x))
      (Submodule.isClosed_topologicalClosure _)
      (fun j => mem_of_basis bU
        (F.toLinearIsometry.toContinuousLinearMap.comp (tmulLeft (bV j)))
        (Submodule.isClosed_topologicalClosure _) (fun i => h1 i j) x) y
  exact ⟨HilbertBasis.mk hon hsp, fun p => by rw [HilbertBasis.coe_mk]⟩

/-- In a complete space the canonical map into the completion is onto. -/
theorem coe_surjective_of_complete {T : Type*} [NormedAddCommGroup T] [CompleteSpace T]
    (c : Completion T) : ∃ t : T, (t : Completion T) = c := by
  have hcl : IsClosed (Set.range ((↑) : T → Completion T)) :=
    (Completion.coe_isometry (α := T)).isClosedEmbedding.isClosed_range
  have hc : c ∈ closure (Set.range ((↑) : T → Completion T)) := Completion.denseRange_coe c
  rwa [hcl.closure_eq] at hc

end ProductVectors

section Consequences

variable {U V H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (A : (U →L[ℂ] U) →⋆ₐ[ℂ] (H →L[ℂ] H)) (B : (V →L[ℂ] V) →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- An equivalence that carries `L ⊗ R` to `A L ∘ B R` on the algebraic tensor product does so
on the whole completed tensor product, where `L ⊗ R` is the bounded operator
`leftRep L ∘ rightRep R`. -/
theorem intertwines_closure (F : Completion (U ⊗[ℂ] V) ≃ₗᵢ[ℂ] H) (hF : Intertwines A B F)
    (L : U →L[ℂ] U) (R : V →L[ℂ] V) (c : Completion (U ⊗[ℂ] V)) :
    F (leftRep L (rightRep R c)) = A L (B R (F c)) :=
  Completion.induction_on c
    (isClosed_eq
      (F.continuous.comp
        ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)))
      ((A L).continuous.comp ((B R).continuous.comp F.continuous)))
    (fun t => by rw [leftRep_rightRep_coe, hF])

/-- **Pairs of records.** Under the hypotheses of the main theorem, Hilbert bases `bU` of `U`
and `bV` of `V` give a Hilbert basis of `H` indexed by the pairs of their indices, and in it
`A L ∘ B R` has the matrix elements `⟪bU i, L (bU k)⟫ * ⟪bV j, R (bV l)⟫`. -/
theorem composite_basis (hA : Function.Injective A) (hB : Function.Injective B)
    (hc : ∀ (L : U →L[ℂ] U) (R : V →L[ℂ] V) (z : H), A L (B R z) = B R (A L z))
    (hi : IrreduciblePair A B) {ι κ : Type*} (bU : HilbertBasis ι ℂ U)
    (bV : HilbertBasis κ ℂ V) :
    ∃ b : HilbertBasis (ι × κ) ℂ H,
      ∀ (L : U →L[ℂ] U) (R : V →L[ℂ] V) (i k : ι) (j l : κ),
        ⟪b (i, j), A L (B R (b (k, l)))⟫_ℂ = ⟪bU i, L (bU k)⟫_ℂ * ⟪bV j, R (bV l)⟫_ℂ := by
  obtain ⟨F, hF⟩ := composite A B hA hB hc hi
  obtain ⟨b, hb⟩ := pairs_hilbertBasis bU bV F
  refine ⟨b, fun L R i k j l => ?_⟩
  rw [hb, hb, apply_tmul A B F hF, F.inner_map_map, Completion.inner_coe,
    TensorProduct.inner_tmul]

/-- A homomorphism that preserves the identity and adjoints sends unitary operators to unitary
operators. -/
theorem map_unitary (u : unitary (U →L[ℂ] U)) : A u ∈ unitary (H →L[ℂ] H) :=
  Unitary.mem_iff.mpr
    ⟨by rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem u.2, map_one],
      by rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem u.2, map_one]⟩

/-- Unitary operators of the two parts act together as one linear isometric bijection of `H`.
Neither commutation, nor irreducibility, nor injectivity is assumed. -/
theorem joint_unitary (u : unitary (U →L[ℂ] U)) (w : unitary (V →L[ℂ] V)) :
    ∃ W : H ≃ₗᵢ[ℂ] H, ∀ z : H, W z = A u (B w z) :=
  ⟨Unitary.linearIsometryEquiv ⟨A u * B w, mul_mem (map_unitary A u) (map_unitary B w)⟩,
    fun _ => rfl⟩

/-- With a finite-dimensional `U` and a nonzero `H`, injectivity of `A` is automatic. -/
theorem injective_of_finiteDimensional [FiniteDimensional ℂ U] [Nontrivial H] :
    Function.Injective A := by
  by_contra hinj
  obtain ⟨z, hz⟩ := exists_ne (0 : H)
  apply hz
  have hall : ∀ a : U, A (ket a a) = 0 := fun a => by
    by_contra h
    exact hinj (injective_of_ket_ne_zero A h)
  have hsum : ∑ i, ket (stdOrthonormalBasis ℂ U i) (stdOrthonormalBasis ℂ U i) =
      (1 : U →L[ℂ] U) := by
    ext x
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.one_apply]
    exact (stdOrthonormalBasis ℂ U).sum_repr' x
  have h1 : A 1 z = 0 := by
    rw [← hsum, map_sum, ContinuousLinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [hall, ContinuousLinearMap.zero_apply]
  rwa [map_one] at h1

/-- **Finite-dimensional parts.** If `U` and `V` are finite-dimensional and `H` is nonzero (no
dimension is assumed for `H`), commutation and irreducibility alone give a linear isometric
bijection from the algebraic tensor product of `U` and `V` onto `H` that carries `L ⊗ R` to
`A L ∘ B R`. -/
theorem composite_finiteDimensional [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    [Nontrivial H]
    (hc : ∀ (L : U →L[ℂ] U) (R : V →L[ℂ] V) (z : H), A L (B R z) = B R (A L z))
    (hi : IrreduciblePair A B) :
    ∃ F : U ⊗[ℂ] V ≃ₗᵢ[ℂ] H, ∀ (L : U →L[ℂ] U) (R : V →L[ℂ] V) (t : U ⊗[ℂ] V),
      F (TensorProduct.map (L : U →ₗ[ℂ] U) (R : V →ₗ[ℂ] V) t) = A L (B R (F t)) := by
  obtain ⟨F, hF⟩ := composite A B (injective_of_finiteDimensional A)
    (injective_of_finiteDimensional B) hc hi
  haveI : CompleteSpace (U ⊗[ℂ] V) := FiniteDimensional.complete ℂ (U ⊗[ℂ] V)
  exact ⟨(LinearIsometryEquiv.ofSurjective (Completion.toComplₗᵢ (𝕜 := ℂ) (E := U ⊗[ℂ] V))
    (fun c => coe_surjective_of_complete c)).trans F, fun L R t => hF L R t⟩

/-- With finite-dimensional parts, `H` is finite-dimensional and its dimension is the product
of the dimensions of the parts. -/
theorem dimension [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [Nontrivial H]
    (hc : ∀ (L : U →L[ℂ] U) (R : V →L[ℂ] V) (z : H), A L (B R z) = B R (A L z))
    (hi : IrreduciblePair A B) :
    FiniteDimensional ℂ H ∧ Module.finrank ℂ H = Module.finrank ℂ U * Module.finrank ℂ V := by
  obtain ⟨F, _⟩ := composite_finiteDimensional A B hc hi
  exact ⟨F.toLinearEquiv.finiteDimensional,
    by rw [← F.toLinearEquiv.finrank_eq, Module.finrank_tensorProduct]⟩

end Consequences

section Sharpness

/-- The two-dimensional complex space of the examples. -/
abbrev Plane : Type := EuclideanSpace ℂ (Fin 2)

/-- The zero-dimensional complex space of the examples. -/
abbrev Null : Type := EuclideanSpace ℂ (Fin 0)

/-- The space of square-summable complex sequences. -/
abbrev Seq : Type := lp (fun _ : ℕ => ℂ) 2

theorem plane_single_ne_zero (i : Fin 2) : (EuclideanSpace.single i (1 : ℂ) : Plane) ≠ 0 := by
  intro h
  have h1 : ‖(EuclideanSpace.single i (1 : ℂ) : Plane)‖ = 0 := by rw [h, norm_zero]
  rw [EuclideanSpace.norm_single, norm_one] at h1
  exact one_ne_zero h1

theorem plane_inner :
    ⟪(EuclideanSpace.single 0 (1 : ℂ) : Plane), EuclideanSpace.single 1 (1 : ℂ)⟫_ℂ = 0 := by
  simp [EuclideanSpace.inner_single_left]

theorem plane_nontrivial : Nontrivial Plane :=
  ⟨⟨EuclideanSpace.single 0 (1 : ℂ), 0, plane_single_ne_zero 0⟩⟩

theorem null_eq_zero (x : Null) : x = 0 := by
  rw [← norm_eq_zero, EuclideanSpace.norm_eq, Finset.univ_eq_empty, Finset.sum_empty,
    Real.sqrt_zero]

/-- The operators on a complete space, each acting as itself, taken twice, leave no closed
subspace other than zero and the whole space invariant. -/
theorem irreduciblePair_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] :
    IrreduciblePair (StarAlgHom.id ℂ (E →L[ℂ] E)) (StarAlgHom.id ℂ _) := by
  intro S _ hinv
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨z, hzS, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  rw [Submodule.eq_top_iff']
  intro w
  have h1 : ((⟪z, z⟫_ℂ)⁻¹ • ket z w) z ∈ S := hinv ((⟪z, z⟫_ℂ)⁻¹ • ket z w) 1 z hzS
  rwa [ContinuousLinearMap.smul_apply, ket_apply, smul_smul,
    inv_mul_cancel₀ (inner_self_ne_zero.mpr hz0), one_smul] at h1

/-- Two orthogonal nonzero vectors give two bounded operators that do not commute. -/
theorem ket_not_commute {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {e₁ e₂ : E}
    (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0) (h : ⟪e₁, e₂⟫_ℂ = 0) :
    ket e₁ e₂ (ket e₂ e₁ e₂) ≠ ket e₂ e₁ (ket e₁ e₂ e₂) := by
  simp only [ket_apply, h, zero_smul, inner_zero_right, inner_smul_right]
  exact smul_ne_zero (mul_ne_zero (inner_self_ne_zero.mpr h₂) (inner_self_ne_zero.mpr h₁)) h₂

/-- **Commutation cannot be dropped.** Let both parts be the plane, each operator acting on the
plane as itself. Both homomorphisms are injective and the pair is irreducible, they do not
commute, and the plane is not, compatibly with them, the completed tensor product of the plane
with itself. -/
theorem sharp_commutation :
    Function.Injective (StarAlgHom.id ℂ (Plane →L[ℂ] Plane)) ∧
      IrreduciblePair (StarAlgHom.id ℂ (Plane →L[ℂ] Plane))
        (StarAlgHom.id ℂ (Plane →L[ℂ] Plane)) ∧
      (¬ ∀ (L R : Plane →L[ℂ] Plane) (z : Plane),
        StarAlgHom.id ℂ (Plane →L[ℂ] Plane) L (StarAlgHom.id ℂ (Plane →L[ℂ] Plane) R z) =
          StarAlgHom.id ℂ (Plane →L[ℂ] Plane) R (StarAlgHom.id ℂ (Plane →L[ℂ] Plane) L z)) ∧
      ¬ ∃ F : Completion (Plane ⊗[ℂ] Plane) ≃ₗᵢ[ℂ] Plane,
        Intertwines (StarAlgHom.id ℂ (Plane →L[ℂ] Plane))
          (StarAlgHom.id ℂ (Plane →L[ℂ] Plane)) F := by
  have hnc : ¬ ∀ (L R : Plane →L[ℂ] Plane) (z : Plane),
      StarAlgHom.id ℂ (Plane →L[ℂ] Plane) L (StarAlgHom.id ℂ (Plane →L[ℂ] Plane) R z) =
        StarAlgHom.id ℂ (Plane →L[ℂ] Plane) R (StarAlgHom.id ℂ (Plane →L[ℂ] Plane) L z) :=
    fun hc => ket_not_commute (plane_single_ne_zero 0) (plane_single_ne_zero 1) plane_inner
      (hc (ket (EuclideanSpace.single 0 (1 : ℂ)) (EuclideanSpace.single 1 (1 : ℂ)))
        (ket (EuclideanSpace.single 1 (1 : ℂ)) (EuclideanSpace.single 0 (1 : ℂ)))
        (EuclideanSpace.single 1 (1 : ℂ)))
  haveI := plane_nontrivial
  exact ⟨fun L M h => h, irreduciblePair_id, hnc,
    fun ⟨F, hF⟩ => hnc (composite_converse _ _ F hF).2.2.1⟩

/-- The operators on the one-dimensional space `ℂ` are the scalars; they act on any complete
space `H` as scalar multiples of the identity. -/
def scalarRep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (ℂ →L[ℂ] ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun L := L 1 • (1 : H →L[ℂ] H)
  map_one' := by rw [ContinuousLinearMap.one_apply, one_smul]
  map_mul' L M := by
    have h : L (M 1) = L 1 * M 1 := by
      conv_lhs => rw [← mul_one (M 1), ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
    rw [ContinuousLinearMap.mul_apply, h, smul_mul_smul_comm, mul_one]
  map_zero' := by rw [ContinuousLinearMap.zero_apply, zero_smul]
  map_add' L M := by rw [ContinuousLinearMap.add_apply, add_smul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_eq_mul, mul_one]
  map_star' L := by
    have h := ContinuousLinearMap.adjoint_inner_left L (1 : ℂ) (1 : ℂ)
    simp only [RCLike.inner_apply, map_one, mul_one, one_mul] at h
    rw [ContinuousLinearMap.star_eq_adjoint, star_smul, star_one, ← h]
    simp

theorem scalarRep_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : ℂ →L[ℂ] ℂ) (z : H) : scalarRep H L z = L 1 • z := rfl

/-- **Irreducibility cannot be dropped.** Let both parts be the one-dimensional space `ℂ`,
acting on the plane by scalars. Both homomorphisms are injective and they commute, the pair is
not irreducible, and the plane is not, compatibly with them, the completed tensor product of
`ℂ` with `ℂ`. -/
theorem sharp_irreducible :
    Function.Injective (scalarRep Plane) ∧
      (∀ (L R : ℂ →L[ℂ] ℂ) (z : Plane),
        scalarRep Plane L (scalarRep Plane R z) = scalarRep Plane R (scalarRep Plane L z)) ∧
      ¬ IrreduciblePair (scalarRep Plane) (scalarRep Plane) ∧
      ¬ ∃ F : Completion (ℂ ⊗[ℂ] ℂ) ≃ₗᵢ[ℂ] Plane,
        Intertwines (scalarRep Plane) (scalarRep Plane) F := by
  have hinj : Function.Injective (scalarRep Plane) := by
    apply injective_of_ket_ne_zero (scalarRep Plane) (a := (1 : ℂ))
    intro h0
    have h1 := DFunLike.congr_fun h0 (EuclideanSpace.single 0 (1 : ℂ) : Plane)
    rw [scalarRep_apply, ket_apply, ContinuousLinearMap.zero_apply] at h1
    simp only [RCLike.inner_apply, map_one, mul_one, smul_eq_mul, one_smul] at h1
    exact plane_single_ne_zero 0 h1
  have hred : ¬ IrreduciblePair (scalarRep Plane) (scalarRep Plane) := by
    intro hi
    rcases hi (Submodule.span ℂ {(EuclideanSpace.single 0 (1 : ℂ) : Plane)})
        (Submodule.closed_of_finiteDimensional _)
        (fun L R z hz => by
          rw [scalarRep_apply, scalarRep_apply]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hz)) with h | h
    · have hmem : (EuclideanSpace.single 0 (1 : ℂ) : Plane) ∈
          Submodule.span ℂ {(EuclideanSpace.single 0 (1 : ℂ) : Plane)} :=
        Submodule.mem_span_singleton_self _
      rw [h, Submodule.mem_bot] at hmem
      exact plane_single_ne_zero 0 hmem
    · have hmem : (EuclideanSpace.single 1 (1 : ℂ) : Plane) ∈
          Submodule.span ℂ {(EuclideanSpace.single 0 (1 : ℂ) : Plane)} := by
        rw [h]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have h1 : ⟪(EuclideanSpace.single 1 (1 : ℂ) : Plane), c • EuclideanSpace.single 0 (1 : ℂ)⟫_ℂ =
          ⟪(EuclideanSpace.single 1 (1 : ℂ) : Plane), EuclideanSpace.single 1 (1 : ℂ)⟫_ℂ := by
        rw [hc]
      rw [inner_smul_right, ← inner_conj_symm, plane_inner, map_zero, mul_zero] at h1
      exact inner_self_ne_zero.mpr (plane_single_ne_zero 1) h1.symm
  haveI := plane_nontrivial
  exact ⟨hinj, fun L R z => by
      rw [scalarRep_apply, scalarRep_apply, scalarRep_apply, scalarRep_apply, smul_comm],
    hred, fun ⟨F, hF⟩ => hred (composite_converse _ _ F hF).2.2.2⟩

/-- **Injectivity cannot be dropped.** Let both parts be the one-dimensional space `ℂ`, acting
on the zero space. The two homomorphisms commute and the pair is irreducible, the homomorphism
is not injective, and there is no linear isometric bijection from the completed tensor product
of `ℂ` with `ℂ` onto the zero space. -/
theorem sharp_injective :
    (∀ (L R : ℂ →L[ℂ] ℂ) (z : Null),
        scalarRep Null L (scalarRep Null R z) = scalarRep Null R (scalarRep Null L z)) ∧
      IrreduciblePair (scalarRep Null) (scalarRep Null) ∧
      ¬ Function.Injective (scalarRep Null) ∧
      ¬ Nonempty (Completion (ℂ ⊗[ℂ] ℂ) ≃ₗᵢ[ℂ] Null) := by
  refine ⟨fun L R z => by rw [null_eq_zero (scalarRep Null L (scalarRep Null R z)),
      null_eq_zero (scalarRep Null R (scalarRep Null L z))],
    fun S _ _ => Or.inl ((Submodule.eq_bot_iff S).2 fun x _ => null_eq_zero x), ?_, ?_⟩
  · intro hinj
    have h1 : scalarRep Null 1 = scalarRep Null 0 :=
      ContinuousLinearMap.ext fun z => by
        rw [null_eq_zero (scalarRep Null 1 z), null_eq_zero (scalarRep Null 0 z)]
    have h2 := DFunLike.congr_fun (hinj h1) (1 : ℂ)
    rw [ContinuousLinearMap.one_apply, ContinuousLinearMap.zero_apply] at h2
    exact one_ne_zero h2
  · rintro ⟨F⟩
    have h1 : ‖F (((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) : ℂ ⊗[ℂ] ℂ) : Completion (ℂ ⊗[ℂ] ℂ))‖ = 0 := by
      rw [null_eq_zero (F _), norm_zero]
    rw [F.norm_map, Completion.norm_coe, TensorProduct.norm_tmul, norm_one, mul_one] at h1
    exact one_ne_zero h1

/-- **An infinite-dimensional witness.** The space of square-summable complex sequences is not
finite-dimensional, and its completed tensor product with itself carries two homomorphisms that
satisfy every hypothesis of the main theorem. -/
theorem witness_infinite :
    ¬ FiniteDimensional ℂ Seq ∧
      Function.Injective (leftRep (U := Seq) (V := Seq)) ∧
      Function.Injective (rightRep (U := Seq) (V := Seq)) ∧
      (∀ (L R : Seq →L[ℂ] Seq) (c : Completion (Seq ⊗[ℂ] Seq)),
        leftRep L (rightRep R c) = rightRep R (leftRep L c)) ∧
      IrreduciblePair (leftRep (U := Seq) (V := Seq)) (rightRep (U := Seq) (V := Seq)) := by
  have hb := (default : HilbertBasis ℕ ℂ Seq).orthonormal
  haveI : Nontrivial Seq := ⟨⟨_, _, hb.ne_zero 0⟩⟩
  refine ⟨fun hfd => ?_, realization⟩
  haveI : Finite ℕ := hb.linearIndependent.finite
  exact not_finite ℕ

/-- **A numerical check.** The completed tensor product of the plane with itself has dimension
four. -/
theorem witness_plane : Module.finrank ℂ (Completion (Plane ⊗[ℂ] Plane)) = 4 := by
  haveI := plane_nontrivial
  haveI := nontrivial_completion (U := Plane) (V := Plane)
  have hr := realization (U := Plane) (V := Plane)
  have hd := (dimension leftRep rightRep hr.2.2.1 hr.2.2.2).2
  rw [hd, finrank_euclideanSpace_fin]

end Sharpness

end

end W56_Q0005

import Mathlib

noncomputable section

namespace PoleGeometry

open Module Submodule Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
abbrev Motion (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E ≃ₗᵢ[ℝ] E

def parity : Motion E →* ℝ where
  toFun f := LinearMap.det f.toLinearEquiv.toLinearMap
  map_one' := LinearMap.det_id
  map_mul' f g := LinearMap.det_comp f.toLinearEquiv.toLinearMap g.toLinearEquiv.toLinearMap

def axis (g : Motion E) : Submodule ℝ E :=
  LinearMap.ker (ContinuousLinearMap.id ℝ E - g.toContinuousLinearEquiv.toContinuousLinearMap)

omit [FiniteDimensional ℝ E] in
theorem mem_axis {g : Motion E} {x : E} : x ∈ axis g ↔ g x = x := by
  change x - g x = 0 ↔ _
  rw [sub_eq_zero,eq_comm]

theorem reflection_count (l : List E) :
    ∃ (k : ℕ) (W : Submodule ℝ E), k ≤ l.length ∧ finrank ℝ E ≤ finrank ℝ W + k ∧
      W ≤ axis (l.map (fun v => (ℝ ∙ v)ᗮ.reflection)).prod ∧
      parity (l.map (fun v => (ℝ ∙ v)ᗮ.reflection)).prod = (-1)^k := by
  induction l with
  | nil => exact ⟨0,⊤,by simp,by simp,fun _ _ => mem_axis.mpr rfl,by simp⟩
  | cons v l ih =>
    obtain ⟨k,W,hk,hw,ha,hp⟩ := ih
    rw [List.map_cons, List.prod_cons, List.length_cons]
    by_cases hv : v = 0
    · have ht : (ℝ ∙ v)ᗮ.reflection = 1 := by
        ext x
        exact reflection_mem_subspace_eq_self (by simp [hv] : x ∈ (ℝ ∙ v)ᗮ)
      rw [ht,one_mul]
      exact ⟨k,W,by omega,hw,ha,hp⟩
    refine ⟨k+1,W ⊓ (ℝ ∙ v)ᗮ,by omega,?_,?_,?_⟩
    · have h1 := finrank_add_finrank_orthogonal (ℝ ∙ v)
      rw [finrank_span_singleton hv] at h1
      have h2 := finrank_sup_add_finrank_inf_eq W (ℝ ∙ v)ᗮ
      have h3 := (W ⊔ (ℝ ∙ v)ᗮ).finrank_le
      omega
    · intro x hx
      apply mem_axis.mpr
      change (ℝ ∙ v)ᗮ.reflection ((l.map (fun w => (ℝ ∙ w)ᗮ.reflection)).prod x) = x
      rw [mem_axis.mp (ha hx.1)]
      exact reflection_mem_subspace_eq_self hx.2
    · have hh : parity (ℝ ∙ v)ᗮ.reflection = -1 := by
        change LinearMap.det _ = -1
        rw [Submodule.det_reflection, orthogonal_orthogonal, finrank_span_singleton hv, pow_one]
      rw [map_mul,hp,hh,pow_succ,mul_comm]

theorem fixed_rank (h3 : finrank ℝ E = 3) (g : Motion E) (hd : parity g = 1)
    (hne : g ≠ 1) : finrank ℝ (axis g) = 1 := by
  obtain ⟨l,hl,hg⟩ := g.reflections_generate_dim_aux (le_refl (finrank ℝ (axis g)ᗮ))
  obtain ⟨k,W,hk,hw,ha,hp⟩ := reflection_count l
  rw [← hg] at ha hp
  have hw' := Submodule.finrank_mono ha
  have hf := finrank_add_finrank_orthogonal (axis g)
  have he : finrank ℝ (axis g) < 3 := by
    rw [← h3]
    by_contra! hle
    have h := Submodule.eq_top_of_finrank_eq (S := axis g) (le_antisymm (axis g).finrank_le hle)
    apply hne
    ext x
    exact mem_axis.mp (show x ∈ axis g by rw [h]; trivial)
  rw [hd] at hp
  have hk' : 1 ≤ k := by omega
  have hk'' : k ≤ 3 := by omega
  interval_cases k <;> norm_num at hp
  omega

theorem fixed_pair (h3 : finrank ℝ E = 3) (g : Motion E) (hd : parity g = 1)
    (hne : g ≠ 1) :
    ∃ v : E, ‖v‖ = 1 ∧ g v = v ∧ ∀ x, ‖x‖ = 1 → g x = x → x = v ∨ x = -v := by
  have h := fixed_rank h3 g hd hne
  obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show axis g ≠ ⊥ by intro hz; rw [hz] at h; simp at h)
  let v := ‖y‖⁻¹ • y
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hy0]
  have hv0 : v ≠ 0 := by intro hz; simp [hz] at hv
  have ha : v ∈ axis g := (axis g).smul_mem _ hy
  have he : ℝ ∙ v = axis g := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha)) ((finrank_span_singleton hv0).trans h.symm)
  refine ⟨v,hv,mem_axis.mp ha,fun x hx hfx => ?_⟩
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp (he.symm ▸ mem_axis.mpr hfx : x ∈ ℝ ∙ v)
  rw [norm_smul, hv, mul_one, Real.norm_eq_abs] at hx
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hx with rfl | rfl <;> simp

variable (G : Subgroup (Motion E))

def Pole := {x : E // ‖x‖ = 1 ∧ ∃ g : G, g ≠ 1 ∧ g.val x = x}

instance poleAction : MulAction G (Pole G) where
  smul g x := ⟨g.val x.val, (g.val.norm_map _).trans x.property.1, by
    obtain ⟨h,hh,hx⟩ := x.property.2
    refine ⟨g*h*g⁻¹, ?_, ?_⟩
    · intro he
      exact hh (mul_left_cancel (a := g) (by
        rw [mul_one, ← mul_inv_eq_one]
        exact he))
    · change g.val (h.val (g.val.symm (g.val x.val))) = _
      rw [LinearIsometryEquiv.symm_apply_apply, hx]⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

omit [FiniteDimensional ℝ E] in
theorem pole_stab [Finite G] (x : Pole G) : 2 ≤ Nat.card (MulAction.stabilizer G x) := by
  obtain ⟨g,hg,hx⟩ := x.property.2
  have hp : 0 < Nat.card (MulAction.stabilizer G x) := Nat.card_pos
  by_contra! ht
  have hs := (Nat.card_eq_one_iff_unique.mp (show Nat.card (MulAction.stabilizer G x) = 1 by omega)).1
  have he := hs.elim (⟨g,Subtype.ext hx⟩ : MulAction.stabilizer G x) 1
  exact hg (congrArg Subtype.val he)

theorem pole_finite [Finite G] (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1) :
    Finite (Pole G) := by
  classical
  let I := {g : G // g ≠ 1}
  choose v hv _ hf using fun g : I =>
    fixed_pair h3 g.val.val (hd g.val) (fun e => g.property (Subtype.ext e))
  apply Set.Finite.to_subtype
  refine (Set.finite_iUnion (fun i : I => (Set.finite_singleton (-v i)).insert (v i))).subset ?_
  rintro x ⟨hx,g,hg,h⟩
  exact Set.mem_iUnion.mpr ⟨⟨g,hg⟩,hf ⟨g,hg⟩ x hx h⟩

theorem pole_fixed (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (g : G) (hg : g ≠ 1) : Nat.card (MulAction.fixedBy (Pole G) g) = 2 := by
  obtain ⟨v,hv,h,hf⟩ := fixed_pair h3 g.val (hd g) (fun e => hg (Subtype.ext e))
  have hneg : g.val (-v) = -v := by rw [map_neg,h]
  let a : Pole G := ⟨v,hv,g,hg,h⟩
  let b : Pole G := ⟨-v,by rw [norm_neg,hv],g,hg,hneg⟩
  refine Nat.card_eq_two_iff.mpr ⟨⟨a,Subtype.ext h⟩,⟨b,Subtype.ext hneg⟩,?_,?_⟩
  · intro e
    have he : v = -v := congrArg (fun u : MulAction.fixedBy (Pole G) g => u.val.val) e
    have hh : (2 : ℝ) • v = 0 := by rw [two_smul, ← sub_neg_eq_add, ← he, sub_self]
    have hz := (smul_eq_zero.mp hh).resolve_left (by norm_num)
    simp [hz] at hv
  · apply Set.eq_univ_of_forall
    intro u
    have he : g.val u.val.val = u.val.val := congrArg (fun p : Pole G => p.val) u.property
    exact (hf _ u.val.property.1 he).imp (fun q => Subtype.ext (Subtype.ext q))
      (fun q => Subtype.ext (Subtype.ext q))

section Signature

variable (H X : Type*) [Group H] [MulAction H X]

abbrev Orbits := MulAction.orbitRel.Quotient H X
def size (i : Orbits H X) := Nat.card (MulAction.orbit H (Quotient.out i))
def ord (i : Orbits H X) := Nat.card (MulAction.stabilizer H (Quotient.out i))

theorem product (i : Orbits H X) : size H X i * ord H X i = Nat.card H := by
  simpa only [Nat.card_prod, size, ord] using
    Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup H (Quotient.out i))

variable [Finite H] [Finite X]

theorem orbit_equation [Fintype (Orbits H X)]
    (hfix : ∀ g : H, g ≠ 1 → Nat.card (MulAction.fixedBy X g) = 2) :
    (∑ i, size H X i) + 2 * (Nat.card H - 1) = Fintype.card (Orbits H X) * Nat.card H := by
  classical
  letI := Fintype.ofFinite H
  have h₁ : (∑ i, size H X i) = Nat.card X := by
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits H X), Nat.card_sigma]
    rfl
  have h₂ := Nat.card_congr (MulAction.sigmaFixedByEquivOrbitsProdGroup H X)
  rw [Nat.card_sigma, Nat.card_prod] at h₂
  have h₃ : MulAction.fixedBy X (1 : H) = Set.univ :=
    Set.eq_univ_of_forall fun x => one_smul H x
  rw [← Finset.sum_erase_add _ _ (mem_univ (1 : H)), h₃,Nat.card_univ] at h₂
  have h₄ : (∑ g ∈ univ.erase (1 : H), Nat.card (MulAction.fixedBy X g)) =
      2 * (Nat.card H - 1) := by
    rw [Finset.sum_congr rfl (fun g h => hfix g (mem_erase.mp h).1)]
    simp [card_erase_of_mem, Nat.card_eq_fintype_card, mul_comm]
  rw [h₄,add_comm] at h₂
  rw [h₁, h₂,Nat.card_eq_fintype_card (α := Orbits H X)]

omit [Finite H] [Finite X] in
theorem sorted {k : ℕ} [Fintype (Orbits H X)] (hk : Fintype.card (Orbits H X) = k) :
    ∃ e : Fin k ≃ Orbits H X, Monotone (ord H X ∘ e) := by
  let e := (Fintype.equivFinOfCardEq hk).symm
  exact ⟨(Tuple.sort (ord H X ∘ e)).trans e,Tuple.monotone_sort (ord H X ∘ e)⟩

theorem sizes [Fintype (Orbits H X)] (n : 2 ≤ Nat.card H)
    (hfix : ∀ g : H, g ≠ 1 → Nat.card (MulAction.fixedBy X g) = 2)
    (hmin : ∀ x : X, 2 ≤ Nat.card (MulAction.stabilizer H x)) :
    Fintype.card (Orbits H X) = 2 ∨ Fintype.card (Orbits H X) = 3 := by
  have h := orbit_equation H X hfix
  have hu : 2 * (∑ i, size H X i) ≤ Fintype.card (Orbits H X) * Nat.card H := by
    rw [Finset.mul_sum, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (hmin (Quotient.out i))).trans_eq (product H X i)
  have hl : Fintype.card (Orbits H X) ≤ ∑ i, size H X i := by
    simpa using (Finset.sum_le_sum (s := univ) (f := fun _ => 1) (g := size H X)
      (fun i _ => by
        have hi := product H X i
        by_contra! h0
        rw [show size H X i = 0 by omega, zero_mul] at hi
        omega))
  by_cases hle : Fintype.card (Orbits H X) ≤ 1
  · have := Nat.mul_le_mul_right (Nat.card H - 1) hle
    nlinarith [Nat.sub_add_cancel (show 1 ≤ Nat.card H by omega)]
  by_cases hge : 4 ≤ Fintype.card (Orbits H X)
  · have := Nat.mul_le_mul_right (Nat.card H) hge
    omega
  omega

end Signature

def Triple (n a b c : ℕ) : Prop :=
  a = 2 ∧ ((b = 2 ∧ 2 ≤ c ∧ n = 2*c) ∨
    (b = 3 ∧ ((c = 3 ∧ n = 12) ∨ (c = 4 ∧ n = 24) ∨ (c = 5 ∧ n = 60))))

theorem triple_arithmetic {n x y z a b c : ℕ}
    (hx : x*a = n) (hy : y*b = n) (hz : z*c = n)
    (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (he : x + y + z = n + 2) :
    Triple n a b c := by
  have ha' : a = 2 := by
    by_contra h
    have h₁ := Nat.mul_le_mul_left x (show 3 ≤ a by omega)
    have h₂ := Nat.mul_le_mul_left y (show 3 ≤ b by omega)
    have h₃ := Nat.mul_le_mul_left z (show 3 ≤ c by omega)
    omega
  subst a
  refine ⟨rfl, ?_⟩
  have hb : b ≤ 3 := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left y (show 4 ≤ b by omega)
    have h₂ := Nat.mul_le_mul_left z (show 4 ≤ c by omega)
    omega
  rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl
  · left
    exact ⟨rfl,hbc,by rw [show z = 2 by omega] at hz; exact hz.symm⟩
  · right
    refine ⟨rfl, ?_⟩
    have hc : c ≤ 5 := by
      by_contra! h
      have := Nat.mul_le_mul_left z (show 6 ≤ c by omega)
      omega
    interval_cases c <;> omega

def Signature (H X : Type*) [Group H] [MulAction H X] : Prop :=
  (∃ e : Fin 2 ≃ Orbits H X, ∀ i, ord H X (e i) = Nat.card H) ∨
    (∃ e : Fin 3 ≃ Orbits H X,
      Triple (Nat.card H) (ord H X (e 0)) (ord H X (e 1)) (ord H X (e 2)))

theorem signatures (H X : Type*) [Group H] [MulAction H X] [Finite H] [Finite X]
    (hn : 2 ≤ Nat.card H) (hfix : ∀ g : H, g ≠ 1 → Nat.card (MulAction.fixedBy X g) = 2)
    (hmin : ∀ x : X, 2 ≤ Nat.card (MulAction.stabilizer H x)) :
    Signature H X := by
  classical
  letI := Fintype.ofFinite (Orbits H X)
  have he := orbit_equation H X hfix
  rcases sizes H X hn hfix hmin with hk | hk
  · left
    obtain ⟨e,_⟩ := sorted H X hk
    rw [hk, ← Equiv.sum_comp e, Fin.sum_univ_two] at he
    have hp (i : Fin 2) : 0 < size H X (e i) := by
      have h := product H X (e i)
      by_contra! hz
      rw [show size H X (e i) = 0 by omega, zero_mul] at h
      omega
    have h₀ := hp 0
    have h₁ := hp 1
    refine ⟨e,fun i => ?_⟩
    have h := product H X (e i)
    rw [show size H X (e i) = 1 by fin_cases i <;> simp <;> omega,one_mul] at h
    exact h
  · right
    obtain ⟨e,h⟩ := sorted H X hk
    rw [hk, ← Equiv.sum_comp e, Fin.sum_univ_three] at he
    exact ⟨e,triple_arithmetic (product H X (e 0)) (product H X (e 1)) (product H X (e 2))
      (hmin _) (h (show (0 : Fin 3) ≤ 1 by decide)) (h (show (1 : Fin 3) ≤ 2 by decide))
      (by omega)⟩

theorem pole_signatures [Finite G] (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (hn : 2 ≤ Nat.card G) : Signature G (Pole G) := by
  letI := pole_finite G h3 hd
  exact signatures G (Pole G) hn (pole_fixed G h3 hd) (pole_stab G)

section Cyclicity
open ComplexConjugate

private theorem anti_fixed (a : Circle) :
    ∃ z : ℂ, z ≠ 0 ∧ (a : ℂ) * conj z = z := by
  by_cases ha : (a : ℂ) = -1
  · exact ⟨Complex.I, Complex.I_ne_zero, by rw [ha, Complex.conj_I, neg_mul_neg, one_mul]⟩
  refine ⟨(a : ℂ) + 1, by simpa only [ne_eq, add_eq_zero_iff_eq_neg] using ha, ?_⟩
  rw [map_add, map_one, mul_add, Complex.mul_conj, Circle.normSq_coe]
  simp [add_comm]

omit [FiniteDimensional ℝ E] in
private theorem onPlane {v : E} (f : Motion E) (hf : f v = v) :
    ∃ u : Motion (ℝ ∙ v)ᗮ, ∀ w : (ℝ ∙ v)ᗮ, (u w : E) = f w := by
  have h (g : Motion E) (hg : g v = v) (w : E) (hw : w ∈ (ℝ ∙ v)ᗮ) :
      g w ∈ (ℝ ∙ v)ᗮ := by
    rw [mem_orthogonal_singleton_iff_inner_left] at hw ⊢
    rw [← hg, g.inner_map_map, hw]
  have hb : f.symm v = v := by
    apply f.injective
    rw [f.apply_symm_apply, hf]
  have he : (ℝ ∙ v)ᗮ.map f.toLinearEquiv.toLinearMap = (ℝ ∙ v)ᗮ := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact h f hf y hy
    · intro hw
      exact ⟨f.symm w, h _ hb w hw, f.apply_symm_apply w⟩
  exact ⟨(f.submoduleMap (ℝ ∙ v)ᗮ).trans (LinearIsometryEquiv.ofEq _ _ he), fun _ => rfl⟩

omit [FiniteDimensional ℝ E] in
private theorem axis_free {v : E} (hv : v ≠ 0) (f : Motion E) (hf : f v = v)
    (hr : f ≠ 1 → finrank ℝ (axis f) = 1)
    {w : (ℝ ∙ v)ᗮ} (hw : w ≠ 0) (he : f w = (w : E)) : f = 1 := by
  by_contra hn
  have hm : (w : E) ∈ ℝ ∙ v := by
    let p : axis f := ⟨v, mem_axis.mpr hf⟩
    have hp : p ≠ 0 := fun h => hv (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' p hp).mp (hr hn)
      ⟨w, mem_axis.mpr he⟩
    exact mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  exact hw (Subtype.ext (disjoint_def.mp (ℝ ∙ v).orthogonal_disjoint _ hm w.property))

omit [FiniteDimensional ℝ E] in
theorem plane_character (G : Subgroup (Motion E)) (v : E) (hv : v ≠ 0)
    (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (hfix : ∀ g : G, g.val v = v)
    (hr : ∀ g : G, g ≠ 1 → finrank ℝ (axis g.val) = 1) :
    ∃ χ : G →* ℂ, Function.Injective χ ∧ (∀ g, ‖χ g‖ = 1) ∧
      ∀ (g : G) (z : ℂ), g.val (e z) = (e (χ g * z) : E) := by
  have hf : ∀ g : G, ∀ z : ℂ, z ≠ 0 → g.val (e z) = (e z : E) → g = 1 := by
    intro g z hz he
    exact Subtype.ext (axis_free hv _ (hfix g) (fun hn => hr g (fun h => hn (congrArg Subtype.val h)))
      (w := e z) (by simpa using hz) he)
  have hex : ∀ g : G, ∃ a : Circle, ∀ z : ℂ, g.val (e z) = (e ((a : ℂ) * z) : E) := by
    intro g
    by_cases hg : g = 1
    · exact ⟨1, fun z => by simp [hg]⟩
    obtain ⟨u, hu⟩ := onPlane g.val (hfix g)
    obtain ⟨a, ha | ha⟩ := linear_isometry_complex ((e.trans u).trans e.symm)
    · refine ⟨a, fun z => ?_⟩
      have ht : e.symm (u (e z)) = (a : ℂ) * z := LinearIsometryEquiv.congr_fun ha z
      rw [← hu, ← ht, e.apply_symm_apply]
    · obtain ⟨z, hz, he⟩ := anti_fixed a
      have ht : e.symm (u (e z)) = (a : ℂ) * conj z := LinearIsometryEquiv.congr_fun ha z
      rw [he] at ht
      have hh := congrArg e ht
      rw [e.apply_symm_apply] at hh
      exact (hg (hf g z hz (by rw [← hu, hh]))).elim
  choose a ha using hex
  have hid : (a 1 : ℂ) = 1 := by
    have h := ha 1 1
    rw [mul_one] at h
    exact (e.injective (Subtype.ext h)).symm
  let χ : G →* ℂ :=
    { toFun := fun g => a g
      map_one' := hid
      map_mul' := by
        intro g k
        have he := ha (g * k) 1
        change g.val (k.val (e 1)) = _ at he
        rw [ha k, ha g, mul_one, mul_one] at he
        exact (e.injective (Subtype.ext he)).symm }
  refine ⟨χ, ?_, fun g => Circle.norm_coe (a g), ha⟩
  intro g k he
  have ht : χ (k⁻¹ * g) = 1 := by rw [map_mul, he, ← map_mul, inv_mul_cancel, map_one]
  have hu : k⁻¹ * g = 1 := hf _ 1 one_ne_zero (by
    rw [ha, show (a (k⁻¹ * g) : ℂ) = 1 from ht, one_mul])
  exact inv_mul_eq_one.mp hu |>.symm

omit [FiniteDimensional ℝ E] in
theorem isCyclic_axis (G : Subgroup (Motion E)) [Finite G] (h3 : finrank ℝ E = 3)
    (v : E) (hv : v ≠ 0) (hfix : ∀ g : G, g.val v = v)
    (hr : ∀ g : G, g ≠ 1 → finrank ℝ (axis g.val) = 1) : IsCyclic G := by
  letI : Fact (finrank ℝ E = 2 + 1) := ⟨h3⟩
  let e := Complex.orthonormalBasisOneI.repr.trans
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 hv).repr.symm
  obtain ⟨χ, hi, _⟩ := plane_character G v hv e hfix hr
  exact isCyclic_of_subgroup_isDomain χ hi

theorem trace_plane (v : E) (hv : v ≠ 0) (e : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    (g : Motion E) (hfix : g v = v) (a : ℂ) (hn : ‖a‖ = 1)
    (he : ∀ z : ℂ, g (e z) = (e (a * z) : E)) :
    LinearMap.trace ℝ E g.toLinearEquiv.toLinearMap = 1 + 2 * a.re := by
  let S : Submodule ℝ E := ℝ ∙ v
  let q : (S × ℂ) ≃ₗ[ℝ] E :=
    ((LinearEquiv.refl ℝ S).prodCongr e.toLinearEquiv).trans
      (S.prodEquivOfIsCompl _ S.isCompl_orthogonal_of_hasOrthogonalProjection)
  let u : Circle := ⟨a, show a ∈ Metric.sphere (0 : ℂ) 1 by simpa using hn⟩
  let r : ℂ →ₗ[ℝ] ℂ := (rotation u).toLinearEquiv.toLinearMap
  have hg : g.toLinearEquiv.toLinearMap = q.conj (LinearMap.prodMap LinearMap.id r) := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨p, z⟩, rfl⟩ := q.surjective x
    change g ((p : E) + (e z : E)) =
      q ((LinearMap.prodMap LinearMap.id r) (q.symm (q (p, z))))
    have hp : g p = (p : E) := by
      obtain ⟨c, hc⟩ := mem_span_singleton.mp p.property
      rw [← hc, map_smul, hfix]
    rw [map_add, hp, he, q.symm_apply_apply]
    rfl
  have hr : LinearMap.trace ℝ ℂ r = 2 * a.re := by
    change LinearMap.trace ℝ ℂ ((rotation u).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = _
    rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, toMatrix_rotation,
      Matrix.trace_fin_two]
    change a.re + a.re = _
    rw [two_mul]
  rw [hg, LinearMap.trace_conj', LinearMap.trace_prodMap', LinearMap.trace_id, hr,
    show finrank ℝ S = 1 from finrank_span_singleton hv]
  simp

end Cyclicity

theorem signs (f : Motion E) : parity f = 1 ∨ parity f = -1 := by
  obtain ⟨l, hlen, rfl⟩ := f.reflections_generate_dim
  clear hlen
  induction l with
  | nil => simp
  | cons v t ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    have h : parity (ℝ ∙ v)ᗮ.reflection = 1 ∨ parity (ℝ ∙ v)ᗮ.reflection = -1 := by
      change LinearMap.det _ = 1 ∨ LinearMap.det _ = -1
      rw [Submodule.det_reflection]
      exact neg_one_pow_eq_or ℝ _
    rcases h with h | h <;> rcases ih with h' | h' <;> simp [h, h']

def inversion : Motion E := (⊥ : Submodule ℝ E).reflection

omit [FiniteDimensional ℝ E] in
theorem inversion_apply (v : E) : inversion v = -v := by
  exact reflection_mem_subspace_orthogonalComplement_eq_neg (by simp : v ∈ (⊥ : Submodule ℝ E)ᗮ)

omit [FiniteDimensional ℝ E] in
theorem inv_sign (h3 : finrank ℝ E = 3) : parity (inversion : Motion E) = -1 := by
  change LinearMap.det (⊥ : Submodule ℝ E).reflection.toLinearEquiv.toLinearMap = -1
  rw [Submodule.det_reflection]
  rw [bot_orthogonal_eq_top, finrank_top, h3]
  norm_num

omit [FiniteDimensional ℝ E] in
theorem inv_pair (f : Motion E) : inversion * (inversion * f) = f := by
  apply LinearIsometryEquiv.ext
  intro x
  change inversion (inversion (f x)) = _
  rw [inversion_apply, inversion_apply, neg_neg]

omit [FiniteDimensional ℝ E] in
theorem inv_central (f : Motion E) : inversion * f = f * inversion := by
  apply LinearIsometryEquiv.ext
  intro x
  change inversion (f x) = f (inversion x)
  rw [inversion_apply, inversion_apply, map_neg]

def rotate : Motion E →* Motion E where
  toFun f := if parity f = 1 then f else inversion * f
  map_one' := by simp
  map_mul' f g := by
    rw [map_mul]
    rcases signs f with hf | hf <;> rcases signs g with hg | hg <;>
      norm_num [hf, hg]
    · rw [← mul_assoc, inv_central f, mul_assoc]
    · rw [mul_assoc]
    · rw [mul_assoc, ← mul_assoc f, ← inv_central f, mul_assoc, inv_pair]

theorem rotate_apply (f : Motion E) :
    rotate f = if parity f = 1 then f else inversion * f := rfl

theorem proper (h3 : finrank ℝ E = 3) (f : Motion E) : parity (rotate f) = 1 := by
  rw [rotate_apply]
  rcases signs f with hf | hf <;> norm_num [hf, inv_sign h3]

theorem inverse_rotation (h3 : finrank ℝ E = 3) (f : Motion E) :
    rotate (inversion * f) = rotate f := by
  rw [rotate_apply, rotate_apply, map_mul, inv_sign h3]
  rcases signs f with hf | hf <;> norm_num [hf, inv_pair]

def projection (H : Subgroup (Motion E)) := H.map rotate

theorem in_projection (H : Subgroup (Motion E)) (f : Motion E) (hf : f ∈ projection H) :
    f ∈ H ∨ inversion * f ∈ H := by
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hf
  rw [rotate_apply]
  split
  · exact .inl hg
  · exact .inr (by rw [inv_pair]; exact hg)

theorem projection_proper (h3 : finrank ℝ E = 3) (H : Subgroup (Motion E)) :
    ∀ r ∈ projection H, parity r = 1 := by
  rintro _ ⟨g, _, rfl⟩
  exact proper h3 g

theorem projection_finite (H : Subgroup (Motion E)) [Finite H] : Finite (projection H) :=
  Finite.of_surjective (fun f : H => (⟨rotate f.val, f.val, f.property, rfl⟩ : projection H))
    (by rintro ⟨_, g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩)

omit [FiniteDimensional ℝ E] in
theorem no_both {H : Subgroup (Motion E)} (hn : inversion ∉ H) {f : Motion E}
    (hf : f ∈ H) : inversion * f ∉ H := by
  intro h
  exact hn ((H.mul_mem_cancel_right hf).mp h)

theorem with_inversion {H : Subgroup (Motion E)} (hi : inversion ∈ H) :
    H = (projection H).comap rotate := by
  ext f
  change f ∈ H ↔ rotate f ∈ projection H
  constructor
  · intro h
    exact ⟨f, h, rfl⟩
  intro h
  rcases in_projection _ _ h with he | he
  · rw [rotate_apply] at he
    split at he
    · exact he
    · exact (H.mul_mem_cancel_left hi).mp he
  · have hf := (H.mul_mem_cancel_left hi).mp he
    rw [rotate_apply] at hf
    split at hf
    · exact hf
    · exact (H.mul_mem_cancel_left hi).mp hf

omit [FiniteDimensional ℝ E] in
theorem pair_product (f g : Motion E) : inversion * f * (inversion * g) = f * g := by
  rw [mul_assoc, ← mul_assoc f, ← inv_central f, mul_assoc, inv_pair]

theorem kernel_options (H : Subgroup (Motion E)) :
    H.subgroupOf (projection H) = ⊤ ∨ (H.subgroupOf (projection H)).index = 2 := by
  by_cases ht : H.subgroupOf (projection H) = ⊤
  · exact .inl ht
  right
  have hex : ∃ g : projection H, g.val ∉ H := by
    by_contra! h
    exact ht (eq_top_iff.mpr fun g _ => h g)
  obtain ⟨g, hg⟩ := hex
  have hg' := (in_projection _ _ g.property).resolve_left hg
  apply Subgroup.index_eq_two_iff.mpr
  refine ⟨g, fun f => ?_⟩
  change Xor' (f.val * g.val ∈ H) (f.val ∈ H)
  rw [xor_iff_or_and_not_and]
  constructor
  · by_cases hf : f.val ∈ H
    · exact .inr hf
    left
    rw [← pair_product]
    exact H.mul_mem ((in_projection _ _ f.property).resolve_left hf) hg'
  · rintro ⟨hm, hf⟩
    exact hg ((H.mul_mem_cancel_left hf).mp hm)

open scoped Classical

def twist (R : Subgroup (Motion E)) (K : Subgroup R)
    (hk : K = ⊤ ∨ K.index = 2) : R →* Motion E where
  toFun r := if r ∈ K then r.val else inversion * r.val
  map_one' := by simp
  map_mul' a b := by
    have he : a * b ∈ K ↔ (a ∈ K ↔ b ∈ K) := by
      rcases hk with rfl | h
      · simp
      · exact Subgroup.mul_mem_iff_of_index_two h
    rw [he, Subgroup.coe_mul]
    by_cases ha : a ∈ K <;> by_cases hb : b ∈ K <;> simp [ha, hb]
    · rw [← mul_assoc, inv_central a.val, mul_assoc]
    · rw [mul_assoc]
    · rw [pair_product]

omit [FiniteDimensional ℝ E] in
theorem twist_apply {R : Subgroup (Motion E)} {K : Subgroup R}
    {hk : K = ⊤ ∨ K.index = 2} (r : R) :
    twist R K hk r = if r ∈ K then r.val else inversion * r.val := rfl

theorem without_inversion {H : Subgroup (Motion E)} (hn : inversion ∉ H) :
    H = (twist (projection H) (H.subgroupOf (projection H)) (kernel_options H)).range := by
  ext f
  rw [MonoidHom.mem_range]
  constructor
  · intro hf
    let t : projection H := ⟨rotate f, f, hf, rfl⟩
    refine ⟨t, ?_⟩
    rw [twist_apply]
    change (if rotate f ∈ H then rotate f else inversion * rotate f) = f
    rw [rotate_apply]
    split
    · rfl
    · rw [if_neg (no_both hn hf), inv_pair]
  · rintro ⟨r, rfl⟩
    rw [twist_apply]
    split
    · exact ‹r ∈ H.subgroupOf (projection H)›
    · exact (in_projection _ _ r.property).resolve_left ‹r ∉ H.subgroupOf (projection H)›

theorem extensions (h3 : finrank ℝ E = 3) (H : Subgroup (Motion E)) [Finite H] :
    ∃ R : Subgroup (Motion E), Finite R ∧ (∀ f ∈ R, parity f = 1) ∧
      (H = R.comap rotate ∨ ∃ K : Subgroup R, ∃ hk : K = ⊤ ∨ K.index = 2,
        H = (twist R K hk).range) := by
  refine ⟨projection H, projection_finite H, projection_proper h3 H, ?_⟩
  by_cases hi : inversion ∈ H
  · exact .inl (with_inversion hi)
  · exact .inr ⟨_, kernel_options H, without_inversion hi⟩

theorem full_finite (R : Subgroup (Motion E)) [Finite R] : Finite (R.comap rotate) := by
  have hs : (R.comap rotate : Set (Motion E)) ⊆ R ∪ (fun f => inversion * f) '' R := by
    intro f h
    change rotate f ∈ R at h
    rw [rotate_apply] at h
    split at h
    · exact .inl h
    · exact .inr ⟨inversion * f, h, inv_pair _⟩
  have hr : Set.Finite (R : Set (Motion E)) := Set.toFinite _
  exact (hr.union (hr.image _)).subset hs

theorem twist_correct (h3 : finrank ℝ E = 3) {R : Subgroup (Motion E)}
    (hp : ∀ f ∈ R, parity f = 1) (K : Subgroup R) (hk : K = ⊤ ∨ K.index = 2) (r : R) :
    rotate (twist R K hk r) = r.val ∧ (parity (twist R K hk r) = 1 ↔ r ∈ K) := by
  have hr : rotate r.val = r.val := by rw [rotate_apply, if_pos (hp _ r.property)]
  rw [twist_apply]
  split
  · simp [*, hp _ r.property]
  · rw [inverse_rotation h3, map_mul, inv_sign h3, hp _ r.property]
    norm_num [*]

omit [FiniteDimensional ℝ E] in
theorem twist_finite (R : Subgroup (Motion E)) [Finite R] (K : Subgroup R)
    (hk : K = ⊤ ∨ K.index = 2) : Finite (twist R K hk).range :=
  Finite.of_surjective _ (twist R K hk).rangeRestrict_surjective

def IntegralOn (b : Basis (Fin 3) ℝ E) (f : Motion E) : Prop :=
  ∀ i j, ∃ z : ℤ, b.repr (f (b j)) i = z

def Crystallographic (H : Subgroup (Motion E)) : Prop :=
  ∃ b : Basis (Fin 3) ℝ E, ∀ f ∈ H, IntegralOn b f

omit [FiniteDimensional ℝ E] in
theorem integral_trace (b : Basis (Fin 3) ℝ E) {f : Motion E} (hf : IntegralOn b f) :
    ∃ z : ℤ, LinearMap.trace ℝ E f.toLinearEquiv.toLinearMap = z := by
  choose z hz using hf
  refine ⟨∑ i, z i i, ?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  exact hz i i

theorem projection_lattice (H : Subgroup (Motion E)) :
    Crystallographic (projection H) ↔ Crystallographic H := by
  have hs : ∀ (b : Basis (Fin 3) ℝ E) (f : Motion E),
      IntegralOn b f → IntegralOn b (inversion * f) := by
    intro b f hf i j
    obtain ⟨z,hz⟩ := hf i j
    refine ⟨-z, ?_⟩
    change b.repr (inversion (f (b j))) i = _
    rw [inversion_apply, map_neg, Finsupp.neg_apply,hz,Int.cast_neg]
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,fun f hf => ?_⟩
    have ht := h (rotate f) ⟨f,hf,rfl⟩
    rw [rotate_apply] at ht
    split at ht
    · exact ht
    · simpa only [inv_pair] using hs b _ ht
  · rintro ⟨b,h⟩
    refine ⟨b,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    rw [rotate_apply]
    split
    · exact h f hf
    · exact hs b _ (h f hf)

open ComplexConjugate

theorem circle_restriction (a : ℂ) (hu : ‖a‖ = 1) (z : ℤ) (hz : 1 + 2 * a.re = z) :
    a^4 = 1 ∨ a^6 = 1 := by
  have hb := abs_le.mp ((Complex.abs_re_le_norm a).trans_eq hu)
  have hlo : -1 ≤ z := by exact_mod_cast (show (-1 : ℝ) ≤ z by linarith)
  have hhi : z ≤ 3 := by exact_mod_cast (show (z : ℝ) ≤ 3 by linarith)
  have hn : a * conj a = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm,hu]; norm_num
  have he : a + conj a = (z : ℂ) - 1 := by
    apply Complex.ext <;> simp
    linarith
  have h : a^2 - ((z : ℂ) - 1)*a + 1 = 0 := by
    rw [← he]
    linear_combination -hn
  interval_cases z <;> norm_num at h
  · have h₀ : (a+1)^2 = 0 := by linear_combination h
    have := add_eq_zero_iff_eq_neg.mp (eq_zero_of_pow_eq_zero h₀)
    left
    rw [this]; norm_num
  · right
    linear_combination (a-1)*(a^3+1)*h
  · left
    linear_combination (a^2-1)*h
  · right
    linear_combination (a+1)*(a^3-1)*h
  · have h₀ : (a-1)^2 = 0 := by linear_combination h
    left
    rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero h₀), one_pow]

def Allowed (m : ℕ) : Prop := m ∣ 4 ∨ m ∣ 6

theorem allowed_iff (m : ℕ) : Allowed m ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 := by
  by_cases h : m ≤ 6
  · unfold Allowed
    interval_cases m <;> decide
  · have hn : ¬ m ∣ 4 := fun he => by have := Nat.le_of_dvd (by decide) he; omega
    have hn' : ¬ m ∣ 6 := fun he => h (Nat.le_of_dvd (by decide) he)
    unfold Allowed
    omega

theorem order_restriction [Finite G] (h3 : finrank ℝ E = 3)
    (hd : ∀ g : G, parity g.val = 1) (hl : Crystallographic G)
    (v : E) (hv : v ≠ 0) (hfix : ∀ g : G, g.val v = v) : Allowed (Nat.card G) := by
  letI : Fact (finrank ℝ E = 2 + 1) := ⟨h3⟩
  let e := Complex.orthonormalBasisOneI.repr.trans
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 hv).repr.symm
  obtain ⟨χ,hi,hn,he⟩ := plane_character G v hv e hfix (fun g hg =>
    fixed_rank h3 g.val (hd g) (fun h => hg (Subtype.ext h)))
  letI := isCyclic_of_subgroup_isDomain χ hi
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  obtain ⟨b,hb⟩ := hl
  obtain ⟨z,hz⟩ := integral_trace b (hb _ g.property)
  rw [trace_plane v hv e _ (hfix g) _ (hn g) (he g)] at hz
  have ht (m : ℕ) (hm : χ g ^ m = 1) : Nat.card G ∣ m := by
    rw [← hg,orderOf_dvd_iff_pow_eq_one]
    apply hi
    rw [map_pow,map_one,hm]
  exact (circle_restriction _ (hn g) _ hz).imp (ht 4) (ht 6)

theorem allowed_stab [Finite G] (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (hl : Crystallographic G) (x : Pole G) :
    Allowed (Nat.card (MulAction.stabilizer G x)) := by
  let S := MulAction.stabilizer G x
  let K := S.map G.subtype
  let e := S.equivMapOfInjective G.subtype G.subtype_injective
  letI : Finite K := Finite.of_equiv _ e.toEquiv
  rw [Nat.card_congr e.toEquiv]
  apply order_restriction K h3 _ _ x.val
  · intro h
    have ht := x.property.1
    simp [h] at ht
  · rintro ⟨_,g,hg,rfl⟩
    exact congrArg (fun y : Pole G => y.val) (MulAction.mem_stabilizer_iff.mp hg)
  · rintro ⟨_,g,_,rfl⟩
    exact hd g
  · obtain ⟨b,hb⟩ := hl
    exact ⟨b,by rintro _ ⟨g,_,rfl⟩; exact hb _ g.property⟩

section NormalPoles
open MulAction
variable {H X : Type*} [Group H] [MulAction H X]

def common (K : Subgroup H) (x : X) := K ⊓ stabilizer H x

def commonEquiv (K : Subgroup H) (x : X) : stabilizer K x ≃ common K x where
  toFun g := ⟨g.val.val, g.val.property, g.property⟩
  invFun g := ⟨⟨g.val, g.property.1⟩, g.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def conjugatePart (K : Subgroup H) [kn : K.Normal] {x y : X} (h : y ∈ orbit H x) :
    common K y ≃ common K x := by
  let g := (mem_orbit_iff.mp h).choose
  have hg : g • x = y := (mem_orbit_iff.mp h).choose_spec
  rw [← hg]
  let c : H →* H := MulAut.conj g
  have hi : Function.Injective c := (MulAut.conj g).injective
  have hn : K.map c = K := by
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact kn.conj_mem b hb g
    · intro ha
      exact ⟨g⁻¹ * a * (g⁻¹)⁻¹, kn.conj_mem _ ha _, by
        change g * (g⁻¹ * a * (g⁻¹)⁻¹) * g⁻¹ = a
        group⟩
  have he : (common K x).map c = common K (g • x) := by
    rw [common, common, Subgroup.map_inf _ _ _ hi, hn, stabilizer_smul_eq_stabilizer_map_conj]
    rfl
  exact ((common K x).equivMapOfInjective c hi |>.trans (MulEquiv.subgroupCongr he)).symm.toEquiv

def component (K : Subgroup H) (i : Orbits H X) :=
  Nat.card (common K (Quotient.out i))

def incidence (K : Subgroup H) [K.Normal] (X : Type*) [MulAction H X] :
    (Σ a : K, fixedBy X a) ≃ Σ i : Orbits H X, orbit H i.out × common K i.out :=
  calc
    (Σ a : K, fixedBy X a) ≃ {p : K × X // p.1 • p.2 = p.2} :=
      (Equiv.subtypeProdEquivSigmaSubtype _).symm
    _ ≃ {p : X × K // p.2 • p.1 = p.1} := (Equiv.prodComm K X).subtypeEquiv fun _ => Iff.rfl
    _ ≃ Σ x : X, stabilizer K x := Equiv.subtypeProdEquivSigmaSubtype fun x a => a ∈ stabilizer K x
    _ ≃ Σ x : X, common K x := Equiv.sigmaCongrRight (commonEquiv K)
    _ ≃ Σ o : Σ i : Orbits H X, orbit H i.out, common K (o.2 : X) :=
      (selfEquivSigmaOrbits H X).sigmaCongrLeft'
    _ ≃ Σ i : Orbits H X, Σ x : orbit H i.out, common K (x : X) :=
      Equiv.sigmaAssoc fun (i : Orbits H X) (x : orbit H i.out) => common K (x : X)
    _ ≃ Σ i : Orbits H X, orbit H i.out × common K i.out :=
      Equiv.sigmaCongrRight fun i =>
        (Equiv.sigmaCongrRight fun x : orbit H i.out => conjugatePart K x.property).trans
          (Equiv.sigmaEquivProd _ _)

theorem count_normal [Finite H] [Finite X] [Fintype (Orbits H X)]
    (hfix : ∀ g : H, g ≠ 1 → Nat.card (fixedBy X g) = 2) (K : Subgroup H) [K.Normal] :
    (∑ i, size H X i * component K i) = (∑ i, size H X i) + 2 * (Nat.card K - 1) := by
  classical
  letI := Fintype.ofFinite K
  have h₁ : (∑ i, size H X i) = Nat.card X := by
    rw [Nat.card_congr (selfEquivSigmaOrbits H X), Nat.card_sigma]
    rfl
  have h₂ := Nat.card_congr (incidence K X)
  rw [Nat.card_sigma, Nat.card_sigma] at h₂
  have h₃ : fixedBy X (1 : K) = Set.univ := Set.eq_univ_of_forall fun x => one_smul K x
  rw [← Finset.sum_erase_add _ _ (mem_univ (1 : K)), h₃, Nat.card_univ] at h₂
  have h₄ : (∑ g ∈ univ.erase (1 : K), Nat.card (fixedBy X g)) =
      2 * (Nat.card K - 1) := by
    have ht (g : K) (hg : g ∈ univ.erase (1 : K)) : Nat.card (fixedBy X g) = 2 :=
      hfix g.val (fun he => (mem_erase.mp hg).1 (Subtype.ext he))
    rw [Finset.sum_congr rfl ht]
    simp [card_erase_of_mem, Nat.card_eq_fintype_card, mul_comm]
  rw [h₄, add_comm] at h₂
  rw [h₁, h₂]
  simp only [Nat.card_prod, size, component]

theorem component_dvd (K : Subgroup H) (i : Orbits H X) :
    component K i ∣ ord H X i ∧ component K i ∣ Nat.card K :=
  ⟨Subgroup.card_dvd_of_le (show common K i.out ≤ stabilizer H i.out from inf_le_right),
   Subgroup.card_dvd_of_le (show common K i.out ≤ K from inf_le_left)⟩

theorem component_two (K : Subgroup H) [K.Normal] (hk : K.index = 2) (i : Orbits H X) :
    component K i = ord H X i ∨ 2 * component K i = ord H X i := by
  let S := stabilizer H i.out
  have hr := Subgroup.relIndex_dvd_index_of_normal K S
  rw [hk] at hr
  have he : Nat.card (K.subgroupOf S) = component K i := by
    let e : K.subgroupOf S ≃ common K i.out :=
      { toFun := fun g => ⟨g.val.val, g.property, g.val.property⟩
        invFun := fun g => ⟨⟨g.val, g.property.2⟩, g.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  have hm := (K.subgroupOf S).index_mul_card
  rw [he] at hm
  change (K.subgroupOf S).index ∣ 2 at hr
  rcases (Nat.dvd_prime Nat.prime_two).mp hr with h | h
  · rw [h, one_mul] at hm
    exact .inl hm
  · rw [h] at hm
    exact .inr hm
end NormalPoles
section SignedTypes

variable {H X : Type*} [Group H] [MulAction H X]

def dropped (K : Subgroup H) (i : Orbits H X) : ℕ :=
  if component K i = ord H X i then 0 else 1

theorem two_losses [Finite H] [Finite X] [Fintype (Orbits H X)]
    (hfix : ∀ g : H, g ≠ 1 → Nat.card (MulAction.fixedBy X g) = 2)
    (K : Subgroup H) (hk : K.index = 2) : (∑ i : Orbits H X, dropped K i) = 2 := by
  letI := Subgroup.normal_of_index_eq_two hk
  have hp := K.index_mul_card
  rw [hk] at hp
  have hn : 0 < Nat.card K := Nat.card_pos
  have h (i : Orbits H X) :
      size H X i * component K i + dropped K i * Nat.card K = Nat.card H := by
    have ho := product H X i
    unfold dropped
    split
    · rename_i he
      rw [he,zero_mul,add_zero,ho]
    · rename_i he
      rw [← (component_two K hk i).resolve_left he,mul_left_comm] at ho
      rw [one_mul]
      omega
  have hs := Finset.sum_congr (s₁ := univ) rfl (fun i _ => h i)
  rw [sum_add_distrib, ← sum_mul, count_normal hfix K, sum_const, card_univ, smul_eq_mul] at hs
  have ho := orbit_equation H X hfix
  apply Nat.eq_of_mul_eq_mul_right hn
  omega

theorem dropped_even (K : Subgroup H) (hk : K.index = 2) (i : Orbits H X) :
    dropped K i = 0 ∨ (dropped K i = 1 ∧ 2 ∣ ord H X i) := by
  letI := Subgroup.normal_of_index_eq_two hk
  unfold dropped
  split
  · exact Or.inl rfl
  · rename_i he
    exact Or.inr ⟨rfl,component K i,((component_two K hk i).resolve_left he).symm⟩

def RotationType (n r : ℕ) : Prop :=
  Allowed r ∧ (n = r ∨ (2 ≤ r ∧ n = 2*r) ∨ (3 ≤ r ∧ r < 6 ∧ n * (6-r) = 12*r))

def MixedType (n r u : ℕ) : Prop :=
  (n = 2*r ∧ u = 2) ∨ (2 ∣ r ∧ u = r)

def Largest (H X : Type*) [Group H] [MulAction H X] (r : ℕ) : Prop :=
  IsGreatest (insert 1 (Set.range (ord H X))) r

def Negative (X : Type*) [MulAction H X] (K : Subgroup H) (u : ℕ) : Prop :=
  IsGreatest (ord H X '' {i | dropped K i = 1}) u

theorem triple_max (e : Fin 3 ≃ Orbits H X) (a b c : ℕ)
    (ha : ord H X (e 0) = a) (hb : ord H X (e 1) = b) (hc : ord H X (e 2) = c)
    (ht : Triple (Nat.card H) a b c) : Largest H X c := by
  refine ⟨.inr ⟨e 2,hc⟩, ?_⟩
  unfold Triple at ht
  rintro x (rfl | ⟨i,rfl⟩)
  · omega
  obtain ⟨j,rfl⟩ := e.surjective i
  fin_cases j <;> simp <;> omega

theorem triple_rot {n a b c : ℕ} (ht : Triple n a b c) (hc : Allowed c) :
    RotationType n c := by
  refine ⟨hc, ?_⟩
  rw [allowed_iff] at hc
  rcases ht with ⟨_,h | ⟨_,h⟩⟩
  · exact .inr (.inl h.2)
  · right
    right
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem three_signs [Finite H] [Finite X]
    (hfix : ∀ g : H, g ≠ 1 → Nat.card (MulAction.fixedBy X g) = 2)
    (K : Subgroup H) (hk : K.index = 2) (e : Fin 3 ≃ Orbits H X)
    (ht : Triple (Nat.card H) (ord H X (e 0)) (ord H X (e 1)) (ord H X (e 2))) :
    ∃ u, Negative X K u ∧ MixedType (Nat.card H) (ord H X (e 2)) u := by
  letI := Fintype.ofFinite (Orbits H X)
  have ht' := triple_max e _ _ _ rfl rfl rfl ht
  have he := two_losses (X := X) hfix K hk
  rw [← Equiv.sum_comp e, Fin.sum_univ_three] at he
  have h₀ := dropped_even K hk (e 0)
  have h₁ := dropped_even K hk (e 1)
  rcases dropped_even K hk (e 2) with h₂ | ⟨h₂,heven⟩
  · unfold Triple at ht
    have h : ord H X (e 1) = 2 ∧ Nat.card H = 2 * ord H X (e 2) := by omega
    refine ⟨2,⟨⟨e 1,show dropped K (e 1) = 1 by omega,h.1⟩, ?_⟩,.inl ⟨h.2,rfl⟩⟩
    rintro y ⟨i,hi,rfl⟩
    change dropped K i = 1 at hi
    obtain ⟨j,rfl⟩ := e.surjective i
    fin_cases j <;> simp at hi ⊢ <;> omega
  · refine ⟨_,⟨⟨e 2,h₂,rfl⟩,?_⟩,.inr ⟨heven,rfl⟩⟩
    rintro y ⟨i,_,rfl⟩
    exact ht'.2 (.inr ⟨i,rfl⟩)

theorem two_signs [Finite H] [Finite X]
    (hfix : ∀ g : H, g ≠ 1 → Nat.card (MulAction.fixedBy X g) = 2)
    (K : Subgroup H) (hk : K.index = 2) (e : Fin 2 ≃ Orbits H X)
    (ht : ∀ i, ord H X (e i) = Nat.card H) :
    Negative X K (Nat.card H) ∧ MixedType (Nat.card H) (Nat.card H) (Nat.card H) := by
  letI := Fintype.ofFinite (Orbits H X)
  have he := two_losses (X := X) hfix K hk
  rw [← Equiv.sum_comp e, Fin.sum_univ_two] at he
  have h₀ := dropped_even K hk (e 0)
  have h₁ := dropped_even K hk (e 1)
  have hd : 2 ∣ Nat.card H := ⟨Nat.card K, by rw [← hk, K.index_mul_card]⟩
  refine ⟨⟨⟨e 0,show dropped K (e 0) = 1 by omega,ht _⟩,?_⟩,.inr ⟨hd,rfl⟩⟩
  rintro y ⟨i,_,rfl⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  exact (ht j).le

end SignedTypes

theorem rotation_data [Finite G] (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (hl : Crystallographic G) :
    ∃ r, Largest G (Pole G) r ∧ RotationType (Nat.card G) r ∧
      ∀ K : Subgroup G, K.index = 2 → ∃ u, Negative (Pole G) K u ∧ MixedType (Nat.card G) r u := by
  letI := pole_finite G h3 hd
  have hn : 0 < Nat.card G := Nat.card_pos
  by_cases he : Nat.card G = 1
  · have hs := (Nat.card_eq_one_iff_unique.mp he).1
    refine ⟨1,⟨.inl rfl,?_⟩,⟨by unfold Allowed; decide,.inl he⟩,?_⟩
    · rintro x (rfl | ⟨i,rfl⟩)
      · exact le_rfl
      obtain ⟨g,hg,_⟩ := i.out.property.2
      exact (hg (hs.elim g 1)).elim
    · intro K hk
      have hm := K.index_mul_card
      rw [hk, he] at hm
      omega
  rcases pole_signatures G h3 hd (by omega) with ⟨e,ht⟩ | ⟨e,ht⟩
  · refine ⟨Nat.card G,⟨.inr ⟨e 0,ht _⟩,?_⟩,⟨?_,.inl rfl⟩,
      fun K hk => ⟨_,two_signs (pole_fixed G h3 hd) K hk e ht⟩⟩
    · rintro x (rfl | ⟨i,rfl⟩)
      · omega
      exact Subgroup.card_le_card_group _
    · rw [← ht 0]
      exact allowed_stab G h3 hd hl _
  · exact ⟨_,triple_max e _ _ _ rfl rfl rfl ht, triple_rot ht (allowed_stab G h3 hd hl _),
      fun K hk => three_signs (pole_fixed G h3 hd) K hk e ht⟩

abbrev Code := ℕ × ℕ × ℕ

def orders := (range 7).filter fun r => r ∣ 4 ∨ r ∣ 6

def groupSizes (r : ℕ) : Finset ℕ :=
  insert r ((if 2 ≤ r then {2*r} else ∅) ∪
    if 3 ≤ r ∧ r < 6 then {12*r/(6-r)} else ∅)

def variants (n r : ℕ) : Finset ℕ :=
  insert 0 (insert 1 ((if n = 2*r then {2} else ∅) ∪ if 2 ∣ r then {r} else ∅))

def codes : Finset Code :=
  orders.biUnion fun r => (groupSizes r).biUnion fun n =>
    (variants n r).image fun u => (n,r,u)

theorem in_codes (n r u : ℕ) :
    (n,r,u) ∈ codes ↔ RotationType n r ∧ (u = 0 ∨ u = 1 ∨ MixedType n r u) := by
  have ho : r ∈ orders ↔ Allowed r := by
    simp only [orders, mem_filter, mem_range]
    change (_ ∧ Allowed r) ↔ Allowed r
    rw [allowed_iff]
    omega
  have hv : u ∈ variants n r ↔ u = 0 ∨ u = 1 ∨ MixedType n r u := by
    by_cases h : n = 2*r <;> by_cases k : 2 ∣ r <;> simp [variants,MixedType,h,k]
    tauto
  have hg (hr : Allowed r) : n ∈ groupSizes r ↔ n = r ∨ (2 ≤ r ∧ n = 2*r) ∨
      (3 ≤ r ∧ r < 6 ∧ n * (6-r) = 12*r) := by
    rw [allowed_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num [groupSizes] <;> omega
  simp only [codes, mem_biUnion,mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨_,hr,_,hn,_,hu,rfl,rfl,rfl⟩
    exact ⟨⟨ho.mp hr,(hg (ho.mp hr)).mp hn⟩,hv.mp hu⟩
  · rintro ⟨⟨hr,hn⟩,hu⟩
    exact ⟨r,ho.mpr hr,n,(hg hr).mpr hn,u,hv.mpr hu,rfl,rfl,rfl⟩

theorem codes_count : codes.card = 32 := by decide

def Assigned (H : Subgroup (Motion E)) (p : Code) : Prop :=
  let R := projection H
  p.1 = Nat.card R ∧ Largest R (Pole R) p.2.1 ∧
    ((inversion ∈ H ∧ p.2.2 = 1) ∨
      (inversion ∉ H ∧ ((H.subgroupOf R = ⊤ ∧ p.2.2 = 0) ∨
         ((H.subgroupOf R).index = 2 ∧ Negative (Pole R) (H.subgroupOf R) p.2.2))))

theorem assignment [Finite G] (h3 : finrank ℝ E = 3) (hl : Crystallographic G) :
    ∃ p ∈ codes, Assigned G p := by
  let R := projection G
  letI : Finite R := projection_finite G
  obtain ⟨r,hr,hrot,hm⟩ := rotation_data R h3
    (fun g => projection_proper h3 G _ g.property) ((projection_lattice G).mpr hl)
  by_cases hi : inversion ∈ G
  · exact ⟨(Nat.card R,r,1),(in_codes _ _ _).mpr ⟨hrot,.inr (.inl rfl)⟩,rfl,hr,.inl ⟨hi,rfl⟩⟩
  rcases kernel_options G with h | h
  · exact ⟨(Nat.card R,r,0),(in_codes _ _ _).mpr ⟨hrot,.inl rfl⟩,rfl,hr,.inr ⟨hi,.inl ⟨h,rfl⟩⟩⟩
  obtain ⟨u,hu,hk⟩ := hm _ h
  exact ⟨(Nat.card R,r,u),(in_codes _ _ _).mpr ⟨hrot,.inr (.inr hk)⟩,rfl,hr,.inr ⟨hi,.inr ⟨h,hu⟩⟩⟩

theorem unique_code {p q : Code} (hp : Assigned G p) (hq : Assigned G q) : p = q := by
  obtain ⟨hp,hr,h⟩ := hp
  obtain ⟨hq,hs,h'⟩ := hq
  refine Prod.ext (hp.trans hq.symm) (Prod.ext (hr.unique hs) ?_)
  rcases h with ⟨hi,h⟩ | ⟨hi,⟨ht,h⟩ | ⟨ht,h⟩⟩ <;>
    rcases h' with ⟨hi',h'⟩ | ⟨hi',⟨ht',h'⟩ | ⟨ht',h'⟩⟩ <;> try contradiction
  · exact h.trans h'.symm
  · exact h.trans h'.symm
  · simp [ht] at ht'
  · simp [ht'] at ht
  · exact h.unique h'

inductive System where
  | triclinic | monoclinic | orthorhombic | tetragonal | trigonal | hexagonal | cubic
  deriving DecidableEq, Fintype

def system (p : Code) : System :=
  if 2 * p.2.1 < p.1 then .cubic else
  if p.2.1 = 1 then .triclinic else
  if p.2.1 = 2 then if p.1 = 2 then .monoclinic else .orthorhombic else
  if p.2.1 = 3 then .trigonal else
  if p.2.1 = 4 then .tetragonal else .hexagonal

def population (s : System) := (codes.filter fun p => system p = s).card

theorem seven : (codes.image system).card = 7 := by decide

theorem populations : population .triclinic = 2 ∧ population .monoclinic = 3 ∧
    population .orthorhombic = 3 ∧ population .tetragonal = 7 ∧ population .trigonal = 5 ∧
    population .hexagonal = 7 ∧ population .cubic = 5 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide

section InvariantForms

def MetricCommutes (A : E →ₗ[ℝ] E) :=
  ∀ (g : G) (v : E), A (g.val v) = g.val (A v)

def AxialMetric (A : E →ₗ[ℝ] E) (x : E) :=
  (∃ a : ℝ, A x = a • x) ∧ ∃ b : ℝ, ∀ y ∈ (ℝ ∙ x)ᗮ, A y = b • y

def ScalarMetric (A : E →ₗ[ℝ] E) := ∃ b : ℝ, ∀ y, A y = b • y

variable {A : E →ₗ[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem metric_iff :
    MetricCommutes G A ↔ ∀ (g : G) (v w : E), ⟪A (g.val v),g.val w⟫ = ⟪A v,w⟫ := by
  constructor
  · intro h g v w
    rw [h g v, g.val.inner_map_map]
  · intro h g v
    apply ext_inner_right ℝ
    intro y
    obtain ⟨w,rfl⟩ := g.val.surjective y
    rw [h g v w, g.val.inner_map_map]

theorem metric_projection : MetricCommutes G A ↔ MetricCommutes (projection G) A := by
  have he (f : Motion E) (v : E) : A (rotate f v) = rotate f (A v) ↔ A (f v) = f (A v) := by
    rw [rotate_apply]
    split
    · rfl
    · change A (inversion (f v)) = inversion (f (A v)) ↔ _
      rw [inversion_apply, inversion_apply, map_neg, neg_inj]
  constructor
  · rintro h ⟨_,g,hg,rfl⟩ v
    exact (he g v).mpr (h ⟨g,hg⟩ v)
  · intro h g v
    exact (he g.val v).mp (h ⟨_,g.val,g.property,rfl⟩ v)

omit [FiniteDimensional ℝ E] in
private theorem pole_ne_zero (x : Pole G) : x.val ≠ 0 := by
  intro h
  have hn := x.property.1
  simp [h] at hn

theorem pole_eigen (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (hc : MetricCommutes G A) (x : Pole G) : ∃ a : ℝ, A x.val = a • x.val := by
  obtain ⟨g,hg,hx⟩ := x.property.2
  let p : axis g.val := ⟨x.val, mem_axis.mpr hx⟩
  have hp : p ≠ 0 := fun e => pole_ne_zero G x (congrArg Subtype.val e)
  have hr := fixed_rank h3 g.val (hd g) (fun e => hg (Subtype.ext e))
  have ha : g.val (A x.val) = A x.val := by rw [← hc g, hx]
  obtain ⟨a,he⟩ := (finrank_eq_one_iff_of_nonzero' p hp).mp hr ⟨_,mem_axis.mpr ha⟩
  exact ⟨a,congrArg Subtype.val he.symm⟩

omit [FiniteDimensional ℝ E] in
private theorem sign_on_line {x y : E} (hx : x ≠ 0) (hy : ‖y‖ = ‖x‖) (hl : y ∈ ℝ ∙ x) :
    y = x ∨ y = -x := by
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hl
  rw [norm_smul, Real.norm_eq_abs] at hy
  have h : |a| = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (hy.trans (one_mul _).symm)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with rfl | rfl <;> simp

private theorem orbit_off_line (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (x : Pole G) (hs : 3 ≤ Nat.card (MulAction.stabilizer G x))
    (w : (ℝ ∙ x.val)ᗮ) (hw : w ≠ 0) :
    ∃ g : MulAction.stabilizer G x, g.val.val w ∉ ℝ ∙ (w:E) := by
  classical
  let S := MulAction.stabilizer G x
  have hfix (g : S) : g.val.val x.val = x.val :=
    congrArg (fun p : Pole G => p.val) (MulAction.mem_stabilizer_iff.mp g.property)
  by_contra! ht
  have hn : (w:E) ≠ 0 := fun e => hw (Subtype.ext e)
  have ht' (g : S) := sign_on_line hn (g.val.val.norm_map _) (ht g)
  let f : S → Bool := fun g => decide (g.val.val w = (w:E))
  have hi : Function.Injective f := by
    intro g k h
    have eq : g.val.val w = (w:E) ↔ k.val.val w = (w:E) := by
      simpa only [f, decide_eq_decide] using h
    have he : g.val.val w = k.val.val w := by
      by_cases hg : g.val.val w = (w:E)
      · exact hg.trans (eq.mp hg).symm
      · exact ((ht' g).resolve_left hg).trans ((ht' k).resolve_left (mt eq.mpr hg)).symm
    have hkw : (k⁻¹ * g).val.val w = (w:E) := by
      change k.val.val.symm (g.val.val w) = (w:E)
      rw [he,k.val.val.symm_apply_apply]
    have h1 := axis_free (pole_ne_zero G x) _ (hfix (k⁻¹ * g))
      (fixed_rank h3 _ (hd (k⁻¹ * g).val)) hw hkw
    exact (inv_mul_eq_one.mp (show k⁻¹ * g = 1 from Subtype.ext (Subtype.ext h1))).symm
  have hc : Nat.card S ≤ 2 := by simpa using Nat.card_le_card_of_injective f hi
  exact absurd (hs.trans hc) (by decide)
omit [FiniteDimensional ℝ E] in
private theorem preserve_perp (hA : A.IsSymmetric) {x : E} (hx : ∃ a : ℝ, A x = a • x) :
    ∀ ⦃y⦄, y ∈ (ℝ ∙ x)ᗮ → A y ∈ (ℝ ∙ x)ᗮ := by
  obtain ⟨a,ha⟩ := hx
  intro y hy
  rw [mem_orthogonal_singleton_iff_inner_left] at hy ⊢
  rw [hA y x, ha, real_inner_smul_right, hy, mul_zero]

private theorem plane_dim (h3 : finrank ℝ E = 3) {x : E} (hx : x ≠ 0) :
    finrank ℝ (ℝ ∙ x)ᗮ = 2 := by
  have h := (ℝ ∙ x).finrank_add_finrank_orthogonal
  rw [h3, finrank_span_singleton hx] at h
  omega
theorem axial_unique_scalar (h3 : finrank ℝ E = 3) (x y : Pole G)
    (hxy : y.val ≠ x.val) (hneg : y.val ≠ -x.val)
    (hx : AxialMetric A x.val) (hy : AxialMetric A y.val) : ScalarMetric A := by
  let U := (ℝ ∙ x.val)ᗮ
  let V := (ℝ ∙ y.val)ᗮ
  have hu : finrank ℝ U = 2 := plane_dim h3 (pole_ne_zero G x)
  have hv : finrank ℝ V = 2 := plane_dim h3 (pole_ne_zero G y)
  have hne : U ≠ V := by
    intro e
    have he : ℝ ∙ x.val = ℝ ∙ y.val := by
      simpa [U,V] using congrArg (fun W : Submodule ℝ E => Wᗮ) e
    have hm : y.val ∈ ℝ ∙ x.val := by rw [he]; exact mem_span_singleton_self _
    exact hneg ((sign_on_line (pole_ne_zero G x) (y.property.1.trans x.property.1.symm) hm).resolve_left hxy)
  have hlt : U < U ⊔ V := by
    apply lt_of_le_of_ne le_sup_left
    intro e
    exact hne (Submodule.eq_of_le_of_finrank_eq
      (show V ≤ U from e.symm ▸ le_sup_right) (hv.trans hu.symm)).symm
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hle := (U ⊔ V).finrank_le
  have htop : U ⊔ V = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have hbot : U ⊓ V ≠ ⊥ := by
    intro e
    have h := finrank_sup_add_finrank_inf_eq U V
    rw [e, finrank_bot] at h
    omega
  obtain ⟨a,ha⟩ := hx.2
  obtain ⟨b,hb⟩ := hy.2
  obtain ⟨u,huv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hab : a = b := smul_left_injective ℝ hn ((ha u huv.1).symm.trans (hb u huv.2))
  subst b
  refine ⟨a,fun z => ?_⟩
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (show z ∈ U ⊔ V by rw [htop]; trivial)
  rw [map_add, ha _ hv, hb _ hw, smul_add]
theorem metric_axial (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (hA : A.IsSymmetric) (hc : MetricCommutes G A) (x : Pole G)
    (hs : 3 ≤ Nat.card (MulAction.stabilizer G x)) : AxialMetric A x.val := by
  have hx := pole_eigen G h3 hd hc x
  refine ⟨hx, ?_⟩
  let W := (ℝ ∙ x.val)ᗮ
  have hr : finrank ℝ W = 2 := plane_dim h3 (pole_ne_zero G x)
  have him : ∀ v ∈ W, A v ∈ W := fun _ h => preserve_perp hA hx h
  have hB := hA.restrict_invariant him
  let w : W := hB.eigenvectorBasis hr 0
  let b := hB.eigenvalues hr 0
  have hw : Module.End.HasEigenvector (A.restrict him) b w :=
    hB.hasEigenvector_eigenvectorBasis hr 0
  obtain ⟨g,hg⟩ := orbit_off_line G h3 hd x hs w hw.2
  have hxg : g.val.val x.val = x.val :=
    congrArg (fun p : Pole G => p.val) (MulAction.mem_stabilizer_iff.mp g.property)
  have hwg : g.val.val (w:E) ∈ W := by
    have hm : (w:E) ∈ (ℝ ∙ x.val)ᗮ := w.property
    rw [mem_orthogonal_singleton_iff_inner_left] at hm ⊢
    rw [← hxg,g.val.val.inner_map_map,hm]
  have haw : A (w:E) = b • (w:E) :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw.1)
  let U := W ⊓ Module.End.eigenspace A b
  have hwU : (w:E) ∈ U := ⟨w.property,Module.End.mem_eigenspace_iff.mpr haw⟩
  have hgU : g.val.val (w:E) ∈ U := by
    refine ⟨hwg,Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [hc g.val, haw, map_smul]
  have hlt : ℝ ∙ (w:E) < U := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwU)) ?_
    intro e
    exact hg (e.symm ▸ hgU)
  have hdU := Submodule.finrank_lt_finrank_of_lt hlt
  have hw' : (w:E) ≠ 0 := fun e => hw.2 (Subtype.ext e)
  rw [finrank_span_singleton hw'] at hdU
  have hu : U ≤ W := inf_le_left
  have hle := Submodule.finrank_mono hu
  have he : U = W := Submodule.eq_of_le_of_finrank_eq hu (by omega)
  exact ⟨b,fun y hy => Module.End.mem_eigenspace_iff.mp (show y ∈ U from he.symm ▸ hy).2⟩

omit [FiniteDimensional ℝ E] in
theorem axial_commutes (x : E) (hs : ∀ g : G, g.val x = x ∨ g.val x = -x)
    (ha : AxialMetric A x) : MetricCommutes G A := by
  obtain ⟨⟨a,ha⟩,b,hb⟩ := ha
  intro g v
  obtain ⟨z,hz,y,hy,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := ℝ ∙ x) v
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
  have hgy : g.val y ∈ (ℝ ∙ x)ᗮ := by
    rw [mem_orthogonal_singleton_iff_inner_left] at hy ⊢
    have hg := (g.val.inner_map_map y x).trans hy
    rcases hs g with h | h <;> simpa [h] using hg
  rw [map_add, map_add, map_add, map_add, hb _ hy, hb _ hgy, map_smul, map_smul, map_smul, map_smul, ha]
  rcases hs g with h | h <;> simp [h,ha]

theorem metric_axial_iff (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (hA : A.IsSymmetric) (x : Pole G) (hs : 3 ≤ Nat.card (MulAction.stabilizer G x))
    (hp : ∀ g : G, g.val x.val = x.val ∨ g.val x.val = -x.val) :
    MetricCommutes G A ↔ AxialMetric A x.val :=
  ⟨fun hc => metric_axial G h3 hd hA hc x hs, axial_commutes G x.val hp⟩

theorem metric_scalar_iff (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (hA : A.IsSymmetric) (x y : Pole G) (hxy : y.val ≠ x.val) (hneg : y.val ≠ -x.val)
    (hsx : 3 ≤ Nat.card (MulAction.stabilizer G x))
    (hsy : 3 ≤ Nat.card (MulAction.stabilizer G y)) : MetricCommutes G A ↔ ScalarMetric A := by
  refine ⟨fun hc => axial_unique_scalar G h3 x y hxy hneg
    (metric_axial G h3 hd hA hc x hsx) (metric_axial G h3 hd hA hc y hsy), ?_⟩
  rintro ⟨a,ha⟩ g v
  rw [ha,ha v,map_smul]
private theorem half_turn (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (g : G) (hg : g ≠ 1) (hi : g * g = 1) (x : Pole G) (hx : g.val x.val = x.val)
    (v : E) (hv : v ∈ (ℝ ∙ x.val)ᗮ) : g.val v = -v := by
  have hv' : g.val v ∈ (ℝ ∙ x.val)ᗮ := by
    rw [mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [← hx, g.val.inner_map_map, hv]
  have he : g.val (g.val v) = v :=
    congrArg (fun k : G => k.val v) hi
  have hf : g.val (g.val v + v) = g.val v + v := by rw [map_add,he,add_comm]
  let w : (ℝ ∙ x.val)ᗮ := ⟨_,add_mem hv' hv⟩
  have hw : w = 0 := by
    by_contra hn
    exact hg (Subtype.ext (axis_free (pole_ne_zero G x) _ hx (fixed_rank h3 _ (hd g)) hn hf))
  exact eq_neg_of_add_eq_zero_left (congrArg Subtype.val hw)

private theorem twofold_involution (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (htwo : ∀ x : Pole G, Nat.card (MulAction.stabilizer G x) = 2)
    (g : G) : g * g = 1 := by
  by_cases hg : g = 1
  · rw [hg,mul_one]
  obtain ⟨v,hv,h,_⟩ := fixed_pair h3 g.val (hd g) (fun e => hg (Subtype.ext e))
  let x : Pole G := ⟨v,hv,g,hg,h⟩
  let t : MulAction.stabilizer G x := ⟨g,Subtype.ext h⟩
  have ht := pow_card_eq_one' (x := t)
  rw [htwo x, sq] at ht
  exact congrArg Subtype.val ht

theorem metric_twofold_iff (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (hA : A.IsSymmetric) (htwo : ∀ x : Pole G, Nat.card (MulAction.stabilizer G x) = 2) :
    MetricCommutes G A ↔ ∀ x : Pole G, ∃ a : ℝ, A x.val = a • x.val := by
  refine ⟨fun h => pole_eigen G h3 hd h, ?_⟩
  intro hp g u
  by_cases hg : g = 1
  · rw [hg]; rfl
  obtain ⟨v,hv,hx,_⟩ := fixed_pair h3 g.val (hd g) (fun e => hg (Subtype.ext e))
  let x : Pole G := ⟨v,hv,g,hg,hx⟩
  have heig : ∃ a : ℝ, A v = a • v := hp x
  have ht := half_turn G h3 hd g hg (twofold_involution G h3 hd htwo g) x hx
  obtain ⟨z,hz,y,hy,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := ℝ ∙ v) u
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
  have hy' := preserve_perp hA heig hy
  obtain ⟨a,ha⟩ := heig
  simp only [map_add, map_smul, hx, ht y hy, map_neg, ha, ht _ hy']

theorem twofold_sign (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (htwo : ∀ x : Pole G, Nat.card (MulAction.stabilizer G x) = 2)
    (x : Pole G) (g : G) : g.val x.val = x.val ∨ g.val x.val = -x.val := by
  have hi (f : G) : f = f⁻¹ :=
    eq_inv_of_mul_eq_one_left (twofold_involution G h3 hd htwo f)
  have hc : MetricCommutes G g.val.toLinearEquiv.toLinearMap := by
    intro k v
    have h : g * k = k * g := by rw [hi (g * k),mul_inv_rev,← hi g,← hi k]
    exact congrArg (fun f : G => f.val v) h
  obtain ⟨a,ha⟩ := pole_eigen G h3 hd hc x
  exact sign_on_line (pole_ne_zero G x) (g.val.norm_map _) (mem_span_singleton.mpr ⟨a,ha.symm⟩)

theorem twofold_orthogonal (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (htwo : ∀ x : Pole G, Nat.card (MulAction.stabilizer G x) = 2)
    (x y : Pole G) (hxy : y.val ≠ x.val) (hneg : y.val ≠ -x.val) :
    ⟪y.val,x.val⟫ = 0 := by
  obtain ⟨g,hg,hx⟩ := x.property.2
  rcases twofold_sign G h3 hd htwo y g with hy | hy
  · let p : axis g.val := ⟨x.val,mem_axis.mpr hx⟩
    have hp : p ≠ 0 := fun e => pole_ne_zero G x (congrArg Subtype.val e)
    have hr := fixed_rank h3 g.val (hd g) (fun e => hg (Subtype.ext e))
    obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' p hp).mp hr ⟨_,mem_axis.mpr hy⟩
    have hl : y.val ∈ ℝ ∙ x.val := mem_span_singleton.mpr ⟨a,congrArg Subtype.val ha⟩
    exact absurd ((sign_on_line (pole_ne_zero G x) (y.property.1.trans x.property.1.symm) hl).resolve_left hxy) hneg
  · have he := g.val.inner_map_map y.val x.val
    rw [hy,hx,inner_neg_left] at he
    linarith

theorem metric_monoclinic_iff [Finite G] (h3 : finrank ℝ E = 3)
    (hd : ∀ g : G, parity g.val = 1) (hA : A.IsSymmetric) (hc : Nat.card G = 2) (x : Pole G) :
    MetricCommutes G A ↔ ∃ a : ℝ, A x.val = a • x.val := by
  have ht (y : Pole G) : Nat.card (MulAction.stabilizer G y) = 2 :=
    le_antisymm ((MulAction.stabilizer G y).card_le_card_group.trans hc.le) (pole_stab G y)
  refine ⟨fun h => pole_eigen G h3 hd h x, ?_⟩
  rintro ⟨a,ha⟩
  rw [metric_twofold_iff G h3 hd hA ht]
  intro y
  obtain ⟨g,hg,hx⟩ := x.property.2
  have hs := (MulAction.stabilizer G y).eq_top_of_card_eq ((ht y).trans hc.symm)
  have hy : g.val y.val = y.val := congrArg (fun z : Pole G => z.val)
    (MulAction.mem_stabilizer_iff.mp (show g ∈ MulAction.stabilizer G y by rw [hs]; trivial))
  let p : axis g.val := ⟨x.val,mem_axis.mpr hx⟩
  have hp : p ≠ 0 := fun e => pole_ne_zero G x (congrArg Subtype.val e)
  have hr := fixed_rank h3 g.val (hd g) (fun e => hg (Subtype.ext e))
  obtain ⟨c,he⟩ := (finrank_eq_one_iff_of_nonzero' p hp).mp hr ⟨_,mem_axis.mpr hy⟩
  have he' : c • x.val = y.val := congrArg Subtype.val he
  exact ⟨a,by rw [← he',map_smul,ha,smul_comm c a]⟩

omit [FiniteDimensional ℝ E] in
theorem metric_triclinic (hc : Nat.card G = 1) : MetricCommutes G A := by
  intro g v
  have hs := (Nat.card_eq_one_iff_unique.mp hc).1
  rw [hs.elim g 1]
  rfl

theorem metric_orthorhombic [Finite G] (h3 : finrank ℝ E = 3)
    (hd : ∀ g : G, parity g.val = 1) (hc : Nat.card G = 4)
    (htwo : ∀ x : Pole G, Nat.card (MulAction.stabilizer G x) = 2) :
    ∃ p : Fin 3 → Pole G, (∀ i j, i ≠ j → ⟪(p j).val,(p i).val⟫ = 0) ∧
      (∀ y : Pole G, ∃ i, y.val = (p i).val ∨ y.val = -(p i).val) ∧
      ∀ B : E →ₗ[ℝ] E, B.IsSymmetric →
        (MetricCommutes G B ↔ ∀ i, ∃ a : ℝ, B (p i).val = a • (p i).val) := by
  classical
  letI := Fintype.ofFinite G
  have hi : Fintype.card {g : G // g ≠ 1} = 3 := by
    rw [Nat.card_eq_fintype_card] at hc
    rw [Fintype.card_subtype_compl (fun g : G => g = 1),Fintype.card_subtype_eq]
    omega
  let e := (Fintype.equivFinOfCardEq hi).symm
  choose u hu hf hp using fun i : Fin 3 =>
    fixed_pair h3 (e i).val.val (hd _) (fun h => (e i).property (Subtype.ext h))
  let p : Fin 3 → Pole G := fun i => ⟨u i,hu i,(e i).val,(e i).property,hf i⟩
  have hall (y : Pole G) : ∃ i, y.val = (p i).val ∨ y.val = -(p i).val := by
    obtain ⟨g,hg,hy⟩ := y.property.2
    obtain ⟨i,he⟩ := e.surjective ⟨g,hg⟩
    exact ⟨i,hp i y.val y.property.1 (by rw [he]; exact hy)⟩
  refine ⟨p,?_,hall,?_⟩
  · intro i j h
    have hne : (e i).val.val (p j).val ≠ (p j).val := by
      intro hx
      let S := MulAction.stabilizer G (p j)
      let a : S := ⟨(e i).val,Subtype.ext hx⟩
      let b : S := ⟨(e j).val,Subtype.ext (hf j)⟩
      have ht := (Nat.card_eq_two_iff' (1:S)).mp (htwo (p j))
      have he : a = b := ht.unique (fun h => (e i).property (congrArg Subtype.val h))
        (fun h => (e j).property (congrArg Subtype.val h))
      exact h (e.injective (Subtype.ext (congrArg (fun t : S => t.val) he)))
    have hh : (e i).val.val (p i).val = (p i).val := hf i
    refine twofold_orthogonal G h3 hd htwo (p i) (p j) ?_ ?_
    · intro he
      exact hne (by rw [he,hh])
    · intro he
      exact hne (by rw [he,map_neg,hh])
  · intro B hB
    rw [metric_twofold_iff G h3 hd hB htwo]
    refine ⟨fun h i => h (p i),?_⟩
    intro h y
    obtain ⟨i,he⟩ := hall y
    obtain ⟨a,ha⟩ := h i
    exact ⟨a,by rcases he with he | he <;> simp [he,ha]⟩

omit [FiniteDimensional ℝ E] in
private theorem stabilizer_bound {r : ℕ} (hr : Largest G (Pole G) r) (x : Pole G) :
    Nat.card (MulAction.stabilizer G x) ≤ r := by
  let i : Orbits G (Pole G) := Quotient.mk _ x
  have ho : MulAction.orbitRel G (Pole G) i.out x := Quotient.exact (Quotient.out_eq i)
  have he := Nat.card_congr (MulAction.stabilizerEquivStabilizerOfOrbitRel ho).toEquiv
  exact he.symm.trans_le (hr.2 (.inr ⟨i,rfl⟩))

omit [FiniteDimensional ℝ E] in
private theorem peak_pole {r : ℕ} (hr : Largest G (Pole G) r) (h : 2 ≤ r) :
    ∃ x : Pole G, Nat.card (MulAction.stabilizer G x) = r := by
  rcases hr.1 with he | ⟨i,hi⟩
  · change r = 1 at he
    omega
  · exact ⟨i.out,hi⟩

private theorem common_axis (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (x y : Pole G) (g : G) (hg : g ≠ 1) (hx : g.val x.val = x.val) (hy : g.val y.val = y.val) :
    y.val = x.val ∨ y.val = -x.val := by
  let p : axis g.val := ⟨x.val,mem_axis.mpr hx⟩
  have hp : p ≠ 0 := fun e => pole_ne_zero G x (congrArg Subtype.val e)
  have hr := fixed_rank h3 g.val (hd g) (fun e => hg (Subtype.ext e))
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' p hp).mp hr ⟨_,mem_axis.mpr hy⟩
  exact sign_on_line (pole_ne_zero G x) (y.property.1.trans x.property.1.symm)
    (mem_span_singleton.mpr ⟨a,congrArg Subtype.val ha⟩)

theorem small_index_pair [Finite G] (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (x : Pole G) (h : Nat.card G ≤ 2 * Nat.card (MulAction.stabilizer G x)) :
    ∀ g : G, g.val x.val = x.val ∨ g.val x.val = -x.val := by
  let S := MulAction.stabilizer G x
  have hi : S.index ≤ 2 := (Nat.le_of_mul_le_mul_right (S.index_mul_card.trans_le h) Nat.card_pos)
  have hi' : 0 < S.index := by
    by_contra! hn
    have hh := S.index_mul_card
    rw [Nat.eq_zero_of_le_zero hn,zero_mul] at hh
    exact Nat.card_pos.ne hh
  have hn : S.Normal := by
    rcases (show S.index = 1 ∨ S.index = 2 by omega) with he | he
    · rw [Subgroup.index_eq_one.mp he]
      infer_instance
    · exact Subgroup.normal_of_index_eq_two he
  intro g
  obtain ⟨f,hf,hx⟩ := x.property.2
  have hm : f ∈ S := Subtype.ext hx
  have he : g⁻¹ * f * g ∈ S := by simpa using hn.conj_mem f hm g⁻¹
  have hf' : g.val.symm (f.val (g.val x.val)) = x.val :=
    congrArg (fun p : Pole G => p.val) (MulAction.mem_stabilizer_iff.mp he)
  have hf'' : f.val (g.val x.val) = g.val x.val := by
    apply g.val.symm.injective
    rw [hf', g.val.symm_apply_apply]
  exact common_axis G h3 hd x (g • x) f hf hx hf''

theorem unique_high_pair (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (x : Pole G) (hp : ∀ g : G, g.val x.val = x.val ∨ g.val x.val = -x.val)
    (y : Pole G) (hy : 3 ≤ Nat.card (MulAction.stabilizer G y)) :
    y.val = x.val ∨ y.val = -x.val := by
  classical
  by_contra hn
  let S := MulAction.stabilizer G y
  let f : S → Bool := fun g => decide (g.val.val x.val = x.val)
  have hi : Function.Injective f := by
    intro g k h
    have eq : g.val.val x.val = x.val ↔ k.val.val x.val = x.val := by
      simpa only [f,decide_eq_decide] using h
    have he : g.val.val x.val = k.val.val x.val := by
      by_cases hg : g.val.val x.val = x.val
      · exact hg.trans (eq.mp hg).symm
      · exact ((hp g.val).resolve_left hg).trans ((hp k.val).resolve_left (mt eq.mpr hg)).symm
    have hfix : (k⁻¹ * g).val.val x.val = x.val := by
      change k.val.val.symm (g.val.val x.val) = x.val
      rw [he,k.val.val.symm_apply_apply]
    by_contra hne
    have hne' : (k⁻¹ * g).val ≠ 1 := fun e =>
      hne (inv_mul_eq_one.mp (show k⁻¹ * g = 1 from Subtype.ext e)).symm
    exact hn (common_axis G h3 hd x y _ hne' hfix
      (congrArg (fun p : Pole G => p.val) (MulAction.mem_stabilizer_iff.mp (k⁻¹ * g).property)))
  have hc : Nat.card S ≤ 2 := by simpa using Nat.card_le_card_of_injective f hi
  exact absurd (hy.trans hc) (by decide)

omit [FiniteDimensional ℝ E] in
theorem large_index_pair (x : Pole G) (h : 2 * Nat.card (MulAction.stabilizer G x) < Nat.card G) :
    ∃ y : Pole G, y.val ≠ x.val ∧ y.val ≠ -x.val ∧
      Nat.card (MulAction.stabilizer G y) = Nat.card (MulAction.stabilizer G x) := by
  classical
  let O := MulAction.orbit G x
  have hc : 2 < Nat.card O := by
    have he := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x)
    rw [Nat.card_prod] at he
    by_contra! hn
    exact h.not_ge (he.symm.trans_le (Nat.mul_le_mul_right _ hn))
  by_contra hn
  have hp (p : O) : p.val.val = x.val ∨ p.val.val = -x.val := by
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp p.property
    by_cases h₁ : p.val.val = x.val
    · exact .inl h₁
    right
    by_contra h₂
    exact hn ⟨p.val,h₁,h₂,(Nat.card_congr (MulAction.stabilizerEquivStabilizer hg.symm).toEquiv).symm⟩
  let f : O → Bool := fun p => decide (p.val.val = x.val)
  have hi : Function.Injective f := by
    intro p q e
    have eq : p.val.val = x.val ↔ q.val.val = x.val := by
      simpa only [f,decide_eq_decide] using e
    apply Subtype.ext
    apply Subtype.ext
    by_cases he : p.val.val = x.val
    · exact he.trans (eq.mp he).symm
    · exact ((hp p).resolve_left he).trans ((hp q).resolve_left (mt eq.mpr he)).symm
  exact hc.not_ge (by simpa using Nat.card_le_card_of_injective f hi)

def AxialSystem (k : ℕ) : Prop :=
  let R := projection G
  ∃ x : Pole R, Nat.card (MulAction.stabilizer R x) = k ∧
    (∀ g : R, g.val x.val = x.val ∨ g.val x.val = -x.val) ∧
    (∀ y : Pole R, 3 ≤ Nat.card (MulAction.stabilizer R y) → y.val = x.val ∨ y.val = -x.val) ∧
    ∀ B : E →ₗ[ℝ] E, B.IsSymmetric → (MetricCommutes G B ↔ AxialMetric B x.val)

def MetricSystem : System → Prop
  | .triclinic => Nat.card (projection G) = 1 ∧ ∀ B : E →ₗ[ℝ] E, MetricCommutes G B
  | .monoclinic =>
      Nat.card (projection G) = 2 ∧ ∃ x : Pole (projection G),
        ∀ B : E →ₗ[ℝ] E, B.IsSymmetric → (MetricCommutes G B ↔ ∃ a : ℝ, B x.val = a • x.val)
  | .orthorhombic =>
      let R := projection G
      Nat.card R = 4 ∧ (∀ x : Pole R, Nat.card (MulAction.stabilizer R x) = 2) ∧
      ∃ p : Fin 3 → Pole R, (∀ i j, i ≠ j → ⟪(p j).val,(p i).val⟫ = 0) ∧
        (∀ y : Pole R, ∃ i, y.val = (p i).val ∨ y.val = -(p i).val) ∧
        ∀ B : E →ₗ[ℝ] E, B.IsSymmetric →
          (MetricCommutes G B ↔ ∀ i, ∃ a : ℝ, B (p i).val = a • (p i).val)
  | .tetragonal => AxialSystem G 4
  | .trigonal => AxialSystem G 3
  | .hexagonal => AxialSystem G 6
  | .cubic =>
      let R := projection G
      ∃ x y : Pole R, y.val ≠ x.val ∧ y.val ≠ -x.val ∧
        3 ≤ Nat.card (MulAction.stabilizer R x) ∧ 3 ≤ Nat.card (MulAction.stabilizer R y) ∧
        ∀ B : E →ₗ[ℝ] E, B.IsSymmetric → (MetricCommutes G B ↔ ScalarMetric B)

theorem assigned_metric [Finite G] (h3 : finrank ℝ E = 3) (hl : Crystallographic G)
    {p : Code} (hp : Assigned G p) : MetricSystem G (system p) := by
  let R := projection G
  letI : Finite R := projection_finite G
  have hd : ∀ g : R, parity g.val = 1 := fun g => projection_proper h3 G _ g.property
  obtain ⟨hn,hm,_⟩ := hp
  obtain ⟨r,hr,ht,_⟩ := rotation_data R h3 hd ((projection_lattice G).mpr hl)
  have he : p.2.1 = r := hm.unique hr
  have h₁ : r = 1 → Nat.card R = 1 := by rcases ht.2 with h | h | h <;> omega
  have h₂ : r = 2 → Nat.card R = 2 ∨ Nat.card R = 4 := by rcases ht.2 with h | h | h <;> omega
  have ha := (allowed_iff r).mp ht.1
  unfold system
  rw [hn,he]
  change MetricSystem G (if 2 * r < Nat.card R then _ else _)
  split
  · rename_i h
    have hh : 3 ≤ r := by omega
    obtain ⟨x,hx⟩ := peak_pole R hr (by omega)
    obtain ⟨y,hxy,hneg,hy⟩ := large_index_pair R x (by rw [hx]; exact h)
    have hsx := hh.trans hx.ge
    have hsy := hsx.trans hy.ge
    refine ⟨x,y,hxy,hneg,hsx,hsy,fun B hB => ?_⟩
    exact (metric_projection G).trans (metric_scalar_iff R h3 hd hB x y hxy hneg hsx hsy)
  rename_i h
  split
  · rename_i h1
    exact ⟨h₁ h1,fun B => (metric_projection G).mpr (metric_triclinic R (h₁ h1))⟩
  rename_i h1
  split
  · rename_i h2
    split
    · rename_i hc
      obtain ⟨x,_⟩ := peak_pole R hr (by omega)
      exact ⟨hc,x,fun B hB =>
        (metric_projection G).trans (metric_monoclinic_iff R h3 hd hB hc x)⟩
    · rename_i hc
      have ht2 (x : Pole R) : Nat.card (MulAction.stabilizer R x) = 2 :=
        le_antisymm ((stabilizer_bound R hr x).trans h2.le) (pole_stab R x)
      obtain ⟨q,hq,hy,hb⟩ := metric_orthorhombic R h3 hd ((h₂ h2).resolve_left hc) ht2
      exact ⟨(h₂ h2).resolve_left hc,ht2,q,hq,hy,fun B hB => (metric_projection G).trans (hb B hB)⟩
  rename_i h2
  have hh : 3 ≤ r := by omega
  have ax : AxialSystem G r := by
    obtain ⟨x,hx⟩ := peak_pole R hr (by omega)
    have hs := small_index_pair R h3 hd x (by rw [hx]; exact le_of_not_gt h)
    exact ⟨x,hx,hs,unique_high_pair R h3 hd x hs,fun B hB =>
      (metric_projection G).trans (metric_axial_iff R h3 hd hB x (hh.trans hx.ge) hs)⟩
  split
  · rename_i h3'
    rw [h3'] at ax
    exact ax
  split
  · rename_i h4
    rw [h4] at ax
    exact ax
  · have h6 : r = 6 := by omega
    rw [h6] at ax
    exact ax

omit [FiniteDimensional ℝ E] in
private theorem axial_order {r k : ℕ} (h : Largest G (Pole G) r)
    (x : Pole G) (hk : Nat.card (MulAction.stabilizer G x) = k) (h3 : 3 ≤ k)
    (hu : ∀ y : Pole G, 3 ≤ Nat.card (MulAction.stabilizer G y) →
      y.val = x.val ∨ y.val = -x.val) : r = k ∧ Nat.card G ≤ 2*k := by
  have hc : Nat.card G ≤ 2*k := by
    by_contra! ht
    obtain ⟨y,hxy,hn,he⟩ := large_index_pair G x (by rw [hk]; exact ht)
    exact hn ((hu y (by omega)).resolve_left hxy)
  have hr := stabilizer_bound G h x
  obtain ⟨y,hy⟩ := peak_pole G h (by omega)
  have he : MulAction.stabilizer G y = MulAction.stabilizer G x := by
    ext g
    rw [MulAction.mem_stabilizer_iff,MulAction.mem_stabilizer_iff,← Subtype.val_inj,← Subtype.val_inj]
    change g.val y.val = y.val ↔ g.val x.val = x.val
    rcases hu y (by omega) with e | e <;> simp [e]
  exact ⟨by rw [← hy,he,hk],hc⟩

theorem assigned_metric_iff [Finite G] (h3 : finrank ℝ E = 3) (hl : Crystallographic G)
    {p : Code} (hp : Assigned G p) (s : System) : MetricSystem G s ↔ system p = s := by
  refine ⟨?_,fun he => by rw [← he]; exact assigned_metric G h3 hl hp⟩
  intro hs
  let R := projection G
  letI : Finite R := projection_finite G
  have hd : ∀ g : R, parity g.val = 1 := fun g => projection_proper h3 G _ g.property
  obtain ⟨hn,hr,_⟩ := hp
  have hm : 1 ≤ p.2.1 := hr.2 (.inl rfl)
  have hu : p.2.1 ≤ Nat.card R := by
    rcases hr.1 with h | ⟨i,hi⟩
    · change p.2.1 = 1 at h
      rw [h]
      exact Nat.card_pos
    · rw [← hi]
      exact Subgroup.card_le_card_group _
  unfold system
  rw [hn]
  cases s with
  | triclinic =>
    obtain ⟨hc,_⟩ := hs
    have he : p.2.1 = 1 := le_antisymm (hu.trans hc.le) hm
    simp [hc,he]
  | monoclinic =>
    obtain ⟨hc,x,_⟩ := hs
    have hb := (pole_stab R x).trans (stabilizer_bound R hr x)
    have he : p.2.1 = 2 := le_antisymm (hu.trans hc.le) hb
    simp [hc,he]
  | orthorhombic =>
    obtain ⟨hc,ht,q,_⟩ := hs
    have hb := (pole_stab R (q 0)).trans (stabilizer_bound R hr (q 0))
    obtain ⟨x,hx⟩ := peak_pole R hr hb
    have he : p.2.1 = 2 := hx.symm.trans (ht x)
    simp [hc,he]
  | trigonal =>
    obtain ⟨x,hx,_,hu',_⟩ := hs
    obtain ⟨he,hc⟩ := axial_order R hr x hx (by decide) hu'
    rw [he,if_neg (not_lt.mpr hc)]
    simp
  | tetragonal =>
    obtain ⟨x,hx,_,hu',_⟩ := hs
    obtain ⟨he,hc⟩ := axial_order R hr x hx (by decide) hu'
    rw [he,if_neg (not_lt.mpr hc)]
    simp
  | hexagonal =>
    obtain ⟨x,hx,_,hu',_⟩ := hs
    obtain ⟨he,hc⟩ := axial_order R hr x hx (by decide) hu'
    rw [he,if_neg (not_lt.mpr hc)]
    simp
  | cubic =>
    obtain ⟨x,y,hxy,hn',hx,hy,_⟩ := hs
    have hb := hx.trans (stabilizer_bound R hr x)
    have h : 2*p.2.1 < Nat.card R := by
      by_contra! ht
      obtain ⟨z,hz⟩ := peak_pole R hr (by omega)
      have hpair := small_index_pair R h3 hd z (by rw [hz]; exact ht)
      have hf := unique_high_pair R h3 hd z hpair
      rcases hf x hx with ex | ex <;> rcases hf y hy with ey | ey <;>
        simp [ex,ey] at hxy hn'
    rw [if_pos h]

theorem invariant_form (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hs : ∀ v w, B v w = B w v) :
    ∃ A : E →ₗ[ℝ] E, A.IsSymmetric ∧ (∀ v w, ⟪A v,w⟫ = B v w) ∧
      (MetricCommutes G A ↔ ∀ (g : G) (v w : E), B (g.val v) (g.val w) = B v w) := by
  let f := fun v => (InnerProductSpace.toDual ℝ E).symm (B v).toContinuousLinearMap
  have h (v w : E) : ⟪f v,w⟫ = B v w := InnerProductSpace.toDual_symm_apply
  let A : E →ₗ[ℝ] E := {
    toFun := f
    map_add' := by
      intro u v
      apply ext_inner_right ℝ
      intro w
      simp only [inner_add_left,h,map_add,LinearMap.add_apply]
    map_smul' := by
      intro c v
      apply ext_inner_right ℝ
      intro w
      change ⟪f (c • v),w⟫ = ⟪c • f v,w⟫
      simp only [real_inner_smul_left,h,map_smul,LinearMap.smul_apply,smul_eq_mul] }
  have ha : ∀ v w, ⟪A v,w⟫ = B v w := h
  refine ⟨A,?_,ha,?_⟩
  · intro v w
    rw [real_inner_comm (A w) v, ha, ha, hs v w]
  · rw [metric_iff]
    simp_rw [ha]

end InvariantForms

end PoleGeometry

namespace PoleGeometry
open Module Submodule Finset MulAction
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (G : Subgroup (Motion E))

section Exceptional
open MulAction
variable {H X : Type*} [Group H] [MulAction H X]

theorem small_kernel [Finite H] [Finite X]
    (hfix : ∀ g : H, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (e : Fin 3 ≃ Orbits H X) (h₀ : ord H X (e 0) = 2) (h₁ : ord H X (e 1) = 3)
    {m : ℕ} (cases3 : (ord H X (e 2) = 3 ∧ Nat.card H = 12 ∧ m = 3) ∨
      (ord H X (e 2) = 4 ∧ Nat.card H = 24 ∧ m = 6) ∨
      (ord H X (e 2) = 5 ∧ Nat.card H = 60 ∧ m = 12))
    (K : Subgroup H) [K.Normal] (hk : Nat.card K ∣ m) : K = ⊥ := by
  classical
  letI := Fintype.ofFinite (Orbits H X)
  have he := count_normal hfix K
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e (size H X), Fin.sum_univ_three,
    Fin.sum_univ_three] at he
  have p₀ := product H X (e 0)
  have p₁ := product H X (e 1)
  have p₂ := product H X (e 2)
  rw [h₀] at p₀
  rw [h₁] at p₁
  have d₀ := (component_dvd K (e 0)).1
  have d₁ := (component_dvd K (e 1)).1
  have d₂ := (component_dvd K (e 2)).1
  rw [h₀, Nat.dvd_prime Nat.prime_two] at d₀
  rw [h₁, Nat.dvd_prime Nat.prime_three] at d₁
  have hkpos : 0 < Nat.card K := Nat.card_pos
  have hd : 0 < component K (e 2) := Nat.card_pos
  apply Subgroup.eq_bot_of_card_eq
  rcases cases3 with ⟨h₂, hn, rfl⟩ | ⟨h₂, hn, rfl⟩ | ⟨h₂, hn, rfl⟩
  · rw [h₂] at p₂
    have := Nat.le_of_dvd (by decide : 0 < 3) hk
    rw [show size H X (e 0) = 6 by omega,show size H X (e 1) = 4 by omega,
        show size H X (e 2) = 4 by omega] at he
    rw [h₂, Nat.dvd_prime Nat.prime_three] at d₂
    omega
  · rw [h₂] at p₂
    have := Nat.le_of_dvd (by decide : 0 < 6) hk
    have h4 : Nat.card K ≠ 4 := by intro h; rw [h] at hk; norm_num at hk
    rw [show size H X (e 0) = 12 by omega,show size H X (e 1) = 8 by omega,
        show size H X (e 2) = 6 by omega] at he
    omega
  · rw [h₂] at p₂
    have := Nat.le_of_dvd (by decide : 0 < 12) hk
    rw [show size H X (e 0) = 30 by omega,show size H X (e 1) = 20 by omega,
        show size H X (e 2) = 12 by omega] at he
    rw [h₂, Nat.dvd_prime (by decide : Nat.Prime 5)] at d₂
    omega

theorem faithful_cosets [Finite H] {m n : ℕ} (S : Subgroup H) (hs : Nat.card S = m)
    (hi : S.index = n) (hn : ∀ K : Subgroup H, K.Normal → Nat.card K ∣ m → K = ⊥) :
    ∃ φ : H →* Equiv.Perm (Fin n), Function.Injective φ := by
  let ρ := MulAction.toPermHom H (H ⧸ S)
  let e := Finite.equivFinOfCardEq ((Subgroup.index_eq_card S).symm.trans hi)
  refine ⟨e.permCongrHom.toMonoidHom.comp ρ, e.permCongrHom.injective.comp ?_⟩
  apply (MonoidHom.ker_eq_bot_iff ρ).mp
  apply hn _ (inferInstance : ρ.ker.Normal)
  rw [← hs]
  apply Subgroup.card_dvd_of_le
  intro g hg
  have he : (↑g : H ⧸ S) = ↑(1 : H) := by
    have ht := Equiv.congr_fun (MonoidHom.mem_ker.mp hg) (↑(1 : H) : H ⧸ S)
    change (↑(g * 1) : H ⧸ S) = ↑(1 : H) at ht
    rwa [mul_one] at ht
  have := QuotientGroup.eq.mp he.symm
  simpa using this

theorem image_alt [Finite H] {n : ℕ} (f : H →* Equiv.Perm (Fin n)) (hf : Function.Injective f)
    (hc : 2 * Nat.card H = n.factorial) : Nonempty (H ≃* alternatingGroup (Fin n)) := by
  have hi := f.range.index_mul_card
  rw [Nat.card_perm, Nat.card_fin, ← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, ← hc] at hi
  have h2 := Nat.eq_of_mul_eq_mul_right Nat.card_pos hi
  exact ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr
    (Equiv.Perm.eq_alternatingGroup_of_index_eq_two h2))⟩

theorem image_perm {n : ℕ} (f : H →* Equiv.Perm (Fin n)) (hf : Function.Injective f)
    (hc : Nat.card H = n.factorial) : Nonempty (H ≃* Equiv.Perm (Fin n)) := by
  have ht : f.range = ⊤ := f.range.eq_top_of_card_eq (by
    rw [Nat.card_perm, Nat.card_fin, ← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, hc])
  exact ⟨MulEquiv.ofBijective f ⟨hf, MonoidHom.range_eq_top.mp ht⟩⟩

theorem orbit_ord (e : Fin 3 ≃ Orbits H X) (x : X) :
    ∃ i, x ∈ orbit H (e i).out ∧ Nat.card (stabilizer H x) = ord H X (e i) := by
  obtain ⟨i, hi⟩ := e.surjective (Quotient.mk _ x)
  have hr : orbitRel H X x (e i).out := Quotient.exact (by
    rw [Quotient.out_eq]
    exact hi.symm)
  exact ⟨i, orbitRel_apply.mp hr, Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel hr).toEquiv⟩

theorem norm_iff (x : X) (g : H) :
    g ∈ (stabilizer H x).normalizer ↔ stabilizer H (g • x) = stabilizer H x := by
  rw [Subgroup.mem_normalizer_iff]
  have ht (k : H) : g * k * g⁻¹ ∈ stabilizer H (g • x) ↔ k ∈ stabilizer H x := by
    rw [mem_stabilizer_iff, mul_smul, inv_smul_smul, mul_smul,
      (MulAction.injective g).eq_iff, mem_stabilizer_iff]
  constructor
  · intro hh
    ext y
    obtain ⟨k, rfl⟩ := (MulAut.conj g).surjective y
    exact (ht k).trans (hh k)
  · intro hh k
    rw [hh] at ht
    exact (ht k).symm

theorem tetrahedral [Finite H] [Finite X]
    (hfix : ∀ g : H, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (e : Fin 3 ≃ Orbits H X) (h₀ : ord H X (e 0) = 2) (h₁ : ord H X (e 1) = 3)
    (h₂ : ord H X (e 2) = 3) (hn : Nat.card H = 12) :
    Nonempty (H ≃* alternatingGroup (Fin 4)) := by
  let S := stabilizer H (e 1).out
  have hs : Nat.card S = 3 := h₁
  have hi : S.index = 4 := by
    have h := S.index_mul_card
    rw [hs, hn] at h
    omega
  obtain ⟨f, hf⟩ := faithful_cosets S hs hi fun K _ =>
    small_kernel hfix e h₀ h₁ (.inl ⟨h₂, hn, rfl⟩) K
  exact image_alt f hf (by rw [hn]; decide)

end Exceptional

section Pairs
open MulAction

theorem pair_stabilizer (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    {a : G} (hne : a ≠ 1) {x y : Pole G} (hx : a ∈ stabilizer G x)
    (hy : a ∈ stabilizer G y) : stabilizer G x = stabilizer G y := by
  obtain ⟨v, _, _, hv⟩ := fixed_pair h3 a.val (hd a) (fun h => hne (Subtype.ext h))
  ext b
  rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff, Subtype.ext_iff]
  change b.val x.val = x.val ↔ b.val y.val = y.val
  rcases hv _ x.property.1 (congrArg (fun z : Pole G => z.val) (mem_stabilizer_iff.mp hx)) with h | h <;>
    rcases hv _ y.property.1 (congrArg (fun z : Pole G => z.val) (mem_stabilizer_iff.mp hy)) with j | j <;>
    simp [h,j]

theorem normalizer_card (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (x : Pole G) (hu : ∀ y : Pole G,
      Nat.card (stabilizer G y) = Nat.card (stabilizer G x) → y ∈ orbit G x) :
    Nat.card (stabilizer G x).normalizer = 2 * Nat.card (stabilizer G x) := by
  obtain ⟨a, ha, hx⟩ := x.property.2
  have hxm : a ∈ stabilizer G x := mem_stabilizer_iff.mpr (Subtype.ext hx)
  let S := stabilizer G x
  have he : orbit S.normalizer x = fixedBy (Pole G) a := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      change a ∈ stabilizer G (g.val • x)
      rwa [(norm_iff x g.val).mp g.property]
    · intro hy
      have ht := pair_stabilizer G h3 hd ha hy hxm
      obtain ⟨g, rfl⟩ := hu y (by rw [ht])
      exact ⟨⟨g, (norm_iff x g).mpr ht⟩, rfl⟩
  have hc : Nat.card (stabilizer S.normalizer x) = Nat.card S :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (Subgroup.le_normalizer : S ≤ S.normalizer)).toEquiv
  rw [← Nat.card_congr (orbitProdStabilizerEquivGroup S.normalizer x), Nat.card_prod,
    he, pole_fixed G h3 hd a ha, hc]

theorem octahedral [Finite G] (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (e : Fin 3 ≃ Orbits G (Pole G)) (h₀ : ord G (Pole G) (e 0) = 2)
    (h₁ : ord G (Pole G) (e 1) = 3) (h₂ : ord G (Pole G) (e 2) = 4)
    (hn : Nat.card G = 24) : Nonempty (G ≃* Equiv.Perm (Fin 4)) := by
  letI := pole_finite G h3 hd
  let S := (stabilizer G (e 1).out).normalizer
  have hs : Nat.card S = 6 := by
    unfold S
    rw [normalizer_card G h3 hd _ ?_, show Nat.card (stabilizer G (e 1).out) = 3 from h₁]
    intro y hy
    obtain ⟨i, hi, he⟩ := orbit_ord e y
    have : ord G (Pole G) (e i) = 3 := he.symm.trans (hy.trans h₁)
    have hie : i = 1 := by fin_cases i <;> simp at this ⊢ <;> omega
    rwa [← hie]
  have hi : S.index = 4 := by
    have h := S.index_mul_card
    rw [hs, hn] at h
    omega
  obtain ⟨f, hf⟩ := faithful_cosets S hs hi fun K _ =>
    small_kernel (pole_fixed G h3 hd) e h₀ h₁ (.inr (.inl ⟨h₂, hn, rfl⟩)) K
  exact image_perm f hf (by rw [hn]; decide)

end Pairs

section Family
open MulAction
variable {H X : Type*} [Group H] [MulAction H X]

theorem cyclic_pole [Finite G] (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (x : Pole G) : IsCyclic (stabilizer G x) := by
  let S := stabilizer G x
  let L := S.map G.subtype
  let e := S.equivMapOfInjective G.subtype Subtype.val_injective
  letI : Finite L := Finite.of_equiv S e.toEquiv
  have ht : IsCyclic L := by
    apply isCyclic_axis L h3 x.val
    · intro h
      have hh := x.property.1
      simp [h] at hh
    · rintro ⟨_, g, hg, rfl⟩
      exact congrArg (fun z : Pole G => z.val) (mem_stabilizer_iff.mp hg)
    · rintro ⟨_, g, _, rfl⟩ hg
      exact fixed_rank h3 g.val (hd g) (fun he => hg (Subtype.ext he))
  exact (e.isCyclic).mpr ht

theorem cyclic_all [Finite G] (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (x : Pole G) (hx : Nat.card (stabilizer G x) = Nat.card G) : IsCyclic G := by
  have hc := cyclic_pole G h3 hd x
  rw [(stabilizer G x).eq_top_of_card_eq hx] at hc
  exact (Subgroup.topEquiv.isCyclic).mp hc

theorem order_dvd_stab (g : H) (S : Subgroup H) (hg : g ∈ S) : orderOf g ∣ Nat.card S := by
  rw [← Nat.card_zpowers]
  exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hg)

theorem dihedral_iso [Finite H] (K : Subgroup H) (hi : K.index = 2)
    (hc : IsCyclic K) (hh : ∀ g : H, g ∉ K → g ^ 2 = 1) :
    Nonempty (H ≃* DihedralGroup (Nat.card K)) := by
  let n := Nat.card K
  letI : NeZero n := ⟨ne_of_gt Nat.card_pos⟩
  have hne : K ≠ ⊤ := by intro e; rw [e] at hi; simp at hi
  obtain ⟨s, hs⟩ : ∃ s : H, s ∉ K := by
    by_contra! h
    exact hne (top_unique fun a _ => h a)
  let e := zmodCyclicMulEquiv hc
  let a : ZMod n → H := fun i => (e (Multiplicative.ofAdd i)).val
  have am (i : ZMod n) : a i ∈ K := (e _).property
  have ap (i j : ZMod n) : a (i + j) = a i * a j :=
    congrArg Subtype.val (map_mul e (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))
  have an (i : ZMod n) : a (-i) = (a i)⁻¹ :=
    congrArg Subtype.val (map_inv e (Multiplicative.ofAdd i))
  have ainj : Function.Injective a :=
    Subtype.val_injective.comp (e.injective.comp Multiplicative.ofAdd.injective)
  have ain (i : ZMod n) : s * a i ∉ K := fun h => hs ((K.mul_mem_cancel_right (am i)).mp h)
  have sne := hh s hs
  have ax (i : ZMod n) : a i * s = s * (a i)⁻¹ := by
    have h := hh _ (ain i)
    rw [sq] at h sne
    apply mul_left_cancel (a := s)
    rw [← mul_assoc s s, sne, one_mul, ← mul_assoc, ← mul_eq_one_iff_eq_inv]
    rwa [mul_assoc (s * a i)]
  let f : DihedralGroup n → H
    | .r i => a i
    | .sr i => s * a i
  have mul (x y : DihedralGroup n) : f (x * y) = f x * f y := by
    cases x with
    | r i =>
      cases y with
      | r j => exact ap i j
      | sr j =>
        change s * a (j - i) = a i * (s * a j)
        rw [sub_eq_neg_add, ap, an, ← mul_assoc, ← ax, mul_assoc]
    | sr i =>
      cases y with
      | r j =>
        change s * a (i + j) = s * a i * a j
        rw [ap, mul_assoc]
      | sr j =>
        change a (j - i) = s * a i * (s * a j)
        rw [sub_eq_neg_add, ap, an, mul_assoc, ← mul_assoc (a i), ax, ← mul_assoc, ← mul_assoc]
        simp [← sq, sne]
  have inj : Function.Injective f := by
    rintro (i | i) (j | j) h
    · exact congrArg _ (ainj h)
    · change a i = s * a j at h
      exact (ain j (h ▸ am i)).elim
    · change s * a i = a j at h
      exact (ain i (h.symm ▸ am j)).elim
    · exact congrArg _ (ainj (mul_left_cancel (a := s) h))
  have card : Nat.card (DihedralGroup n) = Nat.card H := by
    rw [DihedralGroup.nat_card, ← K.index_mul_card, hi]
  let φ : DihedralGroup n →* H :=
    { toFun := f
      map_one' := congrArg Subtype.val (map_one e)
      map_mul' := mul }
  have hiφ : Function.Injective φ := inj
  have ht : φ.range = ⊤ := φ.range.eq_top_of_card_eq
    ((Nat.card_congr (MonoidHom.ofInjective hiφ).toEquiv).symm.trans card)
  exact ⟨(MulEquiv.ofBijective φ ⟨hiφ, MonoidHom.range_eq_top.mp ht⟩).symm⟩

theorem dihedral [Finite H]
    (hfix : ∀ g : H, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (e : Fin 3 ≃ Orbits H X) (h₀ : ord H X (e 0) = 2) (h₁ : ord H X (e 1) = 2)
    (hn : Nat.card H = 2 * ord H X (e 2))
    (hc : IsCyclic (stabilizer H (e 2).out)) :
    Nonempty (H ≃* DihedralGroup (ord H X (e 2))) := by
  let K := stabilizer H (e 2).out
  have hi : K.index = 2 :=
    Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := K)) (K.index_mul_card.trans hn)
  letI hk := Subgroup.normal_of_index_eq_two hi
  apply dihedral_iso K hi hc
  intro g hg
  have hne : g ≠ 1 := fun h => hg (h.symm ▸ K.one_mem)
  obtain ⟨x, hx⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (fixedBy X g) by
    rw [hfix g hne]; decide)).1.some
  obtain ⟨i, hi, he⟩ := orbit_ord e x
  have hgi := order_dvd_stab g (stabilizer H x) hx
  rw [he] at hgi
  fin_cases i
  · exact orderOf_dvd_iff_pow_eq_one.mp (h₀ ▸ hgi)
  · exact orderOf_dvd_iff_pow_eq_one.mp (h₁ ▸ hgi)
  · obtain ⟨b, hb⟩ := hi
    have hbx : b • (e 2).out = x := hb
    have hm : b⁻¹ * g * b ∈ K := by
      change (b⁻¹ * g * b) • (e 2).out = (e 2).out
      rw [mul_smul, hbx, mul_smul, mem_fixedBy.mp hx, ← hbx, inv_smul_smul]
    have ht := hk.conj_mem _ hm b
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] at ht
    exact (hg ht).elim
end Family

end PoleGeometry

namespace PoleGeometry
open Module Submodule Finset MulAction
open scoped RealInnerProductSpace

section Extrema
variable {H J X : Type*} [Group H] [Group J] [MulAction H X]

def Peak (K : Subgroup H) (u : ℕ) : Prop :=
  IsGreatest (orderOf '' {g : H | g ∉ K}) u

def Highest (H : Type*) [Group H] (r : ℕ) : Prop :=
  IsGreatest (Set.range (orderOf : H → ℕ)) r

theorem generator_ord [Finite H] (S : Subgroup H) (hc : IsCyclic S) :
    ∃ g : H, g ∈ S ∧ orderOf g = Nat.card S ∧
      ∀ K : Subgroup H, g ∈ K ↔ S ≤ K := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := S)
  have he : orderOf a.val = Nat.card S := by rw [Subgroup.orderOf_coe,ha]
  have ht : Subgroup.zpowers a.val = S :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr a.property) (by rw [Nat.card_zpowers,he])
  refine ⟨a.val,a.property,he,fun K => ?_⟩
  rw [← Subgroup.zpowers_le, ht]

theorem ord_above [Finite H] (hfix : ∀ g : H, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (g : H) (hg : g ≠ 1) :
    ∃ i : Orbits H X, orderOf g ≤ ord H X i ∧
      ∀ K : Subgroup H, K.Normal → g ∉ K → dropped K i = 1 := by
  obtain ⟨x,hx⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (fixedBy X g) by
    rw [hfix g hg]; decide)).1.some
  let i : Orbits H X := Quotient.mk _ x
  have hr : orbitRel H X x i.out := Quotient.exact (Quotient.out_eq i).symm
  have he : Nat.card (stabilizer H x) = ord H X i :=
    Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel hr).toEquiv
  refine ⟨i, (Nat.le_of_dvd Nat.card_pos (order_dvd_stab g (stabilizer H x) hx)).trans_eq he,?_⟩
  intro K kn hk
  have hc : Nat.card (common K x) = component K i :=
    Nat.card_congr (conjugatePart K (orbitRel_apply.mp hr))
  have ha : component K i ≠ ord H X i := by
    intro ha
    have hb : common K x = stabilizer H x :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [he,hc,ha])
    have hm : g ∈ common K x := hb.symm ▸ (show g ∈ stabilizer H x from hx)
    exact hk hm.1
  simp [dropped,ha]

theorem highest_of_largest [Finite H]
    (hfix : ∀ g : H, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (hc : ∀ x : X, IsCyclic (stabilizer H x)) {r : ℕ} (hr : Largest H X r) : Highest H r := by
  constructor
  · rcases hr.1 with he | ⟨i,hi⟩
    · exact ⟨1,orderOf_one.trans he.symm⟩
    obtain ⟨g,_,hg,_⟩ := generator_ord _ (hc i.out)
    exact ⟨g,hg.trans hi⟩
  · rintro _ ⟨g,rfl⟩
    by_cases h : g = 1
    · rw [h,orderOf_one]; exact hr.2 (.inl rfl)
    obtain ⟨i,hi,_⟩ := ord_above hfix g h
    exact hi.trans (hr.2 (.inr ⟨i,rfl⟩))

theorem peak_of_negative [Finite H]
    (hfix : ∀ g : H, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (hc : ∀ x : X, IsCyclic (stabilizer H x)) {K : Subgroup H} (hk : K.index = 2)
    {u : ℕ} (hu : Negative X K u) : Peak K u := by
  constructor
  · obtain ⟨i,hi,h⟩ := hu.1
    obtain ⟨g,_,hg,hm⟩ := generator_ord _ (hc i.out)
    refine ⟨g,?_,hg.trans h⟩
    intro he
    have ht : common K i.out = stabilizer H i.out := inf_eq_right.mpr ((hm _).mp he)
    change dropped K i = 1 at hi
    simp [dropped,component,ht,ord] at hi
  · rintro _ ⟨g,hg,rfl⟩
    have h : g ≠ 1 := fun e => hg (e.symm ▸ K.one_mem)
    obtain ⟨i,hi,hh⟩ := ord_above hfix g h
    exact hi.trans (hu.2 ⟨i,hh K (Subgroup.normal_of_index_eq_two hk) hg,rfl⟩)

theorem highest_transfer (e : H ≃* J) {r : ℕ} (h : Highest H r) : Highest J r := by
  have he : Set.range (orderOf : H → ℕ) = Set.range (orderOf : J → ℕ) := by
    ext v
    exact ⟨by rintro ⟨g,rfl⟩; exact ⟨e g,orderOf_injective e.toMonoidHom e.injective g⟩,
      by rintro ⟨g,rfl⟩; exact ⟨e.symm g,orderOf_injective e.symm.toMonoidHom e.symm.injective g⟩⟩
  unfold Highest at *
  rwa [← he]

theorem peak_transfer {K : Subgroup H} {L : Subgroup J} (e : H ≃* J)
    (he : ∀ g, g ∈ K ↔ e g ∈ L) {r : ℕ} (h : Peak K r) : Peak L r := by
  have hs : orderOf '' {g : H | g ∉ K} = orderOf '' {g : J | g ∉ L} := by
    ext v
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨e g,mt (he g).mpr hg,orderOf_injective e.toMonoidHom e.injective g⟩
    · rintro ⟨g,hg,rfl⟩
      obtain ⟨g,rfl⟩ := e.surjective g
      exact ⟨g,mt (he g).mp hg,(orderOf_injective e.toMonoidHom e.injective g).symm⟩
  unfold Peak at *
  rwa [← hs]

end Extrema

end PoleGeometry

namespace PoleGeometry
open Module Submodule Finset MulAction
open scoped RealInnerProductSpace

section Bridge
variable {H : Type*} [Group H]

theorem switch_kernel [Finite H] (K L : Subgroup H) (hk : K.index = 2) (hl : L.index = 2)
    (hs : ∀ g : H, ¬(g ∈ K ↔ g ∈ L) → g * g = 1) :
    ∃ e : H ≃* H, ∀ g, g ∈ K ↔ e g ∈ L := by
  classical
  by_cases he : K = L
  · exact ⟨MulEquiv.refl _, fun _ => by rw [he]; rfl⟩
  have hc : Nat.card K = Nat.card L := by
    have h₁ := K.index_mul_card
    have h₂ := L.index_mul_card
    rw [hk] at h₁
    rw [hl] at h₂
    omega
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp
    (show ¬(K : Set H) ⊆ L from fun h => he (Subgroup.eq_of_le_of_card_ge h hc.ge))
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp
    (show ¬(L : Set H) ⊆ K from fun h => he (Subgroup.eq_of_le_of_card_ge h hc.le).symm)
  let b := x*y
  have bk : b ∉ K := fun h => hy' ((K.mul_mem_cancel_left hx).mp h)
  have bl : b ∉ L := fun h => hx' ((L.mul_mem_cancel_right hy).mp h)
  let P := fun g : H => (g ∈ K ↔ g ∈ L)
  have pm (g h : H) : P (g*h) ↔ (P g ↔ P h) := by
    unfold P
    rw [Subgroup.mul_mem_iff_of_index_two hk,Subgroup.mul_mem_iff_of_index_two hl]
    tauto
  have pb : P b := iff_of_false bk bl
  have flip (g : H) (hg : ¬ P g) : b*g*b = g := by
    have h := hs (b*g) (fun h => hg (((pm b g).mp h).mp pb))
    apply mul_right_cancel (b := g)
    rw [mul_assoc (b*g) b g,h,hs g hg]
  have commute (g : H) (hg : P g) : b*g = g*b := by
    have hx0 : ¬ P x := fun h => hx' (h.mp hx)
    have ht := flip (x*g) (fun h => hx0 (((pm x g).mp h).mpr hg))
    apply mul_left_cancel (a := b*x)
    rw [← mul_assoc (b*x),flip x hx0,← mul_assoc (b*x),mul_assoc b x g,ht]
  let f := fun g : H => if P g then g else g*b
  have hm (g h : H) : f (g*h) = f g * f h := by
    unfold f
    by_cases hg : P g <;> by_cases hh : P h <;> simp [pm,hg,hh]
    · rw [mul_assoc]
    · rw [mul_assoc,mul_assoc,commute h hh]
    · rw [mul_assoc g b,← mul_assoc b,flip h hh]
  have hi : Function.Injective f := by
    have h (g : H) : P (f g) ↔ P g := by
      unfold f
      split
      · rfl
      · rw [pm,iff_true_intro pb,iff_true]
    intro g t ht
    have hh : P g ↔ P t := (h g).symm.trans (by rw [ht]; exact h t)
    unfold f at ht
    by_cases hp : P g
    · rwa [if_pos hp,if_pos (hh.mp hp)] at ht
    rw [if_neg hp,if_neg (mt hh.mpr hp)] at ht
    exact mul_right_cancel ht
  let e : H ≃* H := { Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩ with
                       map_mul' := hm }
  refine ⟨e,fun g => ?_⟩
  change g ∈ K ↔ f g ∈ L
  unfold f
  split
  · assumption
  · rename_i h
    unfold P at h
    rw [Subgroup.mul_mem_iff_of_index_two hl]
    tauto

end Bridge

end PoleGeometry

namespace PoleGeometry
open Module Submodule Finset MulAction
open scoped RealInnerProductSpace

section Agreement
variable {H X : Type*} [Group H] [MulAction H X] [Finite H] [Finite X]

theorem high_loss (hf : ∀ g : H, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (hs : Signature H X) (K : Subgroup H) (hk : K.index = 2) {u : ℕ}
    (hu : Negative X K u) (hu' : 4 ≤ u) (i : Orbits H X)
    (hi : 4 ≤ ord H X i) : dropped K i = 1 := by
  rcases hs with ⟨e,_⟩|⟨e,ht⟩
  · letI := Fintype.ofFinite (Orbits H X)
    have h := two_losses (X := X) hf K hk
    rw [← Equiv.sum_comp e, Fin.sum_univ_two] at h
    have h₀ := dropped_even K hk (e 0)
    have h₁ := dropped_even K hk (e 1)
    obtain ⟨j,rfl⟩ := e.surjective i
    fin_cases j <;> simp <;> omega
  · obtain ⟨j,hj,hje⟩ := hu.1
    have uniq (a : Orbits H X) (ha : 4 ≤ ord H X a) : a = e 2 := by
      obtain ⟨k,rfl⟩ := e.surjective a
      unfold Triple at ht
      fin_cases k <;> simp at ha ⊢ <;> omega
    rw [uniq i hi, ← uniq j (hje.symm ▸ hu')]
    exact hj

theorem diff_small (hf : ∀ g : H, g ≠ 1 → Nat.card (fixedBy X g) = 2)
    (hs : Signature H X) (ha : ∀ x : X, Allowed (Nat.card (stabilizer H x)))
    {K L : Subgroup H} (hk : K.index = 2) (hl : L.index = 2) {u : ℕ}
    (hu : Negative X K u) (hv : Peak L u)
    (g : H) (hg : g ∈ K) (hn : g ∉ L) : g*g = 1 := by
  have hne : g ≠ 1 := fun h => hn (h.symm ▸ L.one_mem)
  obtain ⟨x,hx⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (fixedBy X g) by
    rw [hf g hne]; decide)).1.some
  have hp : orderOf g ≠ 3 := by
    intro h
    have hh : g^3 = 1 := h ▸ pow_orderOf_eq_one _
    have hq : g*g ∈ L := (Subgroup.mul_mem_iff_of_index_two hl).mpr Iff.rfl
    exact hn ((L.mul_mem_cancel_left hq).mp (by rw [← sq,← pow_succ,hh]; exact L.one_mem))
  by_cases hg2 : orderOf g = 2
  · rw [← sq,← hg2,pow_orderOf_eq_one]
  have h₀ := orderOf_pos g
  have h₁ : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp hne
  have hj : 4 ≤ orderOf g := by omega
  have h₂ : orderOf g ≤ u := hv.2 ⟨g,hn,rfl⟩
  let i : Orbits H X := Quotient.mk _ x
  have hr : orbitRel H X x i.out := Quotient.exact (Quotient.out_eq i).symm
  have he : Nat.card (stabilizer H x) = ord H X i :=
    Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel hr).toEquiv
  have h₃ := (Nat.le_of_dvd Nat.card_pos (order_dvd_stab g (stabilizer H x) hx)).trans_eq he
  have ht := high_loss hf hs K hk hu (hj.trans h₂) i (hj.trans h₃)
  letI := Subgroup.normal_of_index_eq_two hk
  have hc : Nat.card (common K x) = component K i :=
    Nat.card_congr (conjugatePart K (orbitRel_apply.mp hr))
  have h₄ := (Nat.le_of_dvd Nat.card_pos (order_dvd_stab g (common K x) ⟨hg,hx⟩)).trans_eq hc
  have h₅ := component_two K hk i
  have h₆ := (allowed_iff _).mp (ha x)
  unfold dropped at ht
  split at ht <;> omega

end Agreement

end PoleGeometry

namespace PoleGeometry
open Module Submodule Finset MulAction
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (G : Subgroup (Motion E))

def FamilyType (H : Type*) [Group H] (n r : ℕ) : Prop :=
  (n = r ∧ Nonempty (H ≃* Multiplicative (ZMod r))) ∨
  (n = 2*r ∧ Nonempty (H ≃* DihedralGroup r)) ∨
  (n = 12 ∧ r = 3 ∧ Nonempty (H ≃* alternatingGroup (Fin 4))) ∨
  (n = 24 ∧ r = 4 ∧ Nonempty (H ≃* Equiv.Perm (Fin 4)))

theorem identify [Finite G] (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (hl : Crystallographic G) {r : ℕ} (hr : Largest G (Pole G) r) :
    FamilyType G (Nat.card G) r := by
  letI := pole_finite G h3 hd
  have hh := highest_of_largest (pole_fixed G h3 hd) (cyclic_pole G h3 hd) hr
  have hr0 : 1 ≤ r := hr.2 (.inl rfl)
  by_cases he : Nat.card G = r
  · obtain ⟨g,hg⟩ := hh.1
    have ht : Subgroup.zpowers g = ⊤ := (Subgroup.zpowers g).eq_top_of_card_eq
      ((Nat.card_zpowers g).trans (hg.trans he.symm))
    have hc : IsCyclic G := ⟨g, fun x => by change x ∈ Subgroup.zpowers g; rw [ht]; trivial⟩
    subst r
    exact .inl ⟨rfl,⟨(zmodCyclicMulEquiv hc).symm⟩⟩
  have hn : 2 ≤ Nat.card G := by
    obtain ⟨g,hg⟩ := hh.1
    have ht : orderOf g ≤ Nat.card G := orderOf_le_card
    omega
  rcases pole_signatures G h3 hd hn with ⟨e,h⟩|⟨e,h⟩
  · have ha := hr.2 (show ord G (Pole G) (e 0) ∈ insert 1 (Set.range (ord G (Pole G))) from .inr ⟨_,rfl⟩)
    obtain ⟨g,hg⟩ := hh.1
    have ht : orderOf g ≤ Nat.card G := orderOf_le_card
    rw [h] at ha
    omega
  have ht := hr.unique (triple_max e _ _ _ rfl rfl rfl h)
  subst r
  rcases h with ⟨ha,⟨hb,_,hc⟩|⟨hb,⟨hc,hn⟩|⟨hc,hn⟩|⟨hc,_⟩⟩⟩
  · exact .inr (.inl ⟨hc,dihedral (pole_fixed G h3 hd) e ha hb hc (cyclic_pole G h3 hd _)⟩)
  · exact .inr (.inr (.inl ⟨hn,hc,tetrahedral (pole_fixed G h3 hd) e ha hb hc hn⟩))
  · exact .inr (.inr (.inr ⟨hn,hc,octahedral G h3 hd e ha hb hc hn⟩))
  · have ho : Allowed (ord G (Pole G) (e 2)) := allowed_stab G h3 hd hl _
    rw [allowed_iff] at ho
    omega

theorem matching {H J : Type*} [Group H] [Group J] {n r : ℕ} (hn : 0 < n)
    (h : FamilyType H n r) (j : FamilyType J n r) : Nonempty (H ≃* J) := by
  rcases h with ⟨_,⟨e⟩⟩|⟨_,⟨e⟩⟩|⟨_,_,⟨e⟩⟩|⟨_,_,⟨e⟩⟩ <;>
    rcases j with ⟨_,⟨f⟩⟩|⟨_,⟨f⟩⟩|⟨_,_,⟨f⟩⟩|⟨_,_,⟨f⟩⟩ <;>
    first | omega | exact ⟨e.trans f.symm⟩

theorem choose_kernel [Finite G] (h3 : finrank ℝ E = 3) (hd : ∀ g : G, parity g.val = 1)
    (hl : Crystallographic G) (K L : Subgroup G) (hk : K.index = 2) (hh : L.index = 2)
    {u : ℕ} (hu : Peak K u) (hv : Peak L u) :
    ∃ e : G ≃* G, ∀ g, g ∈ K ↔ e g ∈ L := by
  letI := pole_finite G h3 hd
  obtain ⟨_,_,_,h⟩ := rotation_data G h3 hd hl
  have hf := pole_fixed G h3 hd
  have hc := cyclic_pole G h3 hd
  have neg (S : Subgroup G) (hi : S.index = 2) (hp : Peak S u) : Negative (Pole G) S u := by
    obtain ⟨v,hn,_⟩ := h S hi
    rwa [hp.unique (peak_of_negative hf hc hi hn)]
  have hs := pole_signatures G h3 hd (by
    have he := K.index_mul_card
    have h₀ : 0 < Nat.card K := Nat.card_pos
    rw [hk] at he
    omega)
  refine switch_kernel _ _ hk hh (fun g hg => ?_)
  by_cases hm : g ∈ K
  · exact diff_small hf hs (allowed_stab G h3 hd hl) hk hh (neg K hk hu) hv g hm
      (fun h => hg (iff_of_true hm h))
  · have h' : g ∈ L := by by_contra h; exact hg (iff_of_false hm h)
    exact diff_small hf hs (allowed_stab G h3 hd hl) hh hk (neg L hh hv) hu g h' hm

end PoleGeometry

namespace PoleGeometry
open Module Submodule Finset MulAction
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (G : Subgroup (Motion E))

open ComplexConjugate
def traceValue (k : ℕ) : ℤ :=
  if k = 1 then 3 else if k = 2 then -1 else if k = 3 then 0 else if k = 4 then 1 else 2

theorem circle_value (a : ℂ) (hu : ‖a‖ = 1) (z : ℤ) (hz : 1 + 2 * a.re = z) :
    traceValue (orderOf a) = z := by
  have hr := allowed_iff (orderOf a) |>.mp ((circle_restriction a hu z hz).imp
    (orderOf_dvd_iff_pow_eq_one.mpr) (orderOf_dvd_iff_pow_eq_one.mpr))
  have p1 : orderOf a = 1 ↔ a = 1 := orderOf_eq_one_iff
  have p2 (h : orderOf a = 2) : a^2 = 1 := h ▸ pow_orderOf_eq_one a
  have p3 (h : orderOf a = 3) : a^3 = 1 := h ▸ pow_orderOf_eq_one a
  have hb := abs_le.mp ((Complex.abs_re_le_norm a).trans_eq hu)
  have hlo : -1 ≤ z := by exact_mod_cast (show (-1 : ℝ) ≤ z by linarith)
  have hhi : z ≤ 3 := by exact_mod_cast (show (z : ℝ) ≤ 3 by linarith)
  have hn : a * conj a = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm,hu]; norm_num
  have he : a + conj a = (z : ℂ) - 1 := by
    apply Complex.ext <;> simp
    linarith
  have h : a^2 - ((z : ℂ) - 1)*a + 1 = 0 := by
    rw [← he]
    linear_combination -hn
  interval_cases z <;> norm_num at h
  · have h₀ : (a+1)^2 = 0 := by linear_combination h
    have heq := add_eq_zero_iff_eq_neg.mp (eq_zero_of_pow_eq_zero h₀)
    have hd : orderOf a ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by rw [heq]; norm_num)
    have hh : orderOf a ≠ 1 := fun h1 => by have := p1.mp h1; rw [heq] at this; norm_num at this
    rcases hr with h'|h'|h'|h'|h' <;> first | contradiction | (rw [h'] at hd; norm_num at hd; done) | (rw [h']; decide)
  · have hd : orderOf a ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr (by linear_combination (a-1)*h)
    have hh : orderOf a ≠ 1 := fun h1 => by rw [p1.mp h1] at h; norm_num at h
    rcases hr with h'|h'|h'|h'|h' <;> first | contradiction | (rw [h'] at hd; norm_num at hd; done) | (rw [h']; decide)
  · have hd : orderOf a ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (by linear_combination (a^2-1)*h)
    have hh : orderOf a ≠ 1 := fun h1 => by rw [p1.mp h1] at h; norm_num at h
    have hk : orderOf a ≠ 2 := fun h2 => by rw [p2 h2] at h; norm_num at h
    rcases hr with h'|h'|h'|h'|h' <;> first | contradiction | (rw [h'] at hd; norm_num at hd; done) | (rw [h']; decide)
  · have ha : a^3 = -1 := by linear_combination (a+1)*h
    have hd : orderOf a ∣ 6 := orderOf_dvd_iff_pow_eq_one.mpr (by linear_combination (a^3-1)*ha)
    have hh : orderOf a ≠ 1 := fun h1 => by rw [p1.mp h1] at h; norm_num at h
    have hk : orderOf a ≠ 2 := fun h2 => by
      rw [pow_succ,p2 h2,one_mul] at ha
      rw [ha] at h
      norm_num at h
    have hl : orderOf a ≠ 3 := fun h3 => by rw [p3 h3] at ha; norm_num at ha
    rcases hr with h'|h'|h'|h'|h' <;> first | contradiction | (rw [h'] at hd; norm_num at hd; done) | (rw [h']; decide)
  · have h₀ : (a-1)^2 = 0 := by linear_combination h
    rw [p1.mpr (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h₀))]; decide

theorem trace_order (h3 : finrank ℝ E = 3)
    (hd : ∀ g : G, parity g.val = 1) (hl : Crystallographic G) (g : G) :
    LinearMap.trace ℝ E g.val.toLinearEquiv.toLinearMap = traceValue (orderOf g) := by
  by_cases h1 : g = 1
  · subst g
    rw [orderOf_one]
    change LinearMap.trace ℝ E LinearMap.id = _
    rw [LinearMap.trace_id,h3]
    norm_num [traceValue]
  obtain ⟨v,hv,hf,_⟩ := fixed_pair h3 g.val (hd g) (fun e => h1 (Subtype.ext e))
  have hn : v ≠ 0 := fun h => by simp [h] at hv
  letI : Fact (finrank ℝ E = 2 + 1) := ⟨h3⟩
  let e := Complex.orthonormalBasisOneI.repr.trans
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 hn).repr.symm
  let x : Pole G := ⟨v,hv,g,h1,hf⟩
  let S := MulAction.stabilizer G x
  let K := S.map G.subtype
  have hfix (k : K) : k.val v = v := by
    obtain ⟨_,⟨a,ha,rfl⟩⟩ := k
    exact congrArg (fun x : Pole G => x.val) (mem_stabilizer_iff.mp ha)
  have hp (k : K) : parity k.val = 1 := by obtain ⟨_,⟨a,_,rfl⟩⟩ := k; exact hd a
  obtain ⟨χ,hi,hu,he⟩ := plane_character K v hn e hfix (fun k hk =>
    fixed_rank h3 k.val (hp k) (fun h => hk (Subtype.ext h)))
  let k : K := ⟨g.val,g,Subtype.ext hf,rfl⟩
  obtain ⟨b,hb⟩ := hl
  obtain ⟨z,hz⟩ := integral_trace b (hb _ g.property)
  have heq : orderOf (χ k) = orderOf g := by
    rw [orderOf_injective χ hi, ← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe g]
  rw [hz,← heq,circle_value _ (hu k) z ((trace_plane v hn e _ (hfix k) _ (hu k) (he k)).symm.trans hz)]

end PoleGeometry

namespace PoleGeometry
open Module Submodule Finset MulAction
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (G : Subgroup (Motion E))

def Intrinsic (H : Subgroup (Motion E)) (p : Code) : Prop :=
  let R := projection H
  p.1 = Nat.card R ∧ Highest R p.2.1 ∧
    ((inversion ∈ H ∧ p.2.2 = 1) ∨
      (inversion ∉ H ∧ ((H.subgroupOf R = ⊤ ∧ p.2.2 = 0) ∨
         ((H.subgroupOf R).index = 2 ∧ Peak (H.subgroupOf R) p.2.2))))

theorem intrinsic [Finite G] (h3 : finrank ℝ E = 3) {p : Code} (hp : Assigned G p) :
    Intrinsic G p := by
  let R := projection G
  letI : Finite R := projection_finite G
  have hd : ∀ g : R, parity g.val = 1 := fun g => projection_proper h3 G _ g.property
  have hf := pole_fixed R h3 hd
  have hc := cyclic_pole R h3 hd
  obtain ⟨hn,hr,h⟩ := hp
  refine ⟨hn,highest_of_largest hf hc hr,?_⟩
  rcases h with h|⟨hi,h|⟨hk,hu⟩⟩
  · exact .inl h
  · exact .inr ⟨hi,.inl h⟩
  · exact .inr ⟨hi,.inr ⟨hk,peak_of_negative hf hc hk hu⟩⟩

theorem unique_intrinsic {p q : Code} (hp : Intrinsic G p) (hq : Intrinsic G q) : p = q := by
  obtain ⟨hp,hr,h⟩ := hp
  obtain ⟨hq,hs,h'⟩ := hq
  refine Prod.ext (hp.trans hq.symm) (Prod.ext (hr.unique hs) ?_)
  rcases h with ⟨hi,h⟩ | ⟨hi,⟨ht,h⟩ | ⟨ht,h⟩⟩ <;>
    rcases h' with ⟨hi',h'⟩ | ⟨hi',⟨ht',h'⟩ | ⟨ht',h'⟩⟩ <;> try contradiction
  · exact h.trans h'.symm
  · exact h.trans h'.symm
  · simp [ht] at ht'
  · simp [ht'] at ht
  · exact h.unique h'

theorem realized [Finite G] (h3 : finrank ℝ E = 3) (hl : Crystallographic G)
    {p : Code} (hp : Intrinsic G p) : Assigned G p := by
  obtain ⟨q,_,hq⟩ := assignment G h3 hl
  rw [unique_intrinsic G hp (intrinsic G h3 hq)]
  exact hq

section Transport
variable {H J : Type*} [Group H] [Group J]

theorem index_transport [Finite H] {K : Subgroup H} {L : Subgroup J}
    (e : H ≃* J) (he : ∀ g, g ∈ K ↔ e g ∈ L) : K.index = L.index := by
  have ht := Nat.card_congr (e.toEquiv.subtypeEquiv (p := fun g => g ∈ K) (q := fun g => g ∈ L) he)
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := K))
  rw [K.index_mul_card, show Nat.card K = Nat.card L from ht, L.index_mul_card,Nat.card_congr e.toEquiv]

theorem top_transport {K : Subgroup H} {L : Subgroup J}
    (e : H ≃* J) (he : ∀ g, g ∈ K ↔ e g ∈ L) (hK : K = ⊤) : L = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨x,rfl⟩ := e.surjective x
  exact (he x).mp (by simp [hK])

end Transport

section Change
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def Links (e : E ≃ₗ[ℝ] F) (g : Motion E) (h : Motion F) := ∀ x, e (g x) = h (e x)

def Into (e : E ≃ₗ[ℝ] F) (H : Subgroup (Motion E)) (J : Subgroup (Motion F)) :=
  ∀ g ∈ H, ∃ h ∈ J, Links e g h

def Conjugate (H : Subgroup (Motion E)) (J : Subgroup (Motion F)) :=
  ∃ e : E ≃ₗ[ℝ] F, Into e H J ∧ Into e.symm J H

variable {e : E ≃ₗ[ℝ] F} {g : Motion E} {h k : Motion F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Links.symm (a : Links e g h) : Links e.symm h g := by
  intro x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [← a,e.symm_apply_apply,e.symm_apply_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Links.unique (a : Links e g h) (b : Links e g k) : h = k := by
  ext x
  obtain ⟨x,rfl⟩ := e.surjective x
  exact (a x).symm.trans (b x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Links.neg (a : Links e g h) : Links e (inversion*g) (inversion*h) := by
  intro x
  change e (inversion (g x)) = inversion (h (e x))
  rw [inversion_apply, inversion_apply, map_neg,a]

theorem Links.rot (a : Links e g h) : Links e (rotate g) (rotate h) := by
  have hh : h.toLinearEquiv.toLinearMap = e.conj g.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro x
    change h x = e (g (e.symm x))
    rw [a,e.apply_symm_apply]
  have ht : parity h = parity g := by
    change LinearMap.det h.toLinearEquiv.toLinearMap = LinearMap.det g.toLinearEquiv.toLinearMap
    rw [hh,LinearEquiv.conj_apply,LinearMap.comp_assoc,LinearMap.det_conj]
  rw [rotate_apply,rotate_apply,ht]
  split
  · exact a
  · exact a.neg

theorem Into.rot {H : Subgroup (Motion E)} {J : Subgroup (Motion F)} (a : Into e H J) :
    Into e (projection H) (projection J) := by
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨u,hu,hl⟩ := a _ hf
  exact ⟨rotate u, ⟨u,hu,rfl⟩,hl.rot⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Into.mem {H : Subgroup (Motion E)} {J : Subgroup (Motion F)} (a : Into e H J)
    (hg : g ∈ H) (b : Links e g h) : h ∈ J := by
  obtain ⟨k,hk,hl⟩ := a _ hg
  exact (hl.unique b) ▸ hk

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem equivalence {H : Subgroup (Motion E)} {J : Subgroup (Motion F)}
    (a : Into e H J) (b : Into e.symm J H) : ∃ f : H ≃* J, ∀ x, Links e x.val (f x).val := by
  choose j hj he using fun g : H => a g.val g.property
  let f : H → J := fun g => ⟨j g,hj g⟩
  have hf (g : H) : Links e g.val (f g).val := he g
  have hi : Function.Injective f := fun x y h => Subtype.ext
    ((hf x).symm.unique (by rw [h]; exact (hf y).symm))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,hxy⟩ := b _ y.property
    exact ⟨⟨x,hx⟩,Subtype.ext ((hf ⟨x,hx⟩).unique hxy.symm)⟩
  have hm (x y : H) : f (x*y) = f x * f y := by
    apply Subtype.ext
    apply (hf (x*y)).unique
    intro z
    exact (hf x _).trans (congrArg (f x).val (hf y z))
  exact ⟨{ Equiv.ofBijective f ⟨hi,hs⟩ with map_mul' := hm },hf⟩

theorem preserves [Finite G] {J : Subgroup (Motion F)} (a : Conjugate G J)
    {p : Code} (hp : Intrinsic G p) : Intrinsic J p := by
  obtain ⟨e,e₀,e₁⟩ := a
  obtain ⟨f,hf⟩ := equivalence e₀.rot e₁.rot
  letI := projection_finite G
  have hi : inversion ∈ G ↔ inversion ∈ J := by
    have ht : Links e inversion inversion := fun x => by rw [inversion_apply,inversion_apply,map_neg]
    exact ⟨fun h => e₀.mem h ht,fun h => e₁.mem h ht.symm⟩
  have hm (x : projection G) : x ∈ G.subgroupOf (projection G) ↔ f x ∈ J.subgroupOf (projection J) :=
    ⟨fun h => e₀.mem h (hf x),fun h => e₁.mem h (hf x).symm⟩
  obtain ⟨hn,hr,h⟩ := hp
  refine ⟨hn.trans (Nat.card_congr f.toEquiv),highest_transfer f hr,?_⟩
  rcases h with ⟨h,hu⟩|⟨h,⟨ht,hu⟩|⟨hk,hu⟩⟩
  · exact .inl ⟨hi.mp h,hu⟩
  · exact .inr ⟨mt hi.mpr h,.inl ⟨top_transport f hm ht,hu⟩⟩
  · exact .inr ⟨mt hi.mpr h,.inr ⟨(index_transport f hm).symm.trans hk,peak_transfer f hm hu⟩⟩

end Change

end PoleGeometry

namespace PoleGeometry
open Module Submodule Finset
open scoped RealInnerProductSpace

namespace Comparison

open Representation
variable {H : Type} [Group H] {V W : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

def rep (ρ : H →* Motion V) : Representation ℝ H V where
  toFun g := (ρ g).toLinearEquiv.toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

def tr (ρ : H →* Motion V) (g : H) := LinearMap.trace ℝ V (rep ρ g)

theorem dim [Fintype H] [Invertible (Fintype.card H : ℝ)] (ρ : H →* Motion V) (σ : H →* Motion W) :
    (finrank ℝ (linHom (rep ρ) (rep σ)).invariants : ℝ) =
    ⅟(Fintype.card H : ℝ) * ∑ g : H, tr ρ g⁻¹ * tr σ g := by
  let X := FDRep.of (rep ρ)
  let Y := FDRep.of (rep σ)
  have h := FDRep.average_char_eq_finrank_invariants (FDRep.of (linHom X.ρ Y.ρ))
  simp_rw [FDRep.char_linHom] at h
  exact h.symm

theorem nonzero [Finite H] (ρ : H →* Motion V) (σ : H →* Motion W)
    (hc : ∀ g, tr ρ g = tr σ g) (hp : 0 < finrank ℝ V) :
    ∃ f : V →ₗ[ℝ] W, f ≠ 0 ∧ ∀ g x, f (ρ g x) = σ g (f x) := by
  letI := Fintype.ofFinite H
  letI : Invertible (Fintype.card H : ℝ) := invertibleOfNonzero (by positivity)
  have ht : finrank ℝ (linHom (rep ρ) (rep ρ)).invariants =
      finrank ℝ (linHom (rep ρ) (rep σ)).invariants := by
    apply Nat.cast_injective (R := ℝ)
    rw [dim, dim]
    simp_rw [hc]
  have h : LinearMap.id ∈ (linHom (rep ρ) (rep ρ)).invariants := by
    apply (mem_invariants _ _).mpr
    intro g
    rw [linHom_apply,LinearMap.id_comp, ← Module.End.mul_eq_comp,← map_mul,mul_inv_cancel,map_one]
    rfl
  haveI : Nontrivial V := finrank_pos_iff.mp hp
  have hnt : (linHom (rep ρ) (rep ρ)).invariants ≠ ⊥ := by
    intro he
    rw [he, Submodule.mem_bot] at h
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    exact hx (LinearMap.congr_fun h x)
  have hpos : 0 < finrank ℝ (linHom (rep ρ) (rep ρ)).invariants := finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hnt)
  rw [ht] at hpos
  obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.nontrivial_iff_ne_bot.mp (finrank_pos_iff.mp hpos))
  refine ⟨f,hn,fun g x => ?_⟩
  have he := (mem_invariants _ _).mp hf g
  rw [linHom_apply] at he
  have hm := LinearMap.congr_fun he (ρ g x)
  change σ g (f (ρ g⁻¹ (ρ g x))) = f (ρ g x) at hm
  rw [map_inv] at hm
  exact hm.symm.trans (congrArg (fun y => σ g (f y)) ((ρ g).symm_apply_apply x))

def ClosedOn (ρ : H →* Motion V) (P : Submodule ℝ V) :=
  ∀ g : H, ∀ x ∈ P, ρ g x ∈ P

omit [FiniteDimensional ℝ V] in
theorem perp {ρ : H →* Motion V} {P : Submodule ℝ V} (h : ClosedOn ρ P) :
    ClosedOn ρ Pᗮ := by
  intro g x hx
  rw [mem_orthogonal] at hx ⊢
  intro y hy
  have ht := hx _ (h g⁻¹ y hy)
  rw [map_inv] at ht
  rw [← (ρ g).apply_symm_apply y,(ρ g).inner_map_map]
  exact ht

def part (ρ : H →* Motion V) (P : Submodule ℝ V) (h : ClosedOn ρ P) :
    H →* Motion P where
  toFun g :=
    { toFun x := ⟨ρ g x, h g _ x.property⟩
      invFun x := ⟨ρ g⁻¹ x,h _ _ x.property⟩
      left_inv x := Subtype.ext (by change ρ g⁻¹ (ρ g x) = (x : V); rw [map_inv]; exact (ρ g).symm_apply_apply _)
      right_inv x := Subtype.ext (by change ρ g (ρ g⁻¹ x) = (x : V); rw [map_inv]; exact (ρ g).apply_symm_apply _)
      map_add' x y := Subtype.ext (map_add (ρ g) _ _)
      map_smul' c x := Subtype.ext (map_smul (ρ g) _ _)
      norm_map' x := (ρ g).norm_map x }
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    change ρ 1 x = (x : V)
    rw [map_one]; rfl
  map_mul' g k := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    change ρ (g*k) x = ρ g (ρ k x)
    rw [map_mul]; rfl

theorem split_trace {ρ : H →* Motion V} {P : Submodule ℝ V} (h : ClosedOn ρ P) (g : H) :
    tr ρ g = tr (part ρ P h) g + tr (part ρ Pᗮ (perp h)) g := by
  let e := P.prodEquivOfIsCompl _ P.isCompl_orthogonal_of_hasOrthogonalProjection
  let u := rep (part ρ P h) g
  let v := rep (part ρ Pᗮ (perp h)) g
  have hf : rep ρ g = e.conj (LinearMap.prodMap u v) := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨y,z⟩,rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply,LinearEquiv.coe_coe,e.symm_apply_apply]
    exact map_add (ρ g) (y : V) (z : V)
  unfold tr
  rw [hf,LinearMap.trace_conj',LinearMap.trace_prodMap']

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem compatible {ρ : H →* Motion V} {σ : H →* Motion W} {f : V →ₗ[ℝ] W}
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) :
    ClosedOn ρ (LinearMap.ker f) ∧ ClosedOn σ (LinearMap.range f) := by
  constructor
  · intro g x hx
    rw [LinearMap.mem_ker, hf, LinearMap.mem_ker.mp hx, map_zero]
  · rintro g _ ⟨x,rfl⟩
    exact ⟨ρ g x,hf g x⟩

omit [FiniteDimensional ℝ W] in
theorem imageIso (f : V →ₗ[ℝ] W) :
    ∃ e : (LinearMap.ker f)ᗮ ≃ₗ[ℝ] LinearMap.range f, ∀ x, (e x : W) = f x := by
  let P := LinearMap.ker f
  let m := f.rangeRestrict.domRestrict Pᗮ
  have hi : Function.Injective m := by
    apply (injective_iff_map_eq_zero m).mpr
    intro x hx
    have hk : (x : V) ∈ P := LinearMap.mem_ker.mpr (congrArg Subtype.val hx)
    exact Subtype.ext (disjoint_def.mp P.orthogonal_disjoint _ hk x.property)
  have hs : Function.Surjective m := by
    rintro ⟨_,x,rfl⟩
    let e := P.prodEquivOfIsCompl _ P.isCompl_orthogonal_of_hasOrthogonalProjection
    obtain ⟨⟨y,z⟩,rfl⟩ := e.surjective x
    refine ⟨z,Subtype.ext ?_⟩
    change f z = f ((y : V) + (z : V))
    rw [map_add,LinearMap.mem_ker.mp y.property, zero_add]
  exact ⟨LinearEquiv.ofBijective m ⟨hi,hs⟩,fun _ => rfl⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem trace_iso (ρ : H →* Motion V) (σ : H →* Motion W)
    (e : V ≃ₗ[ℝ] W) (he : ∀ g x, e (ρ g x) = σ g (e x)) (g : H) :
    tr ρ g = tr σ g := by
  have ht : rep σ g = e.conj (rep ρ g) := by
    apply LinearMap.ext
    intro x
    change σ g x = e (ρ g (e.symm x))
    rw [he,e.apply_symm_apply]
  unfold tr
  rw [ht,LinearMap.trace_conj']

theorem equivalent [Finite H] (ρ : H →* Motion V) (σ : H →* Motion W)
    (hc : ∀ g, tr ρ g = tr σ g) : ∃ e : V ≃ₗ[ℝ] W, ∀ g x, e (ρ g x) = σ g (e x) := by
  induction hn0 : finrank ℝ V using Nat.strong_induction_on generalizing V W with
  | h n ih =>
    by_cases h0 : n = 0
    · have hd := hc 1
      simp only [tr,map_one,LinearMap.trace_one] at hd
      have he : finrank ℝ V = finrank ℝ W := by exact_mod_cast hd
      haveI : Subsingleton V := not_nontrivial_iff_subsingleton.mp (fun h =>
        (show 0 < finrank ℝ V from finrank_pos_iff.mpr h).ne (hn0.trans h0).symm)
      let e := LinearEquiv.ofFinrankEq V W he
      refine ⟨e,fun g x => ?_⟩
      rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
    obtain ⟨f,hn,hf⟩ := nonzero ρ σ hc (by omega)
    obtain ⟨hK,hR⟩ := compatible hf
    let K := LinearMap.ker f
    let R := LinearMap.range f
    obtain ⟨j,hj⟩ := imageIso f
    have hj' (g : H) (x : Kᗮ) :
        j (part ρ Kᗮ (perp hK) g x) = part σ R hR g (j x) := by
      apply Subtype.ext
      rw [hj]
      change f (ρ g x) = σ g (j x)
      rw [hf,hj]
    have hk : finrank ℝ K < n := by
      have ht := f.finrank_range_add_finrank_ker
      have hp : 0 < finrank ℝ (LinearMap.range f) := finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hn))
      unfold K
      omega
    have eq (g : H) : tr (part ρ K hK) g = tr (part σ Rᗮ (perp hR)) g := by
      have ha := hc g
      rw [split_trace hK, split_trace hR] at ha
      have hb := trace_iso _ _ j hj' g
      exact add_right_cancel (ha.trans ((congrArg (fun z => z + _) hb.symm).trans (add_comm _ _)))
    obtain ⟨i,hi⟩ := ih _ hk _ _ eq rfl
    let e := K.prodEquivOfIsCompl _ K.isCompl_orthogonal_of_hasOrthogonalProjection
    let u := Rᗮ.prodEquivOfIsCompl R R.isCompl_orthogonal_of_hasOrthogonalProjection.symm
    let p := e.symm.trans ((i.prodCongr j).trans u)
    have ep (a : K) (b : Kᗮ) : p ((a : V) + (b : V)) = (i a : W) + (j b : W) := by
      change u ((i.prodCongr j) (e.symm (e (a,b)))) = _
      rw [e.symm_apply_apply]
      rfl
    refine ⟨p,fun g x => ?_⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective x
    change p (ρ g ((a : V) + (b : V))) = σ g (p ((a : V) + (b : V)))
    rw [map_add,ep,map_add (σ g)]
    refine (ep (part ρ K hK g a) (part ρ Kᗮ (perp hK) g b)).trans ?_
    rw [hi,hj']
    rfl

end Comparison

section Complete
variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (G : Subgroup (Motion E)) (J : Subgroup (Motion F))

theorem shape [Finite G] {p : Code} (hp : Intrinsic G p) :
    (inversion ∈ G ↔ p.2.2 = 1) ∧
    (p.2.2 ≤ 1 → G.subgroupOf (projection G) = ⊤) ∧
    (2 ≤ p.2.2 → (G.subgroupOf (projection G)).index = 2 ∧
      Peak (G.subgroupOf (projection G)) p.2.2) := by
  letI := projection_finite G
  rcases hp.2.2 with ⟨hi,hu⟩|⟨hi,⟨ht,hu⟩|⟨hk,hu⟩⟩
  · refine ⟨iff_of_true hi hu,fun _ => top_unique ?_,by omega⟩
    intro x _
    rcases in_projection G _ x.property with h|h
    · exact h
    · exact (G.mul_mem_cancel_left hi).mp h
  · exact ⟨iff_of_false hi (by omega),fun _ => ht,by omega⟩
  · obtain ⟨g,hg,he⟩ := hu.1
    have hne : orderOf g ≠ 1 := by
      intro heq
      apply hg
      rw [orderOf_eq_one_iff.mp heq]
      exact (G.subgroupOf (projection G)).one_mem
    have hv := orderOf_pos g
    exact ⟨iff_of_false hi (by omega),by omega,fun _ => ⟨hk,hu⟩⟩

theorem lift_into (f : projection G ≃* projection J) (e : E ≃ₗ[ℝ] F)
    (he : ∀ g : projection G, Links e g.val (f g).val)
    (hi : inversion ∈ G ↔ inversion ∈ J)
    (hm : ∀ g : projection G, g ∈ G.subgroupOf (projection G) ↔
        f g ∈ J.subgroupOf (projection J)) : Into e G J := by
  intro g hg
  let r : projection G := ⟨rotate g,g,hg,rfl⟩
  by_cases hp : parity g = 1
  · have hr : r.val = g := (rotate_apply g).trans (if_pos hp)
    refine ⟨(f r).val,(hm r).mp (show r.val ∈ G by rwa [hr]),?_⟩
    rw [← hr]
    exact he r
  · have hr : r.val = inversion * g := (rotate_apply g).trans (if_neg hp)
    have ht : inversion * r.val = g := by rw [hr,inv_pair]
    refine ⟨inversion * (f r).val,?_,?_⟩
    · rcases in_projection J _ (f r).property with h|h
      · have ha : r.val ∈ G := (hm r).mpr h
        rw [hr] at ha
        exact J.mul_mem (hi.mp ((G.mul_mem_cancel_right hg).mp ha)) h
      · exact h
    · rw [← ht]
      exact (he r).neg

variable [Finite G] [Finite J]

theorem align (h3 : finrank ℝ E = 3) (hl : Crystallographic G)
    {p : Code} (hp : Intrinsic G p) (hq : Intrinsic J p)
    (f : projection G ≃* projection J) :
    ∃ e : projection G ≃* projection J, ∀ g : projection G,
      g ∈ G.subgroupOf (projection G) ↔ e g ∈ J.subgroupOf (projection J) := by
  letI := projection_finite G
  letI := projection_finite J
  obtain ⟨-,ht,hu⟩ := shape G hp
  obtain ⟨-,hs,hv⟩ := shape J hq
  by_cases h : p.2.2 ≤ 1
  · exact ⟨f,fun _ => by simp [ht h,hs h]⟩
  obtain ⟨hk,ha⟩ := hu (by omega)
  obtain ⟨hm,hb⟩ := hv (by omega)
  let N := J.subgroupOf (projection J)
  let L := N.comap f.toMonoidHom
  have hL : ∀ g, g ∈ L ↔ f g ∈ N := fun _ => Iff.rfl
  have hli : L.index = 2 := (index_transport f hL).trans hm
  have hlp : Peak L p.2.2 := peak_transfer f.symm
    (K := N) (fun x => by rw [hL,f.apply_symm_apply]) hb
  obtain ⟨d,hd⟩ := choose_kernel (projection G) h3
    (fun g => projection_proper h3 G _ g.property) ((projection_lattice G).mpr hl)
    _ L hk hli ha hlp
  exact ⟨d.trans f,fun g => (hd g).trans (hL _)⟩

theorem conjugate_iff (h3 : finrank ℝ E = 3) (hF : finrank ℝ F = 3)
    (hl : Crystallographic G) (hlJ : Crystallographic J)
    {p q : Code} (hp : Assigned G p) (hq : Assigned J q) :
    Conjugate G J ↔ p = q := by
  have ha := intrinsic G h3 hp
  have hb := intrinsic J hF hq
  refine ⟨fun h => unique_intrinsic J (preserves G h ha) hb,?_⟩
  rintro rfl
  letI := projection_finite G
  letI := projection_finite J
  have hd : ∀ g : projection G, parity g.val = 1 := fun g => projection_proper h3 G _ g.property
  have hdJ : ∀ g : projection J, parity g.val = 1 := fun g => projection_proper hF J _ g.property
  have hc := (projection_lattice G).mpr hl
  have hcJ := (projection_lattice J).mpr hlJ
  have hA := identify _ h3 hd hc hp.2.1
  have hB := identify _ hF hdJ hcJ hq.2.1
  rw [← hp.1] at hA
  rw [← hq.1] at hB
  obtain ⟨d⟩ := matching (by rw [hp.1]; exact Nat.card_pos) hA hB
  obtain ⟨f,hm⟩ := align G J h3 hl ha hb d
  have hi := (shape G ha).1.trans (shape J hb).1.symm
  obtain ⟨e,he⟩ := Comparison.equivalent (projection G).subtype
    ((projection J).subtype.comp f.toMonoidHom) (fun g => by
      change LinearMap.trace ℝ E g.val.toLinearEquiv.toLinearMap =
        LinearMap.trace ℝ F (f g).val.toLinearEquiv.toLinearMap
      rw [trace_order _ h3 hd hc,trace_order _ hF hdJ hcJ,
        show orderOf (f g) = orderOf g from orderOf_injective f.toMonoidHom f.injective g])
  have ht : ∀ g : projection G, Links e g.val (f g).val := he
  refine ⟨e,lift_into G J f e ht hi hm,lift_into J G f.symm e.symm ?_ hi.symm ?_⟩
  · intro g
    simpa only [f.apply_symm_apply] using (ht (f.symm g)).symm
  · intro g
    simpa only [f.apply_symm_apply] using (hm (f.symm g)).symm

end Complete
end PoleGeometry

namespace PoleGeometry

open Module Submodule Finset
open scoped Classical

namespace OrbitBasis

abbrev Z3 := Matrix (Fin 3) (Fin 3) ℤ
abbrev R3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev Entries (H : List Z3) := {m // m ∈ H}
abbrev V := Fin 3 → ℝ
abbrev matrixReal : Z3 →+* R3 := (Int.castRingHom ℝ).mapMatrix

variable (H : List Z3)

def times (hm : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (a b : Entries H) : Entries H :=
  ⟨a.val * b.val, hm a.val a.property b.val b.property⟩

theorem unit (hd : ∀ a ∈ H, a.det = 1) (a : Entries H) : IsUnit a.val := by
  rw [Matrix.isUnit_iff_isUnit_det, hd _ a.property]
  exact isUnit_one

def perm [Finite (Entries H)] (hm : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H)
    (hd : ∀ a ∈ H, a.det = 1) (a : Entries H) : Equiv.Perm (Entries H) :=
  let r := fun x : Entries H => times H hm x a
  have hi : Function.Injective r := fun _ _ he =>
    Subtype.ext ((unit H hd a).mul_right_cancel (congrArg Subtype.val he))
  Equiv.ofBijective r ⟨hi, Finite.surjective_of_injective hi⟩

def tableau [Fintype (Entries H)] : V →ₗ[ℝ] EuclideanSpace ℝ (Entries H × Fin 3) where
  toFun v := WithLp.toLp 2 fun i => (matrixReal i.1.val).mulVec v i.2
  map_add' x y := by
    ext ⟨a,i⟩
    exact congrFun (Matrix.mulVec_add (matrixReal a.val) x y) i
  map_smul' c x := by
    ext ⟨a,i⟩
    exact congrFun (Matrix.mulVec_smul (matrixReal a.val) c x) i

theorem tableau_injective [Fintype (Entries H)] (h1 : 1 ∈ H) :
    Function.Injective (tableau H) := by
  intro x y he
  funext i
  have h := congrArg (fun z : EuclideanSpace ℝ (Entries H × Fin 3) => z (⟨1,h1⟩,i)) he
  change (matrixReal 1).mulVec x i = (matrixReal 1).mulVec y i at h
  rwa [map_one, Matrix.one_mulVec, Matrix.one_mulVec] at h

theorem tableau_norm [Fintype (Entries H)] (hm : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H)
    (hd : ∀ a ∈ H, a.det = 1) (a : Entries H) (x : V) :
    ‖tableau H ((matrixReal a.val).mulVec x)‖ = ‖tableau H x‖ := by
  let e := Equiv.prodCongr (perm H hm hd a) (Equiv.refl (Fin 3))
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp e (fun i => ‖tableau H x i‖ ^ 2))
  apply sum_congr rfl
  rintro ⟨b,i⟩ _
  change ‖(matrixReal b.val).mulVec ((matrixReal a.val).mulVec x) i‖ ^ 2 =
    ‖(matrixReal (b.val * a.val)).mulVec x i‖ ^ 2
  rw [Matrix.mulVec_mulVec, map_mul]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def coordinates (b : Basis (Fin 3) ℝ E) : Motion E →* R3 where
  toFun f := LinearMap.toMatrix b b f.toLinearEquiv.toLinearMap
  map_one' := LinearMap.toMatrix_one b
  map_mul' f g := LinearMap.toMatrix_mul b f.toLinearEquiv.toLinearMap g.toLinearEquiv.toLinearMap

theorem coordinates_inj (b : Basis (Fin 3) ℝ E) : Function.Injective (coordinates b) := fun _ _ h =>
  LinearIsometryEquiv.toLinearEquiv_injective
    (LinearEquiv.toLinearMap_injective ((LinearMap.toMatrix b b).injective h))

theorem matrix_entry (e : V ≃ₗ[ℝ] E) (M : R3) (hu : IsUnit M)
    (hn : ∀ x : V, ‖e (M.mulVec x)‖ = ‖e x‖) :
    ∃ f : Motion E, coordinates ((Pi.basisFun ℝ (Fin 3)).map e) f = M := by
  have hi : Function.Injective (Matrix.toLin' M) := Matrix.mulVec_injective_of_isUnit hu
  let T := LinearEquiv.ofBijective (Matrix.toLin' M) ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let f : Motion E :=
    { toLinearEquiv := e.symm.trans (T.trans e)
      norm_map' := fun y => by
        change ‖e (M.mulVec (e.symm y))‖ = ‖y‖
        rw [hn, e.apply_symm_apply] }
  refine ⟨f, ?_⟩
  ext i j
  change LinearMap.toMatrix _ _ f.toLinearEquiv.toLinearMap i j = _
  rw [LinearMap.toMatrix_apply, Basis.map_apply, Pi.basisFun_apply]
  change (Pi.basisFun ℝ (Fin 3)).repr
    (e.symm (e (M.mulVec (e.symm (e (Pi.single j 1)))))) i = _
  rw [Pi.basisFun_repr, e.symm_apply_apply, e.symm_apply_apply, Matrix.mulVec_single_one]
  rfl

theorem matrixReal_inj : Function.Injective matrixReal := by
  intro M N h
  ext i j
  exact Int.cast_injective (α := ℝ) (congrArg (fun A : R3 => A i j) h)

theorem image_group [Finite (Entries H)]
    (h1 : 1 ∈ H) (hm : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H)
    (hd : ∀ a ∈ H, a.det = 1) (b : Basis (Fin 3) ℝ E)
    (ρ : Entries H → Motion E) (hρ : ∀ a, coordinates b (ρ a) = matrixReal a.val) :
    ∃ R : Subgroup (Motion E), Finite R ∧ (∀ g : R, parity g.val = 1) ∧
      Crystallographic R ∧ ∃ e : R ≃ Entries H,
        ∀ a b : R, (e (a*b)).val = (e a).val * (e b).val := by
  have hinj : Function.Injective ρ := by
    intro a d h
    exact Subtype.ext (matrixReal_inj (by rw [← hρ, ← hρ, h]))
  let one : Entries H := ⟨1, h1⟩
  have ho : ρ one = 1 := by
    apply coordinates_inj b
    rw [hρ]
    change matrixReal 1 = coordinates b 1
    rw [map_one, map_one]
  have hmul (a d : Entries H) : ρ (times H hm a d) = ρ a * ρ d := by
    apply coordinates_inj b
    rw [map_mul, hρ, hρ, hρ]
    exact map_mul matrixReal _ _
  let R : Subgroup (Motion E) :=
    { carrier := Set.range ρ
      one_mem' := ⟨one, ho⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨d, rfl⟩
        exact ⟨_, hmul a d⟩
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        obtain ⟨d,he⟩ := (perm H hm hd a).surjective one
        have hh : times H hm d a = one := he
        exact ⟨d, (inv_eq_of_mul_eq_one_left ((hmul d a).symm.trans ((congrArg ρ hh).trans ho))).symm⟩ }
  let e : Entries H ≃ R := Equiv.ofInjective ρ hinj
  refine ⟨R, Finite.of_equiv _ e, ?_, ⟨b, ?_⟩, e.symm, ?_⟩
  · rintro ⟨_, a, rfl⟩
    change LinearMap.det (ρ a).toLinearEquiv.toLinearMap = _
    rw [← LinearMap.det_toMatrix b]
    change (coordinates b (ρ a)).det = _
    rw [hρ, matrixReal, ← RingHom.map_det, hd _ a.property, map_one]
  · rintro _ ⟨a, rfl⟩ i j
    refine ⟨a.val i j, ?_⟩
    have hv : LinearMap.toMatrix b b (ρ a).toLinearEquiv.toLinearMap i j = a.val i j :=
      congrArg (fun A : R3 => A i j) (hρ a)
    rw [LinearMap.toMatrix_apply] at hv
    exact hv
  · intro x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨d,rfl⟩ := e.surjective y
    have ht : e a * e d = e (times H hm a d) := Subtype.ext (hmul a d).symm
    rw [ht, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply]
    rfl

end OrbitBasis

open OrbitBasis in
theorem lattice_from_list (H : List (Matrix (Fin 3) (Fin 3) ℤ)) (h1 : 1 ∈ H)
    (hm : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (hd : ∀ a ∈ H, a.det = 1) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E), finrank ℝ E = 3 ∧
      ∃ R : Subgroup (Motion E), Finite R ∧ (∀ g : R, parity g.val = 1) ∧
        Crystallographic R ∧ ∃ e : R ≃ {m // m ∈ H},
          ∀ a b : R, (e (a*b)).val = (e a).val * (e b).val := by
  letI : Fintype (Entries H) := H.finite_toSet.fintype
  let E := LinearMap.range (tableau H)
  let e : V ≃ₗ[ℝ] E := LinearEquiv.ofInjective _ (tableau_injective H h1)
  have hdim : finrank ℝ E = 3 := e.finrank_eq.symm.trans (by simp [V])
  refine ⟨E, inferInstance, inferInstance, inferInstance, hdim, ?_⟩
  have hw (a : Entries H) : ∃ f : Motion E,
      coordinates ((Pi.basisFun ℝ (Fin 3)).map e) f = matrixReal a.val :=
    matrix_entry e _ ((unit H hd a).map matrixReal) (tableau_norm H hm hd a)
  choose ρ hρ using hw
  exact image_group H h1 hm hd _ ρ hρ

end PoleGeometry

namespace PoleGeometry
open Module Submodule Finset MulAction
open scoped RealInnerProductSpace

namespace Supply
abbrev Tile := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def pairDecEq {α β : Type} [DecidableEq α] [DecidableEq β] : DecidableEq (α × β) := inferInstance

instance : DecidableEq Tile := by
  repeat' first | refine @pairDecEq _ _ ?_ ?_ | infer_instance

abbrev Tile.a (x : Tile) := x.1
abbrev Tile.b (x : Tile) := x.2.1
abbrev Tile.c (x : Tile) := x.2.2.1
abbrev Tile.d (x : Tile) := x.2.2.2.1
abbrev Tile.e (x : Tile) := x.2.2.2.2.1
abbrev Tile.f (x : Tile) := x.2.2.2.2.2.1
abbrev Tile.g (x : Tile) := x.2.2.2.2.2.2.1
abbrev Tile.h (x : Tile) := x.2.2.2.2.2.2.2.1
abbrev Tile.i (x : Tile) := x.2.2.2.2.2.2.2.2

def Tile.mat (x : Tile) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![x.a,x.b,x.c; x.d,x.e,x.f; x.g,x.h,x.i]

def unit : Tile := ⟨1,0,0,0,1,0,0,0,1⟩

def mul (x y : Tile) : Tile :=
  ⟨x.a*y.a+x.b*y.d+x.c*y.g, x.a*y.b+x.b*y.e+x.c*y.h, x.a*y.c+x.b*y.f+x.c*y.i,
   x.d*y.a+x.e*y.d+x.f*y.g, x.d*y.b+x.e*y.e+x.f*y.h, x.d*y.c+x.e*y.f+x.f*y.i,
   x.g*y.a+x.h*y.d+x.i*y.g, x.g*y.b+x.h*y.e+x.i*y.h, x.g*y.c+x.h*y.f+x.i*y.i⟩

def det (x : Tile) :=
  x.a*x.e*x.i - x.a*x.f*x.h - x.b*x.d*x.i + x.b*x.f*x.g + x.c*x.d*x.h - x.c*x.e*x.g

theorem as_mul (x y : Tile) : (mul x y).mat = x.mat * y.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Tile.mat, mul,Matrix.mul_apply,Fin.sum_univ_three]

theorem as_det (x : Tile) : x.mat.det = det x := by
  simp [Matrix.det_fin_three, Tile.mat,det]

theorem as_unit : unit.mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem faithful : Function.Injective Tile.mat := by
  intro x y h
  have he (i j : Fin 3) := congrFun (congrFun h i) j
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))))))
  · exact he 0 0
  · exact he 0 1
  · exact he 0 2
  · exact he 1 0
  · exact he 1 1
  · exact he 1 2
  · exact he 2 0
  · exact he 2 1
  · exact he 2 2

def turn (r : ℕ) : Tile :=
  if r = 1 then unit else if r = 2 then ⟨-1,0,0,0,-1,0,0,0,1⟩
  else ⟨0,-1,0,1, (if r = 3 then -1 else if r = 4 then 0 else 1),0,0,0,1⟩

def reverseAxis : Tile := ⟨0,1,0,1,0,0,0,0,-1⟩
def diagonal : Tile := ⟨0,0,1,1,0,0,0,1,0⟩
def quarter : Tile := turn 4

def powT (x : Tile) : ℕ → Tile
  | 0 => unit
  | n+1 => mul (powT x n) x

abbrev Signed := Tile × Bool

instance : DecidableEq Signed := @pairDecEq Tile Bool inferInstance inferInstance

def axial (n r u : ℕ) : List Signed :=
  let a := (List.range r).map fun j =>
    (powT (turn r) j, decide (u = r ∧ 2 ∣ r ∧ j % 2 = 1))
  if n = r then a else a ++ a.map fun t =>
    (mul reverseAxis t.1, if u = 2 ∧ r ≠ 2 then true else t.2)

def tetra : List Signed :=
  [unit, turn 2, (⟨-1,0,0,0,1,0,0,0,-1⟩ : Tile), (⟨1,0,0,0,-1,0,0,0,-1⟩ : Tile)].flatMap
    fun d => (List.range 3).map fun j => (mul d (powT diagonal j), false)

def supply (p : Code) : List Signed :=
  if p.1 ≤ 2*p.2.1 then axial p.1 p.2.1 p.2.2
  else if p.2.1 = 3 then tetra
  else tetra ++ tetra.map fun t => (mul quarter t.1,decide (p.2.2 = 4))

def period (x : Tile) : ℕ :=
  if x = unit then 1 else if mul x x = unit then 2 else if powT x 3 = unit then 3
  else if powT x 4 = unit then 4 else if powT x 6 = unit then 6 else 0

def Rule (p : Code) (l : List Signed) : Prop :=
  l.length = p.1 ∧ (l.map Prod.fst).Nodup ∧ (unit,false) ∈ l ∧
  (∀ x ∈ l, det x.1 = 1 ∧ 0 < period x.1 ∧ period x.1 ≤ p.2.1 ∧
    (x.2 = true → period x.1 ≤ p.2.2)) ∧ (∃ x ∈ l, period x.1 = p.2.1) ∧
  (2 ≤ p.2.2 → ∃ x ∈ l, x.2 = true ∧ period x.1 = p.2.2) ∧
  (∀ x ∈ l, ∀ y ∈ l, (mul x.1 y.1, xor x.2 y.2) ∈ l)

instance ruleDec (p : Code) (l : List Signed) : Decidable (Rule p l) := by
  unfold Rule
  repeat' first | refine @instDecidableAnd _ _ ?_ ?_ | infer_instance

end Supply

end PoleGeometry

namespace PoleGeometry
open Module Submodule Finset MulAction
open scoped RealInnerProductSpace

namespace Supply
theorem certificates : ∀ p ∈ codes, Rule p (supply p) := by decide +kernel
end Supply

end PoleGeometry

namespace PoleGeometry.Supply

open Module

theorem extract {p : Code} {l : List Signed} (h : Rule p l) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E), finrank ℝ E = 3 ∧
      ∃ R : Subgroup (Motion E), Finite R ∧ (∀ g : R, parity g.val = 1) ∧
        Crystallographic R ∧ Nat.card R = p.1 ∧
        ∃ t : R → Signed, (∀ x, t x ∈ l) ∧ (∀ y ∈ l, ∃ x, t x = y) ∧
          (∀ a b, t (a*b) = (mul (t a).1 (t b).1, xor (t a).2 (t b).2)) ∧
          (∀ a, (t a).1 = unit ↔ a = 1) := by
  classical
  obtain ⟨hl, hnd, hu, hd, _, _, hm⟩ := h
  let H := l.map fun x => x.1.mat
  have hc : H.Nodup := by
    have h := hnd.map faithful
    rw [List.map_map] at h
    exact h
  have h1 : 1 ∈ H := List.mem_map.mpr ⟨(unit, false), hu, as_unit⟩
  have hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact List.mem_map.mpr ⟨_, hm x hx y hy, as_mul _ _⟩
  have hdet : ∀ a ∈ H, a.det = 1 := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact (as_det x.1).trans (hd x hx).1
  obtain ⟨E, nE, iE, fE, h3, R, hR, hp, hg, e, he⟩ :=
    lattice_from_list H h1 hmul hdet
  refine ⟨E,nE,iE,fE,h3,R,hR,hp,hg,?_,?_⟩
  · rw [Nat.card_congr e]
    change Nat.card {m | m ∈ H} = p.1
    rw [Nat.card_coe_set_eq, ← List.coe_toFinset, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup hc, List.length_map, hl]
  have ht (g : R) : ∃ x ∈ l, x.1.mat = (e g).val := List.mem_map.mp (e g).property
  choose t ht hmats using ht
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨g, hge⟩ := e.surjective ⟨y.1.mat, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
    refine ⟨g, List.inj_on_of_nodup_map hnd (ht g) hy (faithful ?_)⟩
    rw [hmats, hge]
  · intro a b
    apply List.inj_on_of_nodup_map hnd (ht (a*b)) (hm _ (ht a) _ (ht b))
    apply faithful
    change (t (a*b)).1.mat = (mul (t a).1 (t b).1).mat
    rw [hmats, he, as_mul, hmats, hmats]
  · obtain ⟨a,ha⟩ := e.surjective ⟨1,h1⟩
    have hao : a = 1 := by
      apply mul_left_cancel (a := a)
      rw [mul_one]
      apply e.injective
      apply Subtype.ext
      rw [he, ha]
      exact one_mul _
    rw [hao] at ha
    intro x
    rw [← faithful.eq_iff, hmats, as_unit]
    exact ⟨fun hx => e.injective (Subtype.ext (by rw [ha]; exact hx)),
      fun hx => by rw [hx, ha]⟩

end PoleGeometry.Supply

namespace PoleGeometry.Supply

section Period

variable {H : Type*} [Group H] [Finite H]

theorem period_order (t : H → Signed)
    (hm : ∀ a b, t (a*b) = (mul (t a).1 (t b).1, xor (t a).2 (t b).2))
    (ho : ∀ a, (t a).1 = unit ↔ a = 1) (a : H) (hp : 0 < period (t a).1) :
    period (t a).1 = orderOf a := by
  have hpow (k : ℕ) : (t (a^k)).1 = powT (t a).1 k := by
    induction k with
    | zero => rw [pow_zero,powT]; exact (ho 1).mpr rfl
    | succ k ih => rw [pow_succ,hm,powT]; exact congrArg (fun y => mul y (t a).1) ih
  have hd (k : ℕ) : powT (t a).1 k = unit ↔ orderOf a ∣ k := by
    rw [← hpow,ho,orderOf_dvd_iff_pow_eq_one]
  have h1 : (t a).1 = unit ↔ orderOf a ∣ 1 := by rw [ho,orderOf_dvd_iff_pow_eq_one,pow_one]
  have h2 : mul (t a).1 (t a).1 = unit ↔ orderOf a ∣ 2 := by
    rw [orderOf_dvd_iff_pow_eq_one,sq,← ho,hm]
  simp only [period,h1,h2,hd] at hp ⊢
  have hb : orderOf a ≤ 6 := by
    by_contra! hz
    have hn (k : ℕ) (hk : 0 < k) (hl : k ≤ 6) : ¬ orderOf a ∣ k :=
      fun h => hz.not_ge ((Nat.le_of_dvd hk h).trans hl)
    simp [hn 1 (by decide) (by decide),hn 2 (by decide) (by decide),
      hn 3 (by decide) (by decide),hn 4 (by decide) (by decide),
      hn 6 (by decide) (by decide)] at hp
  have ho' := orderOf_pos a
  generalize orderOf a = m at hp hb ho' ⊢
  interval_cases m <;> first | decide | exact absurd hp (by decide)

theorem interpret {p : Code} {l : List Signed} (h : Rule p l) (t : H → Signed)
    (ht : ∀ x, t x ∈ l) (hs : ∀ y ∈ l, ∃ x, t x = y)
    (hm : ∀ a b, t (a*b) = (mul (t a).1 (t b).1, xor (t a).2 (t b).2))
    (ho : ∀ a, (t a).1 = unit ↔ a = 1) :
    Highest H p.2.1 ∧ (2 ≤ p.2.2 → ∃ K : Subgroup H, K.index = 2 ∧ Peak K p.2.2) := by
  obtain ⟨_,_,_,hr,⟨y,hy,hmax⟩,hu,_⟩ := h
  have he (a : H) := period_order t hm ho a (hr _ (ht a)).2.1
  obtain ⟨a,rfl⟩ := hs y hy
  refine ⟨⟨⟨a,(he a).symm.trans hmax⟩,?_⟩,?_⟩
  · rintro _ ⟨b,rfl⟩
    exact (he b).symm.trans_le (hr _ (ht b)).2.2.1
  intro hu'
  obtain ⟨z,hz,hneg,hpeak⟩ := hu hu'
  obtain ⟨b,rfl⟩ := hs z hz
  have hx (x y : H) : (t (x*y)).2 = xor (t x).2 (t y).2 :=
    congrArg Prod.snd (hm x y)
  have hid : (t 1).2 = false := by simpa using hx 1 1
  let K : Subgroup H := {
    carrier := {x | (t x).2 = false}
    one_mem' := hid
    mul_mem' := by
      intro x y hx' hy'
      change (t x).2 = false at hx'
      change (t y).2 = false at hy'
      change (t (x*y)).2 = false
      rw [hx,hx',hy']
      rfl
    inv_mem' := by
      intro x hx'
      change (t x).2 = false at hx'
      change (t x⁻¹).2 = false
      simpa [hx',hid] using (hx x⁻¹ x).symm }
  refine ⟨K,Subgroup.index_eq_two_iff.mpr ⟨b,?_⟩,⟨⟨b,?_,(he b).symm.trans hpeak⟩,?_⟩⟩
  · intro x
    change Xor' ((t (x*b)).2 = false) ((t x).2 = false)
    rw [hx,hneg]
    cases (t x).2 <;> decide
  · change (t b).2 ≠ false
    simp [hneg]
  · rintro _ ⟨x,hx',rfl⟩
    change (t x).2 ≠ false at hx'
    exact (he x).symm.trans_le ((hr _ (ht x)).2.2.2 (by simpa using hx'))

end Period

end PoleGeometry.Supply

namespace PoleGeometry
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem deploy (R : Subgroup (Motion E)) [Finite R] (h3 : finrank ℝ E = 3)
    (hd : ∀ g : R, parity g.val = 1) (hl : Crystallographic R) {p : Code}
    (hn : Nat.card R = p.1) (hr : Highest R p.2.1)
    (hu : 2 ≤ p.2.2 → ∃ K : Subgroup R, K.index = 2 ∧ Peak K p.2.2) :
    ∃ H : Subgroup (Motion E), Finite H ∧ Crystallographic H ∧ Assigned H p := by
  have hi : rotate (inversion : Motion E) = 1 := by
    simpa using inverse_rotation h3 (1 : Motion E)
  have hf (r : R) : rotate r.val = r.val := by rw [rotate_apply, if_pos (hd r)]
  by_cases h₁ : p.2.2 = 1
  · let H := R.comap rotate
    have hp : projection H = R := by
      ext f
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact hg
      · intro h
        have e := hf ⟨f,h⟩
        exact ⟨f,show rotate f ∈ R by rw [show rotate f = f from e]; exact h,e⟩
    have hc := (projection_lattice H).mp (by rwa [hp])
    letI : Finite H := full_finite R
    refine ⟨H,inferInstance,hc,realized H h3 hc ?_⟩
    unfold Intrinsic
    rw [hp]
    exact ⟨hn.symm,hr,.inl ⟨show rotate inversion ∈ R by rw [hi]; exact R.one_mem,h₁⟩⟩
  obtain ⟨K,hs⟩ : ∃ K : Subgroup R, (K = ⊤ ∧ p.2.2 = 0) ∨
      (K.index = 2 ∧ Peak K p.2.2) := by
    by_cases h₀ : p.2.2 = 0
    · exact ⟨⊤,.inl ⟨rfl,h₀⟩⟩
    obtain ⟨K,hK⟩ := hu (by omega)
    exact ⟨K,.inr hK⟩
  have hk : K = ⊤ ∨ K.index = 2 := hs.imp And.left And.left
  let t := twist R K hk
  let H := t.range
  have ht (x : R) : rotate (t x) = x.val :=
    (twist_correct h3 (fun f h => hd ⟨f,h⟩) K hk x).1
  have hp : projection H = R := by
    ext f
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      rw [ht]
      exact x.property
    · intro h
      exact ⟨t ⟨f,h⟩,⟨⟨f,h⟩,rfl⟩,ht ⟨f,h⟩⟩
  have ha : inversion ∉ H := by
    rintro ⟨x,hx⟩
    have ex : x = 1 := Subtype.ext ((ht x).symm.trans ((congrArg rotate hx).trans hi))
    rw [ex,map_one] at hx
    have h := inv_sign h3
    rw [← hx,map_one] at h
    norm_num at h
  have hb : H.subgroupOf R = K := by
    ext r
    constructor
    · rintro ⟨x,hx⟩
      have he : x = r := Subtype.ext ((ht x).symm.trans ((congrArg rotate hx).trans (hf r)))
      subst x
      exact (twist_correct h3 (fun f h => hd ⟨f,h⟩) K hk r).2.mp
        ((congrArg parity hx).trans (hd r))
    · intro h
      exact ⟨r,by rw [twist_apply, if_pos h]; rfl⟩
  have hc := (projection_lattice H).mp (by rwa [hp])
  letI : Finite H := twist_finite R K hk
  refine ⟨H,inferInstance,hc,realized H h3 hc ?_⟩
  unfold Intrinsic
  rw [hp]
  refine ⟨hn.symm,hr,.inr ⟨ha,?_⟩⟩
  rw [hb]
  exact hs

theorem all_codes (p : Code) (hp : p ∈ codes) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E), finrank ℝ E = 3 ∧
      ∃ H : Subgroup (Motion E), Finite H ∧ Crystallographic H ∧ Assigned H p := by
  have cert := Supply.certificates p hp
  obtain ⟨E,_,_,_,h3,R,hf,hd,hl,hn,t,ht,hs,hm,ho⟩ := Supply.extract cert
  obtain ⟨hr,hu⟩ := Supply.interpret cert t ht hs hm ho
  exact ⟨E,inferInstance,inferInstance,inferInstance,h3,deploy R h3 hd hl hn hr hu⟩

end PoleGeometry

namespace PoleGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem lattice_finite (G : Subgroup (Motion E)) (hl : Crystallographic G) : Finite G := by
  obtain ⟨b,hb⟩ := hl
  choose z hz using fun (g : G) (i j : Fin 3) => hb g.val g.property i j
  let c (i : Fin 3) := (b.coord i).toContinuousLinearMap
  choose N hN using fun i j => exists_nat_gt (‖c i‖ * ‖b j‖)
  have bound (g : G) (i j : Fin 3) : |z g i j| ≤ (N i j : ℤ) := by
    have he : |(z g i j : ℝ)| ≤ (N i j : ℝ) := by
      rw [← hz, ← Real.norm_eq_abs]
      change ‖c i (g.val (b j))‖ ≤ _
      refine ((c i).le_opNorm _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact (hN i j).le
    exact_mod_cast he
  let a : G → ∀ i j, Finset.Icc (-(N i j : ℤ)) (N i j : ℤ) :=
    fun g i j => ⟨z g i j,Finset.mem_Icc.mpr (abs_le.mp (bound g i j))⟩
  apply Finite.of_injective a
  intro f g h
  have hm : f.val.toLinearEquiv.toLinearMap = g.val.toLinearEquiv.toLinearMap := by
    apply b.ext
    intro j
    apply b.repr.injective
    ext i
    change b.repr (f.val (b j)) i = b.repr (g.val (b j)) i
    rw [hz,hz]
    exact congrArg (fun q : ℤ => (q : ℝ))
      (congrArg Subtype.val (congrFun (congrFun h i) j))
  exact Subtype.ext (LinearIsometryEquiv.ext (fun x => LinearMap.congr_fun hm x))

end PoleGeometry

namespace PoleGeometry
open Module

theorem lattice_dimension {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : Subgroup (Motion E)) (hl : Crystallographic G) : finrank ℝ E = 3 := by
  obtain ⟨b,_⟩ := hl
  exact b.equivFun.finrank_eq.trans (by simp)

theorem classification :
    codes.card = 32 ∧ (codes.image system).card = 7 ∧
    (∀ p ∈ codes, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E), finrank ℝ E = 3 ∧
      ∃ H : Subgroup (Motion E), Finite H ∧ Crystallographic H ∧ Assigned H p) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Subgroup (Motion E)), Crystallographic G →
      ∃! p : Code, p ∈ codes ∧ Assigned G p ∧
        {s : System | MetricSystem G s} = {system p} ∧
        ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
          (J : Subgroup (Motion F)), Crystallographic J →
          (Conjugate G J ↔ Assigned J p) := by
  refine ⟨codes_count,seven,all_codes,?_⟩
  intro E _ _ _ G hl
  have h3 := lattice_dimension G hl
  letI := lattice_finite G hl
  obtain ⟨p,hc,hp⟩ := assignment G h3 hl
  have hs : {s : System | MetricSystem G s} = {system p} :=
    Set.ext fun s => (assigned_metric_iff G h3 hl hp s).trans eq_comm
  refine ⟨p,⟨hc,hp,hs,?_⟩,fun q hq => unique_code G hq.2.1 hp⟩
  intro F _ _ _ J hj
  have hF := lattice_dimension J hj
  letI := lattice_finite J hj
  obtain ⟨q,_,hq⟩ := assignment J hF hj
  rw [conjugate_iff G J h3 hF hl hj hp hq]
  exact ⟨fun e => e.symm ▸ hq,fun h => unique_code J h hq⟩

end PoleGeometry

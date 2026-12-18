import Mathlib

/- Derive the Prigogine–Defay ratio of the heat-capacity, compressibility and expansion responses and why it equals one when a single internal parameter relaxes. -/

noncomputable section
namespace W35O.T0270

open Filter Set Topology

abbrev TP := ℝ × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : TP × E → ℝ} {z : TP → E} {x : TP}

def jump (G : TP × E → ℝ) (z : TP → E) (x a b : TP) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ G (y, z x) (b, 0)) x a -
  fderiv ℝ (fun y => fderiv ℝ G (y, z y) (b, 0)) x a

theorem slope_along_graph
    (h₂ : DifferentiableAt ℝ (fderiv ℝ G) (x, z x))
    (hz : DifferentiableAt ℝ z x) (a : TP) (w : TP × E) :
    fderiv ℝ (fun y => fderiv ℝ G (y, z y) w) x a =
    fderiv ℝ (fderiv ℝ G) (x, z x) (a, fderiv ℝ z x a) w := by
  have hd := h₂.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hz.hasFDerivAt)
  have he := (hd.clm_apply (hasFDerivAt_const w x)).fderiv
  simpa [Function.comp_def] using DFunLike.congr_fun he a

theorem response_identity
    (h₁ : ∀ᶠ y in 𝓝 (x, z x), DifferentiableAt ℝ G y)
    (h₂ : DifferentiableAt ℝ (fderiv ℝ G) (x, z x))
    (hz : DifferentiableAt ℝ z x)
    (hm : ∀ᶠ y in 𝓝 x, IsLocalMin (fun e => G (y, e)) (z y)) (a b : TP) :
    jump G z x a b =
      fderiv ℝ (fderiv ℝ G) (x, z x) (0, fderiv ℝ z x a) (0, fderiv ℝ z x b) := by
  let v := fderiv ℝ z x a
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G (y, z y) :=
    (continuousAt_id.prodMk hz.continuousAt).eventually h₁
  have stat : (fun y => fderiv ℝ G (y, z y) (0, v)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hm, hd] with y hy hd'
    have h := hy.hasFDerivAt_eq_zero (hd'.hasFDerivAt.comp (z y)
      ((hasFDerivAt_const y (z y)).prodMk (hasFDerivAt_id (z y))))
    simpa using DFunLike.congr_fun h v
  have hs := DFunLike.congr_fun (stat.fderiv_eq (𝕜 := ℝ)) b
  rw [slope_along_graph h₂ hz] at hs
  simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply] at hs
  have symm := second_derivative_symmetric_of_eventually_of_real
    (h₁.mono fun _ h => h.hasFDerivAt) h₂.hasFDerivAt
  rw [symm, show (b, fderiv ℝ z x b) =
    ((b, 0) : TP × E) + (0, fderiv ℝ z x b) by simp, map_add] at hs
  unfold jump
  rw [slope_along_graph (z := fun _ => z x) h₂ (differentiableAt_const _) a,
      slope_along_graph h₂ hz, fderiv_const_apply, ContinuousLinearMap.zero_apply,
      show (a, fderiv ℝ z x a) = ((a, 0) : TP × E) + (0, v) by simp [v],
      map_add, ContinuousLinearMap.add_apply]
  change _ = fderiv ℝ (fderiv ℝ G) (x, z x) (0, v) (0, fderiv ℝ z x b)
  linarith

theorem curvature_nonneg {f d : ℝ → ℝ} {k : ℝ}
    (hm : IsLocalMin f 0) (hd : ∀ᶠ t in 𝓝 0, HasDerivAt f (d t) t)
    (hk : HasDerivAt d k 0) : 0 ≤ k := by
  by_contra! hn
  have hz := hm.hasDerivAt_eq_zero hd.self_of_nhds
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), d t < 0 := by
    filter_upwards [self_mem_nhdsWithin,
      hk.tendsto_slope_zero_right.eventually (gt_mem_nhds hn)] with t ht h
    change t⁻¹ • (d (0 + t) - d 0) < 0 at h
    rw [hz, zero_add, sub_zero, smul_eq_mul] at h
    exact lt_of_not_ge fun h' => h.not_ge (mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) h')
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hneg
  obtain ⟨v, hv, hv'⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    ((hd.and (show ∀ᶠ t in 𝓝 0, f 0 ≤ f t from hm)).filter_mono nhdsWithin_le_nhds)
  have hpos : 0 < min u v := lt_min hu hv
  have sub : Icc 0 (min u v) ⊆ Icc 0 v := Icc_subset_Icc_right (min_le_right _ _)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f d hpos
    (fun y hy => (hv' (sub hy)).1.continuousAt.continuousWithinAt)
    (fun y hy => (hv' (sub (Ioo_subset_Icc_self hy))).1)
  have hlt : d t < 0 := hu' ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩
  rw [he] at hlt
  exact hlt.not_ge (div_nonneg
    (sub_nonneg.mpr (hv' (sub (right_mem_Icc.mpr hpos.le))).2) (sub_nonneg.mpr hpos.le))

theorem stable_hessian
    (h₁ : ∀ᶠ y in 𝓝 (x, z x), DifferentiableAt ℝ G y)
    (h₂ : DifferentiableAt ℝ (fderiv ℝ G) (x, z x))
    (hm : IsLocalMin (fun e => G (x, e)) (z x)) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ G) (x, z x) (0, v) (0, v) := by
  let r := fun t : ℝ => z x + t • v
  have hr (t : ℝ) : HasDerivAt r v t := by
    simpa [r] using ((hasDerivAt_id' t).smul_const v).const_add (z x)
  have hq (t : ℝ) := (hasDerivAt_const t x).prodMk (hr t)
  have hz : r 0 = z x := by simp [r]
  have hm' : IsLocalMin (fun t => G (x, r t)) 0 := by
    change ∀ᶠ t in 𝓝 0, G (x, r 0) ≤ G (x, r t)
    rw [hz]
    exact (hr 0).continuousAt.eventually (by rw [hz]; exact hm)
  have ha : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ G (x, r t) :=
    (hq 0).continuousAt.eventually (by simpa only [hz] using h₁)
  apply curvature_nonneg (d := fun t => fderiv ℝ G (x, r t) (0, v)) hm'
  · filter_upwards [ha] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hq t)
  · have hh : HasDerivAt (fun t => fderiv ℝ G (x, r t))
        (fderiv ℝ (fderiv ℝ G) (x, z x) (0, v)) 0 := by
      rw [← hz] at h₂ ⊢
      exact h₂.hasFDerivAt.comp_hasDerivAt 0 (hq 0)
    simpa only [map_zero, add_zero] using hh.clm_apply (hasDerivAt_const 0 (0, v))

theorem jump_bound
    (h₁ : ∀ᶠ y in 𝓝 (x, z x), DifferentiableAt ℝ G y)
    (h₂ : DifferentiableAt ℝ (fderiv ℝ G) (x, z x))
    (hz : DifferentiableAt ℝ z x)
    (hm : ∀ᶠ y in 𝓝 x, IsLocalMin (fun e => G (y, e)) (z y)) (a b : TP) :
    jump G z x a b ^ 2 ≤ jump G z x a a * jump G z x b b := by
  let A : TP × E := (0, fderiv ℝ z x a)
  let B : TP × E := (0, fderiv ℝ z x b)
  let H := fderiv ℝ (fderiv ℝ G) (x, z x)
  simp only [response_identity h₁ h₂ hz hm]
  have hs : H B A = H A B := second_derivative_symmetric_of_eventually_of_real
    (h₁.mono fun _ h => h.hasFDerivAt) h₂.hasFDerivAt B A
  have hq (t : ℝ) : 0 ≤ H A A * (t * t) + (2 * H A B) * t + H B B := by
    have hn : 0 ≤ H (t • A + B) (t • A + B) := by
      have e : t • A + B = ((0, t • fderiv ℝ z x a + fderiv ℝ z x b) : TP × E) := by
        apply Prod.ext
        · change t • (0 : TP) + 0 = 0
          simp
        · rfl
      rw [e]
      exact stable_hessian h₁ h₂ hm.self_of_nhds _
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hs] at hn
    linarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  change H A B ^ 2 ≤ H A A * H B B
  linarith

theorem scalar_rank {G : TP × ℝ → ℝ} {z : TP → ℝ}
    (h₁ : ∀ᶠ y in 𝓝 (x, z x), DifferentiableAt ℝ G y)
    (h₂ : DifferentiableAt ℝ (fderiv ℝ G) (x, z x))
    (hz : DifferentiableAt ℝ z x)
    (hm : ∀ᶠ y in 𝓝 x, IsLocalMin (fun e => G (y, e)) (z y)) (a b : TP) :
    jump G z x a b ^ 2 = jump G z x a a * jump G z x b b := by
  have unit (u : TP) : ((0, fderiv ℝ z x u) : TP × ℝ) =
      (fderiv ℝ z x u) • ((0, 1) : TP × ℝ) := by
    apply Prod.ext
    · exact (smul_zero (fderiv ℝ z x u) (A := TP)).symm
    · exact (mul_one _).symm
  simp only [response_identity h₁ h₂ hz hm, unit a, unit b, map_smul,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

def entropy (G : TP × E → ℝ) (z : TP → E) (x : TP) : ℝ :=
  -fderiv ℝ G (x, z x) ((1, 0), 0)

def volume (G : TP × E → ℝ) (z : TP → E) (x : TP) : ℝ :=
  fderiv ℝ G (x, z x) ((0, 1), 0)

def ΔCp (G : TP × E → ℝ) (z : TP → E) (x : TP) : ℝ :=
  x.1 * (fderiv ℝ (entropy G z) x (1, 0) -
    fderiv ℝ (entropy G (fun _ => z x)) x (1, 0))

def Δκ (G : TP × E → ℝ) (z : TP → E) (x : TP) : ℝ :=
  -(fderiv ℝ (volume G z) x (0, 1) -
    fderiv ℝ (volume G (fun _ => z x)) x (0, 1)) / volume G z x

def Δα (G : TP × E → ℝ) (z : TP → E) (x : TP) : ℝ :=
  (fderiv ℝ (volume G z) x (1, 0) -
    fderiv ℝ (volume G (fun _ => z x)) x (1, 0)) / volume G z x

def ratio (G : TP × E → ℝ) (z : TP → E) (x : TP) : Option ℝ :=
  let d := x.1 * volume G z x * Δα G z x ^ 2
  if d = 0 then none else some (ΔCp G z x * Δκ G z x / d)

theorem response_determinant (hV : volume G z x ≠ 0) :
    ΔCp G z x * Δκ G z x - x.1 * volume G z x * Δα G z x ^ 2 =
      x.1 / volume G z x * (jump G z x (1, 0) (1, 0) * jump G z x (0, 1) (0, 1) -
        jump G z x (1, 0) (0, 1) ^ 2) := by
  have hC : ΔCp G z x = x.1 * jump G z x (1, 0) (1, 0) := by
    unfold ΔCp entropy jump
    rw [fderiv_fun_neg, fderiv_fun_neg, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.neg_apply, neg_sub_neg]
  have hK : Δκ G z x = jump G z x (0, 1) (0, 1) / volume G z x := by
    unfold Δκ
    rw [neg_sub]
    rfl
  have hA : Δα G z x = -jump G z x (1, 0) (0, 1) / volume G z x := by
    unfold Δα jump
    rw [neg_sub]
    rfl
  rw [hC, hK, hA]
  field_simp

theorem prigogine_defay_bound
    (h₁ : ∀ᶠ y in 𝓝 (x, z x), DifferentiableAt ℝ G y)
    (h₂ : DifferentiableAt ℝ (fderiv ℝ G) (x, z x))
    (hz : DifferentiableAt ℝ z x)
    (hm : ∀ᶠ y in 𝓝 x, IsLocalMin (fun e => G (y, e)) (z y))
    (hT : 0 < x.1) (hV : 0 < volume G z x) :
    x.1 * volume G z x * Δα G z x ^ 2 ≤ ΔCp G z x * Δκ G z x ∧
      ∀ r, ratio G z x = some r → 1 ≤ r := by
  have h := mul_nonneg (div_pos hT hV).le
    (sub_nonneg.mpr (jump_bound h₁ h₂ hz hm (1, 0) (0, 1)))
  rw [← response_determinant hV.ne', sub_nonneg] at h
  refine ⟨h, ?_⟩
  intro r hr
  unfold ratio at hr
  dsimp only at hr
  split at hr
  · contradiction
  · next hne =>
    rw [← Option.some.inj hr, one_le_div (lt_of_le_of_ne
      (mul_nonneg (mul_pos hT hV).le (sq_nonneg _)) (Ne.symm hne))]
    exact h

theorem one_parameter {G : TP × ℝ → ℝ} {z : TP → ℝ}
    (h₁ : ∀ᶠ y in 𝓝 (x, z x), DifferentiableAt ℝ G y)
    (h₂ : DifferentiableAt ℝ (fderiv ℝ G) (x, z x))
    (hz : DifferentiableAt ℝ z x)
    (hm : ∀ᶠ y in 𝓝 x, IsLocalMin (fun e => G (y, e)) (z y))
    (hT : x.1 ≠ 0) (hV : volume G z x ≠ 0) :
    ΔCp G z x * Δκ G z x = x.1 * volume G z x * Δα G z x ^ 2 ∧
      ratio G z x = if Δα G z x = 0 then none else some 1 := by
  have h := response_determinant hV
  rw [scalar_rank h₁ h₂ hz hm, sub_self, mul_zero, sub_eq_zero] at h
  refine ⟨h, ?_⟩
  by_cases ha : Δα G z x = 0
  · simp [ratio, ha]
  · have hn := mul_ne_zero (mul_ne_zero hT hV) (pow_ne_zero 2 ha)
    simp only [ratio, h, if_neg hn, if_neg ha, div_self hn]

end W35O.T0270

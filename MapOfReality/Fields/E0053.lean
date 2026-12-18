import Mathlib

noncomputable section
namespace W36_E0053
open scoped RealInnerProductSpace
open Metric Filter Topology Set

def force {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
    (s : ℝ) (p : ι → E) (c : ι → ℝ) (x : E) : E :=
  s • ∑ i, (c i * ‖x - p i‖⁻¹ ^ 3) • (x - p i)

def energy {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]
    (s : ℝ) (p : ι → E) (c : ι → ℝ) (x : E) : ℝ :=
  s * ∑ i, c i * ‖x - p i‖⁻¹

theorem kernel_fderiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a x : E}
    (h : x ≠ a) :
    HasFDerivAt (fun y : E => ‖y - a‖⁻¹) (-(‖x - a‖⁻¹ ^ 3) • innerSL ℝ (x - a)) x := by
  have hn : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have h1 : HasFDerivAt (fun y : E => ‖y - a‖ ^ 2) (2 • innerSL ℝ (x - a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  have h2 : HasFDerivAt (fun y : E => ‖y - a‖)
      ((1 / (2 * ‖x - a‖)) • (2 • innerSL ℝ (x - a))) x := by
    simpa using h1.sqrt (pow_ne_zero 2 hn)
  have h3 : HasFDerivAt (fun y : E => ‖y - a‖⁻¹)
      ((-(‖x - a‖ ^ 2)⁻¹) • ((1 / (2 * ‖x - a‖)) • (2 • innerSL ℝ (x - a)))) x :=
    (hasDerivAt_inv hn).comp_hasFDerivAt x h2
  refine h3.congr_fderiv ?_
  ext v
  simp
  field_simp

theorem energy_fderiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    [Fintype ι] (s : ℝ) (p : ι → E) (c : ι → ℝ) {x : E} (hx : ∀ i, x ≠ p i) :
    HasFDerivAt (energy s p c) (-innerSL ℝ (force s p c x)) x := by
  have h : HasFDerivAt (fun y : E => s * ∑ i, c i * ‖y - p i‖⁻¹)
      (s • ∑ i, c i • (-(‖x - p i‖⁻¹ ^ 3) • innerSL ℝ (x - p i))) x :=
    (HasFDerivAt.fun_sum fun i _ => (kernel_fderiv (hx i)).const_mul (c i)).const_mul s
  refine h.congr_fderiv ?_
  ext v
  simp [force, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem energy_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    [Fintype ι] (s : ℝ) (p : ι → E) (c : ι → ℝ) (x e : E) {t : ℝ}
    (hx : ∀ i, x + t • e ≠ p i) :
    HasDerivAt (fun τ : ℝ => energy s p c (x + τ • e)) (-⟪force s p c (x + t • e), e⟫) t := by
  have hline : HasDerivAt (fun τ : ℝ => x + τ • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  exact (energy_fderiv s p c hx).comp_hasDerivAt t hline

theorem force_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    [Fintype ι] (s : ℝ) (p : ι → E) (c : ι → ℝ) (y e : E) :
    ⟪force s p c y, e⟫ = s * ∑ i, c i * (‖y - p i‖⁻¹ ^ 3 * ⟪y - p i, e⟫) := by
  simp only [force, real_inner_smul_left, sum_inner, mul_assoc]

theorem force_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    [Fintype ι] (s : ℝ) (p : ι → E) (c : ι → ℝ) (x e : E) {t : ℝ}
    (hx : ∀ i, x + t • e ≠ p i) :
    HasDerivAt (fun τ : ℝ => ⟪force s p c (x + τ • e), e⟫)
      (s * ∑ i, c i * (‖x + t • e - p i‖⁻¹ ^ 3 * ‖e‖ ^ 2
        - 3 * ‖x + t • e - p i‖⁻¹ ^ 5 * ⟪x + t • e - p i, e⟫ ^ 2)) t := by
  have hline : HasDerivAt (fun τ : ℝ => x + τ • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  have hterm : ∀ i, HasDerivAt
      (fun τ : ℝ => ‖x + τ • e - p i‖⁻¹ ^ 3 * ⟪x + τ • e - p i, e⟫)
      (‖x + t • e - p i‖⁻¹ ^ 3 * ‖e‖ ^ 2
        - 3 * ‖x + t • e - p i‖⁻¹ ^ 5 * ⟪x + t • e - p i, e⟫ ^ 2) t := by
    intro i
    have hk0 := (kernel_fderiv (hx i)).comp_hasDerivAt t hline
    have hk : HasDerivAt (fun τ : ℝ => ‖x + τ • e - p i‖⁻¹)
        (-(‖x + t • e - p i‖⁻¹ ^ 3) * ⟪x + t • e - p i, e⟫) t := hk0
    have hin : HasDerivAt (fun τ : ℝ => ⟪x + τ • e - p i, e⟫) (‖e‖ ^ 2) t := by
      simpa [real_inner_self_eq_norm_sq] using
        (hline.sub_const (p i)).inner ℝ (hasDerivAt_const t e)
    refine ((hk.fun_pow 3).fun_mul hin).congr_deriv ?_
    ring
  have hsum := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (hterm i).const_mul (c i)).const_mul s
  simp only [force_inner]
  exact hsum

theorem gauss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : Type*}
    [Fintype κ] (b : OrthonormalBasis κ ℝ E) (hκ : Fintype.card κ = 3) (w : E) :
    ∑ k, (‖w‖⁻¹ ^ 3 * ‖b k‖ ^ 2 - 3 * ‖w‖⁻¹ ^ 5 * ⟪w, b k⟫ ^ 2) = 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hP : ∑ k, ⟪w, b k⟫ ^ 2 = ‖w‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_left w
    simp only [b.norm_eq_one, one_pow, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, hκ, ← Finset.mul_sum, hP, nsmul_eq_mul]
    field_simp
    ring

theorem divergence_free {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ E) (hκ : Fintype.card κ = 3)
    {ι : Type*} [Fintype ι] (s : ℝ) (p : ι → E) (c : ι → ℝ) (x : E) :
    ∑ k, s * ∑ i, c i * (‖x - p i‖⁻¹ ^ 3 * ‖b k‖ ^ 2
      - 3 * ‖x - p i‖⁻¹ ^ 5 * ⟪x - p i, b k⟫ ^ 2) = 0 := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum, gauss b hκ, mul_zero, Finset.sum_const_zero]
theorem second_order {φ φ' : ℝ → ℝ} {A : ℝ} (hmin : IsLocalMin φ 0)
    (h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (φ' t) t) (h2 : HasDerivAt φ' A 0) : 0 ≤ A := by
  by_contra hA
  have h0 : φ' 0 = 0 := hmin.hasDerivAt_eq_zero h1.self_of_nhds
  have hs : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope φ' 0 t < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp h2).eventually (eventually_lt_nhds (not_le.mp hA))
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ),
      (t ≠ 0 → slope φ' 0 t < 0) ∧ HasDerivAt φ (φ' t) t ∧ φ 0 ≤ φ t :=
    (eventually_nhdsWithin_iff.mp hs).and (h1.and hmin)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hall
  have hin : ∀ t : ℝ, 0 ≤ t → t ≤ δ / 2 → dist t 0 < δ := by
    intro t ht0 ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    linarith
  obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' (half_pos hδ)
    (fun t ht => ((hball (hin t ht.1 ht.2)).2.1).continuousAt.continuousWithinAt)
    (fun t ht => (hball (hin t ht.1.le ht.2.le)).2.1)
  have hneg : φ' u < 0 := by
    have hsl := (hball (hin u hu.1.le hu.2.le)).1 hu.1.ne'
    rw [slope_def_field, h0, sub_zero, sub_zero] at hsl
    by_contra hcon
    exact absurd hsl (not_lt.mpr (div_nonneg (not_lt.mp hcon) hu.1.le))
  have hge : φ 0 ≤ φ (δ / 2) := (hball (hin (δ / 2) (half_pos hδ).le le_rfl)).2.2
  rw [hslope, sub_zero] at hneg
  have hlt : φ (δ / 2) - φ 0 < 0 := by
    by_contra hcon
    exact absurd hneg (not_lt.mpr (div_nonneg (not_lt.mp hcon) (half_pos hδ).le))
  linarith

theorem sphere_le_center {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {κ : Type*} [Fintype κ] (e : κ → E) (hpos : 0 < ∑ k, ‖e k‖ ^ 2)
    {U : E → ℝ} {x₀ : E} {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : ContinuousOn U (closedBall x₀ ρ))
    (g : κ → E → ℝ → ℝ) (a : κ → E → ℝ)
    (h1 : ∀ k, ∀ x ∈ ball x₀ ρ, ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun τ : ℝ => U (x + τ • e k)) (g k x t) t)
    (h2 : ∀ k, ∀ x ∈ ball x₀ ρ, HasDerivAt (g k x) (a k x) 0)
    (h0 : ∀ x ∈ ball x₀ ρ, ∑ k, a k x ≤ 0) :
    ∃ y, ‖y - x₀‖ = ρ ∧ U y ≤ U x₀ := by
  have key : ∀ ε : ℝ, 0 < ε → ∃ m, ‖m - x₀‖ = ρ ∧ U m ≤ U x₀ + ε * ρ ^ 2 := by
    intro ε hε
    have hVc : ContinuousOn (fun x => U x - ε * ‖x - x₀‖ ^ 2) (closedBall x₀ ρ) :=
      hc.sub (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn
    obtain ⟨m, hm, hmin⟩ :=
      (isCompact_closedBall x₀ ρ).exists_isMinOn ⟨x₀, mem_closedBall_self hρ⟩ hVc
    have hnb : m ∉ ball x₀ ρ := by
      intro hmb
      have hloc : IsLocalMin (fun x => U x - ε * ‖x - x₀‖ ^ 2) m :=
        hmin.isLocalMin (closedBall_mem_nhds_of_mem hmb)
      have hk : ∀ k, 0 ≤ a k m - ε * (2 * ‖e k‖ ^ 2) := by
        intro k
        have hcont : ContinuousAt (fun τ : ℝ => m + τ • e k) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        have hl : IsLocalMin
            (fun τ : ℝ => U (m + τ • e k) - ε * ‖m + τ • e k - x₀‖ ^ 2) 0 := by
          have hloc' : IsLocalMin (fun x => U x - ε * ‖x - x₀‖ ^ 2) (m + (0 : ℝ) • e k) := by
            simpa using hloc
          exact IsLocalMin.comp_continuous (g := fun τ : ℝ => m + τ • e k) (b := 0) hloc' hcont
        have hw : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => m + τ • e k - x₀) (e k) t := by
          intro t
          simpa using (((hasDerivAt_id t).smul_const (e k)).const_add m).sub_const x₀
        have hd1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt
            (fun τ : ℝ => U (m + τ • e k) - ε * ‖m + τ • e k - x₀‖ ^ 2)
            (g k m t - ε * (2 * ⟪m + t • e k - x₀, e k⟫)) t :=
          (h1 k m hmb).mono fun t ht => ht.sub ((hw t).norm_sq.const_mul ε)
        have hd2 : HasDerivAt (fun t : ℝ => g k m t - ε * (2 * ⟪m + t • e k - x₀, e k⟫))
            (a k m - ε * (2 * ‖e k‖ ^ 2)) 0 := by
          have hin : HasDerivAt (fun t : ℝ => ⟪m + t • e k - x₀, e k⟫) (‖e k‖ ^ 2) 0 := by
            simpa [real_inner_self_eq_norm_sq] using
              (hw 0).inner ℝ (hasDerivAt_const (0 : ℝ) (e k))
          exact (h2 k m hmb).sub ((hin.const_mul 2).const_mul ε)
        exact second_order hl hd1 hd2
      have hsum : 0 ≤ ∑ k, (a k m - ε * (2 * ‖e k‖ ^ 2)) := Finset.sum_nonneg fun k _ => hk k
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      nlinarith [h0 m hmb, mul_pos hε hpos]
    have hsph : ‖m - x₀‖ = ρ := by
      rw [← dist_eq_norm]
      exact le_antisymm (mem_closedBall.mp hm) (not_lt.mp fun h => hnb (mem_ball.mpr h))
    have h4 := isMinOn_iff.mp hmin x₀ (mem_closedBall_self hρ)
    rw [hsph, sub_self, norm_zero] at h4
    exact ⟨m, hsph, by linarith⟩
  obtain ⟨m₁, hm₁, -⟩ := key 1 one_pos
  obtain ⟨y, hy, hymin⟩ := (isCompact_sphere x₀ ρ).exists_isMinOn
    ⟨m₁, by rw [mem_sphere, dist_eq_norm]; exact hm₁⟩ (hc.mono sphere_subset_closedBall)
  refine ⟨y, by rw [← dist_eq_norm]; exact mem_sphere.mp hy,
    le_of_forall_pos_le_add fun δ hδ => ?_⟩
  obtain ⟨m, hm, hle⟩ := key (δ / (ρ ^ 2 + 1)) (by positivity)
  have h3 : U y ≤ U m := isMinOn_iff.mp hymin m (by rw [mem_sphere, dist_eq_norm]; exact hm)
  have h4 : δ / (ρ ^ 2 + 1) * ρ ^ 2 ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ρ]
  linarith

theorem small_radius {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Finite ι] (p : ι → E)
    {x₀ : E} (hx : ∀ i, x₀ ≠ p i) {r : ℝ} (hr : 0 < r) :
    ∃ ρ, 0 < ρ ∧ ρ < r ∧ ∀ i, ρ < ‖p i - x₀‖ := by
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ρ < ‖p i - x₀‖ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_all.mpr fun i =>
      eventually_lt_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (hx i).symm)))
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < r :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hr)
  have h3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := eventually_mem_nhdsWithin
  obtain ⟨ρ, hρ⟩ := (h3.and (h2.and h1)).exists
  exact ⟨ρ, hρ⟩

def StrictEnergyMin {E : Type*} [NormedAddCommGroup E] (U : E → ℝ) (x₀ : E) : Prop :=
  ∃ r > 0, ∀ y, 0 < ‖y - x₀‖ → ‖y - x₀‖ < r → U x₀ < U y

def Restoring {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : E → E)
    (x₀ : E) : Prop :=
  ∃ r > 0, ∀ d : E, 0 < ‖d‖ → ‖d‖ < r → ⟪F (x₀ + d), d⟫ < 0

theorem earnshaw_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h3 : Module.finrank ℝ E = 3) {ι : Type*} [Fintype ι] (s : ℝ) (p : ι → E) (c : ι → ℝ)
    (x₀ : E) {ρ : ℝ} (hρ : 0 ≤ ρ) (hfar : ∀ i, ρ < ‖p i - x₀‖) :
    ∃ y, ‖y - x₀‖ = ρ ∧ energy s p c y ≤ energy s p c x₀ := by
  haveI : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [h3]; norm_num)
  have hfree : ∀ y ∈ closedBall x₀ ρ, ∀ i, y ≠ p i := by
    intro y hy i hyp
    have hi := hfar i
    rw [← hyp, ← dist_eq_norm] at hi
    exact absurd (mem_closedBall.mp hy) (not_le.mpr hi)
  have b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  refine sphere_le_center (⇑b) ?_ hρ ?_
    (fun k x t => -⟪force s p c (x + t • b k), b k⟫)
    (fun k x => -(s * ∑ i, c i * (‖x - p i‖⁻¹ ^ 3 * ‖b k‖ ^ 2
      - 3 * ‖x - p i‖⁻¹ ^ 5 * ⟪x - p i, b k⟫ ^ 2))) ?_ ?_ ?_
  · simp only [b.norm_eq_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      h3]
    norm_num
  · exact fun y hy => (energy_fderiv s p c (hfree y hy)).continuousAt.continuousWithinAt
  · intro k x hx
    have hcont : ContinuousAt (fun τ : ℝ => x + τ • b k) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • b k ∈ ball x₀ ρ :=
      hcont.eventually_mem (isOpen_ball.mem_nhds (by simpa using hx))
    exact hev.mono fun t ht => energy_line s p c x (b k) (hfree _ (ball_subset_closedBall ht))
  · intro k x hx
    have h := (force_line s p c x (b k) (t := 0)
      (by simpa using hfree x (ball_subset_closedBall hx))).fun_neg
    simp only [zero_smul, add_zero] at h
    exact h
  · intro x _
    rw [Finset.sum_neg_distrib, divergence_free b ((Fintype.card_fin _).trans h3) s p c x,
      neg_zero]

theorem earnshaw_force {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h3 : Module.finrank ℝ E = 3) {ι : Type*} [Fintype ι] (s : ℝ) (p : ι → E) (c : ι → ℝ)
    (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) (hfar : ∀ i, ρ < ‖p i - x₀‖) :
    ∃ d : E, 0 < ‖d‖ ∧ ‖d‖ < ρ ∧ 0 ≤ ⟪force s p c (x₀ + d), d⟫ := by
  obtain ⟨y, hy, hle⟩ := earnshaw_sphere h3 s p c x₀ hρ.le hfar
  have hfree : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, x₀ + t • (y - x₀) ≠ p i := by
    intro t ht i hyp
    have hi := hfar i
    rw [← hyp, add_sub_cancel_left, norm_smul, hy, Real.norm_eq_abs, abs_of_nonneg ht.1] at hi
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hρ.le]
  obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun τ : ℝ => energy s p c (x₀ + τ • (y - x₀)))
    (fun t : ℝ => -⟪force s p c (x₀ + t • (y - x₀)), y - x₀⟫) one_pos
    (fun t ht => (energy_line s p c x₀ (y - x₀) (hfree t ht)).continuousAt.continuousWithinAt)
    (fun t ht => energy_line s p c x₀ (y - x₀) (hfree t ⟨ht.1.le, ht.2.le⟩))
  have h6 : -⟪force s p c (x₀ + u • (y - x₀)), y - x₀⟫ =
      (energy s p c (x₀ + (1 : ℝ) • (y - x₀)) - energy s p c (x₀ + (0 : ℝ) • (y - x₀)))
        / (1 - 0) := hslope
  rw [one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, div_one] at h6
  refine ⟨u • (y - x₀), ?_, ?_, ?_⟩
  · rw [norm_smul, hy, Real.norm_eq_abs, abs_of_pos hu.1]
    exact mul_pos hu.1 hρ
  · rw [norm_smul, hy, Real.norm_eq_abs, abs_of_pos hu.1]
    nlinarith [hu.2]
  · rw [real_inner_smul_right]
    exact mul_nonneg hu.1.le (by linarith)

theorem not_strictEnergyMin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h3 : Module.finrank ℝ E = 3) {ι : Type*} [Fintype ι] (s : ℝ) (p : ι → E) (c : ι → ℝ)
    {x₀ : E} (hx : ∀ i, x₀ ≠ p i) : ¬ StrictEnergyMin (energy s p c) x₀ := by
  rintro ⟨r, hr, h⟩
  obtain ⟨ρ, hρ, hρr, hfar⟩ := small_radius p hx hr
  obtain ⟨y, hy, hle⟩ := earnshaw_sphere h3 s p c x₀ hρ.le hfar
  exact absurd (h y (by rw [hy]; exact hρ) (by rw [hy]; exact hρr)) (not_lt.mpr hle)

theorem not_restoring {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h3 : Module.finrank ℝ E = 3) {ι : Type*} [Fintype ι] (s : ℝ) (p : ι → E) (c : ι → ℝ)
    {x₀ : E} (hx : ∀ i, x₀ ≠ p i) : ¬ Restoring (force s p c) x₀ := by
  rintro ⟨r, hr, h⟩
  obtain ⟨ρ, hρ, hρr, hfar⟩ := small_radius p hx hr
  obtain ⟨d, hd0, hdρ, hd⟩ := earnshaw_force h3 s p c x₀ hρ hfar
  exact absurd (h d hd0 (hdρ.trans hρr)) (not_lt.mpr hd)

theorem head {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h3 : Module.finrank ℝ E = 3) {ι : Type*} [Fintype ι] (s : ℝ) (p : ι → E) (c : ι → ℝ)
    {x₀ : E} (hx : ∀ i, x₀ ≠ p i) :
    HasFDerivAt (energy s p c) (-innerSL ℝ (force s p c x₀)) x₀ ∧
      (∀ ρ : ℝ, 0 < ρ → (∀ i, ρ < ‖p i - x₀‖) →
        (∃ y, ‖y - x₀‖ = ρ ∧ energy s p c y ≤ energy s p c x₀) ∧
          ∃ d : E, 0 < ‖d‖ ∧ ‖d‖ < ρ ∧ 0 ≤ ⟪force s p c (x₀ + d), d⟫) ∧
      ¬ StrictEnergyMin (energy s p c) x₀ ∧ ¬ Restoring (force s p c) x₀ :=
  ⟨energy_fderiv s p c hx,
    fun _ hρ hfar =>
      ⟨earnshaw_sphere h3 s p c x₀ hρ.le hfar, earnshaw_force h3 s p c x₀ hρ hfar⟩,
    not_strictEnergyMin h3 s p c hx, not_restoring h3 s p c hx⟩

theorem arrangement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h3 : Module.finrank ℝ E = 3) {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → E)
    (q : ι → ℝ) (j : ι) (hj : ∀ i, i ≠ j → P j ≠ P i) :
    ¬ StrictEnergyMin (energy (q j) (fun i : {i // i ≠ j} => P i) fun i => q i) (P j) ∧
      ¬ Restoring (force (q j) (fun i : {i // i ≠ j} => P i) fun i => q i) (P j) :=
  (head h3 (q j) (fun i : {i // i ≠ j} => P i) (fun i => q i) fun i => hj i i.2).2.2

def pair : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 (-1)]

theorem witness :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
      (∀ i, (1 / 2 : ℝ) < ‖pair i - 0‖) ∧
      (∀ i, (0 : EuclideanSpace ℝ (Fin 3)) ≠ pair i) ∧
      (∀ i : Fin 2, i ≠ 0 → pair 0 ≠ pair i) ∧
      force 1 pair (fun _ => 1) 0 = 0 ∧
      ¬ StrictEnergyMin (energy 1 pair fun _ => 1) 0 ∧
      ¬ Restoring (force 1 pair fun _ => 1) 0 := by
  have hfar : ∀ i, (1 / 2 : ℝ) < ‖pair i - 0‖ := by
    intro i
    fin_cases i <;> simp [pair] <;> norm_num
  have hne : ∀ i, (0 : EuclideanSpace ℝ (Fin 3)) ≠ pair i := by
    intro i h
    have hi := hfar i
    rw [← h, sub_self, norm_zero] at hi
    norm_num at hi
  have h01 : ∀ i : Fin 2, i ≠ 0 → pair 0 ≠ pair i := by
    intro i hi h
    fin_cases i
    · exact hi rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      norm_num [pair] at h0
  refine ⟨finrank_euclideanSpace_fin, hfar, hne, h01, ?_,
    (head finrank_euclideanSpace_fin 1 pair (fun _ => 1) hne).2.2⟩
  ext j
  simp [force, pair, Fin.sum_univ_two]
  split_ifs <;> norm_num

theorem second_order_witness :
    IsLocalMin (fun t : ℝ => t ^ 2) 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun τ : ℝ => τ ^ 2) (2 * t) t) ∧
      HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
  refine ⟨Filter.Eventually.of_forall fun t => ?_, Filter.Eventually.of_forall fun t => ?_, ?_⟩
  · show (0 : ℝ) ^ 2 ≤ t ^ 2
    nlinarith [sq_nonneg t]
  · simpa using hasDerivAt_pow 2 t
  · simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2

end W36_E0053

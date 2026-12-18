import Mathlib

open Real MeasureTheory Set Filter Topology

noncomputable section
namespace W35E.Spherical

def band (k : ℝ) : ℝ := 4 * sin k ^ 2

theorem band_nonneg (k : ℝ) : 0 ≤ band k := by
  unfold band
  positivity

theorem band_fourier (k : ℝ) : band k = 2 - 2 * cos (2 * k) := by
  rw [Real.cos_two_mul']
  unfold band
  linarith [Real.sin_sq_add_cos_sq k]

def axis (t : ℝ) : ℝ :=
  2 / π * ∫ k in Ioc 0 (π / 2), exp (-t * band k)

theorem continuous_band : Continuous band := by
  unfold band
  fun_prop

theorem axis_pos (t : ℝ) : 0 < axis t := by
  apply mul_pos (by positivity)
  have hc : Continuous (fun k => exp (-t * band k)) :=
    (continuous_const.mul continuous_band).rexp
  rw [integral_pos_iff_support_of_nonneg (fun k => (exp_pos _).le) hc.integrableOn_Ioc]
  have hs : Function.support (fun k => exp (-t * band k)) = univ :=
    eq_univ_of_forall (fun k => (exp_pos _).ne')
  rw [hs, Measure.restrict_apply_univ, volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (by simpa using pi_div_two_pos)

theorem axis_le_one {t : ℝ} (ht : 0 ≤ t) : axis t ≤ 1 := by
  have hc : Continuous (fun k => exp (-t * band k)) :=
    (continuous_const.mul continuous_band).rexp
  have hs : ∀ k ∈ Ioc 0 (π / 2), exp (-t * band k) ≤ 1 :=
    fun k _ => exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (band_nonneg k))
  unfold axis
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on hc.integrableOn_Ioc
    (continuous_const.integrableOn_Ioc) measurableSet_Ioc hs) (by positivity : 0 ≤ 2 / π)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, volume_real_Ioc, sub_zero, max_eq_left pi_div_two_pos.le]
  field_simp

theorem continuous_axis : Continuous axis := by
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_of_dominated (bound := fun k => exp (4 * (|t| + 1)))
  · filter_upwards with s
    exact (continuous_const.mul continuous_band).rexp.aestronglyMeasurable
  · filter_upwards [lt_mem_nhds (show -(|t| + 1) < t by linarith [neg_abs_le t])] with s hs
    filter_upwards with k
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_right (show -s ≤ |t| + 1 by linarith) (band_nonneg k)).trans ?_
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left (by unfold band; linarith [Real.sin_sq_le_one k])
      (by positivity)
  · exact continuous_const.integrableOn_Ioc
  · filter_upwards with k
    fun_prop

def scaled (t u : ℝ) : ℝ :=
  (Ioc 0 (2 * √t * (π / 2))).indicator
    (fun v => exp (-t * band (v / (2 * √t)))) u

theorem scaled_measurable (t : ℝ) : Measurable (scaled t) := by
  unfold scaled band
  exact (by fun_prop : Measurable (fun v : ℝ =>
    exp (-t * (4 * sin (v / (2 * √t)) ^ 2)))).indicator measurableSet_Ioc

theorem scaled_bound {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ‖scaled t u‖ ≤ exp (-((2 / π) ^ 2) * u ^ 2) := by
  unfold scaled
  by_cases hu : u ∈ Ioc 0 (2 * √t * (π / 2))
  · rw [indicator_of_mem hu, Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.exp_le_exp]
    have h : 0 < 2 * √t := by positivity
    have hlo := div_pos hu.1 h
    have hhi : u / (2 * √t) ≤ π / 2 := (div_le_iff₀ h).mpr (by rw [mul_comm]; exact hu.2)
    have hb := mul_le_sin hlo.le hhi
    have hm : (2 / π) * u ≤ 2 * √t * sin (u / (2 * √t)) := by
      rw [← mul_div_assoc] at hb
      exact (div_le_iff₀ h).mp hb |>.trans_eq (mul_comm _ _)
    have hs := pow_le_pow_left₀ (mul_nonneg (by positivity) hu.1.le) hm 2
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt ht.le] at hs
    unfold band
    nlinarith
  · rw [indicator_of_notMem hu, norm_zero]
    exact (exp_pos _).le

theorem scaled_integral {t : ℝ} (ht : 0 < t) :
    √t * axis t = (1 / π) * ∫ u, scaled t u := by
  have ht' : 0 < 2 * √t := by positivity
  unfold scaled axis
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
    (mul_nonneg ht'.le pi_div_two_pos.le), intervalIntegral.integral_comp_div (fun y => exp (-t * band y)) ht'.ne',
    zero_div, mul_div_cancel_left₀ _ ht'.ne', intervalIntegral.integral_of_le pi_div_two_pos.le,
    smul_eq_mul]
  ring

theorem scaled_limit {u : ℝ} (hu : 0 < u) :
    Tendsto (fun t => scaled t u) atTop (𝓝 (exp (-1 * u ^ 2))) := by
  have hs : Tendsto (fun t => √t) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have h2 := hs.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have h3 := h2.atTop_mul_const pi_div_two_pos
  have hlim : Tendsto (fun t => sinc (u / (2 * √t))) atTop (𝓝 1) := by
    simpa only [sinc_zero] using continuous_sinc.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := u)).div_atTop h2)
  have ha := (((tendsto_const_nhds (x := u)).mul hlim).pow 2).neg.rexp
  simp only [mul_one, neg_one_mul] at ha ⊢
  apply ha.congr'
  filter_upwards [eventually_gt_atTop 0, h3.eventually (eventually_ge_atTop u)] with t ht hu'
  unfold scaled band
  rw [indicator_of_mem (show u ∈ Ioc 0 (2 * √t * (π / 2)) from ⟨hu, hu'⟩),
    sinc_of_ne_zero (by positivity)]
  congr 1
  rw [show u * (sin (u / (2 * √t)) / (u / (2 * √t))) = 2 * √t * sin (u / (2 * √t)) by field_simp,
    mul_pow, mul_pow, sq_sqrt ht.le]
  ring

def heatConstant : ℝ := (1 / π) * (√(π / 1) / 2)
def heatUpper : ℝ := (1 / π) * √(π / ((2 / π) ^ 2))

theorem heatConstant_pos : 0 < heatConstant := by
  unfold heatConstant
  positivity

theorem heatUpper_pos : 0 < heatUpper := by
  unfold heatUpper
  positivity

theorem axis_limit : Tendsto (fun t => √t * axis t) atTop (𝓝 heatConstant) := by
  let g : ℝ → ℝ := (Ioi 0).indicator (fun u => exp (-1 * u ^ 2))
  have hlim : Tendsto (fun t => ∫ u, scaled t u) atTop (𝓝 (∫ u, g u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => exp (-((2 / π) ^ 2) * u ^ 2))
      (Eventually.of_forall (fun t => (scaled_measurable t).aestronglyMeasurable))
      ?_ (integrable_exp_neg_mul_sq (by positivity)) ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact Eventually.of_forall (scaled_bound ht)
    · filter_upwards with u
      by_cases hu : 0 < u
      · rw [show g u = exp (-1 * u ^ 2) from indicator_of_mem hu _]
        exact scaled_limit hu
      · have hz : ∀ t, scaled t u = 0 :=
          fun t => indicator_of_notMem (fun h => hu h.1) _
        simp only [hz, g, indicator_of_notMem (show u ∉ Ioi 0 from hu)]
        exact tendsto_const_nhds
  unfold g at hlim
  rw [integral_indicator measurableSet_Ioi, integral_gaussian_Ioi] at hlim
  apply (tendsto_const_nhds.mul hlim).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (scaled_integral ht).symm

theorem axis_upper {t : ℝ} (ht : 0 < t) : √t * axis t ≤ heatUpper := by
  rw [scaled_integral ht]
  have hnorm := norm_integral_le_of_norm_le
    (integrable_exp_neg_mul_sq (show (0 : ℝ) < (2 / π)^2 by positivity))
    (Eventually.of_forall (scaled_bound ht))
  rw [Real.norm_eq_abs, integral_gaussian] at hnorm
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hnorm)
    (by positivity : 0 ≤ 1 / π)).trans_eq (by unfold heatUpper; ring)

def green (d x : ℝ) : ℝ :=
  ∫ t in Ioi 0, exp (-x * t) * axis t ^ d

def zone : ℕ → ℝ → ℝ
  | 0, x => x⁻¹
  | n + 1, x => (2 / π) * ∫ k in Ioc 0 (π / 2), zone n (x + band k)

theorem green_zero {x : ℝ} (hx : 0 < x) : green 0 x = x⁻¹ := by
  simp only [green, Real.rpow_zero, mul_one, integral_exp_mul_Ioi (neg_neg_of_pos hx)]
  simp

theorem green_step {x : ℝ} (hx : 0 < x) (n : ℕ) :
    green (↑n + 1) x =
      (2 / π) * ∫ k in Ioc 0 (π / 2), green n (x + band k) := by
  let f := fun t k => exp (-(x + band k) * t) * axis t ^ n
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 (π / 2)))) := by
    have hn : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 (π / 2)) := continuous_const.integrableOn_Ioc
    have hprod := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0).mul_prod hn
    apply hprod.mono'
    · have hc : Continuous (Function.uncurry f) := by
        unfold f Function.uncurry
        have := continuous_axis
        have := continuous_band
        fun_prop
      exact hc.aestronglyMeasurable
    · have ht : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (Ioi 0)).prod
          (volume.restrict (Ioc 0 (π / 2))), z.1 ∈ Ioi (0 : ℝ) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [ht] with z hz
      have hp := (axis_pos z.1).le
      change ‖exp (-(x + band z.2) * z.1) * axis z.1 ^ n‖ ≤ exp (-x * z.1) * 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by linarith [band_nonneg z.2]) (le_of_lt hz)))
        (pow_le_one₀ hp (axis_le_one (le_of_lt hz))) (by positivity) (exp_pos _).le
  have hfactor (t k : ℝ) :
      f t k = (exp (-x * t) * axis t ^ n) * exp (-t * band k) := by
    unfold f
    rw [show -(x + band k) * t = -x * t + -t * band k by ring, exp_add]
    ring
  unfold green
  simp only [Real.rpow_natCast]
  change _ = (2 / π) * ∫ k in Ioc 0 (π / 2), ∫ t in Ioi 0, f t k
  rw [← integral_integral_swap hint, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [hfactor, integral_const_mul]
  rw [Real.rpow_add (axis_pos t), Real.rpow_one, Real.rpow_natCast]
  unfold axis
  ring

theorem green_integer {x : ℝ} (hx : 0 < x) (n : ℕ) : green n x = zone n x := by
  induction n generalizing x with
  | zero => simpa [zone] using green_zero hx
  | succ n ih =>
    rw [Nat.cast_succ, green_step hx, zone]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc
      (fun k _ => ih (add_pos_of_pos_of_nonneg hx (band_nonneg k)))

theorem heat_power_eq (d : ℝ) {t : ℝ} (ht : 0 < t) :
    axis t ^ d = (√t * axis t) ^ d * t ^ (-(d / 2)) := by
  rw [Real.mul_rpow (sqrt_nonneg _) (axis_pos _).le, ← Real.rpow_div_two_eq_sqrt d ht.le,
    Real.rpow_neg ht.le, mul_right_comm, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht _).ne', one_mul]

theorem heat_power_bound {d t : ℝ} (hd : 0 ≤ d) (ht : 0 < t) :
    axis t ^ d ≤ heatUpper ^ d * t ^ (-(d / 2)) := by
  rw [heat_power_eq d ht]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (mul_nonneg (sqrt_nonneg _) (axis_pos _).le) (axis_upper ht) hd) (by positivity)

theorem heat_integrable {d : ℝ} (hd : 2 < d) :
    IntegrableOn (fun t => axis t ^ d) (Ioi 0) := by
  have hc := continuous_axis.rpow_const (p := d) (fun t => Or.inl (axis_pos t).ne')
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine hc.integrableOn_Ioc.union ?_
  have h := integrableOn_Ioi_rpow_of_lt (show -(d / 2) < -1 by linarith) zero_lt_one
  apply (h.const_mul (heatUpper ^ d)).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (axis_pos t) _)]
  exact heat_power_bound (by linarith) (lt_trans zero_lt_one ht)

theorem green_integrable {d x : ℝ} (hd : 2 < d) (hx : 0 ≤ x) :
    IntegrableOn (fun t => exp (-x * t) * axis t ^ d) (Ioi 0) := by
  have hc := continuous_axis.rpow_const (p := d) (fun t => Or.inl (axis_pos t).ne')
  apply (heat_integrable hd).mono' ((continuous_const.mul continuous_id).rexp.mul hc).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp := Real.rpow_pos_of_pos (axis_pos t) d
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left hp.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (le_of_lt ht)))

theorem integral_pos_axis {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi 0))
    (hpos : ∀ t, 0 < t → 0 < f t) : 0 < ∫ t in Ioi 0, f t := by
  have hn : 0 ≤ᶠ[ae (volume.restrict (Ioi 0))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hpos t ht).le
  rw [integral_pos_iff_support_of_nonneg_ae hn hint]
  have hs : Ioi (0 : ℝ) ⊆ Function.support f := fun t ht => (hpos t ht).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Measure.restrict_apply_self, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem green_pos {d x : ℝ} (hd : 2 < d) (hx : 0 ≤ x) : 0 < green d x :=
  integral_pos_axis (green_integrable hd hx)
    (fun t _ => mul_pos (exp_pos _) (Real.rpow_pos_of_pos (axis_pos t) d))

theorem green_strict {d : ℝ} (hd : 2 < d) : StrictAntiOn (green d) (Ici 0) := by
  intro x hx y hy hxy
  apply sub_pos.mp
  unfold green
  rw [← integral_sub (green_integrable hd hx) (green_integrable hd hy)]
  apply integral_pos_axis ((green_integrable hd hx).sub (green_integrable hd hy))
  intro t ht
  exact sub_pos.mpr (mul_lt_mul_of_pos_right
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hxy) ht))
    (Real.rpow_pos_of_pos (axis_pos t) d))

theorem green_continuous {d : ℝ} (hd : 2 < d) : ContinuousOn (green d) (Ici 0) := by
  intro x _
  have hc := continuous_axis.rpow_const (p := d) (fun t => Or.inl (axis_pos t).ne')
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ (heat_integrable hd)
  · filter_upwards with t
    exact (by fun_prop : Continuous (fun y : ℝ => exp (-y * t) * axis t ^ d)).continuousWithinAt
  · filter_upwards with y
    exact ((continuous_const.mul continuous_id).rexp.mul hc).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := Real.rpow_pos_of_pos (axis_pos t) d
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left hp.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) (le_of_lt ht)))

theorem green_far {d : ℝ} (hd : 2 < d) : Tendsto (green d) atTop (𝓝 0) := by
  have hc := continuous_axis.rpow_const (p := d) (fun t => Or.inl (axis_pos t).ne')
  rw [← integral_zero (μ := volume.restrict (Ioi (0 : ℝ))) (G := ℝ)]
  unfold green
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ (heat_integrable hd)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_mul_const (show 0 < t from ht)))
    simpa [Function.comp_def, neg_mul] using h.mul_const (axis t ^ d)
  · filter_upwards with y
    exact ((continuous_const.mul continuous_id).rexp.mul hc).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := Real.rpow_pos_of_pos (axis_pos t) d
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left hp.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) (le_of_lt ht)))

theorem green_inverse {d K : ℝ} (hd : 2 < d) :
    (∃! x, 0 < x ∧ green d x = K) ↔ 0 < K ∧ K < green d 0 := by
  constructor
  · rintro ⟨x, ⟨hx, rfl⟩, _⟩
    exact ⟨green_pos hd hx.le, green_strict hd left_mem_Ici hx.le hx⟩
  · rintro ⟨hk, hc⟩
    obtain ⟨b, hb, hb'⟩ := ((eventually_gt_atTop 0).and
      ((green_far hd).eventually (gt_mem_nhds hk))).exists
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc' hb.le
      ((green_continuous hd).mono Icc_subset_Ici_self) (show K ∈ Icc (green d b) (green d 0)
        from ⟨le_of_lt hb', hc.le⟩)
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, hx'⟩, ?_⟩
    · intro he
      apply hc.ne
      rw [he, hx']
    · rintro y ⟨hy, hy'⟩
      exact (green_strict hd).injOn hy.le hx.1 (hy'.trans hx'.symm)

def weight (d t : ℝ) : ℝ := (1 - exp (-t)) * t ^ (-(d / 2))

theorem weight_pos (d : ℝ) {t : ℝ} (ht : 0 < t) : 0 < weight d t :=
  mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)))
    (Real.rpow_pos_of_pos ht _)

theorem weight_measurable (d : ℝ) : Measurable (weight d) := by
  unfold weight
  fun_prop

theorem weight_integrable {d : ℝ} (hlo : 2 < d) (hhi : d < 4) :
    IntegrableOn (weight d) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  apply IntegrableOn.union
  · have h : IntegrableOn (fun t : ℝ => t ^ (1 + -(d / 2))) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    apply h.mono' (weight_measurable d).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (weight_pos d ht.1), weight,
      Real.rpow_add ht.1, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-t)])
      (Real.rpow_nonneg ht.1.le _)
  · have h := integrableOn_Ioi_rpow_of_lt (show -(d / 2) < -1 by linarith) zero_lt_one
    apply h.mono' (weight_measurable d).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_pos (weight_pos d hp), weight]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (by linarith [exp_pos (-t)])

theorem rescale (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi 0, f t) = x * ∫ t in Ioi 0, f (x * t) := by
  have hh : (Ioi (0 : ℝ)).indicator (fun t => f (x * t)) =
      fun t => (Ioi (0 : ℝ)).indicator f (x * t) := by
    ext t
    simp only [indicator, mem_Ioi, mul_pos_iff_of_pos_left hx]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, hh,
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hx), smul_eq_mul, mul_inv_cancel_left₀ hx.ne']

def edgeShape (d x t : ℝ) : ℝ :=
  weight d t * (√(t / x) * axis (t / x)) ^ d

theorem edgeShape_measurable (d x : ℝ) : Measurable (edgeShape d x) := by
  unfold edgeShape
  have ha := continuous_axis.measurable
  have hw := weight_measurable d
  fun_prop

theorem edgeShape_identity (d : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    x * edgeShape d x (x * t) =
      (exp (-0 * t) * axis t ^ d - exp (-x * t) * axis t ^ d) / x ^ (d / 2 - 1) := by
  unfold edgeShape weight
  rw [mul_div_cancel_left₀ _ hx.ne', Real.mul_rpow hx.le ht.le,
    Real.rpow_neg hx.le, Real.rpow_sub_one hx.ne', neg_zero, zero_mul, Real.exp_zero,
    neg_mul, heat_power_eq d ht]
  field_simp

theorem edge_identity {d x : ℝ} (hd : 2 < d) (hx : 0 < x) :
    (green d 0 - green d x) / x ^ (d / 2 - 1) = ∫ t in Ioi 0, edgeShape d x t := by
  unfold green
  rw [← integral_sub (green_integrable hd le_rfl) (green_integrable hd hx.le),
    ← integral_div, rescale (edgeShape d x) hx, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi
    (fun t ht => (edgeShape_identity d hx ht).symm)

theorem edgeShape_lim (d : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x => edgeShape d x t) (𝓝[>] 0)
      (𝓝 (weight d t * heatConstant ^ d)) := by
  have h : Tendsto (fun x => t / x) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ht
  exact tendsto_const_nhds.mul
    ((axis_limit.comp h).rpow_const (Or.inl heatConstant_pos.ne'))

theorem edgeShape_dom {d x t : ℝ} (hd : 2 < d) (hx : 0 < x) (ht : 0 < t) :
    ‖edgeShape d x t‖ ≤ weight d t * heatUpper ^ d := by
  have hp := weight_pos d ht
  have h := div_pos ht hx
  have hs := mul_pos (sqrt_pos.mpr h) (axis_pos (t / x))
  unfold edgeShape
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le (axis_upper h) (by linarith)) hp.le

def amplitude (d : ℝ) := (∫ t in Ioi 0, weight d t) * heatConstant ^ d

theorem amplitude_pos {d : ℝ} (hlo : 2 < d) (hhi : d < 4) : 0 < amplitude d :=
  mul_pos (integral_pos_axis (weight_integrable hlo hhi) (fun _ => weight_pos d))
    (Real.rpow_pos_of_pos heatConstant_pos _)

theorem edge_law {d : ℝ} (hlo : 2 < d) (hhi : d < 4) :
    Tendsto (fun x => (green d 0 - green d x) / x ^ (d / 2 - 1))
      (𝓝[>] 0) (𝓝 (amplitude d)) := by
  have h : Tendsto (fun x => ∫ t in Ioi 0, edgeShape d x t)
      (𝓝[>] 0) (𝓝 (∫ t in Ioi 0, weight d t * heatConstant ^ d)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => weight d t * heatUpper ^ d)
      (Eventually.of_forall (fun x => (edgeShape_measurable d x).aestronglyMeasurable))
      ?_ ((weight_integrable hlo hhi).mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact edgeShape_dom hlo hx ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact edgeShape_lim d ht
  rw [integral_mul_const] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (edge_identity hlo hx).symm

open scoped Classical

def gap (d K : ℝ) : ℝ :=
  if h : ∃ x, 0 < x ∧ green d x = K then h.choose else 0

theorem gap_spec {d K : ℝ} (hd : 2 < d) (hk : 0 < K) (hc : K < green d 0) :
    0 < gap d K ∧ green d (gap d K) = K := by
  have h := ((green_inverse hd).mpr ⟨hk, hc⟩).exists
  rw [gap, dif_pos h]
  exact h.choose_spec

theorem gap_zero {d K : ℝ} (hd : 2 < d) (hk : green d 0 ≤ K) : gap d K = 0 := by
  unfold gap
  rw [dif_neg]
  rintro ⟨x, hx, he⟩
  exact not_lt_of_ge hk (he ▸ green_strict hd left_mem_Ici hx.le hx)

theorem gap_limit {d : ℝ} (hd : 2 < d) :
    Tendsto (gap d) (𝓝[<] (green d 0)) (𝓝[>] 0) := by
  have hp : ∀ᶠ K in 𝓝[<] (green d 0), 0 < K :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (green_pos hd le_rfl))
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [hp, self_mem_nhdsWithin] with K hk hu
      exact ha.trans (gap_spec hd hk hu).1
    · intro b hb
      have hc := green_strict hd left_mem_Ici hb.le hb
      filter_upwards [hp, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (lt_mem_nhds hc)] with K hk hu hkb
      have h := gap_spec hd hk hu
      by_contra! he
      exact (not_lt.mpr ((green_strict hd).antitoneOn hb.le h.1.le he)) (h.2.symm ▸ hkb)
  · filter_upwards [hp, self_mem_nhdsWithin] with K hk hu
    exact (gap_spec hd hk hu).1

def gamma (d : ℝ) : ℝ := 2 / (d - 2)
def nu (d : ℝ) : ℝ := 1 / (d - 2)

theorem gamma_pos {d : ℝ} (hd : 2 < d) : 0 < gamma d :=
  div_pos zero_lt_two (sub_pos.mpr hd)

theorem gamma_inverse {d : ℝ} (hd : 2 < d) : (d / 2 - 1) * gamma d = 1 := by
  unfold gamma
  rw [show d / 2 - 1 = (d - 2) / 2 by ring]
  field_simp
  exact div_self (sub_pos.mpr hd).ne'

theorem critical_ratio {d : ℝ} (hlo : 2 < d) (hhi : d < 4) :
    Tendsto (fun K => (green d 0 - K) ^ (gamma d) / gap d K)
      (𝓝[<] (green d 0)) (𝓝 (amplitude d ^ (gamma d))) := by
  have h := ((edge_law hlo hhi).comp (gap_limit hlo)).rpow_const
    (p := gamma d) (Or.inl (amplitude_pos hlo hhi).ne')
  apply h.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (green_pos hlo le_rfl)), self_mem_nhdsWithin] with K hk hu
  have hs := gap_spec hlo hk hu
  simp only [Function.comp_apply, hs.2]
  rw [Real.div_rpow (sub_pos.mpr hu).le (Real.rpow_nonneg hs.1.le _), ← Real.rpow_mul hs.1.le,
    gamma_inverse hlo, Real.rpow_one]

def susceptibility (d K : ℝ) := (K * gap d K)⁻¹
def correlationLength (d K : ℝ) := (√(gap d K))⁻¹

theorem susceptibility_limit {d : ℝ} (hlo : 2 < d) (hhi : d < 4) :
    Tendsto (fun K => (green d 0 - K) ^ (gamma d) * susceptibility d K)
      (𝓝[<] (green d 0)) (𝓝 (amplitude d ^ (gamma d) / green d 0)) := by
  have h := (critical_ratio hlo hhi).div (tendsto_id.mono_right nhdsWithin_le_nhds)
    (green_pos hlo le_rfl).ne'
  change Tendsto (fun K => (green d 0 - K) ^ (gamma d) / gap d K / K) _ _ at h
  simpa only [div_eq_mul_inv, susceptibility, mul_inv_rev, mul_assoc] using h

theorem correlation_length_limit {d : ℝ} (hlo : 2 < d) (hhi : d < 4) :
    Tendsto (fun K => (green d 0 - K) ^ (nu d) * correlationLength d K)
      (𝓝[<] (green d 0)) (𝓝 (amplitude d ^ (nu d))) := by
  have h := (critical_ratio hlo hhi).sqrt
  have eq : nu d = gamma d / 2 := by unfold gamma nu; ring
  rw [eq]
  have hs (a : ℝ) (ha : 0 ≤ a) : a ^ (gamma d / 2) = √(a ^ gamma d) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha, mul_one_div]
  rw [hs _ (amplitude_pos hlo hhi).le]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with K hu
  have hp : 0 ≤ green d 0 - K := (sub_pos.mpr hu).le
  rw [Real.sqrt_div (Real.rpow_nonneg hp _), hs _ hp, div_eq_mul_inv]
  rfl

theorem nonclassical {d : ℝ} (hlo : 2 < d) (hhi : d < 4) :
    1 < gamma d ∧ 1 / 2 < nu d := by
  unfold gamma nu
  rw [lt_div_iff₀ (sub_pos.mpr hlo), lt_div_iff₀ (sub_pos.mpr hlo)]
  constructor <;> linarith

theorem three : gamma 3 = 2 ∧ nu 3 = 1 := by
  norm_num [gamma, nu]

def response (d K k : ℝ) := (K * (gap d K + band (k / 2)))⁻¹

theorem susceptibility_eq (d K : ℝ) : susceptibility d K = response d K 0 := by
  simp [susceptibility, response, band]

theorem dispersion_ratio :
    Tendsto (fun k => band (k / 2) / k ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto (fun k : ℝ => sinc (k / 2) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous (fun k : ℝ => sinc (k / 2) ^ 2) := by fun_prop
    have h' : Tendsto (fun k : ℝ => sinc (k / 2) ^ 2)
        (𝓝[≠] 0) (𝓝 (sinc (0 / 2) ^ 2)) := hc.continuousWithinAt
    simpa only [zero_div, sinc_zero, one_pow] using h'
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hn : k ≠ 0 := hk
  rw [sinc_of_ne_zero (div_ne_zero hn two_ne_zero), band]
  field_simp
  ring

theorem second_moment {d K : ℝ} (hd : 2 < d) (hk : 0 < K) (hc : K < green d 0) :
    Tendsto (fun k => (response d K 0 / response d K k - 1) / k ^ 2)
      (𝓝[≠] 0) (𝓝 ((correlationLength d K) ^ 2)) := by
  have hp := (gap_spec hd hk hc).1
  rw [correlationLength, inv_pow, Real.sq_sqrt hp.le, ← one_div]
  apply (dispersion_ratio.div_const (gap d K)).congr'
  filter_upwards [self_mem_nhdsWithin] with k hn
  have hn' : k ≠ 0 := hn
  rw [← susceptibility_eq, susceptibility, response, div_inv_eq_mul]
  field_simp
  ring


section Finite

variable {ι : Type} [Fintype ι]

def radiusSq (x : ι → ℝ) := ∑ i, x i ^ 2

def energy (q x : ι → ℝ) := ∑ i, q i * x i ^ 2

def tilt (q : ι → ℝ) (s : ℝ) (x : ι → ℝ) := exp (-energy q x - s * radiusSq x)

def occupied (q : ι → ℝ) (s : ℝ) := ∑ i, 1 / (2 * (q i + s))

def factor (q : ι → ℝ) (s : ℝ) := ∏ i, √(π / (q i + s))

def cost (q : ι → ℝ) (N s : ℝ) := log (factor q s) + s * N

def regular (q : ι → ℝ) (s : ℝ) : Prop := ∀ i, 0 < q i + s

def cap (N : ℝ) : Set (ι → ℝ) := {x | radiusSq x ≤ N}

def ballZ (q : ι → ℝ) (N : ℝ) := ∫ x in cap N, tilt q 0 x

theorem cap_measurable (N : ℝ) : MeasurableSet (cap (ι := ι) N) := by
  have hc : Continuous (radiusSq (ι := ι)) := by unfold radiusSq; fun_prop
  exact measurableSet_le hc.measurable measurable_const

theorem tilt_prod (q : ι → ℝ) (s : ℝ) (x : ι → ℝ) :
    tilt q s x = ∏ i, exp (-(q i + s) * x i ^ 2) := by
  unfold tilt energy radiusSq
  rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem tilt_integrable {q : ι → ℝ} {s : ℝ} (hs : regular q s) :
    Integrable (tilt q s) := by
  simp_rw [show tilt q s = (fun x => ∏ i, exp (-(q i + s) * x i ^ 2)) from funext (tilt_prod q s)]
  exact Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun i a => exp (-(q i + s) * a ^ 2))
    (fun i => integrable_exp_neg_mul_sq (hs i))

theorem tilt_integral (q : ι → ℝ) (s : ℝ) : ∫ x, tilt q s x = factor q s := by
  simp_rw [tilt_prod]
  rw [integral_fintype_prod_volume_eq_prod (fun i (a : ℝ) => exp (-(q i + s) * a ^ 2))]
  simp only [integral_gaussian, factor]

theorem factor_pos {q : ι → ℝ} {s : ℝ} (hs : regular q s) : 0 < factor q s := by
  apply Finset.prod_pos
  intro i _
  exact sqrt_pos.mpr (div_pos pi_pos (hs i))

theorem log_factor {q : ι → ℝ} {s : ℝ} (hs : regular q s) :
    log (factor q s) = ∑ i, (log π - log (q i + s)) / 2 := by
  unfold factor
  rw [Real.log_prod (fun i _ => (sqrt_pos.mpr (div_pos pi_pos (hs i))).ne')]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Real.log_sqrt (div_pos pi_pos (hs i)).le, Real.log_div pi_pos.ne' (hs i).ne']

theorem log_factor_tangent {q : ι → ℝ} {s r : ℝ} (hs : regular q s) (hr : regular q r) :
    log (factor q r) - log (factor q s) ≤ (s - r) * occupied q r := by
  rw [log_factor hr, log_factor hs, ← Finset.sum_sub_distrib, occupied, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := Real.log_le_sub_one_of_pos (div_pos (hs i) (hr i))
  rw [Real.log_div (hs i).ne' (hr i).ne'] at hh
  have h1 := (hr i).ne'
  rw [show (s - r) * (1 / (2 * (q i + r))) = ((q i + s) / (q i + r) - 1) / 2 by
    field_simp
    ring]
  linarith

def saddle (q : ι → ℝ) (N r : ℝ) : Prop :=
  0 ≤ r ∧ regular q r ∧ occupied q r ≤ N ∧ r * occupied q r = r * N

theorem saddle_minimizes {q : ι → ℝ} {N r s : ℝ} (hr : saddle q N r)
    (hs : regular q s) (hp : 0 ≤ s) : cost q N r ≤ cost q N s := by
  unfold cost
  have h := log_factor_tangent hs hr.2.1
  linarith only [h, hr.2.2.2, mul_le_mul_of_nonneg_left hr.2.2.1 hp]

omit [Fintype ι] in
theorem regular_advance {q : ι → ℝ} {s r : ℝ} (hr : regular q r) (hs : r ≤ s) :
    regular q s := fun i => (hr i).trans_le (add_le_add_right hs _)

theorem occupied_continuous {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    ContinuousOn (occupied q) (Ici 0) := by
  apply continuousOn_finset_sum
  intro i _
  exact continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
    (fun x hx => (mul_pos two_pos (add_pos_of_pos_of_nonneg (hq i) hx)).ne')

theorem occupied_far (q : ι → ℝ) : Tendsto (occupied q) atTop (𝓝 0) := by
  have ht (i : ι) : Tendsto (fun s : ℝ => 1 / (2 * (q i + s))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_left _ (q i) tendsto_id).const_mul_atTop
      two_pos)
  unfold occupied
  simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => ht i)

theorem saddle_exists {q : ι → ℝ} {N : ℝ} (hq : ∀ i, 0 < q i) (hn : 0 < N) :
    ∃ r, saddle q N r := by
  by_cases h : occupied q 0 ≤ N
  · exact ⟨0, le_rfl, fun i => by simpa using hq i, h, by ring⟩
  obtain ⟨b, hb, hb'⟩ := ((eventually_gt_atTop 0).and
    ((occupied_far q).eventually (gt_mem_nhds hn))).exists
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hb.le
    ((occupied_continuous hq).mono Icc_subset_Ici_self)
    (show N ∈ Icc (occupied q b) (occupied q 0) from ⟨le_of_lt hb', (lt_of_not_ge h).le⟩)
  exact ⟨r, hr.1, fun i => add_pos_of_pos_of_nonneg (hq i) hr.1, he.le, by rw [he]⟩

theorem occupied_upper {q : ι → ℝ} {N r u M : ℝ}
    (hr : saddle q N r) (hu : 0 < u) (hm : 0 < M) (hmax : ∀ i, q i + r ≤ M) :
    (M + u) * occupied q (r + u) ≤ M * N := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hr.2.2.1 hm.le)
  rw [occupied, occupied, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := hr.2.1 i
  rw [← add_assoc]
  have hhi := add_pos hh hu
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (hmax i) hu.le]

theorem occupied_lower {q : ι → ℝ} {N r u : ℝ} (hq : ∀ i, 0 ≤ q i)
    (hr : saddle q N r) (hu : 0 < u) :
    r * N ≤ (r + u) * occupied q (r + u) := by
  rw [← hr.2.2.2, occupied, occupied, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := hr.2.1 i
  rw [← add_assoc]
  have hhi := add_pos hh hu
  field_simp
  nlinarith [mul_nonneg (hq i) hu.le]

theorem factor_compare {q : ι → ℝ} {s r a b : ℝ} (hs : regular q s) (hr : regular q r)
    (h : a + (s - r) * occupied q r ≤ b) :
    exp a * factor q r ≤ exp b * factor q s := by
  nth_rw 1 [← Real.exp_log (factor_pos hr)]
  nth_rw 1 [← Real.exp_log (factor_pos hs)]
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [h, log_factor_tangent hs hr]

def loss (u M : ℝ) := u ^ 2 / (M + 3 * u)
def cutoff (u N r : ℝ) := (r - u) * N / (r + 3 * u)

theorem upper_tail {q : ι → ℝ} {N r u M : ℝ} (hn : 0 < N)
    (hr : saddle q N r) (hu : 0 < u) (hm : 0 < M) (hmax : ∀ i, q i + r ≤ M) :
    exp (-u * N) * factor q (r + u) ≤ exp (-loss u M * N) * factor q (r + 2 * u) := by
  apply factor_compare (regular_advance hr.2.1 (by linarith)) (regular_advance hr.2.1 (by linarith))
  have ht := occupied_upper hr hu hm hmax
  have ht' : loss u M * N ≤ u * (N - occupied q (r + u)) := by
    have hb : loss u M ≤ u^2 / (M + u) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    refine (mul_le_mul_of_nonneg_right hb hn.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < M + u)]
    linarith only [mul_le_mul_of_nonneg_left ht hu.le]
  linarith only [ht']

theorem lower_tail {q : ι → ℝ} {N r u M : ℝ} (hn : 0 < N) (hq : ∀ i, 0 ≤ q i)
    (hr : saddle q N r) (hu : 0 < u) (hmax : r ≤ M) :
    exp (u * cutoff u N r) * factor q (r + 3 * u) ≤
      exp (-loss u M * N) * factor q (r + 2 * u) := by
  apply factor_compare (regular_advance hr.2.1 (by linarith)) (regular_advance hr.2.1 (by linarith))
  have ht := occupied_lower hq hr (show 0 < 3 * u by positivity)
  have hh := hr.1
  have ht' : loss u M * N ≤ u * (occupied q (r + 3 * u) - cutoff u N r) := by
    have hb : loss u M ≤ u^2 / (r + 3 * u) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    refine (mul_le_mul_of_nonneg_right hb hn.le).trans ?_
    unfold cutoff
    field_simp
    rw [mul_comm 3] at ht
    linarith only [ht]
  linarith only [ht']

theorem cap_bound {q : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) (N : ℝ) (x : ι → ℝ) :
    (cap N).indicator (tilt q 0) x ≤ exp (r * N) * tilt q r x := by
  by_cases hx : radiusSq x ≤ N
  · rw [indicator_of_mem (show x ∈ cap N from hx)]
    unfold tilt
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hx hr]
  · rw [indicator_of_notMem (show x ∉ cap N from hx)]
    exact (mul_pos (exp_pos _) (exp_pos _)).le

theorem cap_integrable {q : ι → ℝ} {N r : ℝ} (hr : saddle q N r) :
    Integrable ((cap N).indicator (tilt q 0)) := by
  apply ((tilt_integrable hr.2.1).const_mul (exp (r * N))).mono'
  · have hc : Continuous (tilt q 0) := by unfold tilt energy radiusSq; fun_prop
    exact (hc.measurable.indicator (cap_measurable N)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (cap N).indicator (tilt q 0) x from
      indicator_nonneg (fun _ _ => (exp_pos _).le) _)]
    exact cap_bound hr.1 N x

theorem ball_upper {q : ι → ℝ} {N r : ℝ} (hr : saddle q N r) :
    ballZ q N ≤ exp (cost q N r) := by
  have h := integral_mono (cap_integrable hr)
    ((tilt_integrable hr.2.1).const_mul (exp (r * N))) (cap_bound hr.1 N)
  rw [integral_indicator (cap_measurable N), integral_const_mul, tilt_integral] at h
  rw [cost, Real.exp_add, Real.exp_log (factor_pos hr.2.1), mul_comm]
  exact h

theorem shell_split {q : ι → ℝ} {N R s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) (x : ι → ℝ) :
    tilt q s x ≤
    exp (-s * R) * (cap N).indicator (tilt q 0) x +
      exp (-u * N) * tilt q (s - u) x + exp (u * R) * tilt q (s + u) x := by
  have ha : 0 ≤ exp (-s * R) * (cap N).indicator (tilt q 0) x :=
    mul_nonneg (exp_pos _).le (indicator_nonneg (fun _ _ => (exp_pos _).le) _)
  have hb : 0 ≤ exp (-u * N) * tilt q (s - u) x := (mul_pos (exp_pos _) (exp_pos _)).le
  have hc : 0 ≤ exp (u * R) * tilt q (s + u) x := (mul_pos (exp_pos _) (exp_pos _)).le
  by_cases hx : radiusSq x ≤ N
  · by_cases hy : R ≤ radiusSq x
    · refine le_trans ?_ ((le_add_of_nonneg_right hb).trans (le_add_of_nonneg_right hc))
      rw [indicator_of_mem (show x ∈ cap N from hx)]
      unfold tilt
      rw [← exp_add, exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hy hs]
    · refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg ha hb))
      unfold tilt
      rw [← exp_add, exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hy) hu.le]
  · refine le_trans ?_ ((le_add_of_nonneg_left ha).trans (le_add_of_nonneg_right hc))
    unfold tilt
    rw [← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hx) hu.le]

theorem shell_mass {q : ι → ℝ} {N r u : ℝ} (hr : saddle q N r) (hu : 0 < u) (R : ℝ) :
    factor q (r + 2 * u) ≤
      exp (-(r + 2 * u) * R) * ballZ q N +
      exp (-u * N) * factor q (r + u) + exp (u * R) * factor q (r + 3 * u) := by
  let s := r + 2 * u
  have hr' := hr.2.1
  have hp : 0 ≤ s := by unfold s; linarith [hr.1]
  have hA := (cap_integrable hr).const_mul (exp (-s * R))
  have hB := (tilt_integrable (regular_advance hr' (s := s - u) (by unfold s; linarith))).const_mul
    (exp (-u * N))
  have hC := (tilt_integrable (regular_advance hr' (s := s + u) (by unfold s; linarith))).const_mul
    (exp (u * R))
  have h := integral_mono (tilt_integrable (regular_advance hr' (s := s) (by unfold s; linarith)))
    ((hA.add hB).add hC) (shell_split hp hu)
  rw [integral_add' (hA.add hB) hC, integral_add' hA hB, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_indicator (cap_measurable N), tilt_integral, tilt_integral, tilt_integral,
    show s - u = r + u by unfold s; ring, show s + u = r + 3 * u by unfold s; ring] at h
  exact h

theorem shell_floor {q : ι → ℝ} {N r u M : ℝ} (hn : 0 < N) (hq : ∀ i, 0 ≤ q i)
    (hr : saddle q N r) (hu : 0 < u) (hm : 0 < M) (hb : r ≤ M) (hmax : ∀ i, q i + r ≤ M)
    (ht : exp (-loss u M * N) ≤ 1 / 4) :
    exp ((r + 2 * u) * cutoff u N r) * factor q (r + 2 * u) / 2 ≤ ballZ q N := by
  have hp := factor_pos (regular_advance hr.2.1 (s := r + 2 * u) (by linarith))
  have h := shell_mass hr hu (cutoff u N r)
  have ht' := mul_le_mul_of_nonneg_right ht hp.le
  have hf : factor q (r + 2 * u) / 2 ≤ exp (-(r + 2 * u) * cutoff u N r) * ballZ q N := by
    linarith only [h, ht', lower_tail hn hq hr hu hb, upper_tail hn hr hu hm hmax]
  rw [neg_mul, exp_neg, le_inv_mul_iff₀ (exp_pos _), ← mul_div_assoc] at hf
  exact hf

theorem ball_lower {q : ι → ℝ} {N r u M : ℝ} (hn : 0 < N) (hq : ∀ i, 0 ≤ q i)
    (hr : saddle q N r) (hu : 0 < u) (hm : 0 < M) (hb : r ≤ M) (hmax : ∀ i, q i + r ≤ M)
    (ht : exp (-loss u M * N) ≤ 1 / 4) :
    exp (cost q N r - 4 * u * N) / 2 ≤ ballZ q N := by
  apply le_trans _ (shell_floor hn hq hr hu hm hb hmax ht)
  rw [cost, add_sub_assoc, add_comm, exp_add, exp_log (factor_pos hr.2.1)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply factor_compare (regular_advance hr.2.1 (by linarith)) hr.2.1
  have hp := hr.1
  have hh : (r - 2 * u) * N ≤ (r + 2 * u) * cutoff u N r := by
    unfold cutoff
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < r + 3 * u)]
    linarith only [mul_nonneg (sq_nonneg u) hn.le]
  linarith only [hh, mul_le_mul_of_nonneg_left hr.2.2.1 hu.le]

def uniformMode (N : ℝ) (x : ι → ℝ) (θ : ℝ) := √(N - radiusSq x) * cos θ
def nextMode (N : ℝ) (x : ι → ℝ) (θ : ℝ) := √(N - radiusSq x) * sin θ

theorem exact_sphere {N : ℝ} {x : ι → ℝ} (hx : x ∈ cap N) (θ : ℝ) :
    radiusSq x + uniformMode N x θ ^ 2 + nextMode N x θ ^ 2 = N := by
  unfold uniformMode nextMode
  rw [mul_pow, mul_pow, sq_sqrt (sub_nonneg.mpr hx)]
  linarith only [congrArg (fun v => (N - radiusSq x) * v) (cos_sq_add_sin_sq θ)]

def density (q : ι → ℝ) (N a : ℝ) (x : ι → ℝ) :=
  tilt q 0 x * axis (a * (N - radiusSq x) / 4)

def sphereZ (q : ι → ℝ) (N a : ℝ) := ∫ x in cap N, density q N a x

theorem density_angular (q : ι → ℝ) {N : ℝ} (a : ℝ) {x : ι → ℝ} (hx : x ∈ cap N) :
    density q N a x = (2 / π) * ∫ θ in Ioc 0 (π / 2),
      exp (-energy q x - a * nextMode N x θ ^ 2) := by
  unfold density tilt axis
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ _
  dsimp only
  rw [← exp_add, nextMode, mul_pow, sq_sqrt (sub_nonneg.mpr hx), band]
  congr 1
  ring

theorem axis_floor {t : ℝ} (ht : 0 ≤ t) : exp (-4 * t) ≤ axis t := by
  have hc : Continuous (fun k => exp (-t * band k)) :=
    (continuous_const.mul continuous_band).rexp
  have hs : ∀ k ∈ Ioc 0 (π / 2), exp (-4 * t) ≤ exp (-t * band k) := by
    intro k _
    rw [exp_le_exp, band]
    linarith only [mul_le_mul_of_nonneg_left (Real.sin_sq_le_one k) ht]
  have hh := mul_le_mul_of_nonneg_left (setIntegral_mono_on (μ := volume)
    continuous_const.integrableOn_Ioc hc.integrableOn_Ioc measurableSet_Ioc hs)
    (by positivity : 0 ≤ 2 / π)
  rw [setIntegral_const, smul_eq_mul, volume_real_Ioc, sub_zero, max_eq_left pi_div_two_pos.le] at hh
  refine le_trans (le_of_eq ?_) hh
  field_simp

theorem density_bounds (q : ι → ℝ) {N a : ℝ} (ha : 0 ≤ a) {x : ι → ℝ} (hx : x ∈ cap N) :
    exp (-a * N) * tilt q 0 x ≤ density q N a x ∧ density q N a x ≤ tilt q 0 x := by
  have hp : 0 ≤ a * (N - radiusSq x) / 4 :=
    div_nonneg (mul_nonneg ha (sub_nonneg.mpr hx)) (by norm_num)
  have hn : 0 ≤ radiusSq x := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have h : 0 < tilt q 0 x := exp_pos _
  constructor
  · unfold density
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ h.le
    apply le_trans _ (axis_floor hp)
    rw [exp_le_exp]
    linarith only [mul_nonneg ha hn]
  · exact mul_le_of_le_one_right h.le (axis_le_one hp)

theorem sphere_bounds {q : ι → ℝ} {N r a : ℝ} (hr : saddle q N r) (ha : 0 ≤ a) :
    exp (-a * N) * ballZ q N ≤ sphereZ q N a ∧ sphereZ q N a ≤ ballZ q N := by
  have hb : IntegrableOn (tilt q 0) (cap N) :=
    (integrable_indicator_iff (cap_measurable N)).mp (cap_integrable hr)
  have hc : Continuous (density q N a) := by
    unfold density tilt energy radiusSq
    have := continuous_axis
    fun_prop
  have hs : IntegrableOn (density q N a) (cap N) := by
    apply hb.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (cap_measurable N)] with x hx
    have hp : 0 < density q N a x := mul_pos (exp_pos _) (axis_pos _)
    rw [Real.norm_eq_abs, abs_of_pos hp]
    exact (density_bounds q ha hx).2
  unfold ballZ sphereZ
  rw [← integral_const_mul]
  exact ⟨setIntegral_mono_on (hb.const_mul _) hs (cap_measurable N)
    (fun _ hx => (density_bounds q ha hx).1), setIntegral_mono_on hs hb (cap_measurable N)
    (fun _ hx => (density_bounds q ha hx).2)⟩

theorem pressure_error {q : ι → ℝ} {N r u M a : ℝ} (hn : 0 < N) (hq : ∀ i, 0 ≤ q i)
    (hr : saddle q N r) (hu : 0 < u) (hm : 0 < M) (hb : r ≤ M) (hmax : ∀ i, q i + r ≤ M)
    (ht : exp (-loss u M * N) ≤ 1 / 4) (ha : 0 ≤ a) :
    0 < sphereZ q N a ∧
      |log (sphereZ q N a) / N - cost q N r / N| ≤ 4 * u + a + log 2 / N := by
  have h := sphere_bounds hr ha
  have hl := (mul_le_mul_of_nonneg_left (ball_lower hn hq hr hu hm hb hmax ht)
    (exp_pos (-a * N)).le).trans h.1
  have hp : 0 < sphereZ q N a := lt_of_lt_of_le (by positivity) hl
  have h1 := Real.log_le_log (by positivity) hl
  have h2 := Real.log_le_log hp (h.2.trans (ball_upper hr))
  rw [Real.log_mul (exp_pos _).ne' (by positivity), log_div (exp_pos _).ne' two_ne_zero,
    log_exp, log_exp] at h1
  rw [log_exp] at h2
  refine ⟨hp, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right h2 hn.le)), neg_sub,
    ← sub_div, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hn]
  linarith only [h1]

end Finite

theorem pressure_limit {I : ℕ → Type} [∀ n, Fintype (I n)] {q : ∀ n, I n → ℝ} {N r a : ℕ → ℝ}
    {M : ℝ} (hn : Tendsto N atTop atTop) (ha : Tendsto a atTop (𝓝 0)) (hm : 0 < M)
    (hq : ∀ n i, 0 ≤ q n i) (hr : ∀ n, saddle (q n) (N n) (r n))
    (hb : ∀ n, r n ≤ M) (hmax : ∀ n i, q n i + r n ≤ M) (hpos : ∀ n, 0 ≤ a n) :
    Tendsto (fun n => log (sphereZ (q n) (N n) (a n)) / N n - cost (q n) (N n) (r n) / N n)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let u := ε / 8
  have hu : 0 < u := by unfold u; positivity
  have hc : 0 < loss u M := by unfold loss; positivity
  have ht : Tendsto (fun n => exp (-loss u M * N n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hn.const_mul_atTop hc))
  have hsmall : Tendsto (fun n => a n + log 2 / N n) atTop (𝓝 0) := by
    simpa using ha.add ((tendsto_const_nhds (x := log 2)).div_atTop hn)
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by positivity)),
    hsmall.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))] with n hN hT hS
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (pressure_error hN (hq n) (hr n) hu hm
    (hb n) (hmax n) (le_of_lt hT) (hpos n)).2 ?_
  unfold u
  change a n + log 2 / N n < ε / 2 at hS
  linarith


section Condensate

variable {ι : Type} [Fintype ι]

def angular (q : ι → ℝ) (N a : ℝ) (x : ι → ℝ) (θ : ℝ) :=
  exp (-energy q x - a * nextMode N x θ ^ 2)

def numeratorAt (q : ι → ℝ) (N a : ℝ) (x : ι → ℝ) :=
  (2 / π) * ∫ θ in Ioc 0 (π / 2), uniformMode N x θ ^ 2 * angular q N a x θ

def condensate (q : ι → ℝ) (N a : ℝ) :=
  (∫ x in cap N, numeratorAt q N a x) / sphereZ q N a / N

theorem axis_antitone : Antitone axis := by
  intro s t h
  have hc (z : ℝ) : Continuous (fun k => exp (-z * band k)) :=
    (continuous_const.mul continuous_band).rexp
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2 / π)
  exact setIntegral_mono_on (hc t).integrableOn_Ioc (hc s).integrableOn_Ioc measurableSet_Ioc
    (fun k _ => exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (band_nonneg k)))

theorem tilt_on_cap {q : ι → ℝ} {N r : ℝ} (hr : saddle q N r) :
    IntegrableOn (tilt q 0) (cap N) :=
  (integrable_indicator_iff (cap_measurable N)).mp (cap_integrable hr)

theorem density_int {q : ι → ℝ} {N r a : ℝ} (hr : saddle q N r) (ha : 0 ≤ a) :
    IntegrableOn (density q N a) (cap N) := by
  have hc : Continuous (density q N a) := by
    unfold density tilt energy radiusSq
    have := continuous_axis
    fun_prop
  apply (tilt_on_cap hr).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (cap_measurable N)] with x hx
  have hp : 0 < density q N a x := mul_pos (exp_pos _) (axis_pos _)
  rw [Real.norm_eq_abs, abs_of_pos hp]
  exact (density_bounds q ha hx).2

theorem hard_floor {q : ι → ℝ} {N r a : ℝ} (hr : saddle q N r) (ha : 0 ≤ a) :
    axis (a * N / 4) * ballZ q N ≤ sphereZ q N a := by
  unfold ballZ sphereZ
  rw [← integral_const_mul]
  apply setIntegral_mono_on ((tilt_on_cap hr).const_mul _)
    (density_int hr ha) (cap_measurable N)
  intro x _
  have hx : 0 ≤ radiusSq x := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  unfold density
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (axis_antitone (by linarith [mul_nonneg ha hx])) (exp_pos _).le

theorem angular_int (q : ι → ℝ) (N a : ℝ) (x : ι → ℝ) :
    IntegrableOn (angular q N a x) (Ioc 0 (π / 2)) :=
  (by unfold angular nextMode; fun_prop : Continuous (angular q N a x)).integrableOn_Ioc

theorem spin_int (q : ι → ℝ) (N a : ℝ) (x : ι → ℝ) :
    IntegrableOn (fun θ => uniformMode N x θ ^ 2 * angular q N a x θ) (Ioc 0 (π / 2)) :=
  (by unfold angular uniformMode nextMode; fun_prop :
    Continuous (fun θ => uniformMode N x θ ^ 2 * angular q N a x θ)).integrableOn_Ioc

theorem spin_bound (q : ι → ℝ) {N a : ℝ} {x : ι → ℝ} (hx : x ∈ cap N) :
    0 ≤ numeratorAt q N a x ∧ numeratorAt q N a x ≤ N * density q N a x := by
  have hn : 0 ≤ radiusSq x := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  unfold numeratorAt
  constructor
  · exact mul_nonneg (by positivity) (integral_nonneg (fun θ =>
      mul_nonneg (sq_nonneg _) (exp_pos _).le))
  · rw [density_angular q a hx, mul_left_comm N]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← integral_const_mul]
    apply setIntegral_mono_on (spin_int q N a x) ((angular_int q N a x).const_mul _)
      measurableSet_Ioc
    intro θ _
    exact mul_le_mul_of_nonneg_right
      (by linarith only [exact_sphere hx θ, sq_nonneg (nextMode N x θ), hn]) (exp_pos _).le

theorem numerator_int {q : ι → ℝ} {N r a : ℝ} (hr : saddle q N r) (ha : 0 ≤ a) :
    IntegrableOn (numeratorAt q N a) (cap N) := by
  have hc : Continuous (Function.uncurry
      (fun x θ => uniformMode N x θ ^ 2 * angular q N a x θ)) := by
    unfold Function.uncurry uniformMode angular nextMode radiusSq energy
    fun_prop
  apply ((density_int hr ha).const_mul N).mono'
  · exact (hc.stronglyMeasurable.integral_prod_right.const_mul _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (cap_measurable N)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (spin_bound q hx).1]
    exact (spin_bound q hx).2

theorem linear_bound (q : ι → ℝ) {N a v : ℝ} (hv : 0 ≤ a + v) (b : ℝ)
    {x : ι → ℝ} (hx : x ∈ cap N) (θ : ℝ) :
    v * (uniformMode N x θ ^ 2 * angular q N a x θ) +
      (1 - v * b) * angular q N a x θ ≤ exp (v * (N - b)) * tilt q v x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v * (uniformMode N x θ ^ 2 - b)))
    (show 0 ≤ angular q N a x θ from (exp_pos _).le)
  refine le_trans (le_of_eq (by ring)) (h.trans ?_)
  unfold angular tilt
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [congrArg (v * ·) (exact_sphere hx θ), mul_nonneg hv (sq_nonneg (nextMode N x θ))]

theorem linear_angular (q : ι → ℝ) {N a v : ℝ} (hv : 0 ≤ a + v) (b : ℝ)
    {x : ι → ℝ} (hx : x ∈ cap N) :
    v * numeratorAt q N a x + (1 - v * b) * density q N a x ≤
      exp (v * (N - b)) * tilt q v x := by
  have h := setIntegral_mono_on (μ := volume)
    (((spin_int q N a x).const_mul v).add ((angular_int q N a x).const_mul (1 - v * b)))
    continuous_const.integrableOn_Ioc measurableSet_Ioc (fun θ _ => linear_bound q hv b hx θ)
  rw [integral_add' ((spin_int q N a x).const_mul v) ((angular_int q N a x).const_mul _),
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, volume_real_Ioc,
    sub_zero, max_eq_left pi_div_two_pos.le] at h
  unfold numeratorAt
  rw [density_angular q a hx]
  unfold angular at h ⊢
  have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / π)
  rw [← mul_assoc (2 / π) (π / 2), show 2 / π * (π / 2) = 1 by field_simp, one_mul] at hh
  linarith only [hh]

theorem linear_sphere {q : ι → ℝ} {N a r v : ℝ} (hr : saddle q N r) (ha : 0 ≤ a)
    (hv : 0 ≤ a + v) (hs : regular q v) (b : ℝ) :
    v * (∫ x in cap N, numeratorAt q N a x) + (1 - v * b) * sphereZ q N a ≤
      exp (v * (N - b)) * factor q v := by
  have h := setIntegral_mono_on
    (((numerator_int hr ha).const_mul v).add ((density_int hr ha).const_mul (1 - v * b)))
    ((tilt_integrable hs).integrableOn.const_mul (exp (v * (N - b))))
    (cap_measurable N) (fun _ hx => linear_angular q hv b hx)
  rw [integral_add' ((numerator_int hr ha).const_mul v) ((density_int hr ha).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [← tilt_integral]
  exact setIntegral_le_integral (tilt_integrable hs)
    (Eventually.of_forall (fun _ => (exp_pos _).le))

theorem ball_ordered {q : ι → ℝ} {N u : ℝ} (hr : saddle q N 0) (hu : 0 < u)
    (hs : regular q (-u)) :
    factor q 0 ≤ ballZ q N + exp (-u * N) * factor q (-u) := by
  have hp (x : ι → ℝ) :
      tilt q 0 x ≤ (cap N).indicator (tilt q 0) x + exp (-u * N) * tilt q (-u) x := by
    by_cases hx : x ∈ cap N
    · rw [indicator_of_mem hx]
      exact le_add_of_nonneg_right (mul_pos (exp_pos _) (exp_pos _)).le
    · rw [indicator_of_notMem hx, zero_add]
      unfold tilt
      rw [← exp_add, exp_le_exp]
      have h : N < radiusSq x := lt_of_not_ge hx
      linarith only [mul_le_mul_of_nonneg_left h.le hu.le]
  have h := integral_mono (tilt_integrable hr.2.1)
    ((cap_integrable hr).add ((tilt_integrable hs).const_mul (exp (-u * N)))) hp
  rw [integral_add' (cap_integrable hr) ((tilt_integrable hs).const_mul _),
    integral_indicator (cap_measurable N), integral_const_mul, tilt_integral, tilt_integral] at h
  exact h

omit [Fintype ι] in
theorem regular_neg {q : ι → ℝ} {a e : ℝ} (hq : ∀ i, a ≤ q i)
    (ha : 0 < a) (he : e ≤ 1 / 2) : regular q (-(e * a)) := by
  intro i
  linarith only [hq i, ha, mul_le_mul_of_nonneg_right he ha.le]

theorem occupied_neg {q : ι → ℝ} {a e : ℝ} (hq : ∀ i, a ≤ q i)
    (ha : 0 < a) (he : 0 < e) (he' : e ≤ 1 / 2) :
    occupied q (-(e * a)) ≤ (1 + 2 * e) * occupied q 0 := by
  rw [occupied, occupied, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hp := regular_neg hq ha he' i
  have hp' := ha.trans_le (hq i)
  rw [add_zero]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (hq i) he.le,
    mul_le_mul_of_nonneg_right he' (mul_pos he ha).le]

theorem occupied_pos {q : ι → ℝ} {a e : ℝ} (hq : ∀ i, a ≤ q i)
    (ha : 0 < a) (he : 0 < e) :
    (1 - 2 * e) * occupied q 0 ≤ occupied q (e * a) := by
  rw [occupied, occupied, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hp := ha.trans_le (hq i)
  have hq' := add_pos hp (mul_pos he ha)
  rw [add_zero]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (hq i) he.le,
    mul_pos (sq_pos_of_pos he) ha, mul_pos he ha]

theorem below_bound {q : ι → ℝ} {a e N : ℝ} (hq : ∀ i, a ≤ q i)
    (ha : 0 < a) (he : 0 < e) (he' : e ≤ 1 / 2) (hR : occupied q 0 ≤ N) :
    exp (-(e * a) * (occupied q 0 + 3 * e * N)) * factor q (-(e * a)) ≤
      exp (-(e ^ 2) * (a * N)) * factor q 0 := by
  have hs : regular q 0 := fun i => by simpa using ha.trans_le (hq i)
  apply factor_compare hs (regular_neg hq ha he')
  have hh := occupied_neg hq ha he he'
  have h : occupied q (-(e * a)) ≤ occupied q 0 + 2 * e * N := by
    linarith only [hh, mul_le_mul_of_nonneg_left hR he.le]
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos he ha).le]

theorem above_bound {q : ι → ℝ} {a e N : ℝ} (hq : ∀ i, a ≤ q i)
    (ha : 0 < a) (he : 0 < e) (hR : occupied q 0 ≤ N) :
    exp ((e * a) * (occupied q 0 - 3 * e * N)) * factor q (e * a) ≤
      exp (-(e ^ 2) * (a * N)) * factor q 0 := by
  have hs : regular q 0 := fun i => by simpa using ha.trans_le (hq i)
  apply factor_compare hs (regular_advance hs (mul_pos he ha).le)
  have hh := occupied_pos hq ha he
  have h : occupied q 0 - 2 * e * N ≤ occupied q (e * a) := by
    linarith only [hh, mul_le_mul_of_nonneg_left hR he.le]
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos he ha).le]

theorem ordered_floor {q : ι → ℝ} {a e N : ℝ} (hq : ∀ i, a ≤ q i)
    (ha : 0 < a) (he : 0 < e) (he' : e ≤ 1 / 2) (hr : saddle q N 0)
    (hR : occupied q 0 + 3 * e * N ≤ N)
    (ht : exp (-(e ^ 2) * (a * N)) ≤ 1 / 2) :
    axis (a * N / 4) * (factor q 0 / 2) ≤ sphereZ q N a := by
  apply le_trans _ (hard_floor hr ha.le)
  apply mul_le_mul_of_nonneg_left _ (axis_pos _).le
  have h := ball_ordered hr (mul_pos he ha) (regular_neg hq ha he')
  have hh : exp (-(e * a) * N) * factor q (-(e * a)) ≤ (1 / 2) * factor q 0 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (factor_pos hr.2.1).le)
    refine le_trans ?_ (below_bound hq ha he he' hr.2.2.1)
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hR (neg_nonpos.mpr (mul_pos he ha).le)))
      (factor_pos (regular_neg hq ha he')).le
  linarith only [h, hh]

theorem condensate_error {q : ι → ℝ} {a e N : ℝ} (hq : ∀ i, a ≤ q i)
    (hn : 0 < N) (ha : 0 < a) (he : 0 < e) (he' : e ≤ 1 / 2)
    (hR : occupied q 0 + 3 * e * N ≤ N)
    (ht : exp (-(e ^ 2) * (a * N)) ≤ axis (a * N / 4) / 2) :
    |condensate q N a - (1 - occupied q 0 / N)| ≤ 3 * e := by
  have hs : regular q 0 := fun i => by simpa using ha.trans_le (hq i)
  have hr : saddle q N 0 :=
    ⟨le_rfl, hs, by linarith only [hR, mul_pos he hn], by ring⟩
  have ht' := ht.trans (div_le_div_of_nonneg_right
    (axis_le_one (by positivity)) (by norm_num))
  have hf := ordered_floor hq ha he he' hr hR ht'
  have hp : 0 < sphereZ q N a := lt_of_lt_of_le
    (mul_pos (axis_pos _) (div_pos (factor_pos hs) two_pos)) hf
  have hb : exp (-(e ^ 2) * (a * N)) * factor q 0 ≤ sphereZ q N a := by
    apply le_trans _ hf
    rw [← mul_div_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right ht (factor_pos hs).le
  let R := occupied q 0
  have hupper := linear_sphere hr ha.le (show 0 ≤ a + e * a by positivity)
    (regular_advance hs (mul_pos he ha).le) (N - R + 3 * e * N)
  have hlower := linear_sphere hr ha.le
    (show 0 ≤ a + -(e * a) by linarith [mul_le_mul_of_nonneg_right he' ha.le])
    (regular_neg hq ha he') (N - R - 3 * e * N)
  rw [show N - (N - R + 3 * e * N) = R - 3 * e * N by ring] at hupper
  rw [show N - (N - R - 3 * e * N) = R + 3 * e * N by ring] at hlower
  have hh := hupper.trans ((above_bound hq ha he hr.2.2.1).trans hb)
  have hl := hlower.trans ((below_bound hq ha he he' hr.2.2.1).trans hb)
  have hm : (∫ x in cap N, numeratorAt q N a x) ≤ (N - R + 3 * e * N) * sphereZ q N a := by
    apply le_of_mul_le_mul_left _ (mul_pos he ha)
    linarith only [hh]
  have hm' : (N - R - 3 * e * N) * sphereZ q N a ≤ (∫ x in cap N, numeratorAt q N a x) := by
    apply le_of_mul_le_mul_left _ (mul_pos he ha)
    linarith only [hl]
  rw [condensate, show 1 - occupied q 0 / N = (N - occupied q 0) / N by rw [sub_div, div_self hn.ne'], ← sub_div, abs_div, abs_of_pos hn,
    div_le_iff₀ hn, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp, div_le_iff₀ hp]
  unfold R at hm hm'
  constructor <;> linarith only [hm, hm']

theorem axis_dominates {e : ℝ} (he : 0 < e) :
    ∀ᶠ t in atTop, exp (-(e ^ 2) * t) ≤ axis (t / 4) / 2 := by
  have h₁ : Tendsto (fun t => √t * exp (-(e ^ 2) * t)) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (e ^ 2) (sq_pos_of_pos he)
  have h₂ := axis_limit.comp
    (show Tendsto (fun t : ℝ => t / 4) atTop atTop from
      tendsto_id.atTop_div_const (by norm_num))
  filter_upwards [eventually_gt_atTop 0,
    h₁.eventually (gt_mem_nhds (show 0 < heatConstant / 2 by linarith [heatConstant_pos])),
    h₂.eventually (lt_mem_nhds (show heatConstant / 2 < heatConstant by linarith [heatConstant_pos]))]
    with t ht hA hB
  have h := lt_trans hA hB
  change √t * exp (-(e ^ 2) * t) < √(t / 4) * axis (t / 4) at h
  rw [Real.sqrt_div ht.le, show √(4 : ℝ) = 2 by norm_num] at h
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr ht)
  linarith only [h]

end Condensate

theorem condensate_limit {I : ℕ → Type} [∀ n, Fintype (I n)] {q : ∀ n, I n → ℝ} {N a : ℕ → ℝ}
    {ρ : ℝ} (hn : ∀ n, 0 < N n) (ha : ∀ n, 0 < a n) (hq : ∀ n i, a n ≤ q n i)
    (hscale : Tendsto (fun n => a n * N n) atTop atTop)
    (hbulk : Tendsto (fun n => occupied (q n) 0 / N n) atTop (𝓝 ρ)) (hρ : ρ < 1) :
    Tendsto (fun n => condensate (q n) (N n) (a n)) atTop (𝓝 (1 - ρ)) := by
  have h : Tendsto (fun n => condensate (q n) (N n) (a n) - (1 - occupied (q n) 0 / N n))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let e := min (ε / 4) (min ((1 - ρ) / 4) (1 / 2))
    have hp : 0 < e := lt_min (by positivity) (lt_min (by linarith) (by norm_num))
    have h1 : e ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : e ≤ ε / 4 := min_le_left _ _
    have h3 : e ≤ (1 - ρ) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : ρ < 1 - 3 * e := by linarith
    filter_upwards [hscale.eventually (axis_dominates hp),
      hbulk.eventually (gt_mem_nhds h4)] with n ht hh
    rw [Real.dist_eq, sub_zero]
    have ho : occupied (q n) 0 + 3 * e * N n ≤ N n := by
      change occupied (q n) 0 / N n < 1 - 3 * e at hh
      linarith only [(div_lt_iff₀ (hn n)).mp hh]
    exact lt_of_le_of_lt (condensate_error (hq n) (hn n) (ha n) hp h1 ho ht) (by linarith)
  simpa only [sub_add_cancel, zero_add] using h.add ((tendsto_const_nhds (x := 1)).sub hbulk)


def tick (L j : ℕ) := (j : ℝ) * (π / 2) / (L : ℝ)
def freq (L j : ℕ) := band (tick L j)
def kernel (t k : ℝ) := exp (-t * band k)

def line (L : ℕ) (t : ℝ) :=
  (∑ j ∈ Finset.range L, kernel t (tick L j)) / (L : ℝ)

def excited (L : ℕ) (t : ℝ) := line L t - 1 / (L : ℝ)

theorem tick_zero (L : ℕ) : tick L 0 = 0 := by simp [tick]

theorem tick_limit {L : ℕ} (hL : 0 < L) : tick L L = π / 2 := by
  unfold tick
  exact mul_div_cancel_left₀ _ (by positivity)

theorem tick_mono (L : ℕ) : Monotone (tick L) := by
  intro i j hij
  unfold tick
  gcongr

theorem kernel_start (t : ℝ) : kernel t 0 = 1 := by simp [kernel, band]

theorem kernel_positive (t k : ℝ) : 0 < kernel t k := exp_pos _

theorem kernel_mono {t : ℝ} (ht : 0 ≤ t) : AntitoneOn (kernel t) (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two
    (le_trans (neg_nonpos.mpr pi_div_two_pos.le) hx.1) hy.2 hxy
  have hp := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp h 2) (by norm_num)) (neg_nonpos.mpr ht))

theorem grid_average {L : ℕ} (hL : 0 < L) {t : ℝ} (ht : 0 ≤ t) :
    (∑ j ∈ Finset.range L, kernel t (tick L (j + 1))) / (L : ℝ) ≤ axis t ∧ axis t ≤ line L t := by
  have hc : Continuous (kernel t) := (continuous_const.mul continuous_band).rexp
  have h : axis t = ∑ j ∈ Finset.range L, (2 / π) *
      ∫ k in tick L j..tick L (j + 1), kernel t k := by
    rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals
      (fun _ _ => hc.intervalIntegrable _ _), tick_zero, tick_limit hL,
      intervalIntegral.integral_of_le pi_div_two_pos.le]
    rfl
  have hd (j : ℕ) (a : ℝ) :
      (2 / π) * (∫ _ in tick L j..tick L (j + 1), a) = a / (L : ℝ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    unfold tick
    push_cast
    field_simp
    ring
  have hi (j : ℕ) (hj : j ∈ Finset.range L) :
      Icc (tick L j) (tick L (j + 1)) ⊆ Icc 0 (π / 2) := by
    rw [← tick_zero L, ← tick_limit hL]
    exact Icc_subset_Icc ((tick_mono L) (Nat.zero_le j)) ((tick_mono L) (Finset.mem_range.mp hj))
  rw [h, line, Finset.sum_div, Finset.sum_div]
  constructor
  · apply Finset.sum_le_sum
    intro j hj
    have he := tick_mono L j.le_succ
    rw [← hd j]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on he
      intervalIntegrable_const (hc.intervalIntegrable _ _) (fun k hk =>
        kernel_mono ht (hi j hj hk) (hi j hj (right_mem_Icc.mpr he)) hk.2)) (by positivity)
  · apply Finset.sum_le_sum
    intro j hj
    have he := tick_mono L j.le_succ
    rw [← hd j]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on he
      (hc.intervalIntegrable _ _) intervalIntegrable_const (fun k hk =>
        kernel_mono ht (hi j hj (left_mem_Icc.mpr he)) (hi j hj hk) hk.1)) (by positivity)

theorem excited_bounds {L : ℕ} (hL : 0 < L) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ excited L t ∧ excited L t ≤ axis t := by
  have hs := Finset.sum_range_succ' (fun j => kernel t (tick L j)) L
  rw [Finset.sum_range_succ, tick_zero, kernel_start] at hs
  unfold excited line
  rw [← sub_div]
  constructor
  · apply div_nonneg _ (by positivity)
    refine sub_nonneg.mpr (le_trans ?_ (Finset.single_le_sum
      (f := fun j => kernel t (tick L j)) (fun _ _ => (kernel_positive _ _).le)
      (Finset.mem_range.mpr hL)))
    simp [tick_zero, kernel_start]
  · refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (grid_average hL ht).1
    linarith only [hs, kernel_positive t (tick L L)]

theorem line_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun L : ℕ => line L t) atTop (𝓝 (axis t)) := by
  have h : Tendsto (fun L : ℕ => axis t + 1 / (L : ℝ)) atTop (𝓝 (axis t)) := by
    simpa using (tendsto_const_nhds (x := axis t)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL using (grid_average hL ht).2
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact sub_le_iff_le_add.mp (excited_bounds hL ht).2

theorem freq_floor {L j : ℕ} (hL : 0 < L) (hj : 0 < j) (hj' : j ≤ L) :
    4 / (L : ℝ)^2 ≤ freq L j := by
  have h0 : 0 ≤ tick L j := by unfold tick; positivity
  have h1 : tick L j ≤ π / 2 := (tick_mono L hj').trans_eq (tick_limit hL)
  have h : 1 / (L : ℝ) ≤ sin (tick L j) := by
    refine le_trans ?_ (mul_le_sin h0 h1)
    rw [show 2 / π * tick L j = (j : ℝ) / (L : ℝ) by unfold tick; field_simp]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hj) (by positivity)
  unfold freq band
  rw [show (4 : ℝ) / (L : ℝ)^2 = 4 * (1 / (L : ℝ)) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by norm_num)

theorem kernel_gap {L j : ℕ} (hL : 0 < L) (hj : j < L) {t : ℝ} (ht : 0 < t) :
    (t / (L : ℝ)^2) * kernel t (tick L (j + 1)) ≤ kernel (t / 2) (tick L (j + 1)) := by
  let w := freq L (j + 1)
  have hf : 4 / (L : ℝ)^2 ≤ w := freq_floor hL (Nat.succ_pos _) hj
  have he : t / (L : ℝ)^2 ≤ exp (t / 2 * w) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h := mul_le_mul_of_nonneg_left hf ht.le
    rw [show t * (4 / (L : ℝ)^2) = 4 * (t / (L : ℝ)^2) by ring] at h
    linarith only [h, (show 0 < t / (L : ℝ)^2 by positivity)]
  refine (mul_le_mul_of_nonneg_right he (kernel_positive _ _).le).trans_eq ?_
  change exp (t / 2 * w) * exp (-t * w) = exp (-(t / 2) * w)
  rw [← exp_add]
  congr 1
  ring

theorem excited_weight {L : ℕ} (hL : 0 < L) {t : ℝ} (ht : 0 < t) :
    t / (L : ℝ)^2 * excited L t ≤ axis (t / 2) := by
  have hs := Finset.sum_range_succ' (fun j => kernel t (tick L j)) L
  rw [Finset.sum_range_succ, tick_zero, kernel_start] at hs
  unfold excited line
  rw [← sub_div, ← mul_div_assoc]
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity))
    (grid_average hL (show 0 ≤ t / 2 by positivity)).1
  have hh : (∑ j ∈ Finset.range L, kernel t (tick L j)) - 1 ≤
      ∑ j ∈ Finset.range L, kernel t (tick L (j + 1)) := by
    linarith only [hs, kernel_positive t (tick L L)]
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ t / (L : ℝ)^2))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ hj => kernel_gap hL (Finset.mem_range.mp hj) ht)

def cubeHeat (L : ℕ) (t : ℝ) := line L t ^ 3 - (1 / (L : ℝ)) ^ 3

theorem cubeHeat_pos {L : ℕ} (hL : 0 < L) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cubeHeat L t := by
  unfold cubeHeat
  exact sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (sub_nonneg.mp (excited_bounds hL ht).1) _)

theorem cubeHeat_small {L : ℕ} (hL : 0 < L) {t : ℝ} (ht : 0 ≤ t) :
    cubeHeat L t ≤ 8 := by
  have h := (excited_bounds hL ht).2.trans (axis_le_one ht)
  unfold excited at h
  have hp : line L t ≤ 2 := by
    have h1 : 1 / (L : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hL) (by positivity)
    linarith only [h, h1]
  have hn := (axis_pos t).le.trans (grid_average hL ht).2
  exact le_trans (sub_le_self _ (by positivity : 0 ≤ (1 / (L : ℝ)) ^ 3))
    ((pow_le_pow_left₀ hn hp 3).trans_eq (by norm_num))

def cubeConst := 4 * heatUpper ^ 3 + 6 * (√2 * heatUpper)

theorem cubic_bound {B D : ℝ} (hb : 0 ≤ B)
    (hb' : B ≤ heatUpper) (hd' : D ^ 2 * B ≤ √2 * heatUpper) :
    (B + D)^3 - D^3 ≤ cubeConst := by
  unfold cubeConst
  have h : D * B^2 ≤ B^3 + D^2 * B := by
    rcases le_total D B with h|h
    · exact le_add_of_le_of_nonneg
        (by nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg B)]) (by positivity)
    · apply le_add_of_nonneg_of_le (by positivity)
      linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (hb.trans h) hb)]
  linarith only [h, pow_le_pow_left₀ hb hb' 3, hd']

theorem cubeHeat_tail {L : ℕ} (hL : 0 < L) {t : ℝ} (ht : 0 < t) :
    cubeHeat L t ≤ cubeConst * t ^ (-(3 / 2 : ℝ)) := by
  let B := √t * excited L t
  let D := √t / (L : ℝ)
  have hb : 0 ≤ B := mul_nonneg (sqrt_nonneg _) (excited_bounds hL ht.le).1
  have hb' : B ≤ heatUpper :=
    (mul_le_mul_of_nonneg_left (excited_bounds hL ht.le).2 (sqrt_nonneg _)).trans (axis_upper ht)
  have hd' : D ^ 2 * B ≤ √2 * heatUpper := by
    unfold D B
    rw [div_pow, sq_sqrt ht.le, mul_left_comm]
    apply le_trans (mul_le_mul_of_nonneg_left (excited_weight hL ht) (sqrt_nonneg _))
    have h := mul_le_mul_of_nonneg_left (axis_upper (show 0 < t / 2 by positivity))
      (sqrt_nonneg 2)
    rw [Real.sqrt_div ht.le, ← mul_assoc,
      mul_div_cancel₀ _ (by positivity : √(2 : ℝ) ≠ 0)] at h
    exact h
  have hh := cubic_bound hb hb' hd'
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht _),
    Real.rpow_div_two_eq_sqrt _ ht.le]
  norm_cast
  unfold cubeHeat
  unfold B D excited at hh
  exact le_trans (le_of_eq (by ring)) hh

def cubeBound (t : ℝ) := if t ≤ 1 then (8 : ℝ) else cubeConst * t ^ (-(3 / 2 : ℝ))

theorem cubeBound_int : IntegrableOn cubeBound (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  apply IntegrableOn.union
  · exact (continuous_const (y := (8 : ℝ))).integrableOn_Ioc.congr_fun
      (fun t ht => (if_pos ht.2).symm) measurableSet_Ioc
  · have h := integrableOn_Ioi_rpow_of_lt (show -(3 / 2 : ℝ) < -1 by norm_num) zero_lt_one
    have hc : IntegrableOn (fun t : ℝ => cubeConst * t ^ (-(3 / 2 : ℝ))) (Ioi 1) := h.const_mul _
    exact hc.congr_fun (fun t ht => (if_neg (not_le.mpr ht)).symm)
      measurableSet_Ioi

theorem cubeHeat_bound {L : ℕ} (hL : 0 < L) {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    ‖exp (-x * t) * cubeHeat L t‖ ≤ cubeBound t := by
  have hp := cubeHeat_pos hL ht.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le hp)]
  apply le_trans (mul_le_of_le_one_left hp
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) ht.le)))
  unfold cubeBound
  split
  · exact cubeHeat_small hL ht.le
  · exact cubeHeat_tail hL ht

def cubeGreen (L : ℕ) (x : ℝ) := ∫ t in Ioi 0, exp (-x * t) * cubeHeat L t

theorem cubeGreen_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun L => cubeGreen L x) atTop (𝓝 (green 3 x)) := by
  unfold cubeGreen green
  refine tendsto_integral_filter_of_dominated_convergence cubeBound ?_ ?_ cubeBound_int ?_
  · filter_upwards with n
    have hc : Continuous (fun t => exp (-x * t) * cubeHeat n t) := by
      unfold cubeHeat line kernel
      fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact cubeHeat_bound hn ht hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh : Tendsto (fun L : ℕ => 1 / (L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hg := (((line_limit (le_of_lt ht)).pow 3).sub (hh.pow 3)).const_mul (exp (-x * t))
    simpa [cubeHeat] using hg

abbrev Side (n : ℕ) := n + 2
abbrev Index (n : ℕ) := Fin (Side n) × Fin (Side n) × Fin (Side n)
def sites (n : ℕ) := (Side n : ℝ) ^ 3
def dc (n : ℕ) : Index n := (0, 0, 0)
def firstMode (n : ℕ) : Index n := (1, 0, 0)
abbrev Bulk (n : ℕ) := {v : Index n // v ≠ dc n ∧ v ≠ firstMode n}

def level (n : ℕ) (v : Index n) :=
  freq (Side n) v.1 + freq (Side n) v.2.1 + freq (Side n) v.2.2

def firstLevel (n : ℕ) := freq (Side n) 1

theorem side_pos (n : ℕ) : 0 < Side n := by unfold Side; omega

theorem sites_pos (n : ℕ) : 0 < sites n := by
  unfold sites
  have := side_pos n
  positivity

theorem first_ne (n : ℕ) : firstMode n ≠ dc n := by
  simp [firstMode, dc, Side]

theorem partition_modes (n : ℕ) (f : Index n → ℝ) :
    (∑ v, f v) = (∑ v : Bulk n, f v.val) + f (firstMode n) + f (dc n) := by
  classical
  have hh (v : Index n) :
      v ∈ (Finset.univ.erase (dc n)).erase (firstMode n) ↔ v ≠ dc n ∧ v ≠ firstMode n := by
    simp [and_comm]
  rw [← Finset.sum_subtype _ hh f,
    Finset.sum_erase_add _ _ (by simp [first_ne]), Finset.sum_erase_add _ _ (Finset.mem_univ _)]

theorem level_dc (n : ℕ) : level n (dc n) = 0 := by
  simp [dc, level, freq, tick_zero, band]

theorem level_first (n : ℕ) : level n (firstMode n) = firstLevel n := by
  simp [firstMode, level, firstLevel, freq, tick_zero, band, Side]

theorem firstLevel_lower (n : ℕ) : 4 / (Side n : ℝ)^2 ≤ firstLevel n :=
  freq_floor (side_pos n) zero_lt_one (side_pos n)

theorem firstLevel_pos (n : ℕ) : 0 < firstLevel n := by
  have := side_pos n
  exact lt_of_lt_of_le (by positivity) (firstLevel_lower n)

theorem freq_monotone (n : ℕ) {j : Fin (Side n)} (hj : j ≠ 0) :
    firstLevel n ≤ freq (Side n) j := by
  have hj1 : 1 ≤ j.val := by
    by_contra! hh
    exact hj (Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh)))
  have hx : 0 ≤ tick (Side n) 1 := by unfold tick; positivity
  have hy : tick (Side n) j ≤ π / 2 :=
    (tick_mono (Side n) j.isLt.le).trans_eq (tick_limit (side_pos n))
  have he := tick_mono (Side n) hj1
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans hx) hy he
  have h0 := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hs 2) (by norm_num)

theorem bulk_lower (n : ℕ) (v : Bulk n) : firstLevel n ≤ level n v := by
  have h1 : 0 ≤ freq (Side n) v.val.1 := band_nonneg _
  have h2 : 0 ≤ freq (Side n) v.val.2.1 := band_nonneg _
  have h3 : 0 ≤ freq (Side n) v.val.2.2 := band_nonneg _
  unfold level
  by_cases ha : v.val.1 = 0
  · by_cases hb : v.val.2.1 = 0
    · have hc : v.val.2.2 ≠ 0 := fun hc =>
        v.property.1 (Prod.ext ha (Prod.ext hb hc))
      linarith only [h1, h2, freq_monotone n hc]
    · linarith only [h1, h3, freq_monotone n hb]
  · linarith only [h2, h3, freq_monotone n ha]

theorem line_sum (L : ℕ) (t : ℝ) :
    line L t = (∑ j : Fin L, exp (-t * freq L j)) / (L : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => exp (-t * freq L j))]
  rfl

theorem product_trace (n : ℕ) (t : ℝ) :
    line (Side n) t ^ 3 = (∑ v : Index n, exp (-t * level n v)) / sites n := by
  rw [line_sum, div_pow, sites]
  congr 1
  rw [pow_succ, sq, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, level, mul_add, exp_add, Finset.mul_sum,
    mul_comm, mul_assoc]

theorem trace_bulk (n : ℕ) (t : ℝ) :
    cubeHeat (Side n) t =
      ((∑ v : Bulk n, exp (-t * level n v)) + exp (-t * firstLevel n)) / sites n := by
  rw [cubeHeat, product_trace, partition_modes, level_first, level_dc,
    mul_zero, exp_zero, div_pow, one_pow]
  unfold sites
  ring

def bulkGreen (n : ℕ) (x : ℝ) :=
  (∑ v : Bulk n, (x + level n v)⁻¹) / sites n

theorem cubeGreen_bulk (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    cubeGreen (Side n) x = bulkGreen n x + (x + firstLevel n)⁻¹ / sites n := by
  have hf (w : ℝ) (hp : 0 < w) :
      IntegrableOn (fun t => exp (-(x + w) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos (add_pos_of_nonneg_of_pos hx hp)) 0
  have he (w : ℝ) (hp : 0 < w) :
      (∫ t in Ioi 0, exp (-(x + w) * t)) = (x + w)⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_neg_of_pos (add_pos_of_nonneg_of_pos hx hp))]
    simp only [mul_zero, exp_zero, neg_div_neg_eq, one_div]
  have hb (v : Bulk n) := (firstLevel_pos n).trans_le (bulk_lower n v)
  have h (t : ℝ) :
      exp (-x * t) * cubeHeat (Side n) t =
        ((∑ v : Bulk n, exp (-(x + level n v) * t)) + exp (-(x + firstLevel n) * t)) / sites n := by
    rw [trace_bulk, ← mul_div_assoc, mul_add, Finset.mul_sum]
    simp only [← exp_add, neg_add, add_mul, neg_mul, mul_comm t]
  unfold cubeGreen bulkGreen
  simp_rw [h]
  have hh (v : Bulk n) (_ : v ∈ Finset.univ) := hf _ (hb v)
  rw [integral_div, integral_add (integrable_finset_sum _ hh) (hf _ (firstLevel_pos n)),
    integral_finset_sum _ hh, he _ (firstLevel_pos n), add_div]
  simp_rw [fun v => he _ (hb v)]


theorem side_top : Tendsto Side atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right n 2) tendsto_id

theorem side_real_top : Tendsto (fun n => (Side n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp side_top

theorem sites_top : Tendsto sites atTop atTop :=
  (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp side_real_top

theorem firstLevel_small : Tendsto firstLevel atTop (𝓝 0) := by
  have ht : Tendsto (fun n => tick (Side n) 1) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop side_real_top
  have hz : band 0 = 0 := by simp [band]
  have h := (continuous_band.tendsto 0).comp ht
  rw [hz] at h
  exact h

theorem firstLevel_scale : Tendsto (fun n => firstLevel n * sites n) atTop atTop := by
  apply tendsto_atTop_mono _ (side_real_top.const_mul_atTop (by norm_num : (0:ℝ) < 4))
  intro n
  have h := mul_le_mul_of_nonneg_right (firstLevel_lower n) (sites_pos n).le
  refine le_trans (le_of_eq ?_) h
  have hp : (0:ℝ) < Side n := by exact_mod_cast side_pos n
  unfold sites
  field_simp

theorem bulkGreen_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => bulkGreen n x) atTop (𝓝 (green 3 x)) := by
  have ht : Tendsto (fun n => (x + firstLevel n) * sites n) atTop atTop :=
    tendsto_atTop_mono (fun n => mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hx) (sites_pos n).le) firstLevel_scale
  have h := ((cubeGreen_limit hx).comp side_top).sub ht.inv_tendsto_atTop
  rw [sub_zero] at h
  apply h.congr
  intro n
  rw [Function.comp_apply, cubeGreen_bulk n hx, Pi.inv_apply, mul_inv, ← div_eq_mul_inv, add_sub_cancel_right]

def bulkCost (K : ℝ) (n : ℕ) (v : Bulk n) := K / 2 * level n v
def partner (K : ℝ) (n : ℕ) := K / 2 * firstLevel n

theorem partner_pos {K : ℝ} (hk : 0 < K) (n : ℕ) : 0 < partner K n :=
  mul_pos (half_pos hk) (firstLevel_pos n)

theorem partner_le {K : ℝ} (hk : 0 < K) (n : ℕ) (v : Bulk n) :
    partner K n ≤ bulkCost K n v :=
  mul_le_mul_of_nonneg_left (bulk_lower n v) (half_pos hk).le

theorem bulkCost_pos {K : ℝ} (hk : 0 < K) (n : ℕ) (v : Bulk n) :
    0 < bulkCost K n v :=
  (partner_pos hk n).trans_le (partner_le hk n v)

theorem occupied_cubic (K x : ℝ) (n : ℕ) :
    occupied (bulkCost K n) (K / 2 * x) / sites n = bulkGreen n x / K := by
  rw [occupied, bulkGreen, div_right_comm _ (sites n) K, Finset.sum_div (a := K)]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [bulkCost, show 2 * (K / 2 * level n v + K / 2 * x) = (x + level n v) * K by ring,
    one_div, mul_inv, div_eq_mul_inv]

theorem occupied_cubic_limit (K : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => occupied (bulkCost K n) (K / 2 * x) / sites n)
      atTop (𝓝 (green 3 x / K)) := by
  simpa only [occupied_cubic] using (bulkGreen_limit hx).div_const K

theorem ordered_cubic {K : ℝ} (hk : green 3 0 < K) :
    Tendsto (fun n => condensate (bulkCost K n) (sites n) (partner K n))
      atTop (𝓝 (1 - green 3 0 / K)) := by
  have hp : 0 < K := lt_trans (green_pos (by norm_num : (2:ℝ) < 3) le_rfl) hk
  refine condensate_limit sites_pos (partner_pos hp) (partner_le hp) ?_ ?_
    ((div_lt_one hp).mpr hk)
  · simpa only [partner, mul_assoc] using firstLevel_scale.const_mul_atTop (half_pos hp)
  · simpa only [mul_zero] using occupied_cubic_limit K (x := 0) le_rfl


theorem card_bulk (n : ℕ) : (Fintype.card (Bulk n) : ℝ) + 1 + 1 = sites n := by
  have h := (partition_modes n (fun _ => 1)).symm
  simpa [sites, Fintype.card_prod, pow_succ, mul_assoc] using h

theorem card_bulk_ratio :
    Tendsto (fun n => (Fintype.card (Bulk n) : ℝ) / sites n) atTop (𝓝 1) := by
  have h : Tendsto (fun n => 2 / sites n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop sites_top
  have h' := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h
  rw [sub_zero] at h'
  apply h'.congr
  intro n
  rw [← div_self (sites_pos n).ne', ← sub_div]
  congr 1
  linarith [card_bulk n]

theorem level_upper (n : ℕ) (v : Index n) : level n v ≤ 12 := by
  have h (j : ℕ) : freq (Side n) j ≤ 4 := by
    unfold freq band
    linarith [sin_sq_le_one (tick (Side n) j)]
  unfold level
  linarith [h v.1, h v.2.1, h v.2.2]

theorem cubic_saddle {K : ℝ} (hk : 0 < K) (n : ℕ) :
    ∃ r, saddle (bulkCost K n) (sites n) r :=
  saddle_exists (bulkCost_pos hk n) (sites_pos n)

theorem saddle_bound {K : ℝ} (hk : 0 < K) {n : ℕ} {r : ℝ}
    (hr : saddle (bulkCost K n) (sites n) r) : r ≤ 1 := by
  apply le_of_mul_le_mul_right _ (sites_pos n)
  rw [← hr.2.2.2, occupied, Finset.mul_sum]
  have hh (v : Bulk n) (_ : v ∈ Finset.univ) :
      r * (1 / (2 * (bulkCost K n v + r))) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (mul_pos zero_lt_two (hr.2.1 v))]
    linarith [bulkCost_pos hk n v, hr.1]
  have hb := Finset.sum_le_sum hh
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hb
  linarith only [hb, card_bulk n]

theorem saddle_gap {d K : ℝ} (hd : 2 < d) (hk : 0 < K) :
    0 ≤ gap d K ∧ green d (gap d K) ≤ K ∧
      (0 < gap d K → green d (gap d K) = K) := by
  rcases lt_or_ge K (green d 0) with h | h
  · obtain ⟨hp, he⟩ := gap_spec hd hk h
    exact ⟨hp.le, he.le, fun _ => he⟩
  · rw [gap_zero hd h]
    exact ⟨le_rfl, h, fun hz => (lt_irrefl _ hz).elim⟩

theorem occupied_anti {ι : Type} [Fintype ι] {q : ι → ℝ} {s r : ℝ}
    (hs : regular q s) (h : s ≤ r) : occupied q r ≤ occupied q s := by
  apply Finset.sum_le_sum
  intro i _
  exact one_div_le_one_div_of_le (mul_pos zero_lt_two (hs i))
    (mul_le_mul_of_nonneg_left (add_le_add_right h _) zero_le_two)

def multiplier (K : ℝ) := K / 2 * gap 3 K

theorem multiplier_nonneg {K : ℝ} (hk : 0 < K) : 0 ≤ multiplier K :=
  mul_nonneg (half_pos hk).le (saddle_gap (by norm_num : (2:ℝ) < 3) hk).1

theorem multiplier_reg {K : ℝ} (hk : 0 < K) (n : ℕ) :
    regular (bulkCost K n) (multiplier K) :=
  fun i => add_pos_of_pos_of_nonneg (bulkCost_pos hk n i) (multiplier_nonneg hk)

theorem multiplier_limit {K : ℝ} (hk : 0 < K) {r : ℕ → ℝ}
    (hr : ∀ n, saddle (bulkCost K n) (sites n) (r n)) :
    Tendsto r atTop (𝓝 (multiplier K)) := by
  have hd : (2:ℝ) < 3 := by norm_num
  have hg := saddle_gap hd hk
  have hp := half_pos hk
  apply tendsto_order.mpr
  constructor
  · intro y hy
    by_cases hh : y < 0
    · exact Eventually.of_forall (fun n => hh.trans_le (hr n).1)
    have h0 : 0 ≤ y / (K/2) := div_nonneg (le_of_not_gt hh) hp.le
    have hl : y / (K/2) < gap 3 K := (div_lt_iff₀ hp).mpr (by rwa [mul_comm])
    have h1 := green_strict hd h0 hg.1 hl
    rw [hg.2.2 (h0.trans_lt hl)] at h1
    have h2 := (occupied_cubic_limit K h0).eventually
      (lt_mem_nhds ((one_lt_div hk).mpr h1))
    filter_upwards [h2] with n hn
    rw [mul_div_cancel₀ _ hp.ne', lt_div_iff₀ (sites_pos n), one_mul] at hn
    exact lt_of_not_ge (fun he => hn.not_ge
      ((occupied_anti (hr n).2.1 he).trans (hr n).2.2.1))
  · intro y hy
    have hy' := (multiplier_nonneg hk).trans_lt hy
    have h0 := (div_pos hy' hp).le
    have hl : gap 3 K < y / (K/2) := (lt_div_iff₀ hp).mpr (by rwa [mul_comm])
    have h1 := (green_strict hd hg.1 h0 hl).trans_le hg.2.1
    have h2 := (occupied_cubic_limit K h0).eventually
      (gt_mem_nhds ((div_lt_one hk).mpr h1))
    filter_upwards [h2] with n hn
    rw [mul_div_cancel₀ _ hp.ne', div_lt_iff₀ (sites_pos n), one_mul] at hn
    by_contra! he
    have hs : regular (bulkCost K n) y :=
      fun v => add_pos (bulkCost_pos hk n v) hy'
    have heq := mul_left_cancel₀ (hy'.trans_le he).ne' (hr n).2.2.2
    exact hn.not_ge (heq ▸ occupied_anti hs he)

theorem cubic_pressure_saddle {K : ℝ} (hk : 0 < K) {r : ℕ → ℝ}
    (hr : ∀ n, saddle (bulkCost K n) (sites n) (r n)) :
    Tendsto (fun n => log (sphereZ (bulkCost K n) (sites n) (partner K n)) / sites n -
      cost (bulkCost K n) (sites n) (r n) / sites n) atTop (𝓝 0) := by
  have ha : Tendsto (partner K) atTop (𝓝 0) := by
    simpa only [mul_zero, partner] using firstLevel_small.const_mul (K / 2)
  refine pressure_limit sites_top ha (show 0 < 6 * K + 1 by positivity)
    (fun n v => (bulkCost_pos hk n v).le) hr ?_ ?_ (fun n => (partner_pos hk n).le)
  · intro n
    linarith [saddle_bound hk (hr n)]
  · intro n v
    unfold bulkCost
    linarith [saddle_bound hk (hr n), mul_le_mul_of_nonneg_left
      (level_upper n v) (half_pos hk).le]

theorem cubic_pressure_gap {K : ℝ} (hk : 0 < K) :
    Tendsto (fun n => log (sphereZ (bulkCost K n) (sites n) (partner K n)) / sites n -
      cost (bulkCost K n) (sites n) (multiplier K) / sites n) atTop (𝓝 0) := by
  choose r hr using cubic_saddle hk
  have ht := multiplier_limit hk hr
  have ho := occupied_cubic_limit K (saddle_gap (by norm_num : (2:ℝ) < 3) hk).1
  have h0 := (ht.sub (tendsto_const_nhds (x := multiplier K))).mul
    (ho.sub (tendsto_const_nhds (x := 1)))
  rw [sub_self, zero_mul] at h0
  have hc : Tendsto (fun n => cost (bulkCost K n) (sites n) (multiplier K) / sites n -
      cost (bulkCost K n) (sites n) (r n) / sites n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 ?_ ?_
    · intro n
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right
        (saddle_minimizes (hr n) (multiplier_reg hk n) (multiplier_nonneg hk)) (sites_pos n).le)
    · intro n
      have hh := log_factor_tangent (hr n).2.1 (multiplier_reg hk n)
      change _ ≤ _ * (occupied (bulkCost K n) (multiplier K) / sites n - 1)
      unfold cost
      have := sites_pos n
      field_simp
      linarith only [hh]
  have he := (cubic_pressure_saddle hk hr).sub hc
  simpa only [sub_sub_sub_cancel_right, sub_zero] using he


def logSlope (y t : ℝ) := (y - 1) / (1 + t * (y - 1))

theorem denominator_pos {y t : ℝ} (hy : 0 < y) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < 1 + t * (y - 1) := by
  rcases lt_or_eq_of_le ht.2 with h | h
  · nlinarith [mul_nonneg ht.1 hy.le]
  · rw [h]
    linarith

theorem slope_continuous {y : ℝ} (hy : 0 < y) :
    ContinuousOn (logSlope y) (Icc 0 1) := by
  unfold logSlope
  exact continuousOn_const.div (by fun_prop) (fun t ht => (denominator_pos hy ht).ne')

theorem slope_integral {y : ℝ} (hy : 0 < y) :
    (∫ t in Ioc 0 1, logSlope y t) = log y := by
  have hc := slope_continuous hy
  have hh : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun z => log (1 + z * (y-1)))
      (logSlope y t) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simpa only [logSlope, one_mul, id_eq] using
      (((hasDerivAt_id t).mul_const (y-1)).const_add 1).log (denominator_pos hy ht).ne'
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hh
      (hc.intervalIntegrable_of_Icc zero_le_one)]
  simp

theorem slope_bound {y t : ℝ} (hy : 0 < y) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖logSlope y t‖ ≤ y + y⁻¹ := by
  have hp := denominator_pos hy ht
  rw [Real.norm_eq_abs, logSlope, abs_div, abs_of_pos hp]
  rcases le_total 1 y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (div_le_self (sub_nonneg.mpr h) (le_add_of_nonneg_right
      (mul_nonneg ht.1 (sub_nonneg.mpr h)))).trans (by linarith [inv_pos.mpr hy])
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have he : y ≤ 1 + t * (y - 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
    apply le_trans (div_le_div_of_nonneg_right (by linarith : -(y-1) ≤ 1) hp.le)
    apply le_trans (one_div_le_one_div_of_le hy he)
    rw [one_div]
    exact le_add_of_nonneg_left hy.le

def slopeAverage (n : ℕ) (x t : ℝ) :=
  (∑ v : Bulk n, logSlope (x + level n v) t) / sites n

def logDensity (d x : ℝ) :=
  ∫ t in Ioc (0:ℝ) 1, (1 - green d (x + (1-t)/t) / t) / t

theorem slope_average_limit {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => slopeAverage n x t) atTop
      (𝓝 ((1 - green 3 (x + (1-t)/t) / t) / t)) := by
  have hp := ht.1
  have hu := div_nonneg (sub_nonneg.mpr ht.2) hp.le
  have hs := bulkGreen_limit (add_nonneg hx hu)
  refine ((card_bulk_ratio.sub (hs.div_const t)).div_const t).congr ?_
  intro n
  have he (v : Bulk n) :
      logSlope (x + level n v) t =
        (1 - (x + (1-t)/t + level n v)⁻¹ / t) / t := by
    have hl := (firstLevel_pos n).trans_le (bulk_lower n v)
    have hy := add_pos_of_nonneg_of_pos hx hl
    have h1 := denominator_pos hy (show t ∈ Icc (0:ℝ) 1 from ⟨hp.le, ht.2⟩)
    have h2 : (x + (1-t)/t + level n v)⁻¹ / t =
        (1 + t * (x + level n v - 1))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv]
      congr 1
      field_simp
      ring
    rw [h2, logSlope, eq_div_iff hp.ne', div_mul_eq_mul_div, div_eq_iff h1.ne',
      sub_mul 1, inv_mul_cancel₀ h1.ne']
    ring
  unfold slopeAverage bulkGreen
  simp_rw [he]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

theorem slope_average_bound (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖slopeAverage n x t‖ ≤ x + 12 + bulkGreen n x := by
  have hl (v : Bulk n) := (firstLevel_pos n).trans_le (bulk_lower n v)
  have hh (v : Bulk n) (_ : v ∈ Finset.univ) :
      ‖logSlope (x + level n v) t‖ ≤ x + 12 + (x + level n v)⁻¹ :=
    (slope_bound (add_pos_of_nonneg_of_pos hx (hl v)) ⟨ht.1.le, ht.2⟩).trans
      (add_le_add_left (add_le_add_right (level_upper n v) _) _)
  have he := (norm_sum_le _ _).trans (Finset.sum_le_sum hh)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  rw [slopeAverage, norm_div, Real.norm_of_nonneg (sites_pos n).le, bulkGreen]
  refine (div_le_div_of_nonneg_right he (sites_pos n).le).trans ?_
  rw [add_div]
  gcongr
  rw [div_le_iff₀ (sites_pos n)]
  rw [mul_comm (x+12)]
  exact mul_le_mul_of_nonneg_right (by linarith [card_bulk n]) (by positivity)

theorem log_density_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => (∑ v : Bulk n, log (x + level n v)) / sites n)
      atTop (𝓝 (logDensity 3 x)) := by
  have hs (n : ℕ) (v : Bulk n) :=
    add_pos_of_nonneg_of_pos hx ((firstLevel_pos n).trans_le (bulk_lower n v))
  have hi (n : ℕ) (v : Bulk n) (_ : v ∈ Finset.univ) :
      IntegrableOn (logSlope (x + level n v)) (Ioc 0 1) :=
    (slope_continuous (hs n v)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (n : ℕ) : (∑ v : Bulk n, log (x + level n v)) / sites n =
      ∫ t in Ioc 0 1, slopeAverage n x t := by
    unfold slopeAverage
    rw [integral_div, integral_finset_sum _ (hi n)]
    simp_rw [fun v => slope_integral (hs n v)]
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => x + 12 + (green 3 x + 1)) ?_ ?_ ?_ ?_
  · filter_upwards with n
    exact ((integrable_finset_sum _ (hi n)).div_const (sites n)).aestronglyMeasurable
  · filter_upwards [(bulkGreen_limit hx).eventually (gt_mem_nhds
      (show green 3 x < green 3 x + 1 by linarith))] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (slope_average_bound n hx ht).trans (add_le_add_right hn.le _)
  · exact continuous_const.integrableOn_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact slope_average_limit hx ht

def pressure (d K : ℝ) :=
  (log π - log (K / 2) - logDensity d (gap d K)) / 2 + K / 2 * gap d K

theorem cost_gap (n : ℕ) {K : ℝ} (hk : 0 < K) :
    cost (bulkCost K n) (sites n) (multiplier K) / sites n =
    ((Fintype.card (Bulk n) : ℝ) / sites n * (log π - log (K/2)) -
      (∑ v : Bulk n, log (gap 3 K + level n v)) / sites n) / 2 + multiplier K := by
  have hg := (saddle_gap (by norm_num : (2:ℝ) < 3) hk).1
  have he (v : Bulk n) :
      log π - log (bulkCost K n v + multiplier K) =
        log π - log (K/2) - log (gap 3 K + level n v) := by
    rw [bulkCost, multiplier, ← mul_add, add_comm (level n v), Real.log_mul (half_pos hk).ne'
      (add_pos_of_nonneg_of_pos hg ((firstLevel_pos n).trans_le (bulk_lower n v))).ne']
    ring
  rw [cost, log_factor (multiplier_reg hk n), ← Finset.sum_div]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
    mul_div_cancel_right₀ _ (sites_pos n).ne']
  ring

theorem thermodynamic_pressure {K : ℝ} (hk : 0 < K) :
    Tendsto (fun n => log (sphereZ (bulkCost K n) (sites n) (partner K n)) / sites n)
      atTop (𝓝 (pressure 3 K)) := by
  have ht := log_density_limit (saddle_gap (by norm_num : (2:ℝ) < 3) hk).1
  have hh := ((((card_bulk_ratio.mul_const (log π - log (K/2))).sub ht).div_const 2).add_const
    (multiplier K))
  have he := (cubic_pressure_gap hk).add hh
  simp only [fun n => cost_gap n hk, sub_add_cancel, zero_add, one_mul] at he
  exact he


section Covariance

variable {ι : Type} [Fintype ι]

def hardTrace (q w : ι → ℝ) (N a : ℝ) :=
  (∫ x in cap N, energy w x * density q N a x) / sphereZ q N a

def comparisonTrace (q w : ι → ℝ) (s : ℝ) :=
  ∑ i, w i / (2 * (q i + s))

omit [Fintype ι] in
def perturb (q w : ι → ℝ) (u : ℝ) := q - u • w

omit [Fintype ι] in
theorem perturb_apply (q w : ι → ℝ) (u : ℝ) (i : ι) :
    perturb q w u i = q i - u * w i := rfl

theorem trace_integrable {q w : ι → ℝ} {N a r : ℝ}
    (hr : saddle q N r) (ha : 0 ≤ a) (hw : ∀ i, |w i| ≤ 1) :
    IntegrableOn (fun x => energy w x * density q N a x) (cap N) := by
  have hc : Continuous (energy w) := by unfold energy; fun_prop
  have hi := density_int hr ha
  refine (hi.const_mul N).mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (cap_measurable N)] with x hx
  have hp : 0 < density q N a x := mul_pos (exp_pos _) (axis_pos _)
  rw [norm_mul, Real.norm_of_nonneg hp.le]
  apply mul_le_mul_of_nonneg_right _ hp.le
  apply le_trans (norm_sum_le _ _) (le_trans _ hx)
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) (hw i)

theorem tilted_linear {q w : ι → ℝ} {N a u s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (b : ℝ) {x : ι → ℝ} (hx : x ∈ cap N) :
    u * (energy w x * density q N a x) + (1 - u * b) * density q N a x ≤
      exp (s * N - u * b) * tilt (perturb q w u) s x := by
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (u * (energy w x - b)))
    (show 0 ≤ density q N a x from (mul_pos (exp_pos _) (axis_pos _)).le)
  refine le_trans (le_of_eq (by ring)) (hh.trans ?_)
  refine (mul_le_mul_of_nonneg_left (density_bounds q ha hx).2 (exp_pos _).le).trans ?_
  have he : energy (perturb q w u) x = energy q x - u * energy w x := by
    simp only [energy, perturb_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  unfold tilt
  rw [← exp_add, ← exp_add, exp_le_exp, he]
  linarith only [mul_le_mul_of_nonneg_left (show radiusSq x ≤ N from hx) hs]

theorem hard_linear {q w : ι → ℝ} {N a u s r : ℝ} (hr : saddle q N r) (ha : 0 ≤ a)
    (hw : ∀ i, |w i| ≤ 1) (hz : 0 < sphereZ q N a) (hs : 0 ≤ s)
    (hp : regular (perturb q w u) s) :
    u * hardTrace q w N a ≤ cost (perturb q w u) N s - log (sphereZ q N a) := by
  let b := hardTrace q w N a
  let c := exp (s * N - u * b)
  have ht := tilt_integrable hp
  have h := setIntegral_mono_on (μ := volume)
    (((trace_integrable hr ha hw).const_mul u).add ((density_int hr ha).const_mul (1-u*b)))
    ((ht.const_mul c).integrableOn) (cap_measurable N)
    (fun _ hx => tilted_linear ha hs b hx)
  simp only [Pi.add_apply] at h
  rw [integral_add ((trace_integrable hr ha hw).const_mul u)
    ((density_int hr ha).const_mul (1-u*b)), integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  have he : (∫ x in cap N, energy w x * density q N a x) = b * sphereZ q N a :=
    (div_mul_cancel₀ _ hz.ne').symm
  rw [he] at h
  change u * (b * sphereZ q N a) + (1-u*b) * sphereZ q N a ≤ _ at h
  have h1 : sphereZ q N a ≤ c * factor (perturb q w u) s := by
    rw [← tilt_integral]
    refine le_trans (le_of_eq (by ring)) (h.trans ?_)
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral ht
      (Eventually.of_forall (fun _ => (exp_pos _).le))) (exp_pos _).le
  have h2 := Real.log_le_log hz h1
  unfold c at h2
  rw [Real.log_mul (exp_pos _).ne' (factor_pos hp).ne', Real.log_exp] at h2
  unfold cost
  change u * b ≤ _
  linarith

theorem log_compare {b s w u : ℝ} (hb : s ≤ b) (hs : 0 < s)
    (hw : |w| ≤ 1) (hu : |u| ≤ s / 2) :
    (log b - log (b - u*w)) / 2 ≤ u * (w / (2*b)) + u^2 / s^2 := by
  have h0 := hs.trans_le hb
  have h1 : |u*w| ≤ s / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans hu
  have h2 : s / 2 ≤ b - u*w := by linarith [le_abs_self (u*w)]
  have h3 := (half_pos hs).trans_le h2
  have h4 := Real.log_le_sub_one_of_pos (div_pos h0 h3)
  rw [Real.log_div h0.ne' h3.ne'] at h4
  have h5 : b / (b-u*w) - 1 =
      2 * (u * (w / (2*b))) + (u*w)^2 / (b * (b-u*w)) := by
    field_simp
    ring
  rw [h5] at h4
  have h6 : (u*w)^2 / (b * (b-u*w)) ≤ 2 * (u^2 / s^2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos h0 h3) (by positivity)]
    have hh : (u*w)^2 ≤ u^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one w).mpr hw)
    have he := mul_le_mul hb h2 (half_pos hs).le h0.le
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg s),
      mul_le_mul_of_nonneg_left he (sq_nonneg u)]
  linarith only [h4, h6]

theorem trace_upper {q w : ι → ℝ} {N a u s r : ℝ} (hr : saddle q N r) (ha : 0 ≤ a)
    (hw : ∀ i, |w i| ≤ 1) (hz : 0 < sphereZ q N a) (hs : 0 < s)
    (hu : |u| ≤ s / 2) (hq : ∀ i, 0 ≤ q i) (hn : (Fintype.card ι : ℝ) ≤ N) :
    u * (hardTrace q w N a - comparisonTrace q w s) ≤
      cost q N s - log (sphereZ q N a) + N * (u^2 / s^2) := by
  have h1 : regular q s := fun i => add_pos_of_nonneg_of_pos (hq i) hs
  have h2 : regular (perturb q w u) s := by
    intro i
    have he : |u*w i| ≤ s / 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hw i)).trans hu
    rw [perturb_apply]
    linarith [le_abs_self (u*w i), hq i]
  have he := hard_linear hr ha hw hz hs.le h2
  have hc : log (factor (perturb q w u) s) - log (factor q s) ≤
      u * comparisonTrace q w s + (Fintype.card ι : ℝ) * (u^2 / s^2) := by
    rw [log_factor h2, log_factor h1, ← Finset.sum_sub_distrib, comparisonTrace,
      Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro i _
    rw [perturb_apply, sub_add_eq_add_sub]
    linarith only [log_compare (le_add_of_nonneg_left (hq i)) hs (hw i) hu]
  unfold cost at *
  linarith only [he, hc, mul_le_mul_of_nonneg_right hn
    (div_nonneg (sq_nonneg u) (sq_nonneg s))]

end Covariance


theorem hard_pos {ι : Type} [Fintype ι] {q : ι → ℝ} {N r a : ℝ} (hr : saddle q N r)
    (hn : 0 < N) (ha : 0 ≤ a) : 0 < sphereZ q N a := by
  have hp (x : ι → ℝ) : 0 < density q N a x := mul_pos (exp_pos _) (axis_pos _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => (hp x).le)
    (density_int hr ha)).mpr
  have ho : IsOpen {x : ι → ℝ | radiusSq x < N} := by
    apply isOpen_lt _ continuous_const
    unfold radiusSq
    fun_prop
  have hx : (0 : ι → ℝ) ∈ {x | radiusSq x < N} := by simp [radiusSq, hn]
  exact lt_of_lt_of_le (ho.measure_pos volume ⟨0, hx⟩)
    (measure_mono (fun x hx' => ⟨(hp x).ne', show radiusSq x ≤ N from (show radiusSq x < N from hx').le⟩))

theorem trace_error {ι : Type} [Fintype ι] {q w : ι → ℝ} {N a u s r : ℝ}
    (hr : saddle q N r) (ha : 0 ≤ a) (hw : ∀ i, |w i| ≤ 1) (hn : 0 < N)
    (hs : 0 < s) (hu : 0 < u) (hv : u ≤ s / 2) (hq : ∀ i, 0 ≤ q i)
    (hc : (Fintype.card ι : ℝ) ≤ N) :
    u * |(hardTrace q w N a - comparisonTrace q w s) / N| ≤
      cost q N s / N - log (sphereZ q N a) / N + u^2 / s^2 := by
  have hz := hard_pos hr hn ha
  have hf := trace_upper hr ha hw hz hs (show |u| ≤ s / 2 by rwa [abs_of_pos hu]) hq hc
  have hl := trace_upper hr ha hw hz hs
    (show |-u| ≤ s / 2 by rwa [abs_neg, abs_of_pos hu]) hq hc
  rw [neg_sq, neg_mul] at hl
  rw [abs_div, abs_of_pos hn, ← mul_div_assoc, ← abs_of_pos hu, ← abs_mul, abs_of_pos hu,
    ← sub_div, ← div_mul_cancel₀ (u^2 / s^2) hn.ne', div_mul_eq_mul_div, ← add_div,
    div_le_div_iff_of_pos_right hn, abs_le]
  constructor <;> linarith only [hf, hl]

theorem cubic_trace_limit {K : ℝ} (hk : 0 < K) (hc : K < green 3 0)
    {w : ∀ n, Bulk n → ℝ} (hw : ∀ n i, |w n i| ≤ 1) :
    Tendsto (fun n => (hardTrace (bulkCost K n) (w n) (sites n) (partner K n) -
      comparisonTrace (bulkCost K n) (w n) (multiplier K)) / sites n) atTop (𝓝 0) := by
  have hs : 0 < multiplier K :=
    mul_pos (half_pos hk) (gap_spec (by norm_num) hk hc).1
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let u := min (multiplier K / 2) (ε * multiplier K ^ 2 / 4)
  have hu : 0 < u := by unfold u; positivity
  have h1 : u^2 / multiplier K^2 ≤ u*ε / 4 := by
    rw [div_le_iff₀ (by positivity : 0 < multiplier K ^ 2)]
    have hv : u ≤ ε * multiplier K ^ 2 / 4 := min_le_right _ _
    linarith only [mul_le_mul_of_nonneg_left hv hu.le]
  have ht := (cubic_pressure_gap hk).eventually
    (lt_mem_nhds (show -(u*ε/2) < 0 by exact neg_neg_of_pos (by positivity)))
  filter_upwards [ht] with n hn
  obtain ⟨r, hr⟩ := cubic_saddle hk n
  have h := trace_error hr (partner_pos hk n).le (hw n) (sites_pos n)
    hs hu (min_le_left _ _) (fun i => (bulkCost_pos hk n i).le) (by linarith [card_bulk n])
  rw [Real.dist_eq, sub_zero]
  apply lt_of_mul_lt_mul_left _ hu.le
  change -(u*ε/2) < _ - _ at hn
  linarith only [hn, h, h1, mul_pos hu he]

def latticeResponse (K : ℝ) (n : ℕ) (v : Bulk n) :=
  (K * (gap 3 K + level n v))⁻¹

theorem cubic_response {K : ℝ} (hk : 0 < K) (hc : K < green 3 0)
    {w : ∀ n, Bulk n → ℝ} (hw : ∀ n i, |w n i| ≤ 1) :
    Tendsto (fun n => (hardTrace (bulkCost K n) (w n) (sites n) (partner K n) -
      ∑ v : Bulk n, w n v * latticeResponse K n v) / sites n) atTop (𝓝 0) := by
  refine (cubic_trace_limit hk hc hw).congr ?_
  intro n
  have he : comparisonTrace (bulkCost K n) (w n) (multiplier K) =
      ∑ v : Bulk n, w n v * latticeResponse K n v := by
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [latticeResponse, ← div_eq_mul_inv, bulkCost, multiplier]
    congr 1
    ring
  rw [he]


abbrev Row (n : ℕ) := Fin (Side n)

def wave (a : ℝ) (i : ℕ) := cos ((2 * (i:ℝ) + 1) * a)
def angle (n : ℕ) (j : Row n) := tick (Side n) j

theorem angle_range (n : ℕ) (j : Row n) : angle n j ∈ Ico (0:ℝ) (π/2) := by
  have hp : (0:ℝ) < Side n := by exact_mod_cast side_pos n
  have hj : (j.val : ℝ) < Side n := by exact_mod_cast j.isLt
  unfold angle tick
  exact ⟨by positivity, (div_lt_iff₀ hp).mpr (by
    rw [mul_comm (π/2)]
    exact mul_lt_mul_of_pos_right hj pi_div_two_pos)⟩

theorem angle_order (n : ℕ) : StrictMono (angle n) := by
  intro i j hij
  have hp : (0:ℝ) < Side n := by exact_mod_cast side_pos n
  have he : (i.val : ℝ) < j.val := by exact_mod_cast hij
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right he pi_div_two_pos) hp

theorem angle_turn (n : ℕ) (j : Row n) : 2 * (Side n : ℝ) * angle n j = j.val * π := by
  have hp : (0:ℝ) < Side n := by exact_mod_cast side_pos n
  unfold angle tick
  field_simp

theorem wave_zero {a : ℝ} {L : ℕ} (hs : sin a ≠ 0) (he : sin (2 * (L:ℝ) * a) = 0) :
    (∑ i : Fin L, wave a i) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (wave a)]
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs)
  rw [mul_zero, Finset.mul_sum]
  have hd (i : ℕ) : 2 * sin a * wave a i =
      sin (2 * ((i+1 : ℕ) : ℝ) * a) - sin (2 * (i:ℝ) * a) := by
    rw [Nat.cast_add, Nat.cast_one, wave,
      show 2 * ((i:ℝ)+1) * a = (2*i+1)*a + a by ring,
      show 2 * (i:ℝ) * a = (2*i+1)*a - a by ring, sin_add, sin_sub]
    ring
  simp_rw [hd]
  rw [Finset.sum_range_sub (fun i : ℕ => sin (2 * (i:ℝ)*a))]
  simp [he]

theorem wave_product (L : ℕ) (a b : ℝ) :
    2 * (∑ i : Fin L, wave a i * wave b i) =
    (∑ i : Fin L, wave (a+b) i) + ∑ i : Fin L, wave (a-b) i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [wave, mul_add, mul_sub, cos_add, cos_sub]
  ring

theorem wave_orthogonal {n : ℕ} {j k : Row n} (h : j < k) :
    (∑ i : Row n, wave (angle n j) i * wave (angle n k) i) = 0 := by
  have hj := angle_range n j
  have hk := angle_range n k
  have hab := angle_order n h
  have hp : 0 < angle n j + angle n k := by linarith [hj.1]
  have hl : angle n j + angle n k < π := by linarith [hj.2,hk.2]
  have h1 : sin (2 * (Side n : ℝ) * (angle n j + angle n k)) = 0 := by
    rw [mul_add, angle_turn, angle_turn, sin_add, sin_nat_mul_pi, sin_nat_mul_pi]
    ring
  have h2 : sin (2 * (Side n : ℝ) * (angle n j - angle n k)) = 0 := by
    rw [mul_sub, angle_turn, angle_turn, sin_sub, sin_nat_mul_pi, sin_nat_mul_pi]
    ring
  have h3 : sin (angle n j - angle n k) ≠ 0 := by
    rw [← neg_sub, sin_neg]
    exact neg_ne_zero.mpr (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab)
      (by linarith [hk.2, hj.1])).ne'
  have h4 := wave_product (Side n) (angle n j) (angle n k)
  rw [wave_zero (sin_pos_of_pos_of_lt_pi hp hl).ne' h1, wave_zero h3 h2] at h4
  exact (mul_eq_zero.mp (h4.trans (add_zero 0))).resolve_left two_ne_zero

def waveScale (n : ℕ) (j : Row n) :=
  √(∑ i : Row n, wave (angle n j) i ^ 2)

def normal (n : ℕ) (j i : Row n) :=
  wave (angle n j) i / waveScale n j

theorem wave_sum_pos (n : ℕ) (j : Row n) :
    0 < ∑ i : Row n, wave (angle n j) i ^ 2 := by
  apply Finset.sum_pos' (fun i _ => sq_nonneg _)
  refine ⟨0, Finset.mem_univ _, ?_⟩
  have h := angle_range n j
  simp only [wave, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, one_mul]
  exact sq_pos_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos],h.2⟩)

theorem normal_orthogonal (n : ℕ) (j k : Row n) :
    (∑ i : Row n, normal n j i * normal n k i) = if j = k then 1 else 0 := by
  simp only [normal, div_mul_div_comm]
  rw [← Finset.sum_div]
  split
  next h =>
    subst k
    simp_rw [← sq, waveScale, sq_sqrt (wave_sum_pos n j).le]
    exact div_self (wave_sum_pos n j).ne'
  next h =>
    rcases lt_or_gt_of_ne h with h | h
    · rw [wave_orthogonal h, zero_div]
    · simp_rw [mul_comm (wave (angle n j) _)]
      rw [wave_orthogonal h, zero_div]

def mode (n : ℕ) (v p : Index n) :=
  normal n v.1 p.1 * normal n v.2.1 p.2.1 * normal n v.2.2 p.2.2

theorem mode_orthogonal (n : ℕ) (v w : Index n) :
    (∑ p, mode n v p * mode n w p) = if v = w then 1 else 0 := by
  have prod (f g h : Row n → ℝ) :
      (∑ p : Index n, f p.1 * g p.2.1 * h p.2.2) =
        (∑ i, f i) * (∑ i, g i) * (∑ i, h i) := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  have he (p : Index n) : mode n v p * mode n w p =
      normal n v.1 p.1 * normal n w.1 p.1 *
      (normal n v.2.1 p.2.1 * normal n w.2.1 p.2.1) *
      (normal n v.2.2 p.2.2 * normal n w.2.2 p.2.2) := by
    unfold mode
    ring
  simp_rw [he]
  rw [prod (fun i => normal n v.1 i * normal n w.1 i)
    (fun i => normal n v.2.1 i * normal n w.2.1 i)
    (fun i => normal n v.2.2 i * normal n w.2.2 i)]
  simp only [normal_orthogonal, Prod.ext_iff]
  split_ifs <;> simp_all


def leftIndex (n : ℕ) (i : Row n) : Row n := ⟨i.val - 1, by omega⟩
def rightIndex (n : ℕ) (i : Row n) : Row n :=
  if h : i.val + 1 < Side n then ⟨i.val + 1, h⟩ else i

def phase (n : ℕ) (j i : Row n) := (2 * (i.val : ℝ) + 1) * angle n j

theorem left_wave (n : ℕ) (i j : Row n) :
    wave (angle n j) (leftIndex n i) = cos (phase n j i - 2 * angle n j) := by
  change cos ((2 * ((i.val - 1 : ℕ) : ℝ) + 1) * angle n j) = _
  unfold phase
  by_cases hi : i.val = 0
  · simp [hi, show angle n j - 2 * angle n j = -angle n j by ring]
  · rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]
    congr 1
    ring

theorem right_wave (n : ℕ) (i j : Row n) :
    wave (angle n j) (rightIndex n i) = cos (phase n j i + 2 * angle n j) := by
  unfold rightIndex wave phase
  split
  next h =>
    simp only [Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  next h =>
    have hi : (i.val : ℝ) + 1 = Side n := by
      exact_mod_cast (by omega : i.val + 1 = Side n)
    have hh : (2 * (i.val : ℝ) + 1) * angle n j =
        j.val * π - angle n j := by
      rw [← angle_turn n j]
      linarith only [congrArg (· * angle n j) hi]
    rw [hh, show j.val * π - angle n j + 2 * angle n j = j.val * π + angle n j by ring,
      cos_sub, cos_add, sin_nat_mul_pi]
    ring

def rowLaplacian (n : ℕ) (x : Row n → ℝ) (i : Row n) :=
  2 * x i - x (leftIndex n i) - x (rightIndex n i)

theorem normal_mode (n : ℕ) (j i : Row n) :
    rowLaplacian n (normal n j) i = freq (Side n) j * normal n j i := by
  unfold rowLaplacian normal freq
  rw [band_fourier, left_wave, right_wave, cos_sub, cos_add]
  change 2 * (cos (phase n j i) / waveScale n j) - _ - _ =
    (2 - 2 * cos (2 * angle n j)) * (cos (phase n j i) / waveScale n j)
  ring

def laplacian (n : ℕ) (x : Index n → ℝ) (p : Index n) :=
  rowLaplacian n (fun i => x (i, p.2)) p.1 +
  rowLaplacian n (fun i => x (p.1, i, p.2.2)) p.2.1 +
  rowLaplacian n (fun i => x (p.1, p.2.1, i)) p.2.2

theorem neumann_mode (n : ℕ) (v p : Index n) :
    laplacian n (mode n v) p = level n v * mode n v p := by
  have ha (x : Row n → ℝ) (a b : ℝ) (i : Row n) :
      rowLaplacian n (fun k => x k * a * b) i = rowLaplacian n x i * a * b := by
    unfold rowLaplacian
    ring
  have hb (x : Row n → ℝ) (a b : ℝ) (i : Row n) :
      rowLaplacian n (fun k => a * x k * b) i = a * rowLaplacian n x i * b := by
    unfold rowLaplacian
    ring
  have hc (x : Row n → ℝ) (a : ℝ) (i : Row n) :
      rowLaplacian n (fun k => a * x k) i = a * rowLaplacian n x i := by
    unfold rowLaplacian
    ring
  simp only [laplacian, mode, level]
  rw [ha (normal n v.1), hb (normal n v.2.1), hc (normal n v.2.2)]
  simp only [normal_mode]
  ring

def synthesize (n : ℕ) (z : Index n → ℝ) (p : Index n) :=
  ∑ v, z v * mode n v p

theorem laplacian_synthesis (n : ℕ) (z : Index n → ℝ) :
    laplacian n (synthesize n z) = synthesize n (fun v => level n v * z v) := by
  ext p
  have h0 (v : Index n) : level n v * z v * mode n v p =
      z v * laplacian n (mode n v) p := by
    rw [neumann_mode]
    ring
  simp only [laplacian, rowLaplacian, synthesize, h0, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem synthesis_isometry (n : ℕ) (x y : Index n → ℝ) :
    (∑ p, synthesize n x p * synthesize n y p) = ∑ v, x v * y v := by
  have hx (v : Index n) : (∑ p, mode n v p * synthesize n y p) = y v := by
    unfold synthesize
    simp_rw [Finset.mul_sum, mul_left_comm (mode n v _)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, mode_orthogonal]
    simp
  change (∑ p, (∑ v, x v * mode n v p) * synthesize n y p) = _
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hx]

theorem synthesis_bijective (n : ℕ) : Function.Bijective (synthesize n) := by
  let f : (Index n → ℝ) →ₗ[ℝ] (Index n → ℝ) :=
    { toFun := synthesize n
      map_add' := by
        intro x y
        ext p
        simp only [synthesize, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext p
        simp only [synthesize, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hi : Function.Injective f := by
    intro x y h
    change synthesize n x = synthesize n y at h
    ext v
    have hx := synthesis_isometry n x (fun i => if i = v then 1 else 0)
    rw [h, synthesis_isometry] at hx
    simpa using hx.symm
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

def interaction (n : ℕ) (x : Index n → ℝ) :=
  ∑ p, x p * laplacian n x p

theorem lattice_diagonal (n : ℕ) (z : Index n → ℝ) :
    radiusSq (synthesize n z) = radiusSq z ∧
    interaction n (synthesize n z) = energy (level n) z := by
  constructor
  · simp only [radiusSq, sq, synthesis_isometry]
  · rw [interaction, laplacian_synthesis, synthesis_isometry]
    apply Finset.sum_congr rfl
    intro i _
    ring


def fill (n : ℕ) (x : Bulk n → ℝ) (b c : ℝ) (v : Index n) :=
  if h : v = dc n then b
  else if g : v = firstMode n then c
  else x ⟨v, h, g⟩

theorem fill_dc (n : ℕ) (x : Bulk n → ℝ) (b c : ℝ) :
    fill n x b c (dc n) = b := by simp [fill]

theorem fill_first (n : ℕ) (x : Bulk n → ℝ) (b c : ℝ) :
    fill n x b c (firstMode n) = c := by simp [fill, first_ne]

theorem fill_bulk (n : ℕ) (x : Bulk n → ℝ) (b c : ℝ) (v : Bulk n) :
    fill n x b c v.val = x v := by
  simp [fill, v.property.1, v.property.2]

theorem full_spectrum (n : ℕ) (x : Bulk n → ℝ) (b c K : ℝ) :
    radiusSq (synthesize n (fill n x b c)) = radiusSq x + c ^ 2 + b ^ 2 ∧
    K/2 * interaction n (synthesize n (fill n x b c)) =
      energy (bulkCost K n) x + partner K n * c ^ 2 := by
  rw [(lattice_diagonal n _).1, (lattice_diagonal n _).2]
  constructor
  · rw [radiusSq, partition_modes]
    simp only [fill_bulk, fill_dc, fill_first, radiusSq]
  · rw [energy, partition_modes]
    simp only [fill_bulk, fill_dc, fill_first, level_dc, level_first, zero_mul, add_zero,
      mul_add, Finset.mul_sum, energy, bulkCost, partner, mul_assoc]

def configuration (n : ℕ) (x : Bulk n → ℝ) (θ : ℝ) :=
  synthesize n (fill n x (uniformMode (sites n) x θ) (nextMode (sites n) x θ))

theorem constrained (n : ℕ) {x : Bulk n → ℝ} (hx : x ∈ cap (sites n)) (θ : ℝ) :
    radiusSq (configuration n x θ) = sites n := by
  rw [configuration, (full_spectrum n _ _ _ 1).1]
  linarith only [exact_sphere hx θ]

def partition (K : ℝ) (n : ℕ) :=
  ∫ x in cap (sites n), 2/π * ∫ θ in Ioc 0 (π/2),
    exp (-(K/2 * interaction n (configuration n x θ)))

theorem angular_partition (K : ℝ) (n : ℕ) :
    partition K n = sphereZ (bulkCost K n) (sites n) (partner K n) := by
  refine setIntegral_congr_fun (cap_measurable _) ?_
  intro x hx
  rw [density_angular _ _ hx]
  simp_rw [configuration, (full_spectrum n _ _ _ K).2, neg_add, sub_eq_add_neg]

theorem spherical_pressure {K : ℝ} (hk : 0 < K) :
    Tendsto (fun n => log (partition K n) / sites n) atTop (𝓝 (pressure 3 K)) := by
  simp_rw [angular_partition]
  exact thermodynamic_pressure hk

theorem uniform_wave (n : ℕ) (i : Row n) : normal n 0 i = 1 / √(Side n : ℝ) := by
  simp [normal, waveScale, wave, angle, tick_zero]

theorem dc_mode (n : ℕ) (p : Index n) :
    mode n (dc n) p = (√(sites n))⁻¹ := by
  have hp : 0 ≤ (Side n : ℝ) := by positivity
  simp only [dc, mode, uniform_wave, sites, one_div]
  rw [show (Side n : ℝ)^3 = (Side n : ℝ)* (Side n : ℝ) * (Side n : ℝ) by ring,
    Real.sqrt_mul (mul_nonneg hp hp), Real.sqrt_mul hp, mul_inv, mul_inv]

theorem mean_mode (n : ℕ) (z : Index n → ℝ) :
    (∑ p, synthesize n z p) / √(sites n) = z (dc n) := by
  have hz := synthesis_isometry n z (fun i => if i = dc n then 1 else 0)
  have hh (p : Index n) :
      synthesize n (fun i => if i = dc n then 1 else 0) p = (√(sites n))⁻¹ := by
    simp [synthesize, dc_mode]
  simp only [hh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ← div_eq_mul_inv, ← Finset.sum_div] at hz
  exact hz


theorem chart_jacobian {n : ℕ} {x : Bulk n → ℝ} {N : ℝ} (hx : radiusSq x < N) (θ : ℝ) :
    deriv (fun R => uniformMode R x θ) N * deriv (nextMode N x) θ -
    deriv (fun R => nextMode R x θ) N * deriv (uniformMode N x) θ = 1/2 := by
  have h0 := sub_pos.mpr hx
  have hd := ((hasDerivAt_id' N).sub_const (radiusSq x)).sqrt h0.ne'
  unfold uniformMode nextMode
  rw [(hd.mul_const (cos θ)).deriv, (hd.mul_const (sin θ)).deriv,
    ((hasDerivAt_sin θ).const_mul (√(N - radiusSq x))).deriv,
    ((hasDerivAt_cos θ).const_mul (√(N - radiusSq x))).deriv]
  have he := sqrt_pos.mpr h0
  field_simp
  linarith only [cos_sq_add_sin_sq θ]

theorem represents (n : ℕ) (y : Index n → ℝ) (hy : radiusSq y = sites n) :
    ∃ x ∈ cap (sites n), ∃ θ ∈ Icc (0:ℝ) (π/2),
      interaction n (configuration n x θ) = interaction n y ∧
      (∑ p, configuration n x θ p)^2 = (∑ p, y p)^2 := by
  obtain ⟨z, rfl⟩ := (synthesis_bijective n).2 y
  let x : Bulk n → ℝ := fun i => z i.val
  have hz : fill n x (z (dc n)) (z (firstMode n)) = z := by
    ext i
    unfold fill
    split
    · simp_all only
    · split
      · simp_all only
      · rfl
  have h := full_spectrum n x (z (dc n)) (z (firstMode n)) 2
  rw [hz, hy] at h
  have hx : radiusSq x ≤ sites n := by
    linarith only [h.1, sq_nonneg (z (dc n)), sq_nonneg (z (firstMode n))]
  let f := fun θ => uniformMode (sites n) x θ ^ 2
  have hc : Continuous f := by unfold f uniformMode; fun_prop
  have h0 : z (dc n) ^ 2 ∈ Icc (f (π/2)) (f 0) := by
    simp only [f, uniformMode, cos_pi_div_two, cos_zero, mul_zero, mul_one, zero_pow
      (by norm_num : (2:ℕ) ≠ 0), sq_sqrt (sub_nonneg.mpr hx)]
    exact ⟨sq_nonneg _, by linarith only [h.1, sq_nonneg (z (firstMode n))]⟩
  obtain ⟨θ,hθ,he⟩ := intermediate_value_Icc' pi_div_two_pos.le hc.continuousOn h0
  change uniformMode (sites n) x θ ^ 2 = _ at he
  have hf : nextMode (sites n) x θ ^ 2 = z (firstMode n) ^ 2 := by
    linarith only [h.1, he, exact_sphere (show x ∈ cap (sites n) from hx) θ]
  refine ⟨x,hx,θ,hθ,?_,?_⟩
  · have hh := (full_spectrum n x (uniformMode (sites n) x θ) (nextMode (sites n) x θ) 2).2
    rw [hf, ← h.2] at hh
    exact mul_left_cancel₀ (by norm_num : (2:ℝ)/2 ≠ 0) hh
  · have hm := mean_mode n (fill n x (uniformMode (sites n) x θ) (nextMode (sites n) x θ))
    rw [fill_dc] at hm
    have hp := (sqrt_pos.mpr (sites_pos n)).ne'
    rw [configuration, (div_eq_iff hp).mp hm, (div_eq_iff hp).mp (mean_mode n z),
      mul_pow, mul_pow, he]

def magnetizationSq (K : ℝ) (n : ℕ) :=
  (∫ x in cap (sites n), (2/π) * ∫ θ in Ioc 0 (π/2),
    ((∑ p, configuration n x θ p) / √(sites n)) ^ 2 *
      exp (-(K/2 * interaction n (configuration n x θ)))) / partition K n / sites n

theorem spontaneous {K : ℝ} (hk : green 3 0 < K) :
    Tendsto (magnetizationSq K) atTop (𝓝 (1 - green 3 0 / K)) := by
  apply (ordered_cubic hk).congr
  intro n
  simp only [magnetizationSq, angular_partition, configuration, mean_mode, fill_dc,
    (full_spectrum n _ _ _ K).2, neg_add, condensate, numeratorAt, angular, sub_eq_add_neg]


section External

variable {ι : Type} [Fintype ι]

def source (N : ℝ) (x : ι → ℝ) (θ : ℝ) := √N * uniformMode N x θ

def fieldAngular (q : ι → ℝ) (N a h : ℝ) (x : ι → ℝ) (θ : ℝ) :=
  angular q N a x θ * cosh (h * source N x θ)

def fieldDensity (q : ι → ℝ) (N a h : ℝ) (x : ι → ℝ) :=
  2/π * ∫ θ in Ioc 0 (π/2), fieldAngular q N a h x θ

def fieldZ (q : ι → ℝ) (N a h : ℝ) := ∫ x in cap N, fieldDensity q N a h x

theorem field_zero (q : ι → ℝ) (N a : ℝ) : fieldZ q N a 0 = sphereZ q N a := by
  refine setIntegral_congr_fun (cap_measurable _) ?_
  intro x hx
  rw [density_angular q a hx]
  simp only [fieldDensity, fieldAngular, zero_mul, cosh_zero, mul_one, angular]

theorem field_angular_int (q : ι → ℝ) (N a h : ℝ) (x : ι → ℝ) :
    IntegrableOn (fieldAngular q N a h x) (Ioc 0 (π/2)) := by
  have hc : Continuous (fieldAngular q N a h x) := by
    unfold fieldAngular angular source uniformMode nextMode
    fun_prop
  exact hc.integrableOn_Ioc

theorem field_nonnegative (q : ι → ℝ) (N a h : ℝ) (x : ι → ℝ) :
    0 ≤ fieldDensity q N a h x := by
  apply mul_nonneg (by positivity)
  exact integral_nonneg (fun θ => (mul_pos (exp_pos _) (cosh_pos _)).le)

theorem field_majorant (q : ι → ℝ) {N a s : ℝ} (hn : 0 < N) (ha : 0 ≤ a)
    (hs : 0 < s) (h : ℝ) {x : ι → ℝ} (hx : x ∈ cap N) :
    fieldDensity q N a h x ≤ exp ((s + h^2/(4*s))*N) * tilt q s x := by
  have h0 (θ : ℝ) :
      fieldAngular q N a h x θ ≤ exp ((s + h^2/(4*s))*N) * tilt q s x := by
    let b := uniformMode N x θ
    have he : b^2 ≤ N - radiusSq x := by
      unfold b
      linarith only [exact_sphere hx θ, sq_nonneg (nextMode N x θ)]
    have hl (u : ℝ) :
        u * (√N*b) ≤ s * (N-radiusSq x) + u^2/(4*s) * N := by
      have hd := sq_nonneg (2*s*b - u*√N)
      rw [sub_sq, mul_pow u, sq_sqrt hn.le] at hd
      field_simp
      linarith only [hd, mul_le_mul_of_nonneg_left he (sq_nonneg s)]
    have hh : cosh (h * source N x θ) ≤ exp (s*(N-radiusSq x) + h^2/(4*s)*N) := by
      rw [cosh_eq, div_le_iff₀ zero_lt_two, mul_two]
      refine add_le_add (exp_le_exp.mpr (hl h)) (exp_le_exp.mpr ?_)
      simpa only [neg_sq, neg_mul] using hl (-h)
    exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ angular q N a x θ from (exp_pos _).le)).trans
      (by unfold angular tilt; rw [← exp_add, ← exp_add, exp_le_exp]
          linarith only [mul_nonneg ha (sq_nonneg (nextMode N x θ))])
  have hh := setIntegral_mono_on (μ := volume) (field_angular_int q N a h x)
    continuous_const.integrableOn_Ioc measurableSet_Ioc (fun θ _ => h0 θ)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2/π)).trans_eq ?_
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal pi_div_two_pos.le, smul_eq_mul]
  field_simp

theorem field_int {q : ι → ℝ} {N a s : ℝ} (hn : 0 < N) (ha : 0 ≤ a) (hs : 0 < s)
    (hr : regular q s) (h : ℝ) : IntegrableOn (fieldDensity q N a h) (cap N) := by
  have hc : Continuous (Function.uncurry (fieldAngular q N a h)) := by
    unfold Function.uncurry fieldAngular angular source uniformMode nextMode radiusSq energy
    fun_prop
  refine ((tilt_integrable hr).const_mul (exp ((s+h^2/(4*s))*N))).integrableOn.mono'
    (hc.stronglyMeasurable.integral_prod_right.const_mul _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (cap_measurable N)] with x hx
  rw [Real.norm_of_nonneg (field_nonnegative q N a h x)]
  exact field_majorant q hn ha hs h hx

theorem field_upper {q : ι → ℝ} {N a s : ℝ} (hn : 0 < N) (ha : 0 ≤ a)
    (hs : 0 < s) (hr : regular q s) (h : ℝ) :
    fieldZ q N a h ≤ exp (cost q N s + h^2/(4*s) * N) := by
  have hh := setIntegral_mono_on (μ := volume) (field_int hn ha hs hr h)
    (((tilt_integrable hr).const_mul (exp ((s + h^2/(4*s))*N))).integrableOn)
    (cap_measurable N) (fun _ hx => field_majorant q hn ha hs h hx)
  rw [integral_const_mul] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left (setIntegral_le_integral (tilt_integrable hr)
    (Eventually.of_forall (fun _ => (exp_pos _).le))) (exp_pos _).le).trans_eq ?_)
  rw [tilt_integral, cost, show log (factor q s) + s*N + h^2/(4*s)*N =
    (s+h^2/(4*s))*N + log (factor q s) by ring, exp_add, exp_log (factor_pos hr)]

theorem ball_scaling (q : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (N : ℝ) :
    ballZ q (ρ*N) = √ρ ^ Fintype.card ι * ballZ (fun i => ρ*q i) N := by
  have hp := sqrt_pos.mpr hρ
  let f := (cap N).indicator (tilt (fun i => ρ*q i) 0)
  have he (x : ι → ℝ) : (cap (ρ*N)).indicator (tilt q 0) x = f ((√ρ)⁻¹ • x) := by
    have hh (i : ι) : (((√ρ)⁻¹ • x) i)^2 = ρ⁻¹ * x i^2 := by
      rw [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, sq_sqrt hρ.le]
    have hr : radiusSq ((√ρ)⁻¹ • x) = ρ⁻¹ * radiusSq x := by
      simp only [radiusSq, hh, Finset.mul_sum]
    have hmem : (√ρ)⁻¹ • x ∈ cap N ↔ x ∈ cap (ρ*N) := by
      change radiusSq _ ≤ _ ↔ radiusSq x ≤ _
      rw [hr, inv_mul_le_iff₀ hρ]
    unfold f
    by_cases hx : x ∈ cap (ρ*N)
    · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
      have hq : energy (fun i => ρ*q i) ((√ρ)⁻¹ • x) = energy q x := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hh]
        field_simp
      simp only [tilt, hq, zero_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem (hmem.not.mpr hx)]
  have ht := Measure.integral_comp_inv_smul_of_nonneg volume f hp.le
  rw [Module.finrank_pi, smul_eq_mul] at ht
  unfold ballZ
  rw [← integral_indicator (cap_measurable _), ← integral_indicator (cap_measurable _)]
  simp_rw [he]
  exact ht

end External


section FieldFloor

variable {ι : Type} [Fintype ι]

theorem source_bound {N m : ℝ} (hn : 0 < N) (hm : 0 ≤ m) {x : ι → ℝ}
    (hx : x ∈ cap ((1-m^2)*N)) {θ : ℝ} (ht : θ ∈ Ioc (0:ℝ) (π/2)) :
    m*N*(1 - sin θ^2) ≤ source N x θ ∧ nextMode N x θ ^ 2 ≤ N * sin θ^2 := by
  have hu : m^2 * N ≤ N - radiusSq x := by
    linarith only [show radiusSq x ≤ (1-m^2)*N from hx]
  have hv := (mul_nonneg (sq_nonneg _) hn.le).trans hu
  have h1 : m*N ≤ √N * √(N - radiusSq x) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt hn.le, sq_sqrt hv]
    linarith only [mul_le_mul_of_nonneg_left hu hn.le]
  have h2 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans ht.1.le, ht.2⟩
  constructor
  · rw [source, uniformMode, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 h2)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [sin_sq_add_cos_sq θ, mul_le_of_le_one_right h2 (cos_le_one θ)]
  · rw [nextMode, mul_pow, sq_sqrt hv]
    have hp : 0 ≤ radiusSq x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (sub_le_self _ hp) (sq_nonneg _)

theorem field_floor (q : ι → ℝ) {N a m h A : ℝ} (hn : 0 < N) (ha : 0 ≤ a)
    (hm : 0 ≤ m) (hh : 0 ≤ h) (hA : a ≤ A) {x : ι → ℝ}
    (hx : x ∈ cap ((1-m^2)*N)) :
    exp (h*m*N) * (axis ((A+h*m)*N/4)/2) * tilt q 0 x ≤ fieldDensity q N a h x := by
  let c := exp (h*m*N) * tilt q 0 x / 2
  let t := (A+h*m)*N/4
  have hi : Continuous (fun θ => exp (-t * band θ)) :=
    (continuous_const.mul continuous_band).rexp
  have h1 (θ : ℝ) (ht : θ ∈ Ioc (0:ℝ) (π/2)) :
      c * exp (-t * band θ) ≤ fieldAngular q N a h x θ := by
    obtain ⟨h2,h3⟩ := source_bound hn hm hx ht
    have h4 : exp (h * source N x θ) / 2 ≤ cosh (h * source N x θ) := by
      rw [cosh_eq]
      gcongr
      exact le_add_of_nonneg_right (exp_pos _).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4
      (show 0 ≤ angular q N a x θ from (exp_pos _).le))
    unfold c t tilt angular band
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff_of_pos_right zero_lt_two,
      ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h2 hh,
      mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_right hA
        (mul_nonneg hn.le (sq_nonneg (sin θ)))]
  have h2 := setIntegral_mono_on (μ := volume) (hi.integrableOn_Ioc.const_mul c)
    (field_angular_int q N a h x) measurableSet_Ioc h1
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2/π))
  rw [integral_const_mul]
  unfold c axis t
  ring

theorem field_lower {q : ι → ℝ} {N a m h A : ℝ} (hn : 0 < N) (ha : 0 ≤ a)
    (hm : 0 ≤ m) (hh : 0 ≤ h) (hA : a ≤ A) (hq : ∀ i, 0 < q i) :
    exp (h*m*N) * (axis ((A+h*m)*N/4)/2) * ballZ q ((1-m^2)*N) ≤ fieldZ q N a h := by
  have ht := field_int hn ha zero_lt_one (show regular q 1 from fun i => by
    linarith [hq i]) h
  have hs : cap (ι := ι) ((1-m^2)*N) ⊆ cap N := fun _ hx =>
    le_trans (show radiusSq _ ≤ (1-m^2)*N from hx)
      (mul_le_of_le_one_left hn.le (sub_le_self _ (sq_nonneg _)))
  have hb := tilt_integrable (show regular q 0 from fun i => by simpa using hq i)
  rw [ballZ, ← integral_const_mul]
  refine le_trans (setIntegral_mono_on (hb.integrableOn.const_mul _) (ht.mono_set hs)
    (cap_measurable _) (fun _ hx => field_floor q hn ha hm hh hA hx)) ?_
  exact setIntegral_mono_set ht (Eventually.of_forall (field_nonnegative q N a h))
    (Eventually.of_forall (fun _ h' => hs h'))

end FieldFloor

def magneticZ (K h : ℝ) (n : ℕ) :=
  fieldZ (bulkCost K n) (sites n) (partner K n) h

theorem magnetic_lower {K m h : ℝ} (hk : 0 < K) (hm : 0 ≤ m)
    (hr : 0 < 1 - m^2) (hh : 0 ≤ h) (n : ℕ) :
    exp (h*m*sites n) * (axis ((6*K+h*m)*sites n/4)/2) *
      (√(1-m^2) ^ Fintype.card (Bulk n) * partition (K*(1-m^2)) n) ≤ magneticZ K h n := by
  have hp := mul_pos hk hr
  have he : partner K n ≤ 6*K := by
    have hl := level_upper n (firstMode n)
    rw [level_first] at hl
    unfold partner
    linarith only [mul_le_mul_of_nonneg_left hl (half_pos hk).le]
  have ht := field_lower (sites_pos n) (partner_pos hk n).le hm hh he (bulkCost_pos hk n)
  rw [ball_scaling _ hr, show (fun i => (1-m^2) * bulkCost K n i) = bulkCost (K*(1-m^2)) n by
    ext i; unfold bulkCost; ring] at ht
  apply le_trans _ ht
  rw [angular_partition]
  obtain ⟨_,hs⟩ := cubic_saddle hp n
  have hx := axis_pos ((6*K+h*m)*sites n/4)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sphere_bounds hs (partner_pos hp n).le).2 (by positivity))
    (by positivity)


theorem axis_sublinear {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n => log (axis (b*sites n/4)/2) / sites n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht := (sites_top.const_mul_atTop hb).eventually (axis_dominates
    (sqrt_pos.mpr (div_pos (half_pos he) hb)))
  filter_upwards [ht] with n hn
  have hp := sites_pos n
  have hh := Real.log_le_log (exp_pos _) hn
  rw [log_exp, sq_sqrt (div_pos (half_pos he) hb).le] at hh
  have hu := axis_le_one (by positivity : 0 ≤ b * sites n / 4)
  have hl := axis_pos (b*sites n/4)
  have h1 := log_nonpos (half_pos hl).le (by linarith : axis (b*sites n/4) / 2 ≤ 1)
  rw [Real.dist_eq, sub_zero, abs_lt, lt_div_iff₀ hp, div_lt_iff₀ hp]
  have heq : -(ε / 2 / b) * (b*sites n) = -(ε/2)*sites n := by
    field_simp
  rw [heq] at hh
  constructor <;> linarith only [hh, h1, mul_pos he hp]

def fieldMass (K m : ℝ) := K/2 * gap 3 (K*(1-m^2))
def applied (K m : ℝ) := 2 * fieldMass K m * m

theorem field_mass_pos {K m : ℝ} (hk : 0 < K) (hr : 0 < 1 - m^2)
    (hc : K*(1-m^2) < green 3 0) : 0 < fieldMass K m :=
  mul_pos (half_pos hk) (gap_spec (by norm_num) (mul_pos hk hr) hc).1

theorem cost_scaling {K m : ℝ} (hk : 0 < K) (hr : 0 < 1 - m^2)
    (hc : K*(1-m^2) < green 3 0) (n : ℕ) :
    cost (bulkCost K n) (sites n) (fieldMass K m) + (applied K m)^2/(4*fieldMass K m)*sites n =
      cost (bulkCost (K*(1-m^2)) n) (sites n) (multiplier (K*(1-m^2))) +
      (Fintype.card (Bulk n) : ℝ) * log (√(1-m^2)) + applied K m * m * sites n := by
  have hs := field_mass_pos hk hr hc
  have hq : regular (bulkCost K n) (fieldMass K m) :=
    fun i => add_pos (bulkCost_pos hk n i) hs
  have h1 : multiplier (K*(1-m^2)) = (1-m^2)*fieldMass K m := by
    unfold multiplier fieldMass
    ring
  have h2 : log (factor (bulkCost K n) (fieldMass K m)) =
      log (factor (bulkCost (K*(1-m^2)) n) (multiplier (K*(1-m^2)))) +
      (Fintype.card (Bulk n) : ℝ) * log (√(1-m^2)) := by
    rw [log_factor hq, log_factor (multiplier_reg (mul_pos hk hr) n), ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [h1, show bulkCost (K*(1-m^2)) n i = (1-m^2)*bulkCost K n i by
      unfold bulkCost; ring, ← mul_add, log_mul hr.ne' (hq i).ne', log_sqrt hr.le]
    ring
  rw [cost, cost, h2, h1, applied]
  field_simp
  ring

theorem partition_pos {K : ℝ} (hk : 0 < K) (n : ℕ) : 0 < partition K n := by
  obtain ⟨_, hs⟩ := cubic_saddle hk n
  rw [angular_partition]
  exact hard_pos hs (sites_pos n) (partner_pos hk n).le

theorem magnetic_pos {K m h : ℝ} (hk : 0 < K) (hm : 0 ≤ m)
    (hr : 0 < 1 - m^2) (hh : 0 ≤ h) (n : ℕ) : 0 < magneticZ K h n := by
  have := axis_pos ((6*K+h*m)*sites n/4)
  have := partition_pos (mul_pos hk hr) n
  exact lt_of_lt_of_le (by positivity) (magnetic_lower hk hm hr hh n)

theorem field_gap_limit {K m : ℝ} (hk : 0 < K) (hm : 0 ≤ m)
    (hr : 0 < 1 - m^2) (hc : K*(1-m^2) < green 3 0) :
    Tendsto (fun n =>
      (log (magneticZ K (applied K m) n) -
      (cost (bulkCost K n) (sites n) (fieldMass K m) +
        applied K m ^ 2 / (4 * fieldMass K m) * sites n)) / sites n)
      atTop (𝓝 0) := by
  have hs := field_mass_pos hk hr hc
  have hh : 0 ≤ applied K m := mul_nonneg (by positivity) hm
  have ht := (axis_sublinear (by positivity : 0 < 6*K + applied K m * m)).add
    (cubic_pressure_gap (mul_pos hk hr))
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
  · intro n
    have ha := axis_pos ((6*K+applied K m*m)*sites n/4)
    have hp := partition_pos (mul_pos hk hr) n
    have hl := log_le_log (by positivity) (magnetic_lower hk hm hr hh n)
    rw [log_mul (by positivity) (by positivity), log_mul (exp_pos _).ne' (by positivity),
      log_exp, log_mul (by positivity) hp.ne', log_pow] at hl
    dsimp only
    rw [cost_scaling hk hr hc, ← angular_partition, ← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hl]) (sites_pos n).le
  · intro n
    have hu := field_upper (sites_pos n) (partner_pos hk n).le hs
      (show regular (bulkCost K n) (fieldMass K m) from
        fun i => add_pos (bulkCost_pos hk n i) hs) (applied K m)
    have he := log_le_log (magnetic_pos hk hm hr hh n) hu
    rw [log_exp] at he
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sites_pos n).le

theorem field_pressure {K m : ℝ} (hk : 0 < K) (hm : 0 ≤ m)
    (hr : 0 < 1 - m^2) (hc : K*(1-m^2) < green 3 0) :
    Tendsto (fun n => log (magneticZ K (applied K m) n) / sites n)
      atTop (𝓝 (pressure 3 (K*(1-m^2)) + log (√(1-m^2)) + applied K m * m)) := by
  have hp := mul_pos hk hr
  have ht := (thermodynamic_pressure hp).sub (cubic_pressure_gap hp)
  rw [sub_zero] at ht
  have he := (field_gap_limit hk hm hr hc).add
    ((ht.add (card_bulk_ratio.mul_const (log (√(1-m^2))))).add_const (applied K m * m))
  rw [one_mul, zero_add] at he
  apply he.congr
  intro n
  rw [cost_scaling hk hr hc]
  have := sites_pos n
  field_simp
  ring


section FieldMean

variable {ι : Type} [Fintype ι]

def signedMoment (q : ι → ℝ) (N a h : ℝ) (x : ι → ℝ) (θ : ℝ) :=
  source N x θ * sinh (h * source N x θ) * angular q N a x θ

def fieldMoment (q : ι → ℝ) (N a h : ℝ) (x : ι → ℝ) :=
  2/π * ∫ θ in Ioc 0 (π/2), signedMoment q N a h x θ

def fieldMean (q : ι → ℝ) (N a h : ℝ) :=
  (∫ x in cap N, fieldMoment q N a h x) / fieldZ q N a h

theorem signed_int (q : ι → ℝ) (N a h : ℝ) (x : ι → ℝ) :
    IntegrableOn (signedMoment q N a h x) (Ioc 0 (π/2)) := by
  have hc : Continuous (signedMoment q N a h x) := by
    unfold signedMoment source uniformMode angular nextMode
    fun_prop
  exact hc.integrableOn_Ioc

theorem signed_tangent (q : ι → ℝ) (N a h u b : ℝ) (x : ι → ℝ) (θ : ℝ) :
    u * signedMoment q N a h x θ + (1-u*b) * fieldAngular q N a h x θ ≤
      exp (-u*b) * fieldAngular q N a (h+u) x θ := by
  have h1 (y : ℝ) : (u*(y-b) + 1) * exp (h*y) ≤ exp (-u*b)*exp ((h+u)*y) := by
    refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have hp := h1 (source N x θ)
  have hm := h1 (-source N x θ)
  simp only [mul_neg] at hm
  have ha : 0 ≤ angular q N a x θ := (exp_pos _).le
  rw [signedMoment, fieldAngular, fieldAngular, sinh_eq, cosh_eq, cosh_eq]
  linarith only [mul_le_mul_of_nonneg_right hp ha, mul_le_mul_of_nonneg_right hm ha]

theorem field_tangent (q : ι → ℝ) (N a h u b : ℝ) (x : ι → ℝ) :
    u * fieldMoment q N a h x + (1-u*b) * fieldDensity q N a h x ≤
      exp (-u*b) * fieldDensity q N a (h+u) x := by
  have h1 := (signed_int q N a h x).const_mul u
  have h2 := (field_angular_int q N a h x).const_mul (1-u*b)
  have ht := setIntegral_mono_on (μ := volume) (h1.add h2)
    ((field_angular_int q N a (h+u) x).const_mul (exp (-u*b))) measurableSet_Ioc
    (fun θ _ => signed_tangent q N a h u b x θ)
  simp only [Pi.add_apply] at ht
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul] at ht
  unfold fieldMoment fieldDensity
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 2/π)]

theorem moment_int {q : ι → ℝ} {N a s : ℝ} (hn : 0 < N) (ha : 0 ≤ a)
    (hs : 0 < s) (hq : regular q s) (h : ℝ) :
    IntegrableOn (fieldMoment q N a h) (cap N) := by
  have hc : Continuous (Function.uncurry (signedMoment q N a h)) := by
    unfold Function.uncurry signedMoment angular source uniformMode nextMode radiusSq energy
    fun_prop
  refine ((field_int hn ha hs hq (h+1)).add (field_int hn ha hs hq (h+ -1))).mono'
    (hc.stronglyMeasurable.integral_prod_right.const_mul _).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
  have hu := field_tangent q N a h 1 0 x
  have hl := field_tangent q N a h (-1) 0 x
  simp only [mul_zero, exp_zero] at hu hl
  constructor <;> linarith only [hu,hl,field_nonnegative q N a h x,
    field_nonnegative q N a (h+1) x,field_nonnegative q N a (h+ -1) x]

theorem moment_upper {q : ι → ℝ} {N a h s : ℝ} (hn : 0 < N) (ha : 0 ≤ a)
    (hs : 0 < s) (hq : regular q s) (hz : 0 < fieldZ q N a h) (u : ℝ) :
    u * fieldMean q N a h ≤ cost q N s + (h+u)^2/(4*s)*N - log (fieldZ q N a h) := by
  let b := fieldMean q N a h
  have h1 := (moment_int hn ha hs hq h).const_mul u
  have h2 := (field_int hn ha hs hq h).const_mul (1-u*b)
  have ht := setIntegral_mono_on (μ := volume) (h1.add h2)
    ((field_int hn ha hs hq (h+u)).const_mul (exp (-u*b))) (cap_measurable N)
    (fun x _ => field_tangent q N a h u b x)
  simp only [Pi.add_apply] at ht
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul] at ht
  have he : (∫ x in cap N, fieldMoment q N a h x) = b * fieldZ q N a h :=
    (div_mul_cancel₀ _ hz.ne').symm
  rw [he] at ht
  change u * (b * fieldZ q N a h) + (1-u*b) * fieldZ q N a h ≤
    exp (-u*b) * fieldZ q N a (h+u) at ht
  have hx := ht.trans (mul_le_mul_of_nonneg_left (field_upper hn ha hs hq (h+u))
    (exp_pos _).le)
  rw [show u * (b * fieldZ q N a h) + (1-u*b)*fieldZ q N a h = fieldZ q N a h by ring,
    ← exp_add] at hx
  have hl := log_le_log hz hx
  rw [log_exp] at hl
  change u*b ≤ _
  linarith

end FieldMean


def magneticMean (K h : ℝ) (n : ℕ) :=
  fieldMean (bulkCost K n) (sites n) (partner K n) h / sites n

theorem magnetization_field {K m : ℝ} (hk : 0 < K) (hm : 0 ≤ m)
    (hr : 0 < 1 - m^2) (hc : K*(1-m^2) < green 3 0) :
    Tendsto (magneticMean K (applied K m)) atTop (𝓝 m) := by
  have hs := field_mass_pos hk hr hc
  have hh : 0 ≤ applied K m := mul_nonneg (by positivity) hm
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let u := ε * fieldMass K m
  have hu : 0 < u := mul_pos he hs
  have ht := (field_gap_limit hk hm hr hc).eventually
    (lt_mem_nhds (show -(u*ε/2) < 0 by exact neg_neg_of_pos (by positivity)))
  filter_upwards [ht] with n hn
  have hp := sites_pos n
  have hz := magnetic_pos hk hm hr hh n
  have hq : regular (bulkCost K n) (fieldMass K m) :=
    fun i => add_pos (bulkCost_pos hk n i) hs
  have hb (v : ℝ) := moment_upper hp (partner_pos hk n).le hs hq hz v
  have h1 (v : ℝ) : (applied K m + v)^2 / (4*fieldMass K m) =
      applied K m ^ 2 /(4*fieldMass K m) + m*v + v^2/(4*fieldMass K m) := by
    unfold applied
    field_simp
    ring
  have hf := hb u
  have hl := hb (-u)
  have hu' : u^2/(4*fieldMass K m) = u*ε/4 := by
    unfold u
    field_simp
  rw [h1, hu'] at hf
  rw [h1, neg_sq, hu'] at hl
  unfold magneticZ at hn
  rw [lt_div_iff₀ hp] at hn
  rw [Real.dist_eq, abs_lt, magneticMean, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> apply lt_of_mul_lt_mul_left _ hu.le <;>
    linarith only [hn,hf,hl,mul_pos (mul_pos hu he) hp]

end W35E.Spherical

open Real MeasureTheory Set Filter Topology
namespace W35E.Spherical

def orderParameter (d K : ℝ) := √(1 - green d 0 / K)
def criticalField (d m : ℝ) := green d 0 * gap d (green d 0 * (1-m^2)) * m
def alpha (d : ℝ) := 1 - gamma d
def delta (d : ℝ) := 2 * gamma d + 1
def thermalEnergy (d K : ℝ) := (K⁻¹ - gap d K) / 2

theorem order_parameter_lattice {K : ℝ} (hk : green 3 0 < K) :
    Tendsto (fun n => √(condensate (bulkCost K n) (sites n) (partner K n)))
      atTop (𝓝 (orderParameter 3 K)) := (ordered_cubic hk).sqrt

theorem beta_law {d : ℝ} (hd : 2 < d) :
    Tendsto (fun K => orderParameter d K / (K - green d 0)^((1:ℝ)/2))
      (𝓝[>] (green d 0)) (𝓝 √((green d 0)⁻¹)) := by
  have hc := green_pos hd le_rfl
  have h : Tendsto (fun K : ℝ => √(K⁻¹)) (𝓝[>] (green d 0)) (𝓝 √((green d 0)⁻¹)) :=
    ((tendsto_id.mono_right nhdsWithin_le_nhds).inv₀ hc.ne').sqrt
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with K hk
  have hp : 0 < K := hc.trans hk
  have hs : 0 < K - green d 0 := sub_pos.mpr hk
  rw [orderParameter, ← Real.sqrt_eq_rpow, ← Real.sqrt_div
    (sub_nonneg.mpr ((div_le_one hp).mpr (le_of_lt hk)))]
  congr 1
  field_simp

theorem eta_law {d : ℝ} (hd : 2 < d) :
    Tendsto (fun k => k^2 * response d (green d 0) k)
      (𝓝[≠] 0) (𝓝 ((green d 0)⁻¹)) := by
  have h := (dispersion_ratio.inv₀ one_ne_zero).div_const (green d 0)
  rw [inv_one, one_div] at h
  refine h.congr (fun k => ?_)
  rw [response, gap_zero hd le_rfl, zero_add, inv_div, mul_inv, div_eq_mul_inv,
    div_eq_mul_inv]
  ring

theorem delta_formula {d : ℝ} (hd : 2 < d) : delta d = (d+2)/(d-2) := by
  have hp := sub_pos.mpr hd
  unfold delta gamma
  field_simp
  ring

theorem delta_law {d : ℝ} (hd : 2 < d) (hu : d < 4) :
    Tendsto (fun m => criticalField d m / m ^ delta d)
      (𝓝[>] 0) (𝓝 (green d 0 * green d 0 ^ gamma d / amplitude d ^ gamma d)) := by
  have hc := green_pos hd le_rfl
  have h : Tendsto (fun m : ℝ => green d 0 * (1 - m^2)) (𝓝[>] 0) (𝓝[<] (green d 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hi : Tendsto (fun m : ℝ => m) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_right nhdsWithin_le_nhds
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (hi.pow 2)).const_mul (green d 0)
    · filter_upwards [self_mem_nhdsWithin] with m hm
      have hp : 0 < m := hm
      exact mul_lt_of_lt_one_right hc (by nlinarith)
  have ha := Real.rpow_pos_of_pos (amplitude_pos hd hu) (gamma d)
  have ht := tendsto_const_nhds (x := green d 0 * green d 0 ^ gamma d)
      |>.div ((critical_ratio hd hu).comp h) ha.ne'
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hp : 0 < m := hm
  simp only [Pi.div_apply,Function.comp_apply,criticalField,delta]
  rw [show green d 0 - green d 0 * (1-m^2) = green d 0 * m^2 by ring,
    Real.mul_rpow hc.le (sq_nonneg m), Real.rpow_add_one hp.ne',
    show m ^ ((2:ℝ) * gamma d) = (m^2) ^ gamma d by rw [Real.rpow_mul hp.le, Real.rpow_two],
    div_div_eq_mul_div]
  have hx := Real.rpow_pos_of_pos hc (gamma d)
  field_simp

end W35E.Spherical


open Real MeasureTheory Set Filter Topology
namespace W35E.Spherical

def momentKernel (d x t : ℝ) := t * exp (-x * t) * axis t ^ d
def moment (d x : ℝ) := ∫ t in Ioi 0, momentKernel d x t

theorem moment_positive (d x : ℝ) {t : ℝ} (ht : 0 < t) : 0 < momentKernel d x t :=
  mul_pos (mul_pos ht (exp_pos _)) (Real.rpow_pos_of_pos (axis_pos t) d)

theorem moment_bound {d x y t : ℝ} (hx : 0 < x) (hy : x/2 < y) (ht : 0 < t) :
    momentKernel d y t ≤ (x/2)⁻¹ * axis t ^ d := by
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (axis_pos _).le _)
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), ← div_eq_inv_mul,
    le_div_iff₀ (half_pos hx)]
  linarith [add_one_le_exp (y*t), mul_lt_mul_of_pos_right hy ht]

theorem moment_deriv {d x : ℝ} (hd : 2 < d) (hx : 0 < x) :
    0 < moment d x ∧ HasDerivAt (green d) (-moment d x) x := by
  have ha := continuous_axis.measurable
  have hdif := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun y t => exp (-y * t) * axis t ^ d)
    (F' := fun y t => -momentKernel d y t)
    (half_pos hx)
    (Eventually.of_forall fun y => (show Measurable (fun t => exp (-y * t) * axis t ^ d)
      by fun_prop).aestronglyMeasurable)
    (green_integrable hd hx.le)
    ((show Measurable (fun t => -momentKernel d x t) by unfold momentKernel; fun_prop).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      rw [norm_neg, Real.norm_of_nonneg (moment_positive d y ht).le]
      exact moment_bound hx (by linarith [hy.1]) ht)
    ((heat_integrable hd).const_mul ((x/2)⁻¹))
    (by
      filter_upwards with t
      intro y _
      convert ((((hasDerivAt_id' y).neg.mul_const t).exp).mul_const (axis t ^ d)) using 1
      unfold momentKernel
      rw [Pi.neg_apply]
      ring)
  constructor
  · apply integral_pos_axis _ (fun _ ht => moment_positive d x ht)
    exact hdif.1.neg.congr (Eventually.of_forall (fun t => by simp))
  · rw [integral_neg] at hdif
    exact hdif.2

theorem gap_cont {d K : ℝ} (hd : 2 < d) (hk : 0 < K) (hc : K < green d 0) :
    ContinuousAt (gap d) K := by
  have hg := gap_spec hd hk hc
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases h : 0 ≤ a
    · have hl := green_strict hd h hg.1.le ha
      rw [hg.2] at hl
      filter_upwards [lt_mem_nhds hk, gt_mem_nhds hc, gt_mem_nhds hl] with t ht ht' hl'
      have hy := gap_spec hd ht ht'
      by_contra! he
      exact (not_lt.mpr ((green_strict hd).antitoneOn hy.1.le h he)) (hy.2.symm ▸ hl')
    · filter_upwards [lt_mem_nhds hk,gt_mem_nhds hc] with t ht hu
      exact (lt_of_not_ge h).trans (gap_spec hd ht hu).1
  · intro a ha
    have hp := hg.1.trans ha
    have hl := green_strict hd hg.1.le hp.le ha
    rw [hg.2] at hl
    filter_upwards [lt_mem_nhds hk,gt_mem_nhds hc,lt_mem_nhds hl] with t ht ht' hl'
    have hy := gap_spec hd ht ht'
    by_contra! he
    exact (not_lt.mpr ((green_strict hd).antitoneOn hp.le hy.1.le he)) (hy.2.symm ▸ hl')

theorem gap_derivative {d K : ℝ} (hd : 2 < d) (hk : 0 < K) (hc : K < green d 0) :
    HasDerivAt (gap d) (-moment d (gap d K))⁻¹ K := by
  have hm := moment_deriv hd (gap_spec hd hk hc).1
  refine HasDerivAt.of_local_left_inverse (gap_cont hd hk hc) hm.2 (neg_ne_zero.mpr hm.1.ne') ?_
  filter_upwards [lt_mem_nhds hk, gt_mem_nhds hc] with x h1 h2
  exact (gap_spec hd h1 h2).2

end W35E.Spherical


open Real MeasureTheory Set Filter Topology
namespace W35E.Spherical

def factorTilt (t : ℝ) := t * exp (-t) / (1 - exp (-t))
def heatAmplitude (d : ℝ) :=
  ∫ t in Ioi 0, factorTilt t * (weight d t * heatConstant ^ d)

theorem tilt_ratio {t : ℝ} (ht : 0 < t) : 0 < factorTilt t ∧ factorTilt t ≤ 1 := by
  have hs : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  unfold factorTilt
  refine ⟨div_pos (by positivity) hs, (div_le_one hs).mpr ?_⟩
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_pos (-t)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at he
  linarith

theorem heatAmplitude_pos {d : ℝ} (hd : 2 < d) (hu : d < 4) : 0 < heatAmplitude d := by
  have hp (t : ℝ) (ht : 0 < t) := mul_pos (tilt_ratio ht).1
    (mul_pos (weight_pos d ht) (Real.rpow_pos_of_pos heatConstant_pos d))
  apply integral_pos_axis _ hp
  have hw := weight_measurable d
  apply ((weight_integrable hd hu).mul_const (heatConstant ^ d)).mono'
    (show Measurable (fun t => factorTilt t * (weight d t * heatConstant ^ d)) by
      unfold factorTilt; fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (hp t ht).le]
  exact mul_le_of_le_one_left (mul_pos (weight_pos d ht)
    (Real.rpow_pos_of_pos heatConstant_pos d)).le (tilt_ratio ht).2

theorem moment_scale {d : ℝ} (hd : 2 < d) (hu : d < 4) :
    Tendsto (fun x => ∫ t in Ioi 0, factorTilt t * edgeShape d x t)
      (𝓝[>] 0) (𝓝 (heatAmplitude d)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => weight d t * heatUpper ^ d) ?_ ?_ ((weight_integrable hd hu).mul_const _) ?_
  · filter_upwards with x
    have hm : Measurable factorTilt := by unfold factorTilt; fun_prop
    exact (hm.mul (edgeShape_measurable d x)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (tilt_ratio ht).1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (tilt_ratio ht).2).trans
      (edgeShape_dom hd hx ht)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (edgeShape_lim d ht).const_mul _

end W35E.Spherical


open Real MeasureTheory Set Filter Topology
namespace W35E.Spherical

theorem moment_asymptotic {d : ℝ} (hd : 2 < d) (hu : d < 4) :
    Tendsto (fun x => x * moment d x / x ^ (d/2 - 1))
      (𝓝[>] 0) (𝓝 (heatAmplitude d)) := by
  apply (moment_scale hd hu).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  rw [rescale (fun t => factorTilt t * edgeShape d x t) hp, moment, ← integral_const_mul,
    ← integral_const_mul, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  change x * (factorTilt (x*t) * edgeShape d x (x*t)) =
    x * momentKernel d x t / x ^ (d/2-1)
  rw [mul_left_comm,edgeShape_identity d hp ht',factorTilt, momentKernel,
    neg_zero, zero_mul, Real.exp_zero, neg_mul, ← sub_mul]
  have hs := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hp ht')))).ne'
  field_simp

def specificHeat (d K : ℝ) := -K^2 * deriv (thermalEnergy d) K

theorem alpha_formula {d : ℝ} (hd : 2 < d) : alpha d = (d-4)/(d-2) := by
  have hp := sub_pos.mpr hd
  unfold alpha gamma
  field_simp
  ring

theorem heat_anomaly {d K : ℝ} (hd : 2 < d) (hk : 0 < K) (hc : K < green d 0) :
    1/2 - specificHeat d K = K^2 / (2 * moment d (gap d K)) := by
  have hg := gap_derivative hd hk hc
  have hh : HasDerivAt (thermalEnergy d)
      ((-(1:ℝ) / K^2 - (-moment d (gap d K))⁻¹)/2) K := by
    exact (((hasDerivAt_id' K).inv hk.ne').sub hg).div_const _
  rw [specificHeat,hh.deriv]
  have hm := (moment_deriv hd (gap_spec hd hk hc).1).1
  field_simp
  ring

theorem alpha_law {d : ℝ} (hd : 2 < d) (hu : d < 4) :
    Tendsto (fun K => (green d 0 - K) ^ (alpha d) * (1/2 - specificHeat d K))
      (𝓝[<] (green d 0))
      (𝓝 (green d 0 ^ 2 * amplitude d / (2 * heatAmplitude d * amplitude d ^ gamma d))) := by
  have hc := green_pos hd le_rfl
  have hx := gap_limit hd
  have hi : Tendsto (fun K => K) (𝓝[<] (green d 0)) (𝓝 (green d 0)) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have ha := amplitude_pos hd hu
  have hm := heatAmplitude_pos hd hu
  have he := ((hi.pow 2).mul ((edge_law hd hu).comp hx)).div
    ((((moment_asymptotic hd hu).comp hx).const_mul 2).mul (critical_ratio hd hu)) (by positivity)
  apply he.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hc),
    self_mem_nhdsWithin] with K hk hh
  have hg := gap_spec hd hk hh
  have hpos := hg.1
  have hp := (moment_deriv hd hpos).1
  have hs : 0 < green d 0 - K := sub_pos.mpr hh
  simp only [Pi.div_apply,Function.comp_apply,hg.2]
  rw [alpha,Real.rpow_sub hs,Real.rpow_one,heat_anomaly hd hk hh]
  field_simp

end W35E.Spherical


open Real MeasureTheory Set Filter Topology
namespace W35E.Spherical

def thermalBulk (K : ℝ) (n : ℕ) :=
  hardTrace (bulkCost K n) (fun v => level n v / 12) (sites n) (partner K n) * 6 / sites n

theorem lattice_thermal {K : ℝ} (hk : 0 < K) (hc : K < green 3 0) :
    Tendsto (thermalBulk K) atTop (𝓝 (thermalEnergy 3 K)) := by
  have hg := gap_spec (by norm_num : (2:ℝ)<3) hk hc
  have hp := hg.1
  have hw : ∀ (n : ℕ) (v : Bulk n), |level n v / 12| ≤ 1 := by
    intro n v
    have ht := (firstLevel_pos n).trans_le (bulk_lower n v)
    rw [abs_of_pos (by positivity)]
    linarith [level_upper n v]
  have ht := (cubic_response hk hc hw).mul_const 6
  have hb := ((card_bulk_ratio.sub ((bulkGreen_limit hp.le).const_mul (gap 3 K)))).div_const (2*K)
  rw [hg.2] at hb
  have h := ht.add hb
  rw [zero_mul,zero_add,show (1-gap 3 K*K)/(2*K) = thermalEnergy 3 K by
    unfold thermalEnergy; field_simp] at h
  apply h.congr
  intro n
  have he (v : Bulk n) :
      level n v / 12 * latticeResponse K n v =
        (1 - gap 3 K * (gap 3 K + level n v)⁻¹)/(12*K) := by
    have h0 := (firstLevel_pos n).trans_le (bulk_lower n v)
    unfold latticeResponse
    field_simp
    ring
  simp only [thermalBulk,he, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum, bulkGreen]
  ring


theorem critical_field_lattice (m : ℝ) :
    criticalField 3 m = applied (green 3 0) m := by
  unfold criticalField applied fieldMass
  ring

theorem critical_isotherm {m : ℝ} (hm : 0 < m) (hu : m < 1) :
    Tendsto (magneticMean (green 3 0) (criticalField 3 m)) atTop (𝓝 m) := by
  have hk := green_pos (by norm_num : (2:ℝ) < 3) (show (0:ℝ) ≤ 0 from le_rfl)
  rw [critical_field_lattice]
  exact magnetization_field hk hm.le (by nlinarith)
    (mul_lt_of_lt_one_right hk (by nlinarith))

theorem dimensional_continuation (t : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ d, 0 < f d) (ha : ∀ a b, f (a+b) = f a * f b) (ho : f 1 = axis t) (d : ℝ) :
    f d = axis t ^ d := by
  have he (a b : ℝ) : log (f (a+b)) = log (f a) + log (f b) := by
    rw [ha, log_mul (hp a).ne' (hp b).ne']
  let g : ℝ →+ ℝ :=
    { toFun := fun u => log (f u)
      map_zero' := by
        have hz := he 0 0
        rw [zero_add] at hz
        exact (add_left_cancel (by simpa only [add_zero] using hz.symm :
          log (f 0) + log (f 0) = log (f 0) + 0))
      map_add' := he }
  have hg : Continuous g := hf.log (fun u => (hp u).ne')
  have h := map_real_smul g hg d (1:ℝ)
  change log (f (d * 1)) = d * log (f 1) at h
  rw [mul_one, ho, mul_comm] at h
  rw [Real.rpow_def_of_pos (axis_pos t), ← h, exp_log (hp d)]

end W35E.Spherical

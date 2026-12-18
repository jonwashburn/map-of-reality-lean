import Mathlib

noncomputable section

namespace W35D.T0101

open Real Filter Topology

def spin (n k : ℕ) : ℝ := ((k : ℝ) - ↑(n - k)) / n

def weight (J T H m : ℝ) : ℝ := (J * m ^ 2 / 2 + H * m) / T

def cost (J T H y : ℝ) : ℝ := (T * y - H) ^ 2 / (2 * J * T)

def pressure (J T H y : ℝ) : ℝ := log (exp y + exp (-y)) - cost J T H y

def partition (J T H : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), exp (n * weight J T H (spin n k)) * n.choose k

def tilt (J T H y : ℝ) (n k : ℕ) : ℝ :=
  exp (n * (y * spin n k - cost J T H y)) * n.choose k

variable {J T H y z : ℝ} {n : ℕ}

lemma tilt_sum (J T H y : ℝ) (hn : 0 < n) :
    ∑ k ∈ Finset.range (n + 1), tilt J T H y n k = exp (n * pressure J T H y) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold pressure
  rw [mul_sub, exp_sub, exp_nat_mul, exp_log (by positivity), add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  unfold tilt spin
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, mul_div_right_comm, ← exp_sub]
  congr 2
  field_simp
  ring

lemma complete_square (hJ : 0 < J) (hT : 0 < T) (H m y : ℝ) :
    weight J T H m - (y * m - cost J T H y) =
      (J * m + H - T * y) ^ 2 / (2 * J * T) := by
  unfold weight cost
  field_simp
  ring

lemma partition_lower (hJ : 0 < J) (hT : 0 < T) (H y : ℝ) (hn : 0 < n) :
    exp (n * pressure J T H y) ≤ partition J T H n := by
  rw [← tilt_sum J T H y hn]
  apply Finset.sum_le_sum
  intro k _
  unfold tilt
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_nonneg.mp
  rw [complete_square hJ hT]
  positivity

lemma partition_upper (hJ : 0 < J) (hT : 0 < T) (hn : 0 < n)
    (hm : ∀ x, pressure J T H x ≤ pressure J T H y) :
    partition J T H n ≤ ((n : ℝ) + 1) * exp (n * pressure J T H y) := by
  calc
    partition J T H n ≤ ∑ _k ∈ Finset.range (n + 1), exp (n * pressure J T H y) := by
      apply Finset.sum_le_sum
      intro k hk
      let x := (J * spin n k + H) / T
      have he : weight J T H (spin n k) = x * spin n k - cost J T H x := by
        apply sub_eq_zero.mp
        rw [complete_square hJ hT, show T * x = J * spin n k + H from
          mul_div_cancel₀ _ hT.ne', sub_self]
        simp
      rw [he]
      change tilt J T H x n k ≤ _
      calc
        _ ≤ ∑ l ∈ Finset.range (n + 1), tilt J T H x n l :=
          Finset.single_le_sum (f := tilt J T H x n) (fun i _ => by unfold tilt; positivity) hk
        _ ≤ _ := by
          rw [tilt_sum J T H x hn]
          exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm x) (by positivity))
    _ = _ := by simp

lemma correction :
    Tendsto (fun n : ℕ => log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => log (n : ℝ) / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ))
    tendsto_const_nhds (show Tendsto (fun n : ℕ => log (n : ℝ) / n + log (n : ℝ) / n)
      atTop (𝓝 0) by simpa using h.add h) ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (log_nonneg (by simp)) (by positivity)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hp : (0 : ℝ) < n := by linarith
    rw [← add_div, ← log_mul hp.ne' hp.ne']
    exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by nlinarith)) hp.le

/-- (hJ : 0 < J) (hT : 0 < T) (hm : ∀ x, pressure J T H x ≤ pressure J T H y) :
    Tendsto (fun n : ℕ => log (partition J T H n) / n) atTop (𝓝 (pressure J T H y)) -/
theorem counting_limit (hJ : 0 < J) (hT : 0 < T) (hm : ∀ x, pressure J T H x ≤ pressure J T H y) :
    Tendsto (fun n : ℕ => log (partition J T H n) / n) atTop (𝓝 (pressure J T H y)) := by
  have hu := correction.add_const (pressure J T H y)
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have h := log_le_log (exp_pos _) (partition_lower hJ hT H y hn)
    rw [log_exp, mul_comm] at h
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr h
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp := lt_of_lt_of_le (exp_pos _) (partition_lower hJ hT H y hn)
    have h := log_le_log hp (partition_upper hJ hT hn hm)
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at h
    have he := div_le_div_of_nonneg_right h (Nat.cast_nonneg n)
    rwa [add_div, mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)] at he

def field (J T y : ℝ) : ℝ := T * y - J * tanh y

def slopeM (y : ℝ) : ℝ := 1 - tanh y ^ 2

lemma sdm (x : ℝ) : HasStrictDerivAt tanh (slopeM x) x := by
  have hc := (cosh_pos x).ne'
  have hd := (hasStrictDerivAt_sinh x).div (hasStrictDerivAt_cosh x) hc
  convert hd using 1
  · exact funext tanh_eq_sinh_div_cosh
  · unfold slopeM
    rw [tanh_eq_sinh_div_cosh]
    field_simp

lemma dm (x : ℝ) : HasDerivAt tanh (slopeM x) x := (sdm x).hasDerivAt

lemma dm_pos (x : ℝ) : 0 < slopeM x := by
  have h := tanh_lt_one (-x)
  rw [tanh_neg] at h
  unfold slopeM
  nlinarith [mul_pos (sub_pos.mpr (tanh_lt_one x)) (show 0 < 1 + tanh x by linarith)]

lemma m_strict : StrictMono tanh :=
  strictMono_of_deriv_pos (fun x => (dm x).deriv.symm ▸ dm_pos x)

lemma m_pos (hy : 0 < y) : 0 < tanh y := by simpa using m_strict hy

lemma df (J T x : ℝ) : HasDerivAt (field J T) (T - J * slopeM x) x := by
  simpa [field] using ((hasDerivAt_id' x).const_mul T).sub ((dm x).const_mul J)

lemma dp (hJ : 0 < J) (hT : 0 < T) (H x : ℝ) :
    HasDerivAt (pressure J T H) ((H - field J T x) / J) x := by
  have hp := ((hasDerivAt_exp x).add ((hasDerivAt_id' x).neg.exp)).log (by
    change exp x + exp (-x) ≠ 0
    positivity)
  have hq := ((((hasDerivAt_id' x).const_mul T).sub_const H).pow 2).div_const (2 * J * T)
  convert hp.sub hq using 1
  unfold field
  simp only [Pi.add_apply, Pi.neg_apply]
  rw [tanh_eq_sinh_div_cosh, show 2 * cosh x = exp x + exp (-x) by
    linarith [sinh_add_cosh x, sinh_add_cosh (-x), sinh_neg x, cosh_neg x] |>.symm]
  have hc := cosh_pos x
  have hs := sinh_add_cosh (-x)
  rw [sinh_neg, cosh_neg] at hs
  rw [← sinh_add_cosh x, ← hs]
  field_simp
  ring

lemma f_cont (J T : ℝ) : Continuous (field J T) :=
  continuous_iff_continuousAt.mpr fun x => (df J T x).continuousAt

@[simp] lemma f_zero (J T : ℝ) : field J T 0 = 0 := by simp [field]

lemma f_strict_deriv (hJ : 0 < J) (T : ℝ) :
    StrictMonoOn (deriv (field J T)) (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [(df J T x).deriv, (df J T y).deriv]
  have hx' : 0 ≤ tanh x := by simpa using m_strict.monotone (Set.mem_Ici.mp hx)
  have hs := sq_lt_sq' (by linarith [m_strict hxy]) (m_strict hxy)
  unfold slopeM
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (sub_lt_sub_left hs 1) hJ) T

lemma f_secant (J T : ℝ) (hy : y < z) :
    ∃ c ∈ Set.Ioo y z, deriv (field J T) c = (field J T z - field J T y) / (z - y) :=
  exists_deriv_eq_slope _ hy (f_cont J T).continuousOn
    (fun x _ => (df J T x).differentiableAt.differentiableWithinAt)

lemma f_positive_slope (hJ : 0 < J) (hy : 0 < y) (hf : 0 ≤ field J T y) :
    0 < deriv (field J T) y := by
  obtain ⟨c, hc, he⟩ := f_secant J T hy
  have hcy := f_strict_deriv hJ T (Set.mem_Ici.mpr hc.1.le) (Set.mem_Ici.mpr hy.le) hc.2
  rw [he, f_zero, sub_zero, sub_zero] at hcy
  exact lt_of_le_of_lt (div_nonneg hf hy.le) hcy

lemma f_right (hJ : 0 < J) (hy : 0 ≤ y) (hf : 0 ≤ field J T y) (hz : y < z)
    (hc : y = 0 → J ≤ T) : field J T y < field J T z := by
  have h : 0 ≤ deriv (field J T) y := by
    rcases hy.eq_or_lt with he | hp
    · subst y
      rw [(df J T 0).deriv]
      simpa [slopeM] using sub_nonneg.mpr (hc rfl)
    · exact (f_positive_slope hJ hp hf).le
  obtain ⟨c, hcy, he⟩ := f_secant J T hz
  have h' := h.trans_lt (f_strict_deriv hJ T (Set.mem_Ici.mpr hy)
    (Set.mem_Ici.mpr (hy.trans hcy.1.le)) hcy.1)
  rw [he, lt_div_iff₀ (sub_pos.mpr hz), zero_mul] at h'
  exact sub_pos.mp h'

lemma f_left (hJ : 0 < J) (hz : 0 < z) (hzy : z < y) (hf : 0 ≤ field J T y) :
    field J T z < field J T y := by
  by_contra! h
  exact h.not_gt (f_right hJ hz.le (hf.trans h) hzy (fun he => (hz.ne' he).elim))

def Selected (J T H y : ℝ) : Prop := 0 ≤ y ∧ field J T y = H ∧ (y = 0 → J ≤ T)

lemma selected_unique (hJ : 0 < J) (hH : 0 ≤ H)
    (hy : Selected J T H y) (hz : Selected J T H z) : y = z := by
  rcases lt_trichotomy y z with h | h | h
  · have t := f_right hJ hy.1 (hy.2.1.symm ▸ hH) h hy.2.2
    rw [hy.2.1, hz.2.1] at t
    exact (lt_irrefl _ t).elim
  · exact h
  · have t := f_right hJ hz.1 (hz.2.1.symm ▸ hH) h hz.2.2
    rw [hy.2.1, hz.2.1] at t
    exact (lt_irrefl _ t).elim

lemma m_ratio : Tendsto (fun x => tanh x / x) (𝓝[>] 0) (𝓝 1) := by
  simpa [slopeM, smul_eq_mul, div_eq_inv_mul] using (dm 0).tendsto_slope_zero_right

lemma selected_exists (hJ : 0 < J) (hT : 0 < T) (hH : 0 ≤ H) :
    ∃ y, Selected J T H y := by
  by_cases h : H = 0 ∧ J ≤ T
  · exact ⟨0, le_rfl, by rw [f_zero, h.1], fun _ => h.2⟩
  let b := (H + J) / T
  have hb : 0 < b := by unfold b; positivity
  have hfb : H < field J T b := by
    unfold field
    rw [show T * b = H + J from mul_div_cancel₀ _ hT.ne']
    nlinarith [tanh_lt_one b]
  have ha : ∃ a ∈ Set.Ico 0 b, field J T a < H := by
    rcases hH.eq_or_lt with hz | hp
    · subst H
      have ht : T < J := lt_of_not_ge (fun ht => h ⟨rfl, ht⟩)
      have he := (m_ratio.const_mul J).eventually (eventually_gt_nhds (by simpa using ht : T < J * 1))
      obtain ⟨a, ⟨ha, hab⟩, he'⟩ := ((show ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.Ioo 0 b from
        Ioo_mem_nhdsGT hb).and he).exists
      refine ⟨a, ⟨ha.le, hab⟩, ?_⟩
      change T < J * (tanh a / a) at he'
      rw [← mul_div_assoc, lt_div_iff₀ ha] at he'
      exact sub_neg.mpr he'
    · exact ⟨0, ⟨le_rfl, hb⟩, by rwa [f_zero]⟩
  obtain ⟨a, ha, hfa⟩ := ha
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc ha.2.le (f_cont J T).continuousOn
    (show H ∈ Set.Icc (field J T a) (field J T b) from ⟨hfa.le, hfb.le⟩)
  refine ⟨y, ha.1.trans hy.1, hfy, ?_⟩
  intro he
  have hay := ha.1.antisymm (hy.1.trans_eq he)
  rw [← hay, ← he, hfy] at hfa
  exact (lt_irrefl _ hfa).elim

lemma p_cont (hJ : 0 < J) (hT : 0 < T) (H : ℝ) : Continuous (pressure J T H) :=
  continuous_iff_continuousAt.mpr fun x => (dp hJ hT H x).continuousAt

lemma p_less (hJ : 0 < J) (hT : 0 < T) (hH : 0 ≤ H)
    (hy : Selected J T H y) (hz : 0 ≤ z) (hne : z ≠ y) :
    pressure J T H z < pressure J T H y := by
  have hf : 0 ≤ field J T y := by rw [hy.2.1]; exact hH
  rcases hne.lt_or_gt with h | h
  · have hm : StrictMonoOn (pressure J T H) (Set.Icc 0 y) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (p_cont hJ hT H).continuousOn
      rw [interior_Icc]
      intro x hx
      rw [(dp hJ hT H x).deriv, ← hy.2.1]
      exact div_pos (sub_pos.mpr (f_left hJ hx.1 hx.2 hf)) hJ
    exact hm ⟨hz, h.le⟩ ⟨hy.1, le_rfl⟩ h
  · have hm : StrictAntiOn (pressure J T H) (Set.Ici y) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) (p_cont hJ hT H).continuousOn
      rw [interior_Ici]
      intro x hx
      rw [(dp hJ hT H x).deriv, ← hy.2.1]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (f_right hJ hy.1 hf hx hy.2.2)) hJ
    exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h

lemma reflection (J T H x : ℝ) : pressure J T (-H) (-x) = pressure J T H x := by
  unfold pressure cost
  rw [neg_neg, add_comm (exp (-x)) (exp x)]
  ring

lemma reflect_gap (hJ : 0 < J) (hT : 0 < T) (H x : ℝ) :
    pressure J T H x - pressure J T H (-x) = 2 * H * x / J := by
  unfold pressure cost
  rw [neg_neg, add_comm (exp (-x)) (exp x)]
  field_simp
  ring

lemma global_max (hJ : 0 < J) (hT : 0 < T) (hH : 0 ≤ H)
    (hy : Selected J T H y) (x : ℝ) : pressure J T H x ≤ pressure J T H y := by
  have hp : ∀ a : ℝ, 0 ≤ a → pressure J T H a ≤ pressure J T H y := by
    intro a ha
    by_cases he : a = y
    · exact le_of_eq (congrArg _ he)
    · exact (p_less hJ hT hH hy ha he).le
  rcases le_total 0 x with hx | hx
  · exact hp x hx
  · have hs := reflect_gap hJ hT H (-x)
    rw [neg_neg] at hs
    exact le_trans (sub_nonneg.mp (hs.symm ▸ div_nonneg
      (mul_nonneg (by positivity) (neg_nonneg.mpr hx)) hJ.le)) (hp (-x) (neg_nonneg.mpr hx))

lemma maximum_iff (hJ : 0 < J) (hT : 0 < T) (hH : 0 ≤ H) (hy : Selected J T H y) (x : ℝ) :
    (∀ z, pressure J T H z ≤ pressure J T H x) ↔ x = y ∨ (H = 0 ∧ x = -y) := by
  constructor
  · intro hm
    rcases le_or_gt 0 x with hx | hx
    · exact Or.inl (by_contra fun h => (hm y).not_gt (p_less hJ hT hH hy hx h))
    · have ha := reflect_gap hJ hT H (-x)
      rw [neg_neg] at ha
      have h0 : H = 0 := by
        by_contra hne
        have hpos : 0 < H := lt_of_le_of_ne hH (Ne.symm hne)
        have hgt : 0 < 2 * H * -x / J := div_pos (mul_pos (by positivity) (neg_pos.mpr hx)) hJ
        linarith [hm (-x)]
      right
      refine ⟨h0, ?_⟩
      have hg : -x = y := by
        by_contra hne
        have hp := p_less hJ hT hH hy (neg_pos.mpr hx).le hne
        rw [show 2 * H * -x / J = 0 by rw [h0]; ring] at ha
        linarith [hm y]
      exact neg_eq_iff_eq_neg.mp hg
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact global_max hJ hT hH hy
    · rw [show pressure J T 0 (-y) = pressure J T 0 y by simpa using reflection J T 0 y]
      exact global_max hJ hT hH hy

open Classical in
def root (J T H : ℝ) : ℝ :=
  if h : ∃ x, Selected J T H x then h.choose else 0

lemma root_spec (hJ : 0 < J) (hT : 0 < T) (hH : 0 ≤ H) : Selected J T H (root J T H) := by
  have he := selected_exists hJ hT hH
  rw [root, dif_pos he]
  exact he.choose_spec

lemma root_high (hJ : 0 < J) (h : J ≤ T) : root J T 0 = 0 :=
  selected_unique hJ le_rfl (root_spec hJ (hJ.trans_le h) le_rfl)
    ⟨le_rfl, f_zero J T, fun _ => h⟩

lemma root_low (hJ : 0 < J) (hT : 0 < T) (h : T < J) : 0 < root J T 0 := by
  have hs := root_spec hJ hT (le_refl 0)
  exact lt_of_le_of_ne hs.1 (fun he => h.not_ge (hs.2.2 he.symm))

def physicalPressure (J T H : ℝ) : ℝ := pressure J T H (root J T H)

lemma negative_maximum (hJ : 0 < J) (hT : 0 < T) (hH : H < 0) (x : ℝ) :
    (∀ z, pressure J T H z ≤ pressure J T H x) ↔ x = -root J T (-H) := by
  have hp := neg_pos.mpr hH
  have h := maximum_iff hJ hT hp.le (root_spec hJ hT hp.le) (-x)
  rw [reflection, or_iff_left (fun e => hp.ne' e.1), neg_eq_iff_eq_neg] at h
  rw [← h]
  constructor
  · intro hm z
    simpa using (show pressure J T (-H) (- -z) ≤ pressure J T H x by
      rw [reflection]
      exact hm _)
  · intro hm z
    simpa only [reflection] using hm (-z)

/-- (hJ : 0 < J) (hT : 0 < T) (H : ℝ) :
    Tendsto (fun n : ℕ => log (partition J T H n) / n) atTop (𝓝 (physicalPressure J T |H|)) -/
theorem pressure_limit (hJ : 0 < J) (hT : 0 < T) (H : ℝ) :
    Tendsto (fun n : ℕ => log (partition J T H n) / n) atTop (𝓝 (physicalPressure J T |H|)) := by
  rcases le_or_gt 0 H with hp | hp
  · rw [abs_of_nonneg hp]
    exact counting_limit hJ hT (global_max hJ hT hp (root_spec hJ hT hp))
  · rw [abs_of_neg hp, physicalPressure, ← neg_neg (root J T (-H)), reflection]
    exact counting_limit hJ hT ((negative_maximum hJ hT hp _).mpr rfl)

def m (J T H : ℝ) : ℝ := tanh (root J T H)

def axis (J T : ℝ) : ℝ := root J T 0

def susceptibility (J T : ℝ) : ℝ :=
  slopeM (axis J T) / (T - J * slopeM (axis J T))

lemma near_root (hJ : 0 < J) (hT : 0 < T) :
    Tendsto (fun H => root J T H - axis J T) (𝓝[>] 0) (𝓝[>] 0) := by
  have hy : Selected J T 0 (axis J T) := root_spec hJ hT le_rfl
  have hf : 0 ≤ field J T (axis J T) := hy.2.1.ge
  have hp : ∀ H, 0 < H → 0 < root J T H - axis J T := by
    intro H hh
    have hz := root_spec hJ hT hh.le
    apply sub_pos.mpr
    by_contra! h
    have hge := f_right (z := axis J T) hJ hz.1 (hz.2.1.symm ▸ hh.le)
    rcases h.eq_or_lt with he | hl
    · have ht := hz.2.1
      rw [he, hy.2.1] at ht
      exact hh.ne ht
    · have ht := hge hl hz.2.2
      rw [hz.2.1, hy.2.1] at ht
      exact hh.not_gt ht
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with H hH
    exact hb.trans (hp H hH)
  · intro b hb
    have hc : axis J T < b + axis J T := by linarith
    have hq := f_right hJ hy.1 hf hc hy.2.2
    rw [hy.2.1] at hq
    filter_upwards [Ioo_mem_nhdsGT hq] with H hH
    have hz := root_spec hJ hT hH.1.le
    rw [sub_lt_iff_lt_add]
    by_contra! h
    rcases h.eq_or_lt with he | hl
    · have ht := hz.2.1
      rw [← he] at ht
      exact hH.2.ne ht.symm
    · have ht := f_right hJ (hy.1.trans hc.le) hq.le hl (fun he => by linarith [hy.1])
      rw [hz.2.1] at ht
      exact hH.2.not_gt ht
  · filter_upwards [self_mem_nhdsWithin] with H hH
    exact hp H hH

lemma denom_pos (hJ : 0 < J) (hT : 0 < T) (h : T ≠ J) :
    0 < T - J * slopeM (axis J T) := by
  rcases h.lt_or_gt with ht | ht
  · have hd := f_positive_slope hJ (root_low hJ hT ht) (root_spec hJ hT (le_refl 0)).2.1.ge
    rw [(df _ _ _).deriv] at hd
    exact hd
  · simp [axis, root_high hJ ht.le, slopeM, ht]

lemma right_response (hJ : 0 < J) (hT : 0 < T) (h : T ≠ J) :
    Tendsto (fun H => (m J T H - m J T 0) / H) (𝓝[>] 0) (𝓝 (susceptibility J T)) := by
  have hd := ((dm (axis J T)).tendsto_slope_zero_right.div
    (df J T (axis J T)).tendsto_slope_zero_right (denom_pos hJ hT h).ne').comp (near_root hJ hT)
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H hH
  have hp : 0 < H := hH
  have he : root J T H - axis J T ≠ 0 := by
    intro he
    have hf := (root_spec hJ hT hp.le).2.1
    rw [sub_eq_zero.mp he, axis, (root_spec hJ hT (le_refl 0)).2.1] at hf
    exact hp.ne hf
  simp only [Function.comp_apply, Pi.div_apply, smul_eq_mul,
    show axis J T + (root J T H - axis J T) = root J T H by ring, (root_spec hJ hT hp.le).2.1]
  rw [mul_div_mul_left _ _ (inv_ne_zero he), axis, (root_spec hJ hT (le_refl 0)).2.1, sub_zero]
  rfl

lemma cubic : Tendsto (fun x => (x - tanh x) / x ^ 3) (𝓝[>] 0) (𝓝 (1 / 3 : ℝ)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t => t - tanh t) (tanh x ^ 2) x := by
    intro x
    simpa [slopeM] using (hasDerivAt_id' x).sub (dm x)
  have hg : ∀ x : ℝ, HasDerivAt (fun t => t ^ 3) (3 * x ^ 2) x := by
    intro x
    simpa using (hasDerivAt_id' x).pow 3
  apply HasDerivAt.lhopital_zero_right_on_Ioo (show (0 : ℝ) < 1 by norm_num)
    (fun x _ => hd x) (fun x _ => hg x)
  · exact fun x hx => by have := hx.1; positivity
  · simpa using (hd 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  · simpa using (hg 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  · have hl := (m_ratio.pow 2).div_const (3 : ℝ)
    rw [one_pow] at hl
    exact hl.congr' (Eventually.of_forall fun x => by rw [div_pow, div_div, mul_comm])

def temp (J y : ℝ) : ℝ := J * (tanh y / y)

lemma temp_pos (hJ : 0 < J) (hy : 0 < y) : 0 < temp J y :=
  mul_pos hJ (div_pos (m_pos hy) hy)

lemma temp_lt (hJ : 0 < J) (hy : 0 < y) : temp J y < J := by
  have hh := f_right hJ le_rfl (f_zero J J).ge hy (fun _ => le_rfl)
  rw [f_zero, field, sub_pos] at hh
  unfold temp
  rw [← mul_div_assoc, div_lt_iff₀ hy]
  exact hh

lemma temp_axis (hJ : 0 < J) (hT : 0 < T) (ht : T < J) : temp J (axis J T) = T := by
  have hp : 0 < axis J T := root_low hJ hT ht
  have he : field J T (axis J T) = 0 := (root_spec hJ hT (le_refl 0)).2.1
  rw [field, sub_eq_zero] at he
  unfold temp
  rw [← mul_div_assoc, ← he, mul_div_cancel_right₀ _ hp.ne']

lemma axis_temp (hJ : 0 < J) (hy : 0 < y) : axis J (temp J y) = y := by
  apply selected_unique hJ le_rfl (root_spec hJ (temp_pos hJ hy) le_rfl)
  refine ⟨hy.le, ?_, (fun he => (hy.ne' he).elim)⟩
  rw [field, temp, ← mul_div_assoc, div_mul_cancel₀ _ hy.ne', sub_self]

lemma temp_deriv (J : ℝ) (hy : 0 < y) :
    HasStrictDerivAt (temp J) ((J * slopeM y - temp J y) / y) y := by
  convert ((sdm y).div (hasStrictDerivAt_id y) hy.ne').const_mul J using 1
  unfold temp
  simp only [id_eq]
  field_simp

lemma axis_deriv (hJ : 0 < J) (hT : 0 < T) (ht : T < J) :
    HasDerivAt (axis J) (axis J T / (J * slopeM (axis J T) - T)) T := by
  have hp : 0 < axis J T := root_low hJ hT ht
  have he := temp_axis hJ hT ht
  have hd := temp_deriv J hp
  have hn : (J * slopeM (axis J T) - temp J (axis J T)) / axis J T ≠ 0 := by
    rw [he]
    exact div_ne_zero (sub_ne_zero.mpr (sub_pos.mp (denom_pos hJ hT ht.ne)).ne) hp.ne'
  have hi : ∀ᶠ x in 𝓝 (axis J T), axis J (temp J x) = x :=
    (eventually_gt_nhds hp).mono (fun _ hx => axis_temp hJ hx)
  have h := (hd.to_local_left_inverse hn hi).hasDerivAt
  rwa [he, inv_div] at h

lemma near_axis (hJ : 0 < J) : Tendsto (axis J) (𝓝[<] J) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro b hb
    filter_upwards [Ioo_mem_nhdsLT hJ] with T h
    exact hb.trans (root_low hJ h.1 h.2)
  · intro b hb
    filter_upwards [Ioo_mem_nhdsLT (temp_lt hJ hb)] with T ht
    have hT := (temp_pos hJ hb).trans ht.1
    have hfb : 0 < field J T b := by
      have hh := ht.1
      rw [temp, ← mul_div_assoc, div_lt_iff₀ hb] at hh
      exact sub_pos.mpr hh
    have he : field J T (axis J T) = 0 := (root_spec hJ hT (le_refl 0)).2.1
    by_contra! h
    rcases h.eq_or_lt with h | h
    · rw [← h] at he
      exact hfb.ne' he
    · have hh := f_right hJ hb.le hfb.le h (fun h0 => (hb.ne' h0).elim)
      rw [he] at hh
      exact hh.not_gt hfb
  · filter_upwards [Ioo_mem_nhdsLT hJ] with T h
    exact root_low hJ h.1 h.2

lemma zero_m (hJ : 0 < J) (ht : J ≤ T) : m J T 0 = 0 := by
  simp [m, root_high hJ ht]

lemma axis_scale (hJ : 0 < J) :
    Tendsto (fun T => (J - T) / (axis J T) ^ 2) (𝓝[<] J) (𝓝 (J / 3)) := by
  have hc := (cubic.const_mul J).comp (near_axis hJ)
  rw [← mul_div_assoc, mul_one] at hc
  refine hc.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hJ] with T hT
  have hp : 0 < axis J T := root_low hJ hT.1 hT.2
  have he := temp_axis hJ hT.1 hT.2
  simp only [Function.comp_apply]
  conv_rhs => lhs; rhs; rw [← he]
  unfold temp
  field_simp

lemma beta_sq (hJ : 0 < J) :
    Tendsto (fun T => (m J T 0) ^ 2 / (J - T)) (𝓝[<] J) (𝓝 (3 / J)) := by
  have hm := (m_ratio.comp (near_axis hJ)).pow 2
  have hc := hm.div (axis_scale hJ) (by positivity)
  rw [one_pow, one_div, inv_div] at hc
  refine hc.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hJ] with T hT
  have hp : 0 < axis J T := root_low hJ hT.1 hT.2
  change (tanh (axis J T) / axis J T) ^ 2 / ((J - T) / axis J T ^ 2) =
    tanh (axis J T) ^ 2 / (J - T)
  rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hp.ne')]

/-- (hJ : 0 < J) :
    Tendsto (fun T => m J T 0 / √(J - T)) (𝓝[<] J) (𝓝 (√(3 / J))) -/
theorem beta_half (hJ : 0 < J) :
    Tendsto (fun T => m J T 0 / √(J - T)) (𝓝[<] J) (𝓝 (√(3 / J))) := by
  refine (beta_sq hJ).sqrt.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hJ] with T hT
  have hp : 0 < m J T 0 := m_pos (root_low hJ hT.1 hT.2)
  rw [sqrt_div (sq_nonneg _), sqrt_sq hp.le]

/-- (hJ : 0 < J) :
    Tendsto (fun H => m J J H ^ 3 / H) (𝓝[>] 0) (𝓝 (3 / J)) -/
theorem delta_three (hJ : 0 < J) :
    Tendsto (fun H => m J J H ^ 3 / H) (𝓝[>] 0) (𝓝 (3 / J)) := by
  have hr : Tendsto (root J J) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa [axis, root_high hJ le_rfl] using near_root hJ hJ
  have hx := (m_ratio.pow 3).div (cubic.const_mul J) (by positivity)
  rw [one_pow, one_div, ← mul_div_assoc, mul_one, inv_div] at hx
  refine (hx.comp hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H hH
  have hp : 0 < H := hH
  have hs := root_spec hJ hJ hp.le
  have he := hs.2.1
  have hn : root J J H ≠ 0 := fun h => hp.ne (by rwa [h, f_zero] at he)
  rw [field, ← mul_sub] at he
  simp only [Function.comp_apply, m, Pi.div_apply]
  rw [div_pow, ← mul_div_assoc, he, div_div_div_cancel_right₀ (pow_ne_zero 3 hn)]

lemma high_response (hJ : 0 < J) (h : J < T) : susceptibility J T = 1 / (T - J) := by
  simp [susceptibility, slopeM, axis, root_high hJ h.le]

lemma slope_limit (hJ : 0 < J) :
    Tendsto (fun T => slopeM (axis J T)) (𝓝[<] J) (𝓝 1) := by
  have hm := (dm 0).continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp (near_axis hJ)).1
  simpa [slopeM, Function.comp_def] using (hm.pow 2).const_sub (1 : ℝ)

/-- (hJ : 0 < J) :
    Tendsto (fun T => (J - T) * susceptibility J T) (𝓝[<] J) (𝓝 (1 / 2)) ∧
    Tendsto (fun T => (T - J) * susceptibility J T) (𝓝[>] J) (𝓝 1) -/
theorem gamma_one (hJ : 0 < J) :
    Tendsto (fun T => (J - T) * susceptibility J T) (𝓝[<] J) (𝓝 (1 / 2)) ∧
    Tendsto (fun T => (T - J) * susceptibility J T) (𝓝[>] J) (𝓝 1) := by
  constructor
  · have hd := ((beta_sq hJ).const_mul J).sub_const 1
    rw [mul_div_cancel₀ _ hJ.ne', show (3 : ℝ) - 1 = 2 by norm_num] at hd
    refine ((slope_limit hJ).div hd (by norm_num)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hJ] with T hT
    have hp := sub_pos.mpr hT.2
    change slopeM (axis J T) / (J * (tanh (axis J T) ^ 2 / (J - T)) - 1) = _
    rw [show J * (tanh (axis J T) ^ 2 / (J - T)) - 1 =
      (T - J * slopeM (axis J T)) / (J - T) by unfold slopeM; field_simp; ring]
    unfold susceptibility
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    rw [high_response hJ hT, mul_div_cancel₀ _ (sub_pos.mpr hT).ne']

def energy (J T : ℝ) : ℝ := -J * (m J T 0) ^ 2 / 2

lemma low_heat (hJ : 0 < J) (hT : 0 < T) (ht : T < J) :
    HasDerivAt (energy J) (J * m J T 0 * axis J T * susceptibility J T) T := by
  have hm := (dm (axis J T)).comp T (axis_deriv hJ hT ht)
  convert (((hm.pow 2).const_mul (-J)).div_const 2) using 1
  unfold susceptibility
  change J * tanh (axis J T) * _ * _ = _
  simp only [Function.comp_apply]
  rw [show J * slopeM (axis J T) - T = -(T - J * slopeM (axis J T)) by ring, div_neg]
  ring

lemma high_heat (hJ : 0 < J) (h : J < T) :
    HasDerivAt (energy J) 0 T := by
  refine (hasDerivAt_const T (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds h] with t ht
  simp [energy, zero_m hJ ht.le]

lemma moment_scale (hJ : 0 < J) :
    Tendsto (fun T => m J T 0 * axis J T / (J - T)) (𝓝[<] J) (𝓝 (3 / J)) := by
  have hc := (m_ratio.comp (near_axis hJ)).div (axis_scale hJ) (by positivity)
  rw [one_div, inv_div] at hc
  refine hc.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hJ] with T hT
  have hp : 0 < axis J T := root_low hJ hT.1 hT.2
  have ht : 0 < J - T := sub_pos.mpr hT.2
  change (tanh (axis J T) / axis J T) / ((J - T) / axis J T ^ 2) =
    tanh (axis J T) * axis J T / (J - T)
  field_simp

/-- (hJ : 0 < J) :
    Tendsto (deriv (energy J)) (𝓝[<] J) (𝓝 (3 / 2)) ∧
    Tendsto (deriv (energy J)) (𝓝[>] J) (𝓝 0) -/
theorem specific_heat_jump (hJ : 0 < J) :
    Tendsto (deriv (energy J)) (𝓝[<] J) (𝓝 (3 / 2)) ∧
    Tendsto (deriv (energy J)) (𝓝[>] J) (𝓝 0) := by
  constructor
  · have hc := ((moment_scale hJ).const_mul J).mul (gamma_one hJ).1
    rw [mul_div_cancel₀ _ hJ.ne', show (3 : ℝ) * (1 / 2) = 3 / 2 by norm_num] at hc
    refine hc.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hJ] with T hT
    have ht : 0 < J - T := sub_pos.mpr hT.2
    rw [(low_heat hJ hT.1 hT.2).deriv]
    field_simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact (high_heat hJ hT).deriv.symm

lemma axis_smooth (hJ : 0 < J) (hT : 0 < T) (ht : T ≠ J) :
    ∃ d, HasDerivAt (axis J) d T := by
  rcases ht.lt_or_gt with h | h
  · exact ⟨_, axis_deriv hJ hT h⟩
  · refine ⟨0, (hasDerivAt_const T (0 : ℝ)).congr_of_eventuallyEq ?_⟩
    filter_upwards [eventually_gt_nhds h] with t ht'
    exact root_high hJ ht'.le

/-- (hJ : 0 < J) (hT : 0 < T) (ht : T ≠ J) :
    HasDerivAt (fun t => physicalPressure J t 0) (energy J T / T ^ 2) T -/
theorem pressure_energy (hJ : 0 < J) (hT : 0 < T) (ht : T ≠ J) :
    HasDerivAt (fun t => physicalPressure J t 0) (energy J T / T ^ 2) T := by
  obtain ⟨d, hd⟩ := axis_smooth hJ hT ht
  have hz : field J T (axis J T) = 0 := (root_spec hJ hT (le_refl 0)).2.1
  have hp := (dp hJ hT 0 (axis J T)).comp T hd
  rw [hz, sub_self, zero_div, zero_mul] at hp
  have hq := (((hasDerivAt_id' T).const_sub T).mul (hd.pow 2)).div_const (2 * J)
  have hh := hp.add hq
  rw [sub_self, zero_mul, add_zero, zero_add] at hh
  have he : energy J T / T ^ 2 = -1 * axis J T ^ 2 / (2 * J) := by
    rw [field, sub_eq_zero] at hz
    change (-J * tanh (axis J T) ^ 2 / 2) / T ^ 2 = _
    field_simp
    nlinarith only [congrArg (fun a : ℝ => a ^ 2) hz]
  rw [he]
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hT] with t h
  change pressure J t 0 (axis J t) = pressure J T 0 (axis J t) + (T - t) * axis J t ^ 2 / (2 * J)
  unfold pressure cost
  field_simp
  ring


lemma left_response (hJ : 0 < J) (hT : 0 < T) (h : T ≠ J) :
    Tendsto (fun H => (-m J T (-H) - -m J T 0) / H) (𝓝[<] 0) (𝓝 (susceptibility J T)) := by
  have hn : Tendsto Neg.neg (𝓝[<] (0 : ℝ)) (𝓝[>] 0) := by
    simpa using (tendsto_neg_nhdsLT (a := (0 : ℝ)))
  refine ((right_response hJ hT h).comp hn).congr' (Eventually.of_forall fun H => ?_)
  simp only [Function.comp_apply, div_neg, ← neg_div, neg_sub_neg]
  ring

lemma positive_field_smooth (hJ : 0 < J) (hT : 0 < T) (hp : 0 < H) :
    HasDerivAt (root J T) (T - J * slopeM (root J T H))⁻¹ H := by
  have hs := root_spec hJ hT hp.le
  have hz : 0 < root J T H := by
    refine lt_of_le_of_ne hs.1 fun he => hp.ne ?_
    have hh := hs.2.1
    rwa [← he, f_zero] at hh
  have hd : HasStrictDerivAt (field J T) (T - J * slopeM (root J T H)) (root J T H) := by
    simpa [field] using ((hasStrictDerivAt_id (root J T H)).const_mul T).sub
      ((sdm (root J T H)).const_mul J)
  have hf : 0 < field J T (root J T H) := hs.2.1.symm ▸ hp
  have hh := f_positive_slope hJ hz hf.le
  rw [(df _ _ _).deriv] at hh
  have hi : ∀ᶠ x in 𝓝 (root J T H), root J T (field J T x) = x := by
    filter_upwards [eventually_gt_nhds hz, (f_cont J T).continuousAt.eventually
      (eventually_gt_nhds hf)] with x hx hfx
    exact selected_unique hJ hfx.le (root_spec hJ hT hfx.le)
      ⟨hx.le, rfl, fun he => (hx.ne' he).elim⟩
  have h := (hd.to_local_left_inverse hh.ne' hi).hasDerivAt
  rwa [hs.2.1] at h

/-- (hJ : 0 < J) (hT : 0 < T) (hp : 0 < H) :
    HasDerivAt (physicalPressure J T) (m J T H / T) H -/
theorem pressure_moment (hJ : 0 < J) (hT : 0 < T) (hp : 0 < H) :
    HasDerivAt (physicalPressure J T) (m J T H / T) H := by
  have hr := positive_field_smooth hJ hT hp
  have he := (root_spec hJ hT hp.le).2.1
  have hx := (dp hJ hT H (root J T H)).comp H hr
  rw [he, sub_self, zero_div, zero_mul] at hx
  have hc := ((hr.const_mul T).sub_const H).pow 2
  have ht := ((hr.const_mul T).sub (hasDerivAt_id' H)).pow 2
  convert hx.add ((hc.sub ht).div_const (2 * J * T)) using 1
  · ext h
    change pressure J T h (root J T h) = pressure J T H (root J T h) +
      ((T * root J T h - H) ^ 2 - (T * root J T h - h) ^ 2) / (2 * J * T)
    unfold pressure cost
    ring
  · rw [field] at he
    have he' : T * root J T H - H = J * m J T H := by unfold m; linarith
    simp only [Pi.sub_apply, he']
    field_simp
    ring

lemma moment_continuous_right (hJ : 0 < J) (hT : 0 < T) :
    Tendsto (m J T) (𝓝[>] 0) (𝓝 (m J T 0)) := by
  have hr := (tendsto_nhdsWithin_iff.mp (near_root hJ hT)).1.add_const (axis J T)
  simp only [sub_add_cancel, zero_add] at hr
  exact (dm (axis J T)).continuousAt.tendsto.comp hr

lemma field_increment (hJ : 0 < J) (hT : 0 < T) (hp : 0 < H) (x : ℝ) :
    T * (pressure J T H x - pressure J T 0 x) / H = (T * x - H / 2) / J := by
  unfold pressure cost
  field_simp
  ring

lemma pressure_moment_zero (hJ : 0 < J) (hT : 0 < T) :
    Tendsto (fun H => T * (physicalPressure J T H - physicalPressure J T 0) / H)
      (𝓝[>] 0) (𝓝 (m J T 0)) := by
  have hr := (tendsto_nhdsWithin_iff.mp (near_root hJ hT)).1.add_const (axis J T)
  simp only [sub_add_cancel, zero_add] at hr
  have hx : Tendsto (fun H : ℝ => H / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).div_const (2 : ℝ)
  have ha := (hx.const_sub (T * axis J T)).div_const J
  have hb := ((hr.const_mul T).sub hx).div_const J
  have hz : T * axis J T / J = m J T 0 := by
    have he : field J T (axis J T) = 0 := (root_spec hJ hT (le_refl 0)).2.1
    rw [field, sub_eq_zero] at he
    rw [he, mul_div_cancel_left₀ _ hJ.ne']
    rfl
  rw [sub_zero, hz] at ha hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with H h
    have hp : 0 < H := h
    rw [← field_increment hJ hT hp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (global_max hJ hT hp.le (root_spec hJ hT hp.le) (axis J T)) _) hT.le) hp.le
  · filter_upwards [self_mem_nhdsWithin] with H h
    have hp : 0 < H := h
    rw [← field_increment hJ hT hp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (global_max hJ hT le_rfl (root_spec hJ hT le_rfl) (root J T H)) _) hT.le) hp.le

namespace Scalar

variable {Q : ℝ → ℝ} {t w : ℝ}

def free (Q : ℝ → ℝ) (t z : ℝ) : ℝ :=
  (t * z + ∫ u in (0 : ℝ)..z, Q u) / 2

def equation (Q : ℝ → ℝ) (t x : ℝ) : ℝ := x * (t + Q (x ^ 2))

lemma dfree (hc : Continuous Q) (t z : ℝ) :
    HasDerivAt (free Q t) ((t + Q z) / 2) z := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  simpa [free] using (((hasDerivAt_id' z).const_mul t).add hd).div_const 2

lemma dequilibrium (hc : Continuous Q) (t x : ℝ) :
    HasDerivAt (fun y => free Q t (y ^ 2)) (equation Q t x) x := by
  convert (dfree hc t (x ^ 2)).comp x ((hasDerivAt_id' x).pow 2) using 1
  unfold equation
  ring

lemma strict_increase (hc : Continuous Q) (hm : StrictMonoOn Q (Set.Ici 0))
    (hw : 0 ≤ w) (ht : 0 ≤ t + Q w) :
    StrictMonoOn (free Q t) (Set.Ici w) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuous_iff_continuousAt.mpr (fun x => (dfree hc t x).continuousAt)).continuousOn
  rw [interior_Ici]
  intro x hx
  have h : w < x := hx
  have he := hm (Set.mem_Ici.mpr hw) (Set.mem_Ici.mpr (hw.trans h.le)) h
  rw [(dfree hc t x).deriv]
  linarith

lemma minima (hc : Continuous Q) (hm : StrictMonoOn Q (Set.Ici 0))
    (hw : 0 ≤ w) (ht : 0 ≤ t + Q w) (hb : w = 0 ∨ t + Q w = 0) (x : ℝ) :
    (∀ y, free Q t (x ^ 2) ≤ free Q t (y ^ 2)) ↔ x ^ 2 = w := by
  have hh : ∀ z : ℝ, 0 ≤ z → z ≠ w → free Q t w < free Q t z := by
    intro z hz hn
    rcases hn.lt_or_gt with h | h
    · have he : t + Q w = 0 := hb.resolve_left (by linarith)
      have ha : StrictAntiOn (free Q t) (Set.Icc 0 w) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (continuous_iff_continuousAt.mpr (fun u => (dfree hc t u).continuousAt)).continuousOn
        rw [interior_Icc]
        intro u hu
        have hu' := hm (Set.mem_Ici.mpr hu.1.le) (Set.mem_Ici.mpr hw) hu.2
        rw [(dfree hc t u).deriv]
        linarith
      exact ha ⟨hz, h.le⟩ ⟨hw, le_rfl⟩ h
    · exact strict_increase hc hm hw ht (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h
  constructor
  · intro hg
    have hs := hg (√w)
    rw [sq_sqrt hw] at hs
    exact by_contra (fun h => hs.not_gt (hh _ (sq_nonneg x) h))
  · intro he y
    rw [he]
    by_cases h : y ^ 2 = w
    · exact le_of_eq (by rw [h])
    exact (hh _ (sq_nonneg y) h).le

lemma field_slope (hq : AnalyticAt ℝ Q (y ^ 2)) (t : ℝ) :
    HasStrictDerivAt (equation Q t) (t + Q (y ^ 2) + 2 * y ^ 2 * deriv Q (y ^ 2)) y := by
  have hd := (hq.contDiffAt (n := 1)).hasStrictDerivAt one_ne_zero
  have hs := hasStrictDerivAt_id y
  change HasStrictDerivAt Q _ ((id ^ 2 : ℝ → ℝ) y) at hd
  convert hs.mul ((hd.comp y (hs.pow 2)).const_add t) using 1
  simp only [Function.comp_apply, Pi.pow_apply, id_eq]
  ring

def entropy (Q : ℝ → ℝ) (z : ℝ) := -deriv (fun t => free Q t z) (-Q z)

lemma entropy_formula (Q : ℝ → ℝ) : entropy Q = fun z => -z / 2 := by
  ext z
  have hd := (((hasDerivAt_id' (-Q z)).mul_const z).add_const
    (∫ u in (0 : ℝ)..z, Q u)).div_const 2
  unfold entropy free
  rw [hd.deriv]
  ring

def response (Q : ℝ → ℝ) (t x : ℝ) : ℝ := (deriv (equation Q t) x)⁻¹

def heat (Q : ℝ → ℝ) (J z : ℝ) : ℝ :=
  (J - Q z) * (deriv (entropy Q) z / deriv (-Q) z)

lemma response_low (hq : AnalyticAt ℝ Q (y ^ 2)) :
    response Q (-Q (y ^ 2)) y = (2 * y ^ 2 * deriv Q (y ^ 2))⁻¹ := by
  rw [response, (field_slope hq _).hasDerivAt.deriv, neg_add_cancel, zero_add]

lemma response_high (hq : AnalyticAt ℝ Q 0) (h0 : Q 0 = 0) (ht : 0 < t) :
    t * response Q t 0 = 1 := by
  have ha : AnalyticAt ℝ Q ((0 : ℝ) ^ 2) := by simpa
  rw [response, (field_slope ha t).hasDerivAt.deriv]
  simp [h0, ht.ne']

lemma heat_eq (hq : AnalyticAt ℝ Q z) (J : ℝ) :
    heat Q J z = (J - Q z) / (2 * deriv Q z) := by
  have hp : HasDerivAt (fun x : ℝ => -x / 2) (-1 / 2) z := (hasDerivAt_id' z).neg.div_const 2
  rw [heat, entropy_formula, (hq.differentiableAt.hasDerivAt.neg).deriv, hp.deriv]
  rw [div_neg, neg_div, neg_div, neg_neg, div_div, mul_one_div]

lemma inverse_response (hq : AnalyticAt ℝ Q (y ^ 2)) (hn : deriv (equation Q t) y ≠ 0) :
    ∃ g, (∀ᶠ u in 𝓝 y, g (equation Q t u) = u) ∧
      (∀ᶠ h in 𝓝 (equation Q t y), equation Q t (g h) = h) ∧
      HasStrictDerivAt g (response Q t y) (equation Q t y) := by
  have hd := field_slope hq t
  rw [hd.hasDerivAt.deriv] at hn
  rw [response, hd.hasDerivAt.deriv]
  have he := hd.hasStrictFDerivAt_equiv hn
  exact ⟨_, he.eventually_left_inverse, he.eventually_right_inverse, hd.to_localInverse hn⟩

lemma square_right :
    Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.pow 2, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact pow_pos (show 0 < x from hx) 2

lemma first_jet (hq : AnalyticAt ℝ Q 0) (h0 : Q 0 = 0) :
    Tendsto (fun z => Q z / z) (𝓝[>] 0) (𝓝 (deriv Q 0)) := by
  simpa [h0, smul_eq_mul, div_eq_inv_mul] using
    hq.differentiableAt.hasDerivAt.tendsto_slope_zero_right

lemma heat_inverse (hq : AnalyticAt ℝ Q z) (hn : deriv Q z ≠ 0) (J : ℝ) :
    ∃ g, (∀ᶠ x in 𝓝 z, g (-Q x) = x) ∧
      (∀ᶠ t in 𝓝 (-Q z), -Q (g t) = t) ∧
      HasDerivAt (entropy Q ∘ g) (deriv (entropy Q) z / deriv (-Q) z) (-Q z) ∧
      heat Q J z = (J - Q z) * deriv (entropy Q ∘ g) (-Q z) := by
  have hd := ((hq.contDiffAt (n := 1)).hasStrictDerivAt one_ne_zero).neg
  have he := hd.hasStrictFDerivAt_equiv (neg_ne_zero.mpr hn)
  let g := hd.localInverse _ _ _ (neg_ne_zero.mpr hn)
  have hg : HasDerivAt g (-deriv Q z)⁻¹ (-Q z) := (hd.to_localInverse (neg_ne_zero.mpr hn)).hasDerivAt
  have hg0 : g (-Q z) = z := he.localInverse_apply_image
  have hs : DifferentiableAt ℝ (entropy Q) (g (-Q z)) := by
    rw [entropy_formula]
    fun_prop
  have ht := hs.hasDerivAt.comp (-Q z) hg
  rw [hg0, ← div_eq_mul_inv, ← hd.hasDerivAt.deriv] at ht
  exact ⟨g, he.eventually_left_inverse, he.eventually_right_inverse, ht,
    by rw [heat, ht.deriv]⟩

lemma second_jet (hq : AnalyticAt ℝ Q 0) (h0 : Q 0 = 0) (hz : deriv Q 0 = 0) :
    Tendsto (fun z => Q z / z ^ 2) (𝓝[>] 0) (𝓝 (deriv (deriv Q) 0 / 2)) := by
  obtain ⟨a, b, ⟨ha, hb⟩, hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hq.eventually_analyticAt
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt Q (deriv Q x) x := by
    intro x hx
    have h : AnalyticAt ℝ Q x := hi (show x ∈ Set.Ioo a b from ⟨ha.trans hx.1, hx.2⟩)
    exact h.differentiableAt.hasDerivAt
  have hs : ∀ x : ℝ, HasDerivAt (fun t => t ^ 2) (2 * x) x :=
    fun x => by simpa using (hasDerivAt_id' x).pow 2
  apply HasDerivAt.lhopital_zero_right_on_Ioo hb hd (fun x _ => hs x)
  · exact fun x hx => by have := hx.1; positivity
  · simpa [h0] using hq.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  · simpa using (hs 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  · refine ((first_jet hq.deriv hz).div_const (2 : ℝ)).congr' (Eventually.of_forall fun x => ?_)
    rw [div_div, mul_comm]

lemma ordinary_beta_delta (hq : AnalyticAt ℝ Q 0) (h0 : Q 0 = 0) (hb : 0 < deriv Q 0) :
    Tendsto (fun x => x ^ 2 / Q (x ^ 2)) (𝓝[>] 0) (𝓝 (deriv Q 0)⁻¹) ∧
    Tendsto (fun x => equation Q 0 x / x ^ 3) (𝓝[>] 0) (𝓝 (deriv Q 0)) := by
  have hs := (first_jet hq h0).comp square_right
  constructor
  · exact (hs.inv₀ hb.ne').congr' (Eventually.of_forall fun x => by simp)
  · refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hp : 0 < x := hx
    simp only [Function.comp_apply, equation, zero_add]
    field_simp

lemma ordinary_gamma (hq : AnalyticAt ℝ Q 0) (h0 : Q 0 = 0) (hb : 0 < deriv Q 0) :
    Tendsto (fun x => Q (x ^ 2) * response Q (-Q (x ^ 2)) x) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hd := (hq.deriv.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul 2
  have hh := (first_jet hq h0).div hd (by positivity)
  rw [show deriv Q 0 / (2 * deriv Q 0) = 1 / 2 by field_simp] at hh
  refine (hh.comp square_right).congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp square_right).1.eventually hq.eventually_analyticAt]
    with x hx
  rw [response_low hx]
  simp only [Function.comp_apply, Pi.div_apply]
  rw [div_div, mul_comm (x ^ 2), mul_right_comm, div_eq_mul_inv]

lemma ordinary_heat (hq : AnalyticAt ℝ Q 0) (h0 : Q 0 = 0) (hb : 0 < deriv Q 0) (J : ℝ) :
    Tendsto (heat Q J) (𝓝[>] 0) (𝓝 (J / (2 * deriv Q 0))) := by
  have hd := (hq.continuousAt.tendsto.const_sub J).div
    (hq.deriv.continuousAt.tendsto.const_mul 2) (by positivity)
  rw [h0, sub_zero] at hd
  refine (hd.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hq.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with x hx
  exact (heat_eq hx J).symm

lemma tricritical_beta_delta (hq : AnalyticAt ℝ Q 0) (h0 : Q 0 = 0)
    (hz : deriv Q 0 = 0) (hb : 0 < deriv (deriv Q) 0) :
    Tendsto (fun x => x ^ 4 / Q (x ^ 2)) (𝓝[>] 0) (𝓝 (2 / deriv (deriv Q) 0)) ∧
    Tendsto (fun x => equation Q 0 x / x ^ 5) (𝓝[>] 0) (𝓝 (deriv (deriv Q) 0 / 2)) ∧
    Tendsto (fun x => equation Q 0 x / x ^ 3) (𝓝[>] 0) (𝓝 0) := by
  have hs := (second_jet hq h0 hz).comp square_right
  refine ⟨?_, ?_, ?_⟩
  · have hi := hs.inv₀ (by positivity)
    rw [inv_div] at hi
    refine hi.congr' (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, inv_div, ← pow_mul]
  · refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hp : 0 < x := hx
    simp only [Function.comp_apply, equation, zero_add]
    field_simp
  · have hf := (first_jet hq h0).comp square_right
    rw [hz] at hf
    refine hf.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hp : 0 < x := hx
    simp only [Function.comp_apply, equation, zero_add]
    field_simp

lemma cold_branch (hc : Continuous Q) (hm : StrictMonoOn Q (Set.Ici 0)) (h0 : Q 0 = 0) :
    Tendsto (fun x => -Q (x ^ 2)) (𝓝[>] 0) (𝓝[<] 0) ∧
    ∀ x r : ℝ,
      (∀ y, free Q (-Q (x ^ 2)) (r ^ 2) ≤ free Q (-Q (x ^ 2)) (y ^ 2)) ↔ r ^ 2 = x ^ 2 := by
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht := (hc.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp square_right).1).neg
      simpa [h0, Function.comp_def] using ht
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hp : 0 < x := hx
      have hs := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (sq_nonneg x)) (pow_pos hp 2)
      rw [h0] at hs
      exact neg_lt_zero.mpr hs
  · intro x r
    exact minima hc hm (sq_nonneg x) (neg_add_cancel _).ge (Or.inr (neg_add_cancel _)) r

lemma warm_branch (hc : Continuous Q) (hm : StrictMonoOn Q (Set.Ici 0))
    (h0 : Q 0 = 0) (ht : 0 ≤ t) (x : ℝ) :
    (∀ y, free Q t (x ^ 2) ≤ free Q t (y ^ 2)) ↔ x = 0 := by
  simpa using minima hc hm (w := 0) le_rfl (t := t) (by simpa [h0])
    (Or.inl rfl) x

lemma warm_heat (hc : Continuous Q) (hm : StrictMonoOn Q (Set.Ici 0))
    (h0 : Q 0 = 0) (ht : 0 < t) (x : ℝ → ℝ)
    (hx : ∀ s, 0 < s → ∀ y, free Q s (x s ^ 2) ≤ free Q s (y ^ 2)) :
    HasDerivAt (fun s => entropy Q (x s ^ 2)) 0 t := by
  refine (hasDerivAt_const t (entropy Q 0)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ht] with s hs
  rw [(warm_branch hc hm h0 hs.le _).mp (hx s hs), zero_pow (by decide : 2 ≠ 0)]

end Scalar

end W35D.T0101

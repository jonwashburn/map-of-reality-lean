import Mathlib

-- Derive anomalous diffusion, with mean square displacement growing as a non-unit power of time, from heavy-tailed waiting times.

noncomputable section
open Finset Filter Topology
namespace W35F.T0231

-- tail n is the chance of waiting more than n ticks, so mass i is the chance of waiting i + 1.
def Clock := {q : ℕ → ℝ // q 0 = 1 ∧ Antitone q ∧ ∀ n, 0 < q n}

variable (w : Clock)

def Clock.tail : ℕ → ℝ := w.val

theorem Clock.start : w.tail 0 = 1 := w.property.1

theorem Clock.anti : Antitone w.tail := w.property.2.1

theorem Clock.pos (n : ℕ) : 0 < w.tail n := w.property.2.2 n

def mass (i : ℕ) := w.tail i - w.tail (i + 1)

theorem mass_nonneg (i : ℕ) : 0 ≤ mass w i :=
  sub_nonneg.mpr (w.anti (Nat.le_succ i))

theorem mass_partial (n : ℕ) :
    (∑ i ∈ range n, mass w i) = 1 - w.tail n := by
  induction n with
  | zero => simp [w.start]
  | succ n ih =>
    rw [sum_range_succ, ih, mass]
    ring

theorem mass_fin (n : ℕ) :
    (∑ i : Fin n, mass w i) = 1 - w.tail n := by
  rw [Fin.sum_univ_eq_sum_range (mass w), mass_partial]

def truncated (n : ℕ) := ∑ i ∈ range (n+1), w.tail i

theorem trunc_mono : Monotone (truncated w) := by
  intro i j h
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    fun k _ _ => (w.pos k).le

theorem trunc_floor (n : ℕ) : ((n : ℝ)+1) * w.tail n ≤ truncated w n := by
  calc
    _ = ∑ _i ∈ range (n+1), w.tail n := by simp
    _ ≤ _ := sum_le_sum fun i hi => w.anti (Nat.le_of_lt_succ (mem_range.mp hi))

theorem trunc_pos (n : ℕ) : 0 < truncated w n :=
  lt_of_lt_of_le (mul_pos (by positivity) (w.pos n)) (trunc_floor w n)

theorem truncated_mean (n : ℕ) :
    (∑ i ∈ range n, mass w i * ((i : ℝ)+1)) + ((n : ℝ)+1) * w.tail n =
      truncated w n := by
  unfold truncated
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ _ n, sum_range_succ _ (n + 1), ← ih, mass]
    push_cast
    ring

-- Truncating the first wait at n + 1 leaves exactly this much expected time for later waits.
theorem budget (n : ℕ) :
    (∑ i : Fin n, mass w i * ((n : ℝ) - (i.val : ℝ))) + truncated w n = (n : ℝ) + 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => mass w i * ((n : ℝ) - (i : ℝ))),
    ← truncated_mean, ← add_assoc, ← sum_add_distrib]
  have h : (∑ i ∈ range n,
      (mass w i * ((n : ℝ) - (i : ℝ)) + mass w i * ((i : ℝ)+1))) =
      (∑ i ∈ range n, mass w i) * ((n : ℝ)+1) := by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [h, mass_partial]
  ring

-- At remaining time n the first wait exceeds n, or it lasts i + 1 ticks and a fair jump renews the process.
def expect (n : ℕ) (x : ℝ) (k : ℕ) (g : ℝ → ℕ → ℝ) : ℝ :=
  w.tail n * g x k + ∑ i : Fin n, mass w i *
    ((expect (n-1-i.val) (x+1) (k+1) g + expect (n-1-i.val) (x-1) (k+1) g) / 2)
termination_by n
decreasing_by all_goals omega

def renewals (n : ℕ) : ℝ :=
  ∑ i : Fin n, mass w i * (1 + renewals (n-1-i.val))
termination_by n
decreasing_by omega

theorem expect_nonneg (n : ℕ) (x : ℝ) (k : ℕ) (g : ℝ → ℕ → ℝ)
    (hg : ∀ y j, 0 ≤ g y j) : 0 ≤ expect w n x k g := by
  induction n using Nat.strong_induction_on generalizing x k with
  | h n ih =>
    rw [expect]
    refine add_nonneg (mul_nonneg (w.pos n).le (hg _ _)) (sum_nonneg fun i _ => ?_)
    have hi : n - 1 - i.val < n := by omega
    exact mul_nonneg (mass_nonneg w i)
      (div_nonneg (add_nonneg (ih _ hi _ _) (ih _ hi _ _)) (by norm_num))

theorem walk_moment (n : ℕ) (x : ℝ) (k : ℕ) (g : ℝ → ℕ → ℝ) (d : ℝ)
    (hd : ∀ y j, (g (y+1) (j+1) + g (y-1) (j+1)) / 2 = g y j + d) :
    expect w n x k g = g x k + d * renewals w n := by
  induction n using Nat.strong_induction_on generalizing x k with
  | h n ih =>
    rw [expect, renewals, mul_sum]
    calc
      _ = w.tail n * g x k + ∑ i : Fin n, (mass w i * g x k +
          d * (mass w i * (1 + renewals w (n-1-i.val)))) := by
        congr 1
        refine sum_congr rfl fun i _ => ?_
        have hi : n - 1 - i.val < n := by omega
        rw [ih _ hi, ih _ hi]
        linear_combination mass w i * hd x k
      _ = _ := by rw [sum_add_distrib, ← sum_mul, mass_fin]; ring

theorem normalized (n : ℕ) (x : ℝ) (k : ℕ) :
    expect w n x k (fun _ _ => 1) = 1 := by
  simpa using walk_moment w n x k (fun _ _ => 1) 0 (by intros; norm_num)

theorem centered (n : ℕ) (x : ℝ) (k : ℕ) :
    expect w n x k (fun y _ => y) = x := by
  simpa using walk_moment w n x k (fun y _ => y) 0 (by intros; ring)

theorem jump_count (n : ℕ) :
    expect w n 0 0 (fun _ j => (j : ℝ)) = renewals w n := by
  simpa using walk_moment w n 0 0 (fun _ j => (j : ℝ)) 1 (by intros; push_cast; ring)

def msd (n : ℕ) := expect w n 0 0 (fun y _ => y^2)

theorem variance_renewal (n : ℕ) : msd w n = renewals w n := by
  unfold msd
  rw [walk_moment w n 0 0 (fun y _ => y^2) 1 (by intros; ring)]
  norm_num

theorem variance_count (n : ℕ) : msd w n = expect w n 0 0 (fun _ j => (j : ℝ)) := by
  rw [variance_renewal, jump_count]

theorem renewal_nonneg (n : ℕ) : 0 ≤ renewals w n := by
  rw [← jump_count]
  exact expect_nonneg _ _ _ _ _ fun _ _ => by positivity

theorem renewal_upper (n : ℕ) : 1 + renewals w n ≤ 1 / w.tail n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [renewals]
    calc
      _ ≤ 1 + ∑ i : Fin n, mass w i * (1 / w.tail n) := by
        refine add_le_add le_rfl (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
          (mass_nonneg w i))
        have hi : n - 1 - i.val < n := by omega
        exact (ih _ hi).trans (one_div_le_one_div_of_le (w.pos n) (w.anti hi.le))
      _ = _ := by
        rw [← sum_mul, mass_fin]
        have hn := w.pos n
        field_simp
        ring

theorem renewal_lower (n : ℕ) :
    (n : ℝ) + 1 ≤ truncated w n * (1 + renewals w n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [renewals, mul_add, mul_one, mul_sum, add_comm (truncated w n)]
    refine (budget w n).ge.trans (add_le_add (sum_le_sum ?_) le_rfl)
    intro i _
    have hi : n - 1 - i.val < n := by omega
    rw [mul_left_comm (truncated w n)]
    refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg w i)
    have e : (n : ℝ) - i.val = ((n - 1 - i.val : ℕ) : ℝ) + 1 := by
      rw [sub_eq_iff_eq_add]
      exact_mod_cast (show n = n - 1 - i.val + 1 + i.val by omega)
    rw [e]
    exact (ih _ hi).trans (mul_le_mul_of_nonneg_right (trunc_mono w hi.le)
      (add_nonneg zero_le_one (renewal_nonneg w _)))

variable {a c C : ℝ}

def scale (a : ℝ) (n : ℕ) := ((n : ℝ)+1)^a

theorem scale_pos (a : ℝ) (n : ℕ) : 0 < scale a n :=
  Real.rpow_pos_of_pos (by positivity) _

theorem scale_tendsto (ha : 0 < a) : Tendsto (scale a) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_atTop ha).comp h

theorem scale_complement (a : ℝ) (n : ℕ) :
    scale (1-a) n * scale a n = (n : ℝ) + 1 := by
  unfold scale
  rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]

def pareto (a : ℝ) (ha : 0 < a) : Clock := by
  refine ⟨fun n => 1 / scale a n, by simp [scale], ?_, fun n =>
    one_div_pos.mpr (scale_pos a n)⟩
  intro i j h
  exact one_div_le_one_div_of_le (scale_pos a i)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ h) ha.le)

theorem proper (ha : 0 < a)
    (h : ∀ i, w.tail i ≤ C / scale a i) : HasSum (mass w) 1 := by
  have ht : Tendsto w.tail atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (scale_tendsto ha)) (fun i => (w.pos i).le) h
  rw [hasSum_iff_tendsto_nat_of_nonneg (mass_nonneg w)]
  simpa only [mass_partial, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht

theorem step_power (ha : 0 < a) (hb : a < 1) (n : ℕ) :
    (1-a) * (1 / scale a n) ≤ scale (1-a) n - (n : ℝ)^(1-a) := by
  have hp : (0 : ℝ) < n + 1 := by positivity
  have hs : -1 ≤ -1 / ((n : ℝ)+1) := by rw [le_div_iff₀ hp]; nlinarith
  have h := rpow_one_add_le_one_add_mul_self hs (sub_nonneg.mpr hb.le)
    (sub_le_self (1:ℝ) ha.le)
  rw [show 1 + -1 / ((n : ℝ)+1) = n / ((n : ℝ)+1) by field_simp; ring,
    Real.div_rpow (by positivity) hp.le] at h
  have he : 1 / scale a n = scale (1-a) n / ((n : ℝ)+1) :=
    (div_eq_div_iff (scale_pos a n).ne' hp.ne').mpr (by rw [one_mul, scale_complement])
  rw [he]
  have hmul := (div_le_iff₀ (scale_pos (1-a) n)).mp h
  rw [div_eq_mul_inv, neg_one_mul] at hmul
  rw [div_eq_mul_inv]
  linarith only [hmul]

theorem trunc_ceiling (ha : 0 < a) (hb : a < 1) (hC : 0 < C)
    (hi : ∀ i, w.tail i ≤ C / scale a i) (n : ℕ) :
    (1-a) * truncated w n ≤ C * scale (1-a) n := by
  unfold truncated
  rw [mul_sum]
  let f : ℕ → ℝ := fun i => (i : ℝ)^(1-a)
  calc
    _ ≤ ∑ i ∈ range (n+1), C * (f (i+1) - f i) := by
      refine sum_le_sum fun i _ => ?_
      have hcast : f (i+1) = scale (1-a) i := by simp [f, scale]
      rw [hcast]
      refine (mul_le_mul_of_nonneg_left (hi i) (sub_nonneg.mpr hb.le)).trans ?_
      rw [show C / scale a i = C * (1 / scale a i) by ring, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (step_power ha hb i) hC.le
    _ = _ := by
      rw [← mul_sum, sum_range_sub]
      simp [f, scale, Real.zero_rpow (sub_pos.mpr hb).ne']

theorem heavy_tail (hb : a < 1) (hc : 0 < c) (lo : ∀ i, c / scale a i ≤ w.tail i) :
    Tendsto (truncated w) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n => c * scale (1-a) n) ?_
    ((scale_tendsto (sub_pos.mpr hb)).const_mul_atTop hc)
  intro n
  refine le_trans ?_ (trunc_floor w n)
  have hn := (div_le_iff₀ (scale_pos a n)).mp (lo n)
  calc
    _ ≤ w.tail n * scale a n * scale (1-a) n :=
      mul_le_mul_of_nonneg_right hn (scale_pos _ _).le
    _ = _ := by rw [mul_assoc, mul_comm (scale a n), scale_complement, mul_comm]

theorem all_times_upper (hc : 0 < c) (lo : ∀ i, c / scale a i ≤ w.tail i) (n : ℕ) :
    1 + msd w n ≤ scale a n / c := by
  rw [variance_renewal]
  refine (renewal_upper w n).trans ((div_le_div_iff₀ (w.pos n) hc).mpr ?_)
  rw [one_mul, mul_comm]
  exact (div_le_iff₀ (scale_pos a n)).mp (lo n)

theorem all_times_lower (ha : 0 < a) (hb : a < 1) (hC : 0 < C)
    (hi : ∀ i, w.tail i ≤ C / scale a i) (n : ℕ) :
    (1-a) / C * scale a n ≤ 1 + msd w n := by
  rw [variance_renewal]
  have h₁ := mul_le_mul_of_nonneg_left (renewal_lower w n) (sub_nonneg.mpr hb.le)
  have h₂ := mul_le_mul_of_nonneg_right (trunc_ceiling w ha hb hC hi n)
    (add_nonneg zero_le_one (renewal_nonneg w n))
  have h₃ : (1-a) * ((n : ℝ)+1) ≤ C * scale (1-a) n * (1 + renewals w n) := by
    rw [← mul_assoc] at h₁
    exact h₁.trans h₂
  rw [← scale_complement a n] at h₃
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  exact le_of_mul_le_mul_left (by linarith only [h₃]) (scale_pos (1-a) n)

theorem bounds (ha : 0 < a) (hb : a < 1) (hc : 0 < c) (hC : 0 < C)
    (lo : ∀ i, c / scale a i ≤ w.tail i) (hi : ∀ i, w.tail i ≤ C / scale a i) :
    ∀ᶠ n in atTop, ((1-a) / C / 2) * scale a n ≤ msd w n ∧ msd w n ≤ scale a n / c := by
  have ht := (scale_tendsto ha).const_mul_atTop
    (show 0 < (1-a)/C by exact div_pos (sub_pos.mpr hb) hC)
  filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hn
  have h : (2 : ℝ) ≤ (1-a)/C * scale a n := hn
  exact ⟨by linarith only [h, all_times_lower w ha hb hC hi n],
    by linarith only [all_times_upper w hc lo n]⟩

theorem expect_linear (n : ℕ) (x : ℝ) (k : ℕ) (f g : ℝ → ℕ → ℝ) (s t : ℝ) :
    expect w n x k (fun y j => s * f y j + t * g y j) =
      s * expect w n x k f + t * expect w n x k g := by
  induction n using Nat.strong_induction_on generalizing x k with
  | h n ih =>
    rw [expect, expect, expect]
    rw [mul_add s, mul_add t, mul_sum, mul_sum, add_add_add_comm, ← sum_add_distrib]
    congr 1
    · ring
    · refine sum_congr rfl fun i _ => ?_
      have hi : n - 1 - i.val < n := by omega
      rw [ih _ hi, ih _ hi]
      ring

theorem infinite_mean (hw : HasSum (mass w) 1) (ht : Tendsto (truncated w) atTop atTop) :
    ¬Summable (fun i => mass w i * ((i : ℝ)+1)) := by
  intro he
  let m := ∑' i, mass w i * ((i : ℝ)+1)
  have hw' : Tendsto w.tail atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hw.tendsto_sum_nat
    simpa only [mass_partial, sub_sub_cancel, sub_self] using h
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_gt_atTop m)).exists
  have hg : Tendsto (fun j => (∑ i ∈ range j, mass w i * ((i : ℝ)+1)) +
      ((n : ℝ)+1) * w.tail j) atTop (𝓝 m) := by
    simpa only [mul_zero, add_zero] using
      he.hasSum.tendsto_sum_nat.add (hw'.const_mul ((n : ℝ)+1))
  apply hn.not_ge
  refine ge_of_tendsto hg ?_
  filter_upwards [eventually_ge_atTop n] with j hj
  induction j, hj using Nat.le_induction with
  | base => exact (truncated_mean w n).ge
  | succ j hj ih =>
    have hterm := mul_nonneg (sub_nonneg.mpr (show (n : ℝ) ≤ j by exact_mod_cast hj))
      (mass_nonneg w j)
    rw [sum_range_succ, mass]
    rw [mass] at hterm
    linarith only [ih, hterm]

theorem power_band (ha : 0 < a) (hb : a < 1) (hc : 0 < c) (hC : 0 < C)
    (lo : ∀ i, c / scale a i ≤ w.tail i) (hi : ∀ i, w.tail i ≤ C / scale a i) :
    ∀ᶠ n : ℕ in atTop, ((1-a) / C / 2) * (n : ℝ)^a ≤ msd w n ∧
      msd w n ≤ ((2 : ℝ)^a / c) * (n : ℝ)^a := by
  filter_upwards [bounds w ha hb hc hC lo hi, eventually_ge_atTop 1] with n hn hn'
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) hn.1
    · exact Real.rpow_le_rpow (by positivity) (by simp) ha.le
    · have := sub_pos.mpr hb
      positivity
  · rw [div_mul_eq_mul_div, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact hn.2.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by linarith) ha.le) hc.le)

def exponentRead (g : ℕ → ℝ) (n : ℕ) := Real.log (g n) / Real.log n

theorem slope_power (a : ℝ) (hc : 0 < c) :
    Tendsto (exponentRead (fun n => c * (n : ℝ)^a)) atTop (𝓝 a) := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => Real.log c / Real.log n + a) atTop (𝓝 a) := by
    simpa only [zero_add] using
      ((tendsto_const_nhds (x := Real.log c)).div_atTop hl).add_const a
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := lt_trans zero_lt_one hn'
  have hne := (Real.log_pos hn').ne'
  rw [exponentRead, Real.log_mul hc.ne' (Real.rpow_pos_of_pos hp a).ne', Real.log_rpow hp]
  field_simp

theorem exponent (ha : 0 < a) (hb : a < 1) (hc : 0 < c) (hC : 0 < C)
    (lo : ∀ i, c / scale a i ≤ w.tail i) (hi : ∀ i, w.tail i ≤ C / scale a i) :
    Tendsto (exponentRead (msd w)) atTop (𝓝 a) := by
  have h₁ : 0 < (1-a) / C / 2 := by
    have := sub_pos.mpr hb
    positivity
  have h₂ : 0 < (2 : ℝ)^a / c := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (slope_power a h₁)
    (slope_power a h₂) ?_ ?_
  all_goals
    filter_upwards [power_band w ha hb hc hC lo hi, eventually_gt_atTop 1] with n hn hn'
    have hn'' : (1 : ℝ) < n := by exact_mod_cast hn'
    have hp : 0 < (1-a) / C / 2 * (n : ℝ)^a :=
      mul_pos h₁ (Real.rpow_pos_of_pos (zero_lt_one.trans hn'') _)
    apply div_le_div_of_nonneg_right _ (Real.log_pos hn'').le
  · exact Real.log_le_log hp hn.1
  · exact Real.log_le_log (hp.trans_le hn.1) hn.2

theorem anomalous_diffusion (ha : 0 < a) (hb : a < 1) :
    HasSum (mass (pareto a ha)) 1 ∧
    ¬Summable (fun i => mass (pareto a ha) i * ((i : ℝ)+1)) ∧
    (∀ n, msd (pareto a ha) n = expect (pareto a ha) n 0 0 (fun _ j => (j : ℝ))) ∧
    (∀ᶠ n : ℕ in atTop, (1-a) / 2 * (n : ℝ)^a ≤ msd (pareto a ha) n ∧
      msd (pareto a ha) n ≤ (2 : ℝ)^a * (n : ℝ)^a) ∧
    Tendsto (exponentRead (msd (pareto a ha))) atTop (𝓝 a) := by
  let w := pareto a ha
  have lo : ∀ i, 1 / scale a i ≤ w.tail i := fun _ => le_rfl
  have hi : ∀ i, w.tail i ≤ 1 / scale a i := fun _ => le_rfl
  have hw := proper w ha hi
  refine ⟨hw, infinite_mean w hw (heavy_tail w hb zero_lt_one lo), variance_count w,
    ?_, exponent w ha hb zero_lt_one zero_lt_one lo hi⟩
  simpa only [div_one] using power_band w ha hb zero_lt_one zero_lt_one lo hi

end W35F.T0231

import Mathlib

open MeasureTheory ProbabilityTheory Filter Real Finset Topology
open scoped NNReal ENNReal

noncomputable section

namespace W35B.Freezing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure REM (μ : Measure Ω) where
  k : ℕ
  hk : 1 < k
  v : ℝ≥0
  hv : 0 < v
  E : (n : ℕ) → Fin (k ^ n) → Ω → ℝ
  law : ∀ n i, μ.map (E n i) = gaussianReal 0 (n * v)
  indep : ∀ n, Pairwise fun i j => IndepFun (E n i) (E n j) μ

lemma vanish {f : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (f n) μ)
    (hn : ∀ n x, 0 ≤ f n x) (hs : Summable (fun n => ∫ x, f n x ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  have hm (n : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (f n x)) μ :=
    (hi n).aemeasurable.ennreal_ofReal
  have ht : (∫⁻ x, ∑' n, ENNReal.ofReal (f n x) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have h (n : ℕ) := ofReal_integral_eq_lintegral_ofReal (hi n)
      (Eventually.of_forall (hn n))
    simp_rw [← h]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hn n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) ht] with x hx
  have h := ENNReal.summable_toReal hx.ne
  simpa only [ENNReal.toReal_ofReal (hn _ x)] using h.tendsto_atTop_zero

namespace REM

variable (M : REM μ)

def theory (t : ℝ) : ℝ := log M.k + M.v * t ^ 2 / 2

def Z (t : ℝ) (n : ℕ) (x : Ω) : ℝ := ∑ i, exp (-t * M.E n i x)

def pressure (t : ℝ) (n : ℕ) (x : Ω) := log (M.Z t n x) / n

def weight (t : ℝ) (n : ℕ) (i : Fin (M.k ^ n)) (x : Ω) :=
  exp (-t * M.E n i x - n * M.theory t)

def total (t : ℝ) (n : ℕ) (x : Ω) := ∑ i, M.weight t n i x

def cap (r : ℝ) (n : ℕ) := exp (n * -r)

def piece (t r : ℝ) (n : ℕ) (i : Fin (M.k ^ n)) (x : Ω) :=
  min (M.weight t n i x) (cap r n)

def clip (t r : ℝ) (n : ℕ) := ∑ i, M.piece t r n i

lemma kpos : 0 < M.k := lt_trans Nat.zero_lt_one M.hk

lemma kreal : 0 < (M.k : ℝ) := by exact_mod_cast M.kpos

lemma weight_factor (t : ℝ) (n : ℕ) (i : Fin (M.k ^ n)) :
    M.weight t n i = fun x => exp (-t * M.E n i x) * exp (-(n * M.theory t)) := by
  funext x
  rw [weight, sub_eq_add_neg, exp_add]

lemma wint (t : ℝ) (n : ℕ) (i : Fin (M.k ^ n)) : Integrable (M.weight t n i) μ := by
  rw [weight_factor]
  apply Integrable.mul_const
  have h : 0 < mgf (M.E n i) μ (-t) := by
    rw [mgf_gaussianReal (M.law n i)]
    exact exp_pos _
  by_contra hn
  rw [mgf, integral_undef hn] at h
  exact lt_irrefl _ h

lemma wmean (t : ℝ) (n : ℕ) (i : Fin (M.k ^ n)) :
    (∫ x, M.weight t n i x ∂μ) = exp (-(n * log M.k)) := by
  rw [weight_factor, integral_mul_const]
  change mgf (M.E n i) μ (-t) * _ = _
  rw [mgf_gaussianReal (M.law n i), ← exp_add, theory]
  push_cast
  congr 1
  ring

lemma total_int (t : ℝ) (n : ℕ) : Integrable (M.total t n) μ :=
  integrable_finset_sum _ (fun i _ => M.wint t n i)

lemma total_mean (t : ℝ) (n : ℕ) : (∫ x, M.total t n x ∂μ) = 1 := by
  unfold total
  rw [integral_finset_sum _ (fun i _ => M.wint t n i)]
  simp only [wmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, exp_neg, exp_nat_mul, exp_log M.kreal]
  exact mul_inv_cancel₀ (pow_ne_zero _ M.kreal.ne')

lemma cap_sum {r : ℝ} (hr : 0 < r) : Summable (cap r) := by
  change Summable (fun n : ℕ => exp (n * -r))
  simpa only [exp_nat_mul] using
    (summable_geometric_of_lt_one (exp_pos (-r)).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)))

lemma gap {t : ℝ} (ht : M.v * t ^ 2 / 2 < log M.k) :
    ∃ q r : ℝ, 1 < q ∧ 0 < r ∧
      q * r = (q - 1) * (log M.k - q * M.v * t ^ 2 / 2) := by
  have h : ContinuousAt (fun q : ℝ => q * M.v * t ^ 2 / 2) 1 := by fun_prop
  have hi : ∀ᶠ q : ℝ in 𝓝[>] 1, 1 < q := self_mem_nhdsWithin
  have hj : ∀ᶠ q : ℝ in 𝓝 1, q * M.v * t ^ 2 / 2 < log M.k :=
    h.eventually (gt_mem_nhds (by simpa using ht))
  obtain ⟨q, hq, hqt⟩ := (hi.and (hj.filter_mono nhdsWithin_le_nhds)).exists
  change 1 < q at hq
  change q * M.v * t ^ 2 / 2 < log M.k at hqt
  have hq0 : 0 < q := by linarith
  exact ⟨q, _, hq, div_pos (mul_pos (sub_pos.mpr hq) (sub_pos.mpr hqt)) hq0,
    mul_div_cancel₀ _ hq0.ne'⟩

lemma tail_bound {t q r : ℝ} (hq : 1 < q)
    (hqr : q * r = (q - 1) * (log M.k - q * M.v * t ^ 2 / 2)) (n : ℕ) (x : Ω) :
    M.total t n x - M.clip t r n x ≤ cap r n * M.total (q * t) n x := by
  unfold total clip
  rw [sum_apply, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : M.weight t n i x ≤ cap r n
  · rw [piece, min_eq_left hi, sub_self]
    exact mul_nonneg (exp_pos _).le (exp_pos _).le
  refine (sub_le_self _ (le_min (exp_pos _).le (exp_pos _).le)).trans ?_
  unfold weight cap at hi ⊢
  rw [← exp_add, exp_le_exp]
  rw [exp_le_exp] at hi
  unfold theory at *
  linarith [mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr (le_of_not_ge hi)),
    congrArg (fun a : ℝ => n * a) hqr]

section SumLimit

variable [IsProbabilityMeasure μ]

lemma piece_lp (t r : ℝ) (n : ℕ) (i : Fin (M.k ^ n)) : MemLp (M.piece t r n i) 2 μ := by
  apply memLp_of_bounded (a := 0) (b := cap r n)
  · exact Eventually.of_forall fun x =>
      ⟨le_min (exp_pos _).le (exp_pos _).le, min_le_right _ _⟩
  exact ((M.wint t n i).aemeasurable.min aemeasurable_const).aestronglyMeasurable

lemma clip_lp (t r : ℝ) (n : ℕ) : MemLp (M.clip t r n) 2 μ :=
  memLp_finset_sum' _ fun i _ => M.piece_lp t r n i

lemma clip_var (t r : ℝ) (n : ℕ) : variance (M.clip t r n) μ ≤ cap r n := by
  have hI : Set.Pairwise (↑(univ : Finset (Fin (M.k ^ n)))) fun i j =>
      IndepFun (M.piece t r n i) (M.piece t r n j) μ := by
    intro i _ j _ hij
    let f : ℝ → ℝ := fun y => min (exp (-t * y - n * M.theory t)) (cap r n)
    have hf : Measurable f := by unfold f; fun_prop
    exact (M.indep n hij).comp hf hf
  unfold clip
  rw [IndepFun.variance_sum (fun i _ => M.piece_lp t r n i) hI]
  calc
    _ ≤ ∑ i, ∫ x, cap r n * M.weight t n i x ∂μ := by
      refine sum_le_sum fun i _ => (variance_le_expectation_sq (M.piece_lp t r n i).1).trans ?_
      apply integral_mono (M.piece_lp t r n i).integrable_sq ((M.wint t n i).const_mul _)
      intro x
      change (M.piece t r n i x) ^ 2 ≤ _
      rw [sq]
      exact mul_le_mul (min_le_right _ _) (min_le_left _ _)
        (le_min (exp_pos _).le (exp_pos _).le) (exp_pos _).le
    _ = cap r n := by
      simp_rw [integral_const_mul]
      rw [← mul_sum, ← integral_finset_sum _ (fun i _ => M.wint t n i)]
      exact (congrArg (cap r n * ·) (M.total_mean t n)).trans (mul_one _)

lemma fluctuation (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂μ, Tendsto (fun n => M.clip t r n x - ∫ y, M.clip t r n y ∂μ) atTop (𝓝 0) := by
  have hs := (cap_sum hr).of_nonneg_of_le
    (fun n => variance_nonneg (M.clip t r n) μ) (M.clip_var t r)
  have hm (n : ℕ) := variance_eq_integral (M.clip_lp t r n).aemeasurable
  simp_rw [hm] at hs
  have hi (n : ℕ) := ((M.clip_lp t r n).sub
    (memLp_const (∫ y, M.clip t r n y ∂μ))).integrable_sq
  filter_upwards [vanish hi (fun n x => sq_nonneg _) hs] with x hx
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [sqrt_sq_eq_abs, sqrt_zero, Pi.sub_apply, Function.comp_def] using hx.sqrt

lemma normalized {t : ℝ} (ht : M.v * t ^ 2 / 2 < log M.k) :
    ∀ᵐ x ∂μ, Tendsto (fun n => M.total t n x) atTop (𝓝 1) := by
  obtain ⟨q, r, hq, hr, hqr⟩ := M.gap ht
  let D : ℕ → Ω → ℝ := fun n x => M.total t n x - M.clip t r n x
  have hi (n : ℕ) : Integrable (D n) μ :=
    (M.total_int t n).sub ((M.clip_lp t r n).integrable one_le_two)
  have hn (n : ℕ) (x : Ω) : 0 ≤ D n x := by
    unfold D clip total
    rw [sum_apply]
    exact sub_nonneg.mpr (sum_le_sum fun i _ => min_le_left _ _)
  have hs : Summable (fun n => ∫ x, D n x ∂μ) := by
    refine (cap_sum hr).of_nonneg_of_le (fun n => integral_nonneg (hn n)) ?_
    intro n
    exact (integral_mono (hi n) ((M.total_int (q * t) n).const_mul (cap r n))
      (M.tail_bound hq hqr n)).trans_eq (by rw [integral_const_mul, total_mean, mul_one])
  filter_upwards [M.fluctuation t hr, vanish hi hn hs] with x hx hy
  have hh := ((hx.add hy).sub hs.tendsto_atTop_zero).add_const 1
  rw [zero_add, sub_zero, zero_add] at hh
  apply hh.congr
  intro n
  dsimp [D]
  rw [integral_sub (M.total_int t n) ((M.clip_lp t r n).integrable one_le_two), total_mean]
  ring

omit [IsProbabilityMeasure μ] in
lemma zpos (t : ℝ) (n : ℕ) (x : Ω) : 0 < M.Z t n x := by
  haveI : NeZero (M.k ^ n) := ⟨(pow_pos M.kpos n).ne'⟩
  exact sum_pos (fun _ _ => exp_pos _) univ_nonempty

lemma warm {t : ℝ} (ht : M.v * t ^ 2 / 2 < log M.k) :
    ∀ᵐ x ∂μ, Tendsto (fun n => M.pressure t n x) atTop (𝓝 (M.theory t)) := by
  filter_upwards [M.normalized ht] with x hx
  have h := ((hx.log one_ne_zero).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add_const (M.theory t)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hZ : M.total t n x = M.Z t n x * exp (-(n * M.theory t)) := by
    unfold total Z
    simp_rw [weight_factor, sum_mul]
  dsimp [pressure]
  rw [hZ, log_mul (M.zpos t n x).ne' (exp_pos _).ne', log_exp]
  field_simp
  ring

end SumLimit

def critical : ℝ := √(2 * log M.k / M.v)

def edge : ℝ := M.v * M.critical

def limit (t : ℝ) : ℝ := if t < M.critical then M.theory t else t * M.edge

lemma vpos : (0 : ℝ) < M.v := by exact_mod_cast M.hv

lemma entropy_pos : 0 < log M.k := log_pos (by exact_mod_cast M.hk)

lemma critical_pos : 0 < M.critical :=
  sqrt_pos.mpr (div_pos (mul_pos (by norm_num) M.entropy_pos) M.vpos)

lemma balance : M.v * M.critical ^ 2 / 2 = log M.k := by
  rw [critical, sq_sqrt (div_pos (mul_pos (by norm_num) M.entropy_pos) M.vpos).le,
    mul_div_cancel₀ _ M.vpos.ne']
  ring

lemma join : M.theory M.critical = M.critical * M.edge := by
  unfold theory edge
  linarith [M.balance]

lemma inside {t : ℝ} (ht : 0 ≤ t) (hc : t < M.critical) : M.v * t ^ 2 / 2 < log M.k := by
  rw [← M.balance]
  gcongr
  exact M.vpos

lemma labels (n : ℕ) : (univ : Finset (Fin (M.k ^ n))).Nonempty :=
  ⟨⟨0, pow_pos M.kpos n⟩, mem_univ _⟩

def ground (n : ℕ) (x : Ω) := univ.inf' (M.labels n) (fun i => M.E n i x)

def peak (n : ℕ) (x : Ω) := -(M.ground n x) / n

lemma ground_le (n : ℕ) (x : Ω) (i : Fin (M.k ^ n)) : M.ground n x ≤ M.E n i x :=
  inf'_le (fun j => M.E n j x) (mem_univ i)

lemma peak_bound (t : ℝ) (n : ℕ) (x : Ω) : t * M.peak n x ≤ M.pressure t n x := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_inf' (M.labels n) fun i => M.E n i x
  have hz : exp (-t * M.E n i x) ≤ M.Z t n x :=
    single_le_sum (f := fun j => exp (-t * M.E n j x)) (fun j _ => (exp_pos _).le) hi
  have hl := log_le_log (exp_pos _) hz
  rw [log_exp] at hl
  rw [peak, pressure, ← mul_div_assoc, ground, he, mul_neg, ← neg_mul]
  exact div_le_div_of_nonneg_right hl (by positivity)

lemma secant {s t : ℝ} (h : s ≤ t) (n : ℕ) (x : Ω) :
    M.pressure t n x ≤ M.pressure s n x + (t - s) * M.peak n x := by
  have hz : M.Z t n x ≤ M.Z s n x * exp ((t - s) * -M.ground n x) := by
    unfold Z
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← exp_add, exp_le_exp]
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (M.ground_le n x i))]
  have hl := log_le_log (M.zpos _ _ _) hz
  rw [log_mul (M.zpos _ _ _).ne' (exp_pos _).ne', log_exp] at hl
  rw [pressure, pressure, peak, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hl (by positivity)

def Good (x : Ω) : Prop :=
  ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) < M.critical →
    Tendsto (fun n => M.pressure q n x) atTop (𝓝 (M.theory q))

lemma qleft {a b : ℝ} {p : ℝ → Prop} (hab : a < b) (h : ∀ᶠ y in 𝓝 b, p y) :
    ∃ q : ℚ, a < q ∧ (q : ℝ) < b ∧ p q := by
  obtain ⟨l, u, ⟨hl, hu⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨q, hq, hb⟩ := exists_rat_btwn (max_lt hl hab)
  exact ⟨q, (max_lt_iff.mp hq).2, hb, hs ⟨(max_lt_iff.mp hq).1, hb.trans hu⟩⟩

lemma qright {a b : ℝ} {p : ℝ → Prop} (hab : a < b) (h : ∀ᶠ y in 𝓝 a, p y) :
    ∃ q : ℚ, a < q ∧ (q : ℝ) < b ∧ p q := by
  obtain ⟨l, u, ⟨hl, hu⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨q, ha, hq⟩ := exists_rat_btwn (lt_min hu hab)
  exact ⟨q, ha, (lt_min_iff.mp hq).2, hs ⟨hl.trans ha, (lt_min_iff.mp hq).1⟩⟩

lemma peak_limit {x : Ω} (hx : M.Good x) :
    Tendsto (fun n => M.peak n x) atTop (𝓝 M.edge) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨s, hs, hsc⟩ := exists_rat_btwn
      (max_lt M.critical_pos ((div_lt_iff₀ M.vpos).mpr (by simpa [edge, mul_comm] using ha)))
    obtain ⟨hs0, hsa⟩ := max_lt_iff.mp hs
    obtain ⟨t, hst, htc⟩ := exists_rat_btwn hsc
    have hvs : a < s * (M.v : ℝ) := (div_lt_iff₀ M.vpos).mp hsa
    have hvt : a < t * (M.v : ℝ) := hvs.trans (mul_lt_mul_of_pos_right hst M.vpos)
    have hlt : ((t : ℝ) - s) * a < M.theory t - M.theory s := by
      unfold theory
      linarith [mul_pos (sub_pos.mpr hst) (sub_pos.mpr hvs),
        mul_pos (sub_pos.mpr hst) (sub_pos.mpr hvt)]
    have h := (hx t (hs0.trans hst).le htc).sub (hx s hs0.le hsc)
    filter_upwards [h.eventually_const_lt hlt] with n hn
    exact lt_of_mul_lt_mul_left (hn.trans_le (sub_le_iff_le_add'.mpr
      (M.secant hst.le n x))) (sub_nonneg.mpr hst.le)
  · intro b hb
    have h : ContinuousAt (fun s => M.theory s - s * b) M.critical := by
      unfold theory
      fun_prop
    have h0 : M.theory M.critical - M.critical * b < 0 := by
      rw [M.join]
      exact sub_neg.mpr (mul_lt_mul_of_pos_left hb M.critical_pos)
    have he : ∀ᶠ s in 𝓝 M.critical, M.theory s - s * b < 0 :=
      h.eventually (gt_mem_nhds h0)
    obtain ⟨q, hq, hqc, hqb⟩ := qleft M.critical_pos he
    filter_upwards [(hx q hq.le hqc).eventually_lt_const (sub_neg.mp hqb)] with n hn
    exact lt_of_mul_lt_mul_left ((M.peak_bound q n x).trans_lt hn) hq.le

lemma cold_lower {x : Ω} (hx : M.Good x) {t : ℝ} (ht : 0 ≤ t)
    {a : ℝ} (ha : a < M.limit t) :
    ∀ᶠ n in atTop, a < M.pressure t n x := by
  have hp := M.peak_limit hx
  by_cases hc : t < M.critical
  · rw [limit, if_pos hc] at ha
    have h : ContinuousAt (fun s => M.theory s - (s - t) * M.edge) t := by
      unfold theory
      fun_prop
    have he : ∀ᶠ s in 𝓝 t, a < M.theory s - (s - t) * M.edge :=
      h.eventually (lt_mem_nhds (by simpa using ha))
    obtain ⟨q, hq, hqc, hqa⟩ := qright hc he
    have hf := (hx q (ht.trans hq.le) hqc).sub (hp.const_mul ((q : ℝ) - t))
    filter_upwards [hf.eventually_const_lt hqa] with n hn
    exact hn.trans_le (sub_le_iff_le_add.mpr (M.secant hq.le n x))
  · rw [limit, if_neg hc] at ha
    filter_upwards [(hp.const_mul t).eventually_const_lt ha] with n hn
    exact hn.trans_le (M.peak_bound t n x)

lemma cold_upper {x : Ω} (hx : M.Good x) {t : ℝ} (ht : 0 ≤ t)
    {b : ℝ} (hb : M.limit t < b) :
    ∀ᶠ n in atTop, M.pressure t n x < b := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    rw [limit, if_pos M.critical_pos] at hb
    have h := hx 0 (by simp) (by simpa using M.critical_pos)
    rw [Rat.cast_zero] at h
    exact h.eventually_lt_const hb
  let u := min t M.critical
  have hu : 0 < u := lt_min ht M.critical_pos
  have h : ContinuousAt (fun s => M.theory s + (t - s) * M.edge) u := by
    unfold theory
    fun_prop
  have hid : M.theory u + (t - u) * M.edge = M.limit t := by
    by_cases hc : t < M.critical
    · simp [u, min_eq_left hc.le, limit, hc]
    · rw [limit, if_neg hc, show u = M.critical from min_eq_right (le_of_not_gt hc), M.join]
      ring
  have he : ∀ᶠ s in 𝓝 u, M.theory s + (t - s) * M.edge < b :=
    h.eventually (gt_mem_nhds (hid.trans_lt hb))
  obtain ⟨q, hq, hqu, hqb⟩ := qleft hu he
  obtain ⟨hqt, hqc⟩ := lt_min_iff.mp hqu
  have hf := (hx q hq.le hqc).add ((M.peak_limit hx).const_mul (t - q))
  filter_upwards [hf.eventually_lt_const hqb] with n hn
  exact (M.secant hqt.le n x).trans_lt hn

lemma good_ae [IsProbabilityMeasure μ] : ∀ᵐ x ∂μ, M.Good x := by
  unfold Good
  refine ae_all_iff.mpr fun q => ae_all_iff.mpr fun hq => ae_all_iff.mpr fun hc => ?_
  exact M.warm (M.inside hq hc)

def freeEnergy (t : ℝ) (n : ℕ) (x : Ω) := -M.pressure t n x / t

def frozenCurve (t : ℝ) :=
  if t < M.critical then -M.theory t / t else -M.edge

lemma curve_join : -M.theory M.critical / M.critical = -M.edge := by
  rw [M.join, neg_div, mul_div_cancel_left₀ _ M.critical_pos.ne']

lemma strictly_warm {t : ℝ} (ht : 0 < t) (hc : t < M.critical) :
    M.frozenCurve t < -M.edge := by
  rw [frozenCurve, if_pos hc, div_lt_iff₀ ht, theory, edge, ← M.balance]
  nlinarith [mul_pos M.vpos (sq_pos_of_pos (sub_pos.mpr hc))]

lemma constant_cold {t : ℝ} (ht : M.critical ≤ t) :
    M.frozenCurve t = -M.edge := if_neg (not_lt.mpr ht)

/-- [IsProbabilityMeasure μ] : ∀ᵐ x ∂μ, Tendsto (fun n => M.ground n x / n) atTop (𝓝 (-M.edge)) ∧ (∀ t : ℝ, 0 ≤ t → Tendsto (fun n => M.pressure t n x) atTop (𝓝 (M.limit t))) ∧ ∀ t : ℝ, 0 < t → Tendsto (fun n => M.freeEnergy t n x) atTop (𝓝 (M.frozenCurve t)) -/
theorem freezing [IsProbabilityMeasure μ] :
    ∀ᵐ x ∂μ, Tendsto (fun n => M.ground n x / n) atTop (𝓝 (-M.edge)) ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun n => M.pressure t n x) atTop (𝓝 (M.limit t))) ∧
      ∀ t : ℝ, 0 < t → Tendsto (fun n => M.freeEnergy t n x) atTop (𝓝 (M.frozenCurve t)) := by
  filter_upwards [M.good_ae] with x hx
  have hp (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun n => M.pressure t n x) atTop (𝓝 (M.limit t)) :=
    tendsto_order.mpr ⟨fun _ ha => M.cold_lower hx ht ha, fun _ hb => M.cold_upper hx ht hb⟩
  refine ⟨?_, hp, ?_⟩
  · simpa only [peak, neg_div, neg_neg] using (M.peak_limit hx).neg
  · intro t ht
    have he : M.frozenCurve t = -M.limit t / t := by
      unfold frozenCurve limit
      split
      · rfl
      · rw [neg_div, mul_div_cancel_left₀ _ ht.ne']
    rw [he]
    exact (hp t ht.le).neg.div_const t

end REM
end W35B.Freezing

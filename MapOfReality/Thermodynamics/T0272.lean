import Mathlib

noncomputable section

namespace W35C.GREM

open Finset Real

abbrev Profile := ℕ → ℝ

def acc (f : Profile) (t : ℕ) : ℝ := ∑ i ∈ range t, f i

def spanSum (f : Profile) (k m : ℕ) : ℝ := acc f m - acc f k

def price (v x : Profile) (i : ℕ) := v i * (x i) ^ 2 / 2

def ratio (s v : Profile) (k m : ℕ) : ℝ :=
  spanSum s k m / spanSum v k m

def critical (s v : Profile) (k m : ℕ) : ℝ :=
  √(2 * ratio s v k m)

def clip (b : ℝ) (r : Profile) (i : ℕ) := min b (r i)

def rent (b : ℝ) (r : Profile) (i : ℕ) := max (b / r i - 1) 0

def value (s v : Profile) (b : ℝ) (x : Profile) (i : ℕ) :=
  s i + b * v i * x i - price v x i

def feasible (s v : Profile) (d : ℕ) (x : Profile) :=
  ∀ t ≤ d, acc (price v x) t ≤ acc s t

def Pos (s : Profile) (d : ℕ) := ∀ i < d, 0 < s i

inductive Pools (s v r : Profile) (d : ℕ) : ℕ → Prop
  | stop : Pools s v r d d
  | block {k m : ℕ} (lt : k < m) (le : m ≤ d)
      (bound : ∀ t, k < t → t ≤ m → ratio s v k m ≤ ratio s v k t)
      (flat : ∀ i, k ≤ i → i < m → r i = critical s v k m)
      (jump : m < d → critical s v k m < r m)
      (next : Pools s v r d m) : Pools s v r d k

variable {s v r x : Profile} {k m d : ℕ} {b : ℝ}

lemma interval (f : Profile) (h : k ≤ m) :
    spanSum f k m = ∑ i ∈ Ico k m, f i := by
  exact (sum_Ico_eq_sub _ h).symm

lemma interval_pos (hs : Pos s d) (h : k < m) (hm : m ≤ d) :
    0 < spanSum s k m := by
  rw [interval _ h.le]
  exact sum_pos (fun i hi => hs i ((mem_Ico.mp hi).2.trans_le hm))
    ⟨k, mem_Ico.mpr ⟨le_rfl, h⟩⟩

lemma crit_pos (hs : Pos s d) (hv : Pos v d) (h : k < m) (hm : m ≤ d) :
    0 < critical s v k m := by
  exact sqrt_pos_of_pos (mul_pos (by norm_num)
    (div_pos (interval_pos hs h hm) (interval_pos hv h hm)))

lemma crit_sq (hs : Pos s d) (hv : Pos v d) (h : k < m) (hm : m ≤ d) :
    critical s v k m ^ 2 = 2 * ratio s v k m :=
  sq_sqrt (mul_pos (by norm_num : (0 : ℝ) < 2)
    (div_pos (interval_pos hs h hm) (interval_pos hv h hm))).le

lemma first_pool (hs : Pos s d) (hv : Pos v d) (hk : k < d) :
    ∃ m, k < m ∧ m ≤ d ∧
      (∀ t, k < t → t ≤ m → ratio s v k m ≤ ratio s v k t) ∧
      (∀ t, m < t → t ≤ d → critical s v k m < critical s v m t) := by
  let R := ratio s v k
  obtain ⟨a, ha, hmin⟩ := exists_min_image (Ioc k d) R ⟨d, mem_Ioc.mpr ⟨hk, le_rfl⟩⟩
  let F := (Ioc k d).filter (fun i => R i = R a)
  have hF : F.Nonempty := ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  let j := F.max' hF
  obtain ⟨hj, hr⟩ := mem_filter.mp (max'_mem F hF)
  obtain ⟨hkj,hjd⟩ := mem_Ioc.mp hj
  refine ⟨j, hkj, hjd, fun t hkt htj =>
    hr.le.trans (hmin t (mem_Ioc.mpr ⟨hkt, htj.trans hjd⟩)), ?_⟩
  intro t hjt htd
  have hkt := hkj.trans hjt
  have ht : t ∈ Ioc k d := mem_Ioc.mpr ⟨hkt, htd⟩
  have hlt : R j < R t := by
    apply lt_of_le_of_ne (hr.le.trans (hmin t ht))
    intro e
    exact hjt.not_ge (le_max' F t (mem_filter.mpr ⟨ht, e.symm.trans hr⟩))
  have hp := interval_pos hv hkj hjd
  have hq := interval_pos hv hjt htd
  have hrs : R j * spanSum v k j = spanSum s k j := div_mul_cancel₀ _ hp.ne'
  have hrt := (lt_div_iff₀ (interval_pos hv hkt htd)).mp hlt
  have hlt' : ratio s v k j < ratio s v j t := by
    change R j < spanSum s j t / spanSum v j t
    rw [lt_div_iff₀ hq]
    change R j * spanSum v j t < _
    unfold spanSum at hrs hrt ⊢
    linarith
  apply lt_of_pow_lt_pow_left₀ 2 (crit_pos hs hv hjt htd).le
  rw [crit_sq hs hv hkj hjd, crit_sq hs hv hjt htd]
  linarith

lemma Pools.shift {q : Profile} (h : Pools s v r d k)
    (eq : ∀ i, k ≤ i → i < d → q i = r i) : Pools s v q d k := by
  induction h with
  | stop => exact .stop
  | @block k m h hm hr hf hj _ ih =>
    exact .block h hm hr (fun i hk hi => (eq i hk (hi.trans_le hm)).trans (hf i hk hi))
      (fun he => (hj he).trans_eq (eq m h.le he).symm)
      (ih (fun i hi => eq i (h.le.trans hi)))

theorem pooling {k : ℕ} (hs : Pos s d) (hv : Pos v d) (hk : k ≤ d) :
    ∃ q, Pools s v q d k := by
  by_cases e : k = d
  · subst k
    exact ⟨fun _ => 0, .stop⟩
  obtain ⟨m,hkm,hm,hmin,hsep⟩ := first_pool hs hv (lt_of_le_of_ne hk e)
  obtain ⟨q,hq⟩ := pooling hs hv hm
  refine ⟨fun i => if i < m then critical s v k m else q i,
    .block hkm hm hmin (fun i _ hi => if_pos hi) ?_
      (hq.shift (fun i hi _ => if_neg hi.not_gt))⟩
  intro hd
  simp only [lt_self_iff_false, if_false]
  cases hq with
  | stop => exact (lt_irrefl _ hd).elim
  | @block _ t ht htd _ hf _ _ =>
    exact (hsep t ht htd).trans_eq (hf _ le_rfl ht).symm
termination_by d - k
decreasing_by omega

lemma flat_price {t : ℕ} (h : k ≤ t) (ht : t ≤ m)
    (hf : ∀ i, k ≤ i → i < m → r i = critical s v k m) :
    spanSum (price v (clip b r)) k t =
    spanSum v k t * min b (critical s v k m) ^ 2 / 2 := by
  rw [interval _ h, interval _ h, sum_mul, Finset.sum_div]
  refine sum_congr rfl ?_
  intro i hi
  obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
  rw [price, clip, hf i hi1 (hi2.trans_le ht)]

lemma Pools.pos (hs : Pos s d) (hv : Pos v d) (h : Pools s v r d k) :
    ∀ i, k ≤ i → i < d → 0 < r i := by
  induction h with
  | stop => omega
  | @block k m h hm _ hf _ _ ih =>
    intro i hki hid
    rcases lt_or_ge i m with him|him
    · rw [hf i hki him]
      exact crit_pos hs hv h hm
    · exact ih i him hid

lemma Pools.mono (h : Pools s v r d k) :
    ∀ i, k ≤ i → i + 1 < d → r i ≤ r (i + 1) := by
  induction h with
  | stop => omega
  | @block k m h hm _ hf hj _ ih =>
    intro i hki hid
    rcases lt_or_ge i m with him|him
    · rw [hf i hki him]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt him) with hi|hi
      · exact (hf _ (by omega) hi).symm.le
      · change i + 1 = m at hi
        rw [hi] at hid ⊢
        exact (hj hid).le
    · exact ih i him hid

lemma Pools.fits (hs : Pos s d) (hv : Pos v d) (h : Pools s v r d k) (hb : 0 ≤ b) :
    ∀ t, k ≤ t → t ≤ d → spanSum (price v (clip b r)) k t ≤ spanSum s k t := by
  induction h with
  | stop =>
    intro t h₁ h₂
    simp [spanSum, le_antisymm h₁ h₂]
  | @block k m h hm hr hf _ _ ih =>
    have slight : ∀ t, k ≤ t → t ≤ m →
        spanSum (price v (clip b r)) k t ≤ spanSum s k t := by
      intro t hkt htm
      rcases hkt.eq_or_lt with he|hl
      · simp [spanSum, he]
      have hp := interval_pos hv hl (htm.trans hm)
      have hq := (le_div_iff₀ hp).mp (hr t hl htm)
      have hc := crit_pos hs hv h hm
      have hsq := pow_le_pow_left₀ (le_min hb hc.le)
        (min_le_right b (critical s v k m)) 2
      rw [crit_sq hs hv h hm] at hsq
      rw [flat_price hl.le htm hf]
      linarith [mul_le_mul_of_nonneg_left hsq hp.le]
    intro t ht htd
    rcases le_total t m with htm|hmt
    · exact slight t ht htm
    have p := slight m h.le le_rfl
    have q := ih t hmt htd
    unfold spanSum at p q ⊢
    linarith

lemma Pools.slack (hs : Pos s d) (hv : Pos v d) (h : Pools s v r d k) (b : ℝ) :
    spanSum (fun i => rent b r i * (s i - price v (clip b r) i)) k d = 0 := by
  induction h with
  | stop => simp [spanSum]
  | @block k m h hm _ hf _ _ ih =>
    have he : spanSum (fun i => rent b r i * (s i - price v (clip b r) i)) k m =
        max (b / critical s v k m - 1) 0 *
          (spanSum s k m - spanSum (price v (clip b r)) k m) := by
      rw [interval _ h.le, interval _ h.le, interval _ h.le, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl ?_
      intro i hi
      rw [rent, hf i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2]
    have hc := crit_pos hs hv h hm
    have he' : max (b / critical s v k m - 1) 0 *
          (spanSum s k m - spanSum (price v (clip b r)) k m) = 0 := by
      rcases le_total b (critical s v k m) with hbc|hcb
      · rw [max_eq_right (sub_nonpos.mpr ((div_le_one hc).mpr hbc)), zero_mul]
      · rw [flat_price h.le le_rfl hf, min_eq_right hcb, crit_sq hs hv h hm, ratio]
        have hp := interval_pos hv h hm
        field_simp
        ring
    rw [he'] at he
    unfold spanSum at he ih ⊢
    linarith

lemma weighted (w f : Profile) (A : ℝ) (hm : ∀ i, i+1 < d → w (i+1) ≤ w i)
    (ha : ∀ t ≤ d, acc f t ≤ A) :
    acc (fun i => w i * f i) d + w (d-1) * (A - acc f d) ≤ w 0 * A := by
  induction d with
  | zero => simp [acc]
  | succ d ih =>
    have ih' := ih (fun i hi => hm i (by omega)) (fun t ht => ha t (by omega))
    have hw : w d ≤ w (d - 1) := by
      cases d with
      | zero => exact le_rfl
      | succ t => exact hm t (by omega)
    have hle := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (ha d (by omega)))
    simp only [acc, sum_range_succ, Nat.add_sub_cancel] at ih' hle ⊢
    linarith

lemma rent_id {i : ℕ} (hi : 0 < r i) :
    (1 + rent b r i) * clip b r i = b := by
  unfold rent clip
  rcases le_total b (r i) with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr ((div_le_one hi).mpr h))]
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr ((one_le_div hi).mpr h))]
    field_simp
    ring

lemma rent_nonneg (b : ℝ) (r : Profile) (i : ℕ) : 0 ≤ rent b r i := le_max_right _ _

def gain (v z u : Profile) (n : ℝ) (i : ℕ) :=
  z i * u i - n * price v z i

def pressure (s v r : Profile) (b : ℝ) (d : ℕ) :=
  acc (value s v b (clip b r)) d

lemma dual {u : Profile} {n A : ℝ} (hs : Pos s d) (hv : Pos v d)
    (h : Pools s v r d 0) (hb : 0 ≤ b)
    (ha : ∀ t ≤ d, acc (gain v (clip b r) u n) t ≤ n * acc s t + A) :
    b * acc u d ≤ acc (gain v (clip b r) u n) d +
      n * (pressure s v r b d - acc s d) + rent b r 0 * A := by
  let z := clip b r
  let w := rent b r
  let f := fun i => gain v z u n i - n * s i
  have hw : ∀ i, i+1 < d → w (i+1) ≤ w i := by
    intro i hi
    exact max_le_max (sub_le_sub (div_le_div_of_nonneg_left hb
      (h.pos hs hv i (by omega) (by omega)) (h.mono i (by omega) hi)) le_rfl) le_rfl
  have hf : ∀ t ≤ d, acc f t ≤ A := by
    intro t ht
    unfold acc f
    rw [sum_sub_distrib, ← mul_sum]
    exact sub_le_iff_le_add'.mpr (ha t ht)
  have hwf : acc (fun i => w i * f i) d ≤ w 0 * A := by
    apply le_trans _ (weighted w f A hw hf)
    exact le_add_of_nonneg_right (mul_nonneg (rent_nonneg _ _ _) (sub_nonneg.mpr (hf d le_rfl)))
  have hsl : acc (fun i => w i * (s i - price v z i)) d = 0 := by
    simpa [spanSum, acc, w, z] using h.slack hs hv b
  have he : b * acc u d =
      acc (gain v z u n) d + n * (pressure s v r b d - acc s d) +
      acc (fun i => w i * f i) d + n * acc (fun i => w i * (s i - price v z i)) d := by
    unfold pressure acc
    rw [← sum_sub_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hz : (1 + w i) * z i = b := rent_id (h.pos hs hv i (by omega) (mem_range.mp hi))
    change b * u i = gain v z u n i + n * (value s v b z i - s i) +
      w i * (gain v z u n i - n * s i) + n * (w i * (s i - price v z i))
    unfold gain value price
    rw [← hz]
    ring
  rw [he, hsl, mul_zero, add_zero]
  exact add_le_add le_rfl hwf

theorem variational (hs : Pos s d) (hv : Pos v d) (h : Pools s v r d 0)
    (hb : 0 ≤ b) :
    feasible s v d (clip b r) ∧
      ∀ x, feasible s v d x → acc (value s v b x) d ≤ pressure s v r b d := by
  constructor
  · intro t ht
    simpa [spanSum, acc] using h.fits hs hv hb t (Nat.zero_le _) ht
  intro x hx
  let u := fun i => v i * x i
  have hq : ∀ t ≤ d, acc (gain v (clip b r) u 1) t ≤ acc (price v x) t := by
    intro t ht
    apply sum_le_sum
    intro i hi
    unfold gain u price
    linarith [mul_nonneg (hv i ((mem_range.mp hi).trans_le ht)).le
      (sq_nonneg (clip b r i - x i))]
  have ha : ∀ t ≤ d, acc (gain v (clip b r) u 1) t ≤ 1 * acc s t + 0 :=
    fun t ht => by simpa using (hq t ht).trans (hx t ht)
  have he : acc (value s v b x) d = acc s d + b * acc u d - acc (price v x) d := by
    unfold acc value u
    rw [sum_sub_distrib, sum_add_distrib, mul_sum]
    simp_rw [mul_assoc]
  rw [he]
  linarith [dual hs hv h hb ha, hq d le_rfl]

theorem block_value (hs : Pos s d) (hv : Pos v d) (hm : m ≤ d) (h : k < m)
    (hf : ∀ i, k ≤ i → i < m → r i = critical s v k m) (b : ℝ) :
    spanSum (value s v b (clip b r)) k m =
      if b ≤ critical s v k m then spanSum s k m + b^2 * spanSum v k m / 2
      else b * critical s v k m * spanSum v k m := by
  have he : spanSum (value s v b (clip b r)) k m =
      spanSum s k m + b * spanSum v k m * min b (critical s v k m) -
        spanSum (price v (clip b r)) k m := by
    simp only [interval _ h.le, value, sum_sub_distrib, sum_add_distrib, mul_sum, sum_mul]
    apply congrArg (· - _)
    apply congrArg (_ + ·)
    exact sum_congr rfl fun i hi => by
      rw [clip, hf i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2]
  rw [he, flat_price h.le le_rfl hf]
  split_ifs with hb
  · rw [min_eq_left hb]
    ring
  · rw [min_eq_right (le_of_not_ge hb), crit_sq hs hv h hm, ratio]
    have hp := interval_pos hv h hm
    field_simp
    ring

theorem single (s v : Profile) : Pools s v (fun _ => critical s v 0 1) 1 0 :=
  .block (Nat.zero_lt_one) le_rfl (fun t h₁ h₂ => by
    have : t = 1 := by omega
    rw [this])
    (fun _ _ _ => rfl) (by omega) .stop

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {C : ℝ} {n : ℕ}

def Mean (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) :=
  Integrable f μ ∧ ∫ w, f w ∂μ = a

lemma Mean.smul {f : Ω → ℝ} {a : ℝ} (hf : Mean μ f a) (c : ℝ) :
    Mean μ (fun w => c * f w) (c * a) :=
  ⟨hf.1.const_mul _, by rw [integral_const_mul, hf.2]⟩

lemma Mean.sum {ι : Type*} (I : Finset ι) {F : ι → Ω → ℝ} {A : ι → ℝ}
    (h : ∀ i ∈ I, Mean μ (F i) (A i)) :
    Mean μ (fun w => ∑ i ∈ I, F i w) (∑ i ∈ I, A i) :=
  ⟨integrable_finset_sum I (fun i hi => (h i hi).1), by
    rw [integral_finset_sum I (fun i hi => (h i hi).1)]
    exact sum_congr rfl fun i hi => (h i hi).2⟩

lemma Mean.add {f g : Ω → ℝ} {a c : ℝ} (hf : Mean μ f a) (hg : Mean μ g c) :
    Mean μ (fun w => f w + g w) (a + c) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

lemma Mean.sub {f g : Ω → ℝ} {a c : ℝ} (hf : Mean μ f a) (hg : Mean μ g c) :
    Mean μ (fun w => f w - g w) (a - c) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

lemma Mean.const [IsProbabilityMeasure μ] (a : ℝ) : Mean μ (fun _ => a) a :=
  ⟨integrable_const _, by simp⟩

def decay (a : ℝ) (n : ℕ) := exp (-(n : ℝ) * a)

lemma decay_sum {a : ℝ} (ha : 0 < a) : Summable (decay a) := by
  have h : exp (-a) < 1 := exp_lt_one_iff.mpr (by linarith)
  change Summable (fun n : ℕ => exp (-(n : ℝ) * a))
  simpa only [← exp_nat_mul, mul_neg, neg_mul] using
    summable_geometric_of_lt_one (exp_pos _).le h

lemma ae_eventual [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    (h : ∀ i, Mean μ (f i) (a i)) (hp : ∀ i w, 0 ≤ f i w)
    (hs : Summable a) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ w ∂μ, ∀ᶠ i in atTop, f i w < c := by
  let E := fun i => {w | c ≤ f i w}
  have hb : ∀ i, μ.real (E i) ≤ a i / c := by
    intro i
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm, ← (h i).2]
    exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hp i)) (h i).1 c
  have hss : Summable (fun i => μ.real (E i)) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hb (hs.div_const c)
  have he : (∑' i, μ (E i)) ≠ ⊤ := by
    have ht := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hss
    simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at ht
    rw [← ht]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem he] with w hw
  exact hw.mono fun i hi => lt_of_not_ge hi

def dotP (y u : Profile) (t : ℕ) := acc (fun i => y i * u i) t

def weight (v z u : Profile) (n t : ℕ) :=
  exp (acc (gain v z u n) t)

def cluster {N : ℕ} (a : Fin N → Fin N → ℕ) (i : Fin N) (t : ℕ) :=
  univ.filter (fun j => t ≤ a i j)

structure Tree (μ : Measure Ω) (s v : Profile) (d : ℕ) (C : ℝ) (n : ℕ) where
  N : ℕ
  pos : 0 < N
  X : Fin N → Ω → Profile
  overlap : Fin N → Fin N → ℕ
  depth : ∀ i j, overlap i j ≤ d
  last : ∀ i j, d ≤ overlap i j ↔ i = j
  same : ∀ i j w k, k < overlap i j → X i w k = X j w k
  upper : ∀ i t, t ≤ d → (#(cluster overlap i t) : ℝ) * exp (n * acc s t) ≤ C * N
  lower : ∀ i t, t ≤ d → (N : ℝ) ≤ C * (#(cluster overlap i t) : ℝ) * exp (n * acc s t)
  gaussian : ∀ i j a b,
    Mean μ (fun w => exp (dotP a (X i w) d + dotP b (X j w) d))
      (exp (n * (acc (price v a) d + acc (price v b) d +
        acc (fun k => v k * a k * b k) (overlap i j))))

def truncP (y : Profile) (t : ℕ) := fun i => if i < t then y i else 0

lemma truncate_acc (f : Profile) (ht : k ≤ d) :
    acc (truncP f k) d = acc f k := by
  have hF : (range d).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    omega
  unfold acc truncP
  rw [← sum_filter, hF]

lemma trunc_gain (v y u : Profile) (a : ℝ) (ht : k ≤ d) :
    acc (gain v (truncP y k) u a) d = acc (gain v y u a) k := by
  rw [← truncate_acc (gain v y u a) ht]
  apply sum_congr rfl
  intro i _
  by_cases hi : i < k <;> simp [truncP, gain, price, hi]

lemma gain_eq (v y u : Profile) (a : ℝ) (t : ℕ) :
    acc (gain v y u a) t = dotP y u t - a * acc (price v y) t := by
  simp only [acc, dotP, gain, sum_sub_distrib, mul_sum]

namespace Tree

variable (T : Tree μ s v d C n)

lemma norm_pair (i j : Fin T.N) (a b : Profile)
    (hz : ∀ k < T.overlap i j, a k = 0) :
    Mean μ (fun w => weight v a (T.X i w) n d * weight v b (T.X j w) n d) 1 := by
  have h0 : acc (fun k => v k * a k * b k) (T.overlap i j) = 0 := by
    exact sum_eq_zero fun k hk => by simp [hz k (mem_range.mp hk)]
  have h := (T.gaussian i j a b).smul
    (exp (-(n : ℝ) * (acc (price v a) d + acc (price v b) d)))
  rw [h0, add_zero, ← exp_add, neg_mul, neg_add_cancel, exp_zero] at h
  convert h using 1
  ext w
  unfold weight
  rw [← exp_add, ← exp_add, gain_eq, gain_eq]
  congr 1
  ring

lemma norm (i : Fin T.N) (z : Profile) (ht : k ≤ d) :
    Mean μ (fun w => weight v z (T.X i w) n k) 1 := by
  have h := T.norm_pair i i (fun _ => 0) (truncP z k) (by simp)
  simpa [weight, trunc_gain _ _ _ _ ht, show ∀ u : Profile,
    acc (gain v (fun _ => 0) u n) d = 0 from fun _ => by simp [acc, gain, price]] using h

lemma Npos : (0 : ℝ) < T.N := by exact_mod_cast T.pos

lemma bounds : exp (n * acc s d) ≤ C * T.N ∧ (T.N : ℝ) ≤ C * exp (n * acc s d) := by
  let i : Fin T.N := ⟨0,T.pos⟩
  have he : cluster T.overlap i d = {i} := by
    ext j
    simp [cluster, T.last, eq_comm]
  simpa [he] using And.intro (T.upper i d le_rfl) (T.lower i d le_rfl)

def part (b : ℝ) (w : Ω) := ∑ i, exp (b * acc (T.X i w) d)

def normalized (b : ℝ) (w : Ω) := log (T.part b w) / n

lemma part_pos (b : ℝ) (w : Ω) : 0 < T.part b w :=
  sum_pos (fun _ _ => exp_pos _) ⟨⟨0,T.pos⟩, mem_univ _⟩

def mass (z : Profile) (w : Ω) (t : ℕ) := ∑ i, weight v z (T.X i w) n t

def control (z : Profile) (w : Ω) := C / T.N * ∑ t ∈ range (d+1), T.mass z w t

lemma control_mean (z : Profile) :
    Mean μ (T.control z) (C * ((d : ℝ)+1)) := by
  have h : ∀ t ∈ range (d+1), Mean μ (fun w => T.mass z w t) (↑T.N) := by
    intro t ht
    have h₁ := Mean.sum univ (F := fun i w => weight v z (T.X i w) n t) (A := fun _ => 1)
      (fun i _ => T.norm i z (Nat.lt_succ_iff.mp (mem_range.mp ht)))
    simpa [mass] using h₁
  have hh := (Mean.sum _ h).smul (C / T.N)
  convert hh using 1
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hp := T.Npos
  field_simp

lemma mass_le (z : Profile) (w : Ω) (ht : k ≤ d) :
    T.mass z w k ≤ ∑ t ∈ range (d+1), T.mass z w t :=
  single_le_sum (f := T.mass z w) (fun _ _ => sum_nonneg (fun _ _ => (exp_pos _).le))
    (mem_range.mpr (Nat.lt_succ_iff.mpr ht))

lemma control_pos (z : Profile) (w : Ω) (hc : 0 < C) : 0 ≤ T.control z w :=
  mul_nonneg (div_pos hc T.Npos).le
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)

lemma prefix_bound (z : Profile) (w : Ω) (hc : 0 < C) (i : Fin T.N) (ht : k ≤ d) :
    weight v z (T.X i w) n k ≤ exp (n * acc s k) * T.control z w := by
  let a := weight v z (T.X i w) n k
  let K := cluster T.overlap i k
  have ha : 0 < a := exp_pos _
  have hp : (#K : ℝ) * a ≤ ∑ t ∈ range (d+1), T.mass z w t := by
    apply le_trans _ (T.mass_le z w ht)
    calc
      _ = ∑ _ ∈ K, a := by simp
      _ = ∑ j ∈ K, weight v z (T.X j w) n k := by
        apply sum_congr rfl
        intro j hj
        have hj' : k ≤ T.overlap i j := (mem_filter.mp hj).2
        unfold a weight
        congr 1
        apply sum_congr rfl
        intro t htk
        rw [gain, gain, T.same i j w t ((mem_range.mp htk).trans_le hj')]
      _ ≤ T.mass z w k := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => (exp_pos _).le)
  apply le_of_mul_le_mul_left _ T.Npos
  calc
    _ ≤ C * (#K : ℝ) * exp (n * acc s k) * a :=
      mul_le_mul_of_nonneg_right (T.lower i k ht) ha.le
    _ = (C * exp (n * acc s k)) * ((#K : ℝ) * a) := by ring
    _ ≤ (C * exp (n * acc s k)) * ∑ t ∈ range (d+1), T.mass z w t :=
      mul_le_mul_of_nonneg_left hp (mul_pos hc (exp_pos _)).le
    _ = _ := by
      unfold control
      have hn := T.Npos
      field_simp

lemma upper_pressure (hs : Pos s d) (hv : Pos v d) (h : Pools s v r d 0) (hb : 0 ≤ b)
    (hc : 0 < C) (hn : 0 < (n : ℝ)) (w : Ω) {a : ℝ}
    (hA : T.control (clip b r) w ≤ exp (n * a)) :
    T.normalized b w ≤ pressure s v r b d + (1 + rent b r 0) * a := by
  let z := clip b r
  let p := pressure s v r b d
  let q := (n : ℝ) * (p - acc s d) + rent b r 0 * ((n : ℝ) * a)
  have each : ∀ i, exp (b * acc (T.X i w) d) ≤ exp q * weight v z (T.X i w) n d := by
    intro i
    have ha : ∀ t ≤ d, acc (gain v z (T.X i w) n) t ≤ n * acc s t + n * a := by
      intro t ht
      rw [← exp_le_exp, exp_add]
      exact (T.prefix_bound z w hc i ht).trans (mul_le_mul_of_nonneg_left hA (exp_pos _).le)
    unfold weight
    rw [← exp_add, exp_le_exp]
    unfold q p
    linarith [dual hs hv h hb ha]
  have hm : T.mass z w d ≤ exp (n * acc s d) * T.control z w := by
    have ht := T.mass_le z w le_rfl
    refine ht.trans ?_
    let L := ∑ t ∈ range (d+1), T.mass z w t
    have hL : 0 ≤ L := sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le
    change L ≤ exp (n * acc s d) * (C / T.N * L)
    rw [← mul_assoc]
    apply le_mul_of_one_le_left hL
    rw [← mul_div_assoc, one_le_div T.Npos, mul_comm]
    exact T.bounds.2
  unfold normalized
  rw [div_le_iff₀ hn, log_le_iff_le_exp (T.part_pos b w)]
  calc
    T.part b w ≤ exp q * T.mass z w d := by
      rw [mass, mul_sum]
      exact sum_le_sum fun i _ => each i
    _ ≤ exp q * (exp (n * acc s d) * exp (n * a)) :=
      mul_le_mul_of_nonneg_left
        (hm.trans (mul_le_mul_of_nonneg_left hA (exp_pos _).le)) (exp_pos _).le
    _ = _ := by
      rw [← exp_add, ← exp_add]
      unfold q p
      congr 1
      ring

end Tree

variable {a e : ℝ}

lemma ae_upper [IsProbabilityMeasure μ] (T : ∀ n, Tree μ s v d C n)
    (hs : Pos s d) (hv : Pos v d) (h : Pools s v r d 0) (hb : 0 ≤ b) (hc : 0 < C)
    (he : 0 < e) :
    ∀ᵐ w ∂μ, ∀ᶠ n in atTop, (T n).normalized b w < pressure s v r b d + e := by
  let a := e / (2 * (1 + rent b r 0))
  let z := clip b r
  have hpos : 0 < 1 + rent b r 0 := by linarith [rent_nonneg b r 0]
  have ha : 0 < a := div_pos he (by positivity)
  have hi := ae_eventual (fun n => ((T n).control_mean z).smul (decay a n))
    (fun n w => mul_nonneg (exp_pos _).le ((T n).control_pos z w hc))
    ((decay_sum ha).mul_right _) (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hi] with w hw
  filter_upwards [hw, eventually_gt_atTop 0] with n hn hn'
  have hu : (T n).control z w ≤ exp (n * a) := by
    unfold decay at hn
    rw [neg_mul, exp_neg, inv_mul_lt_iff₀ (exp_pos _), mul_one] at hn
    exact hn.le
  refine lt_of_le_of_lt ((T n).upper_pressure hs hv h hb hc (by exact_mod_cast hn') w hu) ?_
  apply add_lt_add_right
  unfold a
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

def score (v y u q : Profile) (n d : ℕ) :=
  acc (fun i => q i * (u i - n * v i * y i)) d

def testP (y : Profile) (b : ℝ) (t : ℕ) : Profile :=
  if t = 0 then fun i => y i - b else truncP y t

def Good (v y u : Profile) (b a : ℝ) (n d : ℕ) :=
  ∀ t ≤ d, score v y u (testP y b t) n d ≤ n * a

def Interior (s v y : Profile) (a : ℝ) (d : ℕ) :=
  ∀ t, 0 < t → t ≤ d → acc (price v y) t + 2*a ≤ acc s t

lemma on_prefix {y u : Profile} (h : Good v y u b a n d) (hy : Interior s v y a d)
    (hk : 0 < k) (hd : k ≤ d) :
    weight v y u n k ≤ exp (n * acc s k) * decay a n := by
  have he : score v y u (testP y b k) n d =
      acc (gain v y u n) k - n * acc (price v y) k := by
    unfold score
    rw [testP, if_neg hk.ne', ← truncate_acc (gain v y u n) hd,
      ← truncate_acc (price v y) hd]
    unfold acc
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i < k <;> simp [truncP, gain, price, hi]
    ring
  have hm := h k hd
  rw [he] at hm
  unfold weight decay
  rw [← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (hy k hk hd) (Nat.cast_nonneg (α := ℝ) n)]

lemma on_leaf {y u : Profile} (h : Good v y u b a n d) :
    weight v y u n d * exp (n * (acc (value s v b y) d - acc s d - a)) ≤
      exp (b * acc u d) := by
  have he : score v y u (testP y b 0) n d =
      acc (gain v y u n) d + n * (acc (value s v b y) d - acc s d) - b * acc u d := by
    unfold score acc
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [testP, if_true, gain, price, value]
    ring
  have hm := h 0 (Nat.zero_le _)
  rw [he] at hm
  unfold weight
  rw [← exp_add, exp_le_exp]
  linarith

def stepSize (v q : Profile) (a : ℝ) (d : ℕ) :=
  a / (2 * (1 + |acc (price v q) d|))

def speed (v q : Profile) (a : ℝ) (d : ℕ) :=
  stepSize v q a d * a / 2

def shiftP (v y q : Profile) (a : ℝ) (d : ℕ) : Profile :=
  fun i => y i + stepSize v q a d * q i

lemma speed_pos (v q : Profile) (ha : 0 < a) (d : ℕ) : 0 < speed v q a d := by
  unfold speed stepSize
  positivity

lemma tilted {y q u : Profile} (ha : 0 < a) (h : n * a < score v y u q n d) :
    weight v y u n d ≤ decay (speed v q a d) n * weight v (shiftP v y q a d) u n d := by
  let c := stepSize v q a d
  let P := acc (price v q) d
  have hc : 0 < c := by unfold c stepSize; positivity
  have hq : c * P ≤ a / 2 := by
    have ht : c * (2 * (1 + |P|)) = a := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (le_abs_self P) hc.le]
  have hp : c * (n * a) ≤ c * score v y u q n d := (mul_le_mul_of_nonneg_left h.le hc.le)
  have hn : (n : ℝ) * c * (c * P) ≤ (n : ℝ) * c * (a / 2) :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  have he : acc (gain v (shiftP v y q a d) u n) d =
      acc (gain v y u n) d + c * score v y u q n d - (n : ℝ) * c^2 * P := by
    unfold P score acc
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold gain shiftP price c
    ring
  unfold weight decay
  rw [← exp_add, exp_le_exp, he]
  change _ ≤ -(n : ℝ) * (c * a / 2) + _
  linarith

def lost (v y u : Profile) (b a : ℝ) (n d : ℕ) :=
  ∑ t ∈ range (d+1), decay (speed v (testP y b t) a d) n *
    weight v (shiftP v y (testP y b t) a d) u n d

def err (v y : Profile) (b a : ℝ) (d n : ℕ) :=
  ∑ t ∈ range (d+1), decay (speed v (testP y b t) a d) n

lemma err_sum (v y : Profile) (b : ℝ) (ha : 0 < a) (d : ℕ) :
    Summable (err v y b a d) := by
  unfold err
  exact summable_sum fun _ _ => decay_sum (speed_pos _ _ ha _)

open Classical in
def cut (v y u : Profile) (b a : ℝ) (n d : ℕ) :=
  if Good v y u b a n d then weight v y u n d else 0

lemma cut_nn (v y u : Profile) (b a : ℝ) (n d : ℕ) : 0 ≤ cut v y u b a n d := by
  unfold cut
  split
  · exact (exp_pos _).le
  · exact le_rfl

lemma cut_le (v y u : Profile) (b a : ℝ) (n d : ℕ) :
    cut v y u b a n d ≤ weight v y u n d := by
  unfold cut
  split
  · exact le_rfl
  · exact (exp_pos _).le

lemma cut_lower (v y u : Profile) (b : ℝ) (ha : 0 < a) (n d : ℕ) :
    weight v y u n d - lost v y u b a n d ≤ cut v y u b a n d := by
  unfold cut
  split
  · exact sub_le_self _ (sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (exp_pos _).le)
  · rename_i h
    unfold Good at h
    push_neg at h
    obtain ⟨k,hk,he⟩ := h
    apply sub_nonpos.mpr
    exact (tilted ha he).trans (single_le_sum
      (f := fun t => decay (speed v (testP y b t) a d) n *
        weight v (shiftP v y (testP y b t) a d) u n d)
      (fun _ _ => mul_nonneg (exp_pos _).le (exp_pos _).le)
      (mem_range.mpr (Nat.lt_succ_iff.mpr hk)))

def suffixP (y : Profile) (t : ℕ) : Profile := fun i => if i < t then 0 else y i

lemma split_weight (v y u : Profile) (n : ℕ) (hk : k ≤ d) :
    weight v y u n d = weight v y u n k * weight v (suffixP y k) u n d := by
  unfold weight
  rw [← exp_add, ← trunc_gain v y u n hk]
  congr 1
  unfold acc
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i < k <;> simp [gain, price, truncP, suffixP, hi]

namespace Tree

variable (T : Tree μ s v d C n)

def pair (y : Profile) (i j : Fin T.N) (w : Ω) :=
  weight v (suffixP y (T.overlap i j)) (T.X i w) n d * weight v y (T.X j w) n d

def coeff (a : ℝ) (i j : Fin T.N) :=
  1 + ∑ t ∈ range (d+1), if t ≤ T.overlap i j then exp (n * acc s t) * decay a n else 0

lemma coeff_bound (a : ℝ) (i : Fin T.N) :
    ∑ j, T.coeff a i j ≤ T.N + ((d : ℝ) + 1) * (C * T.N * decay a n) := by
  unfold coeff
  rw [sum_add_distrib, sum_comm (s := univ) (t := range (d+1))]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _ ∈ range (d+1), C * T.N * decay a n := by
      refine sum_le_sum ?_
      intro t ht
      have h := mul_le_mul_of_nonneg_right (T.upper i t
        (Nat.lt_succ_iff.mp (mem_range.mp ht))) (show 0 ≤ decay a n from (exp_pos _).le)
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
      exact h
    _ = _ := by simp

lemma pair_mean (y : Profile) (i j : Fin T.N) :
    Mean μ (T.pair y i j) 1 :=
  T.norm_pair i j _ _ (fun k hk => by simp [suffixP, hk])

lemma pair_cut (y : Profile) (hy : Interior s v y a d) (i j : Fin T.N) (w : Ω) :
    cut v y (T.X i w) b a n d * cut v y (T.X j w) b a n d ≤
      T.coeff a i j * T.pair y i j w := by
  let t := T.overlap i j
  have hp : 0 ≤ T.coeff a i j - 1 := by
    unfold coeff
    rw [add_sub_cancel_left]
    apply sum_nonneg
    intro k _
    split
    · exact mul_nonneg (exp_pos _).le (exp_pos _).le
    · exact le_rfl
  have hb : cut v y (T.X i w) b a n d ≤
      T.coeff a i j * weight v (suffixP y t) (T.X i w) n d := by
    rcases Nat.eq_zero_or_pos t with ht|ht
    · apply le_trans (cut_le _ _ _ _ _ _ _)
      rw [ht, show suffixP y 0 = y by ext; simp [suffixP]]
      exact le_mul_of_one_le_left (exp_pos _).le (by linarith)
    have ht' := T.depth i j
    have he : exp (n * acc s t) * decay a n ≤ T.coeff a i j := by
      let f := fun k => if k ≤ T.overlap i j then exp (n * acc s k) * decay a n else 0
      have hf : ∀ k ∈ range (d+1), 0 ≤ f k := by
        intro k _
        unfold f
        split
        · exact mul_nonneg (exp_pos _).le (exp_pos _).le
        · exact le_rfl
      have he := single_le_sum hf (mem_range.mpr (Nat.lt_succ_iff.mpr ht'))
      change f t ≤ _ at he
      unfold f at he
      rw [if_pos (le_refl _)] at he
      exact he.trans (le_add_of_nonneg_left zero_le_one)
    unfold cut
    split
    · rename_i hg
      rw [split_weight v y (T.X i w) n ht']
      exact mul_le_mul_of_nonneg_right ((on_prefix hg hy ht ht').trans he) (exp_pos _).le
    · exact mul_nonneg (by linarith) (exp_pos _).le
  unfold pair
  rw [← mul_assoc]
  exact mul_le_mul hb (cut_le _ _ _ _ _ _ _) (cut_nn _ _ _ _ _ _ _)
    ((cut_nn _ _ _ _ _ _ _).trans hb)

def retained (y : Profile) (b a : ℝ) (w : Ω) :=
  ∑ i, cut v y (T.X i w) b a n d

def residual (y : Profile) (b a : ℝ) (w : Ω) :=
  1 - (2 / T.N) * (∑ i, (weight v y (T.X i w) n d - lost v y (T.X i w) b a n d)) +
    (1 / (T.N : ℝ)^2) * ∑ i, ∑ j, T.coeff a i j * T.pair y i j w

def expected (y : Profile) (b a : ℝ) :=
  1 - (2 / T.N) * ((T.N : ℝ) * (1 - err v y b a d n)) +
    (1 / (T.N : ℝ)^2) * ∑ i, ∑ j, T.coeff a i j

lemma residual_mean [IsProbabilityMeasure μ] (y : Profile) (b a : ℝ) :
    Mean μ (T.residual y b a) (T.expected y b a) := by
  have h₁ : Mean μ (fun w => ∑ i, (weight v y (T.X i w) n d -
      lost v y (T.X i w) b a n d)) ((T.N : ℝ) * (1 - err v y b a d n)) := by
    have h : ∀ i ∈ (univ : Finset (Fin T.N)),
        Mean μ (fun w => weight v y (T.X i w) n d - lost v y (T.X i w) b a n d)
          (1 - err v y b a d n) := by
      intro i _
      refine (T.norm i y le_rfl).sub ?_
      unfold lost err
      refine Mean.sum (range (d+1)) ?_
      intro t _
      simpa only [mul_one] using
        (T.norm i (shiftP v y (testP y b t) a d) le_rfl).smul (decay (speed v (testP y b t) a d) n)
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using Mean.sum univ h
  have h₂ : Mean μ (fun w => ∑ i, ∑ j, T.coeff a i j * T.pair y i j w)
      (∑ i, ∑ j, T.coeff a i j) := by
    refine Mean.sum univ (fun i _ => Mean.sum univ (fun j _ => ?_))
    simpa only [mul_one] using (T.pair_mean y i j).smul (T.coeff a i j)
  exact ((Mean.const 1).sub (h₁.smul _)).add (h₂.smul _)

lemma expected_le (y : Profile) (b a : ℝ) :
    T.expected y b a ≤ 2 * err v y b a d n + ((d:ℝ)+1) * C * decay a n := by
  have h := sum_le_sum (s := univ) (fun i _ => T.coeff_bound a i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold expected
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ 1 / (T.N : ℝ)^2)))
  have hp := T.Npos
  apply le_of_eq
  field_simp
  ring

lemma dominates (y : Profile) (hy : Interior s v y a d) (ha : 0 < a) (b : ℝ) (w : Ω) :
    (T.retained y b a w / T.N - 1)^2 ≤ T.residual y b a w := by
  have h₁ : (∑ i, (weight v y (T.X i w) n d - lost v y (T.X i w) b a n d)) ≤
      T.retained y b a w := sum_le_sum fun _ _ => cut_lower _ _ _ _ ha _ _
  have h₂ : (T.retained y b a w)^2 ≤ ∑ i, ∑ j, T.coeff a i j * T.pair y i j w := by
    rw [pow_two, retained, sum_mul]
    refine sum_le_sum (fun i _ => ?_)
    rw [mul_sum]
    exact sum_le_sum fun j _ => T.pair_cut y hy i j w
  unfold residual
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (2:ℝ)/T.N by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (1:ℝ)/(T.N:ℝ)^2 by positivity)
  calc
    _ = 1 - (2 / T.N) * T.retained y b a w + 1/(T.N:ℝ)^2 * T.retained y b a w ^ 2 := by ring
    _ ≤ _ := add_le_add (sub_le_sub le_rfl h₃) h₄

lemma lower_pressure (y : Profile) (hy : Interior s v y a d) (ha : 0 < a) (hc : 0 < C)
    (w : Ω) (h : T.residual y b a w < 1 / 4) :
    n * (acc (value s v b y) d - a) - log (2*C) ≤ log (T.part b w) := by
  have hh := (T.dominates y hy ha b w).trans_lt h
  have hr : (1:ℝ)/2 ≤ T.retained y b a w / T.N := by nlinarith
  have hn := (le_div_iff₀ T.Npos).mp hr
  have hp := T.bounds.1
  have hq : exp (n * acc s d) / (2*C) ≤ T.retained y b a w := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hn hc.le]
  rw [← exp_le_exp, exp_log (T.part_pos b w), exp_sub, exp_log (by positivity)]
  calc
    _ = (exp (n * acc s d) / (2*C)) *
        exp (n * (acc (value s v b y) d - acc s d - a)) := by
      rw [div_mul_eq_mul_div, ← exp_add]
      congr 2
      ring
    _ ≤ T.retained y b a w * exp (n * (acc (value s v b y) d - acc s d - a)) :=
      mul_le_mul_of_nonneg_right hq (exp_pos _).le
    _ ≤ T.part b w := by
      rw [retained, sum_mul]
      apply sum_le_sum
      intro i _
      unfold cut
      split
      · rename_i hi
        exact on_leaf hi
      · rw [zero_mul]
        exact (exp_pos _).le

end Tree

lemma approx_inside {z : Profile} (hs : Pos s d) (hv : Pos v d) (hz : feasible s v d z) (b : ℝ) (he : 0 < e) :
    ∃ y a, 0 < a ∧ Interior s v y a d ∧
      acc (value s v b z) d - e < acc (value s v b y) d - a := by
  let P := acc (value s v b z) d
  let D := P - acc s d
  have he' : 0 < e / (2*(1+|D|)) := by positivity
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min (show (0:ℝ)<1 by norm_num) he')
  obtain ⟨hd1,hd2⟩ := lt_min_iff.mp hδ'
  have hd3 : δ*D < e/2 := by
    have hi := (lt_div_iff₀ (by positivity)).mp hd2
    linarith [mul_le_mul_of_nonneg_left (le_abs_self D) hδ.le]
  let y := fun i => (1-δ) * z i
  have hcost : ∀ t ≤ d, acc (price v y) t = (1-δ)^2 * acc (price v z) t := by
    intro t _
    unfold acc
    rw [mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    unfold y price
    ring
  have hprice : ∀ t ≤ d, acc (price v y) t ≤ (1-δ) * acc s t := by
    intro t ht
    rw [hcost t ht]
    have hst : 0 ≤ acc s t := sum_nonneg fun i hi => (hs _ ((mem_range.mp hi).trans_le ht)).le
    exact (mul_le_mul_of_nonneg_left (hz t ht) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) hst)
  let L := if 0 < d then s 0 else 1
  have hL : 0 < L := by
    unfold L
    split
    · exact hs _ (by assumption)
    · exact one_pos
  let a := min (δ * L / 2) (e/2)
  refine ⟨y, a, lt_min (by positivity) (by positivity), ?_, ?_⟩
  · intro t ht hd
    have hlo : L ≤ acc s t := by
      rw [show L = s 0 from if_pos (ht.trans_le hd)]
      exact single_le_sum (f := s) (fun i hi => (hs _ ((mem_range.mp hi).trans_le hd)).le)
        (mem_range.mpr ht)
    have ha : a ≤ δ * L / 2 := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_left hlo hδ.le, hprice t hd]
  · have hobj : (1-δ) * P + δ * acc s d ≤ acc (value s v b y) d := by
      unfold P acc
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum (fun i hi => ?_)
      unfold value price y
      have hvv : 0 ≤ v i := by
        exact (hv _ (mem_range.mp hi)).le
      linarith [mul_nonneg (mul_nonneg hvv (sq_nonneg (z i)))
        (mul_nonneg hδ.le (show 0 ≤ 1-δ by linarith))]
    have ha : a ≤ e/2 := min_le_right _ _
    unfold D at hd3
    change P - e < _
    linarith

lemma ae_lower [IsProbabilityMeasure μ] (T : ∀ n, Tree μ s v d C n)
    (hs : Pos s d) (hv : Pos v d) (h : Pools s v r d 0) (hb : 0 ≤ b) (hc : 0 < C)
    (he : 0 < e) :
    ∀ᵐ w ∂μ, ∀ᶠ n in atTop, pressure s v r b d - e < (T n).normalized b w := by
  obtain ⟨y,a,ha,hy,hclose⟩ := approx_inside hs hv (variational hs hv h hb).1 b he
  have hpos : ∀ n w, 0 ≤ (T n).residual y b a w :=
    fun n w => (sq_nonneg _).trans ((T n).dominates y hy ha b w)
  have hsumm : Summable (fun n => (T n).expected y b a) := by
    have hn : ∀ n, 0 ≤ (T n).expected y b a := by
      intro n
      rw [← ((T n).residual_mean y b a).2]
      exact integral_nonneg (hpos n)
    exact Summable.of_nonneg_of_le hn (fun n => (T n).expected_le y b a)
      (((err_sum v y b ha d).mul_left 2).add
        ((decay_sum ha).mul_left (((d:ℝ)+1)*C)))
  have hl := ae_eventual (fun n => (T n).residual_mean y b a) hpos hsumm
    (show (0:ℝ) < 1 / 4 by norm_num)
  let gap := acc (value s v b y) d - a - (pressure s v r b d - e)
  have hg : 0 < gap := sub_pos.mpr hclose
  filter_upwards [hl] with w hw
  filter_upwards [hw, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (log (2*C) / gap))] with n hn hn' hlog
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hj := (T n).lower_pressure y hy ha hc w hn
  rw [Tree.normalized, lt_div_iff₀ hn0]
  have hi := (div_lt_iff₀ hg).mp hlog
  unfold gap at hi
  linarith

theorem quenched [IsProbabilityMeasure μ] (T : ∀ n, Tree μ s v d C n)
    (hs : Pos s d) (hv : Pos v d) (h : Pools s v r d 0) (hb : 0 ≤ b) (hc : 0 < C) :
    ∀ᵐ w ∂μ, Tendsto (fun n => (T n).normalized b w) atTop (𝓝 (pressure s v r b d)) := by
  let P := pressure s v r b d
  have hl : ∀ᵐ w ∂μ, ∀ i : ℕ, ∀ᶠ n in atTop,
      P - 1/((i:ℝ)+1) < (T n).normalized b w :=
    ae_all_iff.mpr (fun i => ae_lower T hs hv h hb hc (by positivity))
  have hu : ∀ᵐ w ∂μ, ∀ i : ℕ, ∀ᶠ n in atTop,
      (T n).normalized b w < P + 1/((i:ℝ)+1) :=
    ae_all_iff.mpr (fun i => ae_upper T hs hv h hb hc (by positivity))
  filter_upwards [hl,hu] with w hw₁ hw₂
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt hε
  filter_upwards [hw₁ i, hw₂ i] with n h₁ h₂
  rw [Real.dist_eq, abs_lt]
  change -ε < (T n).normalized b w - P ∧ _ < ε
  constructor <;> linarith

theorem grem [IsProbabilityMeasure μ] (T : ∀ n, Tree μ s v d C n)
    (hs : Pos s d) (hv : Pos v d) (hc : 0 < C) :
    ∃ r, Pools s v r d 0 ∧ ∀ b : ℝ, 0 ≤ b →
      feasible s v d (clip b r) ∧
      (∀ x, feasible s v d x → acc (value s v b x) d ≤ pressure s v r b d) ∧
      ∀ᵐ w ∂μ, Tendsto (fun n => (T n).normalized b w) atTop (𝓝 (pressure s v r b d)) := by
  obtain ⟨r,h⟩ := pooling hs hv (Nat.zero_le d)
  exact ⟨r, h, fun b hb => ⟨(variational hs hv h hb).1, (variational hs hv h hb).2,
    quenched T hs hv h hb hc⟩⟩

open ProbabilityTheory

def width (s : Profile) (n t : ℕ) : ℕ :=
  ∏ i ∈ range t, ⌈exp (n * s i)⌉₊

lemma width_pos (s : Profile) (n t : ℕ) : 0 < width s n t :=
  prod_pos fun _ _ => Nat.ceil_pos.mpr (exp_pos _)

lemma width_dvd (s : Profile) (n : ℕ) (ht : k ≤ d) : width s n k ∣ width s n d :=
  prod_dvd_prod_of_subset _ _ _ (range_mono ht)

lemma width_bounds (hs : Pos s d) (n : ℕ) (hk : k ≤ d) :
    exp (n * acc s k) ≤ (width s n k : ℝ) ∧
    (width s n k : ℝ) ≤ 2^d * exp (n * acc s k) := by
  rw [acc, width, mul_sum, exp_sum, Nat.cast_prod]
  constructor
  · exact prod_le_prod (fun _ _ => (exp_pos _).le) (fun _ _ => Nat.le_ceil _)
  calc
    _ ≤ ∏ i ∈ range k, 2 * exp (n * s i) := by
      apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
      intro i hi
      have h := (one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg n)
        (hs i ((mem_range.mp hi).trans_le hk)).le))
      linarith [Nat.ceil_lt_add_one (exp_pos (n * s i)).le]
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const, card_range]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
        (prod_nonneg fun _ _ => (exp_pos _).le)

def agreements (s : Profile) (n d i j : ℕ) :=
  (range (d+1)).filter (fun t => i % width s n t = j % width s n t)

lemma root_mem (s : Profile) (n d i j : ℕ) : 0 ∈ agreements s n d i j := by
  simp [agreements, width, Nat.mod_one]

def shared (s : Profile) (n d i j : ℕ) :=
  (agreements s n d i j).max' ⟨0,root_mem s n d i j⟩

lemma shared_spec (s : Profile) (n d i j : ℕ) :
    shared s n d i j ≤ d ∧
    i % width s n (shared s n d i j) = j % width s n (shared s n d i j) := by
  have h := mem_filter.mp (max'_mem _ ⟨0,root_mem s n d i j⟩)
  exact ⟨Nat.le_of_lt_succ (mem_range.mp h.1),h.2⟩

lemma shared_iff (s : Profile) (n i j : ℕ) (ht : k ≤ d) :
    k ≤ shared s n d i j ↔ i % width s n k = j % width s n k := by
  constructor
  · intro h
    have hdiv := width_dvd s n h
    rw [← Nat.mod_mod_of_dvd i hdiv, ← Nat.mod_mod_of_dvd j hdiv, (shared_spec s n d i j).2]
  · intro h
    exact le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht), h⟩)

lemma cluster_count (s : Profile) (n : ℕ) (i : Fin (width s n d)) (ht : k ≤ d) :
    #(cluster (fun x y => shared s n d x y) i k) * width s n k = width s n d := by
  let W := width s n k
  let N := width s n d
  have hW : 0 < W := width_pos _ _ _
  have hd : W ∣ N := width_dvd s n ht
  have he : N / W * W = N := Nat.div_mul_cancel hd
  let F := cluster (fun x y => shared s n d x y) i k
  have hm : ∀ j, j ∈ F ↔ i.val % W = j.val % W := by
    intro j
    exact (show j ∈ F ↔ k ≤ shared s n d i j by simp [F, cluster]).trans (shared_iff s n i j ht)
  have hf : #F = #(range (N / W)) := by
    refine card_bij (fun j _ => j.val / W) ?_ ?_ ?_
    · intro j _
      rw [mem_range, Nat.div_lt_iff_lt_mul hW, he]
      exact j.isLt
    · intro x hx y hy hxy
      apply Fin.ext
      change x.val / W = y.val / W at hxy
      have ex := Nat.mod_add_div x.val W
      rw [← (hm x).mp hx, hxy, (hm y).mp hy, Nat.mod_add_div] at ex
      exact ex.symm
    · intro q hq
      have hx : i.val % W + W * q < N := by
        have hmul := Nat.mul_le_mul_right W (Nat.succ_le_of_lt (mem_range.mp hq))
        rw [he, Nat.succ_mul, mul_comm q] at hmul
        have hlt := Nat.mod_lt i.val hW
        omega
      let j : Fin N := ⟨_,hx⟩
      have hu : i.val % W = j.val % W := by
        dsimp [j]
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
      refine ⟨j, (hm j).mpr hu, ?_⟩
      have h := Nat.mod_add_div j.val W
      rw [← hu] at h
      exact Nat.eq_of_mul_eq_mul_left hW (Nat.add_left_cancel h)
  rw [show #(cluster (fun x y => shared s n d x y) i k) = N / W by rwa [card_range] at hf]
  exact he

def edges (v : Profile) (p : ℕ × ℕ × ℕ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal ((p.1 : ℝ) * v p.2.1))

instance (v : Profile) (p : ℕ × ℕ × ℕ) : IsProbabilityMeasure (edges v p) := by
  unfold edges
  infer_instance

abbrev Sample := (ℕ × ℕ × ℕ) → ℝ

def law (v : Profile) : Measure Sample := Measure.infinitePi (edges v)

instance (v : Profile) : IsProbabilityMeasure (law v) := by
  unfold law
  infer_instance

def grid {D N : ℕ} (n : ℕ) (p : Fin D × Fin N) : ℕ × ℕ × ℕ :=
  (n,p.1.val,p.2.val)

lemma independent_grid (v : Profile) (D N n : ℕ) :
    iIndepFun (fun (p : Fin D × Fin N) (w : Sample) => w (grid n p)) (law v) := by
  have hg : Function.Injective (grid (D := D) (N := N) n) := by
    intro p q h
    simp only [grid, Prod.mk.injEq, true_and] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hi : iIndepFun (fun (p : ℕ × ℕ × ℕ) (w : Sample) => w p) (law v) :=
    iIndepFun_infinitePi (P := edges v) (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  exact hi.precomp hg

theorem gaussian_grid {N : ℕ} (hv : Pos v d) (n : ℕ) (c : Fin d × Fin N → ℝ) :
    Mean (law v) (fun w => exp (∑ p, c p * w (grid n p)))
      (exp (n * ∑ p, v p.1 * (c p)^2 / 2)) := by
  have h : (∫ w, exp (∑ p, c p * w (grid n p)) ∂law v) =
      exp (n * ∑ p, v p.1 * (c p)^2 / 2) := by
    simp_rw [Real.exp_sum]
    rw [(independent_grid v d N n).integral_fun_prod_comp
        (f := fun p x => Real.exp (c p * x))
        (fun p => (measurable_pi_apply _).aemeasurable)
        (fun p => (continuous_const.mul continuous_id).rexp.aestronglyMeasurable),
      mul_sum, Real.exp_sum]
    apply prod_congr rfl
    intro p _
    have hp : (law v).map (fun w => w (grid n p)) =
        gaussianReal 0 (Real.toNNReal ((n : ℝ) * v p.1)) :=
      Measure.infinitePi_map_eval (edges v) (grid n p)
    have hh := mgf_gaussianReal hp (c p)
    rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n) (hv p.1 p.1.isLt).le)] at hh
    refine hh.trans (congrArg Real.exp ?_)
    ring
  refine ⟨?_,h⟩
  by_contra hi
  rw [integral_undef hi] at h
  exact (exp_pos _).ne h

lemma select_sum {N : ℕ} (i : Fin N) (x : ℝ) (u : Fin N → ℝ) :
    (∑ j, (if i = j then x else 0) * u j) = x * u i := by
  simp [ite_mul]

lemma select_sq {N : ℕ} (i j : Fin N) (x y V : ℝ) :
    (∑ l, V * ((if i = l then x else 0) + (if j = l then y else 0))^2 / 2) =
    V * x^2 / 2 + V * y^2 / 2 + (if i = j then V * x * y else 0) := by
  have h : ∀ a b : ℝ, V * (a+b)^2 / 2 = V * a^2 / 2 + V * b^2 / 2 + V * a * b := by
    intros
    ring
  simp_rw [h, sum_add_distrib]
  simp [ite_pow, mul_ite, ite_mul, ite_div, eq_comm]

def branch {N : ℕ} (s : Profile) (n : ℕ) (i : Fin N) (k : ℕ) : Fin N :=
  ⟨i.val % width s n (k+1), (Nat.mod_le _ _).trans_lt i.isLt⟩

def path {N : ℕ} (s : Profile) (n : ℕ) (i : Fin N) (w : Sample) (k : ℕ) : ℝ :=
  w (n,k,(branch s n i k).val)

def combine {N : ℕ} (s : Profile) (n d : ℕ) (i j : Fin N) (a b : Profile)
    (p : Fin d × Fin N) :=
  (if branch s n i p.1 = p.2 then a p.1 else 0) +
  (if branch s n j p.1 = p.2 then b p.1 else 0)

lemma branch_iff {N : ℕ} (s : Profile) (n : ℕ) (i j : Fin N) (hk : k < d) :
    branch s n i k = branch s n j k ↔ k < shared s n d i j := by
  rw [Fin.ext_iff, ← Nat.succ_le_iff, shared_iff s n i j hk]
  rfl

lemma combine_eval {N : ℕ} (s : Profile) (n d : ℕ) (i j : Fin N) (a b : Profile)
    (w : Sample) :
    (∑ p, combine s n d i j a b p * w (grid n p)) =
      dotP a (path s n i w) d + dotP b (path s n j w) d := by
  rw [Fintype.sum_prod_type, dotP, dotP, acc, acc, ← Fin.sum_univ_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  unfold combine
  simp_rw [add_mul, sum_add_distrib]
  exact congrArg₂ (· + ·)
    (select_sum (branch s n i k) (a k) (fun l => w (grid n (k,l))))
    (select_sum (branch s n j k) (b k) (fun l => w (grid n (k,l))))

lemma combine_norm {N : ℕ} (s v : Profile) (n d : ℕ) (i j : Fin N) (a b : Profile) :
    (∑ p, v p.1 * (combine s n d i j a b p)^2 / 2) =
      acc (price v a) d + acc (price v b) d +
        acc (fun k => v k * a k * b k) (shared s n d i j) := by
  rw [Fintype.sum_prod_type, ← truncate_acc _ (shared_spec s n d i j).1]
  simp only [acc, ← Fin.sum_univ_eq_sum_range, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have he := select_sq (branch s n i k) (branch s n j k) (a k) (b k) (v k)
  rw [if_congr (branch_iff s n i j k.isLt) rfl rfl] at he
  exact he

theorem branch_pair {N : ℕ} (s : Profile) (hv : Pos v d) (n : ℕ)
    (i j : Fin N) (a b : Profile) :
    Mean (law v) (fun w => exp (dotP a (path s n i w) d + dotP b (path s n j w) d))
      (exp (n * (acc (price v a) d + acc (price v b) d +
        acc (fun k => v k * a k * b k) (shared s n d i j)))) := by
  have h := gaussian_grid hv n (combine s n d i j a b)
  simp_rw [combine_eval, combine_norm] at h
  exact h

def rounded (hs : Pos s d) (hv : Pos v d) (n : ℕ) :
    Tree (law v) s v d (2^d) n where
  N := width s n d
  pos := width_pos _ _ _
  X := path s n
  overlap i j := shared s n d i j
  depth i j := (shared_spec _ _ _ _ _).1
  last i j := by
    rw [shared_iff s n i j le_rfl, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
    exact Fin.ext_iff.symm
  same i j w k hk := by
    unfold path
    rw [(branch_iff s n i j (lt_of_lt_of_le hk (shared_spec _ _ _ _ _).1)).mpr hk]
  upper i t ht := by
    have he := cluster_count s n i ht
    have hh := mul_le_mul_of_nonneg_left (width_bounds hs n ht).1
      (Nat.cast_nonneg (α := ℝ) (#(cluster (fun x y => shared s n d x y) i t)))
    rw [← Nat.cast_mul, he] at hh
    exact hh.trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)))
  lower i t ht := by
    have he := cluster_count s n i ht
    have hh := mul_le_mul_of_nonneg_left (width_bounds hs n ht).2
      (Nat.cast_nonneg (α := ℝ) (#(cluster (fun x y => shared s n d x y) i t)))
    rw [← Nat.cast_mul, he, ← mul_assoc, mul_comm _ ((2:ℝ)^d)] at hh
    exact hh
  gaussian i j a b := branch_pair s hv n i j a b

def logPartition (s : Profile) (d n : ℕ) (b : ℝ) (w : Sample) :=
  log (∑ i : Fin (width s n d), exp (b * acc (path s n i w) d)) / n

theorem gaussian_hierarchy (hs : Pos s d) (hv : Pos v d) :
    ∃ r, Pools s v r d 0 ∧ ∀ b : ℝ, 0 ≤ b →
      feasible s v d (clip b r) ∧
      (∀ x, feasible s v d x → acc (value s v b x) d ≤ pressure s v r b d) ∧
      ∀ᵐ w ∂law v, Tendsto (fun n => logPartition s d n b w) atTop
        (𝓝 (pressure s v r b d)) :=
  grem (rounded hs hv) hs hv (by positivity)

theorem ordinary (hs : Pos s 1) (hv : Pos v 1) (hb : 0 ≤ b) :
    let c := √(2 * (s 0 / v 0))
    ∀ᵐ w ∂law v, Tendsto (fun n => logPartition s 1 n b w) atTop
      (𝓝 (if b ≤ c then s 0 + b^2 * v 0 / 2 else b * c * v 0)) := by
  let q := fun _ : ℕ => critical s v 0 1
  have h : pressure s v q b 1 =
      if b ≤ critical s v 0 1 then s 0 + b^2 * v 0 / 2 else b * critical s v 0 1 * v 0 := by
    simpa only [pressure, spanSum, acc, range_zero, sum_empty, sub_zero, sum_range_one] using
      block_value (r := q) hs hv (le_refl 1) Nat.zero_lt_one (fun _ _ _ => rfl) b
  have hc : critical s v 0 1 = √(2 * (s 0 / v 0)) := by
    simp [critical, ratio, spanSum, acc]
  have ht : ∀ᵐ w ∂law v, Tendsto (fun n => logPartition s 1 n b w) atTop
      (𝓝 (pressure s v q b 1)) :=
    quenched (rounded hs hv) hs hv (single s v) hb (by norm_num)
  rwa [h, hc] at ht

theorem free_energy (hs : Pos s d) (hv : Pos v d) (hr : Pools s v r d 0) (hb : 0 < b) :
    ∀ᵐ w ∂law v, Tendsto (fun n => -(logPartition s d n b w) / b) atTop
      (𝓝 (-(pressure s v r b d) / b)) := by
  filter_upwards [quenched (rounded hs hv) hs hv hr hb.le (by positivity)] with w hw
  exact hw.neg.div_const _

def slope (v r : Profile) (b : ℝ) (d : ℕ) :=
  acc (fun i => v i * clip b r i) d

def rightCurvature (v r : Profile) (b : ℝ) (d : ℕ) :=
  acc (fun i => if b < r i then v i else 0) d

def leftCurvature (v r : Profile) (b : ℝ) (d : ℕ) :=
  acc (fun i => if b ≤ r i then v i else 0) d

lemma room (r : Profile) (b : ℝ) (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i < d, r i ≠ b → δ ≤ |r i - b| := by
  let F := (range d).filter (fun i => r i ≠ b)
  by_cases h : F.Nonempty
  · obtain ⟨j,hj,hmin⟩ := exists_min_image F (fun i => |r i - b|) h
    exact ⟨_,abs_pos.mpr (sub_ne_zero.mpr (mem_filter.mp hj).2),
      fun i hi hn => hmin i (mem_filter.mpr ⟨mem_range.mpr hi, hn⟩)⟩
  · exact ⟨1,one_pos,fun i hi hn => (h ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hn⟩⟩).elim⟩

lemma level_curvature (s v r : Profile) (i : ℕ) (b h : ℝ) (hh : 0 ≤ h)
    (hs : r i ≠ b → h < |r i - b|) :
    value s v (b+h) (clip (b+h) r) i =
      value s v b (clip b r) i + h * (v i * clip b r i) +
        h^2 / 2 * (if b < r i then v i else 0) ∧
    value s v (b-h) (clip (b-h) r) i =
      value s v b (clip b r) i - h * (v i * clip b r i) +
        h^2 / 2 * (if b ≤ r i then v i else 0) := by
  simp only [value, price, clip]
  rcases lt_trichotomy b (r i) with hl|he|hg
  · have hx := hs hl.ne'
    rw [abs_of_pos (sub_pos.mpr hl)] at hx
    rw [min_eq_left (by linarith : b+h ≤ r i), min_eq_left hl.le,
      min_eq_left (by linarith : b-h ≤ r i), if_pos hl, if_pos hl.le]
    constructor <;> ring
  · rw [← he, min_self, min_eq_right (by linarith : b ≤ b+h),
      min_eq_left (by linarith : b-h ≤ b), if_neg (lt_irrefl b), if_pos le_rfl]
    constructor <;> ring
  · have hx := hs hg.ne
    rw [abs_of_neg (sub_neg.mpr hg)] at hx
    rw [min_eq_right (by linarith : r i ≤ b+h), min_eq_right hg.le,
      min_eq_right (by linarith : r i ≤ b-h), if_neg hg.not_gt, if_neg hg.not_ge]
    constructor <;> ring

theorem local_pressure (s v r : Profile) (b : ℝ) (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 ≤ h → h < δ →
      pressure s v r (b+h) d = pressure s v r b d + h * slope v r b d +
        h^2 / 2 * rightCurvature v r b d ∧
      pressure s v r (b-h) d = pressure s v r b d - h * slope v r b d +
        h^2 / 2 * leftCurvature v r b d := by
  obtain ⟨δ,hδ,hr⟩ := room r b d
  refine ⟨δ,hδ,?_⟩
  intro h hh hd
  have he := fun i hi => level_curvature s v r i b h hh (fun hn => hd.trans_le (hr i hi hn))
  simp only [pressure, slope, rightCurvature, leftCurvature, acc, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  exact ⟨sum_congr rfl (fun i hi => (he i (mem_range.mp hi)).1),
    sum_congr rfl (fun i hi => (he i (mem_range.mp hi)).2)⟩

theorem freezing (hv : Pos v d) (r : Profile) (b : ℝ) :
    leftCurvature v r b d - rightCurvature v r b d =
      ∑ i ∈ (range d).filter (fun i => r i = b), v i ∧
    (rightCurvature v r b d < leftCurvature v r b d ↔ ∃ i < d, r i = b) := by
  let F := (range d).filter (fun i => r i = b)
  have he : leftCurvature v r b d - rightCurvature v r b d = ∑ i ∈ F, v i := by
    unfold leftCurvature rightCurvature acc F
    rw [← sum_sub_distrib, sum_filter]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy b (r i) with h|h|h
    · simp [h, h.le, h.ne']
    · simp [h]
    · simp [h.not_gt, h.not_ge,h.ne]
  refine ⟨he,?_⟩
  rw [← sub_pos,he]
  constructor
  · intro hp
    by_contra! h
    have hf : F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact h i (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2
    simp [hf] at hp
  · rintro ⟨i,hi,heq⟩
    exact sum_pos (fun j hj => hv j (mem_range.mp (mem_filter.mp hj).1))
      ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, heq⟩⟩

end W35C.GREM



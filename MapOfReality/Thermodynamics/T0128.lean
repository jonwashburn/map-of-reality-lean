import Mathlib

-- Derive Einstein's formula that the probability of a fluctuation is proportional to exp(ΔS/k).

noncomputable section
namespace W35K.T0128
open Finset Filter Topology

def Extensive (s : ℕ → ℝ) : Prop :=
  (∀ a b : ℕ, 0 < a → a ≤ b → s a ≤ s b) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → s (a * b) = s a + s b) ∧ 0 < s 2

theorem entropy_scale {s : ℕ → ℝ} (h : Extensive s) :
    ∃ k : ℝ, 0 < k ∧ ∀ n : ℕ, 0 < n → s n = k * Real.log n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let k := s 2 / Real.log 2
  have hk : 0 < k := div_pos h.2.2 h2
  have bit : s 2 = k * Real.log 2 := (div_mul_cancel₀ _ h2.ne').symm
  refine ⟨k, hk, fun n hn => ?_⟩
  have power (a m : ℕ) (ha : 0 < a) : s (a ^ m) = m * s a := by
    induction m with
    | zero =>
      have e := h.2.1 1 1 (by decide) (by decide)
      simp only [one_mul] at e
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
    | succ m ih =>
      rw [pow_succ, h.2.1 _ _ (by positivity) ha, ih, Nat.cast_succ, add_mul, one_mul]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have bound (m : ℕ) : |m * (s n - k * Real.log n)| ≤ s 2 := by
    let j := ⌊m * Real.log n / Real.log 2⌋₊
    have lo : j * Real.log 2 ≤ m * Real.log n :=
      (le_div_iff₀ h2).mp (Nat.floor_le (by positivity))
    have hi : m * Real.log n < (j + 1) * Real.log 2 :=
      (div_lt_iff₀ h2).mp (Nat.lt_floor_add_one _)
    have small : (2 : ℕ) ^ j ≤ n ^ m := by
      have e : (2 : ℝ) ^ j ≤ (n : ℝ) ^ m := by
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        exact lo
      exact_mod_cast e
    have large : n ^ m ≤ (2 : ℕ) ^ (j + 1) := by
      have e : (n : ℝ) ^ m ≤ (2 : ℝ) ^ (j + 1) := by
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          Nat.cast_succ]
        exact hi.le
      exact_mod_cast e
    have a := h.1 _ _ (by positivity) small
    have b := h.1 _ _ (by positivity) large
    rw [power _ _ (by decide), power _ _ hn, bit] at a
    rw [power _ _ hn, power _ _ (by decide), bit, Nat.cast_succ] at b
    rw [abs_le, bit]
    constructor <;> linarith only [a, b, mul_le_mul_of_nonneg_left lo hk.le,
      mul_le_mul_of_nonneg_left hi.le hk.le]
  by_contra ne
  have hd := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨m, hm⟩ := exists_nat_gt (s 2 / |s n - k * Real.log n|)
  have e := bound m
  rw [abs_mul, Nat.abs_cast] at e
  exact (not_lt_of_ge e) ((div_lt_iff₀ hd).mp hm)

theorem log_scale {k : ℝ} (hk : 0 < k) : Extensive (fun n => k * Real.log n) := by
  refine ⟨fun a b ha hab => mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (by exact_mod_cast hab)) hk.le, ?_, ?_⟩
  · intro a b ha hb
    simp only [Nat.cast_mul, Real.log_mul (by positivity : (a : ℝ) ≠ 0)
      (by positivity : (b : ℝ) ≠ 0), mul_add]
  · exact mul_pos hk (Real.log_pos (by norm_num))

variable {Ω : Type*} [Fintype Ω]

def Law (p : Ω → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def share (Ω : Type*) [Fintype Ω] : ℝ := (Fintype.card Ω : ℝ)⁻¹

def Mixes (w : Ω → Ω → ℝ) : Prop :=
  (∀ i j, 0 < w i j) ∧ (∀ i, ∑ j, w i j = 1) ∧ (∀ j, ∑ i, w i j = 1)

def step (w : Ω → Ω → ℝ) (p : Ω → ℝ) (i : Ω) : ℝ := ∑ j, w i j * p j

theorem step_law {w : Ω → Ω → ℝ} (hw : Mixes w) {p : Ω → ℝ} (hp : Law p) :
    Law (step w p) := by
  refine ⟨fun i => sum_nonneg fun j _ => mul_nonneg (hw.1 i j).le (hp.1 j), ?_⟩
  unfold step
  rw [sum_comm]
  simp only [← sum_mul, hw.2.2, one_mul, hp.2]

variable [Nonempty Ω]

theorem count_pos : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos

theorem flat_law : Law (fun _ : Ω => share Ω) := by
  have h := count_pos (Ω := Ω)
  exact ⟨fun _ => (inv_pos.mpr h).le, by simp [share, h.ne']⟩

theorem relax {w : Ω → Ω → ℝ} (hw : Mixes w) {p : Ω → ℝ} (hp : Law p) (i : Ω) :
    Tendsto (fun n : ℕ => (step w)^[n] p i) atTop (𝓝 (share Ω)) := by
  obtain ⟨x, _, hx⟩ := exists_min_image (univ : Finset (Ω × Ω))
    (fun t => w t.1 t.2) univ_nonempty
  let c := w x.1 x.2
  let r := 1 - Fintype.card Ω * c
  have floorW (a b : Ω) : 0 ≤ w a b - c := sub_nonneg.mpr (hx (a,b) (mem_univ _))
  have row (a : Ω) : ∑ b, (w a b - c) = r := by simp [sum_sub_distrib, hw.2.1, r]
  have hr : 0 ≤ r := (row i) ▸ sum_nonneg (s := univ) (fun j _ => floorW i j)
  have hr' : r < 1 := sub_lt_self _ (mul_pos count_pos (hw.1 _ _))
  have laws (n : ℕ) : Law ((step w)^[n] p) := by
    induction n with
    | zero => exact hp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_law hw ih
  have estimate (n : ℕ) (a : Ω) : |(step w)^[n] p a - share Ω| ≤ r ^ n := by
    induction n generalizing a with
    | zero =>
      have u := flat_law (Ω := Ω)
      have le {f : Ω → ℝ} (hf : Law f) : f a ≤ 1 :=
        (single_le_sum (s := univ) (f := f) (fun j _ => hf.1 j) (mem_univ a)).trans_eq hf.2
      rw [Function.iterate_zero_apply, pow_zero, abs_le]
      constructor <;> linarith [le hp, le u, hp.1 a, u.1 a]
    | succ n ih =>
      let q := (step w)^[n] p
      have hq : ∑ b, q b = 1 := (laws n).2
      have hu : ∑ _ : Ω, share Ω = 1 := (flat_law (Ω := Ω)).2
      have e : step w q a - share Ω = ∑ b, (w a b - c) * (q b - share Ω) := by
        simp only [sub_mul, sum_sub_distrib, ← mul_sum]
        rw [hq, hu, sub_self, mul_zero, sub_zero]
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw.2.1, one_mul, step]
      rw [Function.iterate_succ_apply', e, pow_succ']
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ b, (w a b - c) * r ^ n := by
          apply sum_le_sum
          intro b _
          rw [abs_mul, abs_of_nonneg (floorW a b)]
          exact mul_le_mul_of_nonneg_left (ih b) (floorW a b)
        _ = _ := by rw [← sum_mul, row]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => estimate n i)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr')

theorem equilibrium {w : Ω → Ω → ℝ} (hw : Mixes w) {p : Ω → ℝ} (hp : Law p) :
    step w p = p ↔ p = fun _ => share Ω := by
  constructor
  · intro h
    funext i
    have lim := relax hw hp i
    simp only [Function.iterate_fixed h] at lim
    exact tendsto_nhds_unique tendsto_const_nhds lim
  · rintro rfl
    funext i
    simp only [step, ← sum_mul, hw.2.1, one_mul]

variable {A : Type*} [DecidableEq A]

def cell (f : Ω → A) (a : A) : Finset Ω := univ.filter fun i => f i = a

def chance (f : Ω → A) (a : A) : ℝ := ∑ _i ∈ cell f a, share Ω

theorem macro_limit {w : Ω → Ω → ℝ} (hw : Mixes w) {p : Ω → ℝ} (hp : Law p)
    (f : Ω → A) (a : A) :
    Tendsto (fun n : ℕ => ∑ i ∈ cell f a, (step w)^[n] p i) atTop (𝓝 (chance f a)) :=
  tendsto_finset_sum _ fun i _ => relax hw hp i

omit [Nonempty Ω] in
theorem count (f : Ω → A) (a : A) :
    chance f a = (cell f a).card * share Ω := by simp [chance]

theorem total (f : Ω → A) : ∑ a ∈ univ.image f, chance f a = 1 :=
  (sum_fiberwise_of_maps_to (s := univ) (t := univ.image f)
    (g := f) (fun _ hi => mem_image_of_mem f hi) (fun _ => share Ω)).trans
      (flat_law (Ω := Ω)).2

omit [Nonempty Ω] in
theorem accessible {f : Ω → A} {a : A} (ha : a ∈ univ.image f) :
    0 < (cell f a).card := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩

theorem support (f : Ω → A) (a : A) : 0 < chance f a ↔ a ∈ univ.image f := by
  have u : 0 < share Ω := inv_pos.mpr count_pos
  rw [count, mul_pos_iff_of_pos_right u, Nat.cast_pos, card_pos]
  simp [cell, Finset.Nonempty]

omit [Nonempty Ω] in
theorem ratios {s : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (hs : ∀ n : ℕ, 0 < n → s n = k * Real.log n) (f : Ω → A)
    {a b : A} (ha : a ∈ univ.image f) (hb : b ∈ univ.image f) :
    chance f a = chance f b * Real.exp ((s (cell f a).card - s (cell f b).card) / k) := by
  have pa : 0 < ((cell f a).card : ℝ) := by exact_mod_cast accessible ha
  have pb : 0 < ((cell f b).card : ℝ) := by exact_mod_cast accessible hb
  rw [count, count, hs _ (accessible ha), hs _ (accessible hb), ← mul_sub,
    mul_div_cancel_left₀ _ hk.ne', Real.exp_sub, Real.exp_log pa, Real.exp_log pb]
  field_simp

theorem einstein {s : ℕ → ℝ} (hs : Extensive s) (f : Ω → A) :
    ∃ (k : ℝ) (b : A), 0 < k ∧ 0 < chance f b ∧
      ∑ a ∈ univ.image f, chance f a = 1 ∧
      ∀ a ∈ univ.image f, s (cell f a).card ≤ s (cell f b).card ∧
        chance f a ≤ chance f b ∧
        chance f a = chance f b * Real.exp ((s (cell f a).card - s (cell f b).card) / k) := by
  obtain ⟨k, hk, h⟩ := entropy_scale hs
  obtain ⟨b, hb, hm⟩ := exists_max_image (univ.image f) (fun a => (cell f a).card)
    (univ_nonempty.image f)
  refine ⟨k, b, hk, (support _ _).mpr hb, total f, fun a ha =>
    ⟨hs.1 _ _ (accessible ha) (hm a ha), ?_, ratios hk h f ha hb⟩⟩
  rw [count, count]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm a ha) (inv_pos.mpr count_pos).le

open scoped Classical in
def shuffle (i j : Ω) : ℝ :=
  (1 + if i = j then 1 else 0) / (Fintype.card Ω + 1)

omit [Nonempty Ω] in
theorem shuffle_mixes : Mixes (shuffle : Ω → Ω → ℝ) := by
  classical
  have h : 0 < (Fintype.card Ω : ℝ) + 1 := by positivity
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · unfold shuffle
    split <;> positivity
  · simp [shuffle, ← sum_div, sum_add_distrib, h.ne']
  · simp [shuffle, ← sum_div, sum_add_distrib, h.ne']

theorem finite_fluctuations (f : Ω → A) {k : ℝ} (hk : 0 < k) :
    ∃ b : A, 0 < chance f b ∧ ∀ a ∈ univ.image f, ∀ p : Ω → ℝ, Law p →
      Tendsto (fun n : ℕ => ∑ i ∈ cell f a, (step shuffle)^[n] p i) atTop
        (𝓝 (chance f b * Real.exp
          ((k * Real.log (cell f a).card - k * Real.log (cell f b).card) / k))) := by
  obtain ⟨_, b, _, hb, _, _⟩ := einstein (log_scale hk) f
  refine ⟨b, hb, fun a ha p hp => ?_⟩
  have h := ratios (s := fun n => k * Real.log n) hk (fun _ _ => rfl) f ha
    ((support _ _).mp hb)
  exact h ▸ macro_limit shuffle_mixes hp f a

end W35K.T0128

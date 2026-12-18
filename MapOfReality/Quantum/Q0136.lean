import Mathlib

/- Derive the Bose–Einstein mean occupation 1/(e^((E−μ)/kT) − 1) of a single-particle state. -/

noncomputable section
namespace W35L.Q0136
open Real

abbrev Sector (n : ℕ) := MultilinearMap ℂ (fun _ : Fin n => ℂ) ℂ

theorem single_mode (n : ℕ) :
    (∃ A : Sector n, A ≠ 0 ∧ ∀ σ : Equiv.Perm (Fin n), ∀ x, A (x ∘ σ) = A x) ∧
    (∀ A : Sector n, ∃! z : ℂ, ∀ x, A x = (∏ i, x i) * z) ∧
    (∀ A : Sector n, ∀ σ : Equiv.Perm (Fin n), ∀ x, A (x ∘ σ) = A x) := by
  have factor (A : Sector n) (x : Fin n → ℂ) :
      A x = (∏ i, x i) * A (fun _ => 1) := by
    simpa using A.map_smul_univ x (fun _ => 1)
  have symm (A : Sector n) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ) :
      A (x ∘ σ) = A x := by
    rw [factor A (x ∘ σ), factor A x, show (∏ i, (x ∘ σ) i) = ∏ i, x i from Equiv.prod_comp σ x]
  refine ⟨⟨MultilinearMap.mkPiRing ℂ (Fin n) (1 : ℂ), ?_, symm _⟩, ?_, symm⟩
  · rw [Ne, MultilinearMap.mkPiRing_eq_zero_iff]
    exact one_ne_zero
  · intro A
    refine ⟨A (fun _ => 1), factor A, fun z hz => ?_⟩
    simpa using (hz (fun _ => 1)).symm

theorem tangent {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hne : p ≠ q) :
    p - q < p * log p - p * log q := by
  rcases hp.eq_or_lt with he | he
  · subst p
    simpa using hq
  have h := log_lt_sub_one_of_pos (div_pos hq he) (by
    rw [Ne, div_eq_iff he.ne', one_mul]
    exact hne.symm)
  rw [log_div hq.ne' he.ne'] at h
  have h' := mul_lt_mul_of_pos_left h he
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ he.ne'] at h'
  linarith

variable {ι : Type*}

def law (c p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ HasSum p 1 ∧ Summable (fun i => p i * c i)

def grandPotential (τ : ℝ) (c p : ι → ℝ) : ℝ :=
  (∑' i, p i * c i) - τ * ∑' i, negMulLog (p i)

theorem optimum {τ d : ℝ} (ht : 0 < τ) {c q : ι → ℝ}
    (hq : law c q) (pos : ∀ i, 0 < q i)
    (logq : ∀ i, log (q i) = d - c i / τ) :
    grandPotential τ c q = τ * d ∧
    ∀ p, law c p → Summable (fun i => negMulLog (p i)) ∧
      (p ≠ q → grandPotential τ c q < grandPotential τ c p) := by
  have bound (p : ι → ℝ) (hp : law c p) :
      Summable (fun i => negMulLog (p i)) ∧
      (p = q → grandPotential τ c p = τ * d) ∧
      (p ≠ q → τ * d < grandPotential τ c p) := by
    let u (i : ι) := p i * c i / τ - d * p i - (p i - q i)
    let v (i : ι) := negMulLog (p i)
    have eq (i : ι) : u i = -(p i * log (q i)) - (p i - q i) := by
      unfold u
      rw [logq]
      ring
    have lt (i : ι) (hi : p i ≠ q i) : v i < u i := by
      rw [eq]
      unfold v
      rw [negMulLog_eq_neg]
      linarith [tangent (hp.1 i) (pos i) hi]
    have le (i : ι) : v i ≤ u i := by
      by_cases hi : p i = q i
      · rw [eq]
        simp [v, hi, negMulLog_eq_neg]
      · exact (lt i hi).le
    have su : HasSum u ((∑' i, p i * c i) / τ - d) := by
      have h := ((hp.2.2.hasSum.div_const τ).sub (hp.2.1.mul_left d)).sub
        (hp.2.1.sub hq.2.1)
      simpa only [mul_one, sub_self, sub_zero] using h
    have sv : Summable v := by
      refine Summable.of_nonneg_of_le (fun i => negMulLog_nonneg (hp.1 i) ?_) le su.summable
      exact (hp.2.1.summable.le_tsum i fun j _ => hp.1 j).trans_eq hp.2.1.tsum_eq
    refine ⟨sv, ?_, ?_⟩
    · intro he
      have ev : v = u := by
        funext i
        rw [eq]
        simp [v, he, negMulLog_eq_neg]
      change (∑' i, p i * c i) - τ * (∑' i, v i) = _
      rw [ev, su.tsum_eq]
      field_simp
      ring
    · intro he
      obtain ⟨j, hj⟩ := Function.ne_iff.mp he
      have h := sv.tsum_lt_tsum le (lt j hj) su.summable
      rw [su.tsum_eq, lt_sub_iff_add_lt, lt_div_iff₀ ht] at h
      change _ < (∑' i, p i * c i) - τ * (∑' i, v i)
      linarith
  have hmin := (bound q hq).2.1 rfl
  exact ⟨hmin, fun p hp => ⟨(bound p hp).1, fun h => hmin.trans_lt ((bound p hp).2.2 h)⟩⟩

def geom (a : ℝ) (n : ℕ) : ℝ := (1 - exp (-a)) * exp (-a) ^ n

theorem counts {a : ℝ} (ha : 0 < a) :
    (∀ n, 0 < geom a n) ∧ HasSum (geom a) 1 ∧
    HasSum (fun n : ℕ => (n : ℝ) * geom a n) (1 / (exp a - 1)) ∧
    ∀ n, log (geom a n) = log (1 - exp (-a)) - n * a := by
  have h := exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hr := exp_pos (-a)
  have hd := sub_pos.mpr h
  refine ⟨fun n => mul_pos hd (pow_pos hr _), ?_, ?_, ?_⟩
  · have hsum := (hasSum_geometric_of_lt_one hr.le h).mul_left (1 - exp (-a))
    rw [mul_inv_cancel₀ hd.ne'] at hsum
    exact hsum
  · have hsum := (hasSum_coe_mul_geometric_of_norm_lt_one
      (show ‖exp (-a)‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr])).mul_left (1 - exp (-a))
    have alg : (1 - exp (-a)) * (exp (-a) / (1 - exp (-a)) ^ 2) = 1 / (exp a - 1) := by
      have hn := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
      have e : exp (-a) * exp a = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      field_simp
      linear_combination e
    rw [alg] at hsum
    convert hsum using 1
    funext n
    unfold geom
    ring
  · intro n
    rw [geom, log_mul hd.ne' (pow_pos hr _).ne', log_pow, log_exp]
    ring

def cost (E μ : ℝ) (other : ι → ℝ) (x : ℕ × ι) : ℝ :=
  (x.1 : ℝ) * (E - μ) + other x.2

theorem bose_einstein [Fintype ι] [Nonempty ι] (E μ τ : ℝ)
    (ht : 0 < τ) (he : μ < E) (other : ι → ℝ) :
    ∃ q : ℕ × ι → ℝ, law (cost E μ other) q ∧
      (∀ p, law (cost E μ other) p →
        Summable (fun x => negMulLog (p x)) ∧
        (p ≠ q → grandPotential τ (cost E μ other) q < grandPotential τ (cost E μ other) p)) ∧
      (∀ n, ∑ i, q (n, i) = geom ((E - μ) / τ) n) ∧
      HasSum (fun x => (x.1 : ℝ) * q x) (1 / (exp ((E - μ) / τ) - 1)) := by
  let a := (E - μ) / τ
  have ha : 0 < a := div_pos (sub_pos.mpr he) ht
  obtain ⟨hg, hsum, hmean, hlog⟩ := counts ha
  let Z := ∑ i, exp (-other i / τ)
  have hz : 0 < Z := Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  let r (i : ι) := exp (-other i / τ) / Z
  have hr (i : ι) : 0 < r i := div_pos (exp_pos _) hz
  have rs : ∑ i, r i = 1 := by
    unfold r
    rw [← Finset.sum_div]
    exact div_self hz.ne'
  have hr1 : HasSum r 1 := rs ▸ hasSum_fintype r
  let q (x : ℕ × ι) := geom a x.1 * r x.2
  have pos (x : ℕ × ι) : 0 < q x := mul_pos (hg _) (hr _)
  have norm : HasSum q 1 := by
    have h := hsum.mul hr1 (hsum.summable.mul_of_nonneg hr1.summable
      (fun n => (hg n).le) (fun i => (hr i).le))
    rwa [one_mul] at h
  have mean : HasSum (fun x : ℕ × ι => (x.1 : ℝ) * q x) (1 / (exp a - 1)) := by
    have h := hmean.mul hr1 (hmean.summable.mul_of_nonneg hr1.summable
      (fun n => mul_nonneg (Nat.cast_nonneg n) (hg n).le) (fun i => (hr i).le))
    simpa only [mul_one, mul_assoc, q] using h
  have hq : law (cost E μ other) q := by
    refine ⟨fun x => (pos x).le, norm, ?_⟩
    have b := summable_mul_of_summable_norm
      (f := geom a) (g := fun i => r i * other i) hsum.summable.norm (hasSum_fintype _).summable
    convert (mean.summable.mul_right (E - μ)).add b using 1
    funext x
    unfold q cost
    ring
  have logq (x : ℕ × ι) :
      log (q x) = (log (1 - exp (-a)) - log Z) - cost E μ other x / τ := by
    unfold q
    rw [log_mul (hg _).ne' (hr _).ne', hlog]
    unfold r
    rw [log_div (exp_pos _).ne' hz.ne', log_exp]
    unfold cost a
    ring
  refine ⟨q, hq, (optimum ht hq pos logq).2, ?_, mean⟩
  intro n
  simp only [q, ← Finset.mul_sum, rs, mul_one]
  rfl

end W35L.Q0136

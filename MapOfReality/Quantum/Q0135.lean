import Mathlib

/- Derive the Fermi–Dirac mean occupation 1/(e^((E−μ)/kT) + 1) of a single-particle state. -/

noncomputable section
namespace W35L.Q0135
open Real

def occupied (n : ℕ) : Prop :=
  ∃ A : MultilinearMap ℂ (fun _ : Fin n => ℂ) ℂ, A ≠ 0 ∧
    ∀ i j : Fin n, i ≠ j → ∀ x, A (x ∘ Equiv.swap i j) = -A x

theorem single_mode (n : ℕ) (A : MultilinearMap ℂ (fun _ : Fin n => ℂ) ℂ) :
    ∃! z : ℂ, ∀ x, A x = (∏ i, x i) * z := by
  refine ⟨A (fun _ => 1), fun x => ?_, fun z hz => ?_⟩
  · simpa using A.map_smul_univ x (fun _ => 1)
  · simpa using (hz (fun _ => 1)).symm

theorem exclusion (n : ℕ) : occupied n ↔ ∃ b : Bool, n = b.toNat := by
  constructor
  · rintro ⟨A, ha, h⟩
    by_cases hn : 1 < n
    · have he := h ⟨0, by omega⟩ ⟨1, hn⟩ (by simp) (fun _ => 1)
      change A (fun _ => 1) = - A (fun _ => 1) at he
      exact (ha (MultilinearMap.ext_ring (by
        rw [MultilinearMap.zero_apply]
        exact neg_eq_self.mp he.symm))).elim
    · interval_cases n
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  · rintro ⟨b, rfl⟩
    refine ⟨MultilinearMap.mkPiRing ℂ (Fin b.toNat) (1 : ℂ), by
      rw [Ne, MultilinearMap.mkPiRing_eq_zero_iff]
      exact one_ne_zero, ?_⟩
    intro i j hij
    have hle : b.toNat ≤ 1 := by cases b <;> decide
    exact (hij (Fin.ext (by omega))).elim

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

variable {ι : Type*} [Fintype ι]

def law (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def grandPotential (τ : ℝ) (c p : ι → ℝ) : ℝ :=
  (∑ i, p i * c i) + τ * ∑ i, p i * log (p i)

theorem strict_minimum {τ Z : ℝ} (ht : 0 < τ) (hz : 0 < Z)
    (c p q : ι → ℝ) (hp : law p) (hq : law q)
    (he : ∀ i, q i = exp (-c i / τ) / Z) (hne : p ≠ q) :
    grandPotential τ c q < grandPotential τ c p := by
  have pos (i : ι) : 0 < q i := (he i).symm ▸ div_pos (exp_pos _) hz
  have logq (i : ι) : log (q i) = -c i / τ - log Z := by
    rw [he, log_div (exp_pos _).ne' hz.ne', log_exp]
  let L (i : ι) := τ * (p i - q i)
  let R (i : ι) := p i * c i - q i * c i +
    τ * (p i * log (p i) - q i * log (q i)) + τ * log Z * (p i - q i)
  have step (i : ι) (hi : p i ≠ q i) : L i < R i := by
    have h := mul_lt_mul_of_pos_left (tangent (hp.1 i) (pos i) hi) ht
    rw [logq] at h
    unfold L R
    rw [logq]
    convert h using 1
    field_simp
    ring
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have h : ∑ i, L i < ∑ i, R i := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, step j hj⟩
    by_cases hi : p i = q i
    · simp [L, R, hi]
    · exact (step i hi).le
  simp only [L, R, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hp.2, hq.2] at h
  unfold grandPotential
  linarith

def cost (E μ : ℝ) (other : ι → ℝ) (x : Bool × ι) : ℝ :=
  (x.1.toNat : ℝ) * (E - μ) + other x.2

theorem fermi_dirac [Nonempty ι] (E μ τ : ℝ) (ht : 0 < τ) (other : ι → ℝ) :
    (∀ n, occupied n ↔ ∃ b : Bool, n = b.toNat) ∧
    ∃ q : Bool × ι → ℝ, law q ∧
      (∀ p, law p → p ≠ q →
        grandPotential τ (cost E μ other) q < grandPotential τ (cost E μ other) p) ∧
      (∑ x, (x.1.toNat : ℝ) * q x) = 1 / (exp ((E - μ) / τ) + 1) := by
  let c := cost E μ other
  let w (i : ι) := exp (-other i / τ)
  let W := ∑ i, w i
  let r := exp (-((E - μ) / τ))
  let Z := r * W + W
  have hw : 0 < W := Finset.sum_pos (fun i _ => exp_pos _) Finset.univ_nonempty
  have hr : 0 < r := exp_pos _
  have hz : 0 < Z := add_pos (mul_pos hr hw) hw
  let q (x : Bool × ι) := exp (-c x / τ) / Z
  have one (i : ι) : q (true, i) = r * w i / Z := by
    simp only [q, c, cost, Bool.toNat_true, Nat.cast_one, one_mul, r, w, ← exp_add]
    ring_nf
  have zero (i : ι) : q (false, i) = w i / Z := by simp [q, c, cost, w]
  have hq : law q := by
    refine ⟨fun x => (div_pos (exp_pos _) hz).le, ?_⟩
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [one, zero, ← Finset.sum_div, ← Finset.mul_sum, ← add_div]
    exact div_self hz.ne'
  refine ⟨exclusion, q, hq, fun p hp => strict_minimum ht hz c p q hp hq (fun _ => rfl), ?_⟩
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, zero_mul,
    one_mul, one, Finset.sum_const_zero, add_zero, ← Finset.sum_div, ← Finset.mul_sum]
  change r * W / Z = _
  have hcancel : r * exp ((E - μ) / τ) = 1 := by
    unfold r
    rw [← exp_add, neg_add_cancel, exp_zero]
  rw [div_eq_div_iff hz.ne' (by positivity)]
  unfold Z
  linear_combination W * hcancel

end W35L.Q0135

import Mathlib

/-!
| Square | Catalog sentence (verbatim) | Headline theorems |
|---|---|---|
| T-0111 | "Derive the Metropolis sampling rule's detailed balance and its convergence to the Boltzmann distribution." | `accepted_flux`, `detailed_balance`, `stationary`, `positive_power`, `metropolis_converges`, `alternating_exception`, `disconnected_exception`, `measurable_balance` |
-/

noncomputable section

namespace W35A.Metropolis

open Finset Filter Topology

variable {S : Type*}

def weight (β : ℝ) (E : S → ℝ) (i : S) : ℝ := Real.exp (-β * E i)

theorem weight_pos (β : ℝ) (E : S → ℝ) (i : S) : 0 < weight β E i := Real.exp_pos _

def accept (x y : ℝ) : ℝ := min 1 (y / x)

theorem accept_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < accept x y :=
  lt_min one_pos (div_pos hy hx)

theorem accept_le_one (x y : ℝ) : accept x y ≤ 1 := min_le_left _ _

theorem weight_accept {x : ℝ} (hx : 0 < x) (y : ℝ) : x * accept x y = min x y := by
  rw [accept, mul_min_of_nonneg _ _ hx.le, mul_one, mul_div_cancel₀ _ hx.ne']

section Finite

variable [Fintype S]

def target (β : ℝ) (E : S → ℝ) (i : S) : ℝ := weight β E i / ∑ j, weight β E j

def accepted (Q : Matrix S S ℝ) (β : ℝ) (E : S → ℝ) (i j : S) : ℝ :=
  Q i j * accept (weight β E i) (weight β E j)

def reject (Q : Matrix S S ℝ) (β : ℝ) (E : S → ℝ) (i : S) : ℝ :=
  ∑ j, Q i j * (1 - accept (weight β E i) (weight β E j))

def advance (A : Matrix S S ℝ) (v : S → ℝ) (j : S) : ℝ := ∑ i, v i * A i j

def Stochastic (A : Matrix S S ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1

def SymmetricProposal (Q : Matrix S S ℝ) : Prop :=
  Stochastic Q ∧ ∀ i j, Q i j = Q j i

def Connected (Q : Matrix S S ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun x y => 0 < Q x y) i j

theorem partition_pos [Nonempty S] (β : ℝ) (E : S → ℝ) : 0 < ∑ j, weight β E j :=
  sum_pos (fun j _ => weight_pos β E j) univ_nonempty

theorem target_law [Nonempty S] (β : ℝ) (E : S → ℝ) :
    (∀ i, 0 < target β E i) ∧ ∑ i, target β E i = 1 := by
  refine ⟨fun i => div_pos (weight_pos β E i) (partition_pos β E), ?_⟩
  unfold target
  rw [← sum_div, div_self (partition_pos β E).ne']

theorem accepted_flux (Q : Matrix S S ℝ) (β : ℝ) (E : S → ℝ) (i j : S) :
    target β E i * accepted Q β E i j =
      Q i j * min (weight β E i) (weight β E j) / ∑ l, weight β E l := by
  rw [target, accepted, ← weight_accept (weight_pos β E i)]
  ring

theorem reject_nonneg {Q : Matrix S S ℝ} (hq : Stochastic Q)
    (β : ℝ) (E : S → ℝ) (i : S) : 0 ≤ reject Q β E i :=
  sum_nonneg fun j _ => mul_nonneg (hq.1 i j) (sub_nonneg.mpr (accept_le_one _ _))

variable [DecidableEq S]

def kernel (Q : Matrix S S ℝ) (β : ℝ) (E : S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j => accepted Q β E i j + if i = j then reject Q β E i else 0

theorem kernel_entry (Q : Matrix S S ℝ) (β : ℝ) (E : S → ℝ) (i j : S) :
    kernel Q β E i j = accepted Q β E i j + if i = j then reject Q β E i else 0 := rfl

theorem kernel_stochastic {Q : Matrix S S ℝ} (hq : Stochastic Q) (β : ℝ) (E : S → ℝ) :
    Stochastic (kernel Q β E) := by
  constructor
  · intro i j
    rw [kernel_entry]
    refine add_nonneg (mul_nonneg (hq.1 i j)
      (accept_pos (weight_pos β E i) (weight_pos β E j)).le) ?_
    split
    · exact reject_nonneg hq β E i
    · exact le_rfl
  · intro i
    simp only [kernel_entry, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
    unfold reject accepted
    rw [← sum_add_distrib]
    exact Eq.trans (sum_congr rfl fun j _ => by ring) (hq.2 i)

theorem detailed_balance {Q : Matrix S S ℝ} (hq : SymmetricProposal Q)
    (β : ℝ) (E : S → ℝ) (i j : S) :
    target β E i * kernel Q β E i j = target β E j * kernel Q β E j i := by
  by_cases h : i = j
  · subst j
    rfl
  rw [kernel_entry, kernel_entry, if_neg h, if_neg (Ne.symm h), add_zero, add_zero,
    accepted_flux, accepted_flux, hq.2 i j, min_comm]

theorem stationary {Q : Matrix S S ℝ} (hq : SymmetricProposal Q)
    (β : ℝ) (E : S → ℝ) : advance (kernel Q β E) (target β E) = target β E := by
  funext j
  unfold advance
  simp_rw [fun i => detailed_balance hq β E i j]
  rw [← mul_sum, (kernel_stochastic hq.1 β E).2, mul_one]

theorem edge_survives {Q : Matrix S S ℝ} (hq : Stochastic Q) (β : ℝ) (E : S → ℝ)
    {i j : S} (h : 0 < Q i j) : 0 < kernel Q β E i j := by
  rw [kernel_entry]
  refine add_pos_of_pos_of_nonneg (mul_pos h
    (accept_pos (weight_pos β E i) (weight_pos β E j))) ?_
  split
  · exact reject_nonneg hq β E i
  · exact le_rfl

theorem holding_iff {Q : Matrix S S ℝ} (hq : Stochastic Q) (β : ℝ) (E : S → ℝ) (i : S) :
    0 < kernel Q β E i i ↔
      0 < Q i i ∨ ∃ j, 0 < Q i j ∧ weight β E j < weight β E i := by
  constructor
  · intro hp
    by_contra! h
    have hz : Q i i = 0 := le_antisymm h.1 (hq.1 i i)
    have hr : reject Q β E i = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rcases (hq.1 i j).eq_or_lt with hj | hj
      · rw [← hj, zero_mul]
      · rw [accept, min_eq_left ((one_le_div (weight_pos β E i)).mpr (h.2 j hj)),
          sub_self, mul_zero]
    rw [kernel_entry, accepted, hz, zero_mul, if_pos rfl, hr, add_zero] at hp
    exact lt_irrefl _ hp
  · rintro (hi | ⟨j,hj,hw⟩)
    · exact edge_survives hq β E hi
    · have ha : accept (weight β E i) (weight β E j) < 1 :=
        lt_of_le_of_lt (min_le_right _ _) ((div_lt_one (weight_pos β E i)).mpr hw)
      have hr : 0 < reject Q β E i :=
        sum_pos' (fun k _ => mul_nonneg (hq.1 i k) (sub_nonneg.mpr (accept_le_one _ _)))
          ⟨j, mem_univ _, mul_pos hj (sub_pos.mpr ha)⟩
      rw [kernel_entry, if_pos rfl]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (hq.1 _ _)
        (accept_pos (weight_pos β E i) (weight_pos β E i)).le) hr

omit [DecidableEq S] in
theorem multiply_stochastic {A B : Matrix S S ℝ} (ha : Stochastic A) (hb : Stochastic B) :
    Stochastic (A * B) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ha.1 i k) (hb.1 k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum, hb.2, mul_one]
    exact ha.2 i

theorem pow_stochastic {A : Matrix S S ℝ} (ha : Stochastic A) (n : ℕ) :
    Stochastic (A ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    constructor
    · intro i j
      rw [Matrix.one_apply]
      split <;> norm_num
    · intro i
      simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    exact multiply_stochastic ih ha

theorem join_positive {A : Matrix S S ℝ} (ha : Stochastic A)
    {r s : ℕ} {i j k : S} (hij : 0 < (A ^ r) i j) (hjk : 0 < (A ^ s) j k) :
    0 < (A ^ (r + s)) i k := by
  rw [pow_add, Matrix.mul_apply]
  exact sum_pos' (fun l _ => mul_nonneg ((pow_stochastic ha r).1 i l)
    ((pow_stochastic ha s).1 l k)) ⟨j, mem_univ j, mul_pos hij hjk⟩

theorem edge_path {A Q : Matrix S S ℝ} (ha : Stochastic A)
    (h : ∀ i j, 0 < Q i j → 0 < A i j) {i j : S}
    (hij : Relation.ReflTransGen (fun x y => 0 < Q x y) i j) :
    ∃ n : ℕ, 0 < (A ^ n) i j := by
  induction hij with
  | refl => exact ⟨0, by simp⟩
  | @tail j k _ he ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, join_positive ha hn (by rw [pow_one]; exact h j k he)⟩

theorem positive_power {A Q : Matrix S S ℝ} (ha : Stochastic A)
    (h : ∀ i j, 0 < Q i j → 0 < A i j) (hc : Connected Q)
    (z : S) (hz : 0 < A z z) : ∃ n : ℕ, 0 < n ∧ ∀ i j, 0 < (A ^ n) i j := by
  have stay : ∀ m : ℕ, 0 < (A ^ m) z z := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => exact join_positive ha ih (by rw [pow_one]; exact hz)
  choose r hr using fun i => edge_path ha h (hc i z)
  choose s hs using fun j => edge_path ha h (hc z j)
  let n : ℕ := univ.sup r + univ.sup s + 1
  refine ⟨n, Nat.succ_pos _, fun i j => ?_⟩
  have hi : r i ≤ univ.sup r := le_sup (mem_univ i)
  have hj : s j ≤ univ.sup s := le_sup (mem_univ j)
  let m := n - (r i + s j)
  have he : r i + m + s j = n := by unfold m n; omega
  rw [← he]
  exact join_positive ha (join_positive ha (hr i) (stay m)) (hs j)

omit [DecidableEq S] in
theorem advance_mul (A B : Matrix S S ℝ) (v : S → ℝ) :
    advance (A * B) v = advance B (advance A v) := by
  funext k
  simp only [advance, Matrix.mul_apply, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

omit [DecidableEq S] in
theorem advance_sub (A : Matrix S S ℝ) (v u : S → ℝ) :
    advance A (v - u) = advance A v - advance A u := by
  funext j
  simp [advance, sub_mul, sum_sub_distrib]

omit [DecidableEq S] in
theorem advance_mass {A : Matrix S S ℝ} (ha : Stochastic A) (v : S → ℝ) :
    ∑ j, advance A v j = ∑ i, v i := by
  unfold advance
  rw [sum_comm]
  simp_rw [← mul_sum, ha.2, mul_one]

theorem advance_zero (A : Matrix S S ℝ) (v : S → ℝ) : advance (A ^ 0) v = v := by
  funext j
  simp [advance, Matrix.one_apply]

theorem advance_fixed {A : Matrix S S ℝ} {v : S → ℝ} (h : advance A v = v)
    (n : ℕ) : advance (A ^ n) v = v := by
  induction n with
  | zero => exact advance_zero A v
  | succ n ih => rw [pow_succ, advance_mul, ih, h]

def variation (v : S → ℝ) : ℝ := ∑ i, |v i|

theorem contract {A : Matrix S S ℝ} (ha : Stochastic A) (z : S)
    (δ : ℝ) (hd : ∀ i, δ ≤ A i z) (v : S → ℝ) (hv : ∑ i, v i = 0) :
    variation (advance A v) ≤ (1 - δ) * variation v := by
  let B : Matrix S S ℝ := Matrix.of fun i j => A i j - if z = j then δ else 0
  have hb : ∀ i j, 0 ≤ B i j := by
    intro i j
    change 0 ≤ A i j - if z = j then δ else 0
    split
    · next h => subst j; exact sub_nonneg.mpr (hd i)
    · exact sub_nonneg.mpr (ha.1 i j)
  have hr : ∀ i, ∑ j, B i j = 1 - δ := by
    intro i
    simp only [B, Matrix.of_apply, sum_sub_distrib, ha.2, sum_ite_eq, mem_univ, if_true]
  have hB : advance B v = advance A v := by
    funext j
    simp only [advance, B, Matrix.of_apply, mul_sub, sum_sub_distrib, ← sum_mul,
      hv, zero_mul, sub_zero]
  rw [← hB]
  calc
    variation (advance B v) ≤ ∑ j, ∑ i, |v i * B i j| :=
      sum_le_sum fun j _ => abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, |v i| * B i j := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        rw [abs_mul, abs_of_nonneg (hb i j)]
    _ = (1 - δ) * variation v := by
      simp_rw [← mul_sum, hr]
      rw [← sum_mul, mul_comm]
      rfl

theorem geometric_decay {A : Matrix S S ℝ} (ha : Stochastic A) (z : S)
    {k : ℕ} {δ : ℝ} (hd : ∀ i, δ ≤ (A ^ k) i z) (hd1 : δ ≤ 1)
    (v : S → ℝ) (hv : ∑ i, v i = 0) (n : ℕ) :
    variation (advance (A ^ n) v) ≤ (1 - δ) ^ (n / k) * variation v := by
  have h : ∀ r b : ℕ, variation (advance (A ^ (r + k * b)) v) ≤
      (1 - δ) ^ b * variation v := by
    intro r b
    induction b with
    | zero =>
      rw [mul_zero, add_zero, pow_zero, one_mul]
      simpa using contract (pow_stochastic ha r) z 0 (fun i => (pow_stochastic ha r).1 i z) v hv
    | succ b ih =>
      rw [Nat.mul_succ, ← add_assoc, pow_add, advance_mul, pow_succ', mul_assoc]
      refine le_trans (contract (pow_stochastic ha k) z δ hd _ ?_)
        (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hd1))
      rw [advance_mass (pow_stochastic ha _), hv]
  have hn := h (n % k) (n / k)
  rw [Nat.mod_add_div] at hn
  exact hn

theorem mixing {A : Matrix S S ℝ} (ha : Stochastic A) {k : ℕ}
    (hk : 0 < k) (hpos : ∀ i j, 0 < (A ^ k) i j) (z : S)
    {π μ : S → ℝ} (hp : advance A π = π) (hs : ∑ i, π i = 1) (hm : ∑ i, μ i = 1) :
    Tendsto (fun n : ℕ => variation (advance (A ^ n) μ - π)) atTop (𝓝 0) := by
  obtain ⟨i, _, hi⟩ := exists_min_image univ (fun x => (A ^ k) x z) ⟨z, mem_univ z⟩
  let δ := (A ^ k) i z
  have hd : ∀ x, δ ≤ (A ^ k) x z := fun x => hi x (mem_univ x)
  have hd0 : 0 < δ := hpos i z
  have hd1 : δ ≤ 1 := by
    calc
      δ ≤ ∑ j, (A ^ k) i j := single_le_sum (fun j _ => (hpos i j).le) (mem_univ z)
      _ = 1 := (pow_stochastic ha k).2 i
  have hq : Tendsto (fun n : ℕ => n / k) atTop atTop := by
    refine tendsto_atTop.2 fun a => eventually_atTop.2 ⟨a * k, ?_⟩
    exact fun _ hn => (Nat.le_div_iff_mul_le hk).mpr hn
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hd1)
    (sub_lt_self (1 : ℝ) hd0)).comp hq
  have hb : Tendsto (fun n : ℕ => (1 - δ) ^ (n / k) * variation (μ - π)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using ht.mul_const (variation (μ - π))
  apply squeeze_zero _ _ hb
  · exact fun _ => sum_nonneg fun _ _ => abs_nonneg _
  · intro n
    have hzero : ∑ i, (μ - π) i = 0 := by simp [sum_sub_distrib, hs, hm]
    have hb' := geometric_decay ha z hd hd1 (μ - π) hzero n
    rw [advance_sub, advance_fixed hp n] at hb'
    exact hb'

theorem metropolis_converges {Q : Matrix S S ℝ} (hq : SymmetricProposal Q)
    (β : ℝ) (E : S → ℝ) (hc : Connected Q)
    (hold : ∃ z, 0 < Q z z ∨ ∃ j, 0 < Q z j ∧ weight β E j < weight β E z)
    (μ : S → ℝ) (hm : ∑ i, μ i = 1) :
    Tendsto (fun n : ℕ => variation (advance (kernel Q β E ^ n) μ - target β E))
      atTop (𝓝 0) ∧
    ∀ j, Tendsto (fun n : ℕ => advance (kernel Q β E ^ n) μ j) atTop (𝓝 (target β E j)) := by
  obtain ⟨z,hz⟩ := hold
  letI : Nonempty S := ⟨z⟩
  have ha := kernel_stochastic hq.1 β E
  obtain ⟨k,hk,hpos⟩ := positive_power ha (fun _ _ => edge_survives hq.1 β E) hc z
    ((holding_iff hq.1 β E z).mpr hz)
  have hmix := mixing ha hk hpos z (stationary hq β E) (target_law β E).2 hm
  refine ⟨hmix, fun j => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => dist_nonneg) _ hmix
  intro n
  rw [Real.dist_eq]
  unfold variation
  simp only [Pi.sub_apply]
  exact single_le_sum (f := fun i => |advance (kernel Q β E ^ n) μ i - target β E i|)
    (fun i _ => abs_nonneg _) (mem_univ j)

end Finite

section Exceptions

def flipProposal : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

def start : Fin 2 → ℝ := ![1, 0]

theorem start_law : (∀ i, 0 ≤ start i) ∧ ∑ i, start i = 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [start]
  · norm_num [start, Fin.sum_univ_two]

theorem flat_kernel (Q : Matrix (Fin 2) (Fin 2) ℝ) : kernel Q 1 0 = Q := by
  ext i j
  simp [kernel_entry, accepted, reject, accept, weight]

theorem even_exception (Q : Matrix (Fin 2) (Fin 2) ℝ) (h : Q ^ 2 = 1) :
    ¬ Tendsto (fun n : ℕ => advance (kernel Q 1 0 ^ n) start 0)
      atTop (𝓝 (target 1 (0 : Fin 2 → ℝ) 0)) := by
  intro ht
  have hsub : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop.2 fun a => eventually_atTop.2 ⟨a, fun n hn => by omega⟩
  have he : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ((1 : ℝ) / 2)) := by
    simpa [Function.comp_def, flat_kernel, pow_mul, h, start, target, weight, advance,
      Fin.sum_univ_two] using ht.comp hsub
  have hh : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique tendsto_const_nhds he
  norm_num at hh

theorem alternating_exception :
    SymmetricProposal flipProposal ∧ Connected flipProposal ∧
    (∀ i, kernel flipProposal 1 0 i i = 0) ∧
    (∀ n : ℕ, advance (kernel flipProposal 1 0 ^ (2 * n)) start 0 = 1 ∧
      advance (kernel flipProposal 1 0 ^ (2 * n + 1)) start 0 = 0) ∧
    ¬ Tendsto (fun n : ℕ => advance (kernel flipProposal 1 0 ^ n) start 0)
      atTop (𝓝 (target 1 (0 : Fin 2 → ℝ) 0)) := by
  have h : flipProposal ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, flipProposal]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_, even_exception flipProposal h⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [flipProposal]
  · intro i
    fin_cases i <;> norm_num [flipProposal, Fin.sum_univ_two]
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    by_cases hij : i = j
    · subst j
      exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      fin_cases i <;> fin_cases j <;> norm_num [flipProposal] at *
  · intro i
    rw [flat_kernel]
    fin_cases i <;> rfl
  · intro n
    rw [flat_kernel, pow_succ, pow_mul, h, one_pow, one_mul]
    norm_num [advance, Fin.sum_univ_two, start, flipProposal]

theorem disconnected_exception :
    SymmetricProposal (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ¬ Connected (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (∀ i, kernel (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 i i = 1) ∧
    ¬ Tendsto (fun n : ℕ => advance (kernel 1 1 0 ^ n) start 0)
      atTop (𝓝 (target 1 (0 : Fin 2 → ℝ) 0)) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, even_exception _ (by rw [one_pow])⟩
  · intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  · intro i
    simp [Matrix.one_apply]
  · intro i j
    simp [Matrix.one_apply, eq_comm]
  · intro hc
    have heq : ∀ j : Fin 2, Relation.ReflTransGen
        (fun x y => 0 < (1 : Matrix (Fin 2) (Fin 2) ℝ) x y) 0 j → 0 = j := by
      intro j h
      induction h with
      | refl => rfl
      | @tail j k _ he ih =>
        rw [Matrix.one_apply] at he
        split at he
        · next hjk => exact ih.trans hjk
        · exact (lt_irrefl _ he).elim
    exact (by decide : (0 : Fin 2) ≠ 1) (heq 1 (hc 0 1))
  · intro i
    simp [flat_kernel]

end Exceptions

section Measurable

open MeasureTheory

variable [MeasurableSpace S]

def moveDensity (w : S → ℝ) (p : S × S) : ENNReal :=
  ENNReal.ofReal (w p.1 * accept (w p.1) (w p.2))

def stayDensity (w : S → ℝ) (p : S × S) : ENNReal :=
  ENNReal.ofReal (w p.1 * (1 - accept (w p.1) (w p.2)))

def pairFlow (q : Measure (S × S)) (w : S → ℝ) : Measure (S × S) :=
  q.withDensity (moveDensity w) +
    (q.withDensity (stayDensity w)).map (fun p => (p.1, p.1))

omit [MeasurableSpace S] in
theorem move_formula {w : S → ℝ} (hp : ∀ x, 0 < w x) (p : S × S) :
    moveDensity w p = ENNReal.ofReal (min (w p.1) (w p.2)) := by
  rw [moveDensity, weight_accept (hp p.1)]

theorem move_measurable {w : S → ℝ} (hw : Measurable w) (hp : ∀ x, 0 < w x) :
    Measurable (moveDensity w) := by
  rw [show moveDensity w = (fun p => ENNReal.ofReal (min (w p.1) (w p.2))) from
    funext (move_formula hp)]
  exact ((hw.comp measurable_fst).min (hw.comp measurable_snd)).ennreal_ofReal

theorem density_transport {T : Type*} [MeasurableSpace T] (μ : Measure S)
    {f : S → T} (hf : Measurable f) {w : T → ENNReal} (hw : Measurable w) :
    (μ.withDensity (fun p => w (f p))).map f = (μ.map f).withDensity w := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hw hf]

theorem measurable_balance {q : Measure (S × S)} (hq : q.map Prod.swap = q)
    {w : S → ℝ} (hw : Measurable w) (hp : ∀ x, 0 < w x) :
    (pairFlow q w).map Prod.swap = pairFlow q w := by
  have hs : (fun p => moveDensity w (Prod.swap p)) = moveDensity w := by
    funext p
    rw [move_formula hp, move_formula hp, Prod.fst_swap, Prod.snd_swap, min_comm]
  have hm := density_transport q measurable_swap (move_measurable hw hp)
  rw [hq, hs] at hm
  unfold pairFlow
  rw [Measure.map_add _ _ measurable_swap, hm,
    Measure.map_map measurable_swap (measurable_fst.prodMk measurable_fst)]
  rfl

omit [MeasurableSpace S] in
theorem weight_partition {w : S → ℝ} (hp : ∀ x, 0 < w x) :
    moveDensity w + stayDensity w = fun p => ENNReal.ofReal (w p.1) := by
  funext p
  rw [Pi.add_apply, moveDensity, stayDensity, ← ENNReal.ofReal_add
    (mul_nonneg (hp p.1).le (accept_pos (hp p.1) (hp p.2)).le)
    (mul_nonneg (hp p.1).le (sub_nonneg.mpr (accept_le_one _ _)))]
  congr 1
  ring

theorem diagonal_mass (q : Measure (S × S)) {w : S → ℝ}
    (hw : Measurable w) (hp : ∀ x, 0 < w x) :
    (pairFlow q w).map Prod.fst = (q.withDensity (fun p => ENNReal.ofReal (w p.1))).map Prod.fst := by
  rw [pairFlow, Measure.map_add _ _ measurable_fst,
    Measure.map_map measurable_fst (measurable_fst.prodMk measurable_fst)]
  change (q.withDensity (moveDensity w)).map Prod.fst +
    (q.withDensity (stayDensity w)).map Prod.fst = _
  rw [← Measure.map_add _ _ measurable_fst, ← withDensity_add_left (move_measurable hw hp),
    weight_partition hp]

theorem first_marginal (q : Measure (S × S)) {w : S → ℝ}
    (hw : Measurable w) (hp : ∀ x, 0 < w x) :
    (pairFlow q w).map Prod.fst = (q.map Prod.fst).withDensity (fun x => ENNReal.ofReal (w x)) := by
  exact (diagonal_mass q hw hp).trans
    (density_transport (f := Prod.fst) (w := fun x => ENNReal.ofReal (w x)) q
      measurable_fst hw.ennreal_ofReal)

theorem measurable_stationary {q : Measure (S × S)} (hq : q.map Prod.swap = q)
    {w : S → ℝ} (hw : Measurable w) (hp : ∀ x, 0 < w x) :
    (pairFlow q w).map Prod.snd = (q.map Prod.fst).withDensity (fun x => ENNReal.ofReal (w x)) := by
  have h := congrArg (Measure.map Prod.fst) (measurable_balance hq hw hp)
  rw [Measure.map_map measurable_fst measurable_swap, first_marginal q hw hp] at h
  exact h

theorem boltzmann_pair {q : Measure (S × S)} (hq : q.map Prod.swap = q)
    (β : ℝ) {E : S → ℝ} (hE : Measurable E) {Z : ℝ} (hZ : 0 < Z) :
    let w : S → ℝ := fun x => weight β E x / Z
    (pairFlow q w).map Prod.swap = pairFlow q w ∧
      (pairFlow q w).map Prod.snd = (q.map Prod.fst).withDensity (fun x => ENNReal.ofReal (w x)) := by
  let w : S → ℝ := fun x => weight β E x / Z
  have hw : Measurable w := by unfold w weight; fun_prop
  have hp : ∀ x, 0 < w x := fun x => div_pos (weight_pos β E x) hZ
  exact ⟨measurable_balance hq hw hp, measurable_stationary hq hw hp⟩

end Measurable

end W35A.Metropolis

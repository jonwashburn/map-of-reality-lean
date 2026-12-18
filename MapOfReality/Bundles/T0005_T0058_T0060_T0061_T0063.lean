import Mathlib

/-!
# T-0005, T-0058, T-0060, T-0061, T-0063: cycles, coefficients of performance, latent heat,
# the triple point and the Ehrenfest classification

Standalone file: `import Mathlib` only. Five parts, one namespace each.

* `W23T0005` (Kelvin-Planck). Part A: a cyclic machine with finitely many reservoirs that obeys
  the first law (`U₁ - U₀ = ∑ Q - W`) and the second law (the universe entropy, body plus
  reservoirs with reservoir `i` changing by `-Q i / T i`, does not fall) obeys the Clausius
  inequality; with one reservoir at `T > 0` its work is `W = Q ≤ 0`, zero exactly when reversible.
  Part B: finite-state engines of record ticks (strokes move the levels at a fixed holding; ticks
  push the holding by a stochastic matrix keeping a bath's Gibbs law) obey both laws, with universe
  entropy change equal to the sum of the relative-entropy drops; so they obey Kelvin-Planck. Part C:
  with no entropy assumed, for two-reservoir machines that can be run together and include the
  Carnot machines, Kelvin-Planck, the Clausius statement and the Clausius inequality are equivalent,
  with explicit composite violators.
* `W23T0058` (coefficients of performance). For `0 < TC < TH`, `QC > 0`, `W > 0`, the first law
  and the second law: `QC / W ≤ TC / (TH - TC)` and `QH / W ≤ TH / (TH - TC)`, each with equality
  exactly when the universe entropy change is zero, with the exact losses; an ideal-gas Carnot
  refrigerator computed from `∫ P dV` attains both.
* `W23T0060` (latent heat). The Gibbs differential `dg = -s dT + v dP` from `du = T ds - P dv`;
  equal Gibbs energies from the greatest universe entropy of a two-phase mixture; latent heat
  `L = Δu + P Δv = Δh = T Δs`; the Clausius-Clapeyron slope; the first-order kink.
* `W23T0061` (triple point). The Jacobian determinant of `(g₁ - g₂, g₁ - g₃)` is
  `(s₃ - s₁) (v₂ - v₁) - (s₂ - s₁) (v₃ - v₁)`, nonzero exactly when the jumps are not proportional;
  then the triple point is isolated and, by Banach's contraction theorem, persists uniquely under
  every C¹-small change of the three phases, with a linear bound on its displacement.
* `W23T0063` (Ehrenfest). The order of a transition is the least order of a nonzero derivative of
  the Gibbs difference, equivalently of a nonzero jump of a derivative of the free energy; orders
  one and two are characterized; the Ehrenfest equations and the Prigogine-Defay equality; vanishing
  along every smooth curve; a witness of every order.

## Scope notes

* Lean's division is total (`x / 0 = 0`); every theorem that divides states the hypothesis
  (`T > 0`, `W ≠ 0`, `TH - TC > 0`, `v ≠ 0`, ...) under which the quotient is the physical one, except
  `Process.clausius`, which holds for any temperatures with total division.
* `Real.log` appears only at positive arguments (`Real.log (V₂ / V₁)` with `0 < V₁ < V₂`, and the
  entropy `negMulLog`, which is `-x log x` with value `0` at `0`).
* `fderiv` and `iteratedFDeriv` are total (`0` where a function is not differentiable). The
  readings `entropyOf`, `volumeOf`, `sOf`, `vOf`, `dTT`, `dTP`, `dPP` are physical where the stated
  differentiability (`HasFDerivAt`, `HasStrictFDerivAt`, `ContDiffAt`) holds; each theorem states
  the differentiability it uses.
-/

noncomputable section

namespace W23T0005

open Real Finset

/-! ## T-0005, Part A. Cyclic machines obeying the first and second laws: Kelvin-Planck

A machine's working body runs once in contact with finitely many reservoirs `i : ι` at fixed
temperatures `T i`. It takes heat `Q i` from reservoir `i` (a negative value is heat given) and
delivers work `W`. Its energy and entropy are state functions, with values `U₀, S₀` at the start
and `U₁, S₁` at the end. A reservoir at fixed temperature `T i` that gives up heat `Q i` changes its
entropy by `-Q i / T i`. -/

section Macro

/-- One run of a machine in contact with finitely many reservoirs. -/
structure Process (ι : Type*) where
  /-- the heat the body takes from reservoir `i` -/
  Q : ι → ℝ
  /-- the work the body delivers -/
  W : ℝ
  /-- the body's energy at the start -/
  U₀ : ℝ
  /-- the body's energy at the end -/
  U₁ : ℝ
  /-- the body's entropy at the start -/
  S₀ : ℝ
  /-- the body's entropy at the end -/
  S₁ : ℝ

variable {ι : Type*} [Fintype ι]

/-- The first law for the run: the body's energy change is the heat taken minus the work delivered,
`U₁ - U₀ = ∑ i, Q i - W`. -/
def Process.FirstLaw (c : Process ι) : Prop :=
  c.U₁ - c.U₀ = ∑ i, c.Q i - c.W

/-- The run is a cycle: the body's state functions return, `U₁ = U₀` and `S₁ = S₀`. -/
def Process.Cyclic (c : Process ι) : Prop :=
  c.U₁ = c.U₀ ∧ c.S₁ = c.S₀

/-- The entropy change of the universe (body and reservoirs) over the run:
`(S₁ - S₀) + ∑ i, -Q i / T i`. -/
def Process.dSuniv (T : ι → ℝ) (c : Process ι) : ℝ :=
  (c.S₁ - c.S₀) + ∑ i, -c.Q i / T i

/-- The second law for the run: the entropy of the universe does not fall, `0 ≤ dSuniv T c`. -/
def Process.SecondLaw (T : ι → ℝ) (c : Process ι) : Prop :=
  0 ≤ c.dSuniv T

/-- Over a cycle the first law gives `W = ∑ i, Q i`. -/
theorem Process.work_eq_sum (c : Process ι) (h1 : c.FirstLaw) (hc : c.Cyclic) :
    c.W = ∑ i, c.Q i := by
  unfold Process.FirstLaw at h1
  rw [hc.1, sub_self] at h1
  linarith

/-- Over a cycle the entropy change of the universe is `-∑ i, Q i / T i`. -/
theorem Process.dSuniv_of_cyclic (T : ι → ℝ) (c : Process ι) (hc : c.Cyclic) :
    c.dSuniv T = -∑ i, c.Q i / T i := by
  unfold Process.dSuniv
  rw [hc.2, sub_self, zero_add, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The Clausius inequality** for every cycle obeying the second law: `∑ i, Q i / T i ≤ 0`
(any temperatures `T`; `/` is Lean's total division). -/
theorem Process.clausius (T : ι → ℝ) (c : Process ι) (hc : c.Cyclic) (h2 : c.SecondLaw T) :
    ∑ i, c.Q i / T i ≤ 0 := by
  have := c.dSuniv_of_cyclic T hc
  unfold Process.SecondLaw at h2
  linarith

/-- **Kelvin-Planck.** A cyclic machine obeying the first and second laws that exchanges heat with a
single reservoir `i₀` at temperature `T i₀ > 0` (every other `Q j` is zero) delivers work `W ≤ 0`;
`W = Q i₀`; and `W = 0` exactly when the run is reversible (`dSuniv T c = 0`). -/
theorem Process.kelvin_planck (T : ι → ℝ) (c : Process ι) (h1 : c.FirstLaw) (hc : c.Cyclic)
    (h2 : c.SecondLaw T) (i₀ : ι) (hT : 0 < T i₀) (hsingle : ∀ j, j ≠ i₀ → c.Q j = 0) :
    c.W = c.Q i₀ ∧ c.W ≤ 0 ∧ (c.W = 0 ↔ c.dSuniv T = 0) := by
  classical
  have hsumQ : ∑ i, c.Q i = c.Q i₀ :=
    Finset.sum_eq_single i₀ (fun j _ hj => hsingle j hj) (fun h => absurd (mem_univ i₀) h)
  have hsumQT : ∑ i, c.Q i / T i = c.Q i₀ / T i₀ :=
    Finset.sum_eq_single i₀ (fun j _ hj => by rw [hsingle j hj, zero_div])
      (fun h => absurd (mem_univ i₀) h)
  have hW : c.W = c.Q i₀ := by rw [c.work_eq_sum h1 hc, hsumQ]
  have hcl := c.clausius T hc h2
  rw [hsumQT] at hcl
  have hQ : c.Q i₀ ≤ 0 := by
    by_contra hq
    push_neg at hq
    have : 0 < c.Q i₀ / T i₀ := div_pos hq hT
    linarith
  have hd : c.dSuniv T = -(c.Q i₀ / T i₀) := by rw [c.dSuniv_of_cyclic T hc, hsumQT]
  refine ⟨hW, hW ▸ hQ, ?_⟩
  rw [hW, hd, neg_eq_zero, div_eq_zero_iff]
  constructor
  · intro h; exact Or.inl h
  · rintro (h | h)
    · exact h
    · exact absurd h hT.ne'

/-- No cyclic machine obeying the two laws converts heat from a single reservoir at a positive
temperature entirely into positive work. -/
theorem Process.no_positive_work (T : ι → ℝ) (c : Process ι) (h1 : c.FirstLaw) (hc : c.Cyclic)
    (h2 : c.SecondLaw T) (i₀ : ι) (hT : 0 < T i₀) (hsingle : ∀ j, j ≠ i₀ → c.Q j = 0) :
    ¬ 0 < c.W := by
  have := (c.kelvin_planck T h1 hc h2 i₀ hT hsingle).2.1
  linarith

/-- The two outcomes allowed by Kelvin-Planck both occur, for every reservoir temperature `T₀ > 0`:
a reversible cycle with `W = 0`, and a cycle that turns work `1` into heat given to the reservoir,
with `W = -1` and `dSuniv = 1 / T₀ > 0`. -/
theorem single_reservoir_examples {T₀ : ℝ} (hT : 0 < T₀) :
    let rev : Process Unit := ⟨fun _ => 0, 0, 0, 0, 0, 0⟩
    let fric : Process Unit := ⟨fun _ => -1, -1, 0, 0, 0, 0⟩
    (rev.FirstLaw ∧ rev.Cyclic ∧ rev.SecondLaw (fun _ => T₀) ∧ rev.W = 0 ∧
        rev.dSuniv (fun _ => T₀) = 0) ∧
      (fric.FirstLaw ∧ fric.Cyclic ∧ fric.SecondLaw (fun _ => T₀) ∧ fric.W = -1 ∧
        fric.dSuniv (fun _ => T₀) = 1 / T₀) := by
  intro rev fric
  have hd : fric.dSuniv (fun _ => T₀) = 1 / T₀ := by
    simp [fric, Process.dSuniv]
  refine ⟨⟨?_, ⟨rfl, rfl⟩, ?_, rfl, ?_⟩, ⟨?_, ⟨rfl, rfl⟩, ?_, rfl, hd⟩⟩
  · simp [rev, Process.FirstLaw]
  · simp [rev, Process.SecondLaw, Process.dSuniv]
  · simp [rev, Process.dSuniv]
  · simp [fric, Process.FirstLaw]
  · unfold Process.SecondLaw; rw [hd]; positivity

/-- The decoy: a cycle that takes heat `1` from a single reservoir and delivers work `1` obeys the
first law and returns to its start, but its universe entropy change is `-1 / T₀ < 0`; so it is
exactly the second law that excludes it. -/
theorem perpetual_second_kind_breaks_second_law {T₀ : ℝ} (hT : 0 < T₀) :
    let pm : Process Unit := ⟨fun _ => 1, 1, 0, 0, 0, 0⟩
    pm.FirstLaw ∧ pm.Cyclic ∧ 0 < pm.W ∧ pm.dSuniv (fun _ => T₀) = -1 / T₀ ∧
      ¬ pm.SecondLaw (fun _ => T₀) := by
  intro pm
  have hd : pm.dSuniv (fun _ => T₀) = -1 / T₀ := by
    simp [pm, Process.dSuniv]
  refine ⟨?_, ⟨rfl, rfl⟩, by norm_num [pm], hd, ?_⟩
  · simp [pm, Process.FirstLaw]
  · unfold Process.SecondLaw; rw [hd]
    have : 0 < 1 / T₀ := by positivity
    rw [neg_div]; linarith

end Macro

/-! ## T-0005, Part B. The microscopic engine: finite-state record ticks with baths

The two laws of Part A are theorems for engines built from record ticks. The working body has
finitely many states `ι`; its levels (energies) `E k` and its holding (law over the states) `p k`
change step by step. A stroke moves the levels at a fixed holding (work); a tick in contact with
bath `b` keeps the levels and pushes the holding by a stochastic matrix that keeps the bath's Gibbs
law at coldness `β b` (heat). -/

section Core

/-- A law on a finite set of states: nonnegative weights with total one. -/
def IsLaw {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The entropy of a law in units of Boltzmann's constant:
`ent p = ∑ i, negMulLog (p i)`, that is `-∑ i, p i * log (p i)` (with `0 * log 0 = 0`). -/
def ent {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, negMulLog (p i)

/-- The partition function `pf β E = ∑ i, exp (-(β * E i))` of levels `E` at coldness `β`. -/
def pf {ι : Type*} [Fintype ι] (β : ℝ) (E : ι → ℝ) : ℝ :=
  ∑ i, exp (-(β * E i))

/-- The Gibbs law (the Boltzmann weights) `exp (-(β * E i)) / pf β E`. -/
def gibbs {ι : Type*} [Fintype ι] (β : ℝ) (E : ι → ℝ) (i : ι) : ℝ :=
  exp (-(β * E i)) / pf β E

/-- The mean `∑ i, p i * E i` of `E` under `p`. -/
def mean {ι : Type*} [Fintype ι] (p E : ι → ℝ) : ℝ :=
  ∑ i, p i * E i

/-- The relative entropy `∑ i, p i * log (p i / g i)` of `p` to `g`. -/
def relEnt {ι : Type*} [Fintype ι] (p g : ι → ℝ) : ℝ :=
  ∑ i, p i * log (p i / g i)

/-- The holding after one step through the matrix `M`: `(push M p) j = ∑ i, p i * M i j`. -/
def push {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (p : ι → ℝ) (j : ι) : ℝ :=
  ∑ i, p i * M i j

/-- A stochastic matrix: nonnegative entries, each row sums to one. -/
def IsStoch {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j = 1

/-- The matrix `M` keeps the law `g`: `push M g = g`. -/
def Keeps {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (g : ι → ℝ) : Prop :=
  ∀ j, push M g j = g j

theorem pf_pos {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (E : ι → ℝ) : 0 < pf β E :=
  Finset.sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem gibbs_pos {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (E : ι → ℝ) (i : ι) :
    0 < gibbs β E i :=
  div_pos (exp_pos _) (pf_pos β E)

theorem gibbs_isLaw {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (E : ι → ℝ) :
    IsLaw (gibbs β E) := by
  refine ⟨fun i => (gibbs_pos β E i).le, ?_⟩
  unfold gibbs
  rw [← Finset.sum_div]
  exact div_self (pf_pos β E).ne'

theorem log_gibbs {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (E : ι → ℝ) (i : ι) :
    log (gibbs β E i) = -(β * E i) - log (pf β E) := by
  unfold gibbs
  rw [log_div (exp_pos _).ne' (pf_pos β E).ne', log_exp]

/-- `p * log (p / g) = p * log p - p * log g` for `g > 0` and every real `p`. -/
theorem mul_log_div_eq (p : ℝ) {g : ℝ} (hg : 0 < g) :
    p * log (p / g) = p * log p - p * log g := by
  rcases eq_or_ne p 0 with h | h
  · simp [h]
  · rw [log_div h hg.ne']; ring

/-- The relative entropy to the Gibbs law: `relEnt p (gibbs β E) = -ent p + β * mean p E + log (pf β E)`
for every law `p`. -/
theorem relEnt_gibbs {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ) (E : ι → ℝ) {p : ι → ℝ}
    (hp : IsLaw p) :
    relEnt p (gibbs β E) = -ent p + β * mean p E + log (pf β E) := by
  have h1 : ∀ i, p i * log (p i / gibbs β E i)
      = -negMulLog (p i) + β * (p i * E i) + p i * log (pf β E) := by
    intro i
    rw [mul_log_div_eq _ (gibbs_pos β E i), log_gibbs, negMulLog]
    ring
  unfold relEnt ent mean
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hp.2, one_mul]

/-- One term of the relative entropy is at least `p - g` (for `p ≥ 0`, `g > 0`). -/
theorem mul_log_div_ge (p : ℝ) {g : ℝ} (hp : 0 ≤ p) (hg : 0 < g) :
    p - g ≤ p * log (p / g) := by
  rcases hp.eq_or_lt with h | h
  · subst h; simp [hg.le]
  · have hy : 0 < p / g := div_pos h hg
    have := one_sub_inv_le_log_of_pos hy
    have e : p * (1 - (p / g)⁻¹) = p - g := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left this h.le]

/-- The bound `mul_log_div_ge` is strict when `p ≠ g` (for `p ≥ 0`, `g > 0`). -/
theorem mul_log_div_gt (p : ℝ) {g : ℝ} (hp : 0 ≤ p) (hg : 0 < g) (hne : p ≠ g) :
    p - g < p * log (p / g) := by
  rcases hp.eq_or_lt with h | h
  · subst h; simp [hg]
  · have hy : 0 < g / p := div_pos hg h
    have hy1 : g / p ≠ 1 := by
      intro h1; apply hne; field_simp at h1; linarith
    have := log_lt_sub_one_of_pos hy hy1
    have e : log (p / g) = -log (g / p) := by
      rw [← log_inv, inv_div]
    rw [e]
    have e2 : p * (g / p - 1) = g - p := by field_simp
    nlinarith [mul_lt_mul_of_pos_left this h]

/-- Gibbs' inequality: the relative entropy of a law to a positive law is nonnegative. -/
theorem relEnt_nonneg {ι : Type*} [Fintype ι] {p g : ι → ℝ} (hp : IsLaw p) (hg : IsLaw g)
    (hgpos : ∀ i, 0 < g i) : 0 ≤ relEnt p g := by
  have h : ∑ i, (p i - g i) ≤ relEnt p g :=
    Finset.sum_le_sum fun i _ => mul_log_div_ge (p i) (hp.1 i) (hgpos i)
  rw [Finset.sum_sub_distrib, hp.2, hg.2, sub_self] at h
  exact h

/-- The relative entropy of a law to a positive law is zero exactly when the two laws are equal. -/
theorem relEnt_eq_zero_iff {ι : Type*} [Fintype ι] {p g : ι → ℝ} (hp : IsLaw p) (hg : IsLaw g)
    (hgpos : ∀ i, 0 < g i) : relEnt p g = 0 ↔ p = g := by
  constructor
  · intro h0
    have hsum : ∑ i, (p i * log (p i / g i) - (p i - g i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp.2, hg.2]
      unfold relEnt at h0; rw [h0]; ring
    have hnn : ∀ i ∈ (univ : Finset ι), 0 ≤ p i * log (p i / g i) - (p i - g i) :=
      fun i _ => sub_nonneg.2 (mul_log_div_ge (p i) (hp.1 i) (hgpos i))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum
    funext i
    by_contra hne
    have := mul_log_div_gt (p i) (hp.1 i) (hgpos i) hne
    have := hz i (mem_univ i)
    linarith
  · rintro rfl
    unfold relEnt
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [div_self (hgpos i).ne', log_one, mul_zero]

theorem push_nonneg {ι : Type*} [Fintype ι] {M : ι → ι → ℝ} (hM : IsStoch M) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (j : ι) : 0 ≤ push M p j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hM.1 i j)

theorem sum_push {ι : Type*} [Fintype ι] {M : ι → ι → ℝ} (hM : IsStoch M) (p : ι → ℝ) :
    ∑ j, push M p j = ∑ i, p i := by
  unfold push
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, hM.2 i, mul_one]

theorem push_isLaw {ι : Type*} [Fintype ι] {M : ι → ι → ℝ} (hM : IsStoch M) {p : ι → ℝ}
    (hp : IsLaw p) : IsLaw (push M p) :=
  ⟨push_nonneg hM hp.1, by rw [sum_push hM, hp.2]⟩

/-- The pointwise step of the data-processing inequality. -/
theorem dpi_term {a m g q gq : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (hg : 0 < g) (hgq : 0 < gq)
    (hq : a * m ≤ q) :
    a * m - g * m * (q / gq) ≤ a * m * (log (a / g) - log (q / gq)) := by
  rcases (mul_nonneg ha hm).eq_or_lt with h | h
  · have hq0 : 0 ≤ q := by rw [← h] at hq; exact hq
    rw [← h, zero_mul, zero_sub, neg_nonpos]
    exact mul_nonneg (mul_nonneg hg.le hm) (div_nonneg hq0 hgq.le)
  · have ha' : 0 < a := by
      rcases ha.eq_or_lt with h' | h'
      · rw [← h', zero_mul] at h; exact absurd h (lt_irrefl 0)
      · exact h'
    have hm' : 0 < m := by
      rcases hm.eq_or_lt with h' | h'
      · rw [← h', mul_zero] at h; exact absurd h (lt_irrefl 0)
      · exact h'
    have hq' : 0 < q := lt_of_lt_of_le h hq
    have hy : 0 < (a / g) / (q / gq) := div_pos (div_pos ha' hg) (div_pos hq' hgq)
    have hl := one_sub_inv_le_log_of_pos hy
    rw [log_div (div_pos ha' hg).ne' (div_pos hq' hgq).ne'] at hl
    have e : a * m * (1 - ((a / g) / (q / gq))⁻¹) = a * m - g * m * (q / gq) := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hl h.le]

/-- Data processing for relative entropy: a stochastic step that keeps a positive law `g` never
raises the relative entropy to `g`. -/
theorem relEnt_push_le {ι : Type*} [Fintype ι] {M : ι → ι → ℝ} (hM : IsStoch M) {g : ι → ℝ}
    (hg : ∀ i, 0 < g i) (hk : Keeps M g) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    relEnt (push M p) g ≤ relEnt p g := by
  set q := push M p with hqdef
  have hqi : ∀ i j, p i * M i j ≤ q j := fun i j =>
    Finset.single_le_sum (f := fun i => p i * M i j)
      (fun i _ => mul_nonneg (hp i) (hM.1 i j)) (mem_univ i)
  have key : ∀ i j, p i * M i j - g i * M i j * (q j / g j)
      ≤ p i * M i j * (log (p i / g i) - log (q j / g j)) :=
    fun i j => dpi_term (hp i) (hM.1 i j) (hg i) (hg j) (hqi i j)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ univ) => key i j
  have lhs : ∑ i, ∑ j, (p i * M i j - g i * M i j * (q j / g j)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    have h1 : ∑ i, ∑ j, p i * M i j = ∑ i, p i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, hM.2 i, mul_one]
    have h2 : ∑ i, ∑ j, g i * M i j * (q j / g j) = ∑ j, q j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      have := hk j
      unfold push at this
      rw [this, mul_div_cancel₀ _ (hg j).ne']
    rw [h1, h2, hqdef, sum_push hM, sub_self]
  have rhs : ∑ i, ∑ j, p i * M i j * (log (p i / g i) - log (q j / g j))
      = relEnt p g - relEnt q g := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · unfold relEnt
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hM.2 i, mul_one]
    · unfold relEnt
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hqdef]
      rfl
  rw [lhs, rhs] at hsum
  linarith

/-- The exact entropy balance of one tick: for a stochastic `M` keeping the Gibbs law at `β`,
`ent (push M p) - ent p - β * (mean (push M p) E - mean p E)` equals the drop of the relative entropy
to the Gibbs law. -/
theorem tick_balance {ι : Type*} [Fintype ι] [Nonempty ι] {M : ι → ι → ℝ} (hM : IsStoch M)
    (β : ℝ) (E : ι → ℝ) {p : ι → ℝ} (hp : IsLaw p) :
    ent (push M p) - ent p - β * (mean (push M p) E - mean p E)
      = relEnt p (gibbs β E) - relEnt (push M p) (gibbs β E) := by
  rw [relEnt_gibbs β E hp, relEnt_gibbs β E (push_isLaw hM hp)]
  ring

/-- The Clausius inequality for one tick: a stochastic step that keeps the bath's Gibbs law at `β`
raises the entropy by at least `β` times the heat it takes, `β * Q ≤ ΔS`. -/
theorem clausius_tick {ι : Type*} [Fintype ι] [Nonempty ι] {M : ι → ι → ℝ} (hM : IsStoch M)
    (β : ℝ) (E : ι → ℝ) (hk : Keeps M (gibbs β E)) {p : ι → ℝ} (hp : IsLaw p) :
    β * (mean (push M p) E - mean p E) ≤ ent (push M p) - ent p := by
  have h1 := tick_balance hM β E hp
  have h2 := relEnt_push_le hM (gibbs_pos β E) hk hp.1
  linarith

end Core

/-! ### Engines of record ticks

An engine run is a finite sequence of steps on a finite set of states `ι`. At time `k` the levels
are `E k` and the holding (the law over the states) is `p k`. A step is either a stroke, in which
the levels move and the holding is kept, or a tick in contact with a bath `b`, in which the levels
are kept and the holding is pushed by a stochastic matrix that keeps the bath's Gibbs law at its
coldness `β b`. The heat a step takes is the change of the mean energy at fixed levels; the work done
on the system is the change of the mean energy at a fixed holding. -/

section Engine

/-- An engine run: levels `E k`, holdings `p k`, and a label for each step (`none` a stroke,
`some b` a tick with bath `b`). -/
structure TickRun (ι B : Type*) where
  /-- the number of steps -/
  n : ℕ
  /-- the levels at time `k` -/
  E : ℕ → ι → ℝ
  /-- the holding at time `k` -/
  p : ℕ → ι → ℝ
  /-- the label of step `k` -/
  bath : ℕ → Option B

/-- The run is a cyclic engine of record ticks for the bath coldnesses `β`. -/
structure TickRun.IsTickEngine {ι B : Type*} [Fintype ι] (R : TickRun ι B) (β : B → ℝ) : Prop where
  law0 : IsLaw (R.p 0)
  stroke : ∀ k < R.n, R.bath k = none → R.p (k + 1) = R.p k
  tick : ∀ k < R.n, ∀ b, R.bath k = some b → R.E (k + 1) = R.E k ∧
    ∃ M : ι → ι → ℝ, IsStoch M ∧ Keeps M (gibbs (β b) (R.E k)) ∧ R.p (k + 1) = push M (R.p k)
  closes_p : R.p R.n = R.p 0
  closes_E : R.E R.n = R.E 0

/-- The heat taken by the system at step `k`: the mean-energy change at the levels `E k`. -/
def TickRun.heat {ι B : Type*} [Fintype ι] (R : TickRun ι B) (k : ℕ) : ℝ :=
  mean (R.p (k + 1)) (R.E k) - mean (R.p k) (R.E k)

/-- The work done on the system at step `k`: the mean-energy change at the holding `p (k + 1)`. -/
def TickRun.work {ι B : Type*} [Fintype ι] (R : TickRun ι B) (k : ℕ) : ℝ :=
  mean (R.p (k + 1)) (R.E (k + 1)) - mean (R.p (k + 1)) (R.E k)

/-- The heat taken from bath `b` over the run. -/
def TickRun.Q {ι B : Type*} [Fintype ι] [DecidableEq B] (R : TickRun ι B) (b : B) : ℝ :=
  ∑ k ∈ range R.n, if R.bath k = some b then R.heat k else 0

/-- The total work done on the system over the run. -/
def TickRun.Win {ι B : Type*} [Fintype ι] (R : TickRun ι B) : ℝ :=
  ∑ k ∈ range R.n, R.work k

/-- The coldness felt at step `k`: `β b` on a tick with bath `b`, zero on a stroke. -/
def TickRun.coef {ι B : Type*} (R : TickRun ι B) (β : B → ℝ) (k : ℕ) : ℝ :=
  match R.bath k with
  | none => 0
  | some b => β b

/-- The drop of the relative entropy to the bath's Gibbs law at step `k` (zero on a stroke). -/
def TickRun.drop {ι B : Type*} [Fintype ι] (R : TickRun ι B) (β : B → ℝ) (k : ℕ) : ℝ :=
  match R.bath k with
  | none => 0
  | some b => relEnt (R.p k) (gibbs (β b) (R.E k)) - relEnt (R.p (k + 1)) (gibbs (β b) (R.E k))

theorem TickRun.IsTickEngine.law {ι B : Type*} [Fintype ι] {R : TickRun ι B} {β : B → ℝ}
    (h : R.IsTickEngine β) : ∀ k ≤ R.n, IsLaw (R.p k) := by
  intro k
  induction k with
  | zero => intro _; exact h.law0
  | succ k ih =>
    intro hk
    have hk' : k < R.n := hk
    have hp := ih hk'.le
    cases hb : R.bath k with
    | none => rw [h.stroke k hk' hb]; exact hp
    | some b =>
      obtain ⟨_, M, hM, _, hpush⟩ := (h.tick k hk' b hb)
      rw [hpush]; exact push_isLaw hM hp

/-- The entropy balance of each step: `ΔS - coef * heat = drop`. -/
theorem TickRun.IsTickEngine.step_balance {ι B : Type*} [Fintype ι] [Nonempty ι] {R : TickRun ι B}
    {β : B → ℝ} (h : R.IsTickEngine β) {k : ℕ} (hk : k < R.n) :
    ent (R.p (k + 1)) - ent (R.p k) - R.coef β k * R.heat k = R.drop β k := by
  unfold TickRun.coef TickRun.drop
  cases hb : R.bath k with
  | none =>
    simp only
    rw [h.stroke k hk hb]; ring
  | some b =>
    simp only
    obtain ⟨_, M, hM, _, hpush⟩ := (h.tick k hk b hb)
    have := tick_balance hM (β b) (R.E k) (h.law k hk.le)
    unfold TickRun.heat
    rw [hpush]
    linarith

theorem TickRun.IsTickEngine.drop_nonneg {ι B : Type*} [Fintype ι] [Nonempty ι] {R : TickRun ι B}
    {β : B → ℝ} (h : R.IsTickEngine β) {k : ℕ} (hk : k < R.n) : 0 ≤ R.drop β k := by
  unfold TickRun.drop
  cases hb : R.bath k with
  | none => simp
  | some b =>
    simp only
    obtain ⟨_, M, hM, hK, hpush⟩ := (h.tick k hk b hb)
    rw [hpush, sub_nonneg]
    exact relEnt_push_le hM (gibbs_pos _ _) hK (h.law k hk.le).1

/-- Regrouping: `∑ b, β b * Q b` is the sum over the steps of `coef * heat`. -/
theorem TickRun.sum_beta_Q {ι B : Type*} [Fintype ι] [Fintype B] [DecidableEq B] (R : TickRun ι B)
    (β : B → ℝ) : ∑ b, β b * R.Q b = ∑ k ∈ range R.n, R.coef β k * R.heat k := by
  unfold TickRun.Q
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold TickRun.coef
  cases hb : R.bath k with
  | none => simp
  | some b0 =>
    simp only [Option.some.injEq, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq univ b0 (fun b => β b * R.heat k)]
    simp

/-- **The exact entropy production of a tick engine.** Over a cycle, `-∑ b, β b * Q b` equals the
sum over the steps of the drops of the relative entropy to the bath's Gibbs law. -/
theorem TickRun.IsTickEngine.production_eq {ι B : Type*} [Fintype ι] [Nonempty ι] [Fintype B]
    [DecidableEq B] {R : TickRun ι B} {β : B → ℝ} (h : R.IsTickEngine β) :
    -∑ b, β b * R.Q b = ∑ k ∈ range R.n, R.drop β k := by
  rw [TickRun.sum_beta_Q]
  have hsum : ∑ k ∈ range R.n, (ent (R.p (k + 1)) - ent (R.p k) - R.coef β k * R.heat k)
      = ∑ k ∈ range R.n, R.drop β k :=
    Finset.sum_congr rfl fun k hk => h.step_balance (mem_range.1 hk)
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => ent (R.p k)), h.closes_p,
    sub_self, zero_sub] at hsum
  exact hsum

/-- **The Clausius inequality for every engine of record ticks:** `∑ b, β b * Q b ≤ 0`. -/
theorem TickRun.IsTickEngine.clausius {ι B : Type*} [Fintype ι] [Nonempty ι] [Fintype B]
    [DecidableEq B] {R : TickRun ι B} {β : B → ℝ} (h : R.IsTickEngine β) :
    ∑ b, β b * R.Q b ≤ 0 := by
  have h1 := h.production_eq
  have h2 : 0 ≤ ∑ k ∈ range R.n, R.drop β k :=
    Finset.sum_nonneg fun k hk => h.drop_nonneg (mem_range.1 hk)
  linarith

/-- The Clausius sum is zero exactly when every tick keeps the relative entropy to its bath's
Gibbs law. -/
theorem TickRun.IsTickEngine.clausius_eq_zero_iff {ι B : Type*} [Fintype ι] [Nonempty ι] [Fintype B]
    [DecidableEq B] {R : TickRun ι B} {β : B → ℝ} (h : R.IsTickEngine β) :
    ∑ b, β b * R.Q b = 0 ↔ ∀ k < R.n, R.drop β k = 0 := by
  have h1 := h.production_eq
  constructor
  · intro h0 k hk
    rw [h0, neg_zero] at h1
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j hj => h.drop_nonneg (mem_range.1 hj)).1
      h1.symm k (mem_range.2 hk)
  · intro h0
    have : ∑ k ∈ range R.n, R.drop β k = 0 :=
      Finset.sum_eq_zero fun k hk => h0 k (mem_range.1 hk)
    linarith

theorem TickRun.heat_stroke {ι B : Type*} [Fintype ι] {R : TickRun ι B} {β : B → ℝ}
    (h : R.IsTickEngine β) {k : ℕ} (hk : k < R.n) (hb : R.bath k = none) : R.heat k = 0 := by
  unfold TickRun.heat; rw [h.stroke k hk hb, sub_self]

/-- **The first law over the cycle:** the work done on the system plus the heats taken from all
baths is zero. -/
theorem TickRun.IsTickEngine.first_law {ι B : Type*} [Fintype ι] [Fintype B] [DecidableEq B]
    {R : TickRun ι B} {β : B → ℝ} (h : R.IsTickEngine β) : R.Win + ∑ b, R.Q b = 0 := by
  have hQ : ∑ b, R.Q b = ∑ k ∈ range R.n, R.heat k := by
    unfold TickRun.Q
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    cases hb : R.bath k with
    | none => simp [TickRun.heat_stroke h (mem_range.1 hk) hb]
    | some b0 =>
      simp only [Option.some.injEq]
      rw [Finset.sum_ite_eq univ b0 (fun _ => R.heat k)]
      simp
  rw [hQ]
  unfold TickRun.Win
  rw [← Finset.sum_add_distrib]
  have e : ∀ k, R.work k + R.heat k
      = mean (R.p (k + 1)) (R.E (k + 1)) - mean (R.p k) (R.E k) := by
    intro k; unfold TickRun.work TickRun.heat; ring
  simp only [e]
  rw [Finset.sum_range_sub (fun k => mean (R.p k) (R.E k)), h.closes_p, h.closes_E, sub_self]


end Engine

/-! ### The tick engine obeys the first and second laws of Part A -/

section TickLaws

/-- The macroscopic record of a tick run: heat `Q b` from bath `b`, work delivered `-Win`, energies
`mean (p 0) (E 0)` and `mean (p n) (E n)`, entropies `ent (p 0)` and `ent (p n)`. -/
def TickRun.toProcess {ι B : Type*} [Fintype ι] [DecidableEq B] (R : TickRun ι B) : Process B :=
  ⟨R.Q, -R.Win, mean (R.p 0) (R.E 0), mean (R.p R.n) (R.E R.n), ent (R.p 0), ent (R.p R.n)⟩

/-- Every cyclic tick engine obeys the first law of Part A and is a cycle; with bath temperatures
`T b = 1 / β b` its universe entropy change is the sum of the relative-entropy drops of its ticks,
so it obeys the second law. -/
theorem TickRun.IsTickEngine.laws {ι B : Type*} [Fintype ι] [Nonempty ι] [Fintype B]
    [DecidableEq B] {R : TickRun ι B} {β : B → ℝ} (h : R.IsTickEngine β) :
    R.toProcess.FirstLaw ∧ R.toProcess.Cyclic ∧
      R.toProcess.dSuniv (fun b => 1 / β b) = ∑ k ∈ range R.n, R.drop β k ∧
      R.toProcess.SecondLaw (fun b => 1 / β b) := by
  have hcyc : R.toProcess.Cyclic := by
    refine ⟨?_, ?_⟩
    · show mean (R.p R.n) (R.E R.n) = mean (R.p 0) (R.E 0)
      rw [h.closes_p, h.closes_E]
    · show ent (R.p R.n) = ent (R.p 0)
      rw [h.closes_p]
  have hd : R.toProcess.dSuniv (fun b => 1 / β b) = ∑ k ∈ range R.n, R.drop β k := by
    rw [R.toProcess.dSuniv_of_cyclic _ hcyc, ← h.production_eq]
    show -∑ b, R.Q b / (1 / β b) = -∑ b, β b * R.Q b
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [one_div, div_inv_eq_mul, mul_comm]
  refine ⟨?_, hcyc, hd, ?_⟩
  · have hf := h.first_law
    show mean (R.p R.n) (R.E R.n) - mean (R.p 0) (R.E 0) = ∑ b, R.Q b - -R.Win
    rw [h.closes_p, h.closes_E, sub_self]
    linarith
  · unfold Process.SecondLaw
    rw [hd]
    exact Finset.sum_nonneg fun k hk => h.drop_nonneg (mem_range.1 hk)

/-- **Kelvin-Planck for tick engines.** A cyclic tick engine with a single bath at coldness `β > 0`
(temperature `1 / β`) delivers work `-Win ≤ 0`, equal to the heat `Q ()` it takes; and it delivers
zero work exactly when every tick keeps the relative entropy to the bath's Gibbs law. -/
theorem tick_kelvin_planck {ι : Type*} [Fintype ι] [Nonempty ι] {R : TickRun ι Unit} {β : ℝ}
    (hβ : 0 < β) (h : R.IsTickEngine (fun _ => β)) :
    -R.Win = R.Q () ∧ -R.Win ≤ 0 ∧
      (-R.Win = 0 ↔ ∀ k < R.n, R.drop (fun _ => β) k = 0) := by
  obtain ⟨h1, hc, hd, h2⟩ := h.laws
  have hT : (0 : ℝ) < 1 / β := by positivity
  obtain ⟨hW, hle, hiff⟩ := R.toProcess.kelvin_planck (fun _ => 1 / β) h1 hc h2 () hT
    (fun j hj => absurd (Subsingleton.elim j ()) hj)
  refine ⟨hW, hle, ?_⟩
  change R.toProcess.W = 0 ↔ _
  rw [hiff, hd]
  constructor
  · intro h0 k hk
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j hj => h.drop_nonneg (mem_range.1 hj)).1 h0 k
      (mem_range.2 hk)
  · intro h0
    exact Finset.sum_eq_zero fun k hk => h0 k (mem_range.1 hk)

/-- The tick engine obeys the Clausius inequality `∑ b, Q b / T b ≤ 0` with `T b = 1 / β b`. -/
theorem tick_clausius {ι B : Type*} [Fintype ι] [Nonempty ι] [Fintype B] [DecidableEq B]
    {R : TickRun ι B} {β : B → ℝ} (h : R.IsTickEngine β) :
    ∑ b, R.Q b / (1 / β b) ≤ 0 := by
  obtain ⟨_, hc, _, h2⟩ := h.laws
  exact R.toProcess.clausius _ hc h2

end TickLaws

/-! ## T-0005, Part C. Kelvin-Planck is equivalent to the Clausius statement

Here nothing is assumed about entropy. A two-reservoir machine is its pair of heats per cycle:
`QH` from the hot reservoir at `TH` and `QC` from the cold one at `TC` (negative values are heat
given). By the first law its work output is `W = QH + QC`. Machines run together (side by side, or
one after another, each through whole cycles) add their heats. A reversible Carnot machine is one
with `QH / TH + QC / TC = 0`; it can be run at any size and in either direction. -/

section Equivalence

/-- A two-reservoir cyclic machine: heat `QH` taken from the hot reservoir and `QC` taken from the
cold one per cycle. -/
@[ext] structure Machine where
  /-- heat taken from the hot reservoir -/
  QH : ℝ
  /-- heat taken from the cold reservoir -/
  QC : ℝ

/-- The work output per cycle, fixed by the first law: `W = QH + QC`. -/
def Machine.W (m : Machine) : ℝ := m.QH + m.QC

/-- Running two machines together adds their heats. -/
instance : Add Machine := ⟨fun a b => ⟨a.QH + b.QH, a.QC + b.QC⟩⟩

@[simp] theorem Machine.add_QH (a b : Machine) : (a + b).QH = a.QH + b.QH := rfl
@[simp] theorem Machine.add_QC (a b : Machine) : (a + b).QC = a.QC + b.QC := rfl

theorem Machine.W_add (a b : Machine) : (a + b).W = a.W + b.W := by
  unfold Machine.W; simp only [Machine.add_QH, Machine.add_QC]; ring

/-- A reversible Carnot machine between `TH` and `TC`: `QH / TH + QC / TC = 0`. -/
def IsCarnot (TH TC : ℝ) (m : Machine) : Prop := m.QH / TH + m.QC / TC = 0

/-- A class of machines that can be run together and contains every reversible Carnot machine. -/
structure Admissible (TH TC : ℝ) (M : Set Machine) : Prop where
  add_mem : ∀ a ∈ M, ∀ b ∈ M, a + b ∈ M
  carnot_mem : ∀ m, IsCarnot TH TC m → m ∈ M

/-- The Kelvin-Planck statement for a class: no machine of it exchanges heat with one reservoir
only (`QC = 0` or `QH = 0`) and delivers positive work. -/
def KelvinPlanck (M : Set Machine) : Prop :=
  ¬ ∃ m ∈ M, (m.QC = 0 ∨ m.QH = 0) ∧ 0 < m.W

/-- The Clausius statement for a class: no machine of it has as its only effect the passage of heat
from the cold reservoir to the hot one (`W = 0` and `QC > 0`, so `QH = -QC < 0`). -/
def ClausiusStatement (M : Set Machine) : Prop :=
  ¬ ∃ m ∈ M, m.W = 0 ∧ 0 < m.QC

/-- The Clausius inequality for every machine of the class. -/
def ClausiusIneq (TH TC : ℝ) (M : Set Machine) : Prop :=
  ∀ m ∈ M, m.QH / TH + m.QC / TC ≤ 0

/-- The Carnot refrigerator that absorbs the work `w`: it takes `w * TC / (TH - TC)` from the cold
reservoir and gives `w * TH / (TH - TC)` to the hot one. -/
def carnotFridge (TH TC w : ℝ) : Machine := ⟨-(w * TH / (TH - TC)), w * TC / (TH - TC)⟩

/-- The Carnot engine that gives the heat `q` to the cold reservoir: it takes `q * TH / TC` from the
hot one. -/
def carnotEngine (TH TC q : ℝ) : Machine := ⟨q * TH / TC, -q⟩

theorem carnotFridge_isCarnot {TH TC : ℝ} (hTC : 0 < TC) (hT : TC < TH) (w : ℝ) :
    IsCarnot TH TC (carnotFridge TH TC w) := by
  have h1 : TH - TC ≠ 0 := (sub_pos.2 hT).ne'
  have h2 : TH ≠ 0 := (hTC.trans hT).ne'
  unfold IsCarnot carnotFridge
  field_simp
  ring

theorem carnotEngine_isCarnot {TH TC : ℝ} (hTC : 0 < TC) (hTH : 0 < TH) (q : ℝ) :
    IsCarnot TH TC (carnotEngine TH TC q) := by
  unfold IsCarnot carnotEngine
  field_simp
  ring

/-- **Kelvin-Planck violator to Clausius violator (constructive).** If a machine `m` exchanges heat
with one reservoir only and delivers work `W > 0`, then `m` run with the Carnot refrigerator that
absorbs that work has `W = 0` and takes `W * TH / (TH - TC) > 0` (if `m` used the cold reservoir) or
`W * TC / (TH - TC) > 0` (if `m` used the hot one) from the cold reservoir. -/
theorem kp_violator_gives_clausius_violator {TH TC : ℝ} (hTC : 0 < TC) (hT : TC < TH)
    (m : Machine) (hsingle : m.QC = 0 ∨ m.QH = 0) (hW : 0 < m.W) :
    (m + carnotFridge TH TC m.W).W = 0 ∧ 0 < (m + carnotFridge TH TC m.W).QC := by
  have hd : 0 < TH - TC := sub_pos.2 hT
  have hTH : 0 < TH := hTC.trans hT
  refine ⟨?_, ?_⟩
  · rw [Machine.W_add]
    unfold carnotFridge Machine.W
    field_simp
    ring
  · simp only [Machine.add_QC, carnotFridge]
    have hpos : 0 < m.W * TC / (TH - TC) := by positivity
    rcases hsingle with h | h
    · rw [h, zero_add]; exact hpos
    · have hQC : m.QC = m.W := by unfold Machine.W; rw [h, zero_add]
      rw [hQC]; positivity

/-- **Clausius violator to Kelvin-Planck violator (constructive).** If a machine `m` has `W = 0`
and takes `q = QC > 0` from the cold reservoir, then `m` run with the Carnot engine that gives `q`
back to the cold reservoir exchanges no heat with the cold reservoir and delivers
`W = q * (TH - TC) / TC > 0`, all of it from the hot reservoir. -/
theorem clausius_violator_gives_kp_violator {TH TC : ℝ} (hTC : 0 < TC) (hT : TC < TH)
    (m : Machine) (hW : m.W = 0) (hq : 0 < m.QC) :
    (m + carnotEngine TH TC m.QC).QC = 0 ∧
      (m + carnotEngine TH TC m.QC).W = m.QC * (TH - TC) / TC ∧
      0 < (m + carnotEngine TH TC m.QC).W := by
  have hd : 0 < TH - TC := sub_pos.2 hT
  have hQH : m.QH = -m.QC := by unfold Machine.W at hW; linarith
  have hWeq : (m + carnotEngine TH TC m.QC).W = m.QC * (TH - TC) / TC := by
    rw [Machine.W_add, hW, zero_add]
    unfold carnotEngine Machine.W
    field_simp
    ring
  refine ⟨?_, hWeq, ?_⟩
  · simp [carnotEngine]
  · rw [hWeq]; positivity

/-- **A Clausius-inequality violator gives a Kelvin-Planck violator (constructive).** If
`QH / TH + QC / TC > 0`, then `m` run with the Carnot engine that gives `QC` back to the cold
reservoir exchanges no heat with the cold reservoir and delivers `W = TH * (QH / TH + QC / TC) > 0`. -/
theorem clausius_ineq_violator_gives_kp_violator {TH TC : ℝ} (hTC : 0 < TC) (hT : TC < TH)
    (m : Machine) (hpos : 0 < m.QH / TH + m.QC / TC) :
    (m + carnotEngine TH TC m.QC).QC = 0 ∧
      (m + carnotEngine TH TC m.QC).W = TH * (m.QH / TH + m.QC / TC) ∧
      0 < (m + carnotEngine TH TC m.QC).W := by
  have hTH : 0 < TH := hTC.trans hT
  have hWeq : (m + carnotEngine TH TC m.QC).W = TH * (m.QH / TH + m.QC / TC) := by
    unfold carnotEngine Machine.W
    simp only [Machine.add_QH, Machine.add_QC]
    field_simp
    ring
  refine ⟨?_, hWeq, ?_⟩
  · simp [carnotEngine]
  · rw [hWeq]; positivity

/-- The Clausius inequality gives Kelvin-Planck (for `0 < TC`, `0 < TH`). -/
theorem kelvinPlanck_of_clausiusIneq {TH TC : ℝ} (hTC : 0 < TC) (hTH : 0 < TH) {M : Set Machine}
    (h : ClausiusIneq TH TC M) : KelvinPlanck M := by
  rintro ⟨m, hm, hs, hW⟩
  have hc := h m hm
  unfold Machine.W at hW
  rcases hs with h0 | h0
  · rw [h0, zero_div, add_zero] at hc
    rw [h0, add_zero] at hW
    have : 0 < m.QH / TH := div_pos hW hTH
    linarith
  · rw [h0, zero_div, zero_add] at hc
    rw [h0, zero_add] at hW
    have : 0 < m.QC / TC := div_pos hW hTC
    linarith

/-- The Clausius inequality gives the Clausius statement (for `0 < TC < TH`). -/
theorem clausiusStatement_of_clausiusIneq {TH TC : ℝ} (hTC : 0 < TC) (hT : TC < TH)
    {M : Set Machine} (h : ClausiusIneq TH TC M) : ClausiusStatement M := by
  rintro ⟨m, hm, hW, hq⟩
  have hc := h m hm
  have hQH : m.QH = -m.QC := by unfold Machine.W at hW; linarith
  rw [hQH] at hc
  have hTH : 0 < TH := hTC.trans hT
  have : m.QC / TH < m.QC / TC := div_lt_div_of_pos_left hq hTC hT
  rw [neg_div] at hc
  linarith

/-- **Kelvin-Planck, the Clausius statement and the Clausius inequality are equivalent** for every
class of machines between `TH` and `TC` (`0 < TC < TH`) that can be run together and contains the
reversible Carnot machines. -/
theorem kp_iff_clausius {TH TC : ℝ} (hTC : 0 < TC) (hT : TC < TH) {M : Set Machine}
    (hM : Admissible TH TC M) :
    (KelvinPlanck M ↔ ClausiusStatement M) ∧ (KelvinPlanck M ↔ ClausiusIneq TH TC M) := by
  have hTH : 0 < TH := hTC.trans hT
  have kp_cl : KelvinPlanck M → ClausiusStatement M := by
    rintro hkp ⟨m, hm, hW, hq⟩
    obtain ⟨h0, -, hpos⟩ := clausius_violator_gives_kp_violator hTC hT m hW hq
    exact hkp ⟨_, hM.add_mem m hm _ (hM.carnot_mem _ (carnotEngine_isCarnot hTC hTH _)),
      Or.inl h0, hpos⟩
  have cl_kp : ClausiusStatement M → KelvinPlanck M := by
    rintro hcl ⟨m, hm, hs, hW⟩
    obtain ⟨h0, hpos⟩ := kp_violator_gives_clausius_violator hTC hT m hs hW
    exact hcl ⟨_, hM.add_mem m hm _ (hM.carnot_mem _ (carnotFridge_isCarnot hTC hT _)), h0, hpos⟩
  have kp_ci : KelvinPlanck M → ClausiusIneq TH TC M := by
    intro hkp m hm
    by_contra hc
    push_neg at hc
    obtain ⟨h0, -, hpos⟩ := clausius_ineq_violator_gives_kp_violator hTC hT m hc
    exact hkp ⟨_, hM.add_mem m hm _ (hM.carnot_mem _ (carnotEngine_isCarnot hTC hTH _)),
      Or.inl h0, hpos⟩
  exact ⟨⟨kp_cl, cl_kp⟩, ⟨kp_ci, kelvinPlanck_of_clausiusIneq hTC hTH⟩⟩

/-- The machines obeying the Clausius inequality form an admissible class (closed under running
together, containing every Carnot machine). -/
theorem clausiusClass_admissible (TH TC : ℝ) :
    Admissible TH TC {m | m.QH / TH + m.QC / TC ≤ 0} := by
  refine ⟨fun a ha b hb => ?_, fun m hm => ?_⟩
  · simp only [Set.mem_setOf_eq, Machine.add_QH, Machine.add_QC] at ha hb ⊢
    rw [add_div, add_div]; linarith
  · simp only [Set.mem_setOf_eq]; unfold IsCarnot at hm; rw [hm]

/-- The equivalence is between non-trivial properties: the Clausius class satisfies all three
statements, and the class of all machines (also admissible) satisfies none. -/
theorem equivalence_nonvacuous {TH TC : ℝ} (hTC : 0 < TC) (hT : TC < TH) :
    (KelvinPlanck {m : Machine | m.QH / TH + m.QC / TC ≤ 0} ∧
        ClausiusStatement {m : Machine | m.QH / TH + m.QC / TC ≤ 0} ∧
        ClausiusIneq TH TC {m : Machine | m.QH / TH + m.QC / TC ≤ 0}) ∧
      (Admissible TH TC Set.univ ∧ ¬ KelvinPlanck Set.univ ∧ ¬ ClausiusStatement Set.univ ∧
        ¬ ClausiusIneq TH TC Set.univ) := by
  have hTH : 0 < TH := hTC.trans hT
  have hci : ClausiusIneq TH TC {m : Machine | m.QH / TH + m.QC / TC ≤ 0} := fun m hm => hm
  refine ⟨⟨kelvinPlanck_of_clausiusIneq hTC hTH hci, clausiusStatement_of_clausiusIneq hTC hT hci,
    hci⟩, ⟨⟨fun _ _ _ _ => Set.mem_univ _, fun _ _ => Set.mem_univ _⟩, ?_, ?_, ?_⟩⟩
  · intro h
    exact h ⟨⟨1, 0⟩, Set.mem_univ _, Or.inl rfl, by norm_num [Machine.W]⟩
  · intro h
    exact h ⟨⟨-1, 1⟩, Set.mem_univ _, by norm_num [Machine.W], by norm_num⟩
  · intro h
    have := h ⟨1, 0⟩ (Set.mem_univ _)
    simp only [zero_div, add_zero] at this
    have : 0 < 1 / TH := by positivity
    linarith

/-- A macroscopic cyclic process with two reservoirs that obeys the first and second laws is a
machine of the Clausius class. -/
theorem process_in_clausiusClass {TH TC : ℝ} (c : Process Bool) (hc : c.Cyclic)
    (h2 : c.SecondLaw (fun b => if b then TH else TC)) :
    (⟨c.Q true, c.Q false⟩ : Machine) ∈ {m : Machine | m.QH / TH + m.QC / TC ≤ 0} := by
  have := c.clausius _ hc h2
  rw [Fintype.sum_bool] at this
  simpa using this

end Equivalence

/-- **T-0005 flagship: Kelvin-Planck, derived, and its equivalence with the Clausius statement.**

1. For every cyclic machine with finitely many reservoirs obeying the first law
   (`U₁ - U₀ = ∑ Q - W`) and the second law (`dSuniv ≥ 0`, reservoirs changing entropy by `-Q i / T i`):
   the Clausius inequality `∑ Q i / T i ≤ 0`; and with a single reservoir `i₀` at `T i₀ > 0`,
   `W = Q i₀ ≤ 0`, with `W = 0` exactly when `dSuniv = 0`.
2. Every cyclic finite-state tick engine with one bath at coldness `β > 0` delivers work
   `-Win = Q () ≤ 0`, zero exactly when every tick keeps the relative entropy to the bath's Gibbs law.
3. For `0 < TC < TH` and every class of two-reservoir machines that can be run together and contains
   the Carnot machines: Kelvin-Planck `↔` the Clausius statement `↔` the Clausius inequality, with the
   explicit composite violators in both directions.
4. The equivalence is non-vacuous: the Clausius class satisfies all three; the class of all machines
   is admissible and satisfies none. -/
theorem T0005_kelvin_planck_clausius_equivalence_complete :
    (∀ {ι : Type} [Fintype ι] (T : ι → ℝ) (c : Process ι), c.FirstLaw → c.Cyclic →
        c.SecondLaw T →
        ∑ i, c.Q i / T i ≤ 0 ∧
          ∀ i₀ : ι, 0 < T i₀ → (∀ j, j ≠ i₀ → c.Q j = 0) →
            c.W = c.Q i₀ ∧ c.W ≤ 0 ∧ (c.W = 0 ↔ c.dSuniv T = 0)) ∧
      (∀ {ι : Type} [Fintype ι] [Nonempty ι] (R : TickRun ι Unit) (β : ℝ), 0 < β →
        R.IsTickEngine (fun _ => β) →
        -R.Win = R.Q () ∧ -R.Win ≤ 0 ∧
          (-R.Win = 0 ↔ ∀ k < R.n, R.drop (fun _ => β) k = 0)) ∧
      (∀ TH TC : ℝ, 0 < TC → TC < TH → ∀ M : Set Machine, Admissible TH TC M →
        (KelvinPlanck M ↔ ClausiusStatement M) ∧ (KelvinPlanck M ↔ ClausiusIneq TH TC M)) ∧
      (∀ TH TC : ℝ, 0 < TC → TC < TH →
        ∀ m : Machine, (m.QC = 0 ∨ m.QH = 0) → 0 < m.W →
          IsCarnot TH TC (carnotFridge TH TC m.W) ∧
            (m + carnotFridge TH TC m.W).W = 0 ∧ 0 < (m + carnotFridge TH TC m.W).QC) ∧
      (∀ TH TC : ℝ, 0 < TC → TC < TH →
        ∀ m : Machine, m.W = 0 → 0 < m.QC →
          IsCarnot TH TC (carnotEngine TH TC m.QC) ∧
            (m + carnotEngine TH TC m.QC).QC = 0 ∧ 0 < (m + carnotEngine TH TC m.QC).W) ∧
      (∀ TH TC : ℝ, 0 < TC → TC < TH →
        Admissible TH TC Set.univ ∧ ¬ KelvinPlanck Set.univ ∧
          KelvinPlanck {m : Machine | m.QH / TH + m.QC / TC ≤ 0}) := by
  refine ⟨fun T c h1 hc h2 => ⟨c.clausius T hc h2, fun i₀ hT hs => c.kelvin_planck T h1 hc h2 i₀ hT hs⟩,
    fun R β hβ h => tick_kelvin_planck hβ h, fun TH TC hTC hT M hM => kp_iff_clausius hTC hT hM,
    fun TH TC hTC hT m hs hW => ⟨carnotFridge_isCarnot hTC hT _,
      kp_violator_gives_clausius_violator hTC hT m hs hW⟩,
    fun TH TC hTC hT m hW hq => ⟨carnotEngine_isCarnot hTC (hTC.trans hT) _,
      (clausius_violator_gives_kp_violator hTC hT m hW hq).1,
      (clausius_violator_gives_kp_violator hTC hT m hW hq).2.2⟩,
    fun TH TC hTC hT => ?_⟩
  obtain ⟨⟨hkp, -, -⟩, hadm, hnkp, -, -⟩ := equivalence_nonvacuous hTC hT
  exact ⟨hadm, hnkp, hkp⟩

end W23T0005

namespace W23T0058

open Real Filter Topology Set

/-! ## T-0058. Maximum coefficients of performance of refrigerators and heat pumps

A cyclic refrigerator (or heat pump) between a cold reservoir at `TC` and a hot one at `TH` takes
heat `QC` from the cold reservoir, gives heat `QH` to the hot one and consumes work `W` per cycle.
The first law over the cycle is `QH = QC + W`. The second law is `0 ≤ dSuniv`, where
`dSuniv = QH / TH - QC / TC` is the entropy change of the two reservoirs (the working body returns
to its state). The refrigerator's coefficient is `QC / W`, the heat pump's is `QH / W`. -/

section COP

/-- One cycle of a refrigerator or heat pump: heat `QC` taken from the cold reservoir, heat `QH`
given to the hot one, work `W` consumed. -/
structure Fridge where
  /-- heat taken from the cold reservoir -/
  QC : ℝ
  /-- heat given to the hot reservoir -/
  QH : ℝ
  /-- work consumed -/
  W : ℝ

/-- The first law over the cycle: `QH = QC + W`. -/
def Fridge.FirstLaw (f : Fridge) : Prop := f.QH = f.QC + f.W

/-- The entropy change of the universe over the cycle: `QH / TH - QC / TC`. -/
def Fridge.dSuniv (TC TH : ℝ) (f : Fridge) : ℝ := f.QH / TH - f.QC / TC

/-- The refrigerator's coefficient of performance `QC / W`. -/
def Fridge.copR (f : Fridge) : ℝ := f.QC / f.W

/-- The heat pump's coefficient of performance `QH / W`. -/
def Fridge.copHP (f : Fridge) : ℝ := f.QH / f.W

/-- The Carnot limit of the refrigerator, `TC / (TH - TC)`. -/
def copRmax (TC TH : ℝ) : ℝ := TC / (TH - TC)

/-- The Carnot limit of the heat pump, `TH / (TH - TC)`. -/
def copHPmax (TC TH : ℝ) : ℝ := TH / (TH - TC)

/-- **The exact loss of the refrigerator.** For `0 < TC < TH`, `W ≠ 0` and the first law:
`copRmax - copR = (TH * TC / ((TH - TC) * W)) * dSuniv`. -/
theorem copR_loss {TC TH : ℝ} (hTC : 0 < TC) (hT : TC < TH) {f : Fridge} (h1 : f.FirstLaw)
    (hW : f.W ≠ 0) :
    copRmax TC TH - f.copR = TH * TC / ((TH - TC) * f.W) * f.dSuniv TC TH := by
  have hd : TH - TC ≠ 0 := (sub_pos.2 hT).ne'
  have hTH : TH ≠ 0 := (hTC.trans hT).ne'
  unfold copRmax Fridge.copR Fridge.dSuniv
  unfold Fridge.FirstLaw at h1
  rw [h1]
  field_simp
  ring

/-- **The exact loss of the heat pump.** For `0 < TC < TH`, `W ≠ 0` and the first law:
`copHPmax - copHP = (TH * TC / ((TH - TC) * W)) * dSuniv`. -/
theorem copHP_loss {TC TH : ℝ} (hTC : 0 < TC) (hT : TC < TH) {f : Fridge} (h1 : f.FirstLaw)
    (hW : f.W ≠ 0) :
    copHPmax TC TH - f.copHP = TH * TC / ((TH - TC) * f.W) * f.dSuniv TC TH := by
  have hd : TH - TC ≠ 0 := (sub_pos.2 hT).ne'
  have hTH : TH ≠ 0 := (hTC.trans hT).ne'
  unfold copHPmax Fridge.copHP Fridge.dSuniv
  unfold Fridge.FirstLaw at h1
  rw [h1]
  field_simp
  ring

theorem loss_factor_pos {TC TH W : ℝ} (hTC : 0 < TC) (hT : TC < TH) (hW : 0 < W) :
    0 < TH * TC / ((TH - TC) * W) := by
  have hd : 0 < TH - TC := sub_pos.2 hT
  have hTH : 0 < TH := hTC.trans hT
  positivity

/-- **The refrigerator's Carnot limit.** For `0 < TC < TH`, `W > 0`, the first law and the second law:
`QC / W ≤ TC / (TH - TC)`, with equality exactly when `dSuniv = 0`. -/
theorem copR_le {TC TH : ℝ} (hTC : 0 < TC) (hT : TC < TH) {f : Fridge} (h1 : f.FirstLaw)
    (hW : 0 < f.W) (h2 : 0 ≤ f.dSuniv TC TH) :
    f.copR ≤ copRmax TC TH ∧ (f.copR = copRmax TC TH ↔ f.dSuniv TC TH = 0) := by
  have hl := copR_loss hTC hT h1 hW.ne'
  have hk := loss_factor_pos hTC hT hW
  refine ⟨?_, ?_⟩
  · have : 0 ≤ TH * TC / ((TH - TC) * f.W) * f.dSuniv TC TH := mul_nonneg hk.le h2
    linarith
  · constructor
    · intro he
      rw [he, sub_self] at hl
      exact (mul_eq_zero.1 hl.symm).resolve_left hk.ne'
    · intro h0
      rw [h0, mul_zero] at hl
      linarith

/-- **The heat pump's Carnot limit.** For `0 < TC < TH`, `W > 0`, the first law and the second law:
`QH / W ≤ TH / (TH - TC)`, with equality exactly when `dSuniv = 0`. -/
theorem copHP_le {TC TH : ℝ} (hTC : 0 < TC) (hT : TC < TH) {f : Fridge} (h1 : f.FirstLaw)
    (hW : 0 < f.W) (h2 : 0 ≤ f.dSuniv TC TH) :
    f.copHP ≤ copHPmax TC TH ∧ (f.copHP = copHPmax TC TH ↔ f.dSuniv TC TH = 0) := by
  have hl := copHP_loss hTC hT h1 hW.ne'
  have hk := loss_factor_pos hTC hT hW
  refine ⟨?_, ?_⟩
  · have : 0 ≤ TH * TC / ((TH - TC) * f.W) * f.dSuniv TC TH := mul_nonneg hk.le h2
    linarith
  · constructor
    · intro he
      rw [he, sub_self] at hl
      exact (mul_eq_zero.1 hl.symm).resolve_left hk.ne'
    · intro h0
      rw [h0, mul_zero] at hl
      linarith

/-- `copHP = copR + 1` under the first law, for `W ≠ 0`. -/
theorem copHP_eq_copR_add_one {f : Fridge} (h1 : f.FirstLaw) (hW : f.W ≠ 0) :
    f.copHP = f.copR + 1 := by
  unfold Fridge.copHP Fridge.copR
  unfold Fridge.FirstLaw at h1
  rw [h1]
  field_simp

/-- `copHPmax = copRmax + 1` for `TC < TH`. -/
theorem copHPmax_eq {TC TH : ℝ} (hT : TC < TH) : copHPmax TC TH = copRmax TC TH + 1 := by
  have hd : TH - TC ≠ 0 := (sub_pos.2 hT).ne'
  unfold copHPmax copRmax
  field_simp
  ring

/-- A heat pump always delivers more heat than the work it consumes: `copHP > 1` when `QC > 0`,
`W > 0` and the first law holds. -/
theorem one_lt_copHP {f : Fridge} (h1 : f.FirstLaw) (hQC : 0 < f.QC) (hW : 0 < f.W) :
    1 < f.copHP := by
  rw [copHP_eq_copR_add_one h1 hW.ne']
  unfold Fridge.copR
  have : 0 < f.QC / f.W := div_pos hQC hW
  linarith

/-- The heat given to the hot reservoir is positive when `QC > 0`, `W > 0` and the first law holds. -/
theorem QH_pos {f : Fridge} (h1 : f.FirstLaw) (hQC : 0 < f.QC) (hW : 0 < f.W) : 0 < f.QH := by
  unfold Fridge.FirstLaw at h1; rw [h1]; linarith

theorem tendsto_sub_nhdsGT_zero (TC : ℝ) :
    Tendsto (fun x => x - TC) (𝓝[>] TC) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h : Tendsto (fun x => x - TC) (𝓝 TC) (𝓝 (TC - TC)) := tendsto_id.sub_const TC
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.2 (Set.mem_Ioi.1 hx)

/-- The refrigerator's limit grows without bound as `TH` falls to `TC > 0`. -/
theorem copRmax_tendsto {TC : ℝ} (hTC : 0 < TC) :
    Tendsto (fun TH => copRmax TC TH) (𝓝[>] TC) atTop := by
  have h := (tendsto_inv_nhdsGT_zero.comp (tendsto_sub_nhdsGT_zero TC)).const_mul_atTop hTC
  refine h.congr fun TH => ?_
  simp [copRmax, div_eq_mul_inv]

/-- The heat pump's limit grows without bound as `TH` falls to `TC > 0`. -/
theorem copHPmax_tendsto {TC : ℝ} (hTC : 0 < TC) :
    Tendsto (fun TH => copHPmax TC TH) (𝓝[>] TC) atTop := by
  refine tendsto_atTop_mono' _ ?_ (copRmax_tendsto hTC)
  filter_upwards [self_mem_nhdsWithin] with TH hTH
  rw [copHPmax_eq (Set.mem_Ioi.1 hTH)]
  linarith

end COP

/-! ### Macroscopic cycles and tick engines give records obeying the first and second laws -/

section Sources

open W23T0005

/-- The refrigerator record of a two-reservoir process (`true` the hot reservoir, `false` the cold):
`QC = Q false`, `QH = -Q true`, work consumed `-W`. -/
def Fridge.ofProcess (c : Process Bool) : Fridge := ⟨c.Q false, -c.Q true, -c.W⟩

/-- A cyclic process obeying the first and second laws of T-0005 (reservoir temperatures `TH` for
`true`, `TC` for `false`) gives a refrigerator record obeying the first law and the second law. -/
theorem Fridge.ofProcess_laws {TC TH : ℝ} (c : Process Bool) (h1 : c.FirstLaw) (hc : c.Cyclic)
    (h2 : c.SecondLaw (fun b => if b then TH else TC)) :
    (Fridge.ofProcess c).FirstLaw ∧ 0 ≤ (Fridge.ofProcess c).dSuniv TC TH := by
  have hW := c.work_eq_sum h1 hc
  have hd := c.dSuniv_of_cyclic (fun b => if b then TH else TC) hc
  rw [Fintype.sum_bool] at hW hd
  simp only [if_true, Bool.false_eq_true, if_false] at hd
  unfold Process.SecondLaw at h2
  refine ⟨?_, ?_⟩
  · show -c.Q true = c.Q false + -c.W
    linarith
  · show 0 ≤ -c.Q true / TH - c.Q false / TC
    rw [neg_div]; linarith

/-- **Tick refrigerators obey both limits.** A cyclic finite-state tick engine with a hot bath
(`true`, coldness `1 / TH`) and a cold bath (`false`, coldness `1 / TC`), `0 < TC < TH`, that
consumes work `Win > 0` gives a record (`QC = Q false`, `QH = -Q true`, `W = Win`) that obeys the
first and second laws and both Carnot limits. -/
theorem tick_fridge_limits {ι : Type} [Fintype ι] [Nonempty ι] {R : TickRun ι Bool} {TC TH : ℝ}
    (h : R.IsTickEngine (fun b => 1 / (if b then TH else TC))) (hTC : 0 < TC) (hT : TC < TH)
    (hW : 0 < R.Win) :
    let f : Fridge := ⟨R.Q false, -R.Q true, R.Win⟩
    f.FirstLaw ∧ 0 ≤ f.dSuniv TC TH ∧ f.copR ≤ copRmax TC TH ∧ f.copHP ≤ copHPmax TC TH := by
  intro f
  obtain ⟨h1, hc, -, h2⟩ := h.laws
  have hT' : (fun b : Bool => 1 / (1 / (if b then TH else TC))) = fun b => if b then TH else TC := by
    funext b; rw [one_div_one_div]
  rw [hT'] at h2
  obtain ⟨hf1, hf2⟩ := Fridge.ofProcess_laws R.toProcess h1 hc h2
  have e : f = Fridge.ofProcess R.toProcess := by
    simp [f, Fridge.ofProcess, TickRun.toProcess]
  rw [e]
  exact ⟨hf1, hf2, (copR_le hTC hT hf1 (by simpa [Fridge.ofProcess, TickRun.toProcess]) hf2).1,
    (copHP_le hTC hT hf1 (by simpa [Fridge.ofProcess, TickRun.toProcess]) hf2).1⟩

end Sources

/-! ### The reversible ideal-gas Carnot cycle attains both limits

`n` moles of ideal gas (gas constant `R > 0`, adiabatic index `γ > 1`, molar heat at constant
volume `R / (γ - 1)`) with pressure `P = n R T / V` and energy `U = n (R / (γ - 1)) T`. Along a leg
on which the temperature is `Tf V`, the work done by the gas is `∫ P dV` and the heat it takes is
`ΔU + ∫ P dV` (first law). An adiabat is `T V ^ (γ - 1) = K`, that is `Tf V = K * V ^ (1 - γ)`. -/

section IdealGas

/-- The work done by the gas along a leg with temperature profile `Tf` from `Va` to `Vb`:
`∫ V in Va..Vb, n * R * Tf V / V`. -/
def legWork (n R : ℝ) (Tf : ℝ → ℝ) (Va Vb : ℝ) : ℝ := ∫ V in Va..Vb, n * R * Tf V / V

/-- The heat taken by the gas along the leg (first law): `n * (R / (γ - 1)) * (Tf Vb - Tf Va) + legWork`. -/
def legHeat (n R γ : ℝ) (Tf : ℝ → ℝ) (Va Vb : ℝ) : ℝ :=
  n * (R / (γ - 1)) * (Tf Vb - Tf Va) + legWork n R Tf Va Vb

/-- The adiabat `T V ^ (γ - 1) = K`: temperature `K * V ^ (1 - γ)`. -/
def adiabatT (K γ : ℝ) (V : ℝ) : ℝ := K * V ^ (1 - γ)

/-- On an isotherm the heat is the work, `n R T log (Vb / Va)` (for `0 < Va`, `0 < Vb`). -/
theorem legHeat_isotherm (n R γ T : ℝ) {Va Vb : ℝ} (ha : 0 < Va) (hb : 0 < Vb) :
    legHeat n R γ (fun _ => T) Va Vb = n * R * T * log (Vb / Va) := by
  unfold legHeat legWork
  simp only [sub_self, mul_zero, zero_add]
  simp_rw [div_eq_mul_inv (n * R * T)]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]

theorem adiabatT_hasDerivAt (K : ℝ) {γ V : ℝ} (hV : 0 < V) :
    HasDerivAt (adiabatT K γ) (K * ((1 - γ) * V ^ (1 - γ - 1))) V :=
  (Real.hasDerivAt_rpow_const (Or.inl hV.ne')).const_mul K

/-- The work done by the gas on an adiabat is minus its energy change:
`legWork = -(n (R / (γ - 1)) (Tf Vb - Tf Va))` (for `γ ≠ 1`, `0 < Va`, `0 < Vb`). -/
theorem legWork_adiabat (n R K : ℝ) {γ Va Vb : ℝ} (hγ : γ ≠ 1) (ha : 0 < Va) (hb : 0 < Vb) :
    legWork n R (adiabatT K γ) Va Vb
      = -(n * (R / (γ - 1)) * (adiabatT K γ Vb - adiabatT K γ Va)) := by
  have hγ' : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  have hpos : ∀ x ∈ uIcc Va Vb, 0 < x := fun x hx =>
    lt_of_lt_of_le (lt_min ha hb) (min_le_iff.2 (by
      rcases le_total Va Vb with h | h
      · left; rw [uIcc_of_le h] at hx; exact hx.1
      · right; rw [uIcc_of_ge h] at hx; exact hx.1))
  have hderiv : ∀ x ∈ uIcc Va Vb,
      HasDerivAt (fun V => -(n * (R / (γ - 1)) * adiabatT K γ V)) (n * R * adiabatT K γ x / x) x := by
    intro x hx
    have hx0 := hpos x hx
    have h := ((adiabatT_hasDerivAt K (γ := γ) hx0).const_mul (n * (R / (γ - 1)))).neg
    convert h using 1
    rw [Real.rpow_sub_one hx0.ne']
    unfold adiabatT
    field_simp
    ring
  have hcont : ContinuousOn (fun V => n * R * adiabatT K γ V / V) (uIcc Va Vb) := by
    apply ContinuousOn.div _ continuousOn_id (fun x hx => (hpos x hx).ne')
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.mul continuousOn_const
    exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (hpos x hx).ne')
  unfold legWork
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

/-- **An adiabat exchanges no heat** (for `γ ≠ 1`, `0 < Va`, `0 < Vb`). -/
theorem legHeat_adiabat (n R K : ℝ) {γ Va Vb : ℝ} (hγ : γ ≠ 1) (ha : 0 < Va) (hb : 0 < Vb) :
    legHeat n R γ (adiabatT K γ) Va Vb = 0 := by
  unfold legHeat
  rw [legWork_adiabat n R K hγ ha hb]
  ring

/-- The volume ratio `ρ = (TH / TC) ^ (1 / (γ - 1))` between the hot and the cold isotherm. -/
def rho (TC TH γ : ℝ) : ℝ := (TH / TC) ^ (γ - 1)⁻¹

theorem rho_pos {TC TH γ : ℝ} (hTC : 0 < TC) (hTH : 0 < TH) : 0 < rho TC TH γ :=
  Real.rpow_pos_of_pos (div_pos hTH hTC) _

/-- The adiabat through `(V, TH)` reaches `TC` at volume `V ρ`: with `K = TH * V ^ (γ - 1)`,
`adiabatT K γ V = TH` and `adiabatT K γ (V * ρ) = TC` (for `γ ≠ 1`, `V > 0`, `0 < TC`, `0 < TH`). -/
theorem adiabat_ends {TC TH γ V : ℝ} (hTC : 0 < TC) (hTH : 0 < TH) (hγ : γ ≠ 1) (hV : 0 < V) :
    adiabatT (TH * V ^ (γ - 1)) γ V = TH ∧
      adiabatT (TH * V ^ (γ - 1)) γ (V * rho TC TH γ) = TC := by
  have hγ' : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  have hr : 0 ≤ TH / TC := (div_pos hTH hTC).le
  have hVV : V ^ (γ - 1) * V ^ (1 - γ) = 1 := by
    rw [← Real.rpow_add hV]; norm_num
  unfold adiabatT
  refine ⟨by rw [mul_assoc, hVV, mul_one], ?_⟩
  have hrho : rho TC TH γ ^ (1 - γ) = TC / TH := by
    unfold rho
    rw [← Real.rpow_mul hr]
    have : (γ - 1)⁻¹ * (1 - γ) = -1 := by field_simp; ring
    rw [this, Real.rpow_neg_one, inv_div]
  rw [Real.mul_rpow hV.le (rho_pos hTC hTH).le, hrho]
  calc TH * V ^ (γ - 1) * (V ^ (1 - γ) * (TC / TH))
      = TH * (V ^ (γ - 1) * V ^ (1 - γ)) * (TC / TH) := by ring
    _ = TC := by rw [hVV]; field_simp

/-- The ideal-gas Carnot cycle run as a refrigerator, hot-isotherm volumes `V₁ < V₂`, cold-isotherm
volumes `V₄ = V₁ ρ`, `V₃ = V₂ ρ`: legs (1) cold isotherm `V₄ → V₃` at `TC`, (2) adiabat `V₃ → V₂`,
(3) hot isotherm `V₂ → V₁` at `TH`, (4) adiabat `V₁ → V₄`. `QC` is the heat taken on leg 1, `QH` the
heat given on leg 3, `W` minus the total work done by the gas. -/
def idealGasFridge (n R γ TC TH V₁ V₂ : ℝ) : Fridge :=
  let ρ := rho TC TH γ
  ⟨legHeat n R γ (fun _ => TC) (V₁ * ρ) (V₂ * ρ),
   -legHeat n R γ (fun _ => TH) V₂ V₁,
   -(legWork n R (fun _ => TC) (V₁ * ρ) (V₂ * ρ) + legWork n R (adiabatT (TH * V₂ ^ (γ - 1)) γ) (V₂ * ρ) V₂
      + legWork n R (fun _ => TH) V₂ V₁ + legWork n R (adiabatT (TH * V₁ ^ (γ - 1)) γ) V₁ (V₁ * ρ))⟩

/-- **The ideal-gas Carnot refrigerator attains both limits.** For `n > 0`, `R > 0`, `γ > 1`,
`0 < TC < TH`, `0 < V₁ < V₂`: both adiabatic legs exchange no heat; `QC = n R TC log (V₂ / V₁) > 0`,
`QH = n R TH log (V₂ / V₁)`, `W = n R (TH - TC) log (V₂ / V₁) > 0`; the first law holds,
`dSuniv = 0`, and `copR = TC / (TH - TC)`, `copHP = TH / (TH - TC)`. -/
theorem idealGasFridge_attains {n R γ TC TH V₁ V₂ : ℝ} (hn : 0 < n) (hR : 0 < R) (hγ : 1 < γ)
    (hTC : 0 < TC) (hT : TC < TH) (hV₁ : 0 < V₁) (hV : V₁ < V₂) :
    let f := idealGasFridge n R γ TC TH V₁ V₂
    let ρ := rho TC TH γ
    legHeat n R γ (adiabatT (TH * V₂ ^ (γ - 1)) γ) (V₂ * ρ) V₂ = 0 ∧
      legHeat n R γ (adiabatT (TH * V₁ ^ (γ - 1)) γ) V₁ (V₁ * ρ) = 0 ∧
      f.QC = n * R * TC * log (V₂ / V₁) ∧ f.QH = n * R * TH * log (V₂ / V₁) ∧
      f.W = n * R * (TH - TC) * log (V₂ / V₁) ∧
      0 < f.QC ∧ 0 < f.W ∧ f.FirstLaw ∧ f.dSuniv TC TH = 0 ∧
      f.copR = copRmax TC TH ∧ f.copHP = copHPmax TC TH := by
  intro f ρ
  have hTH : 0 < TH := hTC.trans hT
  have hγ1 : γ ≠ 1 := hγ.ne'
  have hγ' : γ - 1 ≠ 0 := sub_ne_zero.2 hγ1
  have hρ : 0 < ρ := rho_pos hTC hTH
  have hV₂ : 0 < V₂ := hV₁.trans hV
  have h4 : 0 < V₁ * ρ := mul_pos hV₁ hρ
  have h3 : 0 < V₂ * ρ := mul_pos hV₂ hρ
  have hL : 0 < log (V₂ / V₁) := Real.log_pos ((one_lt_div hV₁).2 hV)
  have hratio : V₂ * ρ / (V₁ * ρ) = V₂ / V₁ := mul_div_mul_right _ _ hρ.ne'
  have hinv : log (V₁ / V₂) = -log (V₂ / V₁) := by rw [← log_inv, inv_div]
  have hQC : f.QC = n * R * TC * log (V₂ / V₁) := by
    show legHeat n R γ (fun _ => TC) (V₁ * ρ) (V₂ * ρ) = _
    rw [legHeat_isotherm n R γ TC h4 h3, hratio]
  have hQH : f.QH = n * R * TH * log (V₂ / V₁) := by
    show -legHeat n R γ (fun _ => TH) V₂ V₁ = _
    rw [legHeat_isotherm n R γ TH hV₂ hV₁, hinv]; ring
  obtain ⟨e2a, e2b⟩ := adiabat_ends (γ := γ) hTC hTH hγ1 hV₂
  obtain ⟨e1a, e1b⟩ := adiabat_ends (γ := γ) hTC hTH hγ1 hV₁
  have hWiso1 : legWork n R (fun _ => TC) (V₁ * ρ) (V₂ * ρ) = n * R * TC * log (V₂ / V₁) := by
    have := legHeat_isotherm n R γ TC h4 h3
    unfold legHeat at this; simp only [sub_self, mul_zero, zero_add] at this
    rw [this, hratio]
  have hWiso3 : legWork n R (fun _ => TH) V₂ V₁ = -(n * R * TH * log (V₂ / V₁)) := by
    have := legHeat_isotherm n R γ TH hV₂ hV₁
    unfold legHeat at this; simp only [sub_self, mul_zero, zero_add] at this
    rw [this, hinv]; ring
  have hWad2 := legWork_adiabat n R (TH * V₂ ^ (γ - 1)) hγ1 h3 hV₂
  have hWad4 := legWork_adiabat n R (TH * V₁ ^ (γ - 1)) hγ1 hV₁ h4
  rw [e2a, e2b] at hWad2
  rw [e1a, e1b] at hWad4
  have hW : f.W = n * R * (TH - TC) * log (V₂ / V₁) := by
    show -(legWork n R (fun _ => TC) (V₁ * ρ) (V₂ * ρ)
      + legWork n R (adiabatT (TH * V₂ ^ (γ - 1)) γ) (V₂ * ρ) V₂
      + legWork n R (fun _ => TH) V₂ V₁ + legWork n R (adiabatT (TH * V₁ ^ (γ - 1)) γ) V₁ (V₁ * ρ)) = _
    rw [hWiso1, hWad2, hWiso3, hWad4]; ring
  have hQCpos : 0 < f.QC := by rw [hQC]; positivity
  have hWpos : 0 < f.W := by
    rw [hW]; have : 0 < TH - TC := sub_pos.2 hT; positivity
  have h1 : f.FirstLaw := by unfold Fridge.FirstLaw; rw [hQC, hQH, hW]; ring
  have hd : f.dSuniv TC TH = 0 := by
    unfold Fridge.dSuniv; rw [hQC, hQH]; field_simp; ring
  refine ⟨legHeat_adiabat n R _ hγ1 h3 hV₂, legHeat_adiabat n R _ hγ1 hV₁ h4, hQC, hQH, hW,
    hQCpos, hWpos, h1, hd, ?_, ?_⟩
  · exact (copR_le hTC hT h1 hWpos (le_of_eq hd.symm)).2.2 hd
  · exact (copHP_le hTC hT h1 hWpos (le_of_eq hd.symm)).2.2 hd

end IdealGas

/-- **T-0058 flagship: the maximum coefficients of performance of refrigerators and heat pumps.**

For `0 < TC < TH` and every cycle with `QC > 0`, `W > 0`, the first law `QH = QC + W` and the
second law `0 ≤ dSuniv = QH / TH - QC / TC`:
1. `copR = QC / W ≤ TC / (TH - TC)`, with equality exactly when `dSuniv = 0`;
2. `copHP = QH / W ≤ TH / (TH - TC)`, with equality exactly when `dSuniv = 0`;
3. `copHP = copR + 1`, `1 < copHP`, `QH > 0`, and the exact losses
   `copRmax - copR = copHPmax - copHP = (TH * TC / ((TH - TC) * W)) * dSuniv`.
Also: both limits tend to `+∞` as `TH → TC⁺`; every cyclic process of T-0005 obeying the two laws
gives a record obeying the first and second laws; and the reversible ideal-gas Carnot refrigerator
(`n, R > 0`, `γ > 1`, `0 < V₁ < V₂`) attains both limits with `dSuniv = 0`. -/
theorem T0058_refrigerator_heat_pump_cop_limits_complete :
    (∀ TC TH : ℝ, 0 < TC → TC < TH → ∀ f : Fridge, f.FirstLaw → 0 < f.QC → 0 < f.W →
        0 ≤ f.dSuniv TC TH →
        (f.copR ≤ copRmax TC TH ∧ (f.copR = copRmax TC TH ↔ f.dSuniv TC TH = 0)) ∧
        (f.copHP ≤ copHPmax TC TH ∧ (f.copHP = copHPmax TC TH ↔ f.dSuniv TC TH = 0)) ∧
        f.copHP = f.copR + 1 ∧ 1 < f.copHP ∧ 0 < f.QH ∧
        copRmax TC TH - f.copR = TH * TC / ((TH - TC) * f.W) * f.dSuniv TC TH ∧
        copHPmax TC TH - f.copHP = TH * TC / ((TH - TC) * f.W) * f.dSuniv TC TH) ∧
      (∀ TC TH : ℝ, TC < TH → copHPmax TC TH = copRmax TC TH + 1) ∧
      (∀ TC : ℝ, 0 < TC → Tendsto (fun TH => copRmax TC TH) (𝓝[>] TC) atTop ∧
        Tendsto (fun TH => copHPmax TC TH) (𝓝[>] TC) atTop) ∧
      (∀ TC TH : ℝ, ∀ c : W23T0005.Process Bool, c.FirstLaw → c.Cyclic →
        c.SecondLaw (fun b => if b then TH else TC) →
        (Fridge.ofProcess c).FirstLaw ∧ 0 ≤ (Fridge.ofProcess c).dSuniv TC TH) ∧
      (∀ n R γ TC TH V₁ V₂ : ℝ, 0 < n → 0 < R → 1 < γ → 0 < TC → TC < TH → 0 < V₁ → V₁ < V₂ →
        let f := idealGasFridge n R γ TC TH V₁ V₂
        0 < f.QC ∧ 0 < f.W ∧ f.FirstLaw ∧ f.dSuniv TC TH = 0 ∧
          f.copR = copRmax TC TH ∧ f.copHP = copHPmax TC TH) := by
  refine ⟨fun TC TH hTC hT f h1 hQC hW h2 => ⟨copR_le hTC hT h1 hW h2, copHP_le hTC hT h1 hW h2,
    copHP_eq_copR_add_one h1 hW.ne', one_lt_copHP h1 hQC hW, QH_pos h1 hQC hW,
    copR_loss hTC hT h1 hW.ne', copHP_loss hTC hT h1 hW.ne'⟩,
    fun TC TH hT => copHPmax_eq hT, fun TC hTC => ⟨copRmax_tendsto hTC, copHPmax_tendsto hTC⟩,
    fun TC TH c h1 hc h2 => Fridge.ofProcess_laws c h1 hc h2,
    fun n R γ TC TH V₁ V₂ hn hR hγ hTC hT hV₁ hV => ?_⟩
  obtain ⟨-, -, -, -, -, h5, h6, h7, h8, h9, h10⟩ := idealGasFridge_attains hn hR hγ hTC hT hV₁ hV
  exact ⟨h5, h6, h7, h8, h9, h10⟩

end W23T0058

namespace W23T0060

open Real Filter Topology Set

/-! ## T-0060. Latent heat is temperature times the entropy jump at a first-order transition

Points of the plane `ℝ × ℝ` are `(T, P)`: temperature and pressure. A linear form `D` on the plane
reads an entropy `s = -D (1, 0)` and a volume `v = D (0, 1)` when it is the derivative of a Gibbs
energy per body (the differential `dg = -s dT + v dP`). -/

section Basics

/-- Every linear form on the plane is fixed by its values on `(1, 0)` and `(0, 1)`. -/
theorem clm_apply_pair (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) : L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have h : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The entropy per body read from a Gibbs derivative: `s = -D (1, 0)`. -/
def entropyOf (D : ℝ × ℝ →L[ℝ] ℝ) : ℝ := -D (1, 0)

/-- The volume per body read from a Gibbs derivative: `v = D (0, 1)`. -/
def volumeOf (D : ℝ × ℝ →L[ℝ] ℝ) : ℝ := D (0, 1)

end Basics

/-! ### 1. The Gibbs differential from the energy's differential

A phase's energy per body is a function `u (s, v)` of its entropy and volume per body. Its slopes at
the phase's state are the temperature and minus the pressure: `∂u/∂s = T`, `∂u/∂v = -P`, that is
`du = T ds - P dv` (the first law with reversible heat `T ds` and work `P dv`). Let `σ (T, P)` and
`ν (T, P)` be the phase's entropy and volume per body at `(T, P)`. Its Gibbs energy is
`g (T, P) = u (σ, ν) - T σ + P ν`. -/

section GibbsDifferential

/-- **The Gibbs differential, derived.** If `σ`, `ν` are differentiable at `x = (T, P)`, `u` is
differentiable at `(σ x, ν x)` with slopes `Du (1, 0) = T` and `Du (0, 1) = -P`, then
`g (y) = u (σ y, ν y) - y.1 * σ y + y.2 * ν y` is differentiable at `x` with derivative
`(dT, dP) ↦ -σ x * dT + ν x * dP`. So `-∂g/∂T = σ x` and `∂g/∂P = ν x`: the entropy and volume read
from `g` are the phase's own. -/
theorem gibbs_differential {u σ ν : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {Dσ Dν Du : ℝ × ℝ →L[ℝ] ℝ}
    (hσ : HasFDerivAt σ Dσ x) (hν : HasFDerivAt ν Dν x) (hu : HasFDerivAt u Du (σ x, ν x))
    (hT : Du (1, 0) = x.1) (hP : Du (0, 1) = -x.2) :
    HasFDerivAt (fun y => u (σ y, ν y) - y.1 * σ y + y.2 * ν y)
      (-(σ x) • ContinuousLinearMap.fst ℝ ℝ ℝ + ν x • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have h1 : HasFDerivAt (fun y => u (σ y, ν y)) (Du.comp (Dσ.prod Dν)) x :=
    hu.comp x (hσ.prodMk hν)
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => y.1 * σ y)
      (x.1 • Dσ + σ x • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (hasFDerivAt_fst).mul hσ
  have h3 : HasFDerivAt (fun y : ℝ × ℝ => y.2 * ν y)
      (x.2 • Dν + ν x • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    (hasFDerivAt_snd).mul hν
  refine ((h1.sub h2).add h3).congr_fderiv ?_
  ext
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [clm_apply_pair Du, hT, hP]
    ring
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [clm_apply_pair Du, hT, hP]
    ring

/-- The entropy and the volume read from the derived Gibbs differential are `σ x` and `ν x`. -/
theorem gibbs_differential_reads (s v : ℝ) :
    entropyOf (-s • ContinuousLinearMap.fst ℝ ℝ ℝ + v • ContinuousLinearMap.snd ℝ ℝ ℝ) = s ∧
      volumeOf (-s • ContinuousLinearMap.fst ℝ ℝ ℝ + v • ContinuousLinearMap.snd ℝ ℝ ℝ) = v := by
  simp [entropyOf, volumeOf]

end GibbsDifferential

/-! ### 2. The coexistence criterion from the second law

One body is a mixture of two phases at fixed `T > 0` and `P`, a fraction `x` in phase `b` and `1 - x`
in phase `a`. Its surroundings hold it at `T` and `P`. Passing from the all-`a` state to the mixture,
the body takes heat `ΔU + P ΔV` (first law, work `P ΔV` against the surroundings) and the
surroundings' entropy changes by minus that heat over `T`. The second law selects the states of
greatest universe entropy. -/

section Coexistence

/-- The state of one body: energy `u`, entropy `s`, volume `v`. -/
structure PhaseState where
  /-- energy per body -/
  u : ℝ
  /-- entropy per body -/
  s : ℝ
  /-- volume per body -/
  v : ℝ

/-- The Gibbs energy per body `u - T s + P v`. -/
def PhaseState.gibbs (T P : ℝ) (a : PhaseState) : ℝ := a.u - T * a.s + P * a.v

/-- The enthalpy per body `u + P v`. -/
def PhaseState.enthalpy (P : ℝ) (a : PhaseState) : ℝ := a.u + P * a.v

/-- The heat taken from the surroundings at fixed pressure `P` from state `a` to state `b`:
`(u_b - u_a) + P (v_b - v_a)`. -/
def heatAtFixedP (P : ℝ) (a b : PhaseState) : ℝ := (b.u - a.u) + P * (b.v - a.v)

/-- The mixture with fraction `x` in phase `b`. -/
def mix (x : ℝ) (a b : PhaseState) : PhaseState :=
  ⟨(1 - x) * a.u + x * b.u, (1 - x) * a.s + x * b.s, (1 - x) * a.v + x * b.v⟩

/-- The universe entropy (body plus surroundings) of the mixture, counted from the all-`a` state:
`s_mix - heatAtFixedP P a mix / T`. -/
def univEntropy (T P : ℝ) (a b : PhaseState) (x : ℝ) : ℝ :=
  (mix x a b).s - heatAtFixedP P a (mix x a b) / T

/-- The universe entropy falls linearly with the Gibbs gap: `s_a - x (g_b - g_a) / T` (`T ≠ 0`). -/
theorem univEntropy_eq {T : ℝ} (hT : T ≠ 0) (P : ℝ) (a b : PhaseState) (x : ℝ) :
    univEntropy T P a b x = a.s - x * (b.gibbs T P - a.gibbs T P) / T := by
  unfold univEntropy mix heatAtFixedP PhaseState.gibbs
  field_simp
  ring

/-- **The coexistence criterion, derived.** At `T > 0`, a mixture with both phases present
(`0 < x < 1`) has the greatest universe entropy among all mixtures `y ∈ [0, 1]` exactly when the
two Gibbs energies per body are equal. -/
theorem coexistence_iff {T : ℝ} (hT : 0 < T) (P : ℝ) (a b : PhaseState) :
    (∃ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, univEntropy T P a b y ≤ univEntropy T P a b x) ↔
      a.gibbs T P = b.gibbs T P := by
  simp only [univEntropy_eq hT.ne']
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, hmax⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := hmax 0 ⟨le_rfl, zero_le_one⟩
      have : 0 < x * (b.gibbs T P - a.gibbs T P) / T := by
        apply div_pos (mul_pos hx0 (sub_pos.2 hlt)) hT
      simp only [zero_mul, zero_div, sub_zero] at h0
      linarith
    · have h1 := hmax 1 ⟨zero_le_one, le_rfl⟩
      have hneg : b.gibbs T P - a.gibbs T P < 0 := sub_neg.2 hgt
      have : (1 - x) * (b.gibbs T P - a.gibbs T P) / T < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.2 hx1) hneg) hT
      have e : 1 * (b.gibbs T P - a.gibbs T P) / T
          = x * (b.gibbs T P - a.gibbs T P) / T + (1 - x) * (b.gibbs T P - a.gibbs T P) / T := by
        field_simp; ring
      linarith
  · intro h
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun y _ => ?_⟩
    rw [h, sub_self, mul_zero, mul_zero]

/-- When `g_a < g_b` (at `T > 0`) the pure phase `a` is the only state of greatest universe
entropy: every mixture with `y ∈ (0, 1]` has strictly less. -/
theorem pure_phase_of_lt {T : ℝ} (hT : 0 < T) (P : ℝ) (a b : PhaseState)
    (hlt : a.gibbs T P < b.gibbs T P) {y : ℝ} (hy : 0 < y) :
    univEntropy T P a b y < univEntropy T P a b 0 := by
  rw [univEntropy_eq hT.ne', univEntropy_eq hT.ne']
  have : 0 < y * (b.gibbs T P - a.gibbs T P) / T := div_pos (mul_pos hy (sub_pos.2 hlt)) hT
  simp only [zero_mul, zero_div, sub_zero]
  linarith

end Coexistence

/-! ### 3. The latent heat -/

section LatentHeat

/-- The heat at fixed pressure is the enthalpy jump: `heatAtFixedP P a b = h_b - h_a`. -/
theorem heatAtFixedP_eq_enthalpy (P : ℝ) (a b : PhaseState) :
    heatAtFixedP P a b = b.enthalpy P - a.enthalpy P := by
  unfold heatAtFixedP PhaseState.enthalpy; ring

/-- The enthalpy jump is the Gibbs jump plus `T` times the entropy jump. -/
theorem enthalpy_jump (T P : ℝ) (a b : PhaseState) :
    b.enthalpy P - a.enthalpy P = (b.gibbs T P - a.gibbs T P) + T * (b.s - a.s) := by
  unfold PhaseState.enthalpy PhaseState.gibbs; ring

/-- **The latent heat.** At coexistence (`g_a = g_b` at `(T, P)`), the heat one body takes from the
surroundings in passing from phase `a` to phase `b` at fixed `T` and `P` is
`L = (u_b - u_a) + P (v_b - v_a) = h_b - h_a = T (s_b - s_a)`. -/
theorem latent_heat (T P : ℝ) (a b : PhaseState) (hco : a.gibbs T P = b.gibbs T P) :
    heatAtFixedP P a b = b.enthalpy P - a.enthalpy P ∧
      heatAtFixedP P a b = T * (b.s - a.s) := by
  refine ⟨heatAtFixedP_eq_enthalpy P a b, ?_⟩
  rw [heatAtFixedP_eq_enthalpy, enthalpy_jump T P, hco, sub_self, zero_add]

/-- At coexistence with `T ≠ 0` the latent heat is zero exactly when the entropy does not jump;
with `T > 0` it is positive exactly when the entropy rises. -/
theorem latent_heat_zero_iff {T P : ℝ} (a b : PhaseState) (hco : a.gibbs T P = b.gibbs T P) :
    (T ≠ 0 → (heatAtFixedP P a b = 0 ↔ b.s - a.s = 0)) ∧
      (0 < T → (0 < heatAtFixedP P a b ↔ 0 < b.s - a.s)) := by
  rw [(latent_heat T P a b hco).2]
  refine ⟨fun hT => ?_, fun hT => ?_⟩
  · rw [mul_eq_zero]; exact ⟨fun h => h.resolve_left hT, fun h => Or.inr h⟩
  · exact ⟨fun h => pos_of_mul_pos_right h hT.le, fun h => mul_pos hT h⟩

/-- **The latent heat in the Gibbs-function form.** Let `g₁, g₂` be Gibbs energies per body and
`D₁, D₂` any linear forms on the plane (in use, their derivatives at `(T, P)`); entropies
`s_i = -D_i (1, 0)`, enthalpies `h_i = g_i + T s_i`. If `g₁ (T, P) = g₂ (T, P)` then
`h₂ - h₁ = T (s₂ - s₁)`. No differentiability is needed for this identity. -/
theorem latent_heat_gibbs_form {g₁ g₂ : ℝ × ℝ → ℝ} (D₁ D₂ : ℝ × ℝ →L[ℝ] ℝ) {T P : ℝ}
    (hco : g₁ (T, P) = g₂ (T, P)) :
    (g₂ (T, P) + T * entropyOf D₂) - (g₁ (T, P) + T * entropyOf D₁)
      = T * (entropyOf D₂ - entropyOf D₁) := by
  rw [hco]; ring

end LatentHeat

/-! ### 4. The Clausius-Clapeyron slope and the first-order kink -/

section Slope

/-- The derivative of `t ↦ g (t, P t)` at `t₀` is `D (1, 0) + P' * D (0, 1)`. -/
theorem hasDerivAt_along {g : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ} {P : ℝ → ℝ} {P' t₀ : ℝ}
    (hg : HasFDerivAt g D (t₀, P t₀)) (hP : HasDerivAt P P' t₀) :
    HasDerivAt (fun t => g (t, P t)) (D (1, 0) + P' * D (0, 1)) t₀ := by
  have hγ : HasDerivAt (fun t => (t, P t)) ((1 : ℝ), P') t₀ := (hasDerivAt_id t₀).prodMk hP
  have := hg.comp_hasDerivAt t₀ hγ
  rw [clm_apply_pair D, one_mul] at this
  exact this

/-- **The Clausius-Clapeyron equation.** Let `g₁, g₂` have derivatives `D₁, D₂` at `(t₀, P t₀)`,
let `P` have derivative `P'` at `t₀`, and let the two phases coexist along the curve near `t₀`
(`g₁ (t, P t) = g₂ (t, P t)` for all `t` near `t₀`). Then `(v₂ - v₁) P' = s₂ - s₁`; if `v₂ ≠ v₁`,
`P' = (s₂ - s₁) / (v₂ - v₁)`, and if moreover `t₀ ≠ 0`, `P' = L / (t₀ (v₂ - v₁))` with
`L = t₀ (s₂ - s₁)`. -/
theorem clausius_clapeyron {g₁ g₂ : ℝ × ℝ → ℝ} {D₁ D₂ : ℝ × ℝ →L[ℝ] ℝ} {P : ℝ → ℝ} {P' t₀ : ℝ}
    (h₁ : HasFDerivAt g₁ D₁ (t₀, P t₀)) (h₂ : HasFDerivAt g₂ D₂ (t₀, P t₀))
    (hP : HasDerivAt P P' t₀) (hco : ∀ᶠ t in 𝓝 t₀, g₁ (t, P t) = g₂ (t, P t)) :
    (volumeOf D₂ - volumeOf D₁) * P' = entropyOf D₂ - entropyOf D₁ ∧
      (volumeOf D₂ - volumeOf D₁ ≠ 0 →
        P' = (entropyOf D₂ - entropyOf D₁) / (volumeOf D₂ - volumeOf D₁)) ∧
      (volumeOf D₂ - volumeOf D₁ ≠ 0 → t₀ ≠ 0 →
        P' = t₀ * (entropyOf D₂ - entropyOf D₁) / (t₀ * (volumeOf D₂ - volumeOf D₁))) := by
  have hd := (hasDerivAt_along h₂ hP).sub (hasDerivAt_along h₁ hP)
  have h0 : HasDerivAt (fun t => g₂ (t, P t) - g₁ (t, P t)) 0 t₀ := by
    apply (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hco] with t ht
    rw [ht, sub_self]
  have he := hd.unique h0
  have key : (volumeOf D₂ - volumeOf D₁) * P' = entropyOf D₂ - entropyOf D₁ := by
    unfold volumeOf entropyOf; linarith
  refine ⟨key, fun hv => ?_, fun hv ht => ?_⟩
  · rw [eq_div_iff hv, mul_comm]; exact key
  · rw [mul_div_mul_left _ _ ht, eq_div_iff hv, mul_comm]; exact key

/-- **The first-order kink.** Along the isobar `P₀`, if the two phases coexist at `T₀`
(`g₁ (T₀, P₀) = g₂ (T₀, P₀)`) and their entropies differ (`s₁ ≠ s₂`, read from the derivatives), then
the equilibrium Gibbs energy `T ↦ min (g₁ (T, P₀)) (g₂ (T, P₀))` is not differentiable at `T₀`: its
slope jumps, and the entropy with it. -/
theorem first_order_kink {g₁ g₂ : ℝ × ℝ → ℝ} {D₁ D₂ : ℝ × ℝ →L[ℝ] ℝ} {T₀ P₀ : ℝ}
    (h₁ : HasFDerivAt g₁ D₁ (T₀, P₀)) (h₂ : HasFDerivAt g₂ D₂ (T₀, P₀))
    (hco : g₁ (T₀, P₀) = g₂ (T₀, P₀)) (hs : entropyOf D₁ ≠ entropyOf D₂) :
    ¬ DifferentiableAt ℝ (fun T => min (g₁ (T, P₀)) (g₂ (T, P₀))) T₀ := by
  intro hdiff
  have hc : HasDerivAt (fun _ : ℝ => P₀) 0 T₀ := hasDerivAt_const T₀ P₀
  have d₁ := hasDerivAt_along (P := fun _ => P₀) h₁ hc
  have d₂ := hasDerivAt_along (P := fun _ => P₀) h₂ hc
  simp only [zero_mul, add_zero] at d₁ d₂
  have hm := hdiff.hasDerivAt
  have m₁ : IsLocalMin (fun T => g₁ (T, P₀) - min (g₁ (T, P₀)) (g₂ (T, P₀))) T₀ := by
    refine Filter.Eventually.of_forall fun T => ?_
    simp only [hco, min_self, sub_self]
    exact sub_nonneg.2 (min_le_left _ _)
  have m₂ : IsLocalMin (fun T => g₂ (T, P₀) - min (g₁ (T, P₀)) (g₂ (T, P₀))) T₀ := by
    refine Filter.Eventually.of_forall fun T => ?_
    simp only [hco, min_self, sub_self]
    exact sub_nonneg.2 (min_le_right _ _)
  have e₁ := m₁.hasDerivAt_eq_zero (d₁.sub hm)
  have e₂ := m₂.hasDerivAt_eq_zero (d₂.sub hm)
  apply hs
  unfold entropyOf
  linarith

end Slope

/-! ### 5. A non-vacuous instance: two phase states that coexist -/

section Instance

/-- Phase `a` at `(T, P) = (1, 1)`: `u = 0`, `s = 1`, `v = 1`; phase `b`: `u = 2`, `s = 3`, `v = 1`.
Their Gibbs energies are both `0`, so they coexist; the latent heat is `L = T (s_b - s_a) = 2 > 0`,
the enthalpy jump; and both phases present is a state of greatest universe entropy. -/
theorem instance_two_phases :
    let a : PhaseState := ⟨0, 1, 1⟩
    let b : PhaseState := ⟨2, 3, 1⟩
    a.gibbs 1 1 = b.gibbs 1 1 ∧ heatAtFixedP 1 a b = 2 ∧ heatAtFixedP 1 a b = 1 * (b.s - a.s) ∧
      (∃ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, univEntropy 1 1 a b y ≤ univEntropy 1 1 a b x) := by
  intro a b
  have hco : a.gibbs 1 1 = b.gibbs 1 1 := by norm_num [a, b, PhaseState.gibbs]
  refine ⟨hco, by norm_num [a, b, heatAtFixedP], (latent_heat 1 1 a b hco).2,
    (coexistence_iff one_pos 1 a b).2 hco⟩

end Instance

/-- **T-0060 flagship: latent heat is temperature times the entropy discontinuity.**

1. (Gibbs differential, derived) If a phase's energy `u (s, v)` has slopes `T` and `-P` at its state
   `(σ x, ν x)` and `σ, ν` are differentiable at `x = (T, P)`, then `g = u (σ, ν) - T σ + P ν` has
   derivative `(dT, dP) ↦ -σ x dT + ν x dP` at `x`.
2. (Coexistence, derived) At `T > 0`, a mixture with both phases present maximizes the universe
   entropy over all mixtures exactly when `g_a = g_b`.
3. (Latent heat) At coexistence the heat taken at fixed `T, P` per body is
   `L = (u_b - u_a) + P (v_b - v_a) = h_b - h_a = T (s_b - s_a)`; `L = 0 ↔ s_b = s_a` for `T ≠ 0`,
   and `0 < L ↔ s_a < s_b` for `T > 0`.
4. (Gibbs form) For `g₁ = g₂` at `(T, P)` and any linear forms `D₁, D₂` (in use, the derivatives),
   with `s_i = -D_i (1, 0)` and `h_i = g_i + T s_i`: `h₂ - h₁ = T (s₂ - s₁)`.
5. (Clausius-Clapeyron) Along a differentiable coexistence curve: `Δv P' = Δs`, so
   `P' = Δs / Δv = L / (T Δv)` when `Δv ≠ 0`, `T ≠ 0`.
6. (First order) With `Δs ≠ 0` the equilibrium Gibbs energy along the isobar is not differentiable
   at the transition. -/
theorem T0060_latent_heat_entropy_jump_complete :
    (∀ {u σ ν : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {Dσ Dν Du : ℝ × ℝ →L[ℝ] ℝ},
        HasFDerivAt σ Dσ x → HasFDerivAt ν Dν x → HasFDerivAt u Du (σ x, ν x) →
        Du (1, 0) = x.1 → Du (0, 1) = -x.2 →
        HasFDerivAt (fun y => u (σ y, ν y) - y.1 * σ y + y.2 * ν y)
          (-(σ x) • ContinuousLinearMap.fst ℝ ℝ ℝ + ν x • ContinuousLinearMap.snd ℝ ℝ ℝ) x) ∧
      (∀ (T P : ℝ) (a b : PhaseState), 0 < T →
        ((∃ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, univEntropy T P a b y ≤ univEntropy T P a b x) ↔
          a.gibbs T P = b.gibbs T P)) ∧
      (∀ (T P : ℝ) (a b : PhaseState), a.gibbs T P = b.gibbs T P →
        heatAtFixedP P a b = b.enthalpy P - a.enthalpy P ∧
        heatAtFixedP P a b = T * (b.s - a.s) ∧
        (T ≠ 0 → (heatAtFixedP P a b = 0 ↔ b.s - a.s = 0)) ∧
        (0 < T → (0 < heatAtFixedP P a b ↔ 0 < b.s - a.s))) ∧
      (∀ {g₁ g₂ : ℝ × ℝ → ℝ} (D₁ D₂ : ℝ × ℝ →L[ℝ] ℝ) {T P : ℝ}, g₁ (T, P) = g₂ (T, P) →
        (g₂ (T, P) + T * entropyOf D₂) - (g₁ (T, P) + T * entropyOf D₁)
          = T * (entropyOf D₂ - entropyOf D₁)) ∧
      (∀ {g₁ g₂ : ℝ × ℝ → ℝ} {D₁ D₂ : ℝ × ℝ →L[ℝ] ℝ} {P : ℝ → ℝ} {P' t₀ : ℝ},
        HasFDerivAt g₁ D₁ (t₀, P t₀) → HasFDerivAt g₂ D₂ (t₀, P t₀) → HasDerivAt P P' t₀ →
        (∀ᶠ t in 𝓝 t₀, g₁ (t, P t) = g₂ (t, P t)) →
        (volumeOf D₂ - volumeOf D₁) * P' = entropyOf D₂ - entropyOf D₁ ∧
        (volumeOf D₂ - volumeOf D₁ ≠ 0 →
          P' = (entropyOf D₂ - entropyOf D₁) / (volumeOf D₂ - volumeOf D₁)) ∧
        (volumeOf D₂ - volumeOf D₁ ≠ 0 → t₀ ≠ 0 →
          P' = t₀ * (entropyOf D₂ - entropyOf D₁) / (t₀ * (volumeOf D₂ - volumeOf D₁)))) ∧
      (∀ {g₁ g₂ : ℝ × ℝ → ℝ} {D₁ D₂ : ℝ × ℝ →L[ℝ] ℝ} {T₀ P₀ : ℝ},
        HasFDerivAt g₁ D₁ (T₀, P₀) → HasFDerivAt g₂ D₂ (T₀, P₀) → g₁ (T₀, P₀) = g₂ (T₀, P₀) →
        entropyOf D₁ ≠ entropyOf D₂ →
        ¬ DifferentiableAt ℝ (fun T => min (g₁ (T, P₀)) (g₂ (T, P₀))) T₀) := by
  refine ⟨fun hσ hν hu hT hP => gibbs_differential hσ hν hu hT hP,
    fun T P a b hT => coexistence_iff hT P a b,
    fun T P a b hco => ⟨(latent_heat T P a b hco).1, (latent_heat T P a b hco).2,
      (latent_heat_zero_iff a b hco).1, (latent_heat_zero_iff a b hco).2⟩,
    fun D₁ D₂ _ _ hco => latent_heat_gibbs_form D₁ D₂ hco,
    fun h₁ h₂ hP hco => clausius_clapeyron h₁ h₂ hP hco,
    fun h₁ h₂ hco hs => first_order_kink h₁ h₂ hco hs⟩

end W23T0060

namespace W23T0061

open Real Filter Topology Set Metric

open W23T0060 (clm_apply_pair entropyOf volumeOf)

/-! ## T-0061. The triple point: isolated, and persistent under small changes of the phases

### 1. A zero of a map persists under perturbation (Banach's contraction theorem) -/

section Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Newton map `x ↦ x - L⁻¹ (F x)` moves pairs of points by
`-(L⁻¹ (F x - F y - L (x - y)))`. -/
theorem newton_sub (L : E ≃L[ℝ] E) (F : E → E) (x y : E) :
    (x - L.symm (F x)) - (y - L.symm (F y)) = -(L.symm (F x - F y - L (x - y))) := by
  rw [map_sub, map_sub, L.symm_apply_apply]
  abel

/-- **Persistence of a zero, by Banach's contraction theorem.** Let `L : E ≃L[ℝ] E` on a Banach
space, `F : E → E`, `x₀ : E`, `r ≥ 0`, `0 ≤ κ < 1`, with
(a) `‖L⁻¹ (F x - F y - L (x - y))‖ ≤ κ ‖x - y‖` for all `x, y` in the closed ball `B(x₀, r)`, and
(b) `‖L⁻¹ (F x₀)‖ ≤ (1 - κ) r`.
Then `F` has exactly one zero `x` in `B(x₀, r)`, and `‖x - x₀‖ ≤ ‖L⁻¹ (F x₀)‖ / (1 - κ)`. The zero
is the fixed point of the contraction `x ↦ x - L⁻¹ (F x)` of the ball. -/
theorem zero_persists [CompleteSpace E] (L : E ≃L[ℝ] E) (F : E → E) (x₀ : E) {r κ : ℝ} (hr : 0 ≤ r)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hlin : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
      ‖L.symm (F x - F y - L (x - y))‖ ≤ κ * ‖x - y‖)
    (hsmall : ‖L.symm (F x₀)‖ ≤ (1 - κ) * r) :
    ∃ x ∈ closedBall x₀ r, F x = 0 ∧ (∀ y ∈ closedBall x₀ r, F y = 0 → y = x) ∧
      ‖x - x₀‖ ≤ ‖L.symm (F x₀)‖ / (1 - κ) := by
  set Φ : E → E := fun x => x - L.symm (F x) with hΦ
  have hlip : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, ‖Φ x - Φ y‖ ≤ κ * ‖x - y‖ := by
    intro x hx y hy
    rw [hΦ, newton_sub, norm_neg]
    exact hlin x hx y hy
  have hΦ0 : Φ x₀ - x₀ = -L.symm (F x₀) := by
    show x₀ - L.symm (F x₀) - x₀ = -L.symm (F x₀)
    abel
  have hmaps : ∀ x ∈ closedBall x₀ r, Φ x ∈ closedBall x₀ r := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    have hx' : ‖x - x₀‖ ≤ r := by rw [← dist_eq_norm]; exact hx
    calc ‖Φ x - x₀‖ = ‖(Φ x - Φ x₀) + (Φ x₀ - x₀)‖ := by congr 1; abel
      _ ≤ ‖Φ x - Φ x₀‖ + ‖Φ x₀ - x₀‖ := norm_add_le _ _
      _ ≤ κ * ‖x - x₀‖ + ‖L.symm (F x₀)‖ := by
          rw [hΦ0, norm_neg]
          exact add_le_add (hlip x hx x₀ (mem_closedBall_self hr)) le_rfl
      _ ≤ κ * r + (1 - κ) * r := add_le_add (mul_le_mul_of_nonneg_left hx' hκ0) hsmall
      _ = r := by ring
  haveI : CompleteSpace (closedBall x₀ r) := IsClosed.completeSpace_coe (hs := isClosed_closedBall)
  haveI : Nonempty (closedBall x₀ r) := ⟨⟨x₀, mem_closedBall_self hr⟩⟩
  let g : closedBall x₀ r → closedBall x₀ r := fun p => ⟨Φ p, hmaps p p.2⟩
  have hg : ContractingWith ⟨κ, hκ0⟩ g := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    · rw [← NNReal.coe_lt_coe, NNReal.coe_one]; exact hκ1
    · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact hlip p p.2 q q.2
  set p := ContractingWith.fixedPoint g hg with hp
  have hfix : Φ p = p := congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hg)
  have hzero : F p = 0 := by
    have h1 : L.symm (F p) = 0 := by
      have : (p : E) - L.symm (F p) = p := hfix
      exact sub_eq_self.1 this
    exact (LinearEquiv.map_eq_zero_iff L.symm.toLinearEquiv).1 h1
  refine ⟨p, p.2, hzero, fun y hy hFy => ?_, ?_⟩
  · have hΦy : Φ y = y := by simp [hΦ, hFy]
    have h := hlip y hy p p.2
    rw [hΦy, hfix] at h
    have hn : ‖y - p‖ = 0 := by
      have hpos : 0 < 1 - κ := by linarith
      have h0 := norm_nonneg (y - p)
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 hn)
  · have hpos : 0 < 1 - κ := by linarith
    rw [le_div_iff₀ hpos]
    have h := hlip p p.2 x₀ (mem_closedBall_self hr)
    rw [hfix] at h
    have : ‖(p : E) - x₀‖ ≤ κ * ‖(p : E) - x₀‖ + ‖L.symm (F x₀)‖ := by
      calc ‖(p : E) - x₀‖ = ‖((p : E) - Φ x₀) + (Φ x₀ - x₀)‖ := by congr 1; abel
        _ ≤ ‖(p : E) - Φ x₀‖ + ‖Φ x₀ - x₀‖ := norm_add_le _ _
        _ ≤ κ * ‖(p : E) - x₀‖ + ‖L.symm (F x₀)‖ := by
            rw [hΦ0, norm_neg]
            have h' := hlip p p.2 x₀ (mem_closedBall_self hr)
            rw [hfix] at h'
            exact add_le_add h' le_rfl
    linarith


/-- The contraction theorem with operator norms: if `‖F x - F y - L (x - y)‖ ≤ c ‖x - y‖` on the
closed ball `B(x₀, r)`, `‖L⁻¹‖ c ≤ κ < 1` and `‖L⁻¹‖ ‖F x₀‖ ≤ (1 - κ) r`, then `F` has exactly one
zero in the ball, within `‖L⁻¹‖ ‖F x₀‖ / (1 - κ)` of `x₀`. -/
theorem zero_persists_of_approx [CompleteSpace E] (L : E ≃L[ℝ] E) (F : E → E) (x₀ : E)
    {r κ c : ℝ} (hr : 0 ≤ r) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (happ : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, ‖F x - F y - L (x - y)‖ ≤ c * ‖x - y‖)
    (hc : ‖(L.symm : E →L[ℝ] E)‖ * c ≤ κ)
    (hsmall : ‖(L.symm : E →L[ℝ] E)‖ * ‖F x₀‖ ≤ (1 - κ) * r) :
    ∃ x ∈ closedBall x₀ r, F x = 0 ∧ (∀ y ∈ closedBall x₀ r, F y = 0 → y = x) ∧
      ‖x - x₀‖ ≤ ‖(L.symm : E →L[ℝ] E)‖ * ‖F x₀‖ / (1 - κ) := by
  set M := ‖(L.symm : E →L[ℝ] E)‖ with hMdef
  have hM : 0 ≤ M := norm_nonneg _
  have hbound : ∀ v : E, ‖L.symm v‖ ≤ M * ‖v‖ := fun v =>
    (L.symm : E →L[ℝ] E).le_opNorm v
  obtain ⟨x, hx, hF, huniq, hdist⟩ := zero_persists L F x₀ hr hκ0 hκ1 (fun x hx y hy => by
      calc ‖L.symm (F x - F y - L (x - y))‖ ≤ M * ‖F x - F y - L (x - y)‖ := hbound _
        _ ≤ M * (c * ‖x - y‖) := mul_le_mul_of_nonneg_left (happ x hx y hy) hM
        _ = (M * c) * ‖x - y‖ := by ring
        _ ≤ κ * ‖x - y‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    ((hbound _).trans hsmall)
  have hpos : 0 < 1 - κ := by linarith
  exact ⟨x, hx, hF, huniq, hdist.trans (div_le_div_of_nonneg_right (hbound _) hpos.le)⟩

/-- **Persistence of a nondegenerate zero under every small perturbation.** Let `F` be strictly
differentiable at `x₀` with invertible derivative `L`, on a Banach space (no condition on `F x₀`;
in use `F x₀ = 0`). Then there
are `r > 0`, `η > 0`, `δ > 0` such that every map `G` whose difference from `F` has Lipschitz
constant at most `η` on the closed ball `B(x₀, r)` and whose value at `x₀` has norm at most `δ` has
exactly one zero in `B(x₀, r)`, and that zero lies within `2 ‖L⁻¹‖ ‖G x₀‖` of `x₀`. -/
theorem zero_persists_under_perturbation [CompleteSpace E] (F : E → E) (L : E ≃L[ℝ] E) (x₀ : E)
    (hF : HasStrictFDerivAt F (L : E →L[ℝ] E) x₀) :
    ∃ r > 0, ∃ η > 0, ∃ δ > 0, ∀ G : E → E,
      (∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
        ‖(G x - F x) - (G y - F y)‖ ≤ η * ‖x - y‖) →
      ‖G x₀‖ ≤ δ →
      ∃ x ∈ closedBall x₀ r, G x = 0 ∧ (∀ y ∈ closedBall x₀ r, G y = 0 → y = x) ∧
        ‖x - x₀‖ ≤ 2 * ‖(L.symm : E →L[ℝ] E)‖ * ‖G x₀‖ := by
  set M := ‖(L.symm : E →L[ℝ] E)‖ with hMdef
  have hM : 0 ≤ M := norm_nonneg _
  set c : ℝ := 1 / (4 * (M + 1)) with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨s, hs, happ⟩ := hF.approximates_deriv_on_nhds (c := ⟨c, hc.le⟩) (Or.inr hc)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  have hsub : closedBall x₀ (ε / 2) ⊆ s :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  refine ⟨ε / 2, half_pos hε, c, hc, ε / 2 / (2 * (M + 1)), by positivity, fun G hG hG0 => ?_⟩
  have happG : ∀ x ∈ closedBall x₀ (ε / 2), ∀ y ∈ closedBall x₀ (ε / 2),
      ‖G x - G y - L (x - y)‖ ≤ (2 * c) * ‖x - y‖ := by
    intro x hx y hy
    have h1 : ‖F x - F y - L (x - y)‖ ≤ c * ‖x - y‖ := happ x (hsub hx) y (hsub hy)
    have h2 := hG x hx y hy
    calc ‖G x - G y - L (x - y)‖ = ‖(F x - F y - L (x - y)) + ((G x - F x) - (G y - F y))‖ := by
          congr 1; abel
      _ ≤ ‖F x - F y - L (x - y)‖ + ‖(G x - F x) - (G y - F y)‖ := norm_add_le _ _
      _ ≤ c * ‖x - y‖ + c * ‖x - y‖ := add_le_add h1 h2
      _ = (2 * c) * ‖x - y‖ := by ring
  have hMc : M * (2 * c) ≤ 1 / 2 := by
    rw [hcdef]
    have : M * (2 * (1 / (4 * (M + 1)))) = M / (2 * (M + 1)) := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    linarith
  have hsmall : M * ‖G x₀‖ ≤ (1 - 1 / 2) * (ε / 2) := by
    calc M * ‖G x₀‖ ≤ M * (ε / 2 / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hG0 hM
      _ = (M / (M + 1)) * (ε / 4) := by field_simp; ring
      _ ≤ 1 * (ε / 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ = (1 - 1 / 2) * (ε / 2) := by ring
  obtain ⟨x, hx, hGx, huniq, hdist⟩ := zero_persists_of_approx L G x₀ (half_pos hε).le
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) happG hMc hsmall
  refine ⟨x, hx, hGx, huniq, ?_⟩
  calc ‖x - x₀‖ ≤ M * ‖G x₀‖ / (1 - 1 / 2) := hdist
    _ = 2 * M * ‖G x₀‖ := by ring

/-- A derivative bound gives the Lipschitz bound used above (mean value inequality on the convex
closed ball). -/
theorem lipschitz_of_fderiv_bound {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H : E → F'} {DH : E → E →L[ℝ] F'} {x₀ : E} {r η : ℝ}
    (hH : ∀ x ∈ closedBall x₀ r, HasFDerivAt H (DH x) x) (hb : ∀ x ∈ closedBall x₀ r, ‖DH x‖ ≤ η) :
    ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, ‖H x - H y‖ ≤ η * ‖x - y‖ := fun _ hx _ hy =>
  (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hH z hz).hasFDerivWithinAt) hb hy hx

end Contraction

/-! ### 2. Three phases: the coexistence map and its Jacobian

Points of the plane are `(T, P)`. A phase is its Gibbs energy per body `g`. Where `g` has derivative
`D`, its entropy is `s = -D (1, 0)` and its volume is `v = D (0, 1)`. Three phases coexist where
their Gibbs energies are equal: the zeros of `F = (g₁ - g₂, g₁ - g₃)`. The readings `entropyOf`,
`volumeOf` and the lemma `clm_apply_pair` are those of the T-0060 part. -/

section Jacobian

/-- The coexistence map of three phases, `(g₁ - g₂, g₁ - g₃)`. -/
def coexMap (g₁ g₂ g₃ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (g₁ x - g₂ x, g₁ x - g₃ x)

theorem coexMap_eq_zero_iff (g₁ g₂ g₃ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    coexMap g₁ g₂ g₃ x = 0 ↔ g₁ x = g₂ x ∧ g₁ x = g₃ x := by
  simp [coexMap, Prod.ext_iff, sub_eq_zero]

/-- The derivative of the coexistence map, `(D₁ - D₂, D₁ - D₃)`. -/
def coexDeriv (D₁ D₂ D₃ : ℝ × ℝ →L[ℝ] ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ := (D₁ - D₂).prod (D₁ - D₃)

theorem coexMap_hasStrictFDerivAt {g₁ g₂ g₃ : ℝ × ℝ → ℝ} {D₁ D₂ D₃ : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (h₁ : HasStrictFDerivAt g₁ D₁ x) (h₂ : HasStrictFDerivAt g₂ D₂ x)
    (h₃ : HasStrictFDerivAt g₃ D₃ x) :
    HasStrictFDerivAt (coexMap g₁ g₂ g₃) (coexDeriv D₁ D₂ D₃) x :=
  (h₁.sub h₂).prodMk (h₁.sub h₃)

/-- The Jacobian determinant in the jumps of entropy and volume:
`(s₃ - s₁) (v₂ - v₁) - (s₂ - s₁) (v₃ - v₁)`. -/
def jumpDet (s₁ s₂ s₃ v₁ v₂ v₃ : ℝ) : ℝ := (s₃ - s₁) * (v₂ - v₁) - (s₂ - s₁) * (v₃ - v₁)

/-- **The Jacobian determinant of the coexistence map** is the jump determinant:
`det (DF) = (s₃ - s₁) (v₂ - v₁) - (s₂ - s₁) (v₃ - v₁)`. -/
theorem det_coexDeriv (D₁ D₂ D₃ : ℝ × ℝ →L[ℝ] ℝ) :
    LinearMap.det (coexDeriv D₁ D₂ D₃ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
      = jumpDet (entropyOf D₁) (entropyOf D₂) (entropyOf D₃)
          (volumeOf D₁) (volumeOf D₂) (volumeOf D₃) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coexDeriv, jumpDet, entropyOf, volumeOf]
  ring

/-- **Non-proportional jumps.** The jump determinant is nonzero exactly when the entropy-jump pair
`(s₂ - s₁, s₃ - s₁)` and the volume-jump pair `(v₂ - v₁, v₃ - v₁)` are linearly independent: the only
`a, b` with `a (s₂ - s₁) + b (v₂ - v₁) = 0` and `a (s₃ - s₁) + b (v₃ - v₁) = 0` are `a = b = 0`. -/
theorem jumpDet_ne_zero_iff (s₁ s₂ s₃ v₁ v₂ v₃ : ℝ) :
    jumpDet s₁ s₂ s₃ v₁ v₂ v₃ ≠ 0 ↔
      ∀ a b : ℝ, a * (s₂ - s₁) + b * (v₂ - v₁) = 0 → a * (s₃ - s₁) + b * (v₃ - v₁) = 0 →
        a = 0 ∧ b = 0 := by
  unfold jumpDet
  constructor
  · intro hd a b h1 h2
    have ha : a * ((s₃ - s₁) * (v₂ - v₁) - (s₂ - s₁) * (v₃ - v₁)) = 0 := by
      linear_combination (v₂ - v₁) * h2 - (v₃ - v₁) * h1
    have hb : b * ((s₃ - s₁) * (v₂ - v₁) - (s₂ - s₁) * (v₃ - v₁)) = 0 := by
      linear_combination (s₃ - s₁) * h1 - (s₂ - s₁) * h2
    exact ⟨(mul_eq_zero.1 ha).resolve_right hd, (mul_eq_zero.1 hb).resolve_right hd⟩
  · intro h hd
    by_cases h12 : v₂ - v₁ = 0 ∧ s₂ - s₁ = 0
    · by_cases h13 : v₃ - v₁ = 0 ∧ s₃ - s₁ = 0
      · have := h 1 0 (by rw [h12.2]; ring) (by rw [h13.2]; ring)
        exact one_ne_zero this.1
      · have := h (v₃ - v₁) (-(s₃ - s₁)) (by rw [h12.1, h12.2]; ring) (by ring)
        exact h13 ⟨this.1, neg_eq_zero.1 this.2⟩
    · have := h (v₂ - v₁) (-(s₂ - s₁)) (by ring) (by linear_combination hd)
      exact h12 ⟨this.1, neg_eq_zero.1 this.2⟩

/-- **Distinct coexistence slopes.** With nonzero volume jumps, the jump determinant is nonzero
exactly when the Clausius-Clapeyron slopes `(s₂ - s₁) / (v₂ - v₁)` and `(s₃ - s₁) / (v₃ - v₁)` of the
coexistence lines of phases `1, 2` and `1, 3` differ. -/
theorem jumpDet_ne_zero_iff_slopes {s₁ s₂ s₃ v₁ v₂ v₃ : ℝ} (h₂ : v₂ - v₁ ≠ 0) (h₃ : v₃ - v₁ ≠ 0) :
    jumpDet s₁ s₂ s₃ v₁ v₂ v₃ ≠ 0 ↔ (s₂ - s₁) / (v₂ - v₁) ≠ (s₃ - s₁) / (v₃ - v₁) := by
  unfold jumpDet
  rw [not_iff_not.symm, not_not, not_not, div_eq_div_iff h₂ h₃]
  constructor <;> intro h <;> linarith

end Jacobian

/-! ### 3. Isolation and persistence of the triple point -/

section TriplePoint

theorem norm_prod_le_of_abs_le {p : ℝ × ℝ} {C : ℝ} (h1 : |p.1| ≤ C) (h2 : |p.2| ≤ C) : ‖p‖ ≤ C := by
  rw [Prod.norm_def]
  exact max_le (by rwa [Real.norm_eq_abs]) (by rwa [Real.norm_eq_abs])

/-- The invertible derivative of the coexistence map, when the jump determinant is nonzero. -/
def coexEquiv (D₁ D₂ D₃ : ℝ × ℝ →L[ℝ] ℝ)
    (hdet : jumpDet (entropyOf D₁) (entropyOf D₂) (entropyOf D₃)
      (volumeOf D₁) (volumeOf D₂) (volumeOf D₃) ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (coexDeriv D₁ D₂ D₃).toContinuousLinearEquivOfDetNeZero (by
    rw [ContinuousLinearMap.det, det_coexDeriv]; exact hdet)

theorem coe_coexEquiv (D₁ D₂ D₃ : ℝ × ℝ →L[ℝ] ℝ)
    (hdet : jumpDet (entropyOf D₁) (entropyOf D₂) (entropyOf D₃)
      (volumeOf D₁) (volumeOf D₂) (volumeOf D₃) ≠ 0) :
    (coexEquiv D₁ D₂ D₃ hdet : ℝ × ℝ →L[ℝ] ℝ × ℝ) = coexDeriv D₁ D₂ D₃ :=
  ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _

/-- **Persistence of the triple point under C¹-small changes (Lipschitz form).** Let `g₁, g₂, g₃` be
strictly differentiable at `x` with derivatives `D₁, D₂, D₃`, coexisting at `x`
(`g₁ x = g₂ x = g₃ x`), with nonzero jump determinant. Then there are `r > 0`, `η > 0`, `δ > 0` and
`C ≥ 0` such that for all `f₁, f₂, f₃` whose changes `fᵢ - gᵢ` have Lipschitz constant at most `η`
on the closed ball `B(x, r)` and size at most `δ` at `x`: the changed phases have exactly one triple
point `y` in `B(x, r)`, and `‖y - x‖ ≤ C ‖F̃ x‖` with `F̃ = (f₁ - f₂, f₁ - f₃)`. -/
theorem triple_point_persists {g₁ g₂ g₃ : ℝ × ℝ → ℝ} {D₁ D₂ D₃ : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (h₁ : HasStrictFDerivAt g₁ D₁ x) (h₂ : HasStrictFDerivAt g₂ D₂ x)
    (h₃ : HasStrictFDerivAt g₃ D₃ x) (hco : g₁ x = g₂ x ∧ g₁ x = g₃ x)
    (hdet : jumpDet (entropyOf D₁) (entropyOf D₂) (entropyOf D₃)
      (volumeOf D₁) (volumeOf D₂) (volumeOf D₃) ≠ 0) :
    ∃ r > 0, ∃ η > 0, ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ f₁ f₂ f₃ : ℝ × ℝ → ℝ,
      (∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
        |(f₁ y - g₁ y) - (f₁ z - g₁ z)| ≤ η * ‖y - z‖) →
      (∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
        |(f₂ y - g₂ y) - (f₂ z - g₂ z)| ≤ η * ‖y - z‖) →
      (∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
        |(f₃ y - g₃ y) - (f₃ z - g₃ z)| ≤ η * ‖y - z‖) →
      |f₁ x - g₁ x| ≤ δ → |f₂ x - g₂ x| ≤ δ → |f₃ x - g₃ x| ≤ δ →
      ∃ y ∈ closedBall x r, (f₁ y = f₂ y ∧ f₁ y = f₃ y) ∧
        (∀ z ∈ closedBall x r, f₁ z = f₂ z ∧ f₁ z = f₃ z → z = y) ∧
        ‖y - x‖ ≤ C * ‖coexMap f₁ f₂ f₃ x‖ := by
  set L := coexEquiv D₁ D₂ D₃ hdet
  have hF : HasStrictFDerivAt (coexMap g₁ g₂ g₃) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) x := by
    rw [coe_coexEquiv]; exact coexMap_hasStrictFDerivAt h₁ h₂ h₃
  obtain ⟨r, hr, η, hη, δ, hδ, hmain⟩ := zero_persists_under_perturbation _ L x hF
  refine ⟨r, hr, η / 2, half_pos hη, δ / 2, half_pos hδ, 2 * ‖(L.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ)‖,
    by positivity, fun f₁ f₂ f₃ l₁ l₂ l₃ e₁ e₂ e₃ => ?_⟩
  have hlip : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
      ‖(coexMap f₁ f₂ f₃ y - coexMap g₁ g₂ g₃ y) - (coexMap f₁ f₂ f₃ z - coexMap g₁ g₂ g₃ z)‖
        ≤ η * ‖y - z‖ := by
    intro y hy z hz
    have a₁ := l₁ y hy z hz
    have a₂ := l₂ y hy z hz
    have a₃ := l₃ y hy z hz
    apply norm_prod_le_of_abs_le
    · simp only [coexMap, Prod.fst_sub]
      calc |f₁ y - f₂ y - (g₁ y - g₂ y) - (f₁ z - f₂ z - (g₁ z - g₂ z))|
          = |((f₁ y - g₁ y) - (f₁ z - g₁ z)) - ((f₂ y - g₂ y) - (f₂ z - g₂ z))| := by
            congr 1; ring
        _ ≤ |(f₁ y - g₁ y) - (f₁ z - g₁ z)| + |(f₂ y - g₂ y) - (f₂ z - g₂ z)| := abs_sub _ _
        _ ≤ η / 2 * ‖y - z‖ + η / 2 * ‖y - z‖ := add_le_add a₁ a₂
        _ = η * ‖y - z‖ := by ring
    · simp only [coexMap, Prod.snd_sub]
      calc |f₁ y - f₃ y - (g₁ y - g₃ y) - (f₁ z - f₃ z - (g₁ z - g₃ z))|
          = |((f₁ y - g₁ y) - (f₁ z - g₁ z)) - ((f₃ y - g₃ y) - (f₃ z - g₃ z))| := by
            congr 1; ring
        _ ≤ |(f₁ y - g₁ y) - (f₁ z - g₁ z)| + |(f₃ y - g₃ y) - (f₃ z - g₃ z)| := abs_sub _ _
        _ ≤ η / 2 * ‖y - z‖ + η / 2 * ‖y - z‖ := add_le_add a₁ a₃
        _ = η * ‖y - z‖ := by ring
  have hsmall : ‖coexMap f₁ f₂ f₃ x‖ ≤ δ := by
    apply norm_prod_le_of_abs_le
    · show |f₁ x - f₂ x| ≤ δ
      calc |f₁ x - f₂ x| = |(f₁ x - g₁ x) - (f₂ x - g₂ x)| := by rw [hco.1]; ring_nf
        _ ≤ |f₁ x - g₁ x| + |f₂ x - g₂ x| := abs_sub _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add e₁ e₂
        _ = δ := by ring
    · show |f₁ x - f₃ x| ≤ δ
      calc |f₁ x - f₃ x| = |(f₁ x - g₁ x) - (f₃ x - g₃ x)| := by rw [hco.2]; ring_nf
        _ ≤ |f₁ x - g₁ x| + |f₃ x - g₃ x| := abs_sub _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add e₁ e₃
        _ = δ := by ring
  obtain ⟨y, hy, hGy, huniq, hdist⟩ := hmain (coexMap f₁ f₂ f₃) hlip hsmall
  exact ⟨y, hy, (coexMap_eq_zero_iff _ _ _ _).1 hGy,
    fun z hz hzc => huniq z hz ((coexMap_eq_zero_iff _ _ _ _).2 hzc), hdist⟩

/-- **Isolation of the triple point.** Under the hypotheses of `triple_point_persists`, `x` is the
only triple point in some closed ball `B(x, r)`, `r > 0`. -/
theorem triple_point_isolated {g₁ g₂ g₃ : ℝ × ℝ → ℝ} {D₁ D₂ D₃ : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (h₁ : HasStrictFDerivAt g₁ D₁ x) (h₂ : HasStrictFDerivAt g₂ D₂ x)
    (h₃ : HasStrictFDerivAt g₃ D₃ x) (hco : g₁ x = g₂ x ∧ g₁ x = g₃ x)
    (hdet : jumpDet (entropyOf D₁) (entropyOf D₂) (entropyOf D₃)
      (volumeOf D₁) (volumeOf D₂) (volumeOf D₃) ≠ 0) :
    ∃ r > 0, ∀ y ∈ closedBall x r, g₁ y = g₂ y ∧ g₁ y = g₃ y → y = x := by
  obtain ⟨r, hr, η, hη, δ, hδ, C, -, hmain⟩ := triple_point_persists h₁ h₂ h₃ hco hdet
  have z0 : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r, ∀ g : ℝ × ℝ → ℝ,
      |(g y - g y) - (g z - g z)| ≤ η * ‖y - z‖ := by
    intro y _ z _ g; simp only [sub_self, abs_zero]; positivity
  have e0 : ∀ g : ℝ × ℝ → ℝ, |g x - g x| ≤ δ := fun g => by rw [sub_self, abs_zero]; exact hδ.le
  obtain ⟨y₀, -, -, huniq, -⟩ := hmain g₁ g₂ g₃ (fun y hy z hz => z0 y hy z hz g₁)
    (fun y hy z hz => z0 y hy z hz g₂) (fun y hy z hz => z0 y hy z hz g₃) (e0 g₁) (e0 g₂) (e0 g₃)
  have hx : x = y₀ := huniq x (mem_closedBall_self hr.le) hco
  exact ⟨r, hr, fun y hy hyc => (huniq y hy hyc).trans hx.symm⟩

/-- **Persistence under C¹-small changes (derivative form).** Under the hypotheses of
`triple_point_persists` there are `r > 0`, `η > 0`, `δ > 0`, `C ≥ 0` such that for all `fᵢ` whose
changes `fᵢ - gᵢ` are differentiable at every point of `B(x, r)` with derivative norm at most `η`, and
have size at most `δ` at `x`, the changed phases have exactly one triple point `y` in `B(x, r)`,
with `‖y - x‖ ≤ C ‖F̃ x‖`. -/
theorem triple_point_persists_C1 {g₁ g₂ g₃ : ℝ × ℝ → ℝ} {D₁ D₂ D₃ : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (h₁ : HasStrictFDerivAt g₁ D₁ x) (h₂ : HasStrictFDerivAt g₂ D₂ x)
    (h₃ : HasStrictFDerivAt g₃ D₃ x) (hco : g₁ x = g₂ x ∧ g₁ x = g₃ x)
    (hdet : jumpDet (entropyOf D₁) (entropyOf D₂) (entropyOf D₃)
      (volumeOf D₁) (volumeOf D₂) (volumeOf D₃) ≠ 0) :
    ∃ r > 0, ∃ η > 0, ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f₁ f₂ f₃ : ℝ × ℝ → ℝ) (E₁ E₂ E₃ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ),
      (∀ y ∈ closedBall x r, HasFDerivAt (fun z => f₁ z - g₁ z) (E₁ y) y ∧ ‖E₁ y‖ ≤ η) →
      (∀ y ∈ closedBall x r, HasFDerivAt (fun z => f₂ z - g₂ z) (E₂ y) y ∧ ‖E₂ y‖ ≤ η) →
      (∀ y ∈ closedBall x r, HasFDerivAt (fun z => f₃ z - g₃ z) (E₃ y) y ∧ ‖E₃ y‖ ≤ η) →
      |f₁ x - g₁ x| ≤ δ → |f₂ x - g₂ x| ≤ δ → |f₃ x - g₃ x| ≤ δ →
      ∃ y ∈ closedBall x r, (f₁ y = f₂ y ∧ f₁ y = f₃ y) ∧
        (∀ z ∈ closedBall x r, f₁ z = f₂ z ∧ f₁ z = f₃ z → z = y) ∧
        ‖y - x‖ ≤ C * ‖coexMap f₁ f₂ f₃ x‖ := by
  obtain ⟨r, hr, η, hη, δ, hδ, C, hC, hmain⟩ := triple_point_persists h₁ h₂ h₃ hco hdet
  refine ⟨r, hr, η, hη, δ, hδ, C, hC, fun f₁ f₂ f₃ E₁ E₂ E₃ d₁ d₂ d₃ e₁ e₂ e₃ => ?_⟩
  have lip : ∀ (g f : ℝ × ℝ → ℝ) (Eg : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ),
      (∀ y ∈ closedBall x r, HasFDerivAt (fun z => f z - g z) (Eg y) y ∧ ‖Eg y‖ ≤ η) →
      ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
        |(f y - g y) - (f z - g z)| ≤ η * ‖y - z‖ := by
    intro g f Eg hd y hy z hz
    have := lipschitz_of_fderiv_bound (H := fun z => f z - g z) (fun w hw => (hd w hw).1)
      (fun w hw => (hd w hw).2) y hy z hz
    rwa [Real.norm_eq_abs] at this
  exact hmain f₁ f₂ f₃ (lip g₁ f₁ E₁ d₁) (lip g₂ f₂ E₂ d₂) (lip g₃ f₃ E₃ d₃) e₁ e₂ e₃

end TriplePoint

/-! ### 4. A witness, and the degenerate case of proportional jumps -/

section Examples

/-- The affine phase with entropy `s` and volume `v` through `(T₀, P₀)`:
`g (T, P) = -s (T - T₀) + v (P - P₀)`. -/
def affinePhase (s v T₀ P₀ : ℝ) (x : ℝ × ℝ) : ℝ := -s * (x.1 - T₀) + v * (x.2 - P₀)

/-- The derivative of the affine phase: `(dT, dP) ↦ -s dT + v dP`. -/
def affineDeriv (s v : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (-s) • ContinuousLinearMap.fst ℝ ℝ ℝ + v • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem affinePhase_hasStrictFDerivAt (s v T₀ P₀ : ℝ) (x : ℝ × ℝ) :
    HasStrictFDerivAt (affinePhase s v T₀ P₀) (affineDeriv s v) x := by
  have e : affinePhase s v T₀ P₀ = fun y => affineDeriv s v y + (s * T₀ - v * P₀) := by
    funext y; simp [affinePhase, affineDeriv]; ring
  rw [e]
  exact (affineDeriv s v).hasStrictFDerivAt.add_const _

theorem affineDeriv_reads (s v : ℝ) : entropyOf (affineDeriv s v) = s ∧ volumeOf (affineDeriv s v) = v := by
  simp [entropyOf, volumeOf, affineDeriv]

/-- **The witness.** Three affine phases through `(T₀, P₀)` with entropies `0, 1, 2` and volumes
`1, 11/10, 10` (a solid, a liquid slightly larger, a vapour much larger): they coexist at `(T₀, P₀)`,
the jump determinant is `-44/5 ≠ 0`, `(T₀, P₀)` is their only triple point in the whole plane, and
the persistence theorem applies to them. -/
theorem witness_triple_point (T₀ P₀ : ℝ) :
    let g₁ := affinePhase 0 1 T₀ P₀
    let g₂ := affinePhase 1 (11 / 10) T₀ P₀
    let g₃ := affinePhase 2 10 T₀ P₀
    (g₁ (T₀, P₀) = g₂ (T₀, P₀) ∧ g₁ (T₀, P₀) = g₃ (T₀, P₀)) ∧
      jumpDet (entropyOf (affineDeriv 0 1)) (entropyOf (affineDeriv 1 (11 / 10)))
        (entropyOf (affineDeriv 2 10)) (volumeOf (affineDeriv 0 1))
        (volumeOf (affineDeriv 1 (11 / 10))) (volumeOf (affineDeriv 2 10)) = -44 / 5 ∧
      (∀ y : ℝ × ℝ, g₁ y = g₂ y ∧ g₁ y = g₃ y → y = (T₀, P₀)) ∧
      (∃ r > 0, ∃ η > 0, ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ f₁ f₂ f₃ : ℝ × ℝ → ℝ,
        (∀ y ∈ closedBall (T₀, P₀) r, ∀ z ∈ closedBall (T₀, P₀) r,
          |(f₁ y - g₁ y) - (f₁ z - g₁ z)| ≤ η * ‖y - z‖) →
        (∀ y ∈ closedBall (T₀, P₀) r, ∀ z ∈ closedBall (T₀, P₀) r,
          |(f₂ y - g₂ y) - (f₂ z - g₂ z)| ≤ η * ‖y - z‖) →
        (∀ y ∈ closedBall (T₀, P₀) r, ∀ z ∈ closedBall (T₀, P₀) r,
          |(f₃ y - g₃ y) - (f₃ z - g₃ z)| ≤ η * ‖y - z‖) →
        |f₁ (T₀, P₀) - g₁ (T₀, P₀)| ≤ δ → |f₂ (T₀, P₀) - g₂ (T₀, P₀)| ≤ δ →
        |f₃ (T₀, P₀) - g₃ (T₀, P₀)| ≤ δ →
        ∃ y ∈ closedBall (T₀, P₀) r, (f₁ y = f₂ y ∧ f₁ y = f₃ y) ∧
          (∀ z ∈ closedBall (T₀, P₀) r, f₁ z = f₂ z ∧ f₁ z = f₃ z → z = y) ∧
          ‖y - (T₀, P₀)‖ ≤ C * ‖coexMap f₁ f₂ f₃ (T₀, P₀)‖) := by
  intro g₁ g₂ g₃
  have hco : g₁ (T₀, P₀) = g₂ (T₀, P₀) ∧ g₁ (T₀, P₀) = g₃ (T₀, P₀) := by
    simp [g₁, g₂, g₃, affinePhase]
  have hdet : jumpDet (entropyOf (affineDeriv 0 1)) (entropyOf (affineDeriv 1 (11 / 10)))
      (entropyOf (affineDeriv 2 10)) (volumeOf (affineDeriv 0 1))
      (volumeOf (affineDeriv 1 (11 / 10))) (volumeOf (affineDeriv 2 10)) = -44 / 5 := by
    simp only [(affineDeriv_reads _ _).1, (affineDeriv_reads _ _).2, jumpDet]; norm_num
  refine ⟨hco, hdet, fun y hy => ?_, triple_point_persists
    (affinePhase_hasStrictFDerivAt _ _ _ _ _) (affinePhase_hasStrictFDerivAt _ _ _ _ _)
    (affinePhase_hasStrictFDerivAt _ _ _ _ _) hco (by rw [hdet]; norm_num)⟩
  obtain ⟨h12, h13⟩ := hy
  simp only [g₁, g₂, g₃, affinePhase] at h12 h13
  have hP : y.2 - P₀ = 0 := by nlinarith
  have hT : y.1 - T₀ = 0 := by nlinarith
  ext <;> simp <;> linarith

/-- **Proportional jumps: the decoy.** Three affine phases through `(T₀, P₀)` with entropies
`0, 1, 2` and volumes `0, 1, 2` (jumps `(1, 2)` and `(1, 2)`, proportional) have jump determinant
`0`; every point `(T₀ + t, P₀ + t)` of a whole line is a triple point (so `(T₀, P₀)` is not
isolated); and for every `ε ≠ 0`, shifting the third phase by `ε` leaves no triple point at all. -/
theorem proportional_jumps_degenerate (T₀ P₀ : ℝ) :
    let g₁ := affinePhase 0 0 T₀ P₀
    let g₂ := affinePhase 1 1 T₀ P₀
    let g₃ := affinePhase 2 2 T₀ P₀
    jumpDet (entropyOf (affineDeriv 0 0)) (entropyOf (affineDeriv 1 1))
        (entropyOf (affineDeriv 2 2)) (volumeOf (affineDeriv 0 0))
        (volumeOf (affineDeriv 1 1)) (volumeOf (affineDeriv 2 2)) = 0 ∧
      (∀ t : ℝ, g₁ (T₀ + t, P₀ + t) = g₂ (T₀ + t, P₀ + t) ∧
        g₁ (T₀ + t, P₀ + t) = g₃ (T₀ + t, P₀ + t)) ∧
      (∀ r > 0, ∃ y ∈ closedBall (T₀, P₀) r, y ≠ (T₀, P₀) ∧ g₁ y = g₂ y ∧ g₁ y = g₃ y) ∧
      (∀ ε : ℝ, ε ≠ 0 → ∀ y : ℝ × ℝ, ¬ (g₁ y = g₂ y ∧ g₁ y = g₃ y + ε)) := by
  intro g₁ g₂ g₃
  have hline : ∀ t : ℝ, g₁ (T₀ + t, P₀ + t) = g₂ (T₀ + t, P₀ + t) ∧
      g₁ (T₀ + t, P₀ + t) = g₃ (T₀ + t, P₀ + t) := by
    intro t; simp [g₁, g₂, g₃, affinePhase]
  refine ⟨?_, hline, fun r hr => ?_, fun ε hε y ⟨h12, h13⟩ => ?_⟩
  · simp only [(affineDeriv_reads _ _).1, (affineDeriv_reads _ _).2, jumpDet]; norm_num
  · refine ⟨(T₀ + r, P₀ + r), ?_, ?_, hline r⟩
    · rw [mem_closedBall, dist_eq_norm, Prod.norm_def]
      simp [abs_of_pos hr]
    · intro h
      have := congrArg Prod.fst h
      simp at this
      linarith
  · simp only [g₁, g₂, g₃, affinePhase] at h12 h13
    apply hε
    linarith

end Examples

/-- **T-0061 flagship: the triple point is isolated and persists under small changes when the
entropy and volume jumps are not proportional; with proportional jumps both fail in the affine
decoy.**

For three phases `g₁, g₂, g₃` strictly differentiable at `x = (T, P)` with derivatives `D₁, D₂, D₃`
(entropies `sᵢ = -Dᵢ (1, 0)`, volumes `vᵢ = Dᵢ (0, 1)`):
1. the Jacobian determinant of `F = (g₁ - g₂, g₁ - g₃)` is
   `(s₃ - s₁) (v₂ - v₁) - (s₂ - s₁) (v₃ - v₁)`;
2. it is nonzero exactly when the entropy-jump and volume-jump pairs are linearly independent, and
   (for nonzero volume jumps) exactly when the coexistence slopes of the pairs `1, 2` and `1, 3` differ;
3. if the phases coexist at `x` and the determinant is nonzero: `x` is the only triple point in some
   closed ball; and there are `r, η, δ > 0`, `C ≥ 0` such that every change of the three phases with
   derivative norm at most `η` on `B(x, r)` and size at most `δ` at `x` leaves exactly one triple
   point `y` in `B(x, r)`, with `‖y - x‖ ≤ C ‖F̃ x‖`;
4. a witness with a unique triple point in the whole plane, and the degenerate decoy with proportional
   jumps: a whole line of triple points, all destroyed by any nonzero shift. -/
theorem T0061_triple_point_isolation_persistence_complete :
    (∀ D₁ D₂ D₃ : ℝ × ℝ →L[ℝ] ℝ,
        LinearMap.det (coexDeriv D₁ D₂ D₃ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
          = jumpDet (entropyOf D₁) (entropyOf D₂) (entropyOf D₃)
              (volumeOf D₁) (volumeOf D₂) (volumeOf D₃)) ∧
      (∀ s₁ s₂ s₃ v₁ v₂ v₃ : ℝ, jumpDet s₁ s₂ s₃ v₁ v₂ v₃ ≠ 0 ↔
        ∀ a b : ℝ, a * (s₂ - s₁) + b * (v₂ - v₁) = 0 → a * (s₃ - s₁) + b * (v₃ - v₁) = 0 →
          a = 0 ∧ b = 0) ∧
      (∀ s₁ s₂ s₃ v₁ v₂ v₃ : ℝ, v₂ - v₁ ≠ 0 → v₃ - v₁ ≠ 0 →
        (jumpDet s₁ s₂ s₃ v₁ v₂ v₃ ≠ 0 ↔ (s₂ - s₁) / (v₂ - v₁) ≠ (s₃ - s₁) / (v₃ - v₁))) ∧
      (∀ {g₁ g₂ g₃ : ℝ × ℝ → ℝ} {D₁ D₂ D₃ : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ},
        HasStrictFDerivAt g₁ D₁ x → HasStrictFDerivAt g₂ D₂ x → HasStrictFDerivAt g₃ D₃ x →
        g₁ x = g₂ x ∧ g₁ x = g₃ x →
        jumpDet (entropyOf D₁) (entropyOf D₂) (entropyOf D₃)
          (volumeOf D₁) (volumeOf D₂) (volumeOf D₃) ≠ 0 →
        (∃ r > 0, ∀ y ∈ closedBall x r, g₁ y = g₂ y ∧ g₁ y = g₃ y → y = x) ∧
        (∃ r > 0, ∃ η > 0, ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧
          ∀ (f₁ f₂ f₃ : ℝ × ℝ → ℝ) (E₁ E₂ E₃ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ),
          (∀ y ∈ closedBall x r, HasFDerivAt (fun z => f₁ z - g₁ z) (E₁ y) y ∧ ‖E₁ y‖ ≤ η) →
          (∀ y ∈ closedBall x r, HasFDerivAt (fun z => f₂ z - g₂ z) (E₂ y) y ∧ ‖E₂ y‖ ≤ η) →
          (∀ y ∈ closedBall x r, HasFDerivAt (fun z => f₃ z - g₃ z) (E₃ y) y ∧ ‖E₃ y‖ ≤ η) →
          |f₁ x - g₁ x| ≤ δ → |f₂ x - g₂ x| ≤ δ → |f₃ x - g₃ x| ≤ δ →
          ∃ y ∈ closedBall x r, (f₁ y = f₂ y ∧ f₁ y = f₃ y) ∧
            (∀ z ∈ closedBall x r, f₁ z = f₂ z ∧ f₁ z = f₃ z → z = y) ∧
            ‖y - x‖ ≤ C * ‖coexMap f₁ f₂ f₃ x‖)) ∧
      (∀ T₀ P₀ : ℝ, ∀ y : ℝ × ℝ,
        affinePhase 0 1 T₀ P₀ y = affinePhase 1 (11 / 10) T₀ P₀ y ∧
          affinePhase 0 1 T₀ P₀ y = affinePhase 2 10 T₀ P₀ y → y = (T₀, P₀)) ∧
      (∀ T₀ P₀ : ℝ, (∀ r > 0, ∃ y ∈ closedBall (T₀, P₀) r, y ≠ (T₀, P₀) ∧
          affinePhase 0 0 T₀ P₀ y = affinePhase 1 1 T₀ P₀ y ∧
          affinePhase 0 0 T₀ P₀ y = affinePhase 2 2 T₀ P₀ y) ∧
        (∀ ε : ℝ, ε ≠ 0 → ∀ y : ℝ × ℝ, ¬ (affinePhase 0 0 T₀ P₀ y = affinePhase 1 1 T₀ P₀ y ∧
          affinePhase 0 0 T₀ P₀ y = affinePhase 2 2 T₀ P₀ y + ε))) := by
  refine ⟨det_coexDeriv, jumpDet_ne_zero_iff, fun s₁ s₂ s₃ v₁ v₂ v₃ h₂ h₃ =>
    jumpDet_ne_zero_iff_slopes h₂ h₃, fun h₁ h₂ h₃ hco hdet =>
    ⟨triple_point_isolated h₁ h₂ h₃ hco hdet, triple_point_persists_C1 h₁ h₂ h₃ hco hdet⟩,
    fun T₀ P₀ => (witness_triple_point T₀ P₀).2.2.1, fun T₀ P₀ =>
    ⟨(proportional_jumps_degenerate T₀ P₀).2.2.1, (proportional_jumps_degenerate T₀ P₀).2.2.2⟩⟩

end W23T0061

namespace W23T0063

open Real Filter Topology Set

/-! ## T-0063. The Ehrenfest classification of phase transitions

Two phases have Gibbs energies per body `g₁, g₂` on the plane of `(T, P)`. On one side of their
coexistence line the equilibrium free energy is `g₁`, on the other `g₂`. The `k`-th derivative of the
free energy jumps at a point `x` of the line by `D^k g₂ x - D^k g₁ x`, which is `D^k (g₂ - g₁) x`
for phases of class `C^k` at `x` (`jump_eq`). The
transition at `x` has Ehrenfest order `n` when the derivatives of the free energy of every order
below `n` are continuous there (their jumps vanish) and the `n`-th is not. All derivatives here are
Mathlib's Fréchet derivatives `iteratedFDeriv ℝ k`. -/

section Order

/-- Every derivative of `f` of order below `n` vanishes at `x` (order `0` is the value `f x`). -/
def VanishesBelow (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (n : ℕ) : Prop :=
  ∀ k < n, iteratedFDeriv ℝ k f x = 0

/-- `f` has Ehrenfest order `n` at `x`: its derivatives below order `n` vanish at `x` and its `n`-th
derivative does not. -/
def IsEhrenfestOrder (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (n : ℕ) : Prop :=
  VanishesBelow f x n ∧ iteratedFDeriv ℝ n f x ≠ 0

/-- The Ehrenfest order is unique. -/
theorem IsEhrenfestOrder.unique {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {n m : ℕ} (h₁ : IsEhrenfestOrder f x n)
    (h₂ : IsEhrenfestOrder f x m) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact absurd (h₂.1 n h) h₁.2
  · exact h
  · exact absurd (h₁.1 m h) h₂.2

/-- At a coexistence point (`f x = 0`) the order is at least `1`. -/
theorem IsEhrenfestOrder.one_le {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {n : ℕ} (h : IsEhrenfestOrder f x n)
    (h0 : f x = 0) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exfalso; apply h.2
    rw [← norm_eq_zero, norm_iteratedFDeriv_zero, h0, norm_zero]
  · exact hn

/-- **The jump of the `k`-th derivative of the free energy** across the coexistence line is the
`k`-th derivative of `g₂ - g₁` (for `g₁, g₂` of class `C^k` at `x`). -/
theorem jump_eq {g₁ g₂ : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {k : ℕ} (h₁ : ContDiffAt ℝ k g₁ x)
    (h₂ : ContDiffAt ℝ k g₂ x) :
    iteratedFDeriv ℝ k g₂ x - iteratedFDeriv ℝ k g₁ x = iteratedFDeriv ℝ k (fun y => g₂ y - g₁ y) x := by
  have e : (fun y => g₂ y - g₁ y) = g₂ + fun y => -g₁ y := by funext y; simp [sub_eq_add_neg]
  rw [e, iteratedFDeriv_add_apply h₂ h₁.neg, show (fun y => -g₁ y) = -g₁ from rfl,
    iteratedFDeriv_neg_apply, sub_eq_add_neg]

/-- **The Ehrenfest classification.** For phases of class `C^n` at `x`, the transition has order
`n` exactly when the jumps of all derivatives of the free energy of order below `n` vanish and the
jump of the `n`-th derivative does not. -/
theorem order_iff_jumps {g₁ g₂ : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {n : ℕ} (h₁ : ContDiffAt ℝ n g₁ x)
    (h₂ : ContDiffAt ℝ n g₂ x) :
    IsEhrenfestOrder (fun y => g₂ y - g₁ y) x n ↔
      (∀ k < n, iteratedFDeriv ℝ k g₂ x - iteratedFDeriv ℝ k g₁ x = 0) ∧
        iteratedFDeriv ℝ n g₂ x - iteratedFDeriv ℝ n g₁ x ≠ 0 := by
  have hj : ∀ k ≤ n, iteratedFDeriv ℝ k g₂ x - iteratedFDeriv ℝ k g₁ x
      = iteratedFDeriv ℝ k (fun y => g₂ y - g₁ y) x := fun k hk =>
    jump_eq (h₁.of_le (by exact_mod_cast hk)) (h₂.of_le (by exact_mod_cast hk))
  unfold IsEhrenfestOrder VanishesBelow
  rw [hj n le_rfl]
  constructor
  · rintro ⟨hb, hn⟩
    exact ⟨fun k hk => by rw [hj k hk.le]; exact hb k hk, hn⟩
  · rintro ⟨hb, hn⟩
    exact ⟨fun k hk => by rw [← hj k hk.le]; exact hb k hk, hn⟩

theorem iteratedFDeriv_zero_eq_zero_iff (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    iteratedFDeriv ℝ 0 f x = 0 ↔ f x = 0 := by
  rw [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero]

theorem iteratedFDeriv_one_eq_zero_iff (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    iteratedFDeriv ℝ 1 f x = 0 ↔ fderiv ℝ f x = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0) (f := f) (x := x),
    norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ f) (x := x), norm_eq_zero]

theorem iteratedFDeriv_two_eq_zero_iff (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    iteratedFDeriv ℝ 2 f x = 0 ↔ fderiv ℝ (fderiv ℝ f) x = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := f) (x := x),
    ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0) (f := fderiv ℝ f) (x := x),
    norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ f)) (x := x)]
  exact norm_eq_zero (a := fderiv ℝ (fderiv ℝ f) x)

/-- Every continuous linear map on the plane is fixed by its values on `(1, 0)` and `(0, 1)`. -/
theorem clm_apply_pair_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℝ × ℝ →L[ℝ] F)
    (a b : ℝ) : L (a, b) = a • L (1, 0) + b • L (0, 1) := by
  have h : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul]

theorem clm_eq_zero_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℝ × ℝ →L[ℝ] F) :
    L = 0 ↔ L (1, 0) = 0 ∧ L (0, 1) = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2⟩
    exact ContinuousLinearMap.ext fun p => by
      rw [show p = (p.1, p.2) from rfl, clm_apply_pair_smul, h1, h2]; simp

end Order

/-! ### Order one: first-order transitions -/

section FirstOrder

/-- **Order one.** A function `f` (in use `g₂ - g₁`) has Ehrenfest order `1` at `x` exactly when
`f x = 0` (the phases coexist) and `-fderiv ℝ f x (1, 0) ≠ 0` or `fderiv ℝ f x (0, 1) ≠ 0`. For
differentiable `f` these are the entropy jump `-∂_T f` and the volume jump `∂_P f`; `fderiv` is
Mathlib's total derivative. -/
theorem order_one_iff (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    IsEhrenfestOrder f x 1 ↔ f x = 0 ∧ (-fderiv ℝ f x (1, 0) ≠ 0 ∨ fderiv ℝ f x (0, 1) ≠ 0) := by
  unfold IsEhrenfestOrder VanishesBelow
  rw [ne_eq, iteratedFDeriv_one_eq_zero_iff, clm_eq_zero_iff]
  constructor
  · rintro ⟨h0, hne⟩
    refine ⟨(iteratedFDeriv_zero_eq_zero_iff f x).1 (h0 0 Nat.zero_lt_one), ?_⟩
    by_contra hc
    push_neg at hc
    exact hne ⟨neg_eq_zero.1 hc.1, hc.2⟩
  · rintro ⟨h0, hne⟩
    refine ⟨fun k hk => ?_, fun ⟨a, b⟩ => ?_⟩
    · rw [Nat.lt_one_iff.1 hk]; exact (iteratedFDeriv_zero_eq_zero_iff f x).2 h0
    · rcases hne with h | h
      · exact h (by rw [a, neg_zero])
      · exact h b

/-- The identity `min a b = (a + b) / 2 - |a - b| / 2`, used for the equilibrium free energy
`min g₁ g₂`. -/
theorem min_eq_half (a b : ℝ) : min a b = (1 / 2 : ℝ) • (a + b) - (1 / 2 : ℝ) • |a - b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith), smul_eq_mul, smul_eq_mul]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith), smul_eq_mul, smul_eq_mul]; ring

theorem abs_hasFDerivAt_zero {φ : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hφ : HasFDerivAt φ (0 : ℝ × ℝ →L[ℝ] ℝ) x) (h0 : φ x = 0) :
    HasFDerivAt (fun y => |φ y|) (0 : ℝ × ℝ →L[ℝ] ℝ) x := by
  refine HasFDerivAtFilter.of_isLittleO ?_
  have h := HasFDerivAtFilter.isLittleO hφ
  simp only [h0, sub_zero, ContinuousLinearMap.zero_apply, abs_zero] at h ⊢
  exact (Asymptotics.isLittleO_norm_left.2 h).congr_left (fun y => by simp [Real.norm_eq_abs])

/-- If two coexisting phases have the same derivative `D` at `x`, the equilibrium free energy
`min g₁ g₂` is differentiable at `x` with derivative `D`. -/
theorem min_hasFDerivAt_of_eq {g₁ g₂ : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (h₁ : HasFDerivAt g₁ D x) (h₂ : HasFDerivAt g₂ D x) (hco : g₁ x = g₂ x) :
    HasFDerivAt (fun y => min (g₁ y) (g₂ y)) D x := by
  have hφ : HasFDerivAt (fun y => g₁ y - g₂ y) (0 : ℝ × ℝ →L[ℝ] ℝ) x :=
    (h₁.sub h₂).congr_fderiv (sub_self D)
  have habs := abs_hasFDerivAt_zero hφ (by rw [hco, sub_self])
  have hsum := ((h₁.add h₂).const_smul (1 / 2 : ℝ)).sub (habs.const_smul (1 / 2 : ℝ))
  have e : (fun y => min (g₁ y) (g₂ y))
      = fun y => (1 / 2 : ℝ) • (g₁ y + g₂ y) - (1 / 2 : ℝ) • |g₁ y - g₂ y| := by
    funext y; exact min_eq_half _ _
  rw [e]
  refine hsum.congr_fderiv ?_
  ext <;> simp <;> ring

/-- If the equilibrium free energy `min g₁ g₂` is differentiable at a coexistence point, both
phases have its derivative there. -/
theorem deriv_eq_of_min {g₁ g₂ : ℝ × ℝ → ℝ} {D₁ D₂ D : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (h₁ : HasFDerivAt g₁ D₁ x) (h₂ : HasFDerivAt g₂ D₂ x) (hco : g₁ x = g₂ x)
    (hm : HasFDerivAt (fun y => min (g₁ y) (g₂ y)) D x) : D₁ = D ∧ D₂ = D := by
  have m₁ : IsLocalMin (fun y => g₁ y - min (g₁ y) (g₂ y)) x := by
    refine Filter.Eventually.of_forall fun y => ?_
    simp only [hco, min_self, sub_self]
    exact sub_nonneg.2 (min_le_left _ _)
  have m₂ : IsLocalMin (fun y => g₂ y - min (g₁ y) (g₂ y)) x := by
    refine Filter.Eventually.of_forall fun y => ?_
    simp only [hco, min_self, sub_self]
    exact sub_nonneg.2 (min_le_right _ _)
  exact ⟨sub_eq_zero.1 (m₁.hasFDerivAt_eq_zero (h₁.sub hm)),
    sub_eq_zero.1 (m₂.hasFDerivAt_eq_zero (h₂.sub hm))⟩

/-- **First order means a discontinuous first derivative.** For phases differentiable at a
coexistence point `x`: `g₂ - g₁` has Ehrenfest order `1` at `x` exactly when the equilibrium free
energy `min g₁ g₂` is not differentiable at `x`. -/
theorem order_one_iff_not_differentiable {g₁ g₂ : ℝ × ℝ → ℝ} {D₁ D₂ : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (h₁ : HasFDerivAt g₁ D₁ x) (h₂ : HasFDerivAt g₂ D₂ x) (hco : g₁ x = g₂ x) :
    IsEhrenfestOrder (fun y => g₂ y - g₁ y) x 1 ↔
      ¬ DifferentiableAt ℝ (fun y => min (g₁ y) (g₂ y)) x := by
  have hf : fderiv ℝ (fun y => g₂ y - g₁ y) x = D₂ - D₁ := (h₂.sub h₁).fderiv
  rw [order_one_iff]
  simp only [hf, hco, sub_self, true_and, ContinuousLinearMap.sub_apply]
  constructor
  · intro hne hd
    obtain ⟨e₁, e₂⟩ := deriv_eq_of_min h₁ h₂ hco hd.hasFDerivAt
    rw [e₁, e₂] at hne
    simp at hne
  · intro hnd
    by_contra hc
    push_neg at hc
    apply hnd
    have hD : D₂ = D₁ := by
      rw [← sub_eq_zero]
      refine (clm_eq_zero_iff _).2 ⟨?_, ?_⟩
      · rw [ContinuousLinearMap.sub_apply]; linarith [hc.1]
      · rw [ContinuousLinearMap.sub_apply]; exact hc.2
    rw [hD] at h₂
    exact (min_hasFDerivAt_of_eq h₁ h₂ hco).differentiableAt

/-- **First order: latent heat and the Clausius-Clapeyron slope.** At a point `t₀ ≠ 0` of a
coexistence curve `t ↦ (t, P t)` (coexistence for all `t` near `t₀`, phases differentiable at
`(t₀, P t₀)`, `P` differentiable at `t₀`) with nonzero entropy jump `Δs` (so of order one), the latent
heat `t₀ Δs` is nonzero and `Δv P' = Δs`. -/
theorem first_order_latent_heat_and_slope {g₁ g₂ : ℝ × ℝ → ℝ} {D₁ D₂ : ℝ × ℝ →L[ℝ] ℝ}
    {P : ℝ → ℝ} {P' t₀ : ℝ} (h₁ : HasFDerivAt g₁ D₁ (t₀, P t₀)) (h₂ : HasFDerivAt g₂ D₂ (t₀, P t₀))
    (hP : HasDerivAt P P' t₀) (hco : ∀ᶠ t in 𝓝 t₀, g₁ (t, P t) = g₂ (t, P t)) (ht : t₀ ≠ 0)
    (hs : W23T0060.entropyOf D₂ - W23T0060.entropyOf D₁ ≠ 0) :
    t₀ * (W23T0060.entropyOf D₂ - W23T0060.entropyOf D₁) ≠ 0 ∧
      (W23T0060.volumeOf D₂ - W23T0060.volumeOf D₁) * P'
        = W23T0060.entropyOf D₂ - W23T0060.entropyOf D₁ :=
  ⟨mul_ne_zero ht hs, (W23T0060.clausius_clapeyron h₁ h₂ hP hco).1⟩

end FirstOrder

/-! ### Order two: Ehrenfest transitions and the Ehrenfest equations

Second partial derivatives: `∂TT g x = D²g x (1, 0) (1, 0)`, `∂TP g x = D²g x (1, 0) (0, 1)`
(the `T`-derivative of `∂_P g`), `∂PP g x = D²g x (0, 1) (0, 1)`, with `D²g = fderiv ℝ (fderiv ℝ g)`.
The responses of a phase with volume `v = ∂_P g`: heat capacity `C_P = -T ∂TT g`, expansivity
`α = ∂TP g / v`, compressibility `κ_T = -∂PP g / v`. -/

section SecondOrder

/-- `∂TT g x`. -/
def dTT (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ (fderiv ℝ g) x (1, 0) (1, 0)
/-- `∂TP g x`, the `T`-derivative of `∂_P g`. -/
def dTP (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ (fderiv ℝ g) x (1, 0) (0, 1)
/-- `∂PP g x`. -/
def dPP (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ (fderiv ℝ g) x (0, 1) (0, 1)

/-- The entropy per body of a phase at `y`: `-∂_T g y`. -/
def sOf (g : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ := -fderiv ℝ g y (1, 0)
/-- The volume per body of a phase at `y`: `∂_P g y`. -/
def vOf (g : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ := fderiv ℝ g y (0, 1)

/-- The heat capacity at constant pressure `C_P = -T ∂TT g` at `x = (T, P)`. -/
def heatCap (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := -x.1 * dTT g x
/-- The expansivity `α = ∂TP g / v` at `x`. -/
def expansivity (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := dTP g x / vOf g x
/-- The isothermal compressibility `κ_T = -∂PP g / v` at `x`. -/
def compressibility (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := -dPP g x / vOf g x

/-- **Order two.** If the second derivative of `f` at `x` is symmetric, `f` has Ehrenfest order `2`
at `x` exactly when `f x = 0`, both first partials vanish, and one of `∂TT f`, `∂TP f`, `∂PP f`
is nonzero. -/
theorem order_two_iff {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hsymm : IsSymmSndFDerivAt ℝ f x) :
    IsEhrenfestOrder f x 2 ↔
      f x = 0 ∧ fderiv ℝ f x (1, 0) = 0 ∧ fderiv ℝ f x (0, 1) = 0 ∧
        (dTT f x ≠ 0 ∨ dTP f x ≠ 0 ∨ dPP f x ≠ 0) := by
  unfold IsEhrenfestOrder VanishesBelow
  rw [ne_eq, iteratedFDeriv_two_eq_zero_iff, clm_eq_zero_iff, clm_eq_zero_iff, clm_eq_zero_iff]
  have hk : (∀ k < 2, iteratedFDeriv ℝ k f x = 0) ↔
      f x = 0 ∧ fderiv ℝ f x (1, 0) = 0 ∧ fderiv ℝ f x (0, 1) = 0 := by
    constructor
    · intro h
      have h0 := (iteratedFDeriv_zero_eq_zero_iff f x).1 (h 0 (by norm_num))
      have h1 := (clm_eq_zero_iff _).1 ((iteratedFDeriv_one_eq_zero_iff f x).1 (h 1 (by norm_num)))
      exact ⟨h0, h1.1, h1.2⟩
    · rintro ⟨h0, h1, h2⟩ k hk
      interval_cases k
      · exact (iteratedFDeriv_zero_eq_zero_iff f x).2 h0
      · exact (iteratedFDeriv_one_eq_zero_iff f x).2 ((clm_eq_zero_iff _).2 ⟨h1, h2⟩)
  rw [hk]
  have hs := hsymm (0, 1) (1, 0)
  unfold dTT dTP dPP
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, hne⟩
    refine ⟨h0, h1, h2, ?_⟩
    by_contra hc
    push_neg at hc
    exact hne ⟨⟨hc.1, hc.2.1⟩, ⟨by rw [hs]; exact hc.2.1, hc.2.2⟩⟩
  · rintro ⟨h0, h1, h2, hne⟩
    refine ⟨⟨h0, h1, h2⟩, fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ?_⟩
    rcases hne with h | h | h
    · exact h a
    · exact h b
    · exact h d

/-- The second-order condition in the response jumps: for `T ≠ 0` and `v ≠ 0` and any reals
`a, b, c` (in use `∂TT f`, `∂TP f`, `∂PP f`), one of `a, b, c` is nonzero exactly when one of
`-T a`, `b / v`, `-c / v` is. -/
theorem second_partials_ne_zero_iff_responses {a b c T v : ℝ} (hT : T ≠ 0) (hv : v ≠ 0) :
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ↔ (-T * a ≠ 0 ∨ b / v ≠ 0 ∨ -c / v ≠ 0) := by
  have e1 : -T * a ≠ 0 ↔ a ≠ 0 := by
    rw [neg_mul, neg_ne_zero]; exact ⟨fun h ha => h (by rw [ha, mul_zero]), fun h => mul_ne_zero hT h⟩
  have e2 : b / v ≠ 0 ↔ b ≠ 0 := by rw [div_ne_zero_iff]; tauto
  have e3 : -c / v ≠ 0 ↔ c ≠ 0 := by rw [div_ne_zero_iff, neg_ne_zero]; tauto
  rw [e1, e2, e3]

/-- The derivative of `t ↦ ∂_w g (t, P t)` at `t₀`, for `fderiv ℝ g` differentiable at
`(t₀, P t₀)`: `D²g (1, 0) w + P' D²g (0, 1) w`. -/
theorem hasDerivAt_partial_along {g : ℝ × ℝ → ℝ} {P : ℝ → ℝ} {P' t₀ : ℝ} (w : ℝ × ℝ)
    (hg : DifferentiableAt ℝ (fderiv ℝ g) (t₀, P t₀)) (hP : HasDerivAt P P' t₀) :
    HasDerivAt (fun t => fderiv ℝ g (t, P t) w)
      (fderiv ℝ (fderiv ℝ g) (t₀, P t₀) (1, 0) w + P' * fderiv ℝ (fderiv ℝ g) (t₀, P t₀) (0, 1) w)
      t₀ := by
  have hc := hg.hasFDerivAt.clm_apply (hasFDerivAt_const w (t₀, P t₀))
  have hγ : HasDerivAt (fun t => (t, P t)) ((1 : ℝ), P') t₀ := (hasDerivAt_id t₀).prodMk hP
  have := hc.comp_hasDerivAt t₀ hγ
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at this
  rw [clm_apply_pair_smul (fderiv ℝ (fderiv ℝ g) (t₀, P t₀)) 1 P', one_smul] at this
  simpa using this

/-- **The Ehrenfest equations.** Let `g₁, g₂` be of class `C²` at `x₀ = (t₀, P t₀)`, `P`
differentiable at `t₀` with derivative `P'`, and let the line `t ↦ (t, P t)` be a line of
second-order points near `t₀`: equal entropies `sOf g₁ = sOf g₂` and equal volumes
`vOf g₁ = vOf g₂` along it. Write `v` for the common volume at `x₀`, and the jumps
`ΔC_P = C_P₂ - C_P₁`, `Δα = α₂ - α₁`, `Δκ = κ₂ - κ₁` at `x₀`. Then `vOf g₂ x₀ = v`, and if `v ≠ 0`:
`ΔC_P = t₀ v Δα P'` and `Δα = Δκ P'`, so `ΔC_P Δκ = t₀ v (Δα)²` (the Prigogine-Defay ratio is `1`);
and `P' = ΔC_P / (t₀ v Δα)` when `t₀ ≠ 0, v ≠ 0, Δα ≠ 0`, `P' = Δα / Δκ` when `v ≠ 0, Δκ ≠ 0`. -/
theorem ehrenfest_equations {g₁ g₂ : ℝ × ℝ → ℝ} {P : ℝ → ℝ} {P' t₀ : ℝ}
    (h₁ : ContDiffAt ℝ 2 g₁ (t₀, P t₀)) (h₂ : ContDiffAt ℝ 2 g₂ (t₀, P t₀)) (hP : HasDerivAt P P' t₀)
    (hline : ∀ᶠ t in 𝓝 t₀, sOf g₁ (t, P t) = sOf g₂ (t, P t) ∧ vOf g₁ (t, P t) = vOf g₂ (t, P t)) :
    let x₀ := (t₀, P t₀)
    let v := vOf g₁ x₀
    let ΔC := heatCap g₂ x₀ - heatCap g₁ x₀
    let Δα := expansivity g₂ x₀ - expansivity g₁ x₀
    let Δκ := compressibility g₂ x₀ - compressibility g₁ x₀
    vOf g₂ x₀ = v ∧ (v ≠ 0 → ΔC = t₀ * v * Δα * P' ∧ Δα = Δκ * P' ∧ ΔC * Δκ = t₀ * v * Δα ^ 2) ∧
      (t₀ ≠ 0 → v ≠ 0 → Δα ≠ 0 → P' = ΔC / (t₀ * v * Δα)) ∧
      (v ≠ 0 → Δκ ≠ 0 → P' = Δα / Δκ) := by
  intro x₀ v ΔC Δα Δκ
  have hd₁ : DifferentiableAt ℝ (fderiv ℝ g₁) x₀ :=
    (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd₂ : DifferentiableAt ℝ (fderiv ℝ g₂) x₀ :=
    (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs₁ := (h₁.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) (0, 1) (1, 0)
  have hs₂ := (h₂.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) (0, 1) (1, 0)
  have hv0 : vOf g₂ x₀ = v := hline.self_of_nhds.2.symm
  -- differentiate the entropy and volume conditions along the line
  have dS := (hasDerivAt_partial_along (1, 0) hd₂ hP).sub (hasDerivAt_partial_along (1, 0) hd₁ hP)
  have dV := (hasDerivAt_partial_along (0, 1) hd₂ hP).sub (hasDerivAt_partial_along (0, 1) hd₁ hP)
  have zS : HasDerivAt (fun t => fderiv ℝ g₂ (t, P t) (1, 0) - fderiv ℝ g₁ (t, P t) (1, 0)) 0 t₀ := by
    apply (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hline] with t ht
    have := ht.1; unfold sOf at this; linarith
  have zV : HasDerivAt (fun t => fderiv ℝ g₂ (t, P t) (0, 1) - fderiv ℝ g₁ (t, P t) (0, 1)) 0 t₀ := by
    apply (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hline] with t ht
    have := ht.2; unfold vOf at this; linarith
  have eS := dS.unique zS
  have eV := dV.unique zV
  rw [hs₁, hs₂] at eS
  -- eS : ∂TT g₂ + P' ∂TP g₂ - (∂TT g₁ + P' ∂TP g₁) = 0 ; eV : ∂TP g₂ + P' ∂PP g₂ - (...) = 0
  have hΔC : ΔC = -t₀ * (dTT g₂ x₀ - dTT g₁ x₀) := by
    show heatCap g₂ x₀ - heatCap g₁ x₀ = _
    unfold heatCap; ring
  have hΔα : Δα = (dTP g₂ x₀ - dTP g₁ x₀) / v := by
    show expansivity g₂ x₀ - expansivity g₁ x₀ = _
    unfold expansivity; rw [hv0]; ring
  have hΔκ : Δκ = -(dPP g₂ x₀ - dPP g₁ x₀) / v := by
    show compressibility g₂ x₀ - compressibility g₁ x₀ = _
    unfold compressibility; rw [hv0]; ring
  have e1 : dTT g₂ x₀ - dTT g₁ x₀ = -P' * (dTP g₂ x₀ - dTP g₁ x₀) := by
    unfold dTT dTP; linarith
  have e2 : dTP g₂ x₀ - dTP g₁ x₀ = -P' * (dPP g₂ x₀ - dPP g₁ x₀) := by
    unfold dTP dPP; linarith
  have main : v ≠ 0 → ΔC = t₀ * v * Δα * P' ∧ Δα = Δκ * P' := by
    intro hv
    refine ⟨?_, ?_⟩
    · rw [hΔC, hΔα, e1]; field_simp
    · rw [hΔα, hΔκ, e2]; field_simp
  refine ⟨hv0, fun hv => ⟨(main hv).1, (main hv).2, ?_⟩, fun ht hv hα => ?_, fun hv hκ => ?_⟩
  · obtain ⟨m1, m2⟩ := main hv
    rw [m1]
    calc t₀ * v * Δα * P' * Δκ = t₀ * v * Δα * (Δκ * P') := by ring
      _ = t₀ * v * Δα ^ 2 := by rw [← m2]; ring
  · rw [eq_div_iff (mul_ne_zero (mul_ne_zero ht hv) hα), (main hv).1]; ring
  · rw [eq_div_iff hκ, (main hv).2]; ring

/-- **No latent heat at order two or more.** If two coexisting phases differentiable at `x` have no
order-one jump (`D₁ = D₂`: equal entropies and volumes), the equilibrium free energy is
differentiable at `x`, so its entropy and volume are continuous there and the latent heat
`T (s₂ - s₁)` is `0`. -/
theorem no_latent_heat_of_equal_derivs {g₁ g₂ : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (h₁ : HasFDerivAt g₁ D x) (h₂ : HasFDerivAt g₂ D x) (hco : g₁ x = g₂ x) :
    HasFDerivAt (fun y => min (g₁ y) (g₂ y)) D x ∧ x.1 * (-D (1, 0) - -D (1, 0)) = 0 :=
  ⟨min_hasFDerivAt_of_eq h₁ h₂ hco, by ring⟩

end SecondOrder

/-! ### Every order: the hierarchy along curves, and a witness for each order -/

section Hierarchy

/-- **Vanishing along every smooth curve.** If every derivative of `f` of order below `n` vanishes at
`γ t₀`, with `f` and `γ` of class `C^n`, then `t ↦ f (γ t)` has every derivative of order below `n`
equal to zero at `t₀` (Faà di Bruno's formula). In particular the value and the first `n - 1`
derivatives of the Gibbs difference along any `C^n` path through an order-`n` point vanish. -/
theorem vanishes_along_curve {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {t₀ : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f (γ t₀)) (hγ : ContDiffAt ℝ n γ t₀) (hv : VanishesBelow f (γ t₀) n) :
    ∀ k < n, iteratedDeriv k (f ∘ γ) t₀ = 0 := by
  intro k hk
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_comp hf hγ (by exact_mod_cast hk.le)]
  have hz : ∀ c : OrderedFinpartition k,
      (ftaylorSeries ℝ f (γ t₀)).compAlongOrderedFinpartition (ftaylorSeries ℝ γ t₀) c = 0 := by
    intro c
    have h0 : ftaylorSeries ℝ f (γ t₀) c.length = 0 := hv c.length (lt_of_le_of_lt c.length_le hk)
    ext
    simp [FormalMultilinearSeries.compAlongOrderedFinpartition, h0]
  simp [FormalMultilinearSeries.taylorComp, hz]

/-- The witness Gibbs difference of order `n`: `(P - a T) ^ n`, vanishing on the line `P = a T`. -/
def witness (a : ℝ) (n : ℕ) (x : ℝ × ℝ) : ℝ := (x.2 - a * x.1) ^ n

/-- **A transition of every order.** For every `a`, `T₀` and `n`, the Gibbs difference
`(P - a T) ^ n` has Ehrenfest order exactly `n` at the point `(T₀, a T₀)` of its coexistence line
`P = a T`; for `n ≥ 1` it vanishes along that whole line. -/
theorem witness_order (a T₀ : ℝ) (n : ℕ) :
    IsEhrenfestOrder (witness a n) (T₀, a * T₀) n ∧ (1 ≤ n → ∀ t : ℝ, witness a n (t, a * t) = 0) := by
  set ℓ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ
  have e : witness a n = (fun z : ℝ => z ^ n) ∘ ℓ := by
    funext x; simp [ℓ, witness]
  have hpow : ContDiff ℝ ⊤ (fun z : ℝ => z ^ n) := contDiff_id.pow n
  have hℓ : ℓ (T₀, a * T₀) = 0 := by simp [ℓ]
  have hcomp : ∀ k, iteratedFDeriv ℝ k (witness a n) (T₀, a * T₀)
      = (iteratedFDeriv ℝ k (fun z : ℝ => z ^ n) 0).compContinuousLinearMap (fun _ => ℓ) := by
    intro k
    rw [e, ℓ.iteratedFDeriv_comp_right hpow _ le_top, hℓ]
  refine ⟨⟨fun k hk => ?_, ?_⟩, fun hn t => ?_⟩
  · rw [hcomp]
    ext m
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.zero_apply]
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_eq_iterate, iter_deriv_pow,
      zero_pow (Nat.sub_ne_zero_of_lt hk)]
    simp
  · rw [hcomp]
    intro h
    have h1 := congrArg (fun M => M (fun _ => ((0 : ℝ), (1 : ℝ)))) h
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.zero_apply] at h1
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_eq_iterate, iter_deriv_pow,
      Nat.sub_self, pow_zero, mul_one] at h1
    have hℓ1 : ℓ ((0 : ℝ), (1 : ℝ)) = 1 := by simp [ℓ]
    simp only [hℓ1, Finset.prod_const_one, one_smul] at h1
    rw [Finset.prod_eq_zero_iff] at h1
    obtain ⟨i, hi, h0⟩ := h1
    have : (i : ℝ) < n := by exact_mod_cast Finset.mem_range.1 hi
    linarith
  · simp only [witness, sub_self]
    exact zero_pow (by omega)

end Hierarchy

/-- **T-0063 flagship: the classification of phase transitions by the first discontinuous
derivative of the free energy (Ehrenfest).**

1. (Classification) For phases of class `C^n` at a coexistence point `x`, the transition has
   Ehrenfest order `n` (the least order of a nonzero derivative of `g₂ - g₁`) exactly when the jumps
   `D^k g₂ x - D^k g₁ x` vanish for `k < n` and the `n`-th does not; the order is unique.
2. (First order) Order `1` holds exactly when `g₂ - g₁` vanishes at `x` and the entropy or volume
   jump is nonzero; for differentiable phases, exactly when the equilibrium free energy `min g₁ g₂`
   is not differentiable at `x`; along a coexistence curve with `t₀ ≠ 0`, `Δs ≠ 0`: latent heat
   `t₀ Δs ≠ 0` and `Δv P' = Δs`.
3. (Second order) With a symmetric second derivative, order `2` holds exactly when `g₂ - g₁`, its
   entropy jump and its volume jump vanish and one second partial is nonzero; then the free energy is
   differentiable (no latent heat); along a line of second-order points, with `C²` phases and common
   volume `v ≠ 0`, the Ehrenfest equations `ΔC_P = T v Δα P'`, `Δα = Δκ_T P'` and the
   Prigogine-Defay equality `ΔC_P Δκ_T = T v (Δα)²` hold.
4. (Every order) All derivatives below order `n` along any `C^n` curve through an order-`n` point
   vanish; `(P - a T) ^ n` has order exactly `n` on its coexistence line `P = a T`. -/
theorem T0063_ehrenfest_classification_transitions_complete :
    (∀ {g₁ g₂ : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {n : ℕ}, ContDiffAt ℝ n g₁ x → ContDiffAt ℝ n g₂ x →
        (IsEhrenfestOrder (fun y => g₂ y - g₁ y) x n ↔
          (∀ k < n, iteratedFDeriv ℝ k g₂ x - iteratedFDeriv ℝ k g₁ x = 0) ∧
            iteratedFDeriv ℝ n g₂ x - iteratedFDeriv ℝ n g₁ x ≠ 0)) ∧
      (∀ {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {n m : ℕ}, IsEhrenfestOrder f x n → IsEhrenfestOrder f x m →
        n = m) ∧
      (∀ (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ),
        IsEhrenfestOrder f x 1 ↔ f x = 0 ∧ (-fderiv ℝ f x (1, 0) ≠ 0 ∨ fderiv ℝ f x (0, 1) ≠ 0)) ∧
      (∀ {g₁ g₂ : ℝ × ℝ → ℝ} {D₁ D₂ : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ},
        HasFDerivAt g₁ D₁ x → HasFDerivAt g₂ D₂ x → g₁ x = g₂ x →
        (IsEhrenfestOrder (fun y => g₂ y - g₁ y) x 1 ↔
          ¬ DifferentiableAt ℝ (fun y => min (g₁ y) (g₂ y)) x)) ∧
      (∀ {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}, IsSymmSndFDerivAt ℝ f x →
        (IsEhrenfestOrder f x 2 ↔ f x = 0 ∧ fderiv ℝ f x (1, 0) = 0 ∧ fderiv ℝ f x (0, 1) = 0 ∧
          (dTT f x ≠ 0 ∨ dTP f x ≠ 0 ∨ dPP f x ≠ 0))) ∧
      (∀ {g₁ g₂ : ℝ × ℝ → ℝ} {D₁ D₂ : ℝ × ℝ →L[ℝ] ℝ} {P : ℝ → ℝ} {P' t₀ : ℝ},
        HasFDerivAt g₁ D₁ (t₀, P t₀) → HasFDerivAt g₂ D₂ (t₀, P t₀) → HasDerivAt P P' t₀ →
        (∀ᶠ t in 𝓝 t₀, g₁ (t, P t) = g₂ (t, P t)) → t₀ ≠ 0 →
        W23T0060.entropyOf D₂ - W23T0060.entropyOf D₁ ≠ 0 →
        t₀ * (W23T0060.entropyOf D₂ - W23T0060.entropyOf D₁) ≠ 0 ∧
          (W23T0060.volumeOf D₂ - W23T0060.volumeOf D₁) * P'
            = W23T0060.entropyOf D₂ - W23T0060.entropyOf D₁) ∧
      (∀ {g₁ g₂ : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ},
        HasFDerivAt g₁ D x → HasFDerivAt g₂ D x → g₁ x = g₂ x →
        HasFDerivAt (fun y => min (g₁ y) (g₂ y)) D x) ∧
      (∀ {g₁ g₂ : ℝ × ℝ → ℝ} {P : ℝ → ℝ} {P' t₀ : ℝ},
        ContDiffAt ℝ 2 g₁ (t₀, P t₀) → ContDiffAt ℝ 2 g₂ (t₀, P t₀) → HasDerivAt P P' t₀ →
        (∀ᶠ t in 𝓝 t₀, sOf g₁ (t, P t) = sOf g₂ (t, P t) ∧ vOf g₁ (t, P t) = vOf g₂ (t, P t)) →
        vOf g₁ (t₀, P t₀) ≠ 0 →
        heatCap g₂ (t₀, P t₀) - heatCap g₁ (t₀, P t₀)
            = t₀ * vOf g₁ (t₀, P t₀) * (expansivity g₂ (t₀, P t₀) - expansivity g₁ (t₀, P t₀)) * P' ∧
          expansivity g₂ (t₀, P t₀) - expansivity g₁ (t₀, P t₀)
            = (compressibility g₂ (t₀, P t₀) - compressibility g₁ (t₀, P t₀)) * P' ∧
          (heatCap g₂ (t₀, P t₀) - heatCap g₁ (t₀, P t₀))
              * (compressibility g₂ (t₀, P t₀) - compressibility g₁ (t₀, P t₀))
            = t₀ * vOf g₁ (t₀, P t₀)
              * (expansivity g₂ (t₀, P t₀) - expansivity g₁ (t₀, P t₀)) ^ 2) ∧
      (∀ {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {t₀ : ℝ} {n : ℕ}, ContDiffAt ℝ n f (γ t₀) →
        ContDiffAt ℝ n γ t₀ → VanishesBelow f (γ t₀) n → ∀ k < n, iteratedDeriv k (f ∘ γ) t₀ = 0) ∧
      (∀ (a T₀ : ℝ) (n : ℕ), IsEhrenfestOrder (witness a n) (T₀, a * T₀) n) := by
  refine ⟨fun h₁ h₂ => order_iff_jumps h₁ h₂, fun h₁ h₂ => h₁.unique h₂, order_one_iff,
    fun h₁ h₂ hco => order_one_iff_not_differentiable h₁ h₂ hco, fun hs => order_two_iff hs,
    fun h₁ h₂ hP hco ht hs => first_order_latent_heat_and_slope h₁ h₂ hP hco ht hs,
    fun h₁ h₂ hco => min_hasFDerivAt_of_eq h₁ h₂ hco, fun h₁ h₂ hP hline hv => ?_,
    fun hf hγ hv => vanishes_along_curve hf hγ hv, fun a T₀ n => (witness_order a T₀ n).1⟩
  exact (ehrenfest_equations h₁ h₂ hP hline).2.1 hv

end W23T0063

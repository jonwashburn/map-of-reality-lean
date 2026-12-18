import Mathlib

/-!
# W52_M0075: the Schottky anomaly in heat capacity

Catalog statement, verbatim:

  "Derive the Schottky peak in heat capacity from a two-level spectrum of magnetic ions or
  defects in a crystal."

Everything below is mathematics about one object: a finite set of microstates with an energy
function. For one ion (or defect) the microstates are `g0` states of energy `E0` and `g1` states of
energy `E0 + Δ` (`levelEnergy`); for a crystal holding `N` such ions they are the assignments of a
state to each ion, with the energies added (`crystalEnergy`). No dynamics, no posting rule, no bath,
no limit of many cells and no order of limits is used anywhere.

## Setting (definitions)

* `IsState p`: a probability on the microstates. `meanEnergy E p` is its mean energy,
  `energySpread E p` the mean square deviation of the energy, `entropy p = -Σ p log p` (units of
  the Boltzmann constant).
* `IsEquilibrium E p`: the criterion of Gibbs, largest entropy among all states of the same mean
  energy.
* `eqEntropy E u`: the thermodynamic entropy `S(u)`, the supremum of the entropy over all states of
  mean energy `u`.
* `HasTemperature E u T`: the thermodynamic definition of absolute temperature, `1 / T = dS / dU`
  at the energy `u`: `T ≠ 0`, every energy near `u` is the mean energy of some state (so that the
  derivative is taken inside the range where `S` has a meaning), and
  `HasDerivAt (eqEntropy E) T⁻¹ u`.
* `HasHeatCapacity E T c`: the thermodynamic definition of heat capacity, `c = dU / dT`: there is
  a curve `U` of energies with `HasTemperature E (U T') T'` for all `T'` near `T`, and its
  derivative at `T` is `c`.

The exponential weights `gibbs E β` appear only as a tool of proof. They are not used in the
definitions of state, equilibrium, entropy, temperature or heat capacity. That the equilibrium
shares of the two levels stand in the ratio `exp (-Δ / T)`, and that `T` in that ratio is the
temperature `(dS / dU)⁻¹`, are theorems here, not premises.

## Main results

Write `x(T) = share g0 g1 Δ T = g1 e^{-Δ/T} / (g0 + g1 e^{-Δ/T})` and
`schottky g0 g1 Δ T = Δ² x(T) (1 - x(T)) / T²`.

1. `M0075_ion` (one ion, `g0, g1 ≥ 1`, any real `E0`, any real `Δ > 0`):
   * for `0 < x < 1` the equilibrium state of mean energy `E0 + Δ x` exists, is unique, and puts
     `(1 - x) / g0` on each lower state and `x / g1` on each upper state;
   * for every `T ≠ 0` and every energy `u`: the ion has temperature `T` at `u` exactly when
     `u = E0 + Δ x(T)`;
   * at that energy each upper state carries `exp (-Δ / T)` times the share of each lower state
     (the Boltzmann ratio, derived);
   * for every `T ≠ 0` and every `c`: the heat capacity at `T` is `c` exactly when
     `c = Δ² x(T) (1 - x(T)) / T²`;
   * that number is the energy spread of the equilibrium state over `T²`.
   Also `ion_eqEntropy`: the thermodynamic entropy at the mean energy `E0 + Δ x` is
   `-x log x - (1 - x) log (1 - x) + x log g1 + (1 - x) log g0`; `entropy_equal_weights`: equal
   weights on `W` microstates have entropy `log W`.
2. `M0075_crystal` (`N ≥ 1` ions with added energies): the same with total energy
   `N (E0 + Δ x(T))` and heat capacity `N Δ² x(T) (1 - x(T)) / T²`, and the joint equilibrium state
   at temperature `T` is the product of the single-ion equilibrium states. Independence of the ions
   is a conclusion (it is what largest entropy at fixed total energy gives), not a premise.
   `crystal_eqEntropy`: the entropy of the crystal is `N` times the entropy of one ion.
3. `M0075_peak`: for `T > 0` the function `schottky` has exactly one maximum `Ts`; it lies in
   `(0, Δ / 2)`; the function rises strictly on `(0, Ts]` and falls strictly on `[Ts, ∞)`;
   `x(Ts) = 1 / 2 - Ts / Δ`; for `g1 > g0`, `Ts < Δ / log (g1 / g0)`; and the function tends to
   zero as `T → 0+` and as `T → ∞`.
4. `M0075` joins 2 and 3: the heat capacity of the crystal, as defined above, is a function of
   temperature with exactly one peak.

## The earlier conditional note, clause by clause

* "mean energy `D x` with `x = g e^{-D/T} / (1 + g e^{-D/T})`": `ion_hasTemperature_iff`,
  `crystal_hasTemperature_iff` (here with any two degeneracies, any real gap and any zero of
  energy; the earlier note is the case `g0 = 1`, `E0 = 0`, whole gap).
* "whose temperature slope, the heat capacity, is the energy spread over `T²`,
  `D² x (1 - x) / T²`": `ion_hasHeatCapacity_iff`, `crystal_hasHeatCapacity_iff`,
  `schottky_eq_energySpread`.
* "exactly one maximum `Ts` in `(0, D / 2)`, strictly rising before and falling after,
  `x(Ts) = 1 / 2 - Ts / D`, and for `g > 1`, `Ts` below `D / ln g`": `schottky_peak`.
* "energy averaged over the states' own settled shares, counted among the states only": the states
  here are the states of the ions alone; the shares are the unique largest-entropy shares
  (`isEquilibrium_levelEnergy_iff`, `boltzmann_ratio`).
* Granted "each posting is drawn independently, no account favoured" and "a refused posting counts
  as a hold": no dynamics is used; equilibrium is the largest entropy at fixed energy.
* Granted "a ground state of cost 0 and `g` upper states `D` whole units above it laid on the
  record's cells, temperature in the record's unit": replaced by the catalog's own antecedent, a
  two-level spectrum: `g0` states at any real energy `E0` and `g1` states at `E0 + Δ`, any real
  `Δ > 0`. Nothing is laid on cells.

## Scope

States are probabilities on the microstates of the ions (populations of the two levels); density
operators with terms off the diagonal in the energy basis are not treated. The ions do not
interact: the energy of a crystal microstate is the sum of the ions' energies. The rest of the
crystal (its vibrations) is not modelled; what is derived is the heat capacity of the two-level
ions, which is what is called the Schottky anomaly. That a real crystal reaches the state of
largest entropy is not derived (no dynamics is used); it is the meaning of equilibrium taken here.
Temperatures are in energy units (Boltzmann constant one).
-/

open Filter Set
open scoped Topology

namespace W52_M0075

noncomputable section

/-! ## 1. Definitions: states, entropy, equilibrium, temperature, heat capacity -/

/-- A state of a system with finitely many microstates: a probability on them. -/
def IsState {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1

/-- Mean energy of a state. -/
def meanEnergy {Ω : Type*} [Fintype Ω] (E p : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * E ω

/-- Energy spread of a state: the mean square deviation of the energy from its mean. -/
def energySpread {Ω : Type*} [Fintype Ω] (E p : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * (E ω - meanEnergy E p) ^ 2

/-- Entropy `-Σ p log p` of a state (units of the Boltzmann constant). -/
def entropy {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : ℝ :=
  ∑ ω, Real.negMulLog (p ω)

/-- Equilibrium in the sense of Gibbs: a state whose entropy is largest among all states of the
same mean energy. -/
def IsEquilibrium {Ω : Type*} [Fintype Ω] (E p : Ω → ℝ) : Prop :=
  IsState p ∧ ∀ q : Ω → ℝ, IsState q → meanEnergy E q = meanEnergy E p → entropy q ≤ entropy p

/-- The energy `u` is the mean energy of some state. -/
def Attainable {Ω : Type*} [Fintype Ω] (E : Ω → ℝ) (u : ℝ) : Prop :=
  ∃ p : Ω → ℝ, IsState p ∧ meanEnergy E p = u

/-- The thermodynamic entropy `S(u)`: the supremum of the entropy over all states of mean
energy `u`. -/
def eqEntropy {Ω : Type*} [Fintype Ω] (E : Ω → ℝ) (u : ℝ) : ℝ :=
  sSup {s : ℝ | ∃ p : Ω → ℝ, IsState p ∧ meanEnergy E p = u ∧ entropy p = s}

/-- Absolute temperature `T` at the energy `u`: `1 / T = dS / dU` there, the derivative taken at
an energy all of whose neighbours are mean energies of states. -/
def HasTemperature {Ω : Type*} [Fintype Ω] (E : Ω → ℝ) (u T : ℝ) : Prop :=
  T ≠ 0 ∧ (∀ᶠ u' in 𝓝 u, Attainable E u') ∧ HasDerivAt (eqEntropy E) T⁻¹ u

/-- Heat capacity `c` at the temperature `T`: `c = dU / dT` along a curve of energies `U T'` at
which the system has the temperature `T'`. -/
def HasHeatCapacity {Ω : Type*} [Fintype Ω] (E : Ω → ℝ) (T c : ℝ) : Prop :=
  ∃ U : ℝ → ℝ, (∀ᶠ T' in 𝓝 T, HasTemperature E (U T') T') ∧ HasDerivAt U c T

/-- For equal weights on `W` microstates the entropy is `log W`, the counting entropy of
Boltzmann. -/
theorem entropy_equal_weights {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : ∀ ω, p ω = ((Fintype.card Ω : ℝ))⁻¹) : entropy p = Real.log (Fintype.card Ω) := by
  have hW : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h : ∀ ω ∈ (Finset.univ : Finset Ω),
      Real.negMulLog (p ω) = Real.negMulLog ((Fintype.card Ω : ℝ))⁻¹ := by
    intro ω _
    rw [hp ω]
  unfold entropy
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold Real.negMulLog
  rw [Real.log_inv, neg_mul_neg, ← mul_assoc, mul_inv_cancel₀ hW.ne', one_mul]

/-! ## 2. Exponential weights: a tool of proof, not used in the definitions above -/

/-- The sum of the weights `exp (-β E)`. -/
def partitionFn {Ω : Type*} [Fintype Ω] (E : Ω → ℝ) (β : ℝ) : ℝ :=
  ∑ ω, Real.exp (-β * E ω)

/-- The state with weights `exp (-β E)`, normalised. -/
def gibbs {Ω : Type*} [Fintype Ω] (E : Ω → ℝ) (β : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-β * E ω) / partitionFn E β

theorem partitionFn_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) :
    0 < partitionFn E β :=
  Finset.sum_pos (fun ω _ => Real.exp_pos (-β * E ω)) Finset.univ_nonempty

theorem gibbs_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) (ω : Ω) :
    0 < gibbs E β ω :=
  div_pos (Real.exp_pos _) (partitionFn_pos E β)

theorem gibbs_isState {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) :
    IsState (gibbs E β) := by
  refine ⟨fun ω => (gibbs_pos E β ω).le, ?_⟩
  unfold gibbs
  rw [← Finset.sum_div]
  exact div_self (partitionFn_pos E β).ne'

theorem log_gibbs {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) (ω : Ω) :
    Real.log (gibbs E β ω) = -β * E ω - Real.log (partitionFn E β) := by
  unfold gibbs
  rw [Real.log_div (Real.exp_pos _).ne' (partitionFn_pos E β).ne', Real.log_exp]

/-- The elementary inequality behind Gibbs' inequality: `-p log p + p log q ≤ q - p`. -/
theorem negMulLog_add_mul_log_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    Real.negMulLog p + p * Real.log q ≤ q - p := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, Real.negMulLog_zero, zero_mul, zero_add, sub_zero]
    exact hq.le
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hq h)
    rw [Real.log_div hq.ne' h.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : p * (q / p - 1) = q - p := by field_simp
    unfold Real.negMulLog
    linarith [h2, h3]

/-- Equality in the elementary inequality forces `p = q`. -/
theorem eq_of_negMulLog_add_mul_log_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (h : Real.negMulLog p + p * Real.log q = q - p) : p = q := by
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0, Real.negMulLog_zero, zero_mul, zero_add, sub_zero] at h
    exact absurd h.symm hq.ne'
  · by_contra hne
    have hne' : q / p ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq h0.ne').mp h1).symm
    have h1 := Real.log_lt_sub_one_of_pos (div_pos hq h0) hne'
    rw [Real.log_div hq.ne' h0.ne'] at h1
    have h2 := mul_lt_mul_of_pos_left h1 h0
    have h3 : p * (q / p - 1) = q - p := by field_simp
    unfold Real.negMulLog at h
    linarith [h2, h3, h]

theorem sum_mul_log_gibbs {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ) (β : ℝ)
    {p : Ω → ℝ} (hp : IsState p) :
    ∑ ω, p ω * Real.log (gibbs E β ω) = -(β * meanEnergy E p) - Real.log (partitionFn E β) := by
  unfold meanEnergy
  have h : ∀ ω, p ω * Real.log (gibbs E β ω)
      = -(β * (p ω * E ω)) - Real.log (partitionFn E β) * p ω := by
    intro ω
    rw [log_gibbs]
    ring
  rw [Finset.sum_congr rfl (fun ω _ => h ω), Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hp.2, mul_one]

/-- The entropy of the exponential state. -/
theorem entropy_gibbs {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) :
    entropy (gibbs E β) = β * meanEnergy E (gibbs E β) + Real.log (partitionFn E β) := by
  have h := sum_mul_log_gibbs E β (gibbs_isState E β)
  unfold entropy
  have h2 : ∀ ω, Real.negMulLog (gibbs E β ω) = -(gibbs E β ω * Real.log (gibbs E β ω)) := by
    intro ω
    unfold Real.negMulLog
    ring
  rw [Finset.sum_congr rfl (fun ω _ => h2 ω), Finset.sum_neg_distrib, h]
  ring

/-- **Gibbs' inequality.** Every state has entropy at most `β U + log Z`, for every `β`. -/
theorem entropy_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ) (β : ℝ)
    {p : Ω → ℝ} (hp : IsState p) :
    entropy p ≤ β * meanEnergy E p + Real.log (partitionFn E β) := by
  have h1 : ∑ ω, (Real.negMulLog (p ω) + p ω * Real.log (gibbs E β ω))
      ≤ ∑ ω, (gibbs E β ω - p ω) :=
    Finset.sum_le_sum fun ω _ => negMulLog_add_mul_log_le (hp.1 ω) (gibbs_pos E β ω)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, (gibbs_isState E β).2, hp.2,
    sum_mul_log_gibbs E β hp] at h1
  unfold entropy
  linarith

/-- Equality in Gibbs' inequality holds only for the exponential state. -/
theorem eq_gibbs_of_entropy_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ) (β : ℝ)
    {p : Ω → ℝ} (hp : IsState p)
    (h : entropy p = β * meanEnergy E p + Real.log (partitionFn E β)) : p = gibbs E β := by
  have hd : ∀ ω ∈ Finset.univ, 0 ≤ gibbs E β ω - p ω
      - (Real.negMulLog (p ω) + p ω * Real.log (gibbs E β ω)) :=
    fun ω _ => sub_nonneg.mpr (negMulLog_add_mul_log_le (hp.1 ω) (gibbs_pos E β ω))
  have hs : ∑ ω, (gibbs E β ω - p ω
      - (Real.negMulLog (p ω) + p ω * Real.log (gibbs E β ω))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      (gibbs_isState E β).2, hp.2, sum_mul_log_gibbs E β hp]
    unfold entropy at h
    rw [h]
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hd).mp hs
  funext ω
  exact eq_of_negMulLog_add_mul_log_eq (hp.1 ω) (gibbs_pos E β ω)
    (by linarith [hz ω (Finset.mem_univ ω)])

/-- The exponential state is an equilibrium state. -/
theorem gibbs_isEquilibrium {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) :
    IsEquilibrium E (gibbs E β) := by
  refine ⟨gibbs_isState E β, fun q hq hqe => ?_⟩
  have h := entropy_le E β hq
  rw [hqe, ← entropy_gibbs] at h
  exact h

/-- Every equilibrium state with the mean energy of an exponential state is that state. -/
theorem IsEquilibrium.eq_gibbs {Ω : Type*} [Fintype Ω] [Nonempty Ω] {E : Ω → ℝ} {p : Ω → ℝ}
    (h : IsEquilibrium E p) {β : ℝ} (he : meanEnergy E p = meanEnergy E (gibbs E β)) :
    p = gibbs E β := by
  have h1 := h.2 (gibbs E β) (gibbs_isState E β) he.symm
  have h2 := entropy_le E β h.1
  rw [entropy_gibbs, ← he] at h1
  exact eq_gibbs_of_entropy_eq E β h.1 (le_antisymm h2 h1)

/-- The thermodynamic entropy at the mean energy of an exponential state. -/
theorem eqEntropy_gibbsEnergy {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ) (β : ℝ) :
    eqEntropy E (meanEnergy E (gibbs E β))
      = β * meanEnergy E (gibbs E β) + Real.log (partitionFn E β) := by
  unfold eqEntropy
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨gibbs E β, gibbs_isState E β, rfl, entropy_gibbs E β⟩
  · rintro s ⟨p, hp, hpe, hs⟩
    rw [← hs, ← hpe]
    exact entropy_le E β hp

/-- The mean energy of a state lies between any two bounds of the energy. -/
theorem meanEnergy_mem_Icc {Ω : Type*} [Fintype Ω] (E : Ω → ℝ) {lo hi : ℝ}
    (hE : ∀ ω, lo ≤ E ω ∧ E ω ≤ hi) {p : Ω → ℝ} (hp : IsState p) :
    lo ≤ meanEnergy E p ∧ meanEnergy E p ≤ hi := by
  unfold meanEnergy
  constructor
  · calc lo = ∑ ω, p ω * lo := by rw [← Finset.sum_mul, hp.2, one_mul]
      _ ≤ ∑ ω, p ω * E ω :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hE ω).1 (hp.1 ω)
  · calc ∑ ω, p ω * E ω ≤ ∑ ω, p ω * hi :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hE ω).2 (hp.1 ω)
      _ = hi := by rw [← Finset.sum_mul, hp.2, one_mul]

/-! ## 3. The real functions of the two-level problem -/

/-- Share of the upper level as a function of `y = Δ / T`, for weights `a` (lower) and `b`
(upper): `b e^{-y} / (a + b e^{-y})`. -/
def occ (a b y : ℝ) : ℝ := b * Real.exp (-y) / (a + b * Real.exp (-y))

/-- Share of the upper level at the temperature `T`: `x(T) = b e^{-Δ/T} / (a + b e^{-Δ/T})`. -/
def share (a b Δ T : ℝ) : ℝ := occ a b (Δ / T)

/-- The Schottky function `Δ² x(T) (1 - x(T)) / T²`. -/
def schottky (a b Δ T : ℝ) : ℝ := Δ ^ 2 * share a b Δ T * (1 - share a b Δ T) / T ^ 2

/-- The entropy of the level-uniform state with upper share `x`:
`-x log x - (1 - x) log (1 - x) + x log b + (1 - x) log a`. -/
def levelEntropy (a b x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x) + x * Real.log b + (1 - x) * Real.log a

/-- The sign of the temperature slope of the Schottky function: `1/2 - T/Δ - x(T)`. -/
def slopeSign (a b Δ T : ℝ) : ℝ := 1 / 2 - T / Δ - share a b Δ T

theorem occ_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) : 0 < occ a b y := by
  unfold occ
  positivity

theorem one_sub_occ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    1 - occ a b y = a / (a + b * Real.exp (-y)) := by
  have hD : a + b * Real.exp (-y) ≠ 0 := by positivity
  unfold occ
  rw [eq_div_iff hD, sub_mul, one_mul, div_mul_cancel₀ _ hD]
  ring

theorem occ_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) : occ a b y < 1 := by
  have h1 := one_sub_occ ha hb y
  have h2 : 0 < a / (a + b * Real.exp (-y)) := by positivity
  linarith

theorem occ_strictAnti {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : StrictAnti (occ a b) := by
  intro y1 y2 h
  have hw : Real.exp (-y2) < Real.exp (-y1) := Real.exp_lt_exp.mpr (by linarith)
  unfold occ
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (mul_pos ha hb) (sub_pos.mpr hw)]

/-- The share `x` is taken at `y = log (b (1 - x) / (a x))`. -/
theorem occ_log {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < 1) :
    occ a b (Real.log (b * (1 - x) / (a * x))) = x := by
  have h1 : 0 < 1 - x := by linarith
  have hr : 0 < b * (1 - x) / (a * x) := by positivity
  unfold occ
  rw [Real.exp_neg, Real.exp_log hr]
  field_simp
  ring

/-- At `y = log (b / a)` the two levels have equal shares. -/
theorem occ_log_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    occ a b (Real.log (b / a)) = 1 / 2 := by
  unfold occ
  rw [Real.exp_neg, Real.exp_log (div_pos hb ha)]
  field_simp
  ring

theorem log_occ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    Real.log (occ a b y) = Real.log b - y - Real.log (a + b * Real.exp (-y)) := by
  have hD : 0 < a + b * Real.exp (-y) := by positivity
  unfold occ
  rw [Real.log_div (mul_pos hb (Real.exp_pos _)).ne' hD.ne',
    Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem log_one_sub_occ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    Real.log (1 - occ a b y) = Real.log a - Real.log (a + b * Real.exp (-y)) := by
  have hD : 0 < a + b * Real.exp (-y) := by positivity
  rw [one_sub_occ ha hb y, Real.log_div ha.ne' hD.ne']

/-- The entropy of the level-uniform state at the share `occ a b y` is `y x + log (a + b e^{-y})`. -/
theorem levelEntropy_occ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    levelEntropy a b (occ a b y) = y * occ a b y + Real.log (a + b * Real.exp (-y)) := by
  unfold levelEntropy Real.negMulLog
  rw [log_occ ha hb y, log_one_sub_occ ha hb y]
  ring

/-- If `1 / T` equals the slope of the level entropy at the share `x`, then `x = x(T)`. -/
theorem share_eq_of_inv_eq {a b Δ x T : ℝ} (ha : 0 < a) (hb : 0 < b) (hΔ : Δ ≠ 0)
    (hx0 : 0 < x) (hx1 : x < 1)
    (h : T⁻¹ = (Real.log (1 - x) - Real.log x + Real.log b - Real.log a) / Δ) :
    share a b Δ T = x := by
  have h1x : 0 < 1 - x := by linarith
  have hlogr : Real.log (b * (1 - x) / (a * x))
      = Real.log b + Real.log (1 - x) - (Real.log a + Real.log x) := by
    rw [Real.log_div (mul_pos hb h1x).ne' (mul_pos ha hx0).ne', Real.log_mul hb.ne' h1x.ne',
      Real.log_mul ha.ne' hx0.ne']
  have hy : Δ / T = Real.log (b * (1 - x) / (a * x)) := by
    rw [hlogr, div_eq_mul_inv, h]
    field_simp
    ring
  unfold share
  rw [hy]
  exact occ_log ha hb hx0 hx1

/-- The slope of the level entropy at the share `x(T)` is `1 / T`. -/
theorem inv_eq_of_share {a b Δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hΔ : Δ ≠ 0) (T : ℝ) :
    (Real.log (1 - share a b Δ T) - Real.log (share a b Δ T) + Real.log b - Real.log a) / Δ
      = T⁻¹ := by
  unfold share
  rw [log_occ ha hb (Δ / T), log_one_sub_occ ha hb (Δ / T)]
  field_simp
  ring

theorem share_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Δ T : ℝ) : 0 < share a b Δ T :=
  occ_pos ha hb (Δ / T)

theorem share_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Δ T : ℝ) : share a b Δ T < 1 :=
  occ_lt_one ha hb (Δ / T)

theorem share_strictMonoOn {a b Δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hΔ : 0 < Δ) :
    StrictMonoOn (share a b Δ) (Ioi 0) := by
  intro T1 hT1 T2 _ h12
  exact occ_strictAnti ha hb (div_lt_div_of_pos_left hΔ (mem_Ioi.mp hT1) h12)

theorem slopeSign_strictAntiOn {a b Δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hΔ : 0 < Δ) :
    StrictAntiOn (slopeSign a b Δ) (Ioi 0) := by
  intro T1 hT1 T2 hT2 h12
  have h1 := share_strictMonoOn ha hb hΔ hT1 hT2 h12
  have h2 := (div_lt_div_iff_of_pos_right hΔ).mpr h12
  unfold slopeSign
  linarith

/-! ### Derivatives -/

theorem hasDerivAt_occ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    HasDerivAt (occ a b) (-(occ a b y * (1 - occ a b y))) y := by
  have hw : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-y) * -1) y :=
    (hasDerivAt_neg y).exp
  have hD : a + b * Real.exp (-y) ≠ 0 := by positivity
  have h := (hw.const_mul b).div ((hw.const_mul b).const_add a) hD
  refine h.congr_deriv ?_
  rw [one_sub_occ ha hb y]
  unfold occ
  field_simp
  ring

theorem hasDerivAt_share {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Δ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (share a b Δ)
      (share a b Δ T * (1 - share a b Δ T) * (Δ / T ^ 2)) T := by
  have h1 : HasDerivAt (fun T : ℝ => Δ / T) (-(Δ / T ^ 2)) T := by
    have h0 := (hasDerivAt_inv hT).const_mul Δ
    refine (h0.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [div_eq_mul_inv]
      ring
    · exact Eventually.of_forall fun x => div_eq_mul_inv Δ x
  have h2 := (hasDerivAt_occ ha hb (Δ / T)).comp T h1
  refine h2.congr_deriv ?_
  unfold share
  ring

/-- The energy curve `ν (E0 + Δ x(T))` has the temperature slope `ν` times the Schottky
function. -/
theorem hasDerivAt_energy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Δ ν E0 : ℝ) {T : ℝ}
    (hT : T ≠ 0) :
    HasDerivAt (fun T' : ℝ => ν * (E0 + Δ * share a b Δ T')) (ν * schottky a b Δ T) T := by
  have h := (((hasDerivAt_share ha hb Δ hT).const_mul Δ).const_add E0).const_mul ν
  refine h.congr_deriv ?_
  unfold schottky
  ring

theorem hasDerivAt_levelEntropy (a b : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (levelEntropy a b)
      (Real.log (1 - x) - Real.log x + Real.log b - Real.log a) x := by
  have h1 : HasDerivAt Real.negMulLog (-Real.log x - 1) x := Real.hasDerivAt_negMulLog hx0.ne'
  have hc : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h2 : HasDerivAt (fun x : ℝ => Real.negMulLog (1 - x))
      ((-Real.log (1 - x) - 1) * -1) x :=
    (Real.hasDerivAt_negMulLog (sub_pos.mpr hx1).ne').comp x hc
  have h3 : HasDerivAt (fun x : ℝ => x * Real.log b) (Real.log b) x := by
    simpa using (hasDerivAt_id x).mul_const (Real.log b)
  have h4 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log a) (-1 * Real.log a) x :=
    hc.mul_const (Real.log a)
  refine (((h1.add h2).add h3).add h4).congr_deriv ?_
  ring

theorem hasDerivAt_schottky {a b Δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hΔ : Δ ≠ 0) {T : ℝ}
    (hT : T ≠ 0) :
    HasDerivAt (schottky a b Δ)
      (2 * Δ ^ 3 * share a b Δ T * (1 - share a b Δ T) / T ^ 4 * slopeSign a b Δ T) T := by
  have hs := hasDerivAt_share ha hb Δ hT
  have h := ((hs.const_mul (Δ ^ 2)).mul (hs.const_sub 1)).div (hasDerivAt_pow 2 T)
    (pow_ne_zero 2 hT)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  unfold slopeSign
  field_simp
  ring

/-! ## 4. Systems whose exponential states have the two-level form

One ion and a crystal of `N` ions are treated together: both have exponential states of mean
energy `ν (E0 + Δ x)` and `log Z = ν (-β E0 + log (a + b e^{-βΔ}))`, with `ν = 1` and `ν = N`. -/

/-- The exponential states of the system `E` have the two-level form with weights `a`, `b`, gap
`Δ`, multiplicity `ν` and lower level `E0`; and every mean energy lies in
`[ν E0, ν (E0 + Δ)]`. This is proved below for one ion (`twoLevelForm_ion`) and for a crystal
(`twoLevelForm_crystal`); it is never assumed in a main result. -/
def TwoLevelForm {Ω : Type*} [Fintype Ω] (E : Ω → ℝ) (a b Δ ν E0 : ℝ) : Prop :=
  (∀ β : ℝ, meanEnergy E (gibbs E β) = ν * (E0 + Δ * occ a b (β * Δ))) ∧
  (∀ β : ℝ, Real.log (partitionFn E β)
      = ν * (-(β * E0) + Real.log (a + b * Real.exp (-(β * Δ))))) ∧
  (∀ p : Ω → ℝ, IsState p → ν * E0 ≤ meanEnergy E p ∧ meanEnergy E p ≤ ν * (E0 + Δ))

theorem interior_share_mem {Δ ν E0 U : ℝ} (hΔ : 0 < Δ) (hν : 0 < ν)
    (hU0 : ν * E0 < U) (hU1 : U < ν * (E0 + Δ)) :
    0 < (U / ν - E0) / Δ ∧ (U / ν - E0) / Δ < 1 := by
  constructor
  · apply div_pos _ hΔ
    rw [sub_pos, lt_div_iff₀ hν]
    linarith
  · rw [div_lt_one hΔ, sub_lt_iff_lt_add, div_lt_iff₀ hν]
    linarith

/-- At every energy strictly inside the range: the energy is attained, and the thermodynamic
entropy is `ν` times the level entropy at the share `(U / ν - E0) / Δ`. -/
theorem eqEntropy_interior {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ) {a b Δ ν E0 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hΔ : 0 < Δ) (hν : 0 < ν) (h : TwoLevelForm E a b Δ ν E0)
    {U : ℝ} (hU0 : ν * E0 < U) (hU1 : U < ν * (E0 + Δ)) :
    Attainable E U ∧ eqEntropy E U = ν * levelEntropy a b ((U / ν - E0) / Δ) := by
  obtain ⟨hx0, hx1⟩ := interior_share_mem hΔ hν hU0 hU1
  obtain ⟨β, hβ⟩ : ∃ β : ℝ,
      β * Δ = Real.log (b * (1 - (U / ν - E0) / Δ) / (a * ((U / ν - E0) / Δ))) :=
    ⟨_, div_mul_cancel₀ _ hΔ.ne'⟩
  have hocc : occ a b (β * Δ) = (U / ν - E0) / Δ := by
    rw [hβ]
    exact occ_log ha hb hx0 hx1
  have hUeq : ν * (E0 + Δ * ((U / ν - E0) / Δ)) = U := by
    field_simp
    ring
  have hmean : meanEnergy E (gibbs E β) = U := by
    rw [h.1 β, hocc, hUeq]
  have hent := eqEntropy_gibbsEnergy E β
  rw [hmean, h.2.1 β] at hent
  refine ⟨⟨gibbs E β, gibbs_isState E β, hmean⟩, ?_⟩
  rw [hent, ← hocc, levelEntropy_occ ha hb (β * Δ)]
  have hU' : U = ν * (E0 + Δ * occ a b (β * Δ)) := by
    rw [hocc]
    exact hUeq.symm
  rw [hU']
  ring

/-- The thermodynamic entropy is differentiable at every energy strictly inside the range. -/
theorem hasDerivAt_eqEntropy_interior {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ)
    {a b Δ ν E0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hΔ : 0 < Δ) (hν : 0 < ν)
    (h : TwoLevelForm E a b Δ ν E0) {U : ℝ} (hU0 : ν * E0 < U) (hU1 : U < ν * (E0 + Δ)) :
    HasDerivAt (eqEntropy E)
      ((Real.log (1 - (U / ν - E0) / Δ) - Real.log ((U / ν - E0) / Δ)
        + Real.log b - Real.log a) / Δ) U := by
  obtain ⟨hx0, hx1⟩ := interior_share_mem hΔ hν hU0 hU1
  have hg : HasDerivAt (fun U' : ℝ => (U' / ν - E0) / Δ) (1 / ν / Δ) U :=
    (((hasDerivAt_id U).div_const ν).sub_const E0).div_const Δ
  have hc := HasDerivAt.comp U (hasDerivAt_levelEntropy a b hx0 hx1) hg
  have hF := hc.const_mul ν
  have heq : eqEntropy E =ᶠ[𝓝 U] fun U' : ℝ => ν * levelEntropy a b ((U' / ν - E0) / Δ) := by
    filter_upwards [Ioo_mem_nhds hU0 hU1] with U' hU'
    exact (eqEntropy_interior E ha hb hΔ hν h hU'.1 hU'.2).2
  refine (hF.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp

/-- **Equation of state.** The system has the temperature `T` at the energy `U` exactly when
`U = ν (E0 + Δ x(T))`. -/
theorem hasTemperature_iff_of_twoLevelForm {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ)
    {a b Δ ν E0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hΔ : 0 < Δ) (hν : 0 < ν)
    (h : TwoLevelForm E a b Δ ν E0) {T : ℝ} (hT : T ≠ 0) (U : ℝ) :
    HasTemperature E U T ↔ U = ν * (E0 + Δ * share a b Δ T) := by
  constructor
  · rintro ⟨_, hatt, hder⟩
    have hmem : Icc (ν * E0) (ν * (E0 + Δ)) ∈ 𝓝 U := by
      filter_upwards [hatt] with u' hu'
      obtain ⟨p, hp, hpe⟩ := hu'
      rw [← hpe]
      exact h.2.2 p hp
    have hint : U ∈ Ioo (ν * E0) (ν * (E0 + Δ)) := by
      rw [← interior_Icc]
      exact mem_interior_iff_mem_nhds.mpr hmem
    obtain ⟨hx0, hx1⟩ := interior_share_mem hΔ hν hint.1 hint.2
    have hd := hasDerivAt_eqEntropy_interior E ha hb hΔ hν h hint.1 hint.2
    rw [share_eq_of_inv_eq ha hb hΔ.ne' hx0 hx1 (hder.unique hd)]
    field_simp
    ring
  · intro hUeq
    have hs0 := share_pos ha hb Δ T
    have hs1 := share_lt_one ha hb Δ T
    have h0 : ν * E0 < ν * (E0 + Δ * share a b Δ T) := by
      nlinarith [mul_pos hν (mul_pos hΔ hs0)]
    have h1 : ν * (E0 + Δ * share a b Δ T) < ν * (E0 + Δ) := by
      nlinarith [mul_pos hν (mul_pos hΔ (sub_pos.mpr hs1))]
    rw [hUeq]
    refine ⟨hT, ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhds h0 h1] with u' hu'
      exact (eqEntropy_interior E ha hb hΔ hν h hu'.1 hu'.2).1
    · have hd := hasDerivAt_eqEntropy_interior E ha hb hΔ hν h h0 h1
      have hx : (ν * (E0 + Δ * share a b Δ T) / ν - E0) / Δ = share a b Δ T := by
        field_simp
        ring
      rw [hx] at hd
      exact hd.congr_deriv (inv_eq_of_share ha hb hΔ.ne' T)

/-- **Heat capacity.** The heat capacity at `T` is `c` exactly when `c` is `ν` times the Schottky
function at `T`. -/
theorem hasHeatCapacity_iff_of_twoLevelForm {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → ℝ)
    {a b Δ ν E0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hΔ : 0 < Δ) (hν : 0 < ν)
    (h : TwoLevelForm E a b Δ ν E0) {T : ℝ} (hT : T ≠ 0) (c : ℝ) :
    HasHeatCapacity E T c ↔ c = ν * schottky a b Δ T := by
  have hderiv := hasDerivAt_energy ha hb Δ ν E0 hT
  constructor
  · rintro ⟨Ufun, hev, hd⟩
    have heq : Ufun =ᶠ[𝓝 T] fun T' : ℝ => ν * (E0 + Δ * share a b Δ T') := by
      filter_upwards [hev] with T' hT'
      exact (hasTemperature_iff_of_twoLevelForm E ha hb hΔ hν h hT'.1 (Ufun T')).mp hT'
    exact hd.unique (hderiv.congr_of_eventuallyEq heq)
  · intro hc
    refine ⟨fun T' : ℝ => ν * (E0 + Δ * share a b Δ T'), ?_, ?_⟩
    · filter_upwards [isOpen_ne.mem_nhds hT] with T' hT'
      exact (hasTemperature_iff_of_twoLevelForm E ha hb hΔ hν h hT' _).mpr rfl
    · rw [hc]
      exact hderiv

/-! ## 5. One ion with a two-level spectrum -/

/-- Energy of the microstates of one ion: `E0` on each of the `g0` lower states, `E0 + Δ` on each
of the `g1` upper states. -/
def levelEnergy (g0 g1 : ℕ) (E0 Δ : ℝ) : Fin g0 ⊕ Fin g1 → ℝ :=
  Sum.elim (fun _ => E0) (fun _ => E0 + Δ)

/-- The level-uniform state with upper share `x`: `(1 - x) / g0` on each lower state, `x / g1` on
each upper state. -/
def levelState (g0 g1 : ℕ) (x : ℝ) : Fin g0 ⊕ Fin g1 → ℝ :=
  Sum.elim (fun _ => (1 - x) / g0) (fun _ => x / g1)

theorem partitionFn_levelEnergy (g0 g1 : ℕ) (E0 Δ β : ℝ) :
    partitionFn (levelEnergy g0 g1 E0 Δ) β
      = Real.exp (-(β * E0)) * ((g0 : ℝ) + (g1 : ℝ) * Real.exp (-(β * Δ))) := by
  unfold partitionFn levelEnergy
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [show -β * (E0 + Δ) = -(β * E0) + -(β * Δ) by ring, Real.exp_add,
    show -β * E0 = -(β * E0) by ring]
  ring

/-- The exponential states of one ion are the level-uniform states. -/
theorem gibbs_levelEnergy {g0 g1 : ℕ} (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 Δ β : ℝ) :
    gibbs (levelEnergy g0 g1 E0 Δ) β = levelState g0 g1 (occ g0 g1 (β * Δ)) := by
  have ha : (0 : ℝ) < g0 := by exact_mod_cast hg0
  have hb : (0 : ℝ) < g1 := by exact_mod_cast hg1
  funext s
  unfold gibbs
  rw [partitionFn_levelEnergy]
  rcases s with i | j
  · simp only [levelEnergy, levelState, Sum.elim_inl]
    rw [one_sub_occ ha hb, show -β * E0 = -(β * E0) by ring]
    field_simp
  · simp only [levelEnergy, levelState, Sum.elim_inr]
    unfold occ
    rw [show -β * (E0 + Δ) = -(β * E0) + -(β * Δ) by ring, Real.exp_add]
    field_simp

theorem meanEnergy_levelState {g0 g1 : ℕ} (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 Δ x : ℝ) :
    meanEnergy (levelEnergy g0 g1 E0 Δ) (levelState g0 g1 x) = E0 + Δ * x := by
  unfold meanEnergy levelEnergy levelState
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

/-- The energy spread of the level-uniform state is `Δ² x (1 - x)`. -/
theorem energySpread_levelState {g0 g1 : ℕ} (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 Δ x : ℝ) :
    energySpread (levelEnergy g0 g1 E0 Δ) (levelState g0 g1 x) = Δ ^ 2 * x * (1 - x) := by
  unfold energySpread
  rw [meanEnergy_levelState hg0 hg1]
  unfold levelEnergy levelState
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

/-- **The Boltzmann ratio, derived.** In the level-uniform state with the share of `y = Δ / T`,
each upper state carries `exp (-y)` times the share of each lower state. -/
theorem boltzmann_ratio {g0 g1 : ℕ} (hg0 : 0 < g0) (hg1 : 0 < g1) (y : ℝ) (i : Fin g0)
    (j : Fin g1) :
    levelState g0 g1 (occ g0 g1 y) (Sum.inr j)
      = Real.exp (-y) * levelState g0 g1 (occ g0 g1 y) (Sum.inl i) := by
  have ha : (0 : ℝ) < g0 := by exact_mod_cast hg0
  have hb : (0 : ℝ) < g1 := by exact_mod_cast hg1
  simp only [levelState, Sum.elim_inl, Sum.elim_inr]
  rw [one_sub_occ ha hb]
  unfold occ
  field_simp

/-- One ion has exponential states of the two-level form with multiplicity one. -/
theorem twoLevelForm_ion {g0 g1 : ℕ} (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) : TwoLevelForm (levelEnergy g0 g1 E0 Δ) g0 g1 Δ 1 E0 := by
  refine ⟨fun β => ?_, fun β => ?_, fun p hp => ?_⟩
  · rw [gibbs_levelEnergy hg0 hg1, meanEnergy_levelState hg0 hg1, one_mul]
  · have hD : (0 : ℝ) < (g0 : ℝ) + (g1 : ℝ) * Real.exp (-(β * Δ)) := by positivity
    rw [partitionFn_levelEnergy, Real.log_mul (Real.exp_pos _).ne' hD.ne', Real.log_exp, one_mul]
  · rw [one_mul, one_mul]
    refine meanEnergy_mem_Icc _ (fun s => ?_) hp
    rcases s with i | j
    · simp only [levelEnergy, Sum.elim_inl]
      exact ⟨le_refl _, by linarith⟩
    · simp only [levelEnergy, Sum.elim_inr]
      exact ⟨by linarith, le_refl _⟩

/-- **Equilibrium of one ion.** For `0 < x < 1` the equilibrium state of mean energy `E0 + Δ x`
exists, is unique, and is the level-uniform state with upper share `x`. -/
theorem isEquilibrium_levelEnergy_iff {g0 g1 : ℕ} (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 : ℝ)
    {Δ : ℝ} (hΔ : 0 < Δ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (p : Fin g0 ⊕ Fin g1 → ℝ) :
    (IsEquilibrium (levelEnergy g0 g1 E0 Δ) p
        ∧ meanEnergy (levelEnergy g0 g1 E0 Δ) p = E0 + Δ * x)
      ↔ p = levelState g0 g1 x := by
  have ha : (0 : ℝ) < g0 := by exact_mod_cast hg0
  have hb : (0 : ℝ) < g1 := by exact_mod_cast hg1
  haveI : Nonempty (Fin g0 ⊕ Fin g1) := ⟨Sum.inl ⟨0, hg0⟩⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β * Δ = Real.log ((g1 : ℝ) * (1 - x) / ((g0 : ℝ) * x)) :=
    ⟨_, div_mul_cancel₀ _ hΔ.ne'⟩
  have hg : gibbs (levelEnergy g0 g1 E0 Δ) β = levelState g0 g1 x := by
    rw [gibbs_levelEnergy hg0 hg1, hβ, occ_log ha hb hx0 hx1]
  constructor
  · rintro ⟨heq, he⟩
    rw [← hg]
    refine heq.eq_gibbs ?_
    rw [hg, meanEnergy_levelState hg0 hg1]
    exact he
  · intro hp
    rw [hp]
    refine ⟨?_, meanEnergy_levelState hg0 hg1 E0 Δ x⟩
    rw [← hg]
    exact gibbs_isEquilibrium _ β

/-- **Thermodynamic entropy of one ion.** At the mean energy `E0 + Δ x`, `0 < x < 1`:
`S = -x log x - (1 - x) log (1 - x) + x log g1 + (1 - x) log g0`. -/
theorem ion_eqEntropy {g0 g1 : ℕ} (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    eqEntropy (levelEnergy g0 g1 E0 Δ) (E0 + Δ * x) = levelEntropy g0 g1 x := by
  have ha : (0 : ℝ) < g0 := by exact_mod_cast hg0
  have hb : (0 : ℝ) < g1 := by exact_mod_cast hg1
  haveI : Nonempty (Fin g0 ⊕ Fin g1) := ⟨Sum.inl ⟨0, hg0⟩⟩
  have h0 : 1 * E0 < E0 + Δ * x := by nlinarith [mul_pos hΔ hx0]
  have h1 : E0 + Δ * x < 1 * (E0 + Δ) := by nlinarith [mul_pos hΔ (sub_pos.mpr hx1)]
  have h := (eqEntropy_interior _ ha hb hΔ one_pos (twoLevelForm_ion hg0 hg1 E0 hΔ) h0 h1).2
  have hx : ((E0 + Δ * x) / 1 - E0) / Δ = x := by
    field_simp
    ring
  rw [h, hx, one_mul]

/-- **Equation of state of one ion.** -/
theorem ion_hasTemperature_iff {g0 g1 : ℕ} (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) {T : ℝ} (hT : T ≠ 0) (u : ℝ) :
    HasTemperature (levelEnergy g0 g1 E0 Δ) u T ↔ u = E0 + Δ * share g0 g1 Δ T := by
  have ha : (0 : ℝ) < g0 := by exact_mod_cast hg0
  have hb : (0 : ℝ) < g1 := by exact_mod_cast hg1
  haveI : Nonempty (Fin g0 ⊕ Fin g1) := ⟨Sum.inl ⟨0, hg0⟩⟩
  rw [hasTemperature_iff_of_twoLevelForm _ ha hb hΔ one_pos (twoLevelForm_ion hg0 hg1 E0 hΔ) hT,
    one_mul]

/-- **Heat capacity of one ion.** -/
theorem ion_hasHeatCapacity_iff {g0 g1 : ℕ} (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) {T : ℝ} (hT : T ≠ 0) (c : ℝ) :
    HasHeatCapacity (levelEnergy g0 g1 E0 Δ) T c ↔ c = schottky g0 g1 Δ T := by
  have ha : (0 : ℝ) < g0 := by exact_mod_cast hg0
  have hb : (0 : ℝ) < g1 := by exact_mod_cast hg1
  haveI : Nonempty (Fin g0 ⊕ Fin g1) := ⟨Sum.inl ⟨0, hg0⟩⟩
  rw [hasHeatCapacity_iff_of_twoLevelForm _ ha hb hΔ one_pos (twoLevelForm_ion hg0 hg1 E0 hΔ) hT,
    one_mul]

/-- The Schottky function is the energy spread of the equilibrium state over `T²`. -/
theorem schottky_eq_energySpread {g0 g1 : ℕ} (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 Δ T : ℝ) :
    schottky g0 g1 Δ T
      = energySpread (levelEnergy g0 g1 E0 Δ) (levelState g0 g1 (share g0 g1 Δ T)) / T ^ 2 := by
  rw [energySpread_levelState hg0 hg1]
  rfl

/-! ## 6. A crystal of `N` ions -/

/-- Energy of a microstate of `N` ions: the sum of the ions' energies. -/
def crystalEnergy {S : Type*} (N : ℕ) (e : S → ℝ) (σ : Fin N → S) : ℝ :=
  ∑ i, e (σ i)

theorem sum_pi_prod {S : Type*} [Fintype S] (N : ℕ) (f : Fin N → S → ℝ) :
    ∑ σ : Fin N → S, ∏ i, f i (σ i) = ∏ i, ∑ s, f i s := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem sum_pi_prod_mul_sum {S : Type*} [Fintype S] (N : ℕ) (q e : S → ℝ)
    (hq : ∑ s, q s = 1) :
    ∑ σ : Fin N → S, (∏ i, q (σ i)) * ∑ j, e (σ j) = N * ∑ s, q s * e s := by
  have h : ∀ j : Fin N, ∑ σ : Fin N → S, (∏ i, q (σ i)) * e (σ j) = ∑ s, q s * e s := by
    intro j
    have h1 : ∀ σ : Fin N → S, (∏ i, q (σ i)) * e (σ j)
        = ∏ i, (q (σ i) * if i = j then e (σ i) else 1) := by
      intro σ
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j (fun i => e (σ i)),
        if_pos (Finset.mem_univ j)]
    have h2 : ∀ i : Fin N, ∑ s, q s * (if i = j then e s else 1)
        = if i = j then ∑ s, q s * e s else 1 := by
      intro i
      by_cases hij : i = j
      · simp only [if_pos hij]
      · simp only [if_neg hij, mul_one]
        exact hq
    have h3 : ∑ σ : Fin N → S, ∏ i, (q (σ i) * if i = j then e (σ i) else 1)
        = ∏ i : Fin N, ∑ s, q s * (if i = j then e s else 1) :=
      sum_pi_prod N (fun i s => q s * if i = j then e s else 1)
    rw [Finset.sum_congr rfl (fun σ _ => h1 σ), h3, Finset.prod_congr rfl (fun i _ => h2 i),
      Finset.prod_ite_eq' Finset.univ j (fun _ => ∑ s, q s * e s), if_pos (Finset.mem_univ j)]
  have h4 : ∀ σ : Fin N → S, (∏ i, q (σ i)) * ∑ j, e (σ j)
      = ∑ j, (∏ i, q (σ i)) * e (σ j) := fun σ => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl (fun σ _ => h4 σ), Finset.sum_comm,
    Finset.sum_congr rfl (fun j _ => h j), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem partitionFn_crystal {S : Type*} [Fintype S] (N : ℕ) (e : S → ℝ) (β : ℝ) :
    partitionFn (crystalEnergy N e) β = partitionFn e β ^ N := by
  unfold partitionFn crystalEnergy
  have h : ∀ σ : Fin N → S, Real.exp (-β * ∑ i, e (σ i)) = ∏ i, Real.exp (-β * e (σ i)) := by
    intro σ
    rw [Finset.mul_sum, Real.exp_sum]
  have h2 : ∑ σ : Fin N → S, ∏ i, Real.exp (-β * e (σ i))
      = ∏ _i : Fin N, ∑ s, Real.exp (-β * e s) :=
    sum_pi_prod N (fun _ s => Real.exp (-β * e s))
  rw [Finset.sum_congr rfl (fun σ _ => h σ), h2, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The exponential state of a crystal is the product of the ions' exponential states. -/
theorem gibbs_crystal {S : Type*} [Fintype S] (N : ℕ) (e : S → ℝ) (β : ℝ) (σ : Fin N → S) :
    gibbs (crystalEnergy N e) β σ = ∏ i, gibbs e β (σ i) := by
  unfold gibbs
  rw [partitionFn_crystal, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  unfold crystalEnergy
  rw [Finset.mul_sum, Real.exp_sum]

theorem meanEnergy_gibbs_crystal {S : Type*} [Fintype S] [Nonempty S] (N : ℕ) (e : S → ℝ)
    (β : ℝ) :
    meanEnergy (crystalEnergy N e) (gibbs (crystalEnergy N e) β)
      = N * meanEnergy e (gibbs e β) := by
  unfold meanEnergy
  have h : ∀ σ : Fin N → S, gibbs (crystalEnergy N e) β σ * crystalEnergy N e σ
      = (∏ i, gibbs e β (σ i)) * ∑ j, e (σ j) := by
    intro σ
    rw [gibbs_crystal]
    rfl
  rw [Finset.sum_congr rfl (fun σ _ => h σ)]
  exact sum_pi_prod_mul_sum N (gibbs e β) e (gibbs_isState e β).2

/-- A crystal of `N` two-level ions has exponential states of the two-level form with
multiplicity `N`. -/
theorem twoLevelForm_crystal (N : ℕ) {g0 g1 : ℕ} (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 : ℝ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    TwoLevelForm (crystalEnergy N (levelEnergy g0 g1 E0 Δ)) g0 g1 Δ N E0 := by
  haveI : Nonempty (Fin g0 ⊕ Fin g1) := ⟨Sum.inl ⟨0, hg0⟩⟩
  have hion := twoLevelForm_ion hg0 hg1 E0 hΔ
  refine ⟨fun β => ?_, fun β => ?_, fun p hp => ?_⟩
  · rw [meanEnergy_gibbs_crystal, hion.1 β, one_mul]
  · rw [partitionFn_crystal, Real.log_pow, hion.2.1 β, one_mul]
  · refine meanEnergy_mem_Icc _ (fun σ => ?_) hp
    have hlo : ∀ i ∈ (Finset.univ : Finset (Fin N)), E0 ≤ levelEnergy g0 g1 E0 Δ (σ i) := by
      intro i _
      rcases σ i with a | b
      · simp only [levelEnergy, Sum.elim_inl]
        exact le_refl _
      · simp only [levelEnergy, Sum.elim_inr]
        linarith
    have hhi : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        levelEnergy g0 g1 E0 Δ (σ i) ≤ E0 + Δ := by
      intro i _
      rcases σ i with a | b
      · simp only [levelEnergy, Sum.elim_inl]
        linarith
      · simp only [levelEnergy, Sum.elim_inr]
        exact le_refl _
    have h1 := Finset.sum_le_sum hlo
    have h2 := Finset.sum_le_sum hhi
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
    exact ⟨h1, h2⟩

/-- **Thermodynamic entropy of the crystal.** At the total energy `N (E0 + Δ x)`, `0 < x < 1`,
it is `N` times the entropy of one ion: the entropy is extensive. -/
theorem crystal_eqEntropy {N g0 g1 : ℕ} (hN : 0 < N) (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 : ℝ)
    {Δ : ℝ} (hΔ : 0 < Δ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    eqEntropy (crystalEnergy N (levelEnergy g0 g1 E0 Δ)) (N * (E0 + Δ * x))
      = N * levelEntropy g0 g1 x := by
  have ha : (0 : ℝ) < g0 := by exact_mod_cast hg0
  have hb : (0 : ℝ) < g1 := by exact_mod_cast hg1
  have hν : (0 : ℝ) < N := by exact_mod_cast hN
  haveI : Nonempty (Fin g0 ⊕ Fin g1) := ⟨Sum.inl ⟨0, hg0⟩⟩
  have h0 : (N : ℝ) * E0 < N * (E0 + Δ * x) := by nlinarith [mul_pos hν (mul_pos hΔ hx0)]
  have h1 : (N : ℝ) * (E0 + Δ * x) < N * (E0 + Δ) := by
    nlinarith [mul_pos hν (mul_pos hΔ (sub_pos.mpr hx1))]
  have h := (eqEntropy_interior _ ha hb hΔ hν (twoLevelForm_crystal N hg0 hg1 E0 hΔ) h0 h1).2
  have hx : ((N : ℝ) * (E0 + Δ * x) / N - E0) / Δ = x := by
    field_simp
    ring
  rw [h, hx]

/-- **Equation of state of the crystal.** -/
theorem crystal_hasTemperature_iff {N g0 g1 : ℕ} (hN : 0 < N) (hg0 : 0 < g0) (hg1 : 0 < g1)
    (E0 : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {T : ℝ} (hT : T ≠ 0) (U : ℝ) :
    HasTemperature (crystalEnergy N (levelEnergy g0 g1 E0 Δ)) U T
      ↔ U = N * (E0 + Δ * share g0 g1 Δ T) := by
  have ha : (0 : ℝ) < g0 := by exact_mod_cast hg0
  have hb : (0 : ℝ) < g1 := by exact_mod_cast hg1
  have hν : (0 : ℝ) < N := by exact_mod_cast hN
  haveI : Nonempty (Fin g0 ⊕ Fin g1) := ⟨Sum.inl ⟨0, hg0⟩⟩
  exact hasTemperature_iff_of_twoLevelForm _ ha hb hΔ hν (twoLevelForm_crystal N hg0 hg1 E0 hΔ)
    hT U

/-- **Heat capacity of the crystal.** -/
theorem crystal_hasHeatCapacity_iff {N g0 g1 : ℕ} (hN : 0 < N) (hg0 : 0 < g0) (hg1 : 0 < g1)
    (E0 : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {T : ℝ} (hT : T ≠ 0) (c : ℝ) :
    HasHeatCapacity (crystalEnergy N (levelEnergy g0 g1 E0 Δ)) T c
      ↔ c = N * schottky g0 g1 Δ T := by
  have ha : (0 : ℝ) < g0 := by exact_mod_cast hg0
  have hb : (0 : ℝ) < g1 := by exact_mod_cast hg1
  have hν : (0 : ℝ) < N := by exact_mod_cast hN
  haveI : Nonempty (Fin g0 ⊕ Fin g1) := ⟨Sum.inl ⟨0, hg0⟩⟩
  exact hasHeatCapacity_iff_of_twoLevelForm _ ha hb hΔ hν (twoLevelForm_crystal N hg0 hg1 E0 hΔ)
    hT c

/-- **The ions are independent in equilibrium (derived).** The equilibrium state of the crystal
at the total energy of temperature `T` exists, is unique, and is the product of the single-ion
equilibrium states. -/
theorem crystal_equilibrium_iff {N g0 g1 : ℕ} (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 Δ : ℝ)
    (T : ℝ) (p : (Fin N → Fin g0 ⊕ Fin g1) → ℝ) :
    (IsEquilibrium (crystalEnergy N (levelEnergy g0 g1 E0 Δ)) p
        ∧ meanEnergy (crystalEnergy N (levelEnergy g0 g1 E0 Δ)) p
          = N * (E0 + Δ * share g0 g1 Δ T))
      ↔ ∀ σ, p σ = ∏ i, levelState g0 g1 (share g0 g1 Δ T) (σ i) := by
  haveI : Nonempty (Fin g0 ⊕ Fin g1) := ⟨Sum.inl ⟨0, hg0⟩⟩
  have hβ : T⁻¹ * Δ = Δ / T := by
    rw [div_eq_mul_inv, mul_comm]
  have hg : ∀ σ : Fin N → Fin g0 ⊕ Fin g1,
      gibbs (crystalEnergy N (levelEnergy g0 g1 E0 Δ)) T⁻¹ σ
        = ∏ i, levelState g0 g1 (share g0 g1 Δ T) (σ i) := by
    intro σ
    rw [gibbs_crystal, gibbs_levelEnergy hg0 hg1, hβ]
    rfl
  have hmean : meanEnergy (crystalEnergy N (levelEnergy g0 g1 E0 Δ))
      (gibbs (crystalEnergy N (levelEnergy g0 g1 E0 Δ)) T⁻¹)
        = N * (E0 + Δ * share g0 g1 Δ T) := by
    rw [meanEnergy_gibbs_crystal, gibbs_levelEnergy hg0 hg1, meanEnergy_levelState hg0 hg1, hβ]
    rfl
  constructor
  · rintro ⟨heq, he⟩ σ
    rw [← hg σ, heq.eq_gibbs (he.trans hmean.symm)]
  · intro hp
    have hpg : p = gibbs (crystalEnergy N (levelEnergy g0 g1 E0 Δ)) T⁻¹ := by
      funext σ
      rw [hp σ, hg σ]
    rw [hpg]
    exact ⟨gibbs_isEquilibrium _ _, hmean⟩

/-! ## 7. The peak -/

theorem occ_lt_quarter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    occ a b (4 * (a + b) / a) < 1 / 4 := by
  have hy := Real.add_one_le_exp (4 * (a + b) / a)
  have hw : Real.exp (-(4 * (a + b) / a)) * Real.exp (4 * (a + b) / a) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hwpos := Real.exp_pos (-(4 * (a + b) / a))
  have hay : a * (4 * (a + b) / a) = 4 * (a + b) := mul_div_cancel₀ _ ha.ne'
  have h1 := mul_le_mul_of_nonneg_left hy hwpos.le
  rw [hw] at h1
  unfold occ
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_pos hwpos ha, mul_pos hwpos hb]

/-- The slope sign has a zero in `(0, Δ / 2)`. -/
theorem exists_slopeSign_zero {a b Δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hΔ : 0 < Δ) :
    ∃ Ts : ℝ, 0 < Ts ∧ Ts < Δ / 2 ∧ slopeSign a b Δ Ts = 0 := by
  have hT1pos : 0 < Δ * a / (4 * (a + b)) := by positivity
  have hT1le : Δ * a / (4 * (a + b)) ≤ Δ / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hΔ ha, mul_pos hΔ hb]
  have hcont : ContinuousOn (slopeSign a b Δ) (Icc (Δ * a / (4 * (a + b))) (Δ / 2)) := by
    intro T hT
    have hTne : T ≠ 0 := (lt_of_lt_of_le hT1pos hT.1).ne'
    have hs : ContinuousAt (share a b Δ) T := (hasDerivAt_share ha hb Δ hTne).continuousAt
    have hc : ContinuousAt (fun T : ℝ => 1 / 2 - T / Δ - share a b Δ T) T :=
      (continuousAt_const.sub (continuousAt_id.div_const Δ)).sub hs
    exact hc.continuousWithinAt
  have hneg : slopeSign a b Δ (Δ / 2) < 0 := by
    have hs := share_pos ha hb Δ (Δ / 2)
    have h2 : Δ / 2 / Δ = 1 / 2 := by field_simp
    unfold slopeSign
    rw [h2]
    linarith
  have hpos : 0 < slopeSign a b Δ (Δ * a / (4 * (a + b))) := by
    have h1 : Δ / (Δ * a / (4 * (a + b))) = 4 * (a + b) / a := by field_simp
    have h2 : Δ * a / (4 * (a + b)) / Δ = a / (4 * (a + b)) := by field_simp
    have h3 : a / (4 * (a + b)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h4 := occ_lt_quarter ha hb
    unfold slopeSign share
    rw [h1, h2]
    linarith
  obtain ⟨Ts, hTs, hz⟩ := intermediate_value_Icc' hT1le hcont ⟨hneg.le, hpos.le⟩
  refine ⟨Ts, lt_of_lt_of_le hT1pos hTs.1, ?_, hz⟩
  rcases hTs.2.eq_or_lt with h | h
  · exfalso
    rw [h] at hz
    linarith
  · exact h

/-- **The Schottky peak.** For `T > 0` the Schottky function has exactly one maximum `Ts`; it lies
in `(0, Δ / 2)`; the function rises strictly on `(0, Ts]` and falls strictly on `[Ts, ∞)`;
`x(Ts) = 1 / 2 - Ts / Δ`; and when the upper level has the larger weight, `Ts < Δ / log (b / a)`. -/
theorem schottky_peak {a b Δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hΔ : 0 < Δ) :
    ∃ Ts : ℝ, 0 < Ts ∧ Ts < Δ / 2 ∧
      StrictMonoOn (schottky a b Δ) (Ioc 0 Ts) ∧
      StrictAntiOn (schottky a b Δ) (Ici Ts) ∧
      (∀ T : ℝ, 0 < T → T ≠ Ts → schottky a b Δ T < schottky a b Δ Ts) ∧
      share a b Δ Ts = 1 / 2 - Ts / Δ ∧
      (a < b → Ts < Δ / Real.log (b / a)) := by
  obtain ⟨Ts, hTs0, hTs2, hz⟩ := exists_slopeSign_zero ha hb hΔ
  have hpre : ∀ T : ℝ, 0 < T →
      0 < 2 * Δ ^ 3 * share a b Δ T * (1 - share a b Δ T) / T ^ 4 := fun T hT =>
    div_pos (mul_pos (mul_pos (mul_pos two_pos (pow_pos hΔ 3)) (share_pos ha hb Δ T))
      (sub_pos.mpr (share_lt_one ha hb Δ T))) (pow_pos hT 4)
  have hmono : StrictMonoOn (schottky a b Δ) (Ioc 0 Ts) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 Ts)
    · intro T hT
      exact (hasDerivAt_schottky ha hb hΔ.ne' hT.1.ne').continuousAt.continuousWithinAt
    · intro T hT
      rw [interior_Ioc] at hT
      rw [(hasDerivAt_schottky ha hb hΔ.ne' hT.1.ne').deriv]
      have hs := slopeSign_strictAntiOn ha hb hΔ (mem_Ioi.mpr hT.1) (mem_Ioi.mpr hTs0) hT.2
      rw [hz] at hs
      exact mul_pos (hpre T hT.1) hs
  have hanti : StrictAntiOn (schottky a b Δ) (Ici Ts) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici Ts)
    · intro T hT
      exact (hasDerivAt_schottky ha hb hΔ.ne'
        (lt_of_lt_of_le hTs0 hT).ne').continuousAt.continuousWithinAt
    · intro T hT
      rw [interior_Ici] at hT
      have hT0 : 0 < T := lt_trans hTs0 hT
      rw [(hasDerivAt_schottky ha hb hΔ.ne' hT0.ne').deriv]
      have hs := slopeSign_strictAntiOn ha hb hΔ (mem_Ioi.mpr hTs0) (mem_Ioi.mpr hT0) hT
      rw [hz] at hs
      exact mul_neg_of_pos_of_neg (hpre T hT0) hs
  refine ⟨Ts, hTs0, hTs2, hmono, hanti, ?_, ?_, ?_⟩
  · intro T hT hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hmono ⟨hT, h.le⟩ ⟨hTs0, le_refl Ts⟩ h
    · exact hanti (mem_Ici.mpr (le_refl Ts)) (mem_Ici.mpr h.le) h
  · unfold slopeSign at hz
    linarith
  · intro hab
    have hlog : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
    have hT2 : 0 < Δ / Real.log (b / a) := div_pos hΔ hlog
    by_contra hcon
    have hle := (slopeSign_strictAntiOn ha hb hΔ).antitoneOn (mem_Ioi.mpr hT2)
      (mem_Ioi.mpr hTs0) (not_lt.mp hcon)
    have h1 : Δ / (Δ / Real.log (b / a)) = Real.log (b / a) := by field_simp
    have h2 := div_pos hT2 hΔ
    rw [hz] at hle
    unfold slopeSign share at hle
    rw [h1, occ_log_ratio ha hb] at hle
    linarith

theorem schottky_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Δ T : ℝ) :
    0 ≤ schottky a b Δ T := by
  unfold schottky
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg Δ) (share_pos ha hb Δ T).le)
    (sub_pos.mpr (share_lt_one ha hb Δ T)).le) (sq_nonneg T)

/-- The Schottky function tends to zero at high temperature. -/
theorem tendsto_schottky_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Δ : ℝ) :
    Tendsto (schottky a b Δ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ => Δ ^ 2 / T ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  refine squeeze_zero (fun T => schottky_nonneg ha hb Δ T) (fun T => ?_) hlim
  have hs0 := share_pos ha hb Δ T
  have hs1 := share_lt_one ha hb Δ T
  have h1 : share a b Δ T * (1 - share a b Δ T) ≤ 1 := by nlinarith
  unfold schottky
  apply div_le_div_of_nonneg_right _ (sq_nonneg T)
  rw [mul_assoc]
  exact mul_le_of_le_one_right (sq_nonneg Δ) h1

/-- The Schottky function tends to zero at low temperature. -/
theorem tendsto_schottky_zero {a b Δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hΔ : 0 < Δ) :
    Tendsto (schottky a b Δ) (𝓝[>] 0) (𝓝 0) := by
  have hy : Tendsto (fun T : ℝ => Δ / T) (𝓝[>] 0) atTop := by
    have h0 := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hΔ
    refine h0.congr fun T => ?_
    rw [div_eq_mul_inv]
  have hlim : Tendsto (fun T : ℝ => b / a * ((Δ / T) ^ 2 * Real.exp (-(Δ / T)))) (𝓝[>] 0)
      (𝓝 0) := by
    have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hy).const_mul (b / a)
    rw [mul_zero] at h0
    exact h0
  refine squeeze_zero' (Eventually.of_forall fun T => schottky_nonneg ha hb Δ T) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT0 : 0 < T := hT
  have hs1 := share_pos ha hb Δ T
  have hs : share a b Δ T ≤ b / a * Real.exp (-(Δ / T)) := by
    unfold share occ
    rw [div_le_iff₀ (by positivity)]
    have h1 : b / a * Real.exp (-(Δ / T)) * (a + b * Real.exp (-(Δ / T)))
        = b * Real.exp (-(Δ / T)) + b / a * Real.exp (-(Δ / T)) * (b * Real.exp (-(Δ / T))) := by
      field_simp
    rw [h1]
    have h2 : 0 ≤ b / a * Real.exp (-(Δ / T)) * (b * Real.exp (-(Δ / T))) := by positivity
    linarith
  have hbound : share a b Δ T * (1 - share a b Δ T) ≤ b / a * Real.exp (-(Δ / T)) := by
    nlinarith
  unfold schottky
  rw [div_le_iff₀ (pow_pos hT0 2)]
  have h3 : b / a * ((Δ / T) ^ 2 * Real.exp (-(Δ / T))) * T ^ 2
      = Δ ^ 2 * (b / a * Real.exp (-(Δ / T))) := by
    field_simp
  rw [h3, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (sq_nonneg Δ)

/-! ## 8. Main results -/

/-- **M-0075, one ion.** For an ion with `g0 ≥ 1` states at the energy `E0` and `g1 ≥ 1` states at
the energy `E0 + Δ`, `Δ > 0`:

1. for `0 < x < 1` the equilibrium state (largest entropy) of mean energy `E0 + Δ x` exists, is
   unique and is the level-uniform state with upper share `x`;
2. the ion has the temperature `T ≠ 0` at the energy `u` exactly when `u = E0 + Δ x(T)`;
3. in the equilibrium state at the share of `y = Δ / T`, each upper state carries `exp (-y)` times
   the share of each lower state;
4. the heat capacity at `T ≠ 0` is `c` exactly when `c = Δ² x(T) (1 - x(T)) / T²`;
5. that number is the energy spread of the equilibrium state over `T²`. -/
theorem M0075_ion {g0 g1 : ℕ} (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (∀ x : ℝ, 0 < x → x < 1 → ∀ p : Fin g0 ⊕ Fin g1 → ℝ,
      (IsEquilibrium (levelEnergy g0 g1 E0 Δ) p
          ∧ meanEnergy (levelEnergy g0 g1 E0 Δ) p = E0 + Δ * x)
        ↔ p = levelState g0 g1 x) ∧
    (∀ T : ℝ, T ≠ 0 → ∀ u : ℝ,
      HasTemperature (levelEnergy g0 g1 E0 Δ) u T ↔ u = E0 + Δ * share g0 g1 Δ T) ∧
    (∀ (y : ℝ) (i : Fin g0) (j : Fin g1),
      levelState g0 g1 (occ g0 g1 y) (Sum.inr j)
        = Real.exp (-y) * levelState g0 g1 (occ g0 g1 y) (Sum.inl i)) ∧
    (∀ T : ℝ, T ≠ 0 → ∀ c : ℝ,
      HasHeatCapacity (levelEnergy g0 g1 E0 Δ) T c ↔ c = schottky g0 g1 Δ T) ∧
    (∀ T : ℝ, schottky g0 g1 Δ T
      = energySpread (levelEnergy g0 g1 E0 Δ) (levelState g0 g1 (share g0 g1 Δ T)) / T ^ 2) :=
  ⟨fun _ hx0 hx1 p => isEquilibrium_levelEnergy_iff hg0 hg1 E0 hΔ hx0 hx1 p,
    fun _ hT u => ion_hasTemperature_iff hg0 hg1 E0 hΔ hT u,
    fun y i j => boltzmann_ratio hg0 hg1 y i j,
    fun _ hT c => ion_hasHeatCapacity_iff hg0 hg1 E0 hΔ hT c,
    fun T => schottky_eq_energySpread hg0 hg1 E0 Δ T⟩

/-- **M-0075, a crystal of `N` ions.** For `N ≥ 1` ions with the two-level spectrum and added
energies:

1. the crystal has the temperature `T ≠ 0` at the total energy `U` exactly when
   `U = N (E0 + Δ x(T))`;
2. its heat capacity at `T ≠ 0` is `c` exactly when `c = N Δ² x(T) (1 - x(T)) / T²`;
3. its equilibrium state at that total energy exists, is unique and is the product of the
   single-ion equilibrium states. -/
theorem M0075_crystal {N g0 g1 : ℕ} (hN : 0 < N) (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 : ℝ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    (∀ T : ℝ, T ≠ 0 → ∀ U : ℝ,
      HasTemperature (crystalEnergy N (levelEnergy g0 g1 E0 Δ)) U T
        ↔ U = N * (E0 + Δ * share g0 g1 Δ T)) ∧
    (∀ T : ℝ, T ≠ 0 → ∀ c : ℝ,
      HasHeatCapacity (crystalEnergy N (levelEnergy g0 g1 E0 Δ)) T c
        ↔ c = N * schottky g0 g1 Δ T) ∧
    (∀ (T : ℝ) (p : (Fin N → Fin g0 ⊕ Fin g1) → ℝ),
      (IsEquilibrium (crystalEnergy N (levelEnergy g0 g1 E0 Δ)) p
          ∧ meanEnergy (crystalEnergy N (levelEnergy g0 g1 E0 Δ)) p
            = N * (E0 + Δ * share g0 g1 Δ T))
        ↔ ∀ σ, p σ = ∏ i, levelState g0 g1 (share g0 g1 Δ T) (σ i)) :=
  ⟨fun _ hT U => crystal_hasTemperature_iff hN hg0 hg1 E0 hΔ hT U,
    fun _ hT c => crystal_hasHeatCapacity_iff hN hg0 hg1 E0 hΔ hT c,
    fun T p => crystal_equilibrium_iff hg0 hg1 E0 Δ T p⟩

/-- **M-0075, the peak.** For degeneracies `g0, g1 ≥ 1` and a gap `Δ > 0` the Schottky function
has exactly one maximum `Ts` over `T > 0`; `0 < Ts < Δ / 2`; it rises strictly on `(0, Ts]` and
falls strictly on `[Ts, ∞)`; `x(Ts) = 1 / 2 - Ts / Δ`; for `g0 < g1`, `Ts < Δ / log (g1 / g0)`; and
it tends to zero as `T → 0+` and as `T → ∞`. -/
theorem M0075_peak {g0 g1 : ℕ} (hg0 : 0 < g0) (hg1 : 0 < g1) {Δ : ℝ} (hΔ : 0 < Δ) :
    (∃ Ts : ℝ, 0 < Ts ∧ Ts < Δ / 2 ∧
      StrictMonoOn (schottky g0 g1 Δ) (Ioc 0 Ts) ∧
      StrictAntiOn (schottky g0 g1 Δ) (Ici Ts) ∧
      (∀ T : ℝ, 0 < T → T ≠ Ts → schottky g0 g1 Δ T < schottky g0 g1 Δ Ts) ∧
      share g0 g1 Δ Ts = 1 / 2 - Ts / Δ ∧
      (g0 < g1 → Ts < Δ / Real.log ((g1 : ℝ) / (g0 : ℝ)))) ∧
    Tendsto (schottky g0 g1 Δ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (schottky g0 g1 Δ) atTop (𝓝 0) := by
  have ha : (0 : ℝ) < g0 := by exact_mod_cast hg0
  have hb : (0 : ℝ) < g1 := by exact_mod_cast hg1
  obtain ⟨Ts, h1, h2, h3, h4, h5, h6, h7⟩ := schottky_peak ha hb hΔ
  exact ⟨⟨Ts, h1, h2, h3, h4, h5, h6, fun h => h7 (by exact_mod_cast h)⟩,
    tendsto_schottky_zero ha hb hΔ, tendsto_schottky_atTop ha hb Δ⟩

/-- **M-0075.** A crystal holding `N ≥ 1` ions (or defects), each with a two-level spectrum (`g0`
states at `E0`, `g1` states at `E0 + Δ`, `Δ > 0`), has at every temperature `T > 0` a heat
capacity, and that heat capacity has exactly one peak: there are a function `C` and a temperature
`Ts` with

* `c` is the heat capacity at `T > 0` exactly when `c = C T`, and
  `C T = N Δ² x(T) (1 - x(T)) / T²`;
* `0 < Ts < Δ / 2`, `C` rises strictly on `(0, Ts]` and falls strictly on `[Ts, ∞)`, so
  `C T < C Ts` for every other `T > 0`;
* `x(Ts) = 1 / 2 - Ts / Δ`, and for `g0 < g1`, `Ts < Δ / log (g1 / g0)`;
* `C` tends to zero as `T → 0+` and as `T → ∞`. -/
theorem M0075 {N g0 g1 : ℕ} (hN : 0 < N) (hg0 : 0 < g0) (hg1 : 0 < g1) (E0 : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) :
    ∃ (C : ℝ → ℝ) (Ts : ℝ),
      (∀ T : ℝ, 0 < T → ∀ c : ℝ,
        HasHeatCapacity (crystalEnergy N (levelEnergy g0 g1 E0 Δ)) T c ↔ c = C T) ∧
      (∀ T : ℝ, C T = N * (Δ ^ 2 * share g0 g1 Δ T * (1 - share g0 g1 Δ T) / T ^ 2)) ∧
      0 < Ts ∧ Ts < Δ / 2 ∧
      StrictMonoOn C (Ioc 0 Ts) ∧ StrictAntiOn C (Ici Ts) ∧
      (∀ T : ℝ, 0 < T → T ≠ Ts → C T < C Ts) ∧
      share g0 g1 Δ Ts = 1 / 2 - Ts / Δ ∧
      (g0 < g1 → Ts < Δ / Real.log ((g1 : ℝ) / (g0 : ℝ))) ∧
      Tendsto C (𝓝[>] 0) (𝓝 0) ∧ Tendsto C atTop (𝓝 0) := by
  have hν : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨⟨Ts, h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩ := M0075_peak hg0 hg1 hΔ
  refine ⟨fun T => N * schottky g0 g1 Δ T, Ts,
    fun T hT c => crystal_hasHeatCapacity_iff hN hg0 hg1 E0 hΔ hT.ne' c, fun T => rfl, h1, h2,
    fun T1 hT1 T2 hT2 h12 => mul_lt_mul_of_pos_left (h3 hT1 hT2 h12) hν,
    fun T1 hT1 T2 hT2 h12 => mul_lt_mul_of_pos_left (h4 hT1 hT2 h12) hν,
    fun T hT hne => mul_lt_mul_of_pos_left (h5 T hT hne) hν, h6, h7, ?_, ?_⟩
  · have h := h8.const_mul (N : ℝ)
    rw [mul_zero] at h
    exact h
  · have h := h9.const_mul (N : ℝ)
    rw [mul_zero] at h
    exact h

end

end W52_M0075

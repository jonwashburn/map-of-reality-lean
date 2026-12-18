import Mathlib

/-!
# W48_T0136: negative absolute temperatures

Catalog statement, verbatim:

  "Derive negative absolute temperatures in systems whose energy spectrum is bounded above."

Everything below is mathematics about one object: a set of states `Ω` with a reference measure
`μ` and an energy function `E : Ω → ℝ`. No dynamics, no posting rule, no model of a bath, no
limit of many cells and no order of limits is used anywhere.

## Setting (definitions)

* `Ω` is any measurable space (the states) and `μ` is any measure on it (the a priori weights):
  counting measure for a system with discrete levels, each level counted as many times as it
  occurs; phase volume for a classical system. `μ` may be infinite.
* `E : Ω → ℝ` is the energy. "Energy spectrum bounded above" is `∀ᵐ x ∂μ, E x ≤ M`.
* `IsState μ E p`: `p` is a probability density against `μ` with finite mean energy and finite
  entropy. `energy μ E p = ∫ E p dμ` and `entropy μ p = -∫ p log p dμ` (units of the Boltzmann
  constant). For equal weights on a set of measure `W` this entropy is `log W`
  (`entropy_indicator`), the counting entropy of Boltzmann.
* `IsEquilibrium μ E p`: the criterion of Gibbs, largest entropy among all states of the same
  energy.
* `eqEntropy μ E u`: the thermodynamic entropy `S(u)`, the supremum of the entropy over all states
  of energy `u`.
* `HasTemperature μ E u T`: the thermodynamic definition of absolute temperature,
  `1 / T = dS / dU` at the energy `u`, that is `T ≠ 0` and `HasDerivAt (eqEntropy μ E) T⁻¹ u`.
* `Admissible μ E β`: the weights `exp (-β E)` have finite total mass (finite partition function
  `partitionFn μ E β`). `gibbsDensity μ E β` is the name of the density `exp (-β E) / Z β`, and
  `Thermal μ E β` says that it also has finite mean energy.

The exponential weights are not used in the definitions of state, equilibrium, entropy or
temperature. That equilibrium states have the exponential form, and that the number `β` in it is
the slope `dS / dU`, are theorems: `entropy_le`, `ae_eq_gibbsDensity_of_entropy_eq`,
`IsEquilibrium.ae_eq_gibbsDensity`, `hasDerivAt_eqEntropy`.

## Main results

1. `negative_temperature` (the catalog statement in general form). Hypotheses: `E` is almost
   everywhere measurable, bounded above, not almost everywhere constant, and the partition
   function is finite at some `β₀`. Then for every `T < 0` with `1 / T < β₀`: the exponential
   density at `β = 1 / T` is an equilibrium state; every equilibrium state of its energy is almost
   everywhere equal to it; at that energy the absolute temperature `(dS / dU)⁻¹` is `T`; and the
   populations are inverted (larger density exactly on states of higher energy).
2. `negative_temperature_of_isFiniteMeasure`: on a finite reference measure every `T < 0` occurs
   (`β₀ = 0`). `negative_temperature_of_finite`: for a system with finitely many states and two
   different energy values there is nothing further to assume.
3. `neg_temperature_energy_iff`: when there is also a state at some positive parameter, the
   energies carrying a negative temperature are exactly those strictly above the equal-weights
   energy and strictly below the top of the spectrum. `neg_temperature_iff_energy_gt` and
   `pos_temperature_iff_energy_lt`: the temperature at the energy of an exponential density is
   negative exactly above the equal-weights energy and positive exactly below it;
   `not_hasTemperature_gibbsEnergy_zero`: at the equal-weights energy there is no finite
   temperature.
4. Why each hypothesis is there.
   * Bounded above: `admissible_of_le` is the step that uses it. For discrete systems it is also
     necessary: `bddAbove_of_admissible_count`, `not_admissible_count_of_not_bddAbove`,
     `finite_setOf_le_of_admissible_count`, `exists_max_of_admissible_count`, and the criterion
     `negative_parameter_criterion_count`. Example `admissible_nat_iff`: the levels `0, 1, 2, ...`
     have states exactly at positive parameters.
   * Finite partition function at some `β₀`: it is contained in the conclusion, so it cannot be
     dropped, and it does not follow from the upper bound: `not_admissible_accumulating` (levels
     `-1 / (n + 1)`, bounded above and below, no state at any parameter). On a finite measure it is
     automatic (`admissible_zero`). Example `admissible_neg_nat_iff`: the levels `0, -1, -2, ...`
     have states exactly at negative parameters, so an infinite system can have negative
     temperatures only.
   * Not constant: with a single energy value the energy cannot vary and `dS / dU` has no meaning.
   * `isFiniteMeasure_of_admissible_neg_pos`: states at both signs force a finite reference
     measure.
5. `gibbsEnergy_strictAnti`, `gibbsEnergy_sign`, `gibbsEntropy_chord`, `gibbsEntropy_lt_of_neg`:
   energy falls as `β` rises; on the negative branch more energy means less entropy.
6. Systems in contact: `gibbsDensity_prod`, `gibbsEnergy_prod`, `joint_equilibrium_ae_eq_prod`
   (the joint equilibrium of two systems is the product of their exponential densities at one
   common `β`), and `energy_flow_of_contact` (energy goes from the smaller `β` to the larger, so a
   system at negative temperature gives energy to every system at positive temperature).

## The earlier conditional note, clause by clause

The earlier derivation used a counter with a ceiling beside `K` two-level cells under a posting
rule. Its statements are recovered here as corollaries of the general theorems, with none of its
granted clauses.

* "weights `x ^ m` over the sum of `x ^ j`, `x = u / (1 - u)`": `ladder_gibbsDensity`,
  `twoLevel_filling`, `ladder_gibbsDensity_of_filling`.
* "falls with the level below half filling, even at half filling, rises above it":
  `ladder_gibbsDensity_lt_iff`, `gibbsDensity_lt_iff_of_pos`, `twoLevel_parameter_sign`.
* "`T > 0` exactly below half filling and no positive `T` at or above it": `ladder_temperature`.
* "for cells holding `0` to `c` units the one constant `β` is positive, zero or negative exactly
  when the filling is below, at or above `c / 2`": `ladder_sign`.
* "one constant for a cell or a whole body": `gibbsDensity_prod`, `joint_equilibrium_ae_eq_prod`.
* Granted "each posting is drawn independently, no account favoured", "a refused posting counts
  as a hold", "symmetric connecting set of pairs": no dynamics is used; equilibrium is the largest
  entropy at fixed energy.
* Granted "the unit is read as energy": `E` is an arbitrary real function here.
* Granted "the limit of long time before the limit of many cells", "the limit of many cells at
  fixed filling": no limit is taken; all statements are exact for the given system.
* Granted "the ceiling `D ≥ 1` is a typed rule", "the bounded ladder is for two-level cells":
  the theorems hold for every measurable energy bounded above on every measure space; the ladder
  with any `c ≥ 1` is one example.
* `choose_succ_lt_iff`, `log_choose_succ_sub`: for `N` two-level cells the counting entropy
  `log (N choose n)` falls with `n` exactly above half filling, and its step equals the parameter
  `log ((1 - u) / u)` of the exponential weights at the filling `u = (n + 1) / (N + 1)`.

## Scope

States are probability densities against the reference measure: populations of the levels of a
discrete spectrum, or phase-space densities. Density operators with terms off the diagonal in the
energy basis are not treated. Temperature is the derivative of the largest-entropy function
`eqEntropy`; it is computed here at the energies of exponential densities with `β` interior to the
admissible range, which for energy bounded above is every `β` strictly below an admissible one.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace W48_T0136

noncomputable section

/-! ## 1. Definitions -/

/-- The Boltzmann weights `exp (-β E)` have finite total mass against the reference measure: the
partition function at the parameter `β` is finite. -/
def Admissible {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) (β : ℝ) : Prop :=
  Integrable (fun x => Real.exp (-β * E x)) μ

/-- The partition function `Z β = ∫ exp (-β E) dμ`. -/
def partitionFn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) (β : ℝ) : ℝ :=
  ∫ x, Real.exp (-β * E x) ∂μ

/-- The exponential density `exp (-β E) / Z β` against the reference measure. -/
def gibbsDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) (β : ℝ) (x : Ω) : ℝ :=
  Real.exp (-β * E x) / partitionFn μ E β

/-- A statistical state of the system: a probability density `p` against the reference measure
with finite mean energy and finite entropy. -/
def IsState {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) (p : Ω → ℝ) : Prop :=
  (∀ᵐ x ∂μ, 0 ≤ p x) ∧ Integrable p μ ∧ ∫ x, p x ∂μ = 1 ∧
    Integrable (fun x => E x * p x) μ ∧ Integrable (fun x => p x * Real.log (p x)) μ

/-- Mean energy of a density. -/
def energy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) (p : Ω → ℝ) : ℝ :=
  ∫ x, E x * p x ∂μ

/-- Statistical entropy of a density against the reference measure, `-∫ p log p dμ`
(in units of the Boltzmann constant). -/
def entropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ) : ℝ :=
  -∫ x, p x * Real.log (p x) ∂μ

/-- The partition function at `β` is finite and the exponential density has finite mean energy. -/
def Thermal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) (β : ℝ) : Prop :=
  Admissible μ E β ∧ Integrable (fun x => E x * Real.exp (-β * E x)) μ

/-- Mean energy of the exponential density at `β`. -/
def gibbsEnergy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) (β : ℝ) : ℝ :=
  energy μ E (gibbsDensity μ E β)

/-- Entropy of the exponential density at `β`. -/
def gibbsEntropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) (β : ℝ) : ℝ :=
  entropy μ (gibbsDensity μ E β)

/-- Thermodynamic equilibrium (the criterion of Gibbs): a state whose entropy is largest among all
states of the same energy. -/
def IsEquilibrium {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) (p : Ω → ℝ) : Prop :=
  IsState μ E p ∧ ∀ q, IsState μ E q → energy μ E q = energy μ E p → entropy μ q ≤ entropy μ p

/-- The thermodynamic entropy as a function of the energy: the largest entropy of a state of
mean energy `u`. -/
def eqEntropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) (u : ℝ) : ℝ :=
  sSup {s | ∃ p, IsState μ E p ∧ energy μ E p = u ∧ entropy μ p = s}

/-- The system has absolute temperature `T` at the energy `u`: the thermodynamic definition
`1 / T = dS / dU`. -/
def HasTemperature {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) (u T : ℝ) : Prop :=
  T ≠ 0 ∧ HasDerivAt (eqEntropy μ E) T⁻¹ u

/-! ## 2. The exponential density -/

/-- A state can only exist on a nonzero reference measure. -/
theorem IsState.measure_ne_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {p : Ω → ℝ} (hp : IsState μ E p) : μ ≠ 0 := by
  intro h0
  have h1 : ∫ x, p x ∂μ = 1 := hp.2.2.1
  rw [h0, integral_zero_measure] at h1
  exact zero_ne_one h1

/-- The partition function is positive. -/
theorem partitionFn_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ} {β : ℝ}
    (hμ : μ ≠ 0) (hβ : Admissible μ E β) : 0 < partitionFn μ E β :=
  integral_exp_pos (hμ := ⟨hμ⟩) hβ

/-- The exponential density is positive. -/
theorem gibbsDensity_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ} {β : ℝ}
    (hμ : μ ≠ 0) (hβ : Admissible μ E β) (x : Ω) : 0 < gibbsDensity μ E β x :=
  div_pos (Real.exp_pos _) (partitionFn_pos hμ hβ)

/-- Logarithm of the exponential density. -/
theorem log_gibbsDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ} {β : ℝ}
    (hμ : μ ≠ 0) (hβ : Admissible μ E β) (x : Ω) :
    Real.log (gibbsDensity μ E β x) = -β * E x - Real.log (partitionFn μ E β) := by
  unfold gibbsDensity
  rw [Real.log_div (Real.exp_ne_zero _) (partitionFn_pos hμ hβ).ne', Real.log_exp]

/-- The exponential density is integrable. -/
theorem integrable_gibbsDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {β : ℝ} (hβ : Admissible μ E β) : Integrable (gibbsDensity μ E β) μ :=
  hβ.div_const (partitionFn μ E β)

/-- The exponential density has total mass one. -/
theorem integral_gibbsDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ} {β : ℝ}
    (hμ : μ ≠ 0) (hβ : Admissible μ E β) : ∫ x, gibbsDensity μ E β x ∂μ = 1 := by
  unfold gibbsDensity
  rw [integral_div]
  exact div_self (partitionFn_pos hμ hβ).ne'

/-- The energy integrand of the exponential density is integrable. -/
theorem integrable_energy_gibbsDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} {β : ℝ} (hβ : Thermal μ E β) :
    Integrable (fun x => E x * gibbsDensity μ E β x) μ := by
  have h := hβ.2.div_const (partitionFn μ E β)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [gibbsDensity]
  ring

/-- The exponential density is a state. -/
theorem isState_gibbsDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ} {β : ℝ}
    (hμ : μ ≠ 0) (hβ : Thermal μ E β) : IsState μ E (gibbsDensity μ E β) := by
  refine ⟨ae_of_all _ fun x => (gibbsDensity_pos hμ hβ.1 x).le, integrable_gibbsDensity hβ.1,
    integral_gibbsDensity hμ hβ.1, integrable_energy_gibbsDensity hβ, ?_⟩
  have h : Integrable (fun x => -β * (E x * gibbsDensity μ E β x)
      - Real.log (partitionFn μ E β) * gibbsDensity μ E β x) μ :=
    ((integrable_energy_gibbsDensity hβ).const_mul (-β)).sub
      ((integrable_gibbsDensity hβ.1).const_mul _)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [log_gibbsDensity hμ hβ.1]
  ring

/-- Entropy of the exponential density: `S = β U + log Z`. -/
theorem gibbsEntropy_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ} {β : ℝ}
    (hμ : μ ≠ 0) (hβ : Thermal μ E β) :
    gibbsEntropy μ E β = β * gibbsEnergy μ E β + Real.log (partitionFn μ E β) := by
  have h1 : ∫ x, gibbsDensity μ E β x * Real.log (gibbsDensity μ E β x) ∂μ
      = ∫ x, (-β * (E x * gibbsDensity μ E β x)
          - Real.log (partitionFn μ E β) * gibbsDensity μ E β x) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [log_gibbsDensity hμ hβ.1]
    ring
  unfold gibbsEntropy entropy
  rw [h1, integral_sub ((integrable_energy_gibbsDensity hβ).const_mul (-β))
    ((integrable_gibbsDensity hβ.1).const_mul _), integral_const_mul, integral_const_mul,
    integral_gibbsDensity hμ hβ.1]
  simp only [gibbsEnergy, energy]
  ring

/-! ## 3. The entropy inequality: the exponential form is derived -/

/-- The elementary inequality behind the entropy bound. -/
theorem mul_log_sub_le (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p := by
  rcases hp.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp only [zero_mul, sub_zero]
    exact hq.le
  · have h1 : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (div_pos hq hpos)
    rw [Real.log_div hq.ne' hpos.ne'] at h1
    have h2 : p * (Real.log q - Real.log p) ≤ p * (q / p - 1) :=
      mul_le_mul_of_nonneg_left h1 hpos.le
    have h3 : p * (q / p - 1) = q - p := by
      field_simp
    linarith

/-- Equality in the elementary inequality forces `p = q`. -/
theorem eq_of_mul_log_sub_eq (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q)
    (h : p * (Real.log q - Real.log p) = q - p) : p = q := by
  rcases hp.eq_or_lt with h0 | hpos
  · rw [← h0] at h
    simp only [zero_mul, sub_zero] at h
    linarith
  · by_contra hne
    have hne' : q / p ≠ 1 := by
      intro h1
      rw [div_eq_one_iff_eq hpos.ne'] at h1
      exact hne h1.symm
    have h1 : Real.log (q / p) < q / p - 1 := Real.log_lt_sub_one_of_pos (div_pos hq hpos) hne'
    rw [Real.log_div hq.ne' hpos.ne'] at h1
    have h2 : p * (Real.log q - Real.log p) < p * (q / p - 1) :=
      mul_lt_mul_of_pos_left h1 hpos
    have h3 : p * (q / p - 1) = q - p := by
      field_simp
    linarith

/-- **Entropy inequality.** For every state `p` and every parameter `β` with finite partition
function, `S(p) ≤ β U(p) + log Z(β)`. No exponential form is assumed for `p`. -/
theorem entropy_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ} {β : ℝ}
    {p : Ω → ℝ} (hβ : Admissible μ E β) (hp : IsState μ E p) :
    entropy μ p ≤ β * energy μ E p + Real.log (partitionFn μ E β) := by
  have hμ : μ ≠ 0 := hp.measure_ne_zero
  obtain ⟨hp0, hpi, hp1, hEp, hpl⟩ := hp
  have hq : Integrable (gibbsDensity μ E β) μ := integrable_gibbsDensity hβ
  have hle : ∫ x, (-β * (E x * p x) - Real.log (partitionFn μ E β) * p x
      - p x * Real.log (p x)) ∂μ ≤ ∫ x, (gibbsDensity μ E β x - p x) ∂μ := by
    refine integral_mono_ae (((hEp.const_mul (-β)).sub (hpi.const_mul _)).sub hpl)
      (hq.sub hpi) ?_
    filter_upwards [hp0] with x hx
    have h := mul_log_sub_le (p x) (gibbsDensity μ E β x) hx (gibbsDensity_pos hμ hβ x)
    rw [log_gibbsDensity hμ hβ] at h
    linarith
  have h1 : ∫ x, (gibbsDensity μ E β x - p x) ∂μ = 0 := by
    rw [integral_sub hq hpi, integral_gibbsDensity hμ hβ, hp1, sub_self]
  have hA : Integrable (fun x => -β * (E x * p x)) μ := hEp.const_mul (-β)
  have hB : Integrable (fun x => Real.log (partitionFn μ E β) * p x) μ := hpi.const_mul _
  have hAB : Integrable (fun x => -β * (E x * p x) - Real.log (partitionFn μ E β) * p x) μ :=
    hA.sub hB
  have h2 : ∫ x, (-β * (E x * p x) - Real.log (partitionFn μ E β) * p x
      - p x * Real.log (p x)) ∂μ
      = -β * energy μ E p - Real.log (partitionFn μ E β) + entropy μ p := by
    rw [integral_sub hAB hpl, integral_sub hA hB, integral_const_mul, integral_const_mul, hp1]
    simp only [energy, entropy]
    ring
  linarith

/-- **Equality case.** A state that attains the entropy bound at `β` is almost everywhere the
exponential density at `β`. -/
theorem ae_eq_gibbsDensity_of_entropy_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} {β : ℝ} {p : Ω → ℝ} (hβ : Admissible μ E β) (hp : IsState μ E p)
    (heq : entropy μ p = β * energy μ E p + Real.log (partitionFn μ E β)) :
    p =ᵐ[μ] gibbsDensity μ E β := by
  have hμ : μ ≠ 0 := hp.measure_ne_zero
  obtain ⟨hp0, hpi, hp1, hEp, hpl⟩ := hp
  have hq : Integrable (gibbsDensity μ E β) μ := integrable_gibbsDensity hβ
  have hnn : 0 ≤ᵐ[μ] fun x => (gibbsDensity μ E β x - p x)
      - (-β * (E x * p x) - Real.log (partitionFn μ E β) * p x - p x * Real.log (p x)) := by
    filter_upwards [hp0] with x hx
    have h := mul_log_sub_le (p x) (gibbsDensity μ E β x) hx (gibbsDensity_pos hμ hβ x)
    rw [log_gibbsDensity hμ hβ] at h
    simp only [Pi.zero_apply]
    linarith
  have hA : Integrable (fun x => -β * (E x * p x)) μ := hEp.const_mul (-β)
  have hB : Integrable (fun x => Real.log (partitionFn μ E β) * p x) μ := hpi.const_mul _
  have hAB : Integrable (fun x => -β * (E x * p x) - Real.log (partitionFn μ E β) * p x) μ :=
    hA.sub hB
  have hABC : Integrable (fun x => -β * (E x * p x) - Real.log (partitionFn μ E β) * p x
      - p x * Real.log (p x)) μ := hAB.sub hpl
  have hqp : Integrable (fun x => gibbsDensity μ E β x - p x) μ := hq.sub hpi
  have hzero : ∫ x, ((gibbsDensity μ E β x - p x)
      - (-β * (E x * p x) - Real.log (partitionFn μ E β) * p x - p x * Real.log (p x))) ∂μ
      = 0 := by
    rw [integral_sub hqp hABC, integral_sub hq hpi, integral_gibbsDensity hμ hβ, hp1,
      integral_sub hAB hpl, integral_sub hA hB, integral_const_mul, integral_const_mul, hp1]
    simp only [energy, entropy] at heq
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (hqp.sub hABC)).mp hzero
  filter_upwards [hae, hp0] with x hx hx0
  simp only [Pi.zero_apply] at hx
  refine eq_of_mul_log_sub_eq (p x) (gibbsDensity μ E β x) hx0 (gibbsDensity_pos hμ hβ x) ?_
  rw [log_gibbsDensity hμ hβ]
  linarith

/-- A state that is almost everywhere the exponential density attains the entropy bound. -/
theorem entropy_eq_of_ae_eq_gibbsDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} {β : ℝ} {p : Ω → ℝ} (hβ : Thermal μ E β) (hp : IsState μ E p)
    (hpq : p =ᵐ[μ] gibbsDensity μ E β) :
    entropy μ p = β * energy μ E p + Real.log (partitionFn μ E β) := by
  have hμ : μ ≠ 0 := hp.measure_ne_zero
  have h1 : entropy μ p = gibbsEntropy μ E β := by
    unfold gibbsEntropy entropy
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hpq] with x hx
    rw [hx]
  have h2 : energy μ E p = gibbsEnergy μ E β := by
    unfold gibbsEnergy energy
    refine integral_congr_ae ?_
    filter_upwards [hpq] with x hx
    rw [hx]
  rw [h1, h2, gibbsEntropy_eq hμ hβ]

/-! ## 4. Equilibrium states are exponential -/

/-- The exponential density is an equilibrium state: it has the largest entropy among all states
of its energy. -/
theorem isEquilibrium_gibbsDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {β : ℝ} (hμ : μ ≠ 0) (hβ : Thermal μ E β) : IsEquilibrium μ E (gibbsDensity μ E β) := by
  refine ⟨isState_gibbsDensity hμ hβ, fun q hq hE => ?_⟩
  have h1 := entropy_le hβ.1 hq
  have h2 := gibbsEntropy_eq hμ hβ
  simp only [gibbsEntropy, gibbsEnergy] at h2
  rw [hE] at h1
  linarith

/-- Uniqueness: a state with the energy of the exponential density at `β` and at least its entropy
is almost everywhere that density. -/
theorem ae_eq_gibbsDensity_of_entropy_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} {β : ℝ} {p : Ω → ℝ} (hβ : Thermal μ E β) (hp : IsState μ E p)
    (hE : energy μ E p = gibbsEnergy μ E β) (hS : gibbsEntropy μ E β ≤ entropy μ p) :
    p =ᵐ[μ] gibbsDensity μ E β := by
  have hμ : μ ≠ 0 := hp.measure_ne_zero
  have h1 := entropy_le hβ.1 hp
  have h2 := gibbsEntropy_eq hμ hβ
  refine ae_eq_gibbsDensity_of_entropy_eq hβ.1 hp ?_
  rw [hE] at h1 ⊢
  linarith

/-- Every equilibrium state whose energy is the energy of an exponential density is almost
everywhere that exponential density. The Boltzmann form of equilibrium is a theorem here. -/
theorem IsEquilibrium.ae_eq_gibbsDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} {β : ℝ} {p : Ω → ℝ} (hβ : Thermal μ E β) (hp : IsEquilibrium μ E p)
    (hE : energy μ E p = gibbsEnergy μ E β) : p =ᵐ[μ] gibbsDensity μ E β := by
  have hμ : μ ≠ 0 := hp.1.measure_ne_zero
  refine ae_eq_gibbsDensity_of_entropy_ge hβ hp.1 hE ?_
  exact hp.2 (gibbsDensity μ E β) (isState_gibbsDensity hμ hβ) hE.symm

/-- The thermodynamic entropy at the energy of the exponential density is `β U + log Z`. -/
theorem eqEntropy_gibbsEnergy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {β : ℝ} (hμ : μ ≠ 0) (hβ : Thermal μ E β) :
    eqEntropy μ E (gibbsEnergy μ E β)
      = β * gibbsEnergy μ E β + Real.log (partitionFn μ E β) := by
  unfold eqEntropy
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · exact ⟨gibbsDensity μ E β, isState_gibbsDensity hμ hβ, rfl, gibbsEntropy_eq hμ hβ⟩
  · rintro s ⟨p, hp, hE, rfl⟩
    have h1 := entropy_le hβ.1 hp
    rw [hE] at h1
    exact h1

/-! ## 5. Energy falls as `β` rises -/

/-- Chord inequality between two exponential densities. -/
theorem gibbs_chord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ} {a b : ℝ}
    (hμ : μ ≠ 0) (ha : Thermal μ E a) (hb : Admissible μ E b) :
    a * gibbsEnergy μ E a + Real.log (partitionFn μ E a)
      ≤ b * gibbsEnergy μ E a + Real.log (partitionFn μ E b) := by
  have h1 := entropy_le hb (isState_gibbsDensity hμ ha)
  have h2 := gibbsEntropy_eq hμ ha
  simp only [gibbsEntropy, gibbsEnergy] at h2 ⊢
  linarith

/-- The energy of the exponential density does not increase with `β`. -/
theorem gibbsEnergy_antitone {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {a b : ℝ} (hμ : μ ≠ 0) (ha : Thermal μ E a) (hb : Thermal μ E b) (hab : a ≤ b) :
    gibbsEnergy μ E b ≤ gibbsEnergy μ E a := by
  rcases hab.eq_or_lt with h | h
  · rw [h]
  · have h1 := gibbs_chord hμ ha hb.1
    have h2 := gibbs_chord hμ hb ha.1
    nlinarith

/-- If two exponential densities at different parameters have the same energy, the energy function
is almost everywhere constant. -/
theorem ae_const_of_gibbsEnergy_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {a b : ℝ} (hμ : μ ≠ 0) (ha : Thermal μ E a) (hb : Thermal μ E b) (hab : a < b)
    (hU : gibbsEnergy μ E a = gibbsEnergy μ E b) : ∃ c, ∀ᵐ x ∂μ, E x = c := by
  have h1 := gibbs_chord hμ ha hb.1
  have h2 := gibbs_chord hμ hb ha.1
  have h3 := gibbsEntropy_eq hμ ha
  have hpa := isState_gibbsDensity hμ ha
  have hae : gibbsDensity μ E a =ᵐ[μ] gibbsDensity μ E b := by
    refine ae_eq_gibbsDensity_of_entropy_eq hb.1 hpa ?_
    simp only [gibbsEntropy, gibbsEnergy] at h3 h1 h2 hU ⊢
    rw [← hU] at h2
    linarith
  refine ⟨(Real.log (partitionFn μ E a) - Real.log (partitionFn μ E b)) / (b - a), ?_⟩
  filter_upwards [hae] with x hx
  have h4 := congrArg Real.log hx
  rw [log_gibbsDensity hμ ha.1, log_gibbsDensity hμ hb.1] at h4
  have h5 : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [eq_div_iff h5]
  linarith

/-- For a system with more than one energy value, the energy of the exponential density is
strictly decreasing in `β`. -/
theorem gibbsEnergy_strictAnti {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {a b : ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (ha : Thermal μ E a) (hb : Thermal μ E b)
    (hab : a < b) : gibbsEnergy μ E b < gibbsEnergy μ E a := by
  have hμ : μ ≠ 0 := by
    intro h0
    refine hnc ⟨0, ?_⟩
    rw [h0]
    exact ae_zero.symm ▸ Filter.eventually_bot
  refine lt_of_le_of_ne (gibbsEnergy_antitone hμ ha hb hab.le) fun hU => ?_
  exact hnc (ae_const_of_gibbsEnergy_eq hμ ha hb hab hU.symm)

/-! ## 6. Which parameters carry a state: the role of the upper bound -/

/-- A system with more than one energy value lives on a nonzero reference measure. -/
theorem measure_ne_zero_of_not_ae_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) : μ ≠ 0 := by
  intro h0
  refine hnc ⟨0, ?_⟩
  rw [h0]
  exact ae_zero.symm ▸ Filter.eventually_bot

/-- The set of parameters with finite partition function, read through `t = -β`. -/
theorem neg_mem_interior_integrableExpSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} {β : ℝ} (hβ : β ∈ interior {b | Admissible μ E b}) :
    -β ∈ interior (integrableExpSet E μ) := by
  have h : {b | Admissible μ E b} = (Homeomorph.neg ℝ) ⁻¹' (integrableExpSet E μ) := rfl
  rw [h, ← (Homeomorph.neg ℝ).preimage_interior] at hβ
  exact hβ

/-- Inside the open range of parameters the exponential density has finite mean energy. -/
theorem thermal_of_mem_interior {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {β : ℝ} (hβ : β ∈ interior {b | Admissible μ E b}) : Thermal μ E β := by
  have hadm : β ∈ {b | Admissible μ E b} := interior_subset hβ
  refine ⟨hadm, ?_⟩
  have h := integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (neg_mem_interior_integrableExpSet hβ) 1
  simpa only [pow_one] using h

/-- **Energy bounded above: the range of parameters is closed downward.** If the energy is
bounded above and the partition function is finite at `β₀`, it is finite at every `b ≤ β₀`. -/
theorem admissible_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {M β₀ b : ℝ} (hE : AEMeasurable E μ) (hM : ∀ᵐ x ∂μ, E x ≤ M) (h0 : Admissible μ E β₀)
    (hb : b ≤ β₀) : Admissible μ E b := by
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (-b * E x)) μ :=
    (Real.measurable_exp.comp_aemeasurable (hE.const_mul (-b))).aestronglyMeasurable
  refine Integrable.mono' (h0.const_mul (Real.exp ((β₀ - b) * M))) hmeas ?_
  filter_upwards [hM] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : Real.exp (-b * E x) = Real.exp ((β₀ - b) * E x) * Real.exp (-β₀ * E x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp ((β₀ - b) * E x) ≤ Real.exp ((β₀ - b) * M) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb))
  rw [h1]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- With energy bounded above, every parameter strictly below an admissible one is interior to
the range. -/
theorem mem_interior_of_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {M β₀ β : ℝ} (hE : AEMeasurable E μ) (hM : ∀ᵐ x ∂μ, E x ≤ M) (h0 : Admissible μ E β₀)
    (hβ : β < β₀) : β ∈ interior {b | Admissible μ E b} :=
  mem_interior.mpr ⟨Iio β₀, fun _ hb => admissible_of_le hE hM h0 (le_of_lt hb), isOpen_Iio, hβ⟩

/-- On a finite reference measure the parameter `β = 0` (equal weights) is admissible. -/
theorem admissible_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : Ω → ℝ) : Admissible μ E 0 := by
  unfold Admissible
  simp only [neg_zero, zero_mul, Real.exp_zero]
  exact integrable_const 1

/-- A system with states at a negative and at a positive parameter has a finite reference
measure. -/
theorem isFiniteMeasure_of_admissible_neg_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} {a b : ℝ} (ha : a < 0) (hb : 0 < b) (h1 : Admissible μ E a)
    (h2 : Admissible μ E b) : IsFiniteMeasure μ := by
  have h : Integrable (fun x => Real.exp (0 * E x)) μ :=
    integrable_exp_mul_of_le_of_le h2 h1 (by linarith) (by linarith)
  simp only [zero_mul, Real.exp_zero] at h
  exact (integrable_const_iff.mp h).resolve_left one_ne_zero

/-- Markov bound: a negative parameter with finite partition function leaves only finite mass
above every energy level. -/
theorem measure_ge_lt_top_of_admissible {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} {β : ℝ} (hβ : β < 0) (h : Admissible μ E β) (c : ℝ) :
    μ {x | c ≤ E x} < ∞ := by
  have h1 := h.measure_norm_ge_lt_top (Real.exp_pos (-β * c))
  refine lt_of_le_of_lt (measure_mono fun x hx => ?_) h1
  simp only [mem_setOf_eq] at hx ⊢
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (by linarith))

/-- Quantitative Markov bound for a negative parameter. -/
theorem exp_mul_measureReal_le_partitionFn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} {β : ℝ} (hβ : β < 0) (h : Admissible μ E β) (c : ℝ) :
    Real.exp (-β * c) * μ.real {x | c ≤ E x} ≤ partitionFn μ E β := by
  have h1 := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun x => (Real.exp_pos (-β * E x)).le) h (Real.exp (-β * c))
  have h2 : {x | Real.exp (-β * c) ≤ Real.exp (-β * E x)} = {x | c ≤ E x} := by
    ext x
    simp only [mem_setOf_eq, Real.exp_le_exp]
    exact mul_le_mul_iff_of_pos_left (by linarith)
  rw [h2] at h1
  exact h1

/-! ### Discrete systems: the upper bound is necessary -/

/-- **Necessity.** In a discrete system (counting measure) a state at a negative parameter forces
the energies to be bounded above. -/
theorem le_of_admissible_count {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {E : ι → ℝ} {β : ℝ} (hβ : β < 0) (h : Admissible Measure.count E β) (i : ι) :
    E i ≤ Real.log (partitionFn Measure.count E β) / (-β) := by
  have h1 : ∫ x in {i}, Real.exp (-β * E x) ∂Measure.count
      ≤ ∫ x, Real.exp (-β * E x) ∂Measure.count :=
    setIntegral_le_integral h (ae_of_all _ fun x => (Real.exp_pos _).le)
  rw [integral_singleton, measureReal_def, Measure.count_singleton, ENNReal.toReal_one,
    one_smul] at h1
  have h2 : -β * E i ≤ Real.log (partitionFn Measure.count E β) := by
    have h3 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h3
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The same as a bound on the set of energies. -/
theorem bddAbove_of_admissible_count {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {E : ι → ℝ} {β : ℝ} (hβ : β < 0) (h : Admissible Measure.count E β) :
    BddAbove (Set.range E) :=
  ⟨Real.log (partitionFn Measure.count E β) / (-β), by
    rintro _ ⟨i, rfl⟩
    exact le_of_admissible_count hβ h i⟩

/-- If the energies of a discrete system are not bounded above, it has no state at any negative
parameter. -/
theorem not_admissible_count_of_not_bddAbove {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {E : ι → ℝ} {β : ℝ} (hβ : β < 0)
    (hE : ¬ BddAbove (Set.range E)) : ¬ Admissible Measure.count E β :=
  fun h => hE (bddAbove_of_admissible_count hβ h)

/-- In a discrete system with a state at a negative parameter, only finitely many states lie
above any given energy level. -/
theorem finite_setOf_le_of_admissible_count {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {E : ι → ℝ} {β : ℝ} (hβ : β < 0)
    (h : Admissible Measure.count E β) (c : ℝ) : {i | c ≤ E i}.Finite :=
  Measure.count_apply_lt_top.mp (measure_ge_lt_top_of_admissible hβ h c)

/-- In a discrete system with a state at a negative parameter, the top energy level is attained. -/
theorem exists_max_of_admissible_count {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {E : ι → ℝ} {β : ℝ} (hβ : β < 0)
    (h : Admissible Measure.count E β) (j : ι) : ∃ i₀, ∀ i, E i ≤ E i₀ := by
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image {i | E j ≤ E i} E
    (finite_setOf_le_of_admissible_count hβ h (E j)) ⟨j, le_refl (E j)⟩
  refine ⟨a, fun i => ?_⟩
  rcases le_or_gt (E j) (E i) with hi | hi
  · exact hmax i hi
  · exact le_trans hi.le ha

/-- A discrete system with a state at a positive parameter and energies bounded above has
finitely many states. -/
theorem finite_of_bddAbove_of_admissible_count {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {E : ι → ℝ} {b : ℝ} (hb : 0 < b)
    (h : Admissible Measure.count E b) (hE : BddAbove (Set.range E)) : Finite ι := by
  obtain ⟨M, hM⟩ := hE
  have h1 := h.measure_norm_ge_lt_top (Real.exp_pos (-b * M))
  have h2 : {x | Real.exp (-b * M) ≤ ‖Real.exp (-b * E x)‖} = Set.univ := by
    ext x
    simp only [mem_setOf_eq, mem_univ, iff_true]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have h3 : E x ≤ M := hM ⟨x, rfl⟩
    nlinarith
  rw [h2] at h1
  exact Set.finite_univ_iff.mp (Measure.count_apply_lt_top.mp h1)

/-- A discrete system with finitely many states has a finite partition function at every
parameter. -/
theorem admissible_count_of_finite {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Finite ι] (E : ι → ℝ) (β : ℝ) : Admissible Measure.count E β :=
  Integrable.of_finite

/-- **The criterion for discrete systems.** For a discrete system that has a state at some
positive parameter: it has a state at a negative parameter exactly when its energies are bounded
above, exactly when it has finitely many states; and then every real parameter is admissible. -/
theorem negative_parameter_criterion_count {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {E : ι → ℝ} {b : ℝ} (hb : 0 < b)
    (h : Admissible Measure.count E b) :
    ((∃ a < 0, Admissible Measure.count E a) ↔ BddAbove (Set.range E)) ∧
      (BddAbove (Set.range E) ↔ Finite ι) ∧
      (Finite ι → ∀ a, Admissible Measure.count E a) := by
  have hfin : BddAbove (Set.range E) → Finite ι :=
    fun hE => finite_of_bddAbove_of_admissible_count hb h hE
  refine ⟨⟨fun ⟨a, ha, haa⟩ => bddAbove_of_admissible_count ha haa, fun hE => ?_⟩,
    ⟨hfin, fun hF => ?_⟩, fun hF a => ?_⟩
  · haveI := hfin hE
    exact ⟨-1, by norm_num, admissible_count_of_finite E (-1)⟩
  · haveI := hF
    exact (Set.finite_range E).bddAbove
  · haveI := hF
    exact admissible_count_of_finite E a

/-! ## 7. Thermodynamic temperature: `1 / T = dS / dU` -/

/-- Inside the open range of parameters the energy of the exponential density is the derivative of
the logarithm of the partition function. -/
theorem gibbsEnergy_eq_deriv_cgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {β : ℝ} (hβ : β ∈ interior {b | Admissible μ E b}) :
    gibbsEnergy μ E β = deriv (cgf E μ) (-β) := by
  rw [deriv_cgf (neg_mem_interior_integrableExpSet hβ)]
  unfold gibbsEnergy energy gibbsDensity
  simp_rw [← mul_div_assoc]
  rw [integral_div]
  rfl

/-- The energy of the exponential density is continuous on the open range of parameters. -/
theorem continuousOn_gibbsEnergy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) :
    ContinuousOn (gibbsEnergy μ E) (interior {b | Admissible μ E b}) := by
  have h1 : ContinuousOn (deriv (cgf E μ)) (interior (integrableExpSet E μ)) :=
    (analyticOnNhd_cgf.deriv).continuousOn
  have h2 : ContinuousOn (fun b : ℝ => deriv (cgf E μ) (-b)) (interior {b | Admissible μ E b}) :=
    h1.comp continuous_neg.continuousOn fun _ hb => neg_mem_interior_integrableExpSet hb
  exact h2.congr fun _ hb => gibbsEnergy_eq_deriv_cgf hb

/-- **The thermodynamic entropy has slope `β` at the energy of the exponential density at `β`.**
The entropy function `eqEntropy` is defined by maximising over all states; no exponential form
enters its definition. -/
theorem hasDerivAt_eqEntropy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {β : ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (hβ : β ∈ interior {b | Admissible μ E b}) :
    HasDerivAt (eqEntropy μ E) β (gibbsEnergy μ E β) := by
  have hμ : μ ≠ 0 := measure_ne_zero_of_not_ae_const hnc
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior β hβ
  have hsub : Icc (β - min (δ / 2) c) (β + min (δ / 2) c) ⊆ interior {b | Admissible μ E b} := by
    intro b hb
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : min (δ / 2) c ≤ δ / 2 := min_le_left _ _
    constructor <;> linarith [hb.1, hb.2]
  have hεpos : 0 < min (δ / 2) c := lt_min (by linarith) hc
  have hlo : β - min (δ / 2) c ∈ interior {b | Admissible μ E b} :=
    hsub ⟨le_refl _, by linarith⟩
  have hhi : β + min (δ / 2) c ∈ interior {b | Admissible μ E b} :=
    hsub ⟨by linarith, le_refl _⟩
  have hβT : Thermal μ E β := thermal_of_mem_interior hβ
  have h1 : gibbsEnergy μ E (β + min (δ / 2) c) < gibbsEnergy μ E β :=
    gibbsEnergy_strictAnti hnc hβT (thermal_of_mem_interior hhi) (by linarith)
  have h2 : gibbsEnergy μ E β < gibbsEnergy μ E (β - min (δ / 2) c) :=
    gibbsEnergy_strictAnti hnc (thermal_of_mem_interior hlo) hβT (by linarith)
  filter_upwards [Ioo_mem_nhds h1 h2] with u hu
  obtain ⟨b, hb, hbu⟩ := intermediate_value_Icc' (by linarith)
    ((continuousOn_gibbsEnergy μ E).mono hsub) ⟨hu.1.le, hu.2.le⟩
  have hbT : Thermal μ E b := thermal_of_mem_interior (hsub hb)
  have hc1 := gibbs_chord hμ hbT hβT.1
  have hc2 := gibbs_chord hμ hβT hbT.1
  rw [← hbu, eqEntropy_gibbsEnergy hμ hbT, eqEntropy_gibbsEnergy hμ hβT, Real.norm_eq_abs,
    Real.norm_eq_abs, smul_eq_mul]
  have hbβ : |b - β| ≤ c := by
    rw [abs_le]
    have h3 : min (δ / 2) c ≤ c := min_le_right _ _
    constructor <;> linarith [hb.1, hb.2]
  have h4 : |b - β| * |gibbsEnergy μ E b - gibbsEnergy μ E β|
      ≤ c * |gibbsEnergy μ E b - gibbsEnergy μ E β| :=
    mul_le_mul_of_nonneg_right hbβ (abs_nonneg _)
  have h5 : -(|b - β| * |gibbsEnergy μ E b - gibbsEnergy μ E β|)
      ≤ (b - β) * (gibbsEnergy μ E b - gibbsEnergy μ E β) := by
    rw [← abs_mul]
    exact neg_abs_le _
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Temperature of the exponential density.** At the energy of the exponential density at
`β ≠ 0` the system has absolute temperature `1 / β`. -/
theorem hasTemperature_gibbsEnergy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {β : ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (hβ : β ∈ interior {b | Admissible μ E b})
    (h0 : β ≠ 0) : HasTemperature μ E (gibbsEnergy μ E β) β⁻¹ :=
  ⟨inv_ne_zero h0, by
    rw [inv_inv]
    exact hasDerivAt_eqEntropy hnc hβ⟩

/-- The temperature at a given energy is unique. -/
theorem HasTemperature.unique {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {u T₁ T₂ : ℝ} (h1 : HasTemperature μ E u T₁) (h2 : HasTemperature μ E u T₂) : T₁ = T₂ :=
  inv_injective (h1.2.unique h2.2)

/-- At the energy of equal weights (`β = 0`) the entropy is stationary and the system has no
finite temperature. -/
theorem not_hasTemperature_gibbsEnergy_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (h0 : (0 : ℝ) ∈ interior {b | Admissible μ E b})
    (T : ℝ) : ¬ HasTemperature μ E (gibbsEnergy μ E 0) T := by
  intro hT
  have h1 := hT.2.unique (hasDerivAt_eqEntropy hnc h0)
  exact hT.1 (inv_eq_zero.mp h1)

/-! ## 8. Signatures of the sign of the temperature -/

/-- For a system with more than one energy value, the order of the energies of two exponential
densities is the reverse of the order of their parameters. -/
theorem gibbsEnergy_lt_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {a b : ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (ha : Thermal μ E a) (hb : Thermal μ E b) :
    gibbsEnergy μ E b < gibbsEnergy μ E a ↔ a < b := by
  refine ⟨fun h => ?_, fun h => gibbsEnergy_strictAnti hnc ha hb h⟩
  by_contra hba
  have h1 := gibbsEnergy_antitone (measure_ne_zero_of_not_ae_const hnc) hb ha (not_lt.mp hba)
  linarith

/-- Equal energies of two exponential densities force equal parameters. -/
theorem gibbsEnergy_injective {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {a b : ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (ha : Thermal μ E a) (hb : Thermal μ E b)
    (h : gibbsEnergy μ E a = gibbsEnergy μ E b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (gibbsEnergy_strictAnti hnc ha hb hab).ne'
  · exact hab
  · exact absurd h (gibbsEnergy_strictAnti hnc hb ha hab).ne

/-- **Population inversion.** At a negative parameter the exponential density is larger on states
of higher energy. -/
theorem gibbsDensity_lt_iff_of_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {β : ℝ} (hμ : μ ≠ 0) (hβ : Admissible μ E β) (hneg : β < 0) (x y : Ω) :
    gibbsDensity μ E β x < gibbsDensity μ E β y ↔ E x < E y := by
  unfold gibbsDensity
  rw [div_lt_div_iff_of_pos_right (partitionFn_pos hμ hβ), Real.exp_lt_exp]
  exact mul_lt_mul_iff_of_pos_left (by linarith)

/-- At a positive parameter the exponential density is smaller on states of higher energy. -/
theorem gibbsDensity_lt_iff_of_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {β : ℝ} (hμ : μ ≠ 0) (hβ : Admissible μ E β) (hpos : 0 < β) (x y : Ω) :
    gibbsDensity μ E β x < gibbsDensity μ E β y ↔ E y < E x := by
  unfold gibbsDensity
  rw [div_lt_div_iff_of_pos_right (partitionFn_pos hμ hβ), Real.exp_lt_exp]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Entropy falls as energy rises along the negative branch, and rises with energy along the
positive branch: the slope of every chord of the entropy against the energy lies between the two
parameters. -/
theorem gibbsEntropy_chord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {a b : ℝ} (hμ : μ ≠ 0) (ha : Thermal μ E a) (hb : Thermal μ E b) :
    a * (gibbsEnergy μ E a - gibbsEnergy μ E b) ≤ gibbsEntropy μ E a - gibbsEntropy μ E b ∧
      gibbsEntropy μ E a - gibbsEntropy μ E b ≤ b * (gibbsEnergy μ E a - gibbsEnergy μ E b) := by
  have h1 := gibbs_chord hμ ha hb.1
  have h2 := gibbs_chord hμ hb ha.1
  rw [gibbsEntropy_eq hμ ha, gibbsEntropy_eq hμ hb]
  constructor <;> linarith

/-- Along the negative branch more energy means strictly less entropy. -/
theorem gibbsEntropy_lt_of_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {a b : ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (ha : Thermal μ E a) (hb : Thermal μ E b)
    (hab : a < b) (hb0 : b < 0) :
    gibbsEnergy μ E b < gibbsEnergy μ E a ∧ gibbsEntropy μ E a < gibbsEntropy μ E b := by
  have h1 := gibbsEnergy_strictAnti hnc ha hb hab
  have h2 := (gibbsEntropy_chord (measure_ne_zero_of_not_ae_const hnc) ha hb).2
  refine ⟨h1, ?_⟩
  nlinarith

/-! ## 9. Negative absolute temperatures -/

/-- **Negative absolute temperatures in systems whose energy is bounded above (general form).**

Let the energy be bounded above and not constant, and let the partition function be finite at
some parameter `β₀`. Then for every `T < 0` with `1 / T < β₀`:

1. the exponential density at `β = 1 / T` is an equilibrium state (largest entropy at its energy);
2. every equilibrium state of that energy is almost everywhere this density;
3. at that energy the thermodynamic temperature `(dS/dU)⁻¹` is the negative number `T`;
4. the populations are inverted: the density is larger exactly on states of higher energy. -/
theorem negative_temperature {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {M β₀ T : ℝ} (hE : AEMeasurable E μ) (hM : ∀ᵐ x ∂μ, E x ≤ M)
    (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (h0 : Admissible μ E β₀) (hT : T < 0) (hTβ : T⁻¹ < β₀) :
    IsEquilibrium μ E (gibbsDensity μ E T⁻¹) ∧
      (∀ p, IsEquilibrium μ E p → energy μ E p = gibbsEnergy μ E T⁻¹ →
        p =ᵐ[μ] gibbsDensity μ E T⁻¹) ∧
      HasTemperature μ E (gibbsEnergy μ E T⁻¹) T ∧
      (∀ x y, gibbsDensity μ E T⁻¹ x < gibbsDensity μ E T⁻¹ y ↔ E x < E y) := by
  have hμ : μ ≠ 0 := measure_ne_zero_of_not_ae_const hnc
  have hint : T⁻¹ ∈ interior {b | Admissible μ E b} := mem_interior_of_lt hE hM h0 hTβ
  have hth : Thermal μ E T⁻¹ := thermal_of_mem_interior hint
  have hneg : T⁻¹ < 0 := inv_lt_zero.mpr hT
  refine ⟨isEquilibrium_gibbsDensity hμ hth, fun p hp hEp => hp.ae_eq_gibbsDensity hth hEp, ?_,
    fun x y => gibbsDensity_lt_iff_of_neg hμ hth.1 hneg x y⟩
  have h := hasTemperature_gibbsEnergy hnc hint hneg.ne
  rwa [inv_inv] at h

/-- **Finite reference measure** (finitely many states, or finite phase volume): with energy
bounded above and not constant, every negative absolute temperature occurs. -/
theorem negative_temperature_of_isFiniteMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : Ω → ℝ} {M T : ℝ} (hE : AEMeasurable E μ) (hM : ∀ᵐ x ∂μ, E x ≤ M)
    (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (hT : T < 0) :
    IsEquilibrium μ E (gibbsDensity μ E T⁻¹) ∧
      (∀ p, IsEquilibrium μ E p → energy μ E p = gibbsEnergy μ E T⁻¹ →
        p =ᵐ[μ] gibbsDensity μ E T⁻¹) ∧
      HasTemperature μ E (gibbsEnergy μ E T⁻¹) T ∧
      (∀ x y, gibbsDensity μ E T⁻¹ x < gibbsDensity μ E T⁻¹ y ↔ E x < E y) :=
  negative_temperature hE hM hnc (admissible_zero μ E) hT (inv_lt_zero.mpr hT)

/-- Two different energy values in a discrete system rule out an almost everywhere constant
energy. -/
theorem not_ae_const_count {ι : Type*} [MeasurableSpace ι] {E : ι → ℝ} {i j : ι}
    (hij : E i ≠ E j) : ¬ ∃ c, ∀ᵐ x ∂Measure.count, E x = c := by
  rintro ⟨c, hc⟩
  rw [Measure.ae_count_iff] at hc
  exact hij ((hc i).trans (hc j).symm)

/-- **Finite systems.** Every system with finitely many states and at least two different energy
values has every negative absolute temperature: the spectrum of a finite system is bounded above
with nothing further to check. -/
theorem negative_temperature_of_finite {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Finite ι] {E : ι → ℝ} {i j : ι} (hij : E i ≠ E j) {T : ℝ}
    (hT : T < 0) :
    IsEquilibrium Measure.count E (gibbsDensity Measure.count E T⁻¹) ∧
      (∀ p, IsEquilibrium Measure.count E p →
        energy Measure.count E p = gibbsEnergy Measure.count E T⁻¹ →
        p =ᵐ[Measure.count] gibbsDensity Measure.count E T⁻¹) ∧
      HasTemperature Measure.count E (gibbsEnergy Measure.count E T⁻¹) T ∧
      (∀ x y, gibbsDensity Measure.count E T⁻¹ x < gibbsDensity Measure.count E T⁻¹ y ↔
        E x < E y) := by
  obtain ⟨M, hM⟩ := (Set.finite_range E).bddAbove
  exact negative_temperature_of_isFiniteMeasure Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun x => hM ⟨x, rfl⟩) (not_ae_const_count hij) hT

/-- The equal-weights energy: at `β = 0` the energy is the mean of the energy function against
the normalised reference measure. -/
theorem gibbsEnergy_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) :
    gibbsEnergy μ E 0 = (∫ x, E x ∂μ) / μ.real Set.univ := by
  unfold gibbsEnergy energy gibbsDensity partitionFn
  simp only [neg_zero, zero_mul, Real.exp_zero, integral_const, smul_eq_mul, mul_one]
  rw [integral_mul_const]
  ring

/-- **Sign of the parameter against the equal-weights energy.** For a system with more than one
energy value: `β < 0` exactly when the energy is above the equal-weights energy, `β = 0` exactly
when it equals it, `β > 0` exactly when it is below. -/
theorem gibbsEnergy_sign {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ} {β : ℝ}
    (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (h0 : Thermal μ E 0) (hβ : Thermal μ E β) :
    (β < 0 ↔ gibbsEnergy μ E 0 < gibbsEnergy μ E β) ∧
      (β = 0 ↔ gibbsEnergy μ E β = gibbsEnergy μ E 0) ∧
      (0 < β ↔ gibbsEnergy μ E β < gibbsEnergy μ E 0) :=
  ⟨(gibbsEnergy_lt_iff hnc hβ h0).symm,
    ⟨fun h => by rw [h], fun h => gibbsEnergy_injective hnc hβ h0 h⟩,
    (gibbsEnergy_lt_iff hnc h0 hβ).symm⟩

/-- **Negative temperature exactly above the equal-weights energy.** -/
theorem neg_temperature_iff_energy_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} {β : ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c)
    (h0 : (0 : ℝ) ∈ interior {b | Admissible μ E b})
    (hβ : β ∈ interior {b | Admissible μ E b}) :
    (∃ T, T < 0 ∧ HasTemperature μ E (gibbsEnergy μ E β) T) ↔
      gibbsEnergy μ E 0 < gibbsEnergy μ E β := by
  have h0T : Thermal μ E 0 := thermal_of_mem_interior h0
  have hβT : Thermal μ E β := thermal_of_mem_interior hβ
  constructor
  · rintro ⟨T, hT, hHT⟩
    by_cases hβ0 : β = 0
    · rw [hβ0] at hHT
      exact absurd hHT (not_hasTemperature_gibbsEnergy_zero hnc h0 T)
    · have h1 : T = β⁻¹ := hHT.unique (hasTemperature_gibbsEnergy hnc hβ hβ0)
      rw [h1, inv_lt_zero] at hT
      exact gibbsEnergy_strictAnti hnc hβT h0T hT
  · intro h
    have hneg : β < 0 := (gibbsEnergy_lt_iff hnc hβT h0T).mp h
    exact ⟨β⁻¹, inv_lt_zero.mpr hneg, hasTemperature_gibbsEnergy hnc hβ hneg.ne⟩

/-- **Positive temperature exactly below the equal-weights energy.** -/
theorem pos_temperature_iff_energy_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} {β : ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c)
    (h0 : (0 : ℝ) ∈ interior {b | Admissible μ E b})
    (hβ : β ∈ interior {b | Admissible μ E b}) :
    (∃ T, 0 < T ∧ HasTemperature μ E (gibbsEnergy μ E β) T) ↔
      gibbsEnergy μ E β < gibbsEnergy μ E 0 := by
  have h0T : Thermal μ E 0 := thermal_of_mem_interior h0
  have hβT : Thermal μ E β := thermal_of_mem_interior hβ
  constructor
  · rintro ⟨T, hT, hHT⟩
    by_cases hβ0 : β = 0
    · rw [hβ0] at hHT
      exact absurd hHT (not_hasTemperature_gibbsEnergy_zero hnc h0 T)
    · have h1 : T = β⁻¹ := hHT.unique (hasTemperature_gibbsEnergy hnc hβ hβ0)
      rw [h1, inv_pos] at hT
      exact gibbsEnergy_strictAnti hnc h0T hβT hT
  · intro h
    have hpos : 0 < β := (gibbsEnergy_lt_iff hnc h0T hβT).mp h
    exact ⟨β⁻¹, inv_pos.mpr hpos, hasTemperature_gibbsEnergy hnc hβ hpos.ne'⟩

/-! ## 10. Which energies have a negative temperature -/

/-- If the states above the level `u` carry mass, so do the states at or above some higher
level. -/
theorem exists_level_of_measure_ne_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} {u : ℝ} (h : μ {x | u < E x} ≠ 0) : ∃ c, u < c ∧ μ {x | c ≤ E x} ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  refine h (measure_mono_null (t := ⋃ n : ℕ, {x | u + 1 / ((n : ℝ) + 1) ≤ E x}) ?_ ?_)
  · intro x hx
    simp only [mem_setOf_eq] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    refine mem_iUnion.mpr ⟨n, ?_⟩
    simp only [mem_setOf_eq]
    linarith
  · refine measure_iUnion_null fun n => hcon _ ?_
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- Far enough on the negative side, the energy of the exponential density exceeds any level
below the top of the spectrum. -/
theorem exists_gibbsEnergy_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {b u c : ℝ} (hμ : μ ≠ 0) (hdown : ∀ a, a ≤ b → Thermal μ E a) (huc : u < c)
    (hc : μ {x | c ≤ E x} ≠ 0) : ∃ a, a < b ∧ u < gibbsEnergy μ E a := by
  have hfin : μ {x | c ≤ E x} < ∞ :=
    measure_ge_lt_top_of_admissible (lt_of_le_of_lt (min_le_right b (-1)) (by norm_num))
      (hdown (min b (-1)) (min_le_left b (-1))).1 c
  have hm : 0 < μ.real {x | c ≤ E x} := ENNReal.toReal_pos hc hfin.ne
  have hcu : 0 < c - u := sub_pos.mpr huc
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = b * u - Real.log (μ.real {x | c ≤ E x})
      + Real.log (partitionFn μ E b) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -((|K| + 1) / (c - u) + |b| + 1) := ⟨_, rfl⟩
  have hq : 0 < (|K| + 1) / (c - u) := div_pos (by positivity) hcu
  have ha0 : a < 0 := by
    rw [ha]
    linarith [abs_nonneg b]
  have hab : a < b := by
    rw [ha]
    linarith [neg_abs_le b]
  have hprod : -a * (c - u) = (|K| + 1) + (|b| + 1) * (c - u) := by
    rw [ha]
    field_simp
    ring
  have haT : Thermal μ E a := hdown a hab.le
  have h1 := gibbs_chord hμ haT (hdown b (le_refl b)).1
  have h2 : -a * c + Real.log (μ.real {x | c ≤ E x}) ≤ Real.log (partitionFn μ E a) := by
    have h3 := Real.log_le_log (mul_pos (Real.exp_pos (-a * c)) hm)
      (exp_mul_measureReal_le_partitionFn ha0 haT.1 c)
    rwa [Real.log_mul (Real.exp_ne_zero _) hm.ne', Real.log_exp] at h3
  refine ⟨a, hab, ?_⟩
  by_contra hle
  have h4 : (b - a) * gibbsEnergy μ E a ≤ (b - a) * u :=
    mul_le_mul_of_nonneg_left (not_lt.mp hle) (sub_nonneg.mpr hab.le)
  have h5 : 0 ≤ (|b| + 1) * (c - u) := mul_nonneg (by positivity) hcu.le
  have h6 : K ≤ |K| := le_abs_self K
  nlinarith

/-- **Range theorem.** With energy bounded above, the energies of exponential densities at
parameters below `β₁` fill everything from the energy at `β₁` up to the top of the spectrum. -/
theorem exists_gibbsEnergy_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {M β₀ β₁ u : ℝ} (hE : AEMeasurable E μ) (hM : ∀ᵐ x ∂μ, E x ≤ M) (h0 : Admissible μ E β₀)
    (hβ₁ : β₁ < β₀) (hu : gibbsEnergy μ E β₁ ≤ u) (htop : μ {x | u < E x} ≠ 0) :
    ∃ β, β ≤ β₁ ∧ gibbsEnergy μ E β = u := by
  have hμ : μ ≠ 0 := by
    intro hzero
    refine htop ?_
    rw [hzero]
    rfl
  obtain ⟨c, huc, hc⟩ := exists_level_of_measure_ne_zero htop
  have hdown : ∀ a, a ≤ β₁ → Thermal μ E a := fun a ha =>
    thermal_of_mem_interior (mem_interior_of_lt hE hM h0 (lt_of_le_of_lt ha hβ₁))
  obtain ⟨a, hab, hua⟩ := exists_gibbsEnergy_gt hμ hdown huc hc
  have hcont : ContinuousOn (gibbsEnergy μ E) (Icc a β₁) :=
    (continuousOn_gibbsEnergy μ E).mono fun b hb =>
      mem_interior_of_lt hE hM h0 (lt_of_le_of_lt hb.2 hβ₁)
  obtain ⟨β, hβ, hβu⟩ := intermediate_value_Icc' hab.le hcont ⟨hu, hua.le⟩
  exact ⟨β, hβ.2, hβu⟩

/-- For a system with more than one energy value, the energy of an exponential density is
strictly below every almost everywhere upper bound of the energy. -/
theorem gibbsEnergy_lt_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {β u : ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (hβ : Thermal μ E β) (hu : ∀ᵐ x ∂μ, E x ≤ u) :
    gibbsEnergy μ E β < u := by
  have hμ : μ ≠ 0 := measure_ne_zero_of_not_ae_const hnc
  have hq : Integrable (fun x => u * gibbsDensity μ E β x) μ :=
    (integrable_gibbsDensity hβ.1).const_mul u
  have hEq := integrable_energy_gibbsDensity hβ
  have hint : Integrable (fun x => u * gibbsDensity μ E β x - E x * gibbsDensity μ E β x) μ :=
    hq.sub hEq
  have hval : ∫ x, (u * gibbsDensity μ E β x - E x * gibbsDensity μ E β x) ∂μ
      = u - gibbsEnergy μ E β := by
    rw [integral_sub hq hEq, integral_const_mul, integral_gibbsDensity hμ hβ.1, mul_one]
    rfl
  have hnn : 0 ≤ᵐ[μ] fun x => u * gibbsDensity μ E β x - E x * gibbsDensity μ E β x := by
    filter_upwards [hu] with x hx
    have hpos := gibbsDensity_pos hμ hβ.1 x
    simp only [Pi.zero_apply]
    nlinarith
  have hge : 0 ≤ u - gibbsEnergy μ E β := by
    rw [← hval]
    exact integral_nonneg_of_ae hnn
  refine lt_of_le_of_ne (by linarith) fun heq => hnc ⟨u, ?_⟩
  have hz : ∫ x, (u * gibbsDensity μ E β x - E x * gibbsDensity μ E β x) ∂μ = 0 := by
    rw [hval, heq, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hz
  filter_upwards [hae] with x hx
  have hpos := gibbsDensity_pos hμ hβ.1 x
  simp only [Pi.zero_apply] at hx
  have h1 : (u - E x) * gibbsDensity μ E β x = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h | h
  · linarith
  · exact absurd h hpos.ne'

/-- **The energies of negative temperature.** For a system with energy bounded above that also
has a state at some positive parameter, an energy `u` is the energy of an exponential density at a
negative temperature exactly when `u` lies strictly above the equal-weights energy and strictly
below the top of the spectrum. -/
theorem neg_temperature_energy_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {M β₀ u : ℝ} (hE : AEMeasurable E μ) (hM : ∀ᵐ x ∂μ, E x ≤ M)
    (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (h0 : Admissible μ E β₀) (hβ₀ : 0 < β₀) :
    (∃ T, T < 0 ∧ gibbsEnergy μ E T⁻¹ = u) ↔
      (gibbsEnergy μ E 0 < u ∧ μ {x | u < E x} ≠ 0) := by
  have h0T : Thermal μ E 0 := thermal_of_mem_interior (mem_interior_of_lt hE hM h0 hβ₀)
  constructor
  · rintro ⟨T, hT, rfl⟩
    have hneg : T⁻¹ < 0 := inv_lt_zero.mpr hT
    have hth : Thermal μ E T⁻¹ :=
      thermal_of_mem_interior (mem_interior_of_lt hE hM h0 (lt_trans hneg hβ₀))
    refine ⟨gibbsEnergy_strictAnti hnc hth h0T hneg, fun hzero => ?_⟩
    have hae : ∀ᵐ x ∂μ, E x ≤ gibbsEnergy μ E T⁻¹ := by
      rw [ae_iff]
      simpa only [not_le] using hzero
    exact lt_irrefl _ (gibbsEnergy_lt_of_ae_le hnc hth hae)
  · rintro ⟨hu, htop⟩
    obtain ⟨β, hβ, hβu⟩ := exists_gibbsEnergy_eq hE hM h0 hβ₀ hu.le htop
    have hne : β ≠ 0 := by
      intro hβ0
      rw [hβ0] at hβu
      linarith
    have hlt : β < 0 := lt_of_le_of_ne hβ hne
    refine ⟨β⁻¹, inv_lt_zero.mpr hlt, ?_⟩
    rw [inv_inv]
    exact hβu

/-! ## 11. Systems in contact: one common parameter, and the direction of energy flow -/

/-- The partition function of two systems taken together is the product of their partition
functions. -/
theorem partitionFn_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SFinite μ₁] [SFinite μ₂] (E₁ : Ω₁ → ℝ) (E₂ : Ω₂ → ℝ)
    (β : ℝ) :
    partitionFn (μ₁.prod μ₂) (fun z => E₁ z.1 + E₂ z.2) β
      = partitionFn μ₁ E₁ β * partitionFn μ₂ E₂ β := by
  unfold partitionFn
  rw [← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [mul_add, Real.exp_add]

/-- **One common parameter.** The exponential density of two systems taken together (energies
added, reference measures multiplied) is the product of their exponential densities at the same
parameter. -/
theorem gibbsDensity_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SFinite μ₁] [SFinite μ₂] (E₁ : Ω₁ → ℝ) (E₂ : Ω₂ → ℝ)
    (β : ℝ) (x : Ω₁) (y : Ω₂) :
    gibbsDensity (μ₁.prod μ₂) (fun z => E₁ z.1 + E₂ z.2) β (x, y)
      = gibbsDensity μ₁ E₁ β x * gibbsDensity μ₂ E₂ β y := by
  unfold gibbsDensity
  rw [partitionFn_prod, div_mul_div_comm, ← Real.exp_add]
  congr 2
  ring

/-- Two systems taken together have a state at `β` when each of them has. -/
theorem thermal_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ}
    {β : ℝ} (h₁ : Thermal μ₁ E₁ β) (h₂ : Thermal μ₂ E₂ β) :
    Thermal (μ₁.prod μ₂) (fun z => E₁ z.1 + E₂ z.2) β := by
  constructor
  · refine (h₁.1.mul_prod h₂.1).congr (ae_of_all _ fun z => ?_)
    simp only [mul_add, Real.exp_add]
  · refine ((h₁.2.mul_prod h₂.1).add (h₁.1.mul_prod h₂.2)).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply, mul_add, Real.exp_add]
    ring

/-- The energy of two systems taken together at a common parameter is the sum of their
energies. -/
theorem gibbsEnergy_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂] {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ}
    {β : ℝ} (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (h₁ : Thermal μ₁ E₁ β) (h₂ : Thermal μ₂ E₂ β) :
    gibbsEnergy (μ₁.prod μ₂) (fun z => E₁ z.1 + E₂ z.2) β
      = gibbsEnergy μ₁ E₁ β + gibbsEnergy μ₂ E₂ β := by
  have hA : Integrable (fun z : Ω₁ × Ω₂ =>
      (E₁ z.1 * gibbsDensity μ₁ E₁ β z.1) * gibbsDensity μ₂ E₂ β z.2) (μ₁.prod μ₂) :=
    (integrable_energy_gibbsDensity h₁).mul_prod (integrable_gibbsDensity h₂.1)
  have hB : Integrable (fun z : Ω₁ × Ω₂ =>
      gibbsDensity μ₁ E₁ β z.1 * (E₂ z.2 * gibbsDensity μ₂ E₂ β z.2)) (μ₁.prod μ₂) :=
    (integrable_gibbsDensity h₁.1).mul_prod (integrable_energy_gibbsDensity h₂)
  have h : gibbsEnergy (μ₁.prod μ₂) (fun z => E₁ z.1 + E₂ z.2) β
      = ∫ z, ((E₁ z.1 * gibbsDensity μ₁ E₁ β z.1) * gibbsDensity μ₂ E₂ β z.2
          + gibbsDensity μ₁ E₁ β z.1 * (E₂ z.2 * gibbsDensity μ₂ E₂ β z.2)) ∂(μ₁.prod μ₂) := by
    unfold gibbsEnergy energy
    refine integral_congr_ae (ae_of_all _ ?_)
    rintro ⟨x, y⟩
    simp only [gibbsDensity_prod]
    ring
  have hI1 : ∫ z, (E₁ z.1 * gibbsDensity μ₁ E₁ β z.1) * gibbsDensity μ₂ E₂ β z.2 ∂(μ₁.prod μ₂)
      = (∫ x, E₁ x * gibbsDensity μ₁ E₁ β x ∂μ₁) * ∫ y, gibbsDensity μ₂ E₂ β y ∂μ₂ :=
    integral_prod_mul (fun x => E₁ x * gibbsDensity μ₁ E₁ β x) (gibbsDensity μ₂ E₂ β)
  have hI2 : ∫ z, gibbsDensity μ₁ E₁ β z.1 * (E₂ z.2 * gibbsDensity μ₂ E₂ β z.2) ∂(μ₁.prod μ₂)
      = (∫ x, gibbsDensity μ₁ E₁ β x ∂μ₁) * ∫ y, E₂ y * gibbsDensity μ₂ E₂ β y ∂μ₂ :=
    integral_prod_mul (gibbsDensity μ₁ E₁ β) (fun y => E₂ y * gibbsDensity μ₂ E₂ β y)
  rw [h, integral_add hA hB, hI1, hI2, integral_gibbsDensity hμ₁ h₁.1,
    integral_gibbsDensity hμ₂ h₂.1, mul_one, one_mul]
  rfl

/-- **Joint equilibrium has one common parameter.** If two systems taken together are in an
equilibrium state whose energy is the sum of their energies at a parameter `β`, then that state is
almost everywhere the product of the two exponential densities at the same `β`. -/
theorem joint_equilibrium_ae_eq_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂] {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ}
    {β : ℝ} {p : Ω₁ × Ω₂ → ℝ} (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (h₁ : Thermal μ₁ E₁ β)
    (h₂ : Thermal μ₂ E₂ β)
    (hp : IsEquilibrium (μ₁.prod μ₂) (fun z => E₁ z.1 + E₂ z.2) p)
    (hE : energy (μ₁.prod μ₂) (fun z => E₁ z.1 + E₂ z.2) p
      = gibbsEnergy μ₁ E₁ β + gibbsEnergy μ₂ E₂ β) :
    p =ᵐ[μ₁.prod μ₂] fun z => gibbsDensity μ₁ E₁ β z.1 * gibbsDensity μ₂ E₂ β z.2 := by
  rw [← gibbsEnergy_prod hμ₁ hμ₂ h₁ h₂] at hE
  refine (hp.ae_eq_gibbsDensity (thermal_prod h₁ h₂) hE).trans (ae_of_all _ ?_)
  rintro ⟨x, y⟩
  exact gibbsDensity_prod μ₁ μ₂ E₁ E₂ β x y

/-- **Direction of energy flow.** Two systems start in exponential states at parameters
`β₁ < β₂` and end in exponential states at one common parameter `βf` with the total energy
unchanged. Then `β₁ < βf < β₂`, the first system has lost energy and the second has gained it.
In particular a system at negative temperature (`β₁ < 0`) gives energy to every system at positive
temperature (`β₂ > 0`): negative temperatures are hotter than all positive temperatures. -/
theorem energy_flow_of_contact {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ} {β₁ β₂ βf : ℝ}
    (hnc₁ : ¬ ∃ c, ∀ᵐ x ∂μ₁, E₁ x = c) (hnc₂ : ¬ ∃ c, ∀ᵐ x ∂μ₂, E₂ x = c)
    (h₁ : Thermal μ₁ E₁ β₁) (h₂ : Thermal μ₂ E₂ β₂) (h₁f : Thermal μ₁ E₁ βf)
    (h₂f : Thermal μ₂ E₂ βf) (hlt : β₁ < β₂)
    (hcons : gibbsEnergy μ₁ E₁ β₁ + gibbsEnergy μ₂ E₂ β₂
      = gibbsEnergy μ₁ E₁ βf + gibbsEnergy μ₂ E₂ βf) :
    β₁ < βf ∧ βf < β₂ ∧ gibbsEnergy μ₁ E₁ βf < gibbsEnergy μ₁ E₁ β₁ ∧
      gibbsEnergy μ₂ E₂ β₂ < gibbsEnergy μ₂ E₂ βf := by
  have hμ₁ : μ₁ ≠ 0 := measure_ne_zero_of_not_ae_const hnc₁
  have hμ₂ : μ₂ ≠ 0 := measure_ne_zero_of_not_ae_const hnc₂
  have hA : β₁ < βf := by
    by_contra hcon
    have h3 := gibbsEnergy_antitone hμ₁ h₁f h₁ (not_lt.mp hcon)
    have h4 := gibbsEnergy_strictAnti hnc₂ h₂f h₂ (lt_of_le_of_lt (not_lt.mp hcon) hlt)
    linarith
  have hB : βf < β₂ := by
    by_contra hcon
    have h3 := gibbsEnergy_antitone hμ₂ h₂ h₂f (not_lt.mp hcon)
    have h4 := gibbsEnergy_strictAnti hnc₁ h₁ h₁f (lt_of_lt_of_le hlt (not_lt.mp hcon))
    linarith
  exact ⟨hA, hB, gibbsEnergy_strictAnti hnc₁ h₁ h₁f hA, gibbsEnergy_strictAnti hnc₂ h₂f h₂ hB⟩

/-! ## 12. Finite systems, the ladder of levels, and two-level cells -/

/-- In a finite discrete system every parameter is interior to the admissible range. -/
theorem mem_interior_admissible_of_finite {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Finite ι] (E : ι → ℝ) (β : ℝ) :
    β ∈ interior {b | Admissible Measure.count E b} := by
  have h : {b | Admissible Measure.count E b} = Set.univ :=
    Set.eq_univ_of_forall fun b => admissible_count_of_finite E b
  rw [h, interior_univ]
  exact Set.mem_univ β

/-- The ladder of `c + 1` levels with unit spacing: a cell holding `0, 1, ..., c` units. -/
def ladderEnergy (c : ℕ) (m : Fin (c + 1)) : ℝ := ((m : ℕ) : ℝ)

/-- The ladder has two different energy values as soon as `c ≥ 1`. -/
theorem ladder_not_ae_const (c : ℕ) (hc : 1 ≤ c) :
    ¬ ∃ a, ∀ᵐ m ∂(Measure.count : Measure (Fin (c + 1))), ladderEnergy c m = a := by
  refine not_ae_const_count (i := 0) (j := Fin.last c) ?_
  simp only [ladderEnergy, Fin.val_zero, Fin.val_last, Nat.cast_zero]
  intro h
  have h1 : (0 : ℝ) < c := by exact_mod_cast hc
  linarith

/-- **The law `x ^ m / ∑ x ^ j`.** The exponential density of the ladder gives the level `m` the
weight `x ^ m` over the sum of `x ^ j`, with the one ratio `x = exp (-β)`. -/
theorem ladder_gibbsDensity (c : ℕ) (β : ℝ) (m : Fin (c + 1)) :
    gibbsDensity Measure.count (ladderEnergy c) β m
      = Real.exp (-β) ^ (m : ℕ) / ∑ j : Fin (c + 1), Real.exp (-β) ^ (j : ℕ) := by
  have h : ∀ n : ℕ, Real.exp (-β * (n : ℝ)) = Real.exp (-β) ^ n := fun n => by
    rw [mul_comm, Real.exp_nat_mul]
  unfold gibbsDensity partitionFn ladderEnergy
  rw [integral_count]
  simp only [h]

/-- The weights of the ladder rise with the level exactly when the ratio `x = exp (-β)` exceeds
one, that is, exactly when `β < 0`. -/
theorem ladder_gibbsDensity_lt_iff (c : ℕ) {β : ℝ} (hβ : β < 0) (m n : Fin (c + 1)) :
    gibbsDensity Measure.count (ladderEnergy c) β m
      < gibbsDensity Measure.count (ladderEnergy c) β n ↔ m < n := by
  have hμ : (Measure.count : Measure (Fin (c + 1))) ≠ 0 := by
    intro h0
    have h1 : (Measure.count : Measure (Fin (c + 1))) {0} = 1 := Measure.count_singleton 0
    rw [h0] at h1
    simp at h1
  rw [gibbsDensity_lt_iff_of_neg hμ (admissible_count_of_finite _ β) hβ]
  simp only [ladderEnergy, Nat.cast_lt, Fin.val_fin_lt]

/-- Sum of the first natural numbers, as real numbers. -/
theorem sum_range_cast (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (i : ℝ) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The equal-weights energy of the ladder is half its height: half filling. -/
theorem ladder_gibbsEnergy_zero (c : ℕ) :
    gibbsEnergy Measure.count (ladderEnergy c) 0 = (c : ℝ) / 2 := by
  have h1 : ∑ m : Fin (c + 1), ladderEnergy c m = (c : ℝ) * (c + 1) / 2 := by
    unfold ladderEnergy
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (c + 1), sum_range_cast]
  have h2 : ∀ m : Fin (c + 1),
      gibbsDensity Measure.count (ladderEnergy c) 0 m = 1 / ((c : ℝ) + 1) := by
    intro m
    rw [ladder_gibbsDensity]
    simp
  unfold gibbsEnergy energy
  rw [integral_count]
  simp only [h2]
  rw [← Finset.sum_mul, h1]
  have h3 : (c : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **Cells holding `0` to `c` units.** The one parameter `β` of the weights is negative, zero or
positive exactly when the filling (mean number of units held) is above, at or below `c / 2`. -/
theorem ladder_sign (c : ℕ) (hc : 1 ≤ c) (β : ℝ) :
    (β < 0 ↔ (c : ℝ) / 2 < gibbsEnergy Measure.count (ladderEnergy c) β) ∧
      (β = 0 ↔ gibbsEnergy Measure.count (ladderEnergy c) β = (c : ℝ) / 2) ∧
      (0 < β ↔ gibbsEnergy Measure.count (ladderEnergy c) β < (c : ℝ) / 2) := by
  have h := gibbsEnergy_sign (ladder_not_ae_const c hc)
    (thermal_of_mem_interior (mem_interior_admissible_of_finite (ladderEnergy c) 0))
    (thermal_of_mem_interior (mem_interior_admissible_of_finite (ladderEnergy c) β))
  rw [ladder_gibbsEnergy_zero] at h
  exact h

/-- **The ladder has a negative absolute temperature exactly above half filling**, a positive one
exactly below half filling, and no finite temperature at half filling. -/
theorem ladder_temperature (c : ℕ) (hc : 1 ≤ c) (β : ℝ) :
    ((∃ T, T < 0 ∧ HasTemperature Measure.count (ladderEnergy c)
        (gibbsEnergy Measure.count (ladderEnergy c) β) T) ↔
      (c : ℝ) / 2 < gibbsEnergy Measure.count (ladderEnergy c) β) ∧
    ((∃ T, 0 < T ∧ HasTemperature Measure.count (ladderEnergy c)
        (gibbsEnergy Measure.count (ladderEnergy c) β) T) ↔
      gibbsEnergy Measure.count (ladderEnergy c) β < (c : ℝ) / 2) ∧
    (gibbsEnergy Measure.count (ladderEnergy c) β = (c : ℝ) / 2 →
      ∀ T, ¬ HasTemperature Measure.count (ladderEnergy c)
        (gibbsEnergy Measure.count (ladderEnergy c) β) T) := by
  have hnc := ladder_not_ae_const c hc
  have h0 := mem_interior_admissible_of_finite (ladderEnergy c) 0
  have hβ := mem_interior_admissible_of_finite (ladderEnergy c) β
  have h1 := neg_temperature_iff_energy_gt hnc h0 hβ
  have h2 := pos_temperature_iff_energy_lt hnc h0 hβ
  rw [ladder_gibbsEnergy_zero] at h1 h2
  refine ⟨h1, h2, fun hE T => ?_⟩
  have hβ0 : β = 0 := ((ladder_sign c hc β).2.1).mpr hE
  rw [hβ0]
  exact not_hasTemperature_gibbsEnergy_zero hnc h0 T

/-- Energy (filling) of a two-level cell at the ratio `x = exp (-β)`: `x / (1 + x)`. -/
theorem twoLevel_gibbsEnergy (β : ℝ) :
    gibbsEnergy Measure.count (ladderEnergy 1) β = Real.exp (-β) / (1 + Real.exp (-β)) := by
  have hden : ∑ j : Fin (1 + 1), Real.exp (-β) ^ (j : ℕ) = 1 + Real.exp (-β) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_one]
    simp
  unfold gibbsEnergy energy
  rw [integral_count]
  simp only [ladder_gibbsDensity, hden]
  rw [Fin.sum_univ_succ, Fin.sum_univ_one]
  simp [ladderEnergy]

/-- **Two-level cells at filling `u`.** The filling is `u` at the parameter
`β = log ((1 - u) / u)`, that is, at the ratio `x = u / (1 - u)`. -/
theorem twoLevel_filling {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    gibbsEnergy Measure.count (ladderEnergy 1) (Real.log ((1 - u) / u)) = u ∧
      Real.exp (-Real.log ((1 - u) / u)) = u / (1 - u) := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : Real.exp (-Real.log ((1 - u) / u)) = u / (1 - u) := by
    rw [Real.exp_neg, Real.exp_log (div_pos h1 hu0), inv_div]
  refine ⟨?_, h2⟩
  rw [twoLevel_gibbsEnergy, h2]
  field_simp
  ring

/-- The parameter of two-level cells at filling `u` is negative exactly above half filling, zero
exactly at half filling and positive exactly below it. -/
theorem twoLevel_parameter_sign {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (Real.log ((1 - u) / u) < 0 ↔ 1 / 2 < u) ∧ (Real.log ((1 - u) / u) = 0 ↔ u = 1 / 2) ∧
      (0 < Real.log ((1 - u) / u) ↔ u < 1 / 2) := by
  have h1 : 0 < 1 - u := by linarith
  have hpos : 0 < (1 - u) / u := div_pos h1 hu0
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.log_neg_iff hpos, div_lt_one hu0]
    constructor <;> intro h <;> linarith
  · constructor
    · intro h
      have h2 := Real.eq_one_of_pos_of_log_eq_zero hpos h
      rw [div_eq_one_iff_eq hu0.ne'] at h2
      linarith
    · intro h
      rw [h]
      norm_num
  · rw [Real.log_pos_iff hpos.le, one_lt_div hu0]
    constructor <;> intro h <;> linarith

/-- **A ladder beside two-level cells at filling `u`.** At the common parameter of the cells, the
ladder's weights are `x ^ m / ∑ x ^ j` with `x = u / (1 - u)`. -/
theorem ladder_gibbsDensity_of_filling (c : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (m : Fin (c + 1)) :
    gibbsDensity Measure.count (ladderEnergy c) (Real.log ((1 - u) / u)) m
      = (u / (1 - u)) ^ (m : ℕ) / ∑ j : Fin (c + 1), (u / (1 - u)) ^ (j : ℕ) := by
  rw [ladder_gibbsDensity, (twoLevel_filling hu0 hu1).2]

/-! ## 13. Counting states: the entropy of Boltzmann for many two-level cells -/

/-- Among `N` two-level cells the number of arrangements with `n + 1` units is smaller than the
number with `n` units exactly above half filling. -/
theorem choose_succ_lt_iff {N n : ℕ} (hn : n < N) :
    N.choose (n + 1) < N.choose n ↔ N < 2 * n + 1 := by
  have h := Nat.choose_succ_right_eq N n
  have hpos : 0 < N.choose n := Nat.choose_pos hn.le
  constructor
  · intro hlt
    by_contra hcon
    have h1 : n + 1 ≤ N - n := by omega
    have h2 : N.choose n * (n + 1) ≤ N.choose n * (N - n) := Nat.mul_le_mul_left _ h1
    have h3 : N.choose (n + 1) * (n + 1) < N.choose n * (n + 1) :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos n)
    omega
  · intro hN
    have h1 : N - n < n + 1 := by omega
    have h2 : N.choose n * (N - n) < N.choose n * (n + 1) := Nat.mul_lt_mul_of_pos_left h1 hpos
    rw [← h] at h2
    exact lt_of_mul_lt_mul_right h2 (Nat.zero_le _)

/-- **Slope of the counting entropy.** For `N` two-level cells, the step of `log (number of
arrangements)` from `n` to `n + 1` units is `log ((1 - u) / u)` at the filling
`u = (n + 1) / (N + 1)`: exactly the parameter `β` of two-level cells at that filling. It is
negative exactly above half filling. -/
theorem log_choose_succ_sub {N n : ℕ} (hn : n < N) :
    Real.log (N.choose (n + 1)) - Real.log (N.choose n)
      = Real.log ((1 - ((n : ℝ) + 1) / ((N : ℝ) + 1)) / (((n : ℝ) + 1) / ((N : ℝ) + 1))) := by
  have h := Nat.choose_succ_right_eq N n
  have hc1 : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hn.le
  have hc2 : (0 : ℝ) < N.choose (n + 1) := by exact_mod_cast Nat.choose_pos (Nat.succ_le_of_lt hn)
  have hcast : ((N.choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) = (N.choose n : ℝ) * ((N : ℝ) - n) := by
    have h1 : ((N.choose (n + 1) * (n + 1) : ℕ) : ℝ) = ((N.choose n * (N - n) : ℕ) : ℝ) := by
      rw [h]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn.le] at h1
    push_cast at h1
    exact h1
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [← Real.log_div hc2.ne' hc1.ne']
  congr 1
  rw [div_eq_div_iff hc1.ne' (div_pos hn1 hN1).ne']
  field_simp
  linear_combination hcast

/-! ## 14. Sharpness: three discrete systems -/

/-- **Bounded above is not enough without a state.** The levels `-1 / (n + 1)` (`n = 0, 1, ...`)
are bounded above and below, yet the partition function is infinite at every parameter: this
system has no exponential state at any temperature, positive or negative. -/
theorem not_admissible_accumulating (β : ℝ) :
    ¬ Admissible Measure.count (fun n : ℕ => -(1 / ((n : ℝ) + 1))) β := by
  intro h
  have h1 := h.measure_norm_ge_lt_top (Real.exp_pos (-|β|))
  have h2 : {n : ℕ | Real.exp (-|β|) ≤ ‖Real.exp (-β * -(1 / ((n : ℝ) + 1)))‖} = Set.univ := by
    ext n
    simp only [mem_setOf_eq, mem_univ, iff_true]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have h3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h4 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one h3]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h5 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have h6 : -|β| ≤ β := neg_abs_le β
    have h7 : 0 ≤ |β| := abs_nonneg β
    nlinarith
  rw [h2] at h1
  exact Set.infinite_univ (Measure.count_apply_lt_top.mp h1)

/-- **Unbounded above: no negative temperature.** The oscillator ladder `0, 1, 2, ...` has an
exponential state exactly at the positive parameters. -/
theorem admissible_nat_iff (β : ℝ) :
    Admissible Measure.count (fun n : ℕ => (n : ℝ)) β ↔ 0 < β := by
  unfold Admissible
  rw [integrable_count_iff]
  have h : (fun n : ℕ => ‖Real.exp (-β * (n : ℝ))‖) = fun n : ℕ => Real.exp ((n : ℝ) * (-β)) := by
    funext n
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  rw [h, Real.summable_exp_nat_mul_iff]
  exact neg_lt_zero

/-- **Bounded above with infinitely many levels: only negative temperatures.** The inverted
ladder `0, -1, -2, ...` has an exponential state exactly at the negative parameters. -/
theorem admissible_neg_nat_iff (β : ℝ) :
    Admissible Measure.count (fun n : ℕ => -(n : ℝ)) β ↔ β < 0 := by
  unfold Admissible
  rw [integrable_count_iff]
  have h : (fun n : ℕ => ‖Real.exp (-β * -(n : ℝ))‖) = fun n : ℕ => Real.exp ((n : ℝ) * β) := by
    funext n
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    congr 1
    ring
  rw [h, Real.summable_exp_nat_mul_iff]

/-! ## 15. The entropy used here is the counting entropy of Boltzmann -/

/-- Equal weights on a set of states of finite positive measure: the entropy is the logarithm of
the measure of the set. For counting measure this is `log W` for `W` equally likely states. -/
theorem entropy_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Set Ω}
    (hA : MeasurableSet A) (h0 : μ A ≠ 0) (htop : μ A ≠ ∞) :
    entropy μ (A.indicator fun _ => (μ.real A)⁻¹) = Real.log (μ.real A) := by
  have hm : 0 < μ.real A := ENNReal.toReal_pos h0 htop
  have h1 : (fun x => A.indicator (fun _ => (μ.real A)⁻¹) x
      * Real.log (A.indicator (fun _ => (μ.real A)⁻¹) x))
      = A.indicator fun _ => (μ.real A)⁻¹ * Real.log (μ.real A)⁻¹ := by
    funext x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, zero_mul]
  unfold entropy
  rw [h1, integral_indicator_const _ hA, smul_eq_mul, Real.log_inv]
  field_simp

end

end W48_T0136

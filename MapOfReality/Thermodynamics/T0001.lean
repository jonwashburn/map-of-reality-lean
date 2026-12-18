import Mathlib

/-!
# T-0001: the zeroth law and temperature

Catalog statement: "Derive the zeroth law, that thermal equilibrium is transitive, and from it the
existence of temperature as a state variable."

## Setting

A body is a set of states `Ω` with a reference measure `μ` (counting measure for discrete levels,
phase volume for a classical system; it may be infinite) and an energy function `E : Ω → ℝ`, any
measurable real function. A state of the body is a probability density against `μ` with finite
mean energy and finite entropy (`IsState`). `IsEquilibrium` is the criterion of Gibbs: largest
entropy among the states of the same energy. `eqEntropy μ E u` is the thermodynamic entropy
`S(u)`. Sections 1 to 8 are this statistical setting; it is the one of the file `W48_T0136`
(negative absolute temperatures), repeated here so that the file stands alone.

Two bodies taken together have the product reference measure and the sum of the two energies:
they may exchange energy and nothing else.

## Definitions that carry the statement

* `ThermalEq μ₁ E₁ p₁ μ₂ E₂ p₂`: thermal equilibrium between body 1 in the state `p₁` and body 2
  in the state `p₂`. Put in contact as they are (the product state), the pair is already in
  equilibrium: no state of the pair with the same total energy has more entropy. No temperature,
  no parameter and no exponential form enters this definition.
* `IsThermalState μ E p`: an equilibrium state of the body alone, at an energy that the body
  holds at some parameter inside its open range. The exponential form of such a state is derived
  (`IsThermalState.ae_eq`), not assumed.
* `coldness μ E p = deriv (eqEntropy μ E) (energy μ E p)`: the slope `dS/dU` of the body's own
  entropy function at its own energy. It is read off the one body alone; the absolute temperature
  is its inverse where it is not zero (`IsThermalState.hasTemperature`).

## What is proved

Headline `T0001`, for three bodies that can each hold more than one energy (`E` not almost
everywhere constant), in thermal states:
1. **the zeroth law**: if 1 is in thermal equilibrium with 2 and 2 with 3, then 1 with 3
   (`zeroth_law`);
2. each body's entropy function is differentiable at its energy, with slope its coldness;
3. any two of the bodies are in thermal equilibrium exactly when their coldnesses agree
   (`thermalEq_iff_coldness`);
4. thermal equilibrium is symmetric, and a body is in equilibrium with a copy of itself.

How the zeroth law is reached. `thermalEq_gibbs_iff`: two exponential states at parameters `a`,
`b` inside the open ranges are in thermal equilibrium exactly when `a = b`. If `a = b` the product
is the exponential density of the pair (`thermalEq_of_common`). If `a < b`, `better_split` moves a
little energy from body 1 to body 2 along the exponential families, the two amounts matched by
the intermediate value theorem, and the entropy rises by at least `(b₁ - a₁) ε > 0`
(`gibbsEntropy_chord`), so the product was not an equilibrium of the pair. No common admissible
parameter of the two bodies is needed.

"And from it the existence of temperature": `empirical_temperature` is the step from a symmetric,
transitive relation and a thermometer to a reading that decides the relation (the passage to the
classes of the relation, said plainly). `temperature_from_zeroth_law` feeds it `zeroth_law`
itself, for any family of bodies with a thermometer among them. What the zeroth law alone cannot
say, and is proved here, is what the reading is: the slope `dS/dU` of each body's own entropy.

Sharpness. `inert_body_breaks_transitivity`: a body with one state is in thermal equilibrium with
a two-level body at coldness `0` and at coldness `1`, which are not in equilibrium with each
other. The hypothesis that a body can hold more than one energy cannot be dropped.

## The premises of the earlier conditional record

* independent-postings, refused-posting-holds: not used. There is no dynamics here: equilibrium
  is the criterion of Gibbs.
* unit-as-energy: not used. `E` is any measurable real energy function.
* ordering-t-0001 (two-level cells, one shell, long-time limit, most probable split, bodies that
  grow without bound): not used. The bodies are arbitrary, of any size, and every statement is
  exact; no limit is taken.

## Scope, stated plainly

* Thermal states only: equilibrium states at energies that the body holds at a parameter inside
  the open range of parameters with a finite partition function. States at the ends of the energy
  range (the ground state of a discrete body) are not treated.
* Each body must hold more than one energy (see the sharpness statement).
* Contact means exchange of energy with no interaction energy: the energy of the pair is the sum.
* States are probability densities against a reference measure; density operators with
  coherences are not treated.
* Equilibrium is defined by largest entropy at fixed mean energy; no approach to equilibrium in
  time is derived.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace W51_T0001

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

/-! ## 6. Parameters inside the open range -/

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

/-- A discrete system with finitely many states has a finite partition function at every
parameter. -/
theorem admissible_count_of_finite {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Finite ι] (E : ι → ℝ) (β : ℝ) : Admissible Measure.count E β :=
  Integrable.of_finite

/-- In a finite discrete system every parameter is interior to the admissible range. -/
theorem mem_interior_admissible_of_finite {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Finite ι] (E : ι → ℝ) (β : ℝ) :
    β ∈ interior {b | Admissible Measure.count E b} := by
  have h : {b | Admissible Measure.count E b} = Set.univ :=
    Set.eq_univ_of_forall fun b => admissible_count_of_finite E b
  rw [h, interior_univ]
  exact Set.mem_univ β

/-- Two different energy values in a discrete system rule out an almost everywhere constant
energy. -/
theorem not_ae_const_count {ι : Type*} [MeasurableSpace ι] {E : ι → ℝ} {i j : ι}
    (hij : E i ≠ E j) : ¬ ∃ c, ∀ᵐ x ∂Measure.count, E x = c := by
  rintro ⟨c, hc⟩
  rw [Measure.ae_count_iff] at hc
  exact hij ((hc i).trans (hc j).symm)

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

/-! ## 8. The energy fixes the parameter -/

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

/-! ## 8b. Two systems at one parameter -/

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

/-! ## 9. Two bodies taken together -/

/-- `x y log (x y)` splits for all real `x`, `y` (with the convention `0 log 0 = 0`). -/
theorem mul_log_mul (x y : ℝ) :
    x * y * Real.log (x * y) = x * Real.log x * y + x * (y * Real.log y) := by
  by_cases hx : x = 0
  · rw [hx]
    simp
  by_cases hy : y = 0
  · rw [hy]
    simp
  rw [Real.log_mul hx hy]
  ring

/-- Two bodies taken together, each in a state of its own and with no correlation: the product
density is a state of the pair, whose energy function is the sum of the two energies. -/
theorem isState_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂] {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ}
    {p₁ : Ω₁ → ℝ} {p₂ : Ω₂ → ℝ} (h₁ : IsState μ₁ E₁ p₁) (h₂ : IsState μ₂ E₂ p₂) :
    IsState (μ₁.prod μ₂) (fun z => E₁ z.1 + E₂ z.2) (fun z => p₁ z.1 * p₂ z.2) := by
  obtain ⟨hn₁, hi₁, hone₁, he₁, hs₁⟩ := h₁
  obtain ⟨hn₂, hi₂, hone₂, he₂, hs₂⟩ := h₂
  refine ⟨?_, hi₁.mul_prod hi₂, ?_, ?_, ?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn₁,
      Measure.quasiMeasurePreserving_snd.ae hn₂] with z hz1 hz2
    exact mul_nonneg hz1 hz2
  · rw [integral_prod_mul p₁ p₂, hone₁, hone₂, mul_one]
  · refine ((he₁.mul_prod hi₂).add (hi₁.mul_prod he₂)).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]
    ring
  · refine ((hs₁.mul_prod hi₂).add (hi₁.mul_prod hs₂)).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]
    exact (mul_log_mul (p₁ z.1) (p₂ z.2)).symm

/-- The energy of a product state is the sum of the two energies. -/
theorem energy_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂] {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ}
    {p₁ : Ω₁ → ℝ} {p₂ : Ω₂ → ℝ} (h₁ : IsState μ₁ E₁ p₁) (h₂ : IsState μ₂ E₂ p₂) :
    energy (μ₁.prod μ₂) (fun z => E₁ z.1 + E₂ z.2) (fun z => p₁ z.1 * p₂ z.2)
      = energy μ₁ E₁ p₁ + energy μ₂ E₂ p₂ := by
  obtain ⟨-, hi₁, hone₁, he₁, -⟩ := h₁
  obtain ⟨-, hi₂, hone₂, he₂, -⟩ := h₂
  have h : energy (μ₁.prod μ₂) (fun z => E₁ z.1 + E₂ z.2) (fun z => p₁ z.1 * p₂ z.2)
      = ∫ z, (E₁ z.1 * p₁ z.1 * p₂ z.2 + p₁ z.1 * (E₂ z.2 * p₂ z.2)) ∂(μ₁.prod μ₂) := by
    unfold energy
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    ring
  rw [h, integral_add (he₁.mul_prod hi₂) (hi₁.mul_prod he₂),
    integral_prod_mul (fun x => E₁ x * p₁ x) p₂, integral_prod_mul p₁ (fun y => E₂ y * p₂ y),
    hone₁, hone₂, mul_one, one_mul]
  rfl

/-- The entropy of a product state is the sum of the two entropies. -/
theorem entropy_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂] {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ}
    {p₁ : Ω₁ → ℝ} {p₂ : Ω₂ → ℝ} (h₁ : IsState μ₁ E₁ p₁) (h₂ : IsState μ₂ E₂ p₂) :
    entropy (μ₁.prod μ₂) (fun z => p₁ z.1 * p₂ z.2) = entropy μ₁ p₁ + entropy μ₂ p₂ := by
  obtain ⟨-, hi₁, hone₁, -, hs₁⟩ := h₁
  obtain ⟨-, hi₂, hone₂, -, hs₂⟩ := h₂
  have h : ∫ z, p₁ z.1 * p₂ z.2 * Real.log (p₁ z.1 * p₂ z.2) ∂(μ₁.prod μ₂)
      = ∫ z, (p₁ z.1 * Real.log (p₁ z.1) * p₂ z.2
          + p₁ z.1 * (p₂ z.2 * Real.log (p₂ z.2))) ∂(μ₁.prod μ₂) :=
    integral_congr_ae (ae_of_all _ fun z => mul_log_mul (p₁ z.1) (p₂ z.2))
  unfold entropy
  rw [h, integral_add (hs₁.mul_prod hi₂) (hi₁.mul_prod hs₂),
    integral_prod_mul (fun x => p₁ x * Real.log (p₁ x)) p₂,
    integral_prod_mul p₁ (fun y => p₂ y * Real.log (p₂ y)), hone₁, hone₂, mul_one, one_mul,
    neg_add]

/-! ## 10. Thermal equilibrium between two bodies -/

/-- **Thermal equilibrium between two bodies.** Body 1 in the state `p₁` and body 2 in the state
`p₂` are put in contact as they are: the pair may exchange energy, its energy is the sum of the
two energies, and it starts in the product state. They are in thermal equilibrium with each other
when that product state is already an equilibrium state of the pair: no state of the pair with
the same total energy has more entropy. No temperature enters this definition. -/
def ThermalEq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ₁ : Measure Ω₁)
    (E₁ : Ω₁ → ℝ) (p₁ : Ω₁ → ℝ) (μ₂ : Measure Ω₂) (E₂ : Ω₂ → ℝ) (p₂ : Ω₂ → ℝ) : Prop :=
  IsEquilibrium (μ₁.prod μ₂) (fun z => E₁ z.1 + E₂ z.2) (fun z => p₁ z.1 * p₂ z.2)

/-- In thermal equilibrium no other way of sharing the same total energy between the two bodies
has more entropy. -/
theorem ThermalEq.entropy_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂] {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ}
    {p₁ q₁ : Ω₁ → ℝ} {p₂ q₂ : Ω₂ → ℝ} (h : ThermalEq μ₁ E₁ p₁ μ₂ E₂ p₂)
    (hp₁ : IsState μ₁ E₁ p₁) (hp₂ : IsState μ₂ E₂ p₂) (hq₁ : IsState μ₁ E₁ q₁)
    (hq₂ : IsState μ₂ E₂ q₂)
    (hE : energy μ₁ E₁ q₁ + energy μ₂ E₂ q₂ = energy μ₁ E₁ p₁ + energy μ₂ E₂ p₂) :
    entropy μ₁ q₁ + entropy μ₂ q₂ ≤ entropy μ₁ p₁ + entropy μ₂ p₂ := by
  have h' : IsEquilibrium (μ₁.prod μ₂) (fun z => E₁ z.1 + E₂ z.2) (fun z => p₁ z.1 * p₂ z.2) := h
  have h1 := h'.2 _ (isState_prod hq₁ hq₂)
    (by rw [energy_prod hq₁ hq₂, energy_prod hp₁ hp₂, hE])
  rwa [entropy_prod hq₁ hq₂, entropy_prod hp₁ hp₂] at h1

/-- Two bodies in exponential states at one common parameter are in thermal equilibrium. -/
theorem thermalEq_of_common {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂] {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ}
    {β : ℝ} (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (h₁ : Thermal μ₁ E₁ β) (h₂ : Thermal μ₂ E₂ β) :
    ThermalEq μ₁ E₁ (gibbsDensity μ₁ E₁ β) μ₂ E₂ (gibbsDensity μ₂ E₂ β) := by
  have hs := isState_prod (isState_gibbsDensity hμ₁ h₁) (isState_gibbsDensity hμ₂ h₂)
  have he := isEquilibrium_gibbsDensity hs.measure_ne_zero (thermal_prod h₁ h₂)
  have hfun : gibbsDensity (μ₁.prod μ₂) (fun z => E₁ z.1 + E₂ z.2) β
      = fun z => gibbsDensity μ₁ E₁ β z.1 * gibbsDensity μ₂ E₂ β z.2 :=
    funext fun z => gibbsDensity_prod μ₁ μ₂ E₁ E₂ β z.1 z.2
  rw [hfun] at he
  exact he

/-- **A better way of sharing the energy.** Body 1 at the parameter `a` and body 2 at a larger
parameter `b` (body 1 is the hotter one): there are exponential states of the two bodies with the
same total energy and strictly more total entropy. Body 1 gives up a little energy and body 2
takes it. -/
theorem better_split {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ} {a b : ℝ}
    (hnc₁ : ¬ ∃ c, ∀ᵐ x ∂μ₁, E₁ x = c) (hnc₂ : ¬ ∃ c, ∀ᵐ x ∂μ₂, E₂ x = c)
    (ha : a ∈ interior {β | Admissible μ₁ E₁ β}) (hb : b ∈ interior {β | Admissible μ₂ E₂ β})
    (hab : a < b) :
    ∃ a₁ b₁, Thermal μ₁ E₁ a₁ ∧ Thermal μ₂ E₂ b₁
      ∧ gibbsEnergy μ₁ E₁ a₁ + gibbsEnergy μ₂ E₂ b₁
        = gibbsEnergy μ₁ E₁ a + gibbsEnergy μ₂ E₂ b
      ∧ gibbsEntropy μ₁ E₁ a + gibbsEntropy μ₂ E₂ b
        < gibbsEntropy μ₁ E₁ a₁ + gibbsEntropy μ₂ E₂ b₁ := by
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp isOpen_interior b hb
  obtain ⟨η, hη, h1, h2, h3⟩ :
      ∃ η : ℝ, 0 < η ∧ η ≤ δ₁ / 2 ∧ η ≤ δ₂ / 2 ∧ η ≤ (b - a) / 4 :=
    ⟨min (min (δ₁ / 2) (δ₂ / 2)) ((b - a) / 4),
      lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hI₁ : ∀ x ∈ Set.Icc a (a + η), x ∈ interior {β | Admissible μ₁ E₁ β} := fun x hx =>
    hball₁ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2])
  have hI₂ : ∀ x ∈ Set.Icc (b - η) b, x ∈ interior {β | Admissible μ₂ E₂ β} := fun x hx =>
    hball₂ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2])
  have ht₁ : ∀ x ∈ Set.Icc a (a + η), Thermal μ₁ E₁ x := fun x hx =>
    thermal_of_mem_interior (hI₁ x hx)
  have ht₂ : ∀ x ∈ Set.Icc (b - η) b, Thermal μ₂ E₂ x := fun x hx =>
    thermal_of_mem_interior (hI₂ x hx)
  have hma : a ∈ Set.Icc a (a + η) := ⟨le_rfl, by linarith⟩
  have hmb : b ∈ Set.Icc (b - η) b := ⟨by linarith, le_rfl⟩
  have hd₁ : gibbsEnergy μ₁ E₁ (a + η) < gibbsEnergy μ₁ E₁ a :=
    gibbsEnergy_strictAnti hnc₁ (ht₁ a hma) (ht₁ (a + η) ⟨by linarith, le_rfl⟩) (by linarith)
  have hd₂ : gibbsEnergy μ₂ E₂ b < gibbsEnergy μ₂ E₂ (b - η) :=
    gibbsEnergy_strictAnti hnc₂ (ht₂ (b - η) ⟨le_rfl, by linarith⟩) (ht₂ b hmb) (by linarith)
  obtain ⟨ε, hε, hε₁, hε₂⟩ : ∃ ε : ℝ, 0 < ε
      ∧ ε ≤ gibbsEnergy μ₁ E₁ a - gibbsEnergy μ₁ E₁ (a + η)
      ∧ ε ≤ gibbsEnergy μ₂ E₂ (b - η) - gibbsEnergy μ₂ E₂ b :=
    ⟨min (gibbsEnergy μ₁ E₁ a - gibbsEnergy μ₁ E₁ (a + η))
        (gibbsEnergy μ₂ E₂ (b - η) - gibbsEnergy μ₂ E₂ b),
      lt_min (sub_pos.mpr hd₁) (sub_pos.mpr hd₂), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨a₁, ha₁, hfa₁⟩ := intermediate_value_Icc' (by linarith : a ≤ a + η)
    ((continuousOn_gibbsEnergy μ₁ E₁).mono hI₁)
    (show gibbsEnergy μ₁ E₁ a - ε ∈ Set.Icc (gibbsEnergy μ₁ E₁ (a + η)) (gibbsEnergy μ₁ E₁ a)
      from ⟨by linarith, by linarith⟩)
  obtain ⟨b₁, hb₁, hfb₁⟩ := intermediate_value_Icc' (by linarith : b - η ≤ b)
    ((continuousOn_gibbsEnergy μ₂ E₂).mono hI₂)
    (show gibbsEnergy μ₂ E₂ b + ε ∈ Set.Icc (gibbsEnergy μ₂ E₂ b) (gibbsEnergy μ₂ E₂ (b - η))
      from ⟨by linarith, by linarith⟩)
  refine ⟨a₁, b₁, ht₁ a₁ ha₁, ht₂ b₁ hb₁, by rw [hfa₁, hfb₁]; ring, ?_⟩
  have c₁ := (gibbsEntropy_chord (measure_ne_zero_of_not_ae_const hnc₁) (ht₁ a₁ ha₁)
    (ht₁ a hma)).1
  have c₂ := (gibbsEntropy_chord (measure_ne_zero_of_not_ae_const hnc₂) (ht₂ b₁ hb₁)
    (ht₂ b hmb)).1
  rw [hfa₁] at c₁
  rw [hfb₁] at c₂
  have hgap : 0 < (b₁ - a₁) * ε := mul_pos (by linarith [ha₁.2, hb₁.1]) hε
  linarith

/-- In thermal equilibrium of two exponential states no other pair of exponential states with the
same total energy has more total entropy. -/
theorem ThermalEq.gibbs_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂] {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ}
    {a b a₁ b₁ : ℝ}
    (h : ThermalEq μ₁ E₁ (gibbsDensity μ₁ E₁ a) μ₂ E₂ (gibbsDensity μ₂ E₂ b))
    (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (ha : Thermal μ₁ E₁ a) (hb : Thermal μ₂ E₂ b)
    (ha₁ : Thermal μ₁ E₁ a₁) (hb₁ : Thermal μ₂ E₂ b₁)
    (hE : gibbsEnergy μ₁ E₁ a₁ + gibbsEnergy μ₂ E₂ b₁
      = gibbsEnergy μ₁ E₁ a + gibbsEnergy μ₂ E₂ b) :
    gibbsEntropy μ₁ E₁ a₁ + gibbsEntropy μ₂ E₂ b₁
      ≤ gibbsEntropy μ₁ E₁ a + gibbsEntropy μ₂ E₂ b :=
  h.entropy_le (isState_gibbsDensity hμ₁ ha) (isState_gibbsDensity hμ₂ hb)
    (isState_gibbsDensity hμ₁ ha₁) (isState_gibbsDensity hμ₂ hb₁) hE

/-- **Thermal equilibrium of exponential states is equality of the parameter.** For two bodies
that can each hold more than one energy, in exponential states at parameters inside their open
ranges: they are in thermal equilibrium with each other exactly when the two parameters are
equal. -/
theorem thermalEq_gibbs_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂] {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ}
    {a b : ℝ} (hnc₁ : ¬ ∃ c, ∀ᵐ x ∂μ₁, E₁ x = c) (hnc₂ : ¬ ∃ c, ∀ᵐ x ∂μ₂, E₂ x = c)
    (ha : a ∈ interior {β | Admissible μ₁ E₁ β}) (hb : b ∈ interior {β | Admissible μ₂ E₂ β}) :
    ThermalEq μ₁ E₁ (gibbsDensity μ₁ E₁ a) μ₂ E₂ (gibbsDensity μ₂ E₂ b) ↔ a = b := by
  have hμ₁ := measure_ne_zero_of_not_ae_const hnc₁
  have hμ₂ := measure_ne_zero_of_not_ae_const hnc₂
  have hta := thermal_of_mem_interior ha
  have htb := thermal_of_mem_interior hb
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨a₁, b₁, h1, h2, hE, hS⟩ := better_split hnc₁ hnc₂ ha hb hlt
      have h3 := h.gibbs_le hμ₁ hμ₂ hta htb h1 h2 hE
      linarith
    · obtain ⟨b₁, a₁, h2, h1, hE, hS⟩ := better_split hnc₂ hnc₁ hb ha hgt
      have h3 := h.gibbs_le hμ₁ hμ₂ hta htb h1 h2 (by linarith)
      linarith
  · intro hab
    rw [← hab] at htb ⊢
    exact thermalEq_of_common hμ₁ hμ₂ hta htb

/-! ## 11. Thermal states, the zeroth law, and temperature -/

/-- A state changed on a set of measure zero is the same state. -/
theorem IsState.congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {p q : Ω → ℝ} (hp : IsState μ E p) (h : p =ᵐ[μ] q) : IsState μ E q := by
  obtain ⟨hn, hi, hone, he, hs⟩ := hp
  refine ⟨?_, hi.congr h, (integral_congr_ae h).symm.trans hone, he.congr ?_, hs.congr ?_⟩
  · filter_upwards [hn, h] with x hx hxq
    rw [← hxq]
    exact hx
  · filter_upwards [h] with x hx
    rw [hx]
  · filter_upwards [h] with x hx
    rw [hx]

theorem energy_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (E : Ω → ℝ)
    {p q : Ω → ℝ} (h : p =ᵐ[μ] q) : energy μ E p = energy μ E q := by
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

theorem entropy_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → ℝ}
    (h : p =ᵐ[μ] q) : entropy μ p = entropy μ q := by
  unfold entropy
  refine congrArg Neg.neg (integral_congr_ae ?_)
  filter_upwards [h] with x hx
  rw [hx]

/-- An equilibrium state changed on a set of measure zero is an equilibrium state. -/
theorem IsEquilibrium.congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {p q : Ω → ℝ} (hp : IsEquilibrium μ E p) (h : p =ᵐ[μ] q) : IsEquilibrium μ E q :=
  ⟨hp.1.congr_ae h, fun r hr hE => by
    rw [← entropy_congr_ae h]
    exact hp.2 r hr (hE.trans (energy_congr_ae E h).symm)⟩

/-- Thermal equilibrium does not see changes of the two states on sets of measure zero. -/
theorem ThermalEq.congr_ae {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ}
    {p₁ q₁ : Ω₁ → ℝ} {p₂ q₂ : Ω₂ → ℝ} (h : ThermalEq μ₁ E₁ p₁ μ₂ E₂ p₂) (h₁ : p₁ =ᵐ[μ₁] q₁)
    (h₂ : p₂ =ᵐ[μ₂] q₂) : ThermalEq μ₁ E₁ q₁ μ₂ E₂ q₂ := by
  have h' : IsEquilibrium (μ₁.prod μ₂) (fun z => E₁ z.1 + E₂ z.2) (fun z => p₁ z.1 * p₂ z.2) := h
  refine h'.congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁,
    Measure.quasiMeasurePreserving_snd.ae h₂] with z hz1 hz2
  rw [hz1, hz2]

/-- **A thermal state of a body.** An equilibrium state of the body alone (largest entropy at its
energy), at an energy that the body holds at some parameter inside its open range. The
exponential form is not assumed: it is derived (`IsThermalState.ae_eq`). -/
def IsThermalState {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) (p : Ω → ℝ) :
    Prop :=
  IsEquilibrium μ E p ∧ ∃ β, β ∈ interior {b | Admissible μ E b} ∧
    energy μ E p = gibbsEnergy μ E β

/-- **The coldness of a body in a state**: the slope `dS/dU` of the body's own entropy function
at its own energy. It is read off the one body alone. The absolute temperature is its inverse. -/
def coldness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Ω → ℝ) (p : Ω → ℝ) : ℝ :=
  deriv (eqEntropy μ E) (energy μ E p)

/-- An exponential state at a parameter inside the open range is a thermal state. -/
theorem isThermalState_gibbsDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {β : ℝ} (hμ : μ ≠ 0) (hβ : β ∈ interior {b | Admissible μ E b}) :
    IsThermalState μ E (gibbsDensity μ E β) :=
  ⟨isEquilibrium_gibbsDensity hμ (thermal_of_mem_interior hβ), β, hβ, rfl⟩

/-- A thermal state is almost everywhere an exponential density. -/
theorem IsThermalState.ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {p : Ω → ℝ} (hp : IsThermalState μ E p) :
    ∃ β, β ∈ interior {b | Admissible μ E b} ∧ energy μ E p = gibbsEnergy μ E β
      ∧ p =ᵐ[μ] gibbsDensity μ E β := by
  obtain ⟨heq, β, hβ, hE⟩ := hp
  exact ⟨β, hβ, hE, heq.ae_eq_gibbsDensity (thermal_of_mem_interior hβ) hE⟩

/-- The coldness is the parameter of the exponential density, and it is the slope of the entropy
function: `S` has the derivative `coldness` at the energy of the state. -/
theorem coldness_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ} {p : Ω → ℝ}
    {β : ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (hβ : β ∈ interior {b | Admissible μ E b})
    (hE : energy μ E p = gibbsEnergy μ E β) : coldness μ E p = β := by
  rw [coldness, hE]
  exact (hasDerivAt_eqEntropy hnc hβ).deriv

/-- In a thermal state the entropy function of the body is differentiable at the energy of the
state, with slope the coldness. -/
theorem IsThermalState.hasDerivAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → ℝ}
    {p : Ω → ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (hp : IsThermalState μ E p) :
    HasDerivAt (eqEntropy μ E) (coldness μ E p) (energy μ E p) := by
  obtain ⟨-, β, hβ, hE⟩ := hp
  rw [coldness_eq hnc hβ hE, hE]
  exact hasDerivAt_eqEntropy hnc hβ

/-- Where the coldness is not zero the body has the absolute temperature `1 / coldness`. -/
theorem IsThermalState.hasTemperature {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} {p : Ω → ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (hp : IsThermalState μ E p)
    (h0 : coldness μ E p ≠ 0) : HasTemperature μ E (energy μ E p) (coldness μ E p)⁻¹ :=
  ⟨inv_ne_zero h0, by rw [inv_inv]; exact hp.hasDerivAt hnc⟩

/-- **Temperature is a state variable that decides thermal equilibrium.** Two bodies that can each
hold more than one energy, in thermal states: they are in thermal equilibrium with each other
exactly when their coldnesses agree. -/
theorem thermalEq_iff_coldness {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂] {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ}
    {p₁ : Ω₁ → ℝ} {p₂ : Ω₂ → ℝ} (hnc₁ : ¬ ∃ c, ∀ᵐ x ∂μ₁, E₁ x = c)
    (hnc₂ : ¬ ∃ c, ∀ᵐ x ∂μ₂, E₂ x = c) (hp₁ : IsThermalState μ₁ E₁ p₁)
    (hp₂ : IsThermalState μ₂ E₂ p₂) :
    ThermalEq μ₁ E₁ p₁ μ₂ E₂ p₂ ↔ coldness μ₁ E₁ p₁ = coldness μ₂ E₂ p₂ := by
  obtain ⟨a, ha, hEa, hae₁⟩ := hp₁.ae_eq
  obtain ⟨b, hb, hEb, hae₂⟩ := hp₂.ae_eq
  rw [coldness_eq hnc₁ ha hEa, coldness_eq hnc₂ hb hEb, ← thermalEq_gibbs_iff hnc₁ hnc₂ ha hb]
  exact ⟨fun h => h.congr_ae hae₁ hae₂, fun h => h.congr_ae hae₁.symm hae₂.symm⟩

/-- **The zeroth law.** If body 1 is in thermal equilibrium with body 2 and body 2 is in thermal
equilibrium with body 3, then body 1 is in thermal equilibrium with body 3. -/
theorem zeroth_law {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₃] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃} [SFinite μ₁]
    [SFinite μ₂] [SFinite μ₃] {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ} {E₃ : Ω₃ → ℝ} {p₁ : Ω₁ → ℝ}
    {p₂ : Ω₂ → ℝ} {p₃ : Ω₃ → ℝ} (hnc₁ : ¬ ∃ c, ∀ᵐ x ∂μ₁, E₁ x = c)
    (hnc₂ : ¬ ∃ c, ∀ᵐ x ∂μ₂, E₂ x = c) (hnc₃ : ¬ ∃ c, ∀ᵐ x ∂μ₃, E₃ x = c)
    (hp₁ : IsThermalState μ₁ E₁ p₁) (hp₂ : IsThermalState μ₂ E₂ p₂)
    (hp₃ : IsThermalState μ₃ E₃ p₃) (h₁₂ : ThermalEq μ₁ E₁ p₁ μ₂ E₂ p₂)
    (h₂₃ : ThermalEq μ₂ E₂ p₂ μ₃ E₃ p₃) : ThermalEq μ₁ E₁ p₁ μ₃ E₃ p₃ :=
  (thermalEq_iff_coldness hnc₁ hnc₃ hp₁ hp₃).mpr
    (((thermalEq_iff_coldness hnc₁ hnc₂ hp₁ hp₂).mp h₁₂).trans
      ((thermalEq_iff_coldness hnc₂ hnc₃ hp₂ hp₃).mp h₂₃))

/-- Thermal equilibrium is symmetric. -/
theorem thermalEq_symm {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂] {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ}
    {p₁ : Ω₁ → ℝ} {p₂ : Ω₂ → ℝ} (hnc₁ : ¬ ∃ c, ∀ᵐ x ∂μ₁, E₁ x = c)
    (hnc₂ : ¬ ∃ c, ∀ᵐ x ∂μ₂, E₂ x = c) (hp₁ : IsThermalState μ₁ E₁ p₁)
    (hp₂ : IsThermalState μ₂ E₂ p₂) (h : ThermalEq μ₁ E₁ p₁ μ₂ E₂ p₂) :
    ThermalEq μ₂ E₂ p₂ μ₁ E₁ p₁ :=
  (thermalEq_iff_coldness hnc₂ hnc₁ hp₂ hp₁).mpr
    ((thermalEq_iff_coldness hnc₁ hnc₂ hp₁ hp₂).mp h).symm

/-- A body in a thermal state is in thermal equilibrium with a copy of itself in that state. -/
theorem thermalEq_refl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {E : Ω → ℝ}
    {p : Ω → ℝ} (hnc : ¬ ∃ c, ∀ᵐ x ∂μ, E x = c) (hp : IsThermalState μ E p) :
    ThermalEq μ E p μ E p :=
  (thermalEq_iff_coldness hnc hnc hp hp).mpr rfl

/-- **From the zeroth law to a temperature.** Whenever a relation between states is symmetric and
transitive (the zeroth law) and a thermometer is given, that is a family of states labelled by
readings, no two of them in equilibrium with each other, such that every state is in equilibrium
with one of them, the reading is a function of the state and two states are in equilibrium exactly
when their readings agree. This step is the passage to the classes of the relation; the content
of the present file is that the relation is the equilibrium of contact and that the reading is the
slope `dS/dU` of each body's own entropy (`thermalEq_iff_coldness`). -/
theorem empirical_temperature {S Θ : Type*} (eq : S → S → Prop)
    (hsymm : ∀ s t, eq s t → eq t s) (htrans : ∀ s t u, eq s t → eq t u → eq s u)
    (thermo : Θ → S) (hinj : ∀ a b, eq (thermo a) (thermo b) → a = b)
    (hcover : ∀ s, ∃ a, eq s (thermo a)) :
    ∃ θ : S → Θ, (∀ s t, eq s t ↔ θ s = θ t) ∧ ∀ a, θ (thermo a) = a := by
  choose θ hθ using hcover
  refine ⟨θ, fun s t => ⟨fun h => hinj _ _ (htrans _ _ _ (hsymm _ _ (hθ s))
    (htrans _ _ _ h (hθ t))), fun h => ?_⟩, fun a => (hinj _ _ (hθ (thermo a))).symm⟩
  have h1 := hθ s
  rw [h] at h1
  exact htrans _ _ _ h1 (hsymm _ _ (hθ t))

/-- **The temperature, from the zeroth law.** A family of bodies that can each hold more than one
energy, one of them (the thermometer `i₀`) with a range of parameters that covers the others. The
states are the thermal states of all the bodies. The zeroth law (`zeroth_law`), with the symmetry
of thermal equilibrium, is fed to `empirical_temperature`: there is a reading `θ` of every state,
two states of any two bodies are in thermal equilibrium exactly when their readings agree, and
the thermometer reads its own parameter. -/
theorem temperature_from_zeroth_law {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, SFinite (μ i)] (E : ∀ i, Ω i → ℝ)
    (hnc : ∀ i, ¬ ∃ c, ∀ᵐ x ∂μ i, E i x = c) (i₀ : ι)
    (hrange : ∀ i, interior {b | Admissible (μ i) (E i) b}
      ⊆ interior {b | Admissible (μ i₀) (E i₀) b}) :
    ∃ θ : (Σ i, {p : Ω i → ℝ // IsThermalState (μ i) (E i) p})
        → {β : ℝ // β ∈ interior {b | Admissible (μ i₀) (E i₀) b}},
      (∀ s t, ThermalEq (μ s.1) (E s.1) s.2.1 (μ t.1) (E t.1) t.2.1 ↔ θ s = θ t)
        ∧ ∀ β, θ ⟨i₀, gibbsDensity (μ i₀) (E i₀) β.1, isThermalState_gibbsDensity
            (measure_ne_zero_of_not_ae_const (hnc i₀)) β.2⟩ = β :=
  empirical_temperature
    (fun s t : (Σ i, {p : Ω i → ℝ // IsThermalState (μ i) (E i) p}) =>
      ThermalEq (μ s.1) (E s.1) s.2.1 (μ t.1) (E t.1) t.2.1)
    (fun s t h => thermalEq_symm (hnc s.1) (hnc t.1) s.2.2 t.2.2 h)
    (fun s t u h₁ h₂ => zeroth_law (hnc s.1) (hnc t.1) (hnc u.1) s.2.2 t.2.2 u.2.2 h₁ h₂)
    (fun β => ⟨i₀, gibbsDensity (μ i₀) (E i₀) β.1, isThermalState_gibbsDensity
      (measure_ne_zero_of_not_ae_const (hnc i₀)) β.2⟩)
    (fun a b h => Subtype.ext ((thermalEq_gibbs_iff (hnc i₀) (hnc i₀) a.2 b.2).mp h))
    (fun s => by
      obtain ⟨a, ha, hEa, -⟩ := s.2.2.ae_eq
      exact ⟨⟨a, hrange s.1 ha⟩, (thermalEq_iff_coldness (hnc s.1) (hnc i₀) s.2.2
        (isThermalState_gibbsDensity (measure_ne_zero_of_not_ae_const (hnc i₀))
          (hrange s.1 ha))).mpr (by
            rw [coldness_eq (hnc s.1) ha hEa, coldness_eq (hnc i₀) (hrange s.1 ha) rfl])⟩)

/-! ## 12. Sharpness: a body that cannot take up energy is no thermometer -/

/-- The energy of a two-level body. -/
def twoLevel (b : Bool) : ℝ := if b then 1 else 0

/-- The only state of the inert body (one state, energy zero). -/
theorem gibbsDensity_inert (β : ℝ) :
    gibbsDensity (Measure.count : Measure Unit) (fun _ => (0 : ℝ)) β = fun _ => 1 := by
  have hu : (Measure.count : Measure Unit).real Set.univ = 1 := by
    have h : (Set.univ : Set Unit) = {()} := by
      ext x
      simp
    rw [Measure.real, h, Measure.count_singleton, ENNReal.toReal_one]
  funext x
  simp [gibbsDensity, partitionFn, hu]

/-- **The hypothesis that every body can hold more than one energy cannot be dropped.** An inert
body (one state) is in thermal equilibrium with a two-level body at coldness `0` and with the same
two-level body at coldness `1`, yet these two are not in thermal equilibrium with each other. -/
theorem inert_body_breaks_transitivity :
    ThermalEq (Measure.count : Measure Bool) twoLevel (gibbsDensity Measure.count twoLevel 0)
        (Measure.count : Measure Unit) (fun _ => 0) (fun _ => 1)
      ∧ ThermalEq (Measure.count : Measure Unit) (fun _ => 0) (fun _ => 1)
        (Measure.count : Measure Bool) twoLevel (gibbsDensity Measure.count twoLevel 1)
      ∧ ¬ThermalEq (Measure.count : Measure Bool) twoLevel
        (gibbsDensity Measure.count twoLevel 0)
        (Measure.count : Measure Bool) twoLevel (gibbsDensity Measure.count twoLevel 1) := by
  have hnc : ¬ ∃ c, ∀ᵐ x ∂(Measure.count : Measure Bool), twoLevel x = c :=
    not_ae_const_count (i := true) (j := false) (by simp [twoLevel])
  have hint : ∀ β : ℝ, β ∈ interior {b | Admissible (Measure.count : Measure Bool) twoLevel b} :=
    fun β => mem_interior_admissible_of_finite twoLevel β
  have hintU : ∀ β : ℝ,
      β ∈ interior {b | Admissible (Measure.count : Measure Unit) (fun _ => (0 : ℝ)) b} :=
    fun β => mem_interior_admissible_of_finite _ β
  have hμB : (Measure.count : Measure Bool) ≠ 0 := measure_ne_zero_of_not_ae_const hnc
  have hμU : (Measure.count : Measure Unit) ≠ 0 := by
    intro h
    have h1 : (Measure.count : Measure Unit) {()} = 0 := by
      rw [h, Measure.coe_zero, Pi.zero_apply]
    rw [Measure.count_singleton] at h1
    exact one_ne_zero h1
  refine ⟨?_, ?_, ?_⟩
  · have h := thermalEq_of_common hμB hμU (thermal_of_mem_interior (hint 0))
      (thermal_of_mem_interior (hintU 0))
    rwa [gibbsDensity_inert] at h
  · have h := thermalEq_of_common hμU hμB (thermal_of_mem_interior (hintU 1))
      (thermal_of_mem_interior (hint 1))
    rwa [gibbsDensity_inert] at h
  · rw [thermalEq_gibbs_iff hnc hnc (hint 0) (hint 1)]
    norm_num

/-! ## 13. Headline -/

/-- **T-0001: the zeroth law, and temperature as a state variable.** Three bodies that can each
hold more than one energy, in thermal states. (1) Thermal equilibrium is transitive. (2) Each body
carries a number read off itself alone, the slope of its own entropy function at its own energy.
(3) Any two of the bodies are in thermal equilibrium exactly when these numbers agree. (4) Thermal
equilibrium is symmetric, and (5) each body is in thermal equilibrium with a copy of itself. -/
theorem T0001 {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₃] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃} [SFinite μ₁]
    [SFinite μ₂] [SFinite μ₃] {E₁ : Ω₁ → ℝ} {E₂ : Ω₂ → ℝ} {E₃ : Ω₃ → ℝ} {p₁ : Ω₁ → ℝ}
    {p₂ : Ω₂ → ℝ} {p₃ : Ω₃ → ℝ} (hnc₁ : ¬ ∃ c, ∀ᵐ x ∂μ₁, E₁ x = c)
    (hnc₂ : ¬ ∃ c, ∀ᵐ x ∂μ₂, E₂ x = c) (hnc₃ : ¬ ∃ c, ∀ᵐ x ∂μ₃, E₃ x = c)
    (hp₁ : IsThermalState μ₁ E₁ p₁) (hp₂ : IsThermalState μ₂ E₂ p₂)
    (hp₃ : IsThermalState μ₃ E₃ p₃) :
    (ThermalEq μ₁ E₁ p₁ μ₂ E₂ p₂ → ThermalEq μ₂ E₂ p₂ μ₃ E₃ p₃ → ThermalEq μ₁ E₁ p₁ μ₃ E₃ p₃)
      ∧ HasDerivAt (eqEntropy μ₁ E₁) (coldness μ₁ E₁ p₁) (energy μ₁ E₁ p₁)
      ∧ HasDerivAt (eqEntropy μ₂ E₂) (coldness μ₂ E₂ p₂) (energy μ₂ E₂ p₂)
      ∧ HasDerivAt (eqEntropy μ₃ E₃) (coldness μ₃ E₃ p₃) (energy μ₃ E₃ p₃)
      ∧ (ThermalEq μ₁ E₁ p₁ μ₂ E₂ p₂ ↔ coldness μ₁ E₁ p₁ = coldness μ₂ E₂ p₂)
      ∧ (ThermalEq μ₂ E₂ p₂ μ₃ E₃ p₃ ↔ coldness μ₂ E₂ p₂ = coldness μ₃ E₃ p₃)
      ∧ (ThermalEq μ₁ E₁ p₁ μ₃ E₃ p₃ ↔ coldness μ₁ E₁ p₁ = coldness μ₃ E₃ p₃)
      ∧ (ThermalEq μ₁ E₁ p₁ μ₂ E₂ p₂ → ThermalEq μ₂ E₂ p₂ μ₁ E₁ p₁)
      ∧ ThermalEq μ₁ E₁ p₁ μ₁ E₁ p₁ :=
  ⟨zeroth_law hnc₁ hnc₂ hnc₃ hp₁ hp₂ hp₃, hp₁.hasDerivAt hnc₁, hp₂.hasDerivAt hnc₂,
    hp₃.hasDerivAt hnc₃, thermalEq_iff_coldness hnc₁ hnc₂ hp₁ hp₂,
    thermalEq_iff_coldness hnc₂ hnc₃ hp₂ hp₃, thermalEq_iff_coldness hnc₁ hnc₃ hp₁ hp₃,
    thermalEq_symm hnc₁ hnc₂ hp₁ hp₂, thermalEq_refl hnc₁ hp₁⟩

end

end W51_T0001

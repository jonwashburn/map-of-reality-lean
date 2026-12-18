import Mathlib

-- Derive that relative frequencies of outcomes in repeated measurements converge to the Born probabilities.

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace W35J.Q0098

def additiveWeight (w : ℝ → ℝ) : Prop :=
  w 1 = 1 ∧ (∀ x, 0 ≤ x → 0 ≤ w x) ∧
  ∀ x y, 0 ≤ x → 0 ≤ y → w (Real.sqrt (x ^ 2 + y ^ 2)) = w x + w y

theorem square_weight : additiveWeight (fun x => x ^ 2) :=
  ⟨one_pow _, fun x _ => sq_nonneg x,
    fun x y _ _ => Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))⟩

theorem unique_weight {w : ℝ → ℝ} (hw : additiveWeight w) (r : ℝ) (hr : 0 ≤ r) :
    w r = r ^ 2 := by
  let f := fun x => w (Real.sqrt x)
  have add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : f (x + y) = f x + f y := by
    have h := hw.2.2 _ _ (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
    rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at h
    exact h
  have mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : f x ≤ f y := by
    have eq := add x (y - x) hx (sub_nonneg.mpr h)
    rw [add_sub_cancel] at eq
    exact eq.symm ▸ le_add_of_nonneg_right (hw.2.1 _ (Real.sqrt_nonneg (y - x)))
  have rep (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : f (n * x) = n * f x := by
    induction n with
    | zero =>
      have h := add 0 0 le_rfl le_rfl
      simp only [Nat.cast_zero, zero_mul, add_zero] at h ⊢
      linarith
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add _ _ (by positivity) hx, ih, add_mul, one_mul]
  have integer (n : ℕ) : f n = n := by
    have h : f 1 = 1 := by simp [f, hw.1]
    simpa only [mul_one, h] using rep n 1 zero_le_one
  have bounds (n : ℕ) : (n : ℝ) * f (r ^ 2) ≤ n * r ^ 2 + 1 ∧
      (n : ℝ) * r ^ 2 ≤ n * f (r ^ 2) + 1 := by
    let k := ⌊(n : ℝ) * r ^ 2⌋₊
    have lo : (k : ℝ) ≤ n * r ^ 2 := Nat.floor_le (by positivity)
    have hi : (n : ℝ) * r ^ 2 < k + 1 := Nat.lt_floor_add_one _
    have lo' := mono (Nat.cast_nonneg k) lo
    have hi' := mono (by positivity) hi.le
    rw [integer k, rep n _ (sq_nonneg r)] at lo'
    rw [rep n _ (sq_nonneg r), ← Nat.cast_succ, integer, Nat.cast_succ] at hi'
    constructor <;> linarith
  have le {a b : ℝ} (h : ∀ n : ℕ, (n : ℝ) * a ≤ n * b + 1) : a ≤ b := by
    by_contra! gt
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (a - b))
    linarith [(div_lt_iff₀ (sub_pos.mpr gt)).mp hn, h n]
  have h : f (r ^ 2) = r ^ 2 := le_antisymm (le fun n => (bounds n).1) (le fun n => (bounds n).2)
  simpa only [f, Real.sqrt_sq hr] using h

variable {α : Type*}

def branches {E : Type*} [NormedAddCommGroup E] (v : α → E)
    (h : HasSum (fun i => ‖v i‖ ^ 2) 1) : PMF α :=
  ⟨fun i => ENNReal.ofReal (‖v i‖ ^ 2), by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg ‖v i‖) h.summable,
      h.tsum_eq, ENNReal.ofReal_one]⟩

def frequency (s : Set α) (ω : ℕ → α) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, s.indicator (1 : α → ℝ) (ω i)) / (n : ℝ)

theorem frequency_eq_count (s : Set α) (ω : ℕ → α) (n : ℕ) [DecidablePred (· ∈ s)] :
    frequency s ω n = ((Finset.range n).filter (fun i => ω i ∈ s)).card / (n : ℝ) := by
  simp only [frequency, Set.indicator_apply, Pi.one_apply, Finset.sum_boole]

variable [MeasurableSpace α]

def trials (p : PMF α) : Measure (ℕ → α) :=
  Measure.infinitePi (fun _ : ℕ => p.toMeasure)

theorem probability (p : PMF α) : IsProbabilityMeasure (trials p) := by
  unfold trials
  infer_instance

theorem event_frequency (p : PMF α) {s : Set α} (hs : MeasurableSet s) :
    ∀ᵐ ω ∂trials p, Tendsto (frequency s ω) atTop (𝓝 (p.toMeasure.real s)) := by
  let Y := s.indicator (1 : α → ℝ)
  let X : ℕ → (ℕ → α) → ℝ := fun i ω => Y (ω i)
  have mY : Measurable Y := measurable_const.indicator hs
  have intY : Integrable Y p.toMeasure := (integrable_const (1 : ℝ)).indicator hs
  have indep : iIndepFun X (trials p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => p.toMeasure) (X := fun _ => Y) (fun _ => mY)
  have mp (i : ℕ) : MeasurePreserving (fun ω : ℕ → α => ω i) (trials p) p.toMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => p.toMeasure) i
  have same (i : ℕ) : IdentDistrib (X i) (X 0) (trials p) (trials p) := by
    have he : IdentDistrib (fun ω : ℕ → α => ω i) (fun ω : ℕ → α => ω 0)
        (trials p) (trials p) :=
      ⟨(mp i).measurable.aemeasurable, (mp 0).measurable.aemeasurable,
        (mp i).map_eq.trans (mp 0).map_eq.symm⟩
    exact he.comp mY
  have avg : (∫ ω, X 0 ω ∂trials p) = p.toMeasure.real s :=
    ((mp 0).hasLaw.integral_comp intY.aestronglyMeasurable).trans (integral_indicator_one hs)
  rw [← avg]
  exact strong_law_ae_real X ((mp 0).integrable_comp_of_integrable intY)
    (fun _ _ h => indep.indepFun h) same

variable [MeasurableSingletonClass α]

theorem all_outcomes [Countable α] {E : Type*} [NormedAddCommGroup E] (v : α → E)
    (h : HasSum (fun i => ‖v i‖ ^ 2) 1) :
    ∀ᵐ ω ∂trials (branches v h), ∀ a : α,
      Tendsto (frequency {a} ω) atTop (𝓝 (‖v a‖ ^ 2)) := by
  rw [ae_all_iff]
  intro a
  have mass : (branches v h).toMeasure.real {a} = ‖v a‖ ^ 2 := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
    exact ENNReal.toReal_ofReal (sq_nonneg ‖v a‖)
  rw [← mass]
  exact event_frequency _ (measurableSet_singleton a)

def tensorWeights (c : α → ℂ) (w : ℝ → ℝ) (μ : Measure (ℕ → α)) : Prop :=
  ∀ (s : Finset ℕ) (x : s → α),
    (μ.map s.restrict) {x} = ENNReal.ofReal (w ‖∏ i, c (x i)‖)

theorem tensor_weights (c : α → ℂ) (h : HasSum (fun i => ‖c i‖ ^ 2) 1) :
    tensorWeights c (fun r => r ^ 2) (trials (branches c h)) := by
  intro s x
  change ((trials (branches c h)).map s.restrict) {x} = ENNReal.ofReal (‖∏ i, c (x i)‖ ^ 2)
  rw [trials, Measure.infinitePi_map_restrict, Measure.pi_singleton, norm_prod,
    ← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg (fun i _ => sq_nonneg ‖c (x i)‖)]
  apply Finset.prod_congr rfl
  intro i _
  exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

theorem unique_trials [Countable α] (c : α → ℂ) (h : HasSum (fun i => ‖c i‖ ^ 2) 1)
    {w : ℝ → ℝ} (hw : additiveWeight w) {μ : Measure (ℕ → α)} (ht : tensorWeights c w μ) :
    μ = trials (branches c h) := by
  apply IsProjectiveLimit.unique _ (Measure.isProjectiveLimit_infinitePi
    (fun _ : ℕ => (branches c h).toMeasure))
  intro s
  apply Measure.ext_of_singleton
  intro x
  rw [ht s x, unique_weight hw _ (norm_nonneg _), ← tensor_weights c h s x, trials,
    Measure.infinitePi_map_restrict]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem parseval (b : HilbertBasis α ℂ H) (ψ : H) (hψ : ‖ψ‖ = 1) :
    HasSum (fun i => ‖inner ℂ (b i) ψ‖ ^ 2) 1 := by
  have h := (b.hasSum_inner_mul_inner ψ ψ).mapL Complex.reCLM
  have pair (i : α) : inner ℂ ψ (b i) * inner ℂ (b i) ψ =
      ((‖inner ℂ (b i) ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm ψ (b i), mul_comm, Complex.mul_conj, Complex.sq_norm]
  simpa only [pair, inner_self_eq_norm_sq_to_K, hψ, RCLike.ofReal_one, one_pow,
    Complex.reCLM_apply, Complex.ofReal_re, Complex.one_re] using h

theorem born_frequencies [Countable α] (b : HilbertBasis α ℂ H) (ψ : H) (hψ : ‖ψ‖ = 1) :
    ∃ μ : Measure (ℕ → α), IsProbabilityMeasure μ ∧
      tensorWeights (fun i => inner ℂ (b i) ψ) (fun r => r ^ 2) μ ∧
      (∀ w, additiveWeight w → ∀ ν, tensorWeights (fun i => inner ℂ (b i) ψ) w ν → ν = μ) ∧
      (∀ᵐ ω ∂μ, ∀ a : α, Tendsto (frequency {a} ω) atTop
        (𝓝 (‖inner ℂ (b a) ψ‖ ^ 2))) := by
  have h := parseval b ψ hψ
  exact ⟨trials (branches _ h), probability _, tensor_weights _ h,
    fun _ hw _ ht => unique_trials _ h hw ht, all_outcomes _ h⟩

end W35J.Q0098

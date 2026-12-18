import Mathlib

-- Q-0181 | Derive weak values from weak measurements followed by postselection and their range beyond the eigenvalue spectrum.

noncomputable section

namespace W35F.Q0181

open Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

section Coupling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def kick (A : E →L[ℂ] E) (g : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ℝ (g • (I • A))

theorem kick_zero (A : E →L[ℂ] E) : kick A 0 = 1 := by
  simp [kick, NormedSpace.exp_zero]

theorem reverse_kick (A : E →L[ℂ] E) (g : ℝ) :
    kick A (-g) * kick A g = 1 := by
  unfold kick
  rw [neg_smul, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

theorem kick_adjoint {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (g : ℝ) :
    star (kick A g) = kick A (-g) := by
  simp [kick, NormedSpace.star_exp, star_smul, hA.star_eq, RCLike.star_def]

theorem kick_inner {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (g : ℝ) (x y : E) :
    ⟪kick A g x, kick A g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    kick_adjoint hA, ← ContinuousLinearMap.mul_apply, reverse_kick,
    ContinuousLinearMap.one_apply]

theorem kick_norm {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (g : ℝ) (x : E) :
    ‖kick A g x‖ = ‖x‖ := by
  have h := kick_inner hA g x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖kick A g x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg x, norm_nonneg (kick A g x)]

theorem kick_deriv (A : E →L[ℂ] E) :
    HasDerivAt (kick A) (I • A) 0 := by
  simpa [kick, NormedSpace.exp_zero] using
    hasDerivAt_exp_smul_const (I • A) (0 : ℝ)

theorem weak_coupling (A : E →L[ℂ] E) :
    Tendsto (kick A) (𝓝 0) (𝓝 1) := by
  simpa only [kick_zero] using (kick_deriv A).continuousAt.tendsto

-- The two system vectors are the amplitudes of the pointer's two arms.
def controlled (A : E →L[ℂ] E) (g : ℝ) (p : E × E) : E × E :=
  (p.1, kick A g p.2)

theorem controlled_unitary {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (g : ℝ)
    (x y : E × E) :
    controlled A (-g) (controlled A g x) = x ∧
    ⟪(controlled A g x).1, (controlled A g y).1⟫_ℂ +
      ⟪(controlled A g x).2, (controlled A g y).2⟫_ℂ =
      ⟪x.1, y.1⟫_ℂ + ⟪x.2, y.2⟫_ℂ := by
  unfold controlled
  simp only [kick_inner hA, ← ContinuousLinearMap.mul_apply, reverse_kick,
    ContinuousLinearMap.one_apply, Prod.mk.eta, and_self]

def amplitude (A : E →L[ℂ] E) (ψ φ : E) (g : ℝ) : ℂ := ⟪φ, kick A g ψ⟫_ℂ

theorem amplitude_zero (A : E →L[ℂ] E) (ψ φ : E) :
    amplitude A ψ φ 0 = ⟪φ, ψ⟫_ℂ := by
  rw [amplitude, kick_zero, ContinuousLinearMap.one_apply]

theorem amplitude_deriv (A : E →L[ℂ] E) (ψ φ : E) :
    HasDerivAt (amplitude A ψ φ) (I * ⟪φ, A ψ⟫_ℂ) 0 := by
  let eval := (ContinuousLinearMap.apply ℂ E ψ).restrictScalars ℝ
  let project := (innerSL ℂ φ).restrictScalars ℝ
  have d := project.hasFDerivAt.comp_hasDerivAt 0
    (eval.hasFDerivAt.comp_hasDerivAt 0 (kick_deriv A))
  change HasDerivAt (amplitude A ψ φ) ⟪φ, I • A ψ⟫_ℂ 0 at d
  rwa [inner_smul_right] at d

end Coupling


section Readout

def total (a b : ℂ) : ℝ := normSq a + normSq b

-- Z reads the arms directly. Y reads them in the basis (1, ±i)/√2.
def zPlus (a b : ℂ) : ℝ := normSq a / total a b
def zMinus (a b : ℂ) : ℝ := normSq b / total a b
def yPlus (a b : ℂ) : ℝ := (normSq (a - I * b) / 2) / total a b
def yMinus (a b : ℂ) : ℝ := (normSq (a + I * b) / 2) / total a b

def readY (a b : ℂ) : ℝ := yPlus a b - yMinus a b
def readZ (a b : ℂ) : ℝ := zPlus a b - zMinus a b

theorem total_pos {a : ℂ} (ha : a ≠ 0) (b : ℂ) : 0 < total a b :=
  add_pos_of_pos_of_nonneg (normSq_pos.mpr ha) (normSq_nonneg b)

theorem readout_probabilities {a b : ℂ} (h : 0 < total a b) :
    0 ≤ zPlus a b ∧ 0 ≤ zMinus a b ∧ zPlus a b + zMinus a b = 1 ∧
    0 ≤ yPlus a b ∧ 0 ≤ yMinus a b ∧ yPlus a b + yMinus a b = 1 := by
  unfold zPlus zMinus yPlus yMinus
  refine ⟨div_nonneg (normSq_nonneg _) h.le, div_nonneg (normSq_nonneg _) h.le,
    ?_, div_nonneg (div_nonneg (normSq_nonneg _) zero_le_two) h.le,
    div_nonneg (div_nonneg (normSq_nonneg _) zero_le_two) h.le, ?_⟩
  · rw [← add_div]
    exact div_self h.ne'
  · rw [← add_div, div_eq_iff h.ne', one_mul, normSq_sub, normSq_add, normSq_mul,
      normSq_I, total]
    ring

-- Factor the two real contrasts together before dividing by coupling strength.
theorem readout_factorization (a b : ℂ) :
    ((readY a b : ℂ) + (readZ a b : ℂ) * I) =
      (-I * conj (a + b) * (b - a)) / (total a b : ℂ) := by
  unfold readY readZ yPlus yMinus zPlus zMinus
  rw [← sub_div, ← sub_div]
  apply Complex.ext
  · rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.normSq_apply]
    ring
  · rw [Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.normSq_apply]
    ring

end Readout

section Limit

theorem ratio_at_zero {a : ℂ} (ha : a ≠ 0) (d : ℂ) :
    -I * conj (a + a) * (I * d) / (total a a : ℂ) = d / a := by
  rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr (total_pos ha a).ne') ha, total,
    Complex.ofReal_add, ← Complex.mul_conj, map_add]
  calc
    _ = -(I * I) * (a * conj a + a * conj a) * d := by ring
    _ = _ := by rw [I_mul_I]; ring

theorem meter_limit {b : ℝ → ℂ} {a d : ℂ} (h0 : b 0 = a) (ha : a ≠ 0)
    (hd : HasDerivAt b (I * d) 0) :
    Tendsto (fun g : ℝ => ((readY a (b g) : ℂ) + (readZ a (b g) : ℂ) * I) / (g : ℂ))
      (𝓝[≠] 0) (𝓝 (d / a)) := by
  have hb : Tendsto b (𝓝[≠] 0) (𝓝 a) := by
    rw [← h0]
    exact tendsto_nhdsWithin_of_tendsto_nhds hd.continuousAt
  have h1 : Tendsto (fun g => -I * conj (a + b g)) (𝓝[≠] 0) (𝓝 (-I * conj (a + a))) :=
    tendsto_const_nhds.mul
      (Complex.continuous_conj.continuousAt.tendsto.comp (tendsto_const_nhds.add hb))
  have h2 : Tendsto (fun g : ℝ => (g : ℂ)⁻¹ * (b g - a)) (𝓝[≠] 0) (𝓝 (I * d)) := by
    simpa only [zero_add, h0, Complex.real_smul, Complex.ofReal_inv] using
      hd.tendsto_slope_zero
  have h3 : Tendsto (fun g => (total a (b g) : ℂ)) (𝓝[≠] 0) (𝓝 (total a a : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.add (Complex.continuous_normSq.continuousAt.tendsto.comp hb))
  have lim := (h1.mul h2).div h3 (Complex.ofReal_ne_zero.mpr (total_pos ha a).ne')
  rw [ratio_at_zero ha] at lim
  refine lim.congr' (Eventually.of_forall fun g => ?_)
  simp only [Pi.div_apply, readout_factorization]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def weakValue (A : E →L[ℂ] E) (ψ φ : E) : ℂ := ⟪φ, A ψ⟫_ℂ / ⟪φ, ψ⟫_ℂ

theorem measured_weak_value (A : E →L[ℂ] E) {ψ φ : E} (h : ⟪φ, ψ⟫_ℂ ≠ 0) :
    Tendsto (fun g => readY ⟪φ, ψ⟫_ℂ (amplitude A ψ φ g) / g)
      (𝓝[≠] 0) (𝓝 (weakValue A ψ φ).re) ∧
    Tendsto (fun g => readZ ⟪φ, ψ⟫_ℂ (amplitude A ψ φ g) / g)
      (𝓝[≠] 0) (𝓝 (weakValue A ψ φ).im) := by
  have lim := meter_limit (amplitude_zero A ψ φ) h (amplitude_deriv A ψ φ)
  constructor
  · simpa [Function.comp_def, Complex.div_ofReal_re, weakValue] using
      Complex.continuous_re.continuousAt.tendsto.comp lim
  · simpa [Function.comp_def, Complex.div_ofReal_im, weakValue] using
      Complex.continuous_im.continuousAt.tendsto.comp lim

omit [CompleteSpace E] in
theorem eigenstate_calibration {A : E →L[ℂ] E} {ψ φ : E} {r : ℂ}
    (he : A ψ = r • ψ) (h : ⟪φ, ψ⟫_ℂ ≠ 0) : weakValue A ψ φ = r := by
  rw [weakValue, he, inner_smul_right, mul_div_cancel_right₀ _ h]

end Limit


section Selection

def halfAmp : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem half_sq : normSq halfAmp = 1 / 2 := by
  rw [halfAmp, map_inv₀, normSq_ofReal, Real.mul_self_sqrt zero_le_two, one_div]

theorem half_weight (a : ℂ) : normSq (halfAmp * a) = normSq a / 2 := by
  rw [normSq_mul, half_sq]
  ring

theorem half_total (a b : ℂ) : total (halfAmp * a) (halfAmp * b) = total a b / 2 := by
  rw [total, half_weight, half_weight, total, add_div]

theorem split_basis (a b : ℂ) :
    total (halfAmp * (a - I * b)) (halfAmp * (a + I * b)) = total a b := by
  rw [half_total, total, normSq_add, normSq_sub, normSq_mul, normSq_I, total]
  ring

theorem balanced_readout (a b : ℂ) :
    readY (halfAmp * a) (halfAmp * b) = readY a b ∧
    readZ (halfAmp * a) (halfAmp * b) = readZ a b := by
  have hm : I * (halfAmp * b) = halfAmp * (I * b) := by ring
  unfold readY readZ yPlus yMinus zPlus zMinus
  rw [hm, ← mul_add, ← mul_sub, half_total, half_weight, half_weight, half_weight, half_weight]
  constructor <;> ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def prepare (ψ : E) : E × E := (halfAmp • ψ, halfAmp • ψ)

def select (φ : E) (p : E × E) : ℂ × ℂ := (⟪φ, p.1⟫_ℂ, ⟪φ, p.2⟫_ℂ)

theorem prepare_unit {ψ : E} (h : ‖ψ‖ = 1) :
    ‖(prepare ψ).1‖ ^ 2 + ‖(prepare ψ).2‖ ^ 2 = 1 := by
  simp only [prepare, norm_smul, h, mul_one, ← Complex.normSq_eq_norm_sq, half_sq]
  norm_num

variable [CompleteSpace E]

def pointer (A : E →L[ℂ] E) (ψ φ : E) (g : ℝ) : ℂ × ℂ :=
  select φ (controlled A g (prepare ψ))

def success (A : E →L[ℂ] E) (ψ φ : E) (g : ℝ) : ℝ :=
  total (pointer A ψ φ g).1 (pointer A ψ φ g).2

theorem pointer_formula (A : E →L[ℂ] E) (ψ φ : E) (g : ℝ) :
    pointer A ψ φ g = (halfAmp * ⟪φ, ψ⟫_ℂ, halfAmp * amplitude A ψ φ g) := by
  simp [pointer, select, controlled, prepare, map_smul, amplitude]

theorem success_formula (A : E →L[ℂ] E) (ψ φ : E) (g : ℝ) :
    success A ψ φ g = (normSq ⟪φ, ψ⟫_ℂ + normSq (amplitude A ψ φ g)) / 2 := by
  rw [success, pointer_formula]
  exact half_total _ _

theorem success_zero (A : E →L[ℂ] E) (ψ φ : E) :
    success A ψ φ 0 = normSq ⟪φ, ψ⟫_ℂ := by
  rw [success_formula, amplitude_zero]
  ring

theorem success_bounds {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {ψ φ : E}
    (hp : ‖ψ‖ = 1) (hf : ‖φ‖ = 1) (h : ⟪φ, ψ⟫_ℂ ≠ 0) (g : ℝ) :
    0 < normSq ⟪φ, ψ⟫_ℂ / 2 ∧ normSq ⟪φ, ψ⟫_ℂ / 2 ≤ success A ψ φ g ∧
      success A ψ φ g ≤ 1 := by
  rw [success_formula]
  have hsq (x : E) (hx : ‖x‖ = 1) : normSq ⟪φ, x⟫_ℂ ≤ 1 := by
    rw [normSq_eq_norm_sq]
    have hl := norm_inner_le_norm (𝕜 := ℂ) φ x
    rw [hf, hx, one_mul] at hl
    nlinarith [norm_nonneg ⟪φ, x⟫_ℂ]
  refine ⟨half_pos (normSq_pos.mpr h), ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (normSq_nonneg _)) zero_le_two
  · unfold amplitude
    linarith [hsq ψ hp, hsq (kick A g ψ) ((kick_norm hA g ψ).trans hp)]

def meterY (A : E →L[ℂ] E) (ψ φ : E) (g : ℝ) : ℝ :=
  readY (pointer A ψ φ g).1 (pointer A ψ φ g).2

def meterZ (A : E →L[ℂ] E) (ψ φ : E) (g : ℝ) : ℝ :=
  readZ (pointer A ψ φ g).1 (pointer A ψ φ g).2

theorem weak_measurement {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {ψ φ : E}
    (hp : ‖ψ‖ = 1) (hf : ‖φ‖ = 1) (h : ⟪φ, ψ⟫_ℂ ≠ 0) :
    (∀ g, 0 < success A ψ φ g ∧ success A ψ φ g ≤ 1) ∧
    Tendsto (fun g => meterY A ψ φ g / g) (𝓝[≠] 0) (𝓝 (weakValue A ψ φ).re) ∧
    Tendsto (fun g => meterZ A ψ φ g / g) (𝓝[≠] 0) (𝓝 (weakValue A ψ φ).im) := by
  constructor
  · intro g
    obtain ⟨hp', hl, hu⟩ := success_bounds hA hp hf h g
    exact ⟨hp'.trans_le hl, hu⟩
  · have y (g : ℝ) : meterY A ψ φ g = readY ⟪φ, ψ⟫_ℂ (amplitude A ψ φ g) := by
      rw [meterY, pointer_formula]
      exact (balanced_readout _ _).1
    have z (g : ℝ) : meterZ A ψ φ g = readZ ⟪φ, ψ⟫_ℂ (amplitude A ψ φ g) := by
      rw [meterZ, pointer_formula]
      exact (balanced_readout _ _).2
    simp only [y, z]
    exact measured_weak_value A h

end Selection

section Detector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def rotateY (p : E × E) : E × E :=
  (halfAmp • (p.1 - I • p.2), halfAmp • (p.1 + I • p.2))

theorem select_after_read (φ : E) (p : E × E) :
    select φ (rotateY p) =
      (halfAmp * ((select φ p).1 - I * (select φ p).2),
        halfAmp * ((select φ p).1 + I * (select φ p).2)) := by
  simp only [select, rotateY, inner_smul_right, inner_add_right, inner_sub_right]

theorem postselected_y_frequencies (φ : E) (p : E × E) :
    let a := (select φ p).1
    let b := (select φ p).2
    yPlus a b = normSq (select φ (rotateY p)).1 / total a b ∧
      yMinus a b = normSq (select φ (rotateY p)).2 / total a b := by
  simp only [select_after_read, half_weight, yPlus, yMinus, and_self]

variable [CompleteSpace E]

theorem selection_continuity (A : E →L[ℂ] E) (ψ φ : E) :
    Tendsto (success A ψ φ) (𝓝 0) (𝓝 (normSq ⟪φ, ψ⟫_ℂ)) := by
  have hb := (amplitude_deriv A ψ φ).continuousAt
  rw [← success_zero A ψ φ]
  change ContinuousAt (success A ψ φ) 0
  rw [show success A ψ φ = fun g => (normSq ⟪φ, ψ⟫_ℂ + normSq (amplitude A ψ φ g)) / 2 from
    funext (success_formula A ψ φ)]
  exact (continuousAt_const.add (Complex.continuous_normSq.continuousAt.comp hb)).div_const 2

end Detector

section Pauli

abbrev Qubit := EuclideanSpace ℂ (Fin 2)

def spinX : Qubit →L[ℂ] Qubit :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin !![(0 : ℂ), 1; 1, 0])

theorem spin_zero (v : Qubit) : spinX v 0 = v 1 := by
  change (Matrix.toEuclideanLin !![(0 : ℂ), 1; 1, 0] v) 0 = _
  simp [Matrix.toEuclideanLin_apply, dotProduct, Fin.sum_univ_two]

theorem spin_one (v : Qubit) : spinX v 1 = v 0 := by
  change (Matrix.toEuclideanLin !![(0 : ℂ), 1; 1, 0] v) 1 = _
  simp [Matrix.toEuclideanLin_apply, dotProduct, Fin.sum_univ_two]

theorem spin_self_adjoint : IsSelfAdjoint spinX := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪spinX x, y⟫_ℂ = ⟪x, spinX y⟫_ℂ
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    spin_zero, spin_one, add_comm]

theorem spin_sq : spinX ^ 2 = 1 := by
  ext v i
  fin_cases i <;> simp [sq, ContinuousLinearMap.mul_apply, spin_zero, spin_one]

theorem spectrum_bound (z : ℂ) (hz : z ∈ spectrum ℂ spinX) : z = 1 ∨ z = -1 := by
  have h := spectrum.pow_mem_pow spinX 2 hz
  rw [spin_sq, spectrum.one_eq, Set.mem_singleton_iff] at h
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm)

-- The input is raw 0. Only the final projection varies with z.
def raw (z : ℂ) : Qubit := !₂[(1 : ℂ), conj z]

theorem raw_zero (z : ℂ) : raw z 0 = 1 := rfl

theorem raw_one (z : ℂ) : raw z 1 = conj z := rfl

theorem raw_ne (z : ℂ) : raw z ≠ 0 := by
  intro h
  have e := congrArg (fun v : Qubit => v 0) h
  change (1 : ℂ) = 0 at e
  exact one_ne_zero e

theorem raw_inner (z : ℂ) : ⟪raw z, raw 0⟫_ℂ = 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    raw_zero, raw_one]

theorem raw_element (z : ℂ) : ⟪raw z, spinX (raw 0)⟫_ℂ = z := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    spin_zero, spin_one, raw_zero, raw_one]

theorem raw_norm (z : ℂ) : ‖raw z‖ ^ 2 = 1 + normSq z := by
  have q : ⟪raw z, raw z⟫_ℂ = 1 + (normSq z : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, raw_zero, raw_one, ← Complex.mul_conj, mul_comm]
  rw [inner_self_eq_norm_sq_to_K] at q
  apply Complex.ofReal_injective
  push_cast
  exact q

theorem raw_initial : ‖raw 0‖ = 1 := by
  have q := raw_norm 0
  simp only [map_zero, add_zero] at q
  nlinarith [norm_nonneg (raw 0)]

def finalState (z : ℂ) : Qubit := NormedSpace.normalize (raw z)

theorem final_unit (z : ℂ) : ‖finalState z‖ = 1 :=
  NormedSpace.norm_normalize (raw_ne z)

theorem overlap (z : ℂ) : ⟪finalState z, raw 0⟫_ℂ = (‖raw z‖ : ℂ)⁻¹ := by
  rw [finalState, NormedSpace.normalize, ← Complex.coe_smul, inner_smul_left,
    raw_inner, mul_one, Complex.conj_ofReal, Complex.ofReal_inv]

theorem nonorthogonal (z : ℂ) : ⟪finalState z, raw 0⟫_ℂ ≠ 0 := by
  rw [overlap]
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (raw_ne z)))

theorem spin_weak_value (z : ℂ) : weakValue spinX (raw 0) (finalState z) = z := by
  rw [weakValue, div_eq_iff (nonorthogonal z), overlap, finalState, NormedSpace.normalize,
    ← Complex.coe_smul, inner_smul_left, raw_element, Complex.conj_ofReal, Complex.ofReal_inv,
    mul_comm]

theorem selection_cost (z : ℂ) :
    success spinX (raw 0) (finalState z) 0 = 1 / (1 + normSq z) := by
  rw [success_zero, overlap, map_inv₀, normSq_ofReal, ← sq, raw_norm, one_div]

theorem all_complex_readings (z : ℂ) :
    (∀ g, 0 < success spinX (raw 0) (finalState z) g ∧
      success spinX (raw 0) (finalState z) g ≤ 1) ∧
    Tendsto (fun g => meterY spinX (raw 0) (finalState z) g / g)
      (𝓝[≠] 0) (𝓝 z.re) ∧
    Tendsto (fun g => meterZ spinX (raw 0) (finalState z) g / g)
      (𝓝[≠] 0) (𝓝 z.im) := by
  simpa only [spin_weak_value] using weak_measurement spin_self_adjoint raw_initial
    (final_unit z) (nonorthogonal z)


theorem in_spectrum {v : Qubit} (hv : v ≠ 0) {z : ℂ}
    (he : spinX v = z • v) : z ∈ spectrum ℂ spinX := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have hzero : (u : Qubit →L[ℂ] Qubit) v = 0 := by
    rw [hu, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, he, sub_self]
  have h := congrArg (fun L : Qubit →L[ℂ] Qubit => L v) u.inv_mul
  simp only [ContinuousLinearMap.mul_apply, hzero, map_zero, ContinuousLinearMap.one_apply] at h
  exact hv h.symm

theorem spin_spectrum : spectrum ℂ spinX = {1, -1} := by
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact spectrum_bound z
  · rintro (rfl | rfl)
    · apply in_spectrum (raw_ne 1)
      ext i
      fin_cases i <;> simp [spin_zero, spin_one, raw_zero, raw_one]
    · apply in_spectrum (raw_ne (-1))
      ext i
      fin_cases i <;> simp [spin_zero, spin_one, raw_zero, raw_one]

theorem arbitrarily_far (B : ℝ) :
    ∃ φ : Qubit, ‖φ‖ = 1 ∧ ⟪φ, raw 0⟫_ℂ ≠ 0 ∧
      (∀ g, 0 < success spinX (raw 0) φ g) ∧
      ∀ᶠ g in 𝓝[≠] (0 : ℝ), ∀ r ∈ spectrum ℂ spinX,
        r.re + B < meterY spinX (raw 0) φ g / g := by
  let z : ℂ := ((B + 2 : ℝ) : ℂ)
  obtain ⟨hs, hy, _⟩ := all_complex_readings z
  refine ⟨finalState z, final_unit z, nonorthogonal z, fun g => (hs g).1, ?_⟩
  have h : B + 1 < z.re := by simp [z]
  filter_upwards [hy.eventually (lt_mem_nhds h)] with g hg
  intro r hr
  change B + 1 < meterY spinX (raw 0) (finalState z) g / g at hg
  rcases spectrum_bound r hr with rfl | rfl <;> simp only [one_re, neg_re] <;> linarith

end Pauli


section Range

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem normalized_selection (A : E →L[ℂ] E) (ψ v : E)
    (h : ⟪v, ψ⟫_ℂ = 1) :
    ‖NormedSpace.normalize v‖ = 1 ∧
    ⟪NormedSpace.normalize v, ψ⟫_ℂ ≠ 0 ∧
    weakValue A ψ (NormedSpace.normalize v) = ⟪v, A ψ⟫_ℂ := by
  have hv : v ≠ 0 := by
    intro e
    rw [e, inner_zero_left] at h
    exact zero_ne_one h
  refine ⟨NormedSpace.norm_normalize hv, ?_⟩
  have e (x : E) : ⟪NormedSpace.normalize v, x⟫_ℂ =
      (‖v‖ : ℂ)⁻¹ * ⟪v, x⟫_ℂ := by
    rw [NormedSpace.normalize, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
      Complex.ofReal_inv]
  have hn : (‖v‖ : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
  rw [weakValue, e ψ, h, mul_one, e (A ψ), div_eq_iff hn, mul_comm]
  exact ⟨hn, rfl⟩

-- The component of Aψ orthogonal to ψ allows the numerator to vary freely.
theorem range_off_eigenstates (A : E →L[ℂ] E) {ψ : E} (hp : ‖ψ‖ = 1)
    (he : ∀ r : ℂ, A ψ ≠ r • ψ) (z : ℂ) :
    ∃ φ, ‖φ‖ = 1 ∧ ⟪φ, ψ⟫_ℂ ≠ 0 ∧ weakValue A ψ φ = z := by
  let r := ⟪ψ, A ψ⟫_ℂ
  let w := A ψ - r • ψ
  have hw : w ≠ 0 := sub_ne_zero.mpr (he r)
  have hpp : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hp]; norm_num
  have hpw : ⟪ψ, w⟫_ℂ = 0 := by
    rw [show w = A ψ - r • ψ from rfl, inner_sub_right, inner_smul_right, hpp, mul_one]
    exact sub_self r
  have hwp : ⟪w, ψ⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hpw, map_zero]
  have hwa : ⟪w, A ψ⟫_ℂ = ⟪w, w⟫_ℂ := by
    have decomp : A ψ = w + r • ψ := (sub_add_cancel _ _).symm
    rw [decomp, inner_add_right, inner_smul_right, hwp, mul_zero, add_zero]
  have hww : ⟪w, w⟫_ℂ ≠ 0 := by
    rw [inner_self_eq_norm_sq_to_K]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
  let v := ψ + conj ((z - r) / ⟪w, w⟫_ℂ) • w
  have hv : ⟪v, ψ⟫_ℂ = 1 := by
    simp only [v, inner_add_left, inner_smul_left, hpp, hwp, mul_zero, add_zero]
  have hvA : ⟪v, A ψ⟫_ℂ = z := by
    rw [show v = ψ + conj ((z - r) / ⟪w, w⟫_ℂ) • w from rfl, inner_add_left,
      inner_smul_left, starRingEnd_self_apply, hwa, div_mul_cancel₀ _ hww]
    change r + (z - r) = z
    ring
  obtain ⟨h1,h2,h3⟩ := normalized_selection A ψ v hv
  exact ⟨_, h1, h2, h3.trans hvA⟩

end Range

end W35F.Q0181

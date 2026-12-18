import Mathlib

/- Derive the Einstein model's exponential freeze-out of lattice heat capacity at low temperature.
Each of the 3N modes has a fixed ground energy and the same positive gap d.
The canonical sums and temperature derivative describe k > 0 and T > 0.
The limits approach zero temperature from above. -/

noncomputable section
open Filter Topology Finset Real
namespace W35I.M0071

def level (b d : ℝ) (n : ℕ) : ℝ := b + d * n

def boltzmann (k T E : ℝ) := exp (-E / (k * T))

def ratio (k d T : ℝ) := exp (-(d / k / T))

def modeZ (k b d T : ℝ) := boltzmann k T b / (1 - ratio k d T)

def modeU (k b d T : ℝ) := b + d * ratio k d T / (1 - ratio k d T)

def leading (k d T : ℝ) := k * (d / k / T) ^ 2 * ratio k d T

def modeC (k d T : ℝ) := leading k d T / (1 - ratio k d T) ^ 2

variable {k d T : ℝ}

theorem ratio_lt_one (hk : 0 < k) (hd : 0 < d) (hT : 0 < T) :
    ratio k d T < 1 := by
  rw [ratio, exp_lt_one_iff]
  exact neg_neg_of_pos (by positivity)

theorem modeZ_pos (hk : 0 < k) (hd : 0 < d) (hT : 0 < T) (b : ℝ) :
    0 < modeZ k b d T :=
  div_pos (exp_pos _) (sub_pos.mpr (ratio_lt_one hk hd hT))

theorem weight_geometric (k b d T : ℝ) (n : ℕ) :
    boltzmann k T (level b d n) = boltzmann k T b * ratio k d T ^ n := by
  unfold level boltzmann ratio
  rw [← exp_nat_mul, ← exp_add]
  congr 1
  ring

theorem ladder (hk : 0 < k) (hd : 0 < d) (hT : 0 < T) (b : ℝ) :
    HasSum (fun n => boltzmann k T (level b d n)) (modeZ k b d T) ∧
    HasSum (fun n => level b d n * boltzmann k T (level b d n))
      (modeU k b d T * modeZ k b d T) := by
  have hr := ratio_lt_one hk hd hT
  have hp : 0 < ratio k d T := exp_pos _
  have hz := hasSum_geometric_of_lt_one hp.le hr
  have he := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖ratio k d T‖ < 1 by rwa [Real.norm_of_nonneg hp.le])
  constructor
  · rw [modeZ, div_eq_mul_inv]
    exact (hz.mul_left _).congr_fun (weight_geometric k b d T)
  · have hid : modeU k b d T * modeZ k b d T =
        b * (boltzmann k T b * (1 - ratio k d T)⁻¹) +
        d * boltzmann k T b * (ratio k d T / (1 - ratio k d T)^2) := by
      unfold modeU modeZ
      have hn := (sub_pos.mpr hr).ne'
      field_simp
    rw [hid]
    apply (((hz.mul_left _).mul_left _).add (he.mul_left _)).congr_fun
    intro n
    rw [weight_geometric, level]
    ring

theorem product_sum {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} {x y : ℝ}
    (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun z : ι × κ => f z.1 * g z.2) (x * y) :=
  hf.mul hg (hf.summable.norm.mul_norm hg.summable.norm).of_norm

variable {m : ℕ}

def energy (b D : Fin m → ℝ) (n : Fin m → ℕ) := ∑ i, level (b i) (D i) (n i)

def canonicalMean (k : ℝ) (b D : Fin m → ℝ) (T : ℝ) :=
  (∑' n, energy b D n * boltzmann k T (energy b D n)) /
  (∑' n, boltzmann k T (energy b D n))

def heatCapacity (k : ℝ) (b D : Fin m → ℝ) := deriv (canonicalMean k b D)

theorem energy_cons (b D : Fin (m+1) → ℝ) (z : ℕ × (Fin m → ℕ)) :
    energy b D (Fin.consEquiv (fun _ => ℕ) z) =
      level (b 0) (D 0) z.1 + energy (fun i => b i.succ) (fun i => D i.succ) z.2 := by
  change energy b D (Fin.cons z.1 z.2) = _
  unfold energy
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem weight_add (k T E F : ℝ) :
    boltzmann k T (E + F) = boltzmann k T E * boltzmann k T F := by
  unfold boltzmann
  rw [neg_add, add_div, exp_add]

theorem joint_sums (hk : 0 < k) (hT : 0 < T) (b D : Fin m → ℝ) (hD : ∀ i, 0 < D i) :
    HasSum (fun n => boltzmann k T (energy b D n)) (∏ i, modeZ k (b i) (D i) T) ∧
    HasSum (fun n => energy b D n * boltzmann k T (energy b D n))
      ((∑ i, modeU k (b i) (D i) T) * ∏ i, modeZ k (b i) (D i) T) := by
  induction m with
  | zero =>
    constructor
    · simp [energy, boltzmann]
    · simp [energy]
  | succ m ih =>
    obtain ⟨hz, he⟩ := ladder hk (hD 0) hT (b 0)
    obtain ⟨hz', he'⟩ := ih (fun i => b i.succ) (fun i => D i.succ) (fun i => hD i.succ)
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    constructor
    · apply (Fin.consEquiv (n := m) (fun _ => ℕ)).hasSum_iff.mp
      apply (product_sum hz hz').congr_fun
      intro z
      rw [Function.comp_apply, energy_cons, weight_add]
    · apply (Fin.consEquiv (n := m) (fun _ => ℕ)).hasSum_iff.mp
      have h := (product_sum he hz').add (product_sum hz he')
      rw [show ∀ a b c e : ℝ, (a+b)*(c*e) = a*c*e + c*(b*e) by intros; ring]
      apply h.congr_fun
      intro z
      rw [Function.comp_apply, energy_cons, weight_add]
      ring

theorem canonical_evaluation (hk : 0 < k) (hT : 0 < T) (b D : Fin m → ℝ)
    (hD : ∀ i, 0 < D i) :
    (0 < ∑' n, boltzmann k T (energy b D n)) ∧
      canonicalMean k b D T = ∑ i, modeU k (b i) (D i) T := by
  obtain ⟨hz, he⟩ := joint_sums hk hT b D hD
  have hp : 0 < ∏ i, modeZ k (b i) (D i) T :=
    prod_pos (fun i _ => modeZ_pos hk (hD i) hT (b i))
  unfold canonicalMean
  rw [he.tsum_eq, hz.tsum_eq]
  exact ⟨hp, mul_div_cancel_right₀ _ hp.ne'⟩

theorem mode_derivative (hk : 0 < k) (hd : 0 < d) (hT : 0 < T) (b : ℝ) :
    HasDerivAt (modeU k b d) (modeC k d T) T := by
  have hr : 1 - ratio k d T ≠ 0 := (sub_pos.mpr (ratio_lt_one hk hd hT)).ne'
  have hq : HasDerivAt (ratio k d) (ratio k d T * ((d / k) / T^2)) T := by
    have h := ((hasDerivAt_const T (d / k)).fun_div (hasDerivAt_id' T) hT.ne').neg.exp
    simp only [zero_mul, mul_one, zero_sub, neg_div, neg_neg] at h
    exact h
  have h := (((hq.const_mul d).fun_div (hq.const_sub 1) hr).const_add b)
  convert h using 1
  unfold modeC leading
  field_simp
  ring

theorem lattice_derivative (hk : 0 < k) (hT : 0 < T) (b D : Fin m → ℝ)
    (hD : ∀ i, 0 < D i) :
    HasDerivAt (canonicalMean k b D) (∑ i, modeC k (D i) T) T := by
  apply HasDerivAt.congr_of_eventuallyEq
    (HasDerivAt.fun_sum (A := fun i => modeU k (b i) (D i))
      (A' := fun i => modeC k (D i) T) (fun i _ => mode_derivative hk (hD i) hT (b i)))
  filter_upwards [lt_mem_nhds hT] with t ht
  exact (canonical_evaluation hk ht b D hD).2

theorem scaled_temperature (hk : 0 < k) (hd : 0 < d) :
    Tendsto (fun T => d / k / T) (𝓝[>] 0) atTop := by
  simpa only [div_eq_mul_inv] using
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (div_pos hd hk)

theorem denominator_limit (hk : 0 < k) (hd : 0 < d) :
    Tendsto (fun T => (1 - ratio k d T) ^ 2) (𝓝[>] 0) (𝓝 1) := by
  have hq : Tendsto (ratio k d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (scaled_temperature hk hd)
  simpa only [sub_zero, one_pow] using ((tendsto_const_nhds (x := (1:ℝ))).sub hq).pow 2

theorem mode_power_limit (hk : 0 < k) (hd : 0 < d) (p : ℝ) :
    Tendsto (fun T : ℝ => modeC k d T / T ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h := (isLittleO_rpow_exp_atTop (2+p)).tendsto_div_nhds_zero.comp
    (scaled_temperature hk hd)
  have g := (h.const_mul (k / (d/k)^p)).div (denominator_limit hk hd) one_ne_zero
  simp only [Function.comp_apply, mul_zero, zero_div] at g
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hx := div_pos hd hk
  simp only [Pi.div_apply]
  unfold modeC leading ratio
  rw [Real.rpow_add (div_pos hx ht'), Real.rpow_two, Real.div_rpow hx.le ht'.le, exp_neg]
  have hn := (Real.rpow_pos_of_pos hx p).ne'
  field_simp

theorem lattice_power_limit (hk : 0 < k) (b D : Fin m → ℝ) (hD : ∀ i, 0 < D i) (p : ℝ) :
    Tendsto (fun T : ℝ => heatCapacity k b D T / T ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_finset_sum (f := fun i T => modeC k (D i) T / T ^ p)
    (a := fun _ => (0:ℝ)) univ (fun i _ => mode_power_limit hk (hD i) p)
  simp only [sum_const_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [heatCapacity, (lattice_derivative hk ht b D hD).deriv, sum_div]

theorem einstein_capacity (hk : 0 < k) (hd : 0 < d) (hT : 0 < T)
    (N : ℕ) (b : Fin (3*N) → ℝ) :
    heatCapacity k b (fun _ => d) T =
      (3 * (N:ℝ)) * k * (d/(k*T))^2 * exp (-(d/(k*T))) /
        (1 - exp (-(d/(k*T))))^2 := by
  rw [heatCapacity, (lattice_derivative hk hT b (fun _ => d) (fun _ => hd)).deriv]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, modeC, leading, ratio]
  rw [show d / k / T = d / (k*T) by ring]
  ring

theorem einstein_freeze_out (hk : 0 < k) (hd : 0 < d)
    {N : ℕ} (hN : 0 < N) (b : Fin (3*N) → ℝ) :
    Tendsto (fun T : ℝ => heatCapacity k b (fun _ => d) T /
      ((3 * (N:ℝ)) * k * (d/(k*T))^2 * exp (-(d/(k*T))))) (𝓝[>] 0) (𝓝 1) := by
  have h := (denominator_limit hk hd).inv₀ one_ne_zero
  rw [inv_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [einstein_capacity hk hd ht', ratio, show d / k / t = d / (k*t) by ring]
  have hp : 0 < (3 * (N:ℝ)) * k * (d/(k*t))^2 * exp (-(d/(k*t))) := by positivity
  rw [div_right_comm, div_self hp.ne', one_div]

theorem lattice_vanishes (hk : 0 < k) (b D : Fin m → ℝ) (hD : ∀ i, 0 < D i) :
    Tendsto (heatCapacity k b D) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.rpow_zero, div_one] using lattice_power_limit hk b D hD 0

end W35I.M0071

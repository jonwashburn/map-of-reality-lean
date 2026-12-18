import Mathlib

/-!
# W48 Q-0124: Born approximation for scattering

Catalog statement (verbatim):
"Derive the first Born approximation, giving the scattering amplitude as the Fourier transform
of the potential."

## Setting

* `E` is any real inner product space of dimension three (`Module.finrank ℝ E = 3`), with its
  volume measure.
* The stationary Schrödinger equation is `-c Δψ + V ψ = e ψ`, with `c > 0` (the constant
  `ħ² / 2m`, kept general), energy `e > 0` and wave number `k = kOf c e = sqrt (e / c)`.
* The potential `V : E → ℝ` is measurable, bounded (`|V x| ≤ M`) and of bounded reach
  (`V x = 0` for `‖x‖ > R₀`). Nothing else is asked of it: it need not be continuous, round or
  small. Smallness enters only in the existence theorems, where it is stated.
* `IsSol c V e ψ`: `ψ` solves the equation in the weak (distributional) sense: for every smooth
  compactly supported `χ`, `∫ ψ (-c Δχ + (V - e) χ) = 0`, with Mathlib's Laplacian `Δ`.
* `planeWave kin x = e^{i kin·x}` is the incoming wave, with `‖kin‖ = k`.
* `Outgoing k u f`: `u` is an outgoing spherical wave with amplitude `f`, that is
  `r e^{-ikr} u(x) - f(x / r) → 0` as `r = ‖x‖ → ∞`, uniformly in the direction. This is the
  textbook statement `u ≈ f(n) e^{ikr} / r`.
* `IsScatt c V e kin ψ f`: `ψ` is a scattering state with scattering amplitude `f`: `ψ` is
  continuous, solves the equation weakly, and `ψ - planeWave kin` is outgoing with amplitude `f`.
* `sph k y = e^{ik‖y‖} / ‖y‖` is the outgoing spherical wave; the outgoing Green function is
  `-sph k (x - y) / (4π c)`.

## Main results

* `fund_sol`: `∫ sph k y (Δχ + k² χ)(x + y) dy = -4π χ(x)` for every test function `χ`: the
  outgoing spherical wave is the fundamental solution of the Helmholtz operator in three
  dimensions. This derives the three-dimensional Green function.
* `conv_weak`, `conv_far`: the Green potential `x ↦ ∫ sph k (x - y) g(y) dy` of a bounded source
  of bounded reach solves `(Δ + k²) u = -4π g` weakly and is outgoing with amplitude
  `n ↦ ∫ e^{-ik n·y} g(y) dy`.
* `outgoing_unique`: a continuous weak solution of the free equation `(Δ + k²) w = 0` that is
  outgoing (with any amplitude) vanishes identically. No decay rate is assumed beyond the
  outgoing condition itself.
* `outgoing_amp_unique`: the amplitude of an outgoing wave is determined by the wave.
* `ls_of_scatt`: every scattering state obeys the Lippmann-Schwinger equation
  `ψ(x) = e^{i kin·x} - (1/4πc) ∫ sph k (x - y) V(y) ψ(y) dy`, and its scattering amplitude is
  `f(n) = amp c V e ψ n = -(1/4πc) ∫ e^{-ik n·y} V(y) ψ(y) dy` for every unit vector `n`.
  The Lippmann-Schwinger equation is a theorem here, not a hypothesis.
* `scatt_of_ls`: conversely every continuous solution of the Lippmann-Schwinger equation is a
  scattering state with amplitude `amp`.
* `born_eq_amp`, `born_fourier`: the first Born amplitude (the amplitude formula with the state
  replaced by the incoming wave) is `-(1/4πc)` times the Fourier transform of the potential at
  the momentum transfer `k n - kin`:
  `born c V e kin n = -(1/4πc) 𝓕 V ((k n - kin) / 2π)`, with Mathlib's transform
  `𝓕 V (w) = ∫ e^{-2πi v·w} V(v) dv`. These two hold for every `V`.
* `born_error`: if the state is within `ε` of the incoming wave everywhere, the exact amplitude
  is within `ε ∫|V| / (4πc)` of the Born amplitude.
* `born_approximation`: the statements above gathered for a given scattering state.
* `exists_ls`, `born_weak`: if `M R₀² < c` (a weak potential), the Born series converges:
  there is exactly one scattering state, it is within `γ / (1 - γ)` of the incoming wave with
  `γ = M R₀² / c`, and its amplitude is within `γ / (1 - γ) · ∫|V| / (4πc)` of the Born
  amplitude. Here the closeness of the state to the incoming wave is proved, not assumed.

## What is not in this file

* Potentials of unbounded reach (Yukawa, Coulomb) are outside the scope: the potential is
  bounded and vanishes beyond a finite radius.
* The reduction of the Fourier transform of a round potential to the one-dimensional integral
  `(1/q) ∫ r V(r) sin (q r) dr` is not treated.
* Scattering states are continuous weak solutions; the regularity theory showing that every
  locally integrable weak solution has a continuous representative is not treated.
* Existence of the scattering state is proved for weak potentials (`M R₀² < c`) only; for
  stronger potentials the theorems `ls_of_scatt`, `born_error` and `born_approximation` apply to
  any scattering state that is given.
-/

open MeasureTheory Complex Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace W48_Q0124

/-- The wavenumber `k = sqrt (e / c)`. -/
noncomputable def kOf (c e : ℝ) : ℝ := Real.sqrt (e / c)

/-- The outgoing spherical wave `e^{ik|y|} / |y|`. -/
noncomputable def sph {E : Type*} [NormedAddCommGroup E] (k : ℝ) (y : E) : ℂ :=
  cexp (I * k * ‖y‖) / ‖y‖

/-- The plane wave `e^{i kin·x}`. -/
noncomputable def planeWave {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (kin : E) (x : E) : ℂ := cexp (I * (inner ℝ kin x : ℝ))

/-- Weak (distributional) form of the stationary equation `-c Δψ + V ψ = e ψ`: the pairing of
`ψ` with `-c Δχ + (V - e) χ` vanishes for every smooth compactly supported test function `χ`. -/
def IsSol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (c : ℝ) (V : E → ℝ) (e : ℝ) (ψ : E → ℂ) : Prop :=
  ∀ χ : E → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    ∫ x, ψ x * (-(c : ℂ) * Δ χ x + ((V x - e : ℝ) : ℂ) * χ x) = 0

/-- Far away, `u` is the outgoing spherical wave `f(n) e^{ik|x|} / |x|` in every direction `n`,
uniformly in the direction: `|x| e^{-ik|x|} u(x) - f(x/|x|)` tends to zero as `|x|` grows. -/
def Outgoing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℝ) (u : E → ℂ)
    (f : E → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ →
    ‖(‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * u x - f (‖x‖⁻¹ • x)‖ ≤ ε

/-- A smooth profile `Φ` on the line with `Φ (r ^ 2) = F r * (e^{ikr} / r)` for `r ≥ 0`,
vanishing near the origin. -/
theorem qa_profile (k : ℝ) {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) {δ : ℝ} (hδ : 0 < δ)
    (hF0 : ∀ r, r ≤ δ → F r = 0) :
    ∃ Φ : ℝ → ℂ, ContDiff ℝ ∞ Φ ∧
      (∀ r : ℝ, 0 ≤ r → Φ (r ^ 2) = F r * (cexp (I * k * r) / r)) ∧
      (∀ s : ℝ, s < δ ^ 2 → Φ s = 0) := by
  have hz : ∀ s : ℝ, s < δ ^ 2 →
      F (Real.sqrt s) * (cexp (I * k * (Real.sqrt s : ℝ)) / (Real.sqrt s : ℝ)) = 0 := by
    intro s hs
    rw [hF0 _ ((Real.sqrt_lt' hδ).2 hs).le, zero_mul]
  refine ⟨fun s : ℝ => F (Real.sqrt s) * (cexp (I * k * (Real.sqrt s : ℝ)) / (Real.sqrt s : ℝ)),
    ?_, ?_, hz⟩
  · refine contDiff_iff_contDiffAt.2 fun s => ?_
    rcases lt_or_ge 0 s with hs | hs
    · have h1 : ContDiffAt ℝ ∞ Real.sqrt s := Real.contDiffAt_sqrt hs.ne'
      have h2 : ContDiffAt ℝ ∞ (fun s : ℝ => ((Real.sqrt s : ℝ) : ℂ)) s :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp s h1
      have h3 : ((Real.sqrt s : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 hs).ne'
      simp only [div_eq_mul_inv]
      exact (hF.contDiffAt.comp s h1).mul (((contDiffAt_const.mul h2).cexp).mul (h2.inv h3))
    · have h0 : (fun s : ℝ => F (Real.sqrt s) *
          (cexp (I * k * (Real.sqrt s : ℝ)) / (Real.sqrt s : ℝ))) =ᶠ[𝓝 s] (0 : ℝ → ℂ) := by
        filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hs (pow_pos hδ 2))] with u hu
        exact hz u hu
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · intro r hr
    simp only [Real.sqrt_sq hr]

/-- The second derivative of a smooth function in a direction `v`, as the second derivative of
its restriction to the line through `y` with direction `v`. -/
theorem qa_dir2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    (hf : ContDiff ℝ ∞ f) (y v : E) :
    iteratedFDeriv ℝ 2 f y ![v, v] = deriv (deriv (fun t : ℝ => f (y + t • v))) 0 := by
  have hL : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add y
  have h1 : deriv (fun t : ℝ => f (y + t • v)) = fun t : ℝ => fderiv ℝ f (y + t • v) v :=
    funext fun t =>
      (((contDiff_infty_iff_fderiv.1 hf).1 (y + t • v)).hasFDerivAt.comp_hasDerivAt t (hL t)).deriv
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • v)) (fderiv ℝ (fderiv ℝ f) y v) 0 :=
    ((contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hf).2).1
      y).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hL 0) (by simp)
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • v) v)
      (fderiv ℝ (fderiv ℝ f) y v v) 0 :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp_hasDerivAt 0 h2
  rw [iteratedFDeriv_two_apply, h1, h3.deriv]
  simp

/-- The second derivative of `t ↦ Φ (‖y + t v‖ ^ 2)` at `t = 0`. -/
theorem qa_radial_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : ℝ → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (y v : E) :
    deriv (deriv (fun t : ℝ => Φ (‖y + t • v‖ ^ 2))) 0 =
      ((4 * (inner ℝ y v) ^ 2 : ℝ) : ℂ) * deriv (deriv Φ) (‖y‖ ^ 2) +
        ((2 * ‖v‖ ^ 2 : ℝ) : ℂ) * deriv Φ (‖y‖ ^ 2) := by
  have hd : Differentiable ℝ Φ := (contDiff_infty_iff_deriv.1 hΦ).1
  have hd2 : Differentiable ℝ (deriv Φ) :=
    (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hΦ).2).1
  have hL : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add y
  have hp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ‖y + t • v‖ ^ 2) (2 * inner ℝ (y + t • v) v) t :=
    fun t => (hL t).norm_sq
  have hq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 * inner ℝ (y + t • v) v) (2 * ‖v‖ ^ 2) t := by
    intro t
    have e : (fun t : ℝ => 2 * inner ℝ (y + t • v) v) =
        fun t : ℝ => 2 * (inner ℝ y v + t * ‖v‖ ^ 2) := by
      funext t
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [e]
    simpa using (((hasDerivAt_id' t).mul_const (‖v‖ ^ 2)).const_add (inner ℝ y v)).const_mul 2
  have h1 : deriv (fun t : ℝ => Φ (‖y + t • v‖ ^ 2)) =
      fun t : ℝ => (2 * inner ℝ (y + t • v) v) • deriv Φ (‖y + t • v‖ ^ 2) :=
    funext fun t => (HasDerivAt.scomp t (hd _).hasDerivAt (hp t)).deriv
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => deriv Φ (‖y + t • v‖ ^ 2))
      ((2 * inner ℝ (y + t • v) v) • deriv (deriv Φ) (‖y + t • v‖ ^ 2)) t :=
    fun t => HasDerivAt.scomp t (hd2 _).hasDerivAt (hp t)
  have h3 : HasDerivAt (fun t : ℝ => (2 * inner ℝ (y + t • v) v) • deriv Φ (‖y + t • v‖ ^ 2))
      ((2 * inner ℝ (y + (0 : ℝ) • v) v) •
          ((2 * inner ℝ (y + (0 : ℝ) • v) v) • deriv (deriv Φ) (‖y + (0 : ℝ) • v‖ ^ 2)) +
        (2 * ‖v‖ ^ 2) • deriv Φ (‖y + (0 : ℝ) • v‖ ^ 2)) 0 :=
    (hq 0).smul (h2 0)
  rw [h1, h3.deriv]
  simp only [zero_smul, add_zero, Complex.real_smul]
  push_cast
  ring

/-- The Laplacian of the radial function `y ↦ Φ (‖y‖ ^ 2)` in three dimensions. -/
theorem qa_lap_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h3 : Module.finrank ℝ E = 3) {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (y : E) :
    Δ (fun y : E => Φ (‖y‖ ^ 2)) y =
      ((4 * ‖y‖ ^ 2 : ℝ) : ℂ) * deriv (deriv Φ) (‖y‖ ^ 2) + 6 * deriv Φ (‖y‖ ^ 2) := by
  have hY : ContDiff ℝ ∞ (fun y : E => Φ (‖y‖ ^ 2)) := hΦ.comp (contDiff_norm_sq ℝ)
  have key : ∀ v : E, iteratedFDeriv ℝ 2 (fun y : E => Φ (‖y‖ ^ 2)) y ![v, v] =
      ((4 * (inner ℝ y v) ^ 2 : ℝ) : ℂ) * deriv (deriv Φ) (‖y‖ ^ 2) +
        ((2 * ‖v‖ ^ 2 : ℝ) : ℂ) * deriv Φ (‖y‖ ^ 2) := fun v =>
    (qa_dir2 hY y v).trans (qa_radial_line hΦ y v)
  have hc : ((Fintype.card (Fin (Module.finrank ℝ E)) : ℕ) : ℂ) = 3 := by
    rw [Fintype.card_fin, h3]
    norm_num
  have hs : ∑ i, ((4 * (inner ℝ y (stdOrthonormalBasis ℝ E i)) ^ 2 : ℝ) : ℂ) =
      ((4 * ‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, OrthonormalBasis.sum_sq_inner_left]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E)]
  simp only [key, OrthonormalBasis.norm_eq_one]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hc]
  push_cast
  ring

/-- The second derivative of `ρ ↦ ρ Φ (ρ ^ 2)`. -/
theorem qa_rPhi {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (r : ℝ) :
    deriv (deriv (fun ρ : ℝ => ρ • Φ (ρ ^ 2))) r =
      (r : ℂ) * (((4 * r ^ 2 : ℝ) : ℂ) * deriv (deriv Φ) (r ^ 2) + 6 * deriv Φ (r ^ 2)) := by
  have hd : Differentiable ℝ Φ := (contDiff_infty_iff_deriv.1 hΦ).1
  have hd2 : Differentiable ℝ (deriv Φ) :=
    (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hΦ).2).1
  have hsq : ∀ ρ : ℝ, HasDerivAt (fun ρ : ℝ => ρ ^ 2) (2 * ρ) ρ := fun ρ => by
    simpa using hasDerivAt_pow 2 ρ
  have hA : ∀ ρ : ℝ, HasDerivAt (fun ρ : ℝ => Φ (ρ ^ 2)) ((2 * ρ) • deriv Φ (ρ ^ 2)) ρ :=
    fun ρ => HasDerivAt.scomp ρ (hd _).hasDerivAt (hsq ρ)
  have hB : ∀ ρ : ℝ, HasDerivAt (fun ρ : ℝ => deriv Φ (ρ ^ 2))
      ((2 * ρ) • deriv (deriv Φ) (ρ ^ 2)) ρ :=
    fun ρ => HasDerivAt.scomp ρ (hd2 _).hasDerivAt (hsq ρ)
  have h1 : deriv (fun ρ : ℝ => ρ • Φ (ρ ^ 2)) =
      fun ρ : ℝ => ρ • ((2 * ρ) • deriv Φ (ρ ^ 2)) + (1 : ℝ) • Φ (ρ ^ 2) :=
    funext fun ρ => ((hasDerivAt_id' ρ).smul (hA ρ)).deriv
  have hC : HasDerivAt (fun ρ : ℝ => ρ • ((2 * ρ) • deriv Φ (ρ ^ 2)) + (1 : ℝ) • Φ (ρ ^ 2))
      (r • ((2 * r) • ((2 * r) • deriv (deriv Φ) (r ^ 2)) + ((2 : ℝ) * 1) • deriv Φ (r ^ 2)) +
          (1 : ℝ) • ((2 * r) • deriv Φ (r ^ 2)) + (1 : ℝ) • ((2 * r) • deriv Φ (r ^ 2))) r :=
    ((hasDerivAt_id' r).smul (((hasDerivAt_id' r).const_mul 2).smul (hB r))).add
      ((hA r).const_smul (1 : ℝ))
  rw [h1, hC.deriv]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The second derivative of `ρ ↦ F ρ e^{ikρ}`. -/
theorem qa_G2 (k : ℝ) {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (r : ℝ) :
    deriv (deriv (fun ρ : ℝ => F ρ * cexp (I * k * ρ))) r =
      cexp (I * k * r) * (deriv (deriv F) r + 2 * I * k * deriv F r - (k : ℂ) ^ 2 * F r) := by
  have hd : Differentiable ℝ F := (contDiff_infty_iff_deriv.1 hF).1
  have hd2 : Differentiable ℝ (deriv F) :=
    (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hF).2).1
  have he : ∀ ρ : ℝ, HasDerivAt (fun ρ : ℝ => cexp (I * k * ρ))
      (cexp (I * k * ρ) * (I * k)) ρ := by
    intro ρ
    simpa using (((hasDerivAt_id' ρ).ofReal_comp).const_mul (I * (k : ℂ))).cexp
  have h1 : deriv (fun ρ : ℝ => F ρ * cexp (I * k * ρ)) =
      fun ρ : ℝ => deriv F ρ * cexp (I * k * ρ) + F ρ * (cexp (I * k * ρ) * (I * k)) :=
    funext fun ρ => ((hd ρ).hasDerivAt.mul (he ρ)).deriv
  have h2 : HasDerivAt
      (fun ρ : ℝ => deriv F ρ * cexp (I * k * ρ) + F ρ * (cexp (I * k * ρ) * (I * k)))
      (deriv (deriv F) r * cexp (I * k * r) + deriv F r * (cexp (I * k * r) * (I * k)) +
        (deriv F r * (cexp (I * k * r) * (I * k)) +
          F r * (cexp (I * k * r) * (I * k) * (I * k)))) r :=
    ((hd2 r).hasDerivAt.mul (he r)).add ((hd r).hasDerivAt.mul ((he r).mul_const (I * k)))
  rw [h1, h2.deriv]
  linear_combination (F r * cexp (I * k * r) * (k : ℂ) ^ 2) * I_sq

/-- The radial test function `F(|y|) e^{ik|y|} / |y|`: smoothness, compact support, and the
value of `Δ + k²` on it. -/
theorem radial_test {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h3 : Module.finrank ℝ E = 3) (k : ℝ) {F : ℝ → ℂ}
    (hF : ContDiff ℝ ∞ F) {δ R : ℝ} (hδ : 0 < δ) (hF0 : ∀ r, r ≤ δ → F r = 0)
    (hFR : ∀ r, R ≤ r → F r = 0) :
    ContDiff ℝ ∞ (fun y : E => F ‖y‖ * sph k y) ∧
    HasCompactSupport (fun y : E => F ‖y‖ * sph k y) ∧
    ∀ y : E, Δ (fun y : E => F ‖y‖ * sph k y) y + (k : ℂ) ^ 2 * (F ‖y‖ * sph k y) =
      sph k y * (deriv (deriv F) ‖y‖ + 2 * I * k * deriv F ‖y‖) := by
  obtain ⟨Φ, hΦ, hΦr, hΦ0⟩ := qa_profile k hF hδ hF0
  have hY : (fun y : E => F ‖y‖ * sph k y) = fun y : E => Φ (‖y‖ ^ 2) :=
    funext fun y => (hΦr ‖y‖ (norm_nonneg y)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hY]
    exact hΦ.comp (contDiff_norm_sq ℝ)
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : E) R) (fun y hy => ?_)
    rw [mem_closedBall_zero_iff, not_le] at hy
    rw [hFR _ hy.le, zero_mul]
  · intro y
    have hs : sph k y = cexp (I * k * ‖y‖) / ‖y‖ := rfl
    rw [hY, qa_lap_sq h3 hΦ y, hs]
    rcases eq_or_lt_of_le (norm_nonneg y) with hy | hy
    · have h0 : Φ =ᶠ[𝓝 0] (0 : ℝ → ℂ) := by
        filter_upwards [Iio_mem_nhds (pow_pos hδ 2)] with s hs
        exact hΦ0 s hs
      have hd0 : deriv Φ 0 = 0 := h0.deriv_eq.trans (congrFun deriv_zero 0)
      rw [← hy]
      simp [hd0]
    · have heq : (fun ρ : ℝ => ρ • Φ (ρ ^ 2)) =ᶠ[𝓝 ‖y‖]
          fun ρ : ℝ => F ρ * cexp (I * k * ρ) := by
        filter_upwards [Ioi_mem_nhds hy] with ρ hρ
        have hρ' : (ρ : ℂ) ≠ 0 := by
          exact_mod_cast (mem_Ioi.1 hρ).ne'
        rw [hΦr ρ (mem_Ioi.1 hρ).le, Complex.real_smul]
        field_simp
      have h2 := heq.deriv.deriv_eq
      rw [qa_rPhi hΦ, qa_G2 k hF] at h2
      have hr : ((‖y‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hy.ne'
      have hA : ((4 * ‖y‖ ^ 2 : ℝ) : ℂ) * deriv (deriv Φ) (‖y‖ ^ 2) + 6 * deriv Φ (‖y‖ ^ 2) =
          cexp (I * k * ‖y‖) * (deriv (deriv F) ‖y‖ + 2 * I * k * deriv F ‖y‖ -
            (k : ℂ) ^ 2 * F ‖y‖) / (‖y‖ : ℂ) := by
        rw [eq_div_iff hr]
        linear_combination h2
      rw [hA]
      ring

/-! ## Directional derivatives of smooth functions -/

/-- A directional derivative of a smooth function is smooth. -/
theorem qb_contDiff_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℂ}
    (hu : ContDiff ℝ ∞ u) (w : E) : ContDiff ℝ ∞ (fun x => fderiv ℝ u x w) :=
  (ContinuousLinearMap.apply ℝ ℂ w).contDiff.comp (contDiff_infty_iff_fderiv.1 hu).2

/-- The derivative of a directional derivative, read off the second derivative. -/
theorem qb_fderiv_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℂ}
    (hu : ContDiff ℝ ∞ u) (w w' x : E) :
    fderiv ℝ (fun y => fderiv ℝ u y w) x w' = fderiv ℝ (fderiv ℝ u) x w' w :=
  DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp x
    ((contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hu).2).1 x).hasFDerivAt).fderiv w'

/-- The Laplacian of a smooth function is the sum of its second directional derivatives along
the standard orthonormal basis. -/
theorem qb_lap_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u : E → ℂ} (hu : ContDiff ℝ ∞ u) (x : E) :
    Δ u x = ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (stdOrthonormalBasis ℝ E i)) x
      (stdOrthonormalBasis ℝ E i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, qb_fderiv_dir hu]
  rfl

/-! ## Integration by parts -/

/-- Integration by parts in one direction; the second factor has compact support. -/
theorem qb_ibp_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f g : E → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (w : E) :
    ∫ x, f x * fderiv ℝ g x w = -∫ x, fderiv ℝ f x w * g x := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (contDiff_infty_iff_fderiv.1 hf).1 (contDiff_infty_iff_fderiv.1 hg).1
  · exact ((qb_contDiff_dir hf w).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hgc.mul_left (f := fun x => fderiv ℝ f x w))
  · exact (hf.continuous.mul (qb_contDiff_dir hg w).continuous).integrable_of_hasCompactSupport
      ((hgc.fderiv_apply ℝ w).mul_left (f := f))
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hgc.mul_left (f := f))

/-- **Green's second identity without boundary terms.** For smooth `u` and smooth compactly
supported `v`, the Laplacian can be moved from one factor to the other under the integral. -/
theorem lap_ibp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u v : E → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    ∫ x, Δ u x * v x = ∫ x, u x * Δ v x := by
  calc ∫ x, Δ u x * v x
      = ∫ x, ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (stdOrthonormalBasis ℝ E i)) x
          (stdOrthonormalBasis ℝ E i) * v x := by
        simp only [qb_lap_eq hu, Finset.sum_mul]
    _ = ∑ i, ∫ x, fderiv ℝ (fun y => fderiv ℝ u y (stdOrthonormalBasis ℝ E i)) x
          (stdOrthonormalBasis ℝ E i) * v x :=
        integral_finset_sum _ fun i _ =>
          ((qb_contDiff_dir (qb_contDiff_dir hu (stdOrthonormalBasis ℝ E i))
            (stdOrthonormalBasis ℝ E i)).continuous.mul
              hv.continuous).integrable_of_hasCompactSupport
            (hvc.mul_left (f := fun x =>
              fderiv ℝ (fun y => fderiv ℝ u y (stdOrthonormalBasis ℝ E i)) x
                (stdOrthonormalBasis ℝ E i)))
    _ = ∑ i, ∫ x, u x * fderiv ℝ (fun y => fderiv ℝ v y (stdOrthonormalBasis ℝ E i)) x
          (stdOrthonormalBasis ℝ E i) :=
        Finset.sum_congr rfl fun i _ => by
          have h1 := qb_ibp_one (qb_contDiff_dir hu (stdOrthonormalBasis ℝ E i)) hv hvc
            (stdOrthonormalBasis ℝ E i)
          have h2 := qb_ibp_one hu (qb_contDiff_dir hv (stdOrthonormalBasis ℝ E i))
            (hvc.fderiv_apply ℝ (stdOrthonormalBasis ℝ E i)) (stdOrthonormalBasis ℝ E i)
          rw [h2, h1, neg_neg]
    _ = ∫ x, ∑ i, u x * fderiv ℝ (fun y => fderiv ℝ v y (stdOrthonormalBasis ℝ E i)) x
          (stdOrthonormalBasis ℝ E i) :=
        (integral_finset_sum _ fun i _ =>
          (hu.continuous.mul (qb_contDiff_dir (qb_contDiff_dir hv (stdOrthonormalBasis ℝ E i))
            (stdOrthonormalBasis ℝ E i)).continuous).integrable_of_hasCompactSupport
            (((hvc.fderiv_apply ℝ (stdOrthonormalBasis ℝ E i)).fderiv_apply ℝ
              (stdOrthonormalBasis ℝ E i)).mul_left (f := u))).symm
    _ = ∫ x, u x * Δ v x := by
        simp only [qb_lap_eq hv, Finset.mul_sum]

/-! ## Translation, continuity and support of the Laplacian -/

/-- The Laplacian commutes with translation of the argument. -/
theorem lap_translate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u : E → ℂ} (x y : E) :
    Δ (fun z => u (x + z)) y = Δ u (x + y) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_comp_add_left]

/-- The Laplacian of a smooth function is continuous. -/
theorem lap_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u : E → ℂ} (hu : ContDiff ℝ ∞ u) : Continuous (Δ u) := by
  have h : Δ u = fun x => ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (stdOrthonormalBasis ℝ E i)) x
      (stdOrthonormalBasis ℝ E i) := funext (qb_lap_eq hu)
  rw [h]
  exact continuous_finset_sum _ fun i _ =>
    (qb_contDiff_dir (qb_contDiff_dir hu (stdOrthonormalBasis ℝ E i))
      (stdOrthonormalBasis ℝ E i)).continuous

/-- The Laplacian of a compactly supported function has compact support. -/
theorem lap_compactSupport {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u : E → ℂ} (hu : HasCompactSupport u) :
    HasCompactSupport (Δ u) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact (hu.iteratedFDeriv 2).comp_left
    (g := fun L : E [×2]→L[ℝ] ℂ =>
      ∑ i, L ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]) (by simp)

/-! ## The plane wave -/

/-- The derivative of the plane wave: the wave itself times its real-linear phase. -/
theorem qb_planeWave_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (kin x : E) :
    HasFDerivAt (planeWave kin)
      (planeWave kin x • (I • Complex.ofRealCLM.comp (innerSL ℝ kin))) x :=
  (I • Complex.ofRealCLM.comp (innerSL ℝ kin)).hasFDerivAt.cexp

/-- The plane wave is smooth. -/
theorem planeWave_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (kin : E) : ContDiff ℝ ∞ (planeWave kin) :=
  Complex.contDiff_exp.comp (I • Complex.ofRealCLM.comp (innerSL ℝ kin)).contDiff

/-- The plane wave is an eigenfunction of the Laplacian with eigenvalue `-‖kin‖ ^ 2`. -/
theorem lap_planeWave {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (kin x : E) :
    Δ (planeWave kin) x = -((‖kin‖ ^ 2 : ℝ) : ℂ) * planeWave kin x := by
  have h1 : fderiv ℝ (planeWave kin) = fun y =>
      planeWave kin y • (I • Complex.ofRealCLM.comp (innerSL ℝ kin)) :=
    funext fun y => (qb_planeWave_hasFDerivAt kin y).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (planeWave kin)) x =
      (planeWave kin x • (I • Complex.ofRealCLM.comp (innerSL ℝ kin))).smulRight
        (I • Complex.ofRealCLM.comp (innerSL ℝ kin)) := by
    rw [h1]
    exact ((qb_planeWave_hasFDerivAt kin x).smul_const
      (I • Complex.ofRealCLM.comp (innerSL ℝ kin))).fderiv
  have hs : ((‖kin‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ((inner ℝ kin (stdOrthonormalBasis ℝ E i) : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast (OrthonormalBasis.sum_sq_inner_left (stdOrthonormalBasis ℝ E) kin).symm
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, hs, neg_mul,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, h2]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (planeWave kin x *
    ((inner ℝ kin (stdOrthonormalBasis ℝ E i) : ℝ) : ℂ) ^ 2) * Complex.I_sq

/-- Integral of a radial function over a three dimensional real inner product space. -/
theorem integral_radial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (f : ℝ → ℂ) : ∫ y : E, f ‖y‖ = 4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) ^ 2 * f r := by
  have hnt : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (lt_of_lt_of_eq three_pos h3.symm)
  have hv : (volume : Measure E).real (Metric.ball (0 : E) 1) = Real.pi * 4 / 3 := by
    rw [measureReal_def,
      InnerProductSpace.volume_ball_of_dim_odd (k := 1) (h3.trans (by norm_num)) (0 : E) 1, h3,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.doubleFactorial]
  have hi : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • f r = ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * f r := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
    rw [Complex.real_smul, Complex.ofReal_pow]
  rw [integral_fun_norm_addHaar volume f, h3, hv, hi, nsmul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- A function that is constant on an open set has zero derivative there. -/
theorem qc_deriv_zero_of_eqOn {f : ℝ → ℂ} {c : ℂ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ∀ r ∈ s, f r = c) {r : ℝ} (hr : r ∈ s) : deriv f r = 0 := by
  have he : (fun t : ℝ => f t - c) =ᶠ[𝓝 r] 0 :=
    Filter.eventuallyEq_of_mem (hs.mem_nhds hr) (fun t ht => sub_eq_zero.mpr (hf t ht))
  have hd : HasDerivAt (fun t : ℝ => f t - c) 0 r := (hasDerivAt_zero r).congr_of_eventuallyEq he
  rw [← deriv_sub_const (f := f) (x := r) c]
  exact hd.deriv

/-- First derivative of a rescaled profile. -/
theorem qc_deriv_scale (g : ℝ → ℂ) (ε r : ℝ) :
    deriv (fun r : ℝ => g (r / ε)) r = deriv g (r / ε) / ε := by
  have h := deriv_comp_mul_left ε⁻¹ g r
  simp only [div_eq_inv_mul]
  rw [h, Complex.real_smul, Complex.ofReal_inv]

/-- Second derivative of a rescaled profile. -/
theorem qc_deriv2_scale (g : ℝ → ℂ) (ε r : ℝ) :
    deriv (deriv (fun r : ℝ => g (r / ε))) r = deriv (deriv g) (r / ε) / ε ^ 2 := by
  have h1 : deriv (fun r : ℝ => g (r / ε)) = fun r : ℝ => deriv g (r / ε) / ε :=
    funext (fun r => qc_deriv_scale g ε r)
  rw [h1, deriv_div_const, qc_deriv_scale (deriv g) ε r]
  ring

/-- The radial moment of the second derivative of a cutoff profile equals one. -/
theorem qc_radial_one {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (h1 : ∀ r, r ≤ 1 → η r = 1)
    (h2 : ∀ r, 2 ≤ r → η r = 0) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) * deriv (deriv η) r = 1 := by
  have hη' : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hη'' : ContDiff ℝ ∞ (deriv (deriv η)) := (contDiff_infty_iff_deriv.mp hη').2
  have hd1 : ∀ r : ℝ, 2 < r → deriv η r = 0 := fun r hr =>
    qc_deriv_zero_of_eqOn isOpen_Ioi (fun t ht => h2 t (le_of_lt ht)) hr
  have hd2 : ∀ r : ℝ, 2 < r → deriv (deriv η) r = 0 := fun r hr =>
    qc_deriv_zero_of_eqOn isOpen_Ioi (fun t ht => hd1 t ht) hr
  have hcut : ∫ r in Ioi (0 : ℝ), (r : ℂ) * deriv (deriv η) r
      = ∫ r in Ioc (0 : ℝ) 3, (r : ℂ) * deriv (deriv η) r :=
    setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      (fun r hr => by
        have h3r : 3 < r := by
          by_contra hcon
          exact hr.2 ⟨hr.1, not_lt.mp hcon⟩
        rw [hd2 r (by linarith), mul_zero])
  have hF : ∀ r ∈ uIcc (0 : ℝ) 3, HasDerivAt (fun r : ℝ => (r : ℂ) * deriv η r - η r)
      ((r : ℂ) * deriv (deriv η) r) r := by
    intro r _
    have ha : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
    have hb : HasDerivAt (deriv η) (deriv (deriv η) r) r :=
      ((hη'.differentiable (by simp)) r).hasDerivAt
    have hc : HasDerivAt η (deriv η r) r := ((hη.differentiable (by simp)) r).hasDerivAt
    refine ((ha.mul hb).sub hc).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun r : ℝ => (r : ℂ) * deriv (deriv η) r) volume 0 3 :=
    (Complex.continuous_ofReal.mul hη''.continuous).intervalIntegrable 0 3
  rw [hcut, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint, hd1 3 (by norm_num),
    h2 3 (by norm_num), h1 0 (by norm_num)]
  simp

/-- Dilation `y = ε • z` in the near field integral. -/
theorem qc_rescale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) (η : ℝ → ℂ) (w : E → ℂ) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∫ y : E, w (x + y) * (sph k y *
        (deriv (deriv (fun r : ℝ => η (r / ε))) ‖y‖ +
          2 * I * k * deriv (fun r : ℝ => η (r / ε)) ‖y‖)) =
    ∫ z : E, w (x + ε • z) * (cexp (I * k * ε * ‖z‖) / ‖z‖ *
        (deriv (deriv η) ‖z‖ + 2 * I * k * ε * deriv η ‖z‖)) := by
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hcv := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
    (fun y : E => w (x + y) * (sph k y *
        (deriv (deriv (fun r : ℝ => η (r / ε))) ‖y‖ +
          2 * I * k * deriv (fun r : ℝ => η (r / ε)) ‖y‖))) ε (hR := hε.le)
  have e1 : ∫ y : E, w (x + y) * (sph k y *
        (deriv (deriv (fun r : ℝ => η (r / ε))) ‖y‖ +
          2 * I * k * deriv (fun r : ℝ => η (r / ε)) ‖y‖)) =
      (ε ^ 3 : ℝ) • ∫ z : E, w (x + ε • z) * (sph k (ε • z) *
        (deriv (deriv (fun r : ℝ => η (r / ε))) ‖ε • z‖ +
          2 * I * k * deriv (fun r : ℝ => η (r / ε)) ‖ε • z‖)) := by
    rw [hcv, h3, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hε.ne'), one_smul]
  rw [e1, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall (fun z => ?_))
  have hq : cexp (I * k * (ε * ‖z‖ : ℝ)) / ((ε * ‖z‖ : ℝ) : ℂ) =
      cexp (I * k * ε * ‖z‖) / ‖z‖ / ε := by
    rw [Complex.ofReal_mul, div_mul_eq_div_div_swap, ← mul_assoc]
  show (ε ^ 3 : ℝ) • (w (x + ε • z) * (sph k (ε • z) *
        (deriv (deriv (fun r : ℝ => η (r / ε))) ‖ε • z‖ +
          2 * I * k * deriv (fun r : ℝ => η (r / ε)) ‖ε • z‖))) =
    w (x + ε • z) * (cexp (I * k * ε * ‖z‖) / ‖z‖ *
        (deriv (deriv η) ‖z‖ + 2 * I * k * ε * deriv η ‖z‖))
  rw [qc_deriv2_scale, qc_deriv_scale, sph, norm_smul, Real.norm_of_nonneg hε.le,
    mul_div_cancel_left₀ _ hε.ne', hq, Complex.real_smul, Complex.ofReal_pow]
  field_simp

/-- The near field limit: the rescaled cutoff concentrates `4 π w x` at the centre. -/
theorem near_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (h1 : ∀ r, r ≤ 1 → η r = 1)
    (h2 : ∀ r, 2 ≤ r → η r = 0) {w : E → ℂ} (hw : Continuous w) (x : E) :
    Tendsto (fun ε : ℝ => ∫ y : E, w (x + y) * (sph k y *
        (deriv (deriv (fun r : ℝ => η (r / ε))) ‖y‖ +
          2 * I * k * deriv (fun r : ℝ => η (r / ε)) ‖y‖)))
      (𝓝[>] 0) (𝓝 (4 * Real.pi * w x)) := by
  have hη' : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hη'' : ContDiff ℝ ∞ (deriv (deriv η)) := (contDiff_infty_iff_deriv.mp hη').2
  have hc1 : Continuous (deriv η) := hη'.continuous
  have hc2 : Continuous (deriv (deriv η)) := hη''.continuous
  have hz1 : ∀ r : ℝ, r < 1 ∨ 2 < r → deriv η r = 0 := by
    intro r hr
    rcases hr with hr | hr
    · exact qc_deriv_zero_of_eqOn isOpen_Iio (fun t ht => h1 t (le_of_lt ht)) hr
    · exact qc_deriv_zero_of_eqOn isOpen_Ioi (fun t ht => h2 t (le_of_lt ht)) hr
  have hz2 : ∀ r : ℝ, r < 1 ∨ 2 < r → deriv (deriv η) r = 0 := by
    intro r hr
    rcases hr with hr | hr
    · exact qc_deriv_zero_of_eqOn isOpen_Iio (fun t ht => hz1 t (Or.inl ht)) hr
    · exact qc_deriv_zero_of_eqOn isOpen_Ioi (fun t ht => hz1 t (Or.inr ht)) hr
  obtain ⟨Mw, hMw⟩ := (isCompact_closedBall x 2).exists_bound_of_continuousOn hw.continuousOn
  have hMw0 : 0 ≤ Mw :=
    (norm_nonneg (w x)).trans (hMw x (Metric.mem_closedBall_self zero_le_two))
  have hlimval : ∫ z : E, w x * (deriv (deriv η) ‖z‖ / ‖z‖) = 4 * Real.pi * w x := by
    have e : ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * (deriv (deriv η) r / r) =
        ∫ r in Ioi (0 : ℝ), (r : ℂ) * deriv (deriv η) r :=
      setIntegral_congr_fun measurableSet_Ioi (fun r hr => by
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
        field_simp)
    rw [integral_const_mul, integral_radial h3 (fun r : ℝ => deriv (deriv η) r / r), e,
      qc_radial_one hη h1 h2]
    ring
  have hdct : Tendsto (fun ε : ℝ => ∫ z : E, w (x + ε • z) * (cexp (I * k * ε * ‖z‖) / ‖z‖ *
        (deriv (deriv η) ‖z‖ + 2 * I * k * ε * deriv η ‖z‖))) (𝓝[>] 0)
      (𝓝 (∫ z : E, w x * (deriv (deriv η) ‖z‖ / ‖z‖))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : E => Mw * (‖deriv (deriv η) ‖z‖‖ + 2 * |k| * ‖deriv η ‖z‖‖)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall (fun ε => ?_)
      have hm : Measurable (fun z : E => w (x + ε • z) * (cexp (I * k * ε * ‖z‖) / ‖z‖ *
          (deriv (deriv η) ‖z‖ + 2 * I * k * ε * deriv η ‖z‖))) := by
        have hwm : Measurable w := hw.measurable
        fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      refine Eventually.of_forall (fun z => ?_)
      by_cases hz : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2
      · have hW : ‖w (x + ε • z)‖ ≤ Mw := by
          refine hMw _ ?_
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hε.1.le]
          nlinarith [hε.1, hε.2, hz.1, hz.2]
        have hE : ‖cexp (I * k * ε * ‖z‖) / (‖z‖ : ℂ)‖ ≤ 1 := by
          have hre : (I * k * ε * ‖z‖).re = 0 := by simp
          rw [norm_div, Complex.norm_exp, hre, Real.exp_zero, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg z)]
          exact (div_le_one (by linarith [hz.1])).mpr hz.1
        have hA : ‖deriv (deriv η) ‖z‖ + 2 * I * k * ε * deriv η ‖z‖‖ ≤
            ‖deriv (deriv η) ‖z‖‖ + 2 * |k| * ‖deriv η ‖z‖‖ := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          have hn : ‖2 * I * k * ε * deriv η ‖z‖‖ = 2 * |k| * ε * ‖deriv η ‖z‖‖ := by
            simp [abs_of_pos hε.1]
          rw [hn]
          have hk : 0 ≤ 2 * |k| * ‖deriv η ‖z‖‖ := by positivity
          nlinarith [hε.1, hε.2]
        calc ‖w (x + ε • z) * (cexp (I * k * ε * ‖z‖) / ‖z‖ *
              (deriv (deriv η) ‖z‖ + 2 * I * k * ε * deriv η ‖z‖))‖
            = ‖w (x + ε • z)‖ * (‖cexp (I * k * ε * ‖z‖) / (‖z‖ : ℂ)‖ *
                ‖deriv (deriv η) ‖z‖ + 2 * I * k * ε * deriv η ‖z‖‖) := by
              rw [norm_mul, norm_mul]
          _ ≤ Mw * (1 * (‖deriv (deriv η) ‖z‖‖ + 2 * |k| * ‖deriv η ‖z‖‖)) :=
              mul_le_mul hW (mul_le_mul hE hA (norm_nonneg _) zero_le_one)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hMw0
          _ = Mw * (‖deriv (deriv η) ‖z‖‖ + 2 * |k| * ‖deriv η ‖z‖‖) := by ring
      · have hz' : ‖z‖ < 1 ∨ 2 < ‖z‖ := by
          rcases not_and_or.mp hz with h | h
          · exact Or.inl (not_le.mp h)
          · exact Or.inr (not_le.mp h)
        rw [hz1 _ hz', hz2 _ hz']
        simp
    · have hcont : Continuous
          (fun z : E => Mw * (‖deriv (deriv η) ‖z‖‖ + 2 * |k| * ‖deriv η ‖z‖‖)) := by
        fun_prop
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : E) 2) (fun z hz => ?_))
      have hz' : 2 < ‖z‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
        exact hz
      rw [hz1 _ (Or.inr hz'), hz2 _ (Or.inr hz')]
      simp
    · refine Eventually.of_forall (fun z => ?_)
      have hc : Continuous (fun ε : ℝ => w (x + ε • z) * (cexp (I * k * ε * ‖z‖) / ‖z‖ *
          (deriv (deriv η) ‖z‖ + 2 * I * k * ε * deriv η ‖z‖))) := by
        fun_prop
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have e0 : w (x + (0 : ℝ) • z) * (cexp (I * k * ((0 : ℝ) : ℂ) * ‖z‖) / ‖z‖ *
          (deriv (deriv η) ‖z‖ + 2 * I * k * ((0 : ℝ) : ℂ) * deriv η ‖z‖)) =
          w x * (deriv (deriv η) ‖z‖ / ‖z‖) := by
        simp only [zero_smul, add_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
        ring
      rw [← e0]
      exact h0
  rw [← hlimval]
  refine hdct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (qc_rescale h3 k η w x hε).symm

/-- The norm of a translate differs from the norm by at most the norm of the shift. -/
theorem qd_abs_norm_sub {E : Type*} [NormedAddCommGroup E] (x y : E) :
    |‖x + y‖ - ‖y‖| ≤ ‖x‖ := by
  have h := abs_norm_sub_norm_le (x + y) y
  rwa [add_sub_cancel_right] at h

/-- Second order expansion of the norm of a translate. -/
theorem qd_norm_expand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E)
    (hy : 0 < ‖y‖) :
    |‖x + y‖ - ‖y‖ - inner ℝ x y / ‖y‖| ≤ ‖x‖ ^ 2 / ‖y‖ := by
  have h1 : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_add_sq_real x y
  have h2 : |‖x + y‖ - ‖y‖| ≤ ‖x‖ := qd_abs_norm_sub x y
  have h3 : ‖x + y‖ - ‖y‖ - inner ℝ x y / ‖y‖ =
      (‖x‖ ^ 2 - (‖x + y‖ - ‖y‖) ^ 2) / (2 * ‖y‖) := by
    field_simp
    linarith
  have h4 : (‖x + y‖ - ‖y‖) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs (‖x + y‖ - ‖y‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h5 : (0 : ℝ) < 2 * ‖y‖ := by positivity
  rw [h3, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h4) h5.le), div_le_div_iff₀ h5 hy]
  nlinarith [mul_nonneg (sq_nonneg ‖x‖) hy.le, mul_nonneg (sq_nonneg (‖x + y‖ - ‖y‖)) hy.le]

/-- The ratio of the norms of a point and its translate is close to one. -/
theorem qd_ratio {E : Type*} [NormedAddCommGroup E] (x y : E)
    (hy : 0 < ‖y‖) (hxy : 2 * ‖x‖ ≤ ‖y‖) :
    |‖y‖ / ‖x + y‖ - 1| ≤ 2 * ‖x‖ / ‖y‖ := by
  have h2 : |‖x + y‖ - ‖y‖| ≤ ‖x‖ := qd_abs_norm_sub x y
  have hz : ‖y‖ / 2 ≤ ‖x + y‖ := by linarith [(abs_le.mp h2).1]
  have hz0 : 0 < ‖x + y‖ := by linarith
  have h3 : ‖y‖ / ‖x + y‖ - 1 = (‖y‖ - ‖x + y‖) / ‖x + y‖ := by
    field_simp
  have h4 : |‖y‖ - ‖x + y‖| ≤ ‖x‖ := by rwa [abs_sub_comm]
  rw [h3, abs_div, abs_of_pos hz0, div_le_div_iff₀ hz0 hy]
  calc |‖y‖ - ‖x + y‖| * ‖y‖ ≤ ‖x‖ * ‖y‖ := mul_le_mul_of_nonneg_right h4 hy.le
    _ ≤ 2 * ‖x‖ * ‖x + y‖ := by nlinarith [norm_nonneg x]

/-- The directions of a point and of its translate are close. -/
theorem qd_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E)
    (hy : 0 < ‖y‖) (hz : 0 < ‖x + y‖) :
    ‖‖x + y‖⁻¹ • (x + y) - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x‖ / ‖y‖ := by
  have h2 : |‖x + y‖ - ‖y‖| ≤ ‖x‖ := qd_abs_norm_sub x y
  have h3 : ‖x + y‖⁻¹ • (x + y) - ‖y‖⁻¹ • y =
      (‖x + y‖⁻¹ - ‖y‖⁻¹) • (x + y) + ‖y‖⁻¹ • x := by
    module
  have h4 : |‖x + y‖⁻¹ - ‖y‖⁻¹| * ‖x + y‖ = |‖y‖ - ‖x + y‖| / ‖y‖ := by
    have h5 : ‖x + y‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x + y‖) / (‖x + y‖ * ‖y‖) := by
      field_simp
    rw [h5, abs_div, abs_of_pos (mul_pos hz hy)]
    field_simp
  have h6 : |‖y‖ - ‖x + y‖| ≤ ‖x‖ := by rwa [abs_sub_comm]
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy), h4,
    inv_mul_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hy.le

/-- The complex exponential of an imaginary number is 1-Lipschitz in the phase. -/
theorem qd_exp_sub (s t : ℝ) : ‖cexp (I * (s : ℂ)) - cexp (I * (t : ℂ))‖ ≤ |s - t| := by
  have h1 : cexp (I * (s : ℂ)) - cexp (I * (t : ℂ)) =
      cexp (I * (t : ℂ)) * (cexp (I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- A phase factor has norm one. -/
theorem qd_norm_phase (k t : ℝ) : ‖cexp (I * (k : ℂ) * (t : ℂ))‖ = 1 := by
  rw [mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]

/-- Comparison of two phase factors, one of them with an amplitude close to one. -/
theorem qd_phase (c k s t : ℝ) :
    ‖(c : ℂ) * cexp (I * (k : ℂ) * (s : ℂ)) - cexp (I * (k : ℂ) * (t : ℂ))‖ ≤
      |c - 1| + |k| * |s - t| := by
  have e1 : I * (k : ℂ) * (s : ℂ) = I * ((k * s : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, mul_assoc]
  have e2 : I * (k : ℂ) * (t : ℂ) = I * ((k * t : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, mul_assoc]
  have h : (c : ℂ) * cexp (I * ((k * s : ℝ) : ℂ)) - cexp (I * ((k * t : ℝ) : ℂ)) =
      ((c - 1 : ℝ) : ℂ) * cexp (I * ((k * s : ℝ) : ℂ)) +
        (cexp (I * ((k * s : ℝ) : ℂ)) - cexp (I * ((k * t : ℝ) : ℂ))) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have h2 : |k * s - k * t| = |k| * |s - t| := by rw [← mul_sub, abs_mul]
  rw [e1, e2, h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((qd_exp_sub (k * s) (k * t)).trans h2.le))
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The three-term splitting used for the translated far field. -/
theorem qd_combine (n m : ℝ) (hm : 0 < m) (e1 e2 e3 e4 W az ay : ℂ) (he : e1 = e4 * e2)
    (he4 : ‖e4‖ = 1) (he3 : ‖e3‖ = 1) {ε M : ℝ} (hn : 0 ≤ n) (hnm : n / m ≤ 2)
    (h1 : ‖(m : ℂ) * e2 * W - az‖ ≤ ε / 6) (haz : ‖az‖ ≤ M)
    (h2 : M * ‖((n / m : ℝ) : ℂ) * e4 - e3‖ ≤ ε / 3) (h3 : ‖az - ay‖ ≤ ε / 3) :
    ‖(n : ℂ) * e1 * W - ay * e3‖ ≤ ε := by
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have key : (n : ℂ) * e1 * W - ay * e3 =
      ((n / m : ℝ) : ℂ) * e4 * ((m : ℂ) * e2 * W - az) +
        az * (((n / m : ℝ) : ℂ) * e4 - e3) + (az - ay) * e3 := by
    rw [he]
    push_cast
    field_simp
    ring
  have b1 : ‖((n / m : ℝ) : ℂ) * e4 * ((m : ℂ) * e2 * W - az)‖ ≤ 2 * (ε / 6) := by
    rw [norm_mul, norm_mul, he4, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hn hm.le)]
    exact mul_le_mul hnm h1 (norm_nonneg _) (by norm_num)
  have b2 : ‖az * (((n / m : ℝ) : ℂ) * e4 - e3)‖ ≤ ε / 3 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right haz (norm_nonneg _)).trans h2
  have b3 : ‖(az - ay) * e3‖ ≤ ε / 3 := by
    rw [norm_mul, he3, mul_one]
    exact h3
  rw [key]
  refine (norm_add₃_le).trans ?_
  linarith

/-- The far-field amplitude of a continuous outgoing function is continuous on the unit sphere. -/
theorem qd_cont_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℝ}
    {w a : E → ℂ} (hw : Continuous w) (h : Outgoing k w a) :
    ContinuousOn a (Metric.sphere (0 : E) 1) := by
  have hT : TendstoUniformlyOn
      (fun (r : ℝ) (v : E) => (r : ℂ) * cexp (-(I * k * r)) * w (r • v)) a atTop
      (Metric.sphere (0 : E) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨R, hR⟩ := h (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop (max R 1)] with r hr v hv
    have hr1 : (1 : ℝ) ≤ r := (le_max_right R 1).trans hr
    have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have hn : ‖r • v‖ = r := by
      rw [norm_smul, hv1, mul_one, Real.norm_of_nonneg hr0.le]
    have hd : ‖r • v‖⁻¹ • (r • v) = v := by
      rw [hn, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    have h1 := hR (r • v) (by rw [hn]; exact (le_max_left R 1).trans hr)
    rw [hd, hn] at h1
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt h1 (half_lt_self hε)
  refine hT.continuousOn (Eventually.frequently (Eventually.of_forall fun r => ?_))
  exact (continuous_const.mul (hw.comp (continuous_const_smul r))).continuousOn

theorem outgoing_translate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℝ} {w a : E → ℂ} (hw : Continuous w) (h : Outgoing k w a)
    (x : E) :
    Outgoing k (fun y => w (x + y)) (fun n => a n * cexp (I * k * (inner ℝ x n : ℝ))) := by
  have hcont : ContinuousOn a (Metric.sphere (0 : E) 1) := qd_cont_sphere hw h
  have hcpt : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hcont
  have huc := hcpt.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff_le] at huc
  intro ε hε
  obtain ⟨δ, hδ, hδa⟩ := huc (ε / 3) (by positivity)
  obtain ⟨R₀, hR₀⟩ := h (ε / 6) (by positivity)
  refine ⟨1 + 2 * ‖x‖ + |R₀| + 2 * ‖x‖ / δ +
    3 * (|M| * (2 * ‖x‖ + |k| * ‖x‖ ^ 2)) / ε, ?_⟩
  intro y hy
  have hq : 0 ≤ ‖x‖ := norm_nonneg x
  have t1 : 0 ≤ 2 * ‖x‖ / δ := by positivity
  have t2 : 0 ≤ 3 * (|M| * (2 * ‖x‖ + |k| * ‖x‖ ^ 2)) / ε := by positivity
  have t3 : 0 ≤ |R₀| := abs_nonneg R₀
  have hn0 : 0 < ‖y‖ := by linarith
  have hd : |‖x + y‖ - ‖y‖| ≤ ‖x‖ := qd_abs_norm_sub x y
  have hm : ‖y‖ / 2 ≤ ‖x + y‖ := by linarith [(abs_le.mp hd).1]
  have hm0 : 0 < ‖x + y‖ := by linarith
  have hmR : R₀ ≤ ‖x + y‖ := by linarith [(abs_le.mp hd).1, le_abs_self R₀]
  have hzs : ‖x + y‖⁻¹ • (x + y) ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm0.ne']
  have hys : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']
  have h1 := hR₀ (x + y) hmR
  have h3 : ‖a (‖x + y‖⁻¹ • (x + y)) - a (‖y‖⁻¹ • y)‖ ≤ ε / 3 := by
    rw [← dist_eq_norm]
    refine hδa _ hzs _ hys ?_
    rw [dist_eq_norm]
    refine (qd_dir x y hn0 hm0).trans ?_
    have h4 : 2 * ‖x‖ / δ ≤ ‖y‖ := by linarith
    rw [div_le_iff₀ hδ] at h4
    rw [div_le_iff₀ hn0]
    linarith
  have h2 : |M| * ‖((‖y‖ / ‖x + y‖ : ℝ) : ℂ) * cexp (I * k * ((‖x + y‖ - ‖y‖ : ℝ) : ℂ)) -
      cexp (I * k * (inner ℝ x (‖y‖⁻¹ • y) : ℝ))‖ ≤ ε / 3 := by
    have hp : |‖x + y‖ - ‖y‖ - inner ℝ x (‖y‖⁻¹ • y)| ≤ ‖x‖ ^ 2 / ‖y‖ := by
      rw [real_inner_smul_right, inv_mul_eq_div]
      exact qd_norm_expand x y hn0
    have hr : |‖y‖ / ‖x + y‖ - 1| ≤ 2 * ‖x‖ / ‖y‖ := qd_ratio x y hn0 (by linarith)
    have h5 : 3 * (|M| * (2 * ‖x‖ + |k| * ‖x‖ ^ 2)) / ε ≤ ‖y‖ := by linarith
    rw [div_le_iff₀ hε] at h5
    calc |M| * ‖((‖y‖ / ‖x + y‖ : ℝ) : ℂ) * cexp (I * k * ((‖x + y‖ - ‖y‖ : ℝ) : ℂ)) -
          cexp (I * k * (inner ℝ x (‖y‖⁻¹ • y) : ℝ))‖
        ≤ |M| * (|‖y‖ / ‖x + y‖ - 1| +
            |k| * |‖x + y‖ - ‖y‖ - inner ℝ x (‖y‖⁻¹ • y)|) :=
          mul_le_mul_of_nonneg_left (qd_phase _ _ _ _) (abs_nonneg M)
      _ ≤ |M| * (2 * ‖x‖ / ‖y‖ + |k| * (‖x‖ ^ 2 / ‖y‖)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add hr (mul_le_mul_of_nonneg_left hp (abs_nonneg k))) (abs_nonneg M)
      _ = (|M| * (2 * ‖x‖ + |k| * ‖x‖ ^ 2)) / ‖y‖ := by ring
      _ ≤ ε / 3 := by
          rw [div_le_iff₀ hn0]
          linarith
  have he : cexp (-(I * k * ‖y‖)) =
      cexp (I * k * ((‖x + y‖ - ‖y‖ : ℝ) : ℂ)) * cexp (-(I * k * ‖x + y‖)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hnm : ‖y‖ / ‖x + y‖ ≤ 2 := by
    rw [div_le_iff₀ hm0]
    linarith
  exact qd_combine ‖y‖ ‖x + y‖ hm0 _ _ _ _ (w (x + y)) _ _ he (qd_norm_phase _ _)
    (qd_norm_phase _ _) hn0.le hnm h1 ((hM _ hzs).trans (le_abs_self M)) h2 h3

/-- A bounded measurable function vanishing outside a ball is integrable. -/
theorem qd_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℂ} (hf : Measurable f)
    {K R : ℝ} (hb : ∀ y, ‖f y‖ ≤ K) (hz : ∀ y, R < ‖y‖ → f y = 0) : Integrable f := by
  have h1 : IntegrableOn f (Metric.closedBall (0 : E) R) :=
    Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne hf.aestronglyMeasurable
      (Eventually.of_forall hb)
  refine h1.integrable_of_forall_notMem_eq_zero fun y hy => hz y ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
  exact hy

/-- Dilation invariance of the measure `dy / |y|^3` in dimension three. -/
theorem qd_scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {A : E → ℂ} (hA0 : ∀ (t : ℝ) (y : E), 0 < t → A (t • y) = A y) (P : ℝ → ℂ) {l : ℝ}
    (hl : 0 < l) :
    ∫ y : E, A y * (P (l * ‖y‖) / (‖y‖ : ℂ) ^ 3) = ∫ y : E, A y * (P ‖y‖ / (‖y‖ : ℂ) ^ 3) := by
  have h1 := Measure.integral_comp_smul (volume : Measure E)
    (fun y : E => A y * (P ‖y‖ / (‖y‖ : ℂ) ^ 3)) l
  have h2 : ∀ y : E, A (l • y) * (P ‖l • y‖ / (‖l • y‖ : ℂ) ^ 3) =
      ((l : ℂ) ^ 3)⁻¹ * (A y * (P (l * ‖y‖) / (‖y‖ : ℂ) ^ 3)) := by
    intro y
    rw [hA0 l y hl, norm_smul, Real.norm_of_nonneg hl.le, Complex.ofReal_mul]
    ring
  have h4 : (0 : ℝ) < (l ^ 3)⁻¹ := by positivity
  simp only [h2] at h1
  rw [integral_const_mul, h3, abs_of_pos h4, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow] at h1
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hl.ne'))) h1

/-- The derivative of a function vanishing off an interval vanishes off that interval. -/
theorem qd_deriv_off {P : ℝ → ℂ} {r₁ r₂ : ℝ} (hP1 : ∀ r, r ≤ r₁ → P r = 0)
    (hP2 : ∀ r, r₂ ≤ r → P r = 0) {r : ℝ} (hr : r ∉ Icc r₁ r₂) : deriv P r = 0 := by
  have h0 : P =ᶠ[𝓝 r] 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hr
    rcases hr with hr | hr
    · filter_upwards [Iio_mem_nhds hr] with s hs
      exact hP1 s (le_of_lt hs)
    · filter_upwards [Ioi_mem_nhds hr] with s hs
      exact hP2 s (le_of_lt hs)
  exact ((hasDerivAt_zero r).congr_of_eventuallyEq h0).deriv

/-- A continuous function vanishing off a compact interval is bounded. -/
theorem qd_bounded {g : ℝ → ℂ} (hg : Continuous g) {r₁ r₂ : ℝ}
    (h0 : ∀ r, r ∉ Icc r₁ r₂ → g r = 0) : ∃ D : ℝ, 0 ≤ D ∧ ∀ r, ‖g r‖ ≤ D := by
  obtain ⟨D, hD⟩ :=
    (isCompact_Icc (a := r₁) (b := r₂)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨|D|, abs_nonneg D, fun r => ?_⟩
  by_cases hr : r ∈ Icc r₁ r₂
  · exact (hD r hr).trans (le_abs_self D)
  · rw [h0 r hr, norm_zero]
    exact abs_nonneg D

theorem dilation_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {A : E → ℂ} (hA : Measurable A) {C : ℝ} (hAb : ∀ y, ‖A y‖ ≤ C)
    (hA0 : ∀ (t : ℝ) (y : E), 0 < t → A (t • y) = A y) {P : ℝ → ℂ} (hP : ContDiff ℝ 1 P)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hP1 : ∀ r, r ≤ r₁ → P r = 0) (hP2 : ∀ r, r₂ ≤ r → P r = 0) :
    ∫ y : E, A y * (deriv P ‖y‖ / (‖y‖ : ℂ) ^ 2) = 0 := by
  have hC0 : 0 ≤ C := (norm_nonneg (A 0)).trans (hAb 0)
  have hdP : Continuous (deriv P) := hP.continuous_deriv le_rfl
  have hPoff : ∀ r, r ∉ Icc r₁ r₂ → P r = 0 := by
    intro r hr
    rw [mem_Icc, not_and_or, not_le, not_le] at hr
    rcases hr with hr | hr
    · exact hP1 r hr.le
    · exact hP2 r hr.le
  obtain ⟨D, hD0, hD⟩ := qd_bounded hdP (fun r hr => qd_deriv_off hP1 hP2 hr)
  obtain ⟨D₀, hD₀0, hD₀⟩ := qd_bounded hP.continuous hPoff
  have hn : Measurable fun y : E => ((‖y‖ : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp measurable_norm
  have hFm : ∀ l : ℝ, Measurable fun y : E => A y * (P (l * ‖y‖) / (‖y‖ : ℂ) ^ 3) := fun l =>
    hA.mul ((hP.continuous.measurable.comp (measurable_norm.const_mul l)).div (hn.pow_const 3))
  have hF'm : Measurable fun y : E => A y * (deriv P (1 * ‖y‖) / (‖y‖ : ℂ) ^ 2) :=
    hA.mul ((hdP.measurable.comp (measurable_norm.const_mul 1)).div (hn.pow_const 2))
  have hFint : Integrable fun y : E => A y * (P (1 * ‖y‖) / (‖y‖ : ℂ) ^ 3) := by
    refine qd_integrable (hFm 1) (K := C * (D₀ / r₁ ^ 3)) (R := r₂) (fun y => ?_)
      (fun y hy => ?_)
    · rw [one_mul]
      by_cases hy : ‖y‖ ≤ r₁
      · rw [hP1 _ hy, zero_div, mul_zero, norm_zero]
        positivity
      · rw [not_le] at hy
        rw [norm_mul, norm_div, norm_pow, Complex.norm_real, norm_norm]
        have h1 : ‖P ‖y‖‖ / ‖y‖ ^ 3 ≤ D₀ / r₁ ^ 3 :=
          div_le_div₀ hD₀0 (hD₀ _) (by positivity) (pow_le_pow_left₀ hr₁.le hy.le 3)
        exact mul_le_mul (hAb y) h1 (by positivity) hC0
    · rw [one_mul, hP2 _ hy.le, zero_div, mul_zero]
  have hbint : Integrable fun y : E => C * (D / (r₁ / 2) ^ 2) *
      (Metric.closedBall (0 : E) (2 * r₂)).indicator (1 : E → ℝ) y := by
    have h1 : IntegrableOn (1 : E → ℝ) (Metric.closedBall (0 : E) (2 * r₂)) :=
      integrableOn_const measure_closedBall_lt_top.ne
    exact (h1.integrable_indicator measurableSet_closedBall).const_mul _
  have hbound : ∀ᵐ y : E, ∀ l ∈ Metric.ball (1 : ℝ) (1 / 2),
      ‖A y * (deriv P (l * ‖y‖) / (‖y‖ : ℂ) ^ 2)‖ ≤
        C * (D / (r₁ / 2) ^ 2) *
          (Metric.closedBall (0 : E) (2 * r₂)).indicator (1 : E → ℝ) y := by
    refine Eventually.of_forall fun y l hl => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hl
    have hl1 : 1 / 2 < l := by linarith [hl.1]
    have hl2 : l < 3 / 2 := by linarith [hl.2]
    have hK : 0 ≤ C * (D / (r₁ / 2) ^ 2) := by positivity
    by_cases hr : l * ‖y‖ ∈ Icc r₁ r₂
    · have hy1 : r₁ / 2 ≤ ‖y‖ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hl2.le) (norm_nonneg y), hr.1]
      have hy2 : ‖y‖ ≤ 2 * r₂ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hl1.le) (norm_nonneg y), hr.2]
      have hmem : y ∈ Metric.closedBall (0 : E) (2 * r₂) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hy2
      have h1 : ‖deriv P (l * ‖y‖)‖ / ‖y‖ ^ 2 ≤ D / (r₁ / 2) ^ 2 :=
        div_le_div₀ hD0 (hD _) (by positivity) (pow_le_pow_left₀ (by positivity) hy1 2)
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, norm_mul, norm_div, norm_pow,
        Complex.norm_real, norm_norm]
      exact mul_le_mul (hAb y) h1 (by positivity) hC0
    · rw [qd_deriv_off hP1 hP2 hr, zero_div, mul_zero, norm_zero]
      exact mul_nonneg hK (Set.indicator_nonneg (fun _ _ => zero_le_one) y)
  have hdiff : ∀ᵐ y : E, ∀ l ∈ Metric.ball (1 : ℝ) (1 / 2),
      HasDerivAt (fun l : ℝ => A y * (P (l * ‖y‖) / (‖y‖ : ℂ) ^ 3))
        (A y * (deriv P (l * ‖y‖) / (‖y‖ : ℂ) ^ 2)) l := by
    refine Eventually.of_forall fun y l _ => ?_
    have h1 : HasDerivAt (fun l : ℝ => l * ‖y‖) ‖y‖ l := hasDerivAt_mul_const ‖y‖
    have h2 : HasDerivAt P (deriv P (l * ‖y‖)) (l * ‖y‖) :=
      ((hP.differentiable one_ne_zero).differentiableAt).hasDerivAt
    have h4 := ((h2.scomp l h1).div_const ((‖y‖ : ℂ) ^ 3)).const_mul (A y)
    refine h4.congr_deriv ?_
    rw [Complex.real_smul]
    by_cases hy : (‖y‖ : ℂ) = 0
    · rw [hy]
      simp
    · field_simp
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E))
    (F := fun (l : ℝ) (y : E) => A y * (P (l * ‖y‖) / (‖y‖ : ℂ) ^ 3))
    (F' := fun (l : ℝ) (y : E) => A y * (deriv P (l * ‖y‖) / (‖y‖ : ℂ) ^ 2))
    (x₀ := (1 : ℝ))
    (bound := fun y : E => C * (D / (r₁ / 2) ^ 2) *
      (Metric.closedBall (0 : E) (2 * r₂)).indicator (1 : E → ℝ) y)
    (ε := 1 / 2) (by norm_num)
    (Eventually.of_forall fun l => (hFm l).aestronglyMeasurable) hFint
    hF'm.aestronglyMeasurable hbound hbint hdiff
  have hJ := key.2.sub_const (∫ y : E, A y * (P (1 * ‖y‖) / (‖y‖ : ℂ) ^ 3))
  have h0 : (fun l : ℝ => (∫ y : E, A y * (P (l * ‖y‖) / (‖y‖ : ℂ) ^ 3)) -
      ∫ y : E, A y * (P (1 * ‖y‖) / (‖y‖ : ℂ) ^ 3)) =ᶠ[𝓝 (1 : ℝ)] 0 := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with l hl
    rw [Pi.zero_apply, qd_scale h3 hA0 P hl, qd_scale h3 hA0 P one_pos, sub_self]
  have hfin := hJ.unique ((hasDerivAt_zero (1 : ℝ)).congr_of_eventuallyEq h0)
  simp only [one_mul] at hfin
  exact hfin

/-- The oscillating factor has norm one. -/
theorem qf_norm_exp (k r : ℝ) : ‖cexp (I * k * r)‖ = 1 := by
  have h : I * (k : ℂ) * (r : ℂ) = I * ((k * r : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_exp_I_mul_ofReal]

/-- The spherical wave has norm `1 / |z|`. -/
theorem qf_norm_sph {E : Type*} [NormedAddCommGroup E] (k : ℝ) (z : E) :
    ‖sph k z‖ = ‖z‖⁻¹ := by
  unfold sph
  rw [norm_div, qf_norm_exp, Complex.norm_real, norm_norm, one_div]

/-- The spherical wave is measurable. -/
theorem qf_measurable_sph {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (k : ℝ) : Measurable (fun z : E => sph k z) := by
  unfold sph
  fun_prop

/-- The radial profile `min`-free form: on the positive half line, `r ^ 2` times the profile is
the identity cut at `ρ`. -/
theorem qf_radial_eqOn (ρ : ℝ) :
    EqOn (fun y : ℝ => y ^ (3 - 1) • (Iio ρ).indicator (fun r : ℝ => max r⁻¹ ρ⁻¹) y)
      ((Iio ρ).indicator (fun y : ℝ => y)) (Ioi 0) := by
  intro y hy
  have hy0 : (0 : ℝ) < y := hy
  by_cases h : y < ρ
  · have h1 : ρ⁻¹ ≤ y⁻¹ := inv_anti₀ hy0 h.le
    simp only [Set.indicator_of_mem (show y ∈ Iio ρ from h), max_eq_left h1, smul_eq_mul]
    rw [show (3 : ℕ) - 1 = 2 from rfl, pow_two, mul_assoc, mul_inv_cancel₀ hy0.ne', mul_one]
  · simp only [Set.indicator_of_notMem (show y ∉ Iio ρ from h), smul_zero]

/-- The profile is nonnegative at nonnegative radii. -/
theorem qf_prof_nonneg (ρ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (Iio ρ).indicator (fun r : ℝ => max r⁻¹ ρ⁻¹) r := by
  by_cases h : r < ρ
  · rw [Set.indicator_of_mem (show r ∈ Iio ρ from h)]
    exact le_max_of_le_left (inv_nonneg.2 hr)
  · rw [Set.indicator_of_notMem (show r ∉ Iio ρ from h)]

/-- Volume of a ball in dimension three. -/
theorem qf_vol_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (x : E) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure E).real (Metric.ball x r) = 4 * Real.pi / 3 * r ^ 3 := by
  rw [Measure.real, InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by rw [h3]) x r, h3,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num [Nat.doubleFactorial]
  ring

/-- Volume of a closed ball in dimension three. -/
theorem qf_vol_closedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (x : E) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure E).real (Metric.closedBall x r) = 4 * Real.pi / 3 * r ^ 3 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [h3]; norm_num)
  rw [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball]
  exact qf_vol_ball h3 x hr

/-- The truncated kernel profile is integrable in dimension three. -/
theorem qf_radial_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (ρ : ℝ) : Integrable (fun z : E => (Iio ρ).indicator (fun r : ℝ => max r⁻¹ ρ⁻¹) ‖z‖) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [h3]; norm_num)
  refine (integrable_fun_norm_addHaar (volume : Measure E)
    (f := (Iio ρ).indicator (fun r : ℝ => max r⁻¹ ρ⁻¹))).2 ?_
  rw [h3]
  refine IntegrableOn.congr_fun ?_ (qf_radial_eqOn ρ).symm measurableSet_Ioi
  refine (integrable_indicator_iff measurableSet_Iio).2 ?_
  rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio]
  exact (continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := ρ)).mono_set
    (fun y hy => ⟨le_of_lt hy.2, le_of_lt hy.1⟩)

/-- The integral of the truncated kernel profile in dimension three. -/
theorem qf_radial_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ z : E, (Iio ρ).indicator (fun r : ℝ => max r⁻¹ ρ⁻¹) ‖z‖ = 2 * Real.pi * ρ ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [h3]; norm_num)
  rw [integral_fun_norm_addHaar (volume : Measure E)
    ((Iio ρ).indicator (fun r : ℝ => max r⁻¹ ρ⁻¹)), h3,
    setIntegral_congr_fun measurableSet_Ioi (qf_radial_eqOn ρ),
    setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hρ, integral_id, qf_vol_ball h3 (0 : E) zero_le_one]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- A bounded measurable function vanishing outside a ball is integrable. -/
theorem qf_integrable_g {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {g : E → ℂ} (hg : Measurable g)
    {M R₀ : ℝ} (hgb : ∀ y, ‖g y‖ ≤ M) (hgs : ∀ y, R₀ < ‖y‖ → g y = 0) : Integrable g := by
  have hsupp : Function.support g ⊆ Metric.closedBall (0 : E) R₀ := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hcon
    exact hy (hgs y (not_le.1 hcon))
  refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
  exact Measure.integrableOn_of_bounded (measure_closedBall_lt_top (x := (0 : E)) (r := R₀)).ne
    hg.aestronglyMeasurable (Eventually.of_forall hgb)

/-- The mass of `g` is at most `M` times the volume of the ball. -/
theorem qf_integral_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {g : E → ℂ} {M R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hgb : ∀ y, ‖g y‖ ≤ M)
    (hgs : ∀ y, R₀ < ‖y‖ → g y = 0) :
    ∫ y, ‖g y‖ ≤ M * (4 * Real.pi / 3 * R₀ ^ 3) := by
  have h0 : ∀ y : E, y ∉ Metric.closedBall (0 : E) R₀ → ‖g y‖ = 0 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    rw [hgs y hy, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← qf_vol_closedBall h3 (0 : E) hR₀]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
    (fun y _ => by rw [norm_norm]; exact hgb y)

/-- The convolution integrand is integrable. -/
theorem conv_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {g : E → ℂ} (hg : Measurable g) {M R₀ : ℝ} (hgb : ∀ y, ‖g y‖ ≤ M)
    (hgs : ∀ y, R₀ < ‖y‖ → g y = 0) (x : E) :
    Integrable (fun y => sph k (x - y) * g y) := by
  have hM : 0 ≤ M := (norm_nonneg (g 0)).trans (hgb 0)
  have hmeas : AEStronglyMeasurable (fun y => sph k (x - y) * g y) volume :=
    (((qf_measurable_sph k).comp (measurable_const.sub measurable_id)).mul
      hg).aestronglyMeasurable
  refine (((qf_radial_integrable h3 (‖x‖ + R₀ + 1)).comp_sub_left x).const_mul M).mono' hmeas
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, qf_norm_sph]
  by_cases hy : ‖y‖ ≤ R₀
  · have hlt : ‖x - y‖ < ‖x‖ + R₀ + 1 := by
      have hsub := norm_sub_le x y
      linarith
    rw [Set.indicator_of_mem (show ‖x - y‖ ∈ Iio (‖x‖ + R₀ + 1) from hlt), mul_comm]
    exact mul_le_mul (hgb y) (le_max_left _ _) (inv_nonneg.2 (norm_nonneg _)) hM
  · rw [hgs y (not_le.1 hy), norm_zero, mul_zero]
    exact mul_nonneg hM (qf_prof_nonneg _ (norm_nonneg _))

/-- The integral of the norm of the convolution integrand, split at radius `ρ`. -/
theorem qf_int_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {g : E → ℂ} (hgi : Integrable g) {M : ℝ} (hgb : ∀ y, ‖g y‖ ≤ M) (x : E) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∫ y, ‖sph k (x - y) * g y‖ ≤ M * (2 * Real.pi * ρ ^ 2) + ρ⁻¹ * ∫ y, ‖g y‖ := by
  have hP : Integrable
      (fun y : E => M * (Iio ρ).indicator (fun r : ℝ => max r⁻¹ ρ⁻¹) ‖x - y‖) :=
    ((qf_radial_integrable h3 ρ).comp_sub_left x).const_mul M
  have hN : Integrable (fun y : E => ρ⁻¹ * ‖g y‖) := hgi.norm.const_mul ρ⁻¹
  have hB : Integrable (fun y : E =>
      M * (Iio ρ).indicator (fun r : ℝ => max r⁻¹ ρ⁻¹) ‖x - y‖ + ρ⁻¹ * ‖g y‖) := hP.add hN
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _) hB
    (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
  · have hgn : 0 ≤ ‖g y‖ := norm_nonneg _
    show ‖sph k (x - y) * g y‖ ≤
      M * (Iio ρ).indicator (fun r : ℝ => max r⁻¹ ρ⁻¹) ‖x - y‖ + ρ⁻¹ * ‖g y‖
    rw [norm_mul, qf_norm_sph]
    by_cases h : ‖x - y‖ < ρ
    · rw [Set.indicator_of_mem (show ‖x - y‖ ∈ Iio ρ from h)]
      have h1 : ‖x - y‖⁻¹ * ‖g y‖ ≤ max ‖x - y‖⁻¹ ρ⁻¹ * M :=
        mul_le_mul (le_max_left _ _) (hgb y) hgn
          (le_max_of_le_left (inv_nonneg.2 (norm_nonneg _)))
      have h2 : 0 ≤ ρ⁻¹ * ‖g y‖ := mul_nonneg (inv_nonneg.2 hρ.le) hgn
      linarith
    · rw [Set.indicator_of_notMem (show ‖x - y‖ ∉ Iio ρ from h), mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hρ (not_lt.1 h)) hgn
  · rw [integral_add hP hN, integral_const_mul, integral_const_mul,
      integral_sub_left_eq_self (fun z : E => (Iio ρ).indicator (fun r : ℝ => max r⁻¹ ρ⁻¹) ‖z‖)
        volume x, qf_radial_integral h3 hρ.le]

/-- Uniform bound on the convolution. -/
theorem conv_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {g : E → ℂ} (hg : Measurable g) {M R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hgb : ∀ y, ‖g y‖ ≤ M)
    (hgs : ∀ y, R₀ < ‖y‖ → g y = 0) (x : E) :
    ‖∫ y, sph k (x - y) * g y‖ ≤ 4 * Real.pi * R₀ ^ 2 * M := by
  have hM : 0 ≤ M := (norm_nonneg (g 0)).trans (hgb 0)
  rcases hR₀.eq_or_lt with h0 | hpos
  · have hz : (fun y => sph k (x - y) * g y) =ᵐ[volume] 0 := by
      haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [h3]; norm_num)
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E))] with y hy
      have hgy : g y = 0 := hgs y (by rw [← h0]; exact norm_pos_iff.2 hy)
      simp [hgy]
    rw [integral_eq_zero_of_ae hz, norm_zero]
    exact mul_nonneg (by positivity) hM
  · have hgi : Integrable g := qf_integrable_g hg hgb hgs
    refine (norm_integral_le_integral_norm _).trans
      ((qf_int_norm_le h3 k hgi hgb x hpos).trans ?_)
    have h1 : R₀⁻¹ * ∫ y, ‖g y‖ ≤ R₀⁻¹ * (M * (4 * Real.pi / 3 * R₀ ^ 3)) :=
      mul_le_mul_of_nonneg_left (qf_integral_norm_le h3 hR₀ hgb hgs) (inv_nonneg.2 hR₀)
    have h2 : R₀⁻¹ * (M * (4 * Real.pi / 3 * R₀ ^ 3)) = M * (4 * Real.pi / 3 * R₀ ^ 2) := by
      field_simp
    have h4 : 0 ≤ M * (Real.pi * R₀ ^ 2) := mul_nonneg hM (by positivity)
    linarith

/-- Lipschitz bound for the exponential on the unit circle. -/
theorem qf_exp_lip (a b : ℝ) : ‖cexp (I * a) - cexp (I * b)‖ ≤ |a - b| := by
  have h : cexp (I * a) - cexp (I * b) = cexp (I * b) * (cexp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The scalar far field estimate: amplitude and phase errors are both of order `1 / r`. -/
theorem qf_far_scalar (k : ℝ) {r d t p R₀ : ℝ} (hr : 0 < r)
    (h1 : d ^ 2 = r ^ 2 - 2 * p + t ^ 2) (h2 : |p| ≤ r * t) (h3 : |r - d| ≤ t) (ht : t ≤ R₀)
    (hR : 2 * R₀ ≤ r) :
    ‖(r : ℂ) * cexp (-(I * k * r)) * (cexp (I * k * d) / d)
        - cexp (-(I * k * ((r⁻¹ * p : ℝ) : ℂ)))‖ ≤ (2 * R₀ + 2 * |k| * R₀ ^ 2) / r := by
  have ht0 : 0 ≤ t := (abs_nonneg _).trans h3
  have hR0 : 0 ≤ R₀ := ht0.trans ht
  have hrd : r - d ≤ t := (le_abs_self _).trans h3
  have hd : r ≤ 2 * d := by linarith
  have hd0 : 0 < d := by linarith
  have hA : |r / d - 1| ≤ 2 * R₀ / r := by
    have e : r / d - 1 = (r - d) / d := by rw [sub_div, div_self hd0.ne']
    rw [e, abs_div, abs_of_pos hd0, div_le_div_iff₀ hd0 hr]
    have a1 : |r - d| * r ≤ R₀ * r := mul_le_mul_of_nonneg_right (h3.trans ht) hr.le
    have a2 : R₀ * r ≤ R₀ * (2 * d) := mul_le_mul_of_nonneg_left hd hR0
    linarith
  have hB : |d - r + r⁻¹ * p| ≤ 2 * R₀ ^ 2 / r := by
    have hpos : 0 < r * (d + r) := by positivity
    have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
    have e : d - r + r⁻¹ * p = (r * t ^ 2 + p * (d - r)) / (r * (d + r)) := by
      rw [eq_div_iff hpos.ne']
      linear_combination r * h1 + p * (d + r) * hrr
    have b0 : |p| * |r - d| ≤ r * t * t := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    have b1 : |r * t ^ 2 + p * (d - r)| ≤ |r * t ^ 2| + |p * (d - r)| := abs_add_le _ _
    have b2 : |r * t ^ 2| = r * t ^ 2 := abs_of_nonneg (by positivity)
    have b3 : |p * (d - r)| = |p| * |r - d| := by rw [abs_mul, abs_sub_comm d r]
    have h5 : t ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ ht0 ht 2
    have h6 : 2 * r * r * t ^ 2 ≤ 2 * r * r * R₀ ^ 2 :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h7 : 0 ≤ 2 * R₀ ^ 2 * r * d := by positivity
    have h8 : |r * t ^ 2 + p * (d - r)| * r ≤ (2 * r * t ^ 2) * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr.le
    rw [e, abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos hr]
    linarith
  have e1 : cexp (-(I * k * r)) * cexp (I * k * d) = cexp (I * ((k * (d - r) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : cexp (-(I * k * ((r⁻¹ * p : ℝ) : ℂ))) =
      cexp (I * ((-(k * (r⁻¹ * p)) : ℝ) : ℂ)) := by
    congr 1
    push_cast
    ring
  have hsplit : (r : ℂ) * cexp (-(I * k * r)) * (cexp (I * k * d) / d)
        - cexp (-(I * k * ((r⁻¹ * p : ℝ) : ℂ)))
      = ((r / d - 1 : ℝ) : ℂ) * cexp (I * ((k * (d - r) : ℝ) : ℂ))
        + (cexp (I * ((k * (d - r) : ℝ) : ℂ)) - cexp (I * ((-(k * (r⁻¹ * p)) : ℝ) : ℂ))) := by
    rw [e2, ← e1, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
    ring
  have hC := qf_exp_lip (k * (d - r)) (-(k * (r⁻¹ * p)))
  have e3 : k * (d - r) - -(k * (r⁻¹ * p)) = k * (d - r + r⁻¹ * p) := by ring
  rw [e3, abs_mul] at hC
  have hD : |k| * |d - r + r⁻¹ * p| ≤ |k| * (2 * R₀ ^ 2 / r) :=
    mul_le_mul_of_nonneg_left hB (abs_nonneg k)
  have e4 : (2 * R₀ + 2 * |k| * R₀ ^ 2) / r = 2 * R₀ / r + |k| * (2 * R₀ ^ 2 / r) := by ring
  rw [hsplit, e4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- The pointwise far field estimate for the kernel. -/
theorem qf_far_pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℝ)
    {R₀ : ℝ} {x y : E} (hy : ‖y‖ ≤ R₀) (hx0 : 0 < ‖x‖) (hx : 2 * R₀ ≤ ‖x‖) :
    ‖(‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * sph k (x - y)
        - cexp (-(I * k * (inner ℝ (‖x‖⁻¹ • x) y : ℝ)))‖ ≤ (2 * R₀ + 2 * |k| * R₀ ^ 2) / ‖x‖ := by
  have h3 : |‖x‖ - ‖x - y‖| ≤ ‖y‖ := by
    have h := abs_norm_sub_norm_le x (x - y)
    rwa [sub_sub_cancel] at h
  rw [real_inner_smul_left]
  unfold sph
  exact qf_far_scalar k hx0 (norm_sub_sq_real x y) (abs_real_inner_le_norm x y) h3 hy hx

/-- A unimodular continuous phase times an integrable function is integrable. -/
theorem qf_integrable_phase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℝ) {g : E → ℂ}
    (hgi : Integrable g) (n : E) :
    Integrable (fun y => cexp (-(I * k * (inner ℝ n y : ℝ))) * g y) := by
  have hc : Continuous (fun y : E => cexp (-(I * k * (inner ℝ n y : ℝ)))) := by fun_prop
  refine hgi.bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have h : -(I * (k : ℂ) * ((inner ℝ n y : ℝ) : ℂ)) = I * ((-(k * inner ℝ n y) : ℝ) : ℂ) := by
    push_cast
    ring
  show ‖cexp (-(I * k * (inner ℝ n y : ℝ)))‖ ≤ 1
  rw [h, Complex.norm_exp_I_mul_ofReal]

/-- The quantitative far field estimate. -/
theorem qf_far_est {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {g : E → ℂ} (hg : Measurable g) {M R₀ : ℝ} (hgb : ∀ y, ‖g y‖ ≤ M)
    (hgs : ∀ y, R₀ < ‖y‖ → g y = 0) {x : E} (hx0 : 0 < ‖x‖) (hx : 2 * |R₀| ≤ ‖x‖) :
    ‖(‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * (∫ y, sph k (x - y) * g y)
        - ∫ y, cexp (-(I * k * (inner ℝ (‖x‖⁻¹ • x) y : ℝ))) * g y‖
      ≤ (2 * |R₀| + 2 * |k| * R₀ ^ 2) / ‖x‖ * ∫ y, ‖g y‖ := by
  have hgi : Integrable g := qf_integrable_g hg hgb hgs
  have hI1 : Integrable
      (fun y => (‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * (sph k (x - y) * g y)) :=
    (conv_integrable h3 k hg hgb hgs x).const_mul _
  have hI2 : Integrable (fun y => cexp (-(I * k * (inner ℝ (‖x‖⁻¹ • x) y : ℝ))) * g y) :=
    qf_integrable_phase k hgi (‖x‖⁻¹ • x)
  rw [← integral_const_mul, ← integral_sub hI1 hI2]
  refine (norm_integral_le_of_norm_le
    (hgi.norm.const_mul ((2 * |R₀| + 2 * |k| * R₀ ^ 2) / ‖x‖))
    (Eventually.of_forall fun y => ?_)).trans (le_of_eq (integral_const_mul _ _))
  show ‖(‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * (sph k (x - y) * g y)
      - cexp (-(I * k * (inner ℝ (‖x‖⁻¹ • x) y : ℝ))) * g y‖
    ≤ (2 * |R₀| + 2 * |k| * R₀ ^ 2) / ‖x‖ * ‖g y‖
  by_cases hy : ‖y‖ ≤ R₀
  · have hR : 0 ≤ R₀ := (norm_nonneg y).trans hy
    have e : (‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * (sph k (x - y) * g y)
          - cexp (-(I * k * (inner ℝ (‖x‖⁻¹ • x) y : ℝ))) * g y
        = ((‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * sph k (x - y)
          - cexp (-(I * k * (inner ℝ (‖x‖⁻¹ • x) y : ℝ)))) * g y := by ring
    rw [abs_of_nonneg hR] at hx
    rw [e, norm_mul, abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_right (qf_far_pointwise k hy hx0 hx) (norm_nonneg _)
  · rw [hgs y (not_le.1 hy)]
    simp

/-- The convolution is an outgoing wave with the stated far field pattern. -/
theorem conv_far {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {g : E → ℂ} (hg : Measurable g) {M R₀ : ℝ} (hgb : ∀ y, ‖g y‖ ≤ M)
    (hgs : ∀ y, R₀ < ‖y‖ → g y = 0) :
    Outgoing k (fun x : E => ∫ y, sph k (x - y) * g y)
      (fun n => ∫ y, cexp (-(I * k * (inner ℝ n y : ℝ))) * g y) := by
  intro ε hε
  have hG : 0 ≤ ∫ y, ‖g y‖ := integral_nonneg (fun y => norm_nonneg _)
  have hC : 0 ≤ (2 * |R₀| + 2 * |k| * R₀ ^ 2) * ∫ y, ‖g y‖ := mul_nonneg (by positivity) hG
  have hdiv : 0 ≤ (2 * |R₀| + 2 * |k| * R₀ ^ 2) * (∫ y, ‖g y‖) / ε := div_nonneg hC hε.le
  have habs : 0 ≤ |R₀| := abs_nonneg R₀
  refine ⟨1 + 2 * |R₀| + (2 * |R₀| + 2 * |k| * R₀ ^ 2) * (∫ y, ‖g y‖) / ε, fun x hx => ?_⟩
  have hx0 : 0 < ‖x‖ := by linarith
  have hx2 : 2 * |R₀| ≤ ‖x‖ := by linarith
  have hx3 : (2 * |R₀| + 2 * |k| * R₀ ^ 2) * (∫ y, ‖g y‖) / ε ≤ ‖x‖ := by linarith
  refine (qf_far_est h3 k hg hgb hgs hx0 hx2).trans ?_
  rw [div_le_iff₀ hε] at hx3
  rw [div_mul_eq_mul_div, div_le_iff₀ hx0]
  linarith

/-- Fubini for the convolution against a continuous compactly supported function. -/
theorem conv_fubini {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {g : E → ℂ} (hg : Measurable g) {M R₀ : ℝ} (hgb : ∀ y, ‖g y‖ ≤ M)
    (hgs : ∀ y, R₀ < ‖y‖ → g y = 0) {h : E → ℂ} (hh : Continuous h)
    (hhc : HasCompactSupport h) :
    ∫ x, (∫ y, sph k (x - y) * g y) * h x = ∫ y, g y * ∫ z, sph k z * h (y + z) := by
  have hgi : Integrable g := qf_integrable_g hg hgb hgs
  have hhi : Integrable h := hh.integrable_of_hasCompactSupport hhc
  have hmeas : AEStronglyMeasurable (fun p : E × E => sph k (p.1 - p.2) * g p.2 * h p.1)
      ((volume : Measure E).prod volume) :=
    ((((qf_measurable_sph k).comp (measurable_fst.sub measurable_snd)).mul
      (hg.comp measurable_snd)).mul (hh.measurable.comp measurable_fst)).aestronglyMeasurable
  have hint : Integrable (Function.uncurry fun x y : E => sph k (x - y) * g y * h x)
      ((volume : Measure E).prod volume) := by
    refine (integrable_prod_iff hmeas).2 ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · exact (conv_integrable h3 k hg hgb hgs x).mul_const (h x)
    · refine (hhi.norm.const_mul (M * (2 * Real.pi * 1 ^ 2) + 1⁻¹ * ∫ y, ‖g y‖)).mono'
        hmeas.norm.integral_prod_right' (Eventually.of_forall fun x => ?_)
      have hnn : 0 ≤ ∫ y, ‖sph k (x - y) * g y * h x‖ :=
        integral_nonneg (fun y => norm_nonneg _)
      show ‖∫ y, ‖sph k (x - y) * g y * h x‖‖
        ≤ (M * (2 * Real.pi * 1 ^ 2) + 1⁻¹ * ∫ y, ‖g y‖) * ‖h x‖
      rw [Real.norm_of_nonneg hnn]
      calc ∫ y, ‖sph k (x - y) * g y * h x‖
          = ∫ y, ‖sph k (x - y) * g y‖ * ‖h x‖ :=
            integral_congr_ae (Eventually.of_forall fun y => norm_mul _ _)
        _ = (∫ y, ‖sph k (x - y) * g y‖) * ‖h x‖ := integral_mul_const _ _
        _ ≤ (M * (2 * Real.pi * 1 ^ 2) + 1⁻¹ * ∫ y, ‖g y‖) * ‖h x‖ :=
            mul_le_mul_of_nonneg_right (qf_int_norm_le h3 k hgi hgb x one_pos) (norm_nonneg _)
  calc ∫ x, (∫ y, sph k (x - y) * g y) * h x
      = ∫ x, ∫ y, sph k (x - y) * g y * h x :=
        integral_congr_ae (Eventually.of_forall fun x => (integral_mul_const (h x) _).symm)
    _ = ∫ y, ∫ x, sph k (x - y) * g y * h x := integral_integral_swap hint
    _ = ∫ y, g y * ∫ z, sph k z * h (y + z) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        have e1 : ∀ x : E, sph k (x - y) * g y * h x = g y * (sph k (x - y) * h x) :=
          fun x => by ring
        have e2 : ∫ x, sph k (x - y) * h x = ∫ z, sph k z * h (y + z) := by
          rw [← integral_add_left_eq_self (fun x => sph k (x - y) * h x) y]
          simp only [add_sub_cancel_left]
        show ∫ x, sph k (x - y) * g y * h x = g y * ∫ z, sph k z * h (y + z)
        rw [integral_congr_ae (Eventually.of_forall e1), integral_const_mul, e2]

/-- Algebra behind the splitting of the spherical wave into a cut piece and a remainder. -/
theorem qg_alg (e g : ℂ) (r m : ℝ) :
    e / (r : ℂ) * g - e * ((r / m ^ 2 : ℝ) : ℂ) * g
      = e / (r : ℂ) * (((1 - r ^ 2 / m ^ 2 : ℝ) : ℂ) * g) := by
  have h1 : e / (r : ℂ) * ((r : ℂ) ^ 2 / (m : ℂ) ^ 2) = e * ((r : ℂ) / (m : ℂ) ^ 2) := by
    rcases eq_or_ne r 0 with h | h
    · rw [h]
      simp
    · have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
      have h2 : (r : ℂ)⁻¹ * (r : ℂ) ^ 2 = (r : ℂ) := by rw [pow_two, inv_mul_cancel_left₀ hc]
      calc e / (r : ℂ) * ((r : ℂ) ^ 2 / (m : ℂ) ^ 2)
          = e * ((r : ℂ)⁻¹ * (r : ℂ) ^ 2) / (m : ℂ) ^ 2 := by ring
        _ = e * ((r : ℂ) / (m : ℂ) ^ 2) := by rw [h2]; ring
  push_cast
  linear_combination g * h1

/-- An `ε / 3` step. -/
theorem qg_eps {a b c d : ℂ} {η ε : ℝ} (h1 : ‖a - c‖ ≤ η) (h2 : ‖b - d‖ ≤ η)
    (h4 : ‖c - d‖ < ε / 3) (h5 : η < ε / 3) : ‖a - b‖ < ε := by
  have h : a - b = (a - c) + (c - d) - (b - d) := by ring
  have h6 : ‖a - b‖ ≤ ‖a - c‖ + ‖c - d‖ + ‖b - d‖ := by
    rw [h]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- A small positive radius making the remainder bound small. -/
theorem qg_exists_rho {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ 4 * Real.pi * ρ ^ 2 * M < ε := by
  have hC : 0 < 4 * Real.pi * M + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hM) one_pos
  refine ⟨Real.sqrt (ε / (4 * Real.pi * M + 1)), Real.sqrt_pos.2 (div_pos hε hC), ?_⟩
  rw [Real.sq_sqrt (div_pos hε hC).le]
  have h1 : 4 * Real.pi * (ε / (4 * Real.pi * M + 1)) * M
      = 4 * Real.pi * M * ε / (4 * Real.pi * M + 1) := by ring
  rw [h1, div_lt_iff₀ hC]
  nlinarith [hε]

/-- The cut kernel is continuous everywhere. -/
theorem qg_ker_continuous {E : Type*} [NormedAddCommGroup E] (k : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (fun z : E => cexp (I * k * ‖z‖) * ((‖z‖ / (max ‖z‖ ρ) ^ 2 : ℝ) : ℂ)) := by
  have hne : ∀ z : E, (max ‖z‖ ρ) ^ 2 ≠ 0 :=
    fun z => pow_ne_zero 2 (ne_of_gt (lt_max_of_lt_right hρ))
  have h1 : Continuous (fun z : E => ‖z‖ / (max ‖z‖ ρ) ^ 2) :=
    continuous_norm.div ((continuous_norm.max continuous_const).pow 2) hne
  have h0 : Continuous (fun z : E => cexp (I * k * ‖z‖)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_norm))
  exact h0.mul (Complex.continuous_ofReal.comp h1)

/-- The cut kernel is bounded by `1 / ρ`. -/
theorem qg_ker_norm_le {E : Type*} [NormedAddCommGroup E] (k : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : E) :
    ‖cexp (I * k * ‖z‖) * ((‖z‖ / (max ‖z‖ ρ) ^ 2 : ℝ) : ℂ)‖ ≤ ρ⁻¹ := by
  have hm : ρ ≤ max ‖z‖ ρ := le_max_right _ _
  have hz : ‖z‖ ≤ max ‖z‖ ρ := le_max_left _ _
  have hmpos : 0 < max ‖z‖ ρ := lt_of_lt_of_le hρ hm
  rw [norm_mul, qf_norm_exp, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg z) (sq_nonneg (max ‖z‖ ρ))),
    div_le_iff₀ (pow_pos hmpos 2), inv_mul_eq_div, le_div_iff₀ hρ, pow_two]
  exact mul_le_mul hz hm hρ.le hmpos.le

/-- Pointwise bound of the cut integrand. -/
theorem qg_cut_norm_le {E : Type*} [NormedAddCommGroup E] (k : ℝ) (g : E → ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) (x y : E) :
    ‖cexp (I * k * ‖x - y‖) * ((‖x - y‖ / (max ‖x - y‖ ρ) ^ 2 : ℝ) : ℂ) * g y‖
      ≤ ρ⁻¹ * ‖g y‖ := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (qg_ker_norm_le k hρ (x - y)) (norm_nonneg _)

/-- The cut integrand is integrable. -/
theorem qg_cut_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℝ) {g : E → ℂ}
    (hgi : Integrable g) {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    Integrable (fun y : E =>
      cexp (I * k * ‖x - y‖) * ((‖x - y‖ / (max ‖x - y‖ ρ) ^ 2 : ℝ) : ℂ) * g y) := by
  have hK := qg_ker_continuous (E := E) k hρ
  refine (hgi.norm.const_mul ρ⁻¹).mono'
    ((hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hgi.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  exact qg_cut_norm_le k g hρ x y

/-- The convolution with the cut kernel is continuous. -/
theorem qg_cut_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℝ) {g : E → ℂ}
    (hgi : Integrable g) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (fun x : E => ∫ y,
      cexp (I * k * ‖x - y‖) * ((‖x - y‖ / (max ‖x - y‖ ρ) ^ 2 : ℝ) : ℂ) * g y) := by
  have hK := qg_ker_continuous (E := E) k hρ
  refine continuous_of_dominated
    (F := fun x y : E =>
      cexp (I * k * ‖x - y‖) * ((‖x - y‖ / (max ‖x - y‖ ρ) ^ 2 : ℝ) : ℂ) * g y)
    (bound := fun y => ρ⁻¹ * ‖g y‖)
    (fun x => (qg_cut_integrable k hgi hρ x).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun y => qg_cut_norm_le k g hρ x y)
    (hgi.norm.const_mul ρ⁻¹) (Eventually.of_forall fun y => ?_)
  exact (hK.comp (continuous_id.sub continuous_const)).mul continuous_const

/-- The remainder, carried by the ball of radius `ρ` about `x`, is uniformly small. -/
theorem qg_rem_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {g : E → ℂ} (hg : Measurable g) {M : ℝ} (hgb : ∀ y, ‖g y‖ ≤ M) {ρ : ℝ}
    (hρ : 0 < ρ) (x : E) :
    ‖∫ y, sph k (x - y) * (((1 - ‖x - y‖ ^ 2 / (max ‖x - y‖ ρ) ^ 2 : ℝ) : ℂ) * g y)‖
      ≤ 4 * Real.pi * ρ ^ 2 * M := by
  have hmeas : Measurable
      (fun w : E => ((1 - ‖w‖ ^ 2 / (max ‖w‖ ρ) ^ 2 : ℝ) : ℂ) * g (x + w)) :=
    (Complex.measurable_ofReal.comp (measurable_const.sub ((measurable_norm.pow_const 2).div
      ((measurable_norm.max measurable_const).pow_const 2)))).mul
      (hg.comp (measurable_const.add measurable_id))
  have hb : ∀ w : E, ‖((1 - ‖w‖ ^ 2 / (max ‖w‖ ρ) ^ 2 : ℝ) : ℂ) * g (x + w)‖ ≤ M := by
    intro w
    have hle : ‖w‖ ^ 2 / (max ‖w‖ ρ) ^ 2 ≤ 1 :=
      div_le_one_of_le₀ (pow_le_pow_left₀ (norm_nonneg w) (le_max_left _ _) 2) (sq_nonneg _)
    have hnn : 0 ≤ ‖w‖ ^ 2 / (max ‖w‖ ρ) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle)]
    calc (1 - ‖w‖ ^ 2 / (max ‖w‖ ρ) ^ 2) * ‖g (x + w)‖ ≤ 1 * M :=
          mul_le_mul (by linarith) (hgb _) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hs : ∀ w : E, ρ < ‖w‖ →
      ((1 - ‖w‖ ^ 2 / (max ‖w‖ ρ) ^ 2 : ℝ) : ℂ) * g (x + w) = 0 := by
    intro w hw
    rw [max_eq_left hw.le, div_self (pow_ne_zero 2 (ne_of_gt (hρ.trans hw))), sub_self,
      Complex.ofReal_zero, zero_mul]
  have key : ∫ y, sph k (x - y) * (((1 - ‖x - y‖ ^ 2 / (max ‖x - y‖ ρ) ^ 2 : ℝ) : ℂ) * g y)
      = ∫ w, sph k (0 - w) * (((1 - ‖w‖ ^ 2 / (max ‖w‖ ρ) ^ 2 : ℝ) : ℂ) * g (x + w)) := by
    refine (integral_add_left_eq_self (μ := volume) (fun y : E =>
      sph k (x - y) * (((1 - ‖x - y‖ ^ 2 / (max ‖x - y‖ ρ) ^ 2 : ℝ) : ℂ) * g y)) x).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show sph k (x - (x + w)) *
        (((1 - ‖x - (x + w)‖ ^ 2 / (max ‖x - (x + w)‖ ρ) ^ 2 : ℝ) : ℂ) * g (x + w))
      = sph k (0 - w) * (((1 - ‖w‖ ^ 2 / (max ‖w‖ ρ) ^ 2 : ℝ) : ℂ) * g (x + w))
    rw [sub_add_cancel_left, zero_sub, norm_neg]
  rw [key]
  exact conv_bound h3 k hmeas hρ.le hb hs (0 : E)

/-- The convolution is uniformly close to the convolution with the cut kernel. -/
theorem qg_diff_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {g : E → ℂ} (hg : Measurable g) {M R₀ : ℝ} (hgb : ∀ y, ‖g y‖ ≤ M)
    (hgs : ∀ y, R₀ < ‖y‖ → g y = 0) {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    ‖(∫ y, sph k (x - y) * g y) - ∫ y,
        cexp (I * k * ‖x - y‖) * ((‖x - y‖ / (max ‖x - y‖ ρ) ^ 2 : ℝ) : ℂ) * g y‖
      ≤ 4 * Real.pi * ρ ^ 2 * M := by
  have hgi : Integrable g := qf_integrable_g hg hgb hgs
  have h1 : (∫ y, sph k (x - y) * g y) - ∫ y,
        cexp (I * k * ‖x - y‖) * ((‖x - y‖ / (max ‖x - y‖ ρ) ^ 2 : ℝ) : ℂ) * g y
      = ∫ y, sph k (x - y) * (((1 - ‖x - y‖ ^ 2 / (max ‖x - y‖ ρ) ^ 2 : ℝ) : ℂ) * g y) := by
    rw [← integral_sub (conv_integrable h3 k hg hgb hgs x) (qg_cut_integrable k hgi hρ x)]
    exact integral_congr_ae (Eventually.of_forall fun y =>
      qg_alg (cexp (I * k * ‖x - y‖)) (g y) ‖x - y‖ (max ‖x - y‖ ρ))
  rw [h1]
  exact qg_rem_bound h3 k hg hgb hρ x

/-- The convolution of the spherical wave with a bounded, boundedly supported density is
continuous. -/
theorem conv_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {g : E → ℂ} (hg : Measurable g) {M R₀ : ℝ} (hgb : ∀ y, ‖g y‖ ≤ M)
    (hgs : ∀ y, R₀ < ‖y‖ → g y = 0) :
    Continuous (fun x : E => ∫ y, sph k (x - y) * g y) := by
  have hM : 0 ≤ M := (norm_nonneg (g 0)).trans (hgb 0)
  have hgi : Integrable g := qf_integrable_g hg hgb hgs
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  obtain ⟨ρ, hρ, hρε⟩ := qg_exists_rho hM (show (0 : ℝ) < ε / 3 by linarith)
  obtain ⟨δ, hδ, hδ'⟩ :=
    Metric.continuous_iff.1 (qg_cut_continuous k hgi hρ) x₀ (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have h4 := hδ' x hx
  rw [dist_eq_norm] at h4 ⊢
  exact qg_eps (qg_diff_bound h3 k hg hgb hgs hρ x) (qg_diff_bound h3 k hg hgb hgs hρ x₀) h4 hρε

/-! ## Cutoff profiles -/

/-- A smooth cutoff on the line: `1` up to `1`, `0` from `2` on, of size at most `1`. -/
theorem exists_cutoff : ∃ η : ℝ → ℂ, ContDiff ℝ ∞ η ∧ (∀ r, r ≤ 1 → η r = 1) ∧
    (∀ r, 2 ≤ r → η r = 0) ∧ ∀ r, ‖η r‖ ≤ 1 := by
  refine ⟨fun r => ((1 - Real.smoothTransition (r - 1) : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun r : ℝ => 1 - Real.smoothTransition (r - 1) :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
    exact Complex.ofRealCLM.contDiff.comp h1
  · intro r hr
    beta_reduce
    rw [Real.smoothTransition.zero_of_nonpos (show r - 1 ≤ 0 by linarith)]
    simp
  · intro r hr
    beta_reduce
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ r - 1 by linarith)]
    simp
  · intro r
    beta_reduce
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor
    · linarith [Real.smoothTransition.le_one (r - 1)]
    · linarith [Real.smoothTransition.nonneg (r - 1)]

/-- A function constant to the left of `a` has zero derivative left of `a`. -/
theorem deriv_zero_left {G : ℝ → ℂ} {c : ℂ} {a : ℝ} (hG : ∀ r, r ≤ a → G r = c) {r : ℝ}
    (hr : r < a) : deriv G r = 0 := by
  have hev : (fun y => G y - c) =ᶠ[𝓝 r] (0 : ℝ → ℂ) := by
    filter_upwards [Iio_mem_nhds hr] with y hy
    rw [hG y (le_of_lt hy), sub_self, Pi.zero_apply]
  have h1 : HasDerivAt (fun y => G y - c) 0 r :=
    (hasDerivAt_zero (x := r)).congr_of_eventuallyEq hev
  have h2 := h1.add_const c
  have e : (fun y => G y - c + c) = G := by
    funext y; ring
  rw [e] at h2
  exact h2.deriv

/-- A function constant to the right of `a` has zero derivative right of `a`. -/
theorem deriv_zero_right {G : ℝ → ℂ} {c : ℂ} {a : ℝ} (hG : ∀ r, a ≤ r → G r = c) {r : ℝ}
    (hr : a < r) : deriv G r = 0 := by
  have hev : (fun y => G y - c) =ᶠ[𝓝 r] (0 : ℝ → ℂ) := by
    filter_upwards [Ioi_mem_nhds hr] with y hy
    rw [hG y (le_of_lt hy), sub_self, Pi.zero_apply]
  have h1 : HasDerivAt (fun y => G y - c) 0 r :=
    (hasDerivAt_zero (x := r)).congr_of_eventuallyEq hev
  have h2 := h1.add_const c
  have e : (fun y => G y - c + c) = G := by
    funext y; ring
  rw [e] at h2
  exact h2.deriv

/-- The radial factor `G'' + 2 i k G'` built from a profile `G`. -/
noncomputable def prof (k : ℝ) (G : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv G) r + 2 * I * k * deriv G r

theorem prof_contDiff (k : ℝ) {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (prof k G) := by
  have h1 : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.1 hG).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv G)) := (contDiff_infty_iff_deriv.1 h1).2
  unfold prof
  exact h2.add (contDiff_const.mul h1)

/-- The radial factor vanishes left of a point up to which the profile is constant. -/
theorem prof_zero_left (k : ℝ) {G : ℝ → ℂ} {c : ℂ} {a : ℝ} (hG : ∀ r, r ≤ a → G r = c) {r : ℝ}
    (hr : r < a) : prof k G r = 0 := by
  have h1 : deriv G r = 0 := deriv_zero_left hG hr
  have hev : deriv G =ᶠ[𝓝 r] (0 : ℝ → ℂ) := by
    filter_upwards [Iio_mem_nhds hr] with y hy
    rw [deriv_zero_left hG hy, Pi.zero_apply]
  have h2 : deriv (deriv G) r = 0 := by
    rw [hev.deriv_eq, deriv_zero, Pi.zero_apply]
  unfold prof
  rw [h1, h2]
  ring

/-- The radial factor vanishes right of a point from which the profile is constant. -/
theorem prof_zero_right (k : ℝ) {G : ℝ → ℂ} {c : ℂ} {a : ℝ} (hG : ∀ r, a ≤ r → G r = c)
    {r : ℝ} (hr : a < r) : prof k G r = 0 := by
  have h1 : deriv G r = 0 := deriv_zero_right hG hr
  have hev : deriv G =ᶠ[𝓝 r] (0 : ℝ → ℂ) := by
    filter_upwards [Ioi_mem_nhds hr] with y hy
    rw [deriv_zero_right hG hy, Pi.zero_apply]
  have h2 : deriv (deriv G) r = 0 := by
    rw [hev.deriv_eq, deriv_zero, Pi.zero_apply]
  unfold prof
  rw [h1, h2]
  ring

/-- The radial factor of a difference of smooth profiles. -/
theorem prof_sub (k : ℝ) {G₁ G₂ : ℝ → ℂ} (h₁ : ContDiff ℝ ∞ G₁) (h₂ : ContDiff ℝ ∞ G₂) (r : ℝ) :
    prof k (fun s => G₁ s - G₂ s) r = prof k G₁ r - prof k G₂ r := by
  have d1 : Differentiable ℝ G₁ := (contDiff_infty_iff_deriv.1 h₁).1
  have d2 : Differentiable ℝ G₂ := (contDiff_infty_iff_deriv.1 h₂).1
  have c1 : ContDiff ℝ ∞ (deriv G₁) := (contDiff_infty_iff_deriv.1 h₁).2
  have c2 : ContDiff ℝ ∞ (deriv G₂) := (contDiff_infty_iff_deriv.1 h₂).2
  have e1 : deriv (fun s => G₁ s - G₂ s) = fun s => deriv G₁ s - deriv G₂ s := by
    funext s
    exact deriv_fun_sub (d1 s) (d2 s)
  have e2 : deriv (fun s => deriv G₁ s - deriv G₂ s) r =
      deriv (deriv G₁) r - deriv (deriv G₂) r :=
    deriv_fun_sub ((contDiff_infty_iff_deriv.1 c1).1 r) ((contDiff_infty_iff_deriv.1 c2).1 r)
  unfold prof
  rw [e1, e2]
  ring

/-! ## Radial test functions and shell integrals -/

theorem sph_neg {E : Type*} [NormedAddCommGroup E] (k : ℝ) (y : E) : sph k (-y) = sph k y := by
  unfold sph
  rw [norm_neg]

/-- A compactly supported function vanishes outside some ball. -/
theorem support_bound {E : Type*} [NormedAddCommGroup E] {f : E → ℂ}
    (hf : HasCompactSupport f) : ∃ ρ : ℝ, ∀ z : E, ρ < ‖z‖ → f z = 0 := by
  obtain ⟨ρ, hρ⟩ := hf.isCompact.isBounded.subset_closedBall (0 : E)
  refine ⟨ρ, fun z hz => image_eq_zero_of_notMem_tsupport fun hmem => ?_⟩
  have h1 := hρ hmem
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  exact absurd h1 (not_le.2 hz)

/-- For a smooth profile that is constant up to `a > 0` and constant from `b` on, the radial
function `prof k G ‖y‖ * sph k y` is continuous with compact support. -/
theorem prof_radial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h3 : Module.finrank ℝ E = 3) (k : ℝ) {G : ℝ → ℂ}
    (hG : ContDiff ℝ ∞ G) {c₁ c₂ : ℂ} {a b : ℝ} (ha : 0 < a) (h1 : ∀ r, r ≤ a → G r = c₁)
    (h2 : ∀ r, b ≤ r → G r = c₂) :
    Continuous (fun y : E => prof k G ‖y‖ * sph k y) ∧
      HasCompactSupport (fun y : E => prof k G ‖y‖ * sph k y) := by
  obtain ⟨hc, hs, -⟩ := radial_test h3 k (F := prof k G) (prof_contDiff k hG) (δ := a / 2)
    (R := b + 1) (half_pos ha)
    (fun r hr => prof_zero_left k h1 (lt_of_le_of_lt hr (half_lt_self ha)))
    (fun r hr => prof_zero_right k h2 (lt_of_lt_of_le (lt_add_one b) hr))
  exact ⟨hc.continuous, hs⟩

/-- The pairing of a function with the radial profile `sph k · prof k G`. -/
noncomputable def shellInt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℝ) (W : E → ℂ)
    (G : ℝ → ℂ) : ℂ :=
  ∫ y : E, W y * (sph k y * prof k G ‖y‖)

theorem shell_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) {c₁ c₂ : ℂ} {a b : ℝ} (ha : 0 < a)
    (h1 : ∀ r, r ≤ a → G r = c₁) (h2 : ∀ r, b ≤ r → G r = c₂) {W : E → ℂ}
    (hW : Continuous W) : Integrable (fun y : E => W y * (sph k y * prof k G ‖y‖)) := by
  obtain ⟨hc, hs⟩ := prof_radial (E := E) h3 k hG ha h1 h2
  have e : (fun y : E => W y * (sph k y * prof k G ‖y‖)) =
      fun y : E => W y * (prof k G ‖y‖ * sph k y) := by
    funext y; ring
  rw [e]
  exact (hW.mul hc).integrable_of_hasCompactSupport hs.mul_left

/-- The radial test function built from the far cutoff `r ↦ η (r - R + 1)` and the near cutoff
`r ↦ η (r / ε)`: smooth, compactly supported, and `Δ + k²` of it is explicit. -/
theorem radial_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h3 : Module.finrank ℝ E = 3) (k : ℝ) {η : ℝ → ℂ}
    (hη : ContDiff ℝ ∞ η) (h1 : ∀ r, r ≤ 1 → η r = 1) (h2 : ∀ r, 2 ≤ r → η r = 0) {R ε : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (hR2 : 2 * ε ≤ R + 1) :
    ∃ Y : E → ℂ, ContDiff ℝ ∞ Y ∧ HasCompactSupport Y ∧
      (∀ y : E, Y y = (η (‖y‖ - R + 1) - η (‖y‖ / ε)) * sph k y) ∧
      ∀ y : E, Δ Y y + (k : ℂ) ^ 2 * Y y =
        sph k y * (prof k (fun r => η (r - R + 1)) ‖y‖ - prof k (fun r => η (r / ε)) ‖y‖) := by
  have hθ : ContDiff ℝ ∞ fun r : ℝ => η (r - R + 1) :=
    hη.comp ((contDiff_id.sub contDiff_const).add contDiff_const)
  have hηε : ContDiff ℝ ∞ fun r : ℝ => η (r / ε) := hη.comp (contDiff_id.div_const ε)
  obtain ⟨hc, hs, hl⟩ := radial_test (E := E) h3 k
    (F := fun r => η (r - R + 1) - η (r / ε)) (hθ.sub hηε) (δ := ε) (R := R + 1) hε
    (fun r hr => by
      beta_reduce
      rw [h1 (r - R + 1) (by linarith), h1 (r / ε) ((div_le_one hε).2 hr), sub_self])
    (fun r hr => by
      beta_reduce
      rw [h2 (r - R + 1) (by linarith), h2 (r / ε) ((le_div_iff₀ hε).2 (by linarith)), sub_self])
  refine ⟨_, hc, hs, fun y => rfl, fun y => ?_⟩
  rw [hl y, ← prof_sub k hθ hηε ‖y‖]
  rfl

/-! ## The fundamental solution -/

/-- One step of the computation: the near shell integral of a test function in terms of the
pairing of `Δχ + k²χ` with the spherical wave. -/
theorem fund_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (h1 : ∀ r, r ≤ 1 → η r = 1)
    (h2 : ∀ r, 2 ≤ r → η r = 0) (hηb : ∀ r, ‖η r‖ ≤ 1) {χ : E → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (x : E) {R H : ℝ} (hR : 1 ≤ R)
    (hfar : ∀ y : E, R ≤ ‖y‖ → χ (x + y) = 0 ∧ Δ χ (x + y) = 0)
    (hH : ∀ y : E, ‖Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)‖ ≤ H) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) :
    shellInt k (fun y => χ (x + y)) (fun r => η (r / ε)) =
      -(∫ y, sph k (0 - y) * (Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y))) +
        ∫ y, sph k (0 - y) * ((Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)) * η (‖y‖ / ε)) := by
  have hθ : ContDiff ℝ ∞ fun r : ℝ => η (r - R + 1) :=
    hη.comp ((contDiff_id.sub contDiff_const).add contDiff_const)
  have hηε : ContDiff ℝ ∞ fun r : ℝ => η (r / ε) := hη.comp (contDiff_id.div_const ε)
  have hθ1 : ∀ r, r ≤ R → η (r - R + 1) = 1 := fun r hr => h1 _ (by linarith)
  have hθ2 : ∀ r, R + 1 ≤ r → η (r - R + 1) = 0 := fun r hr => h2 _ (by linarith)
  have hε1 : ∀ r, r ≤ ε → η (r / ε) = 1 := fun r hr => h1 _ ((div_le_one hε).2 hr)
  have hε3 : ∀ r, 2 * ε ≤ r → η (r / ε) = 0 := fun r hr => h2 _ ((le_div_iff₀ hε).2 hr)
  have hεR : ε ≤ R := by linarith
  have hR2 : 2 * ε ≤ R + 1 := by linarith
  obtain ⟨Y, hY1, hY2, hY3, hY4⟩ := radial_pair (E := E) h3 k hη h1 h2 (R := R) (ε := ε) hε
    hεR hR2
  have hu : ContDiff ℝ ∞ fun y : E => χ (x + y) := hχ.comp (contDiff_const.add contDiff_id)
  have hcu : Continuous fun y : E => χ (x + y) := hu.continuous
  have hcl : Continuous fun y : E => Δ χ (x + y) :=
    (lap_continuous hχ).comp (continuous_const.add continuous_id)
  have hch : Continuous fun y : E => Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y) :=
    hcl.add (continuous_const.mul hcu)
  have hcY : Continuous Y := hY1.continuous
  have hcLY : Continuous (Δ Y) := lap_continuous hY1
  -- integration by parts
  have I1 : Integrable fun y : E => χ (x + y) * Δ Y y :=
    (hcu.mul hcLY).integrable_of_hasCompactSupport (lap_compactSupport hY2).mul_left
  have I2 : Integrable fun y : E => χ (x + y) * Y y :=
    (hcu.mul hcY).integrable_of_hasCompactSupport hY2.mul_left
  have I3 : Integrable fun y : E => Δ χ (x + y) * Y y :=
    (hcl.mul hcY).integrable_of_hasCompactSupport hY2.mul_left
  have eI : ∫ y, Δ χ (x + y) * Y y = ∫ y, χ (x + y) * Δ Y y := by
    have h4 := lap_ibp hu hY1 hY2
    simp only [lap_translate x] at h4
    exact h4
  have eA : ∫ y, χ (x + y) * (Δ Y y + (k : ℂ) ^ 2 * Y y) =
      (∫ y, χ (x + y) * Δ Y y) + (k : ℂ) ^ 2 * ∫ y, χ (x + y) * Y y := by
    rw [← integral_const_mul, ← integral_add I1 (I2.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce; ring
  have eB : ∫ y, (Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)) * Y y =
      (∫ y, Δ χ (x + y) * Y y) + (k : ℂ) ^ 2 * ∫ y, χ (x + y) * Y y := by
    rw [← integral_const_mul, ← integral_add I3 (I2.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce; ring
  -- the left side in terms of shell integrals
  have J1 := shell_integrable (E := E) h3 k hθ (lt_of_lt_of_le one_pos hR) hθ1 hθ2 hcu
  have J2 := shell_integrable (E := E) h3 k hηε hε hε1 hε3 hcu
  have eL : ∫ y, χ (x + y) * (Δ Y y + (k : ℂ) ^ 2 * Y y) =
      shellInt k (fun y => χ (x + y)) (fun r => η (r - R + 1)) -
        shellInt k (fun y => χ (x + y)) (fun r => η (r / ε)) := by
    unfold shellInt
    rw [← integral_sub J1 J2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [hY4 y]; ring
  have eZ : shellInt k (fun y => χ (x + y)) (fun r => η (r - R + 1)) = 0 := by
    unfold shellInt
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    rw [Pi.zero_apply]
    beta_reduce
    rcases lt_or_ge ‖y‖ R with hy | hy
    · rw [prof_zero_left k hθ1 hy]; ring
    · rw [(hfar y hy).1]; ring
  -- the right side
  have hm : Measurable fun y : E => Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y) := hch.measurable
  have hmη : Measurable fun y : E =>
      (Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)) * η (‖y‖ / ε) :=
    (hch.mul (hη.continuous.comp (continuous_norm.div_const ε))).measurable
  have hzero : ∀ y : E, R < ‖y‖ → Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y) = 0 := by
    intro y hy
    rw [(hfar y hy.le).1, (hfar y hy.le).2]; ring
  have K1 := conv_integrable (E := E) h3 k hm hH hzero (0 : E)
  have K2 := conv_integrable (E := E) h3 k hmη (M := H) (R₀ := R)
    (fun y => by
      rw [norm_mul]
      calc ‖Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)‖ * ‖η (‖y‖ / ε)‖
          ≤ H * 1 := mul_le_mul (hH y) (hηb _) (norm_nonneg _)
            (le_trans (norm_nonneg _) (hH y))
        _ = H := mul_one H)
    (fun y hy => by rw [hzero y hy, zero_mul]) (0 : E)
  have eR : ∫ y, (Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)) * Y y =
      (∫ y, sph k (0 - y) * (Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y))) -
        ∫ y, sph k (0 - y) * ((Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)) * η (‖y‖ / ε)) := by
    rw [← integral_sub K1 K2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [hY3 y, zero_sub, sph_neg]
    rcases le_or_gt ‖y‖ R with hy | hy
    · rw [hθ1 ‖y‖ hy]; ring
    · rw [hzero y hy]; ring
  have hmain : shellInt k (fun y => χ (x + y)) (fun r => η (r - R + 1)) -
      shellInt k (fun y => χ (x + y)) (fun r => η (r / ε)) =
      (∫ y, sph k (0 - y) * (Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y))) -
        ∫ y, sph k (0 - y) * ((Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)) * η (‖y‖ / ε)) := by
    rw [← eL, ← eR, eA, eB, eI]
  rw [eZ] at hmain
  linear_combination -hmain

/-- **The outgoing fundamental solution.** For every smooth compactly supported `χ` and every
point `x`, `∫ (e^{ik|y|}/|y|) (Δχ + k²χ)(x + y) dy = -4π χ(x)`: the function
`-e^{ik|y|}/(4π|y|)` is a fundamental solution of `Δ + k²` in three dimensions. -/
theorem fund_sol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {χ : E → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (x : E) :
    ∫ y, sph k y * (Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)) = -(4 * Real.pi * χ x) := by
  obtain ⟨η, hη, h1, h2, hηb⟩ := exists_cutoff
  obtain ⟨ρ, hρ⟩ := support_bound hχc
  obtain ⟨ρ', hρ'⟩ := support_bound (lap_compactSupport hχc)
  have hcu : Continuous fun y : E => χ (x + y) :=
    hχ.continuous.comp (continuous_const.add continuous_id)
  have hcl : Continuous fun y : E => Δ χ (x + y) :=
    (lap_continuous hχ).comp (continuous_const.add continuous_id)
  have hch : Continuous fun y : E => Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y) :=
    hcl.add (continuous_const.mul hcu)
  have hfar : ∀ y : E, |ρ| + |ρ'| + ‖x‖ + 1 ≤ ‖y‖ → χ (x + y) = 0 ∧ Δ χ (x + y) = 0 := by
    intro y hy
    have hn : ‖y‖ - ‖x‖ ≤ ‖x + y‖ := by
      have h4 := norm_sub_norm_le y (-x)
      rw [norm_neg, sub_neg_eq_add, add_comm y x] at h4
      exact h4
    have a1 := le_abs_self ρ
    have a2 := le_abs_self ρ'
    have a3 := abs_nonneg ρ
    have a4 := abs_nonneg ρ'
    exact ⟨hρ _ (by linarith), hρ' _ (by linarith)⟩
  have hR : (1 : ℝ) ≤ |ρ| + |ρ'| + ‖x‖ + 1 := by
    linarith [abs_nonneg ρ, abs_nonneg ρ', norm_nonneg x]
  obtain ⟨H, hH⟩ : ∃ H : ℝ, ∀ y : E, ‖Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)‖ ≤ H := by
    have hsupp : HasCompactSupport fun y : E => Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (|ρ| + |ρ'| + ‖x‖ + 1)) ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      rw [(hfar y hy.le).1, (hfar y hy.le).2]
      ring
    exact hch.bounded_above_of_compact_support hsupp
  have hT : ∀ ε : ℝ, 0 < ε →
      ‖∫ y, sph k (0 - y) * ((Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)) * η (‖y‖ / ε))‖ ≤
        4 * Real.pi * (2 * ε) ^ 2 * H := by
    intro ε hε
    refine conv_bound (E := E) h3 k
      (g := fun y => (Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)) * η (‖y‖ / ε))
      (hch.mul (hη.continuous.comp (continuous_norm.div_const ε))).measurable (M := H)
      (R₀ := 2 * ε) (by linarith)
      (fun y => by
        rw [norm_mul]
        calc ‖Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)‖ * ‖η (‖y‖ / ε)‖
            ≤ H * 1 := mul_le_mul (hH y) (hηb _) (norm_nonneg _)
              (le_trans (norm_nonneg _) (hH y))
          _ = H := mul_one H)
      (fun y hy => by
        beta_reduce
        rw [h2 (‖y‖ / ε) ((le_div_iff₀ hε).2 hy.le), mul_zero]) (0 : E)
  have hTlim : Tendsto (fun ε : ℝ => ∫ y, sph k (0 - y) *
      ((Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)) * η (‖y‖ / ε))) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun ε : ℝ => 4 * Real.pi * (2 * ε) ^ 2 * H) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : Continuous fun ε : ℝ => 4 * Real.pi * (2 * ε) ^ 2 * H := by fun_prop
      have h5 := (hc0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have e0 : 4 * Real.pi * (2 * (0 : ℝ)) ^ 2 * H = 0 := by ring
      rw [e0] at h5
      exact h5
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hT ε hε
  have hlim := near_limit h3 k hη h1 h2 hχ.continuous x
  have e2 : Tendsto (fun ε : ℝ =>
      -(∫ y, sph k (0 - y) * (Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y))) +
        ∫ y, sph k (0 - y) * ((Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)) * η (‖y‖ / ε)))
      (𝓝[>] 0) (𝓝 (4 * Real.pi * χ x)) := by
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    exact fund_step h3 k hη h1 h2 hηb hχ x hR hfar hH hε.1 hε.2.le
  have e1 := hTlim.const_add
    (-(∫ y, sph k (0 - y) * (Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y))))
  have e3 := tendsto_nhds_unique e2 e1
  have eA : (∫ y, sph k (0 - y) * (Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y))) =
      ∫ y, sph k y * (Δ χ (x + y) + (k : ℂ) ^ 2 * χ (x + y)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [zero_sub, sph_neg]
  rw [← eA]
  linear_combination e3

/-- **The Green convolution solves the equation weakly.** For a bounded measurable `g` of
bounded support, `u(x) = ∫ (e^{ik|x - y|}/|x - y|) g(y) dy` satisfies
`∫ u (Δχ + k²χ) = -4π ∫ g χ` for every test function `χ`. -/
theorem conv_weak {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {g : E → ℂ} (hg : Measurable g) {M R₀ : ℝ} (hgb : ∀ y, ‖g y‖ ≤ M)
    (hgs : ∀ y, R₀ < ‖y‖ → g y = 0) {χ : E → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) :
    ∫ x, (∫ y, sph k (x - y) * g y) * (Δ χ x + (k : ℂ) ^ 2 * χ x) =
      -(4 * Real.pi * ∫ y, g y * χ y) := by
  obtain ⟨ρ, hρ⟩ := support_bound hχc
  obtain ⟨ρ', hρ'⟩ := support_bound (lap_compactSupport hχc)
  have hh : Continuous fun x : E => Δ χ x + (k : ℂ) ^ 2 * χ x :=
    (lap_continuous hχ).add (continuous_const.mul hχ.continuous)
  have hhc : HasCompactSupport fun x : E => Δ χ x + (k : ℂ) ^ 2 * χ x := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (max ρ ρ')) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    rw [hρ y (lt_of_le_of_lt (le_max_left ρ ρ') hy),
      hρ' y (lt_of_le_of_lt (le_max_right ρ ρ') hy)]
    ring
  have hF := conv_fubini h3 k hg hgb hgs hh hhc
  simp only [fund_sol h3 k hχ hχc] at hF
  rw [hF, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  beta_reduce
  ring

/-! ## Outgoing waves: algebra -/

theorem outgoing_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℝ}
    {u₁ u₂ f₁ f₂ : E → ℂ} (h₁ : Outgoing k u₁ f₁) (h₂ : Outgoing k u₂ f₂) :
    Outgoing k (fun x => u₁ x - u₂ x) (fun n => f₁ n - f₂ n) := by
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨R₂, hR₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨max R₁ R₂, fun x hx => ?_⟩
  have a1 := hR₁ x (le_trans (le_max_left R₁ R₂) hx)
  have a2 := hR₂ x (le_trans (le_max_right R₁ R₂) hx)
  have e : (‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * (u₁ x - u₂ x) -
      (f₁ (‖x‖⁻¹ • x) - f₂ (‖x‖⁻¹ • x)) =
      ((‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * u₁ x - f₁ (‖x‖⁻¹ • x)) -
        ((‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * u₂ x - f₂ (‖x‖⁻¹ • x)) := by ring
  beta_reduce
  rw [e]
  calc ‖((‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * u₁ x - f₁ (‖x‖⁻¹ • x)) -
        ((‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * u₂ x - f₂ (‖x‖⁻¹ • x))‖
      ≤ ‖(‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * u₁ x - f₁ (‖x‖⁻¹ • x)‖ +
        ‖(‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * u₂ x - f₂ (‖x‖⁻¹ • x)‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add a1 a2
    _ = ε := add_halves ε

theorem outgoing_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℝ}
    {u f : E → ℂ} (h : Outgoing k u f) (κ : ℂ) :
    Outgoing k (fun x => κ * u x) (fun n => κ * f n) := by
  intro ε hε
  have hκ : 0 < ‖κ‖ + 1 := by linarith [norm_nonneg κ]
  obtain ⟨R, hR⟩ := h (ε / (‖κ‖ + 1)) (div_pos hε hκ)
  refine ⟨R, fun x hx => ?_⟩
  have a1 := hR x hx
  have e : (‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * (κ * u x) - κ * f (‖x‖⁻¹ • x) =
      κ * ((‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * u x - f (‖x‖⁻¹ • x)) := by ring
  beta_reduce
  rw [e, norm_mul]
  calc ‖κ‖ * ‖(‖x‖ : ℂ) * cexp (-(I * k * ‖x‖)) * u x - f (‖x‖⁻¹ • x)‖
      ≤ ‖κ‖ * (ε / (‖κ‖ + 1)) := mul_le_mul_of_nonneg_left a1 (norm_nonneg κ)
    _ ≤ (‖κ‖ + 1) * (ε / (‖κ‖ + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos hε hκ).le
    _ = ε := mul_div_cancel₀ ε hκ.ne'

/-- The far-field amplitude of an outgoing wave is determined on unit vectors. -/
theorem outgoing_amp_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℝ}
    {u f f' : E → ℂ} (h : Outgoing k u f) (h' : Outgoing k u f') {n : E} (hn : ‖n‖ = 1) :
    f n = f' n := by
  by_contra hne
  have hpos : 0 < ‖f n - f' n‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨R₁, hR₁⟩ := h (‖f n - f' n‖ / 4) (by linarith)
  obtain ⟨R₂, hR₂⟩ := h' (‖f n - f' n‖ / 4) (by linarith)
  have hr : 0 < max (max R₁ R₂) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hnorm : ‖max (max R₁ R₂) 1 • n‖ = max (max R₁ R₂) 1 := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le]
  have hdir : ‖max (max R₁ R₂) 1 • n‖⁻¹ • (max (max R₁ R₂) 1 • n) = n := by
    rw [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have a1 := hR₁ (max (max R₁ R₂) 1 • n)
    (by rw [hnorm]; exact le_trans (le_max_left R₁ R₂) (le_max_left _ _))
  have a2 := hR₂ (max (max R₁ R₂) 1 • n)
    (by rw [hnorm]; exact le_trans (le_max_right R₁ R₂) (le_max_left _ _))
  rw [hdir] at a1 a2
  have h3 : ‖f n - f' n‖ ≤ ‖f n - f' n‖ / 4 + ‖f n - f' n‖ / 4 := by
    calc ‖f n - f' n‖ = ‖((‖max (max R₁ R₂) 1 • n‖ : ℂ) *
          cexp (-(I * k * ‖max (max R₁ R₂) 1 • n‖)) * u (max (max R₁ R₂) 1 • n) - f' n) -
          ((‖max (max R₁ R₂) 1 • n‖ : ℂ) *
          cexp (-(I * k * ‖max (max R₁ R₂) 1 • n‖)) * u (max (max R₁ R₂) 1 • n) - f n)‖ := by
          congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ ‖f n - f' n‖ / 4 + ‖f n - f' n‖ / 4 := add_le_add a2 a1
  linarith

/-! ## Uniqueness of outgoing solutions -/

theorem norm_exp_ikr (k r : ℝ) : ‖cexp (I * k * r)‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem norm_exp_neg_ikr (k r : ℝ) : ‖cexp (-(I * k * r))‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem norm_sph {E : Type*} [NormedAddCommGroup E] (k : ℝ) (y : E) : ‖sph k y‖ = 1 / ‖y‖ := by
  unfold sph
  rw [norm_div, norm_exp_ikr, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg y)]

theorem sph_measurable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (k : ℝ) : Measurable (sph (E := E) k) := by
  unfold sph
  have h1 : Continuous fun y : E => cexp (I * k * ‖y‖) := by fun_prop
  exact h1.measurable.div (Complex.measurable_ofReal.comp measurable_norm)

/-- The radial factor of a shifted profile. -/
theorem prof_shift (k : ℝ) (η : ℝ → ℂ) (R r : ℝ) :
    prof k (fun s => η (s - R + 1)) r = prof k η (r - R + 1) := by
  have e0 : (fun s : ℝ => η (s - R + 1)) = fun s : ℝ => η (s + (1 - R)) := by
    funext s; congr 1; ring
  have e1 : deriv (fun s : ℝ => η (s + (1 - R))) = fun s : ℝ => deriv η (s + (1 - R)) := by
    funext s; exact deriv_comp_add_const η (1 - R) s
  have e2 : deriv (fun s : ℝ => deriv η (s + (1 - R))) r = deriv (deriv η) (r + (1 - R)) :=
    deriv_comp_add_const (deriv η) (1 - R) r
  have e3 : r - R + 1 = r + (1 - R) := by ring
  unfold prof
  rw [e0, e1, e2, e3]

/-- The radial factor of the cutoff is bounded. -/
theorem prof_bounded (k : ℝ) {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (h1 : ∀ r, r ≤ 1 → η r = 1)
    (h2 : ∀ r, 2 ≤ r → η r = 0) : ∃ C : ℝ, ∀ s, ‖prof k η s‖ ≤ C := by
  have hc : Continuous (prof k η) := (prof_contDiff k hη).continuous
  have hs : HasCompactSupport (prof k η) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2)) ?_
    intro s hs
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · exact prof_zero_left k h1 hs
    · exact prof_zero_right k h2 hs
  exact hc.bounded_above_of_compact_support hs

/-- The integral of `f(|y|)/|y|²` over space, for `f` supported in a stretch of length one. -/
theorem radial_shell_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {f : ℝ → ℝ} {C a : ℝ} (ha : 0 < a) (hfb : ∀ r, |f r| ≤ C)
    (hf1 : ∀ r, r < a → f r = 0) (hf2 : ∀ r, a + 1 < r → f r = 0) :
    ∫ y : E, f ‖y‖ / ‖y‖ ^ 2 ≤ 4 * Real.pi * C := by
  have hrad := integral_radial (E := E) h3 (fun r => ((f r / r ^ 2 : ℝ) : ℂ))
  have e1 : ∫ y : E, ((f ‖y‖ / ‖y‖ ^ 2 : ℝ) : ℂ) = ((∫ y : E, f ‖y‖ / ‖y‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  have e2 : ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) ^ 2 * ((f r / r ^ 2 : ℝ) : ℂ) =
      ((∫ r in Set.Icc a (a + 1), f r : ℝ) : ℂ) := by
    have e3 : ∫ r in Set.Ioi (0 : ℝ), (r : ℂ) ^ 2 * ((f r / r ^ 2 : ℝ) : ℂ) =
        ∫ r in Set.Ioi (0 : ℝ), ((f r : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hr)
      push_cast
      field_simp
    have e7 : ∫ r in Set.Ioi (0 : ℝ), ((f r : ℝ) : ℂ) = ((∫ r in Set.Ioi (0 : ℝ), f r : ℝ) : ℂ) :=
      integral_ofReal
    rw [e3, e7]
    congr 1
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
      (fun r (hr : r ∈ Set.Icc a (a + 1)) => lt_of_lt_of_le ha hr.1) fun r hr => ?_
    have hr2 := hr.2
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr2
    rcases hr2 with h | h
    · exact hf1 r h
    · exact hf2 r h
  rw [e1, e2] at hrad
  have e4 : ∫ y : E, f ‖y‖ / ‖y‖ ^ 2 = 4 * Real.pi * ∫ r in Set.Icc a (a + 1), f r := by
    exact_mod_cast hrad
  have e5 : ‖∫ r in Set.Icc a (a + 1), f r‖ ≤ C * (volume.real (Set.Icc a (a + 1))) :=
    norm_setIntegral_le_of_norm_le_const (by simp) fun r _ => by
      rw [Real.norm_eq_abs]; exact hfb r
  have e6 : volume.real (Set.Icc a (a + 1)) = 1 := by
    simp [Measure.real]
  rw [e6, mul_one, Real.norm_eq_abs] at e5
  rw [e4]
  have hpi : 0 ≤ 4 * Real.pi := by positivity
  exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) e5) hpi

/-- With the weak equation, the far shell integral equals the near shell integral. -/
theorem shell_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {k : ℝ} {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (h1 : ∀ r, r ≤ 1 → η r = 1)
    (h2 : ∀ r, 2 ≤ r → η r = 0) {w : E → ℂ} (hw : Continuous w)
    (hweak : ∀ χ : E → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ z, w z * (Δ χ z + (k : ℂ) ^ 2 * χ z) = 0)
    (x : E) {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    shellInt k (fun y => w (x + y)) (fun r => η (r - R + 1)) =
      shellInt k (fun y => w (x + y)) (fun r => η (r / ε)) := by
  have hθ : ContDiff ℝ ∞ fun r : ℝ => η (r - R + 1) :=
    hη.comp ((contDiff_id.sub contDiff_const).add contDiff_const)
  have hηε : ContDiff ℝ ∞ fun r : ℝ => η (r / ε) := hη.comp (contDiff_id.div_const ε)
  have hθ1 : ∀ r, r ≤ R → η (r - R + 1) = 1 := fun r hr => h1 _ (by linarith)
  have hθ2 : ∀ r, R + 1 ≤ r → η (r - R + 1) = 0 := fun r hr => h2 _ (by linarith)
  have hε1 : ∀ r, r ≤ ε → η (r / ε) = 1 := fun r hr => h1 _ ((div_le_one hε).2 hr)
  have hε3 : ∀ r, 2 * ε ≤ r → η (r / ε) = 0 := fun r hr => h2 _ ((le_div_iff₀ hε).2 hr)
  have hεR : ε ≤ R := by linarith
  have hR2 : 2 * ε ≤ R + 1 := by linarith
  obtain ⟨Y, hY1, hY2, -, hY4⟩ := radial_pair (E := E) h3 k hη h1 h2 (R := R) (ε := ε) hε
    hεR hR2
  obtain ⟨ρ, hρ⟩ := support_bound hY2
  have hχ1 : ContDiff ℝ ∞ fun z : E => Y (-x + z) := hY1.comp (contDiff_const.add contDiff_id)
  have hχ2 : HasCompactSupport fun z : E => Y (-x + z) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (ρ + ‖x‖)) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have h4 := norm_sub_norm_le z x
    have e4 : -x + z = z - x := by abel
    rw [e4]
    exact hρ _ (by linarith)
  have h0 := hweak _ hχ1 hχ2
  have e1 : ∀ z : E, Δ (fun z : E => Y (-x + z)) z + (k : ℂ) ^ 2 * Y (-x + z) =
      sph k (-x + z) * (prof k (fun r => η (r - R + 1)) ‖-x + z‖ -
        prof k (fun r => η (r / ε)) ‖-x + z‖) := fun z => by
    rw [lap_translate (-x) z, hY4]
  simp only [e1] at h0
  have e2 := integral_add_left_eq_self (μ := (volume : Measure E))
    (fun z : E => w z * (sph k (-x + z) * (prof k (fun r => η (r - R + 1)) ‖-x + z‖ -
      prof k (fun r => η (r / ε)) ‖-x + z‖))) x
  simp only [neg_add_cancel_left] at e2
  rw [h0] at e2
  have hW : Continuous fun y : E => w (x + y) := hw.comp (continuous_const.add continuous_id)
  have J1 := shell_integrable (E := E) h3 k hθ (lt_of_lt_of_le one_pos hR) hθ1 hθ2 hW
  have J2 := shell_integrable (E := E) h3 k hηε hε hε1 hε3 hW
  have e3 : shellInt k (fun y => w (x + y)) (fun r => η (r - R + 1)) -
      shellInt k (fun y => w (x + y)) (fun r => η (r / ε)) = 0 := by
    unfold shellInt
    rw [← integral_sub J1 J2, ← e2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    ring
  exact sub_eq_zero.1 e3

/-- With the weak equation, every far shell integral equals `4π w(x)`. -/
theorem shell_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {k : ℝ} {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (h1 : ∀ r, r ≤ 1 → η r = 1)
    (h2 : ∀ r, 2 ≤ r → η r = 0) {w : E → ℂ} (hw : Continuous w)
    (hweak : ∀ χ : E → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ z, w z * (Δ χ z + (k : ℂ) ^ 2 * χ z) = 0)
    (x : E) {R : ℝ} (hR : 1 ≤ R) :
    shellInt k (fun y => w (x + y)) (fun r => η (r - R + 1)) = 4 * Real.pi * w x := by
  have hlim := near_limit h3 k hη h1 h2 hw x
  refine eq_of_forall_dist_le fun δ hδ => ?_
  obtain ⟨ε, hε1, hε2⟩ := ((Metric.tendsto_nhds.1 hlim δ hδ).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  rw [shell_eq h3 hη h1 h2 hw hweak x hR hε2.1 hε2.2.le]
  exact hε1.le

theorem hasDerivAt_cexp_real (c : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => cexp (c * r)) (c * cexp (c * t)) t := by
  have h : HasDerivAt (fun z : ℂ => cexp (c * z)) (cexp (c * t) * (c * 1)) (t : ℂ) :=
    ((hasDerivAt_id (t : ℂ)).const_mul c).cexp
  exact h.comp_ofReal.congr_deriv (by ring)

/-- **The far shell integral is small.** If `W` is an outgoing wave, its pairing with the far
radial profile is at most a fixed multiple of the error allowed in the outgoing condition. -/
theorem far_shell {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    (k : ℝ) {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (h1 : ∀ r, r ≤ 1 → η r = 1)
    (h2 : ∀ r, 2 ≤ r → η r = 0) {C : ℝ} (hC : ∀ s, ‖prof k η s‖ ≤ C) {W a' : E → ℂ}
    (hW : Continuous W) {ε' R₁ : ℝ} (hε' : 0 ≤ ε')
    (hR₁ : ∀ y : E, R₁ ≤ ‖y‖ →
      ‖(‖y‖ : ℂ) * cexp (-(I * k * ‖y‖)) * W y - a' (‖y‖⁻¹ • y)‖ ≤ ε')
    {R : ℝ} (hR : 1 ≤ R) (hRR : R₁ ≤ R) :
    ‖shellInt k W (fun r => η (r - R + 1))‖ ≤ 2 * ε' * (4 * Real.pi * C) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hθ : ContDiff ℝ ∞ fun r : ℝ => η (r - R + 1) :=
    hη.comp ((contDiff_id.sub contDiff_const).add contDiff_const)
  have hθ1 : ∀ r, r ≤ R → η (r - R + 1) = 1 := fun r hr => h1 _ (by linarith)
  have hθ2 : ∀ r, R + 1 ≤ r → η (r - R + 1) = 0 := fun r hr => h2 _ (by linarith)
  obtain ⟨hSc, hSs⟩ := prof_radial (E := E) h3 k hθ hR0 hθ1 hθ2
  have hdθ : ContDiff ℝ ∞ (deriv fun r : ℝ => η (r - R + 1)) := (contDiff_infty_iff_deriv.1 hθ).2
  have hexp : ContDiff ℝ ∞ fun r : ℝ => cexp (2 * I * k * r) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hP : ContDiff ℝ 1
      (fun r : ℝ => cexp (2 * I * k * r) * deriv (fun s : ℝ => η (s - R + 1)) r) :=
    (hexp.mul hdθ).of_le (by exact_mod_cast le_top)
  have hP1 : ∀ r, r ≤ R / 2 →
      cexp (2 * I * k * r) * deriv (fun s : ℝ => η (s - R + 1)) r = 0 := fun r hr => by
    rw [deriv_zero_left hθ1 (lt_of_le_of_lt hr (half_lt_self hR0)), mul_zero]
  have hP2 : ∀ r, R + 2 ≤ r →
      cexp (2 * I * k * r) * deriv (fun s : ℝ => η (s - R + 1)) r = 0 := fun r hr => by
    rw [deriv_zero_right hθ2 (by linarith), mul_zero]
  have q1 : ∀ r : ℝ, deriv (fun r : ℝ => cexp (2 * I * k * r) *
      deriv (fun s : ℝ => η (s - R + 1)) r) r =
      cexp (2 * I * k * r) * prof k (fun s : ℝ => η (s - R + 1)) r := by
    intro r
    have d1 := hasDerivAt_cexp_real (2 * I * k) r
    have d2 := ((contDiff_infty_iff_deriv.1 hdθ).1 r).hasDerivAt
    have d3 : HasDerivAt (fun r : ℝ => cexp (2 * I * k * r) *
        deriv (fun s : ℝ => η (s - R + 1)) r)
        (2 * I * k * cexp (2 * I * k * r) * deriv (fun s : ℝ => η (s - R + 1)) r +
          cexp (2 * I * k * r) * deriv (deriv fun s : ℝ => η (s - R + 1)) r) r := d1.mul d2
    rw [d3.deriv]
    unfold prof
    ring
  have q2 : ∀ y : E, deriv (fun r : ℝ => cexp (2 * I * k * r) *
      deriv (fun s : ℝ => η (s - R + 1)) r) ‖y‖ / (‖y‖ : ℂ) ^ 2 =
      sph k y * (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y) := by
    intro y
    have he : cexp (2 * I * k * ‖y‖) = cexp (I * k * ‖y‖) * cexp (I * k * ‖y‖) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [q1]
    unfold sph
    rw [he]
    ring
  have q3 : ∀ y : E, W y * (sph k y * prof k (fun s : ℝ => η (s - R + 1)) ‖y‖) =
      ((‖y‖ : ℂ) * cexp (-(I * k * ‖y‖)) * W y) *
        (sph k y * (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y)) := by
    intro y
    by_cases hy : (‖y‖ : ℂ) = 0
    · unfold sph
      rw [hy]
      simp
    · have he := Complex.exp_ne_zero (I * k * ‖y‖)
      unfold sph
      rw [Complex.exp_neg]
      field_simp
  -- the comparison function on rays
  have hBm : Measurable fun y : E => (R : ℂ) * cexp (-(I * k * R)) * W ((R / ‖y‖) • y) :=
    measurable_const.mul
      (hW.measurable.comp ((measurable_const.div measurable_norm).smul measurable_id))
  obtain ⟨CR, hCR⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hW.continuousOn
  have hray : ∀ y : E, ‖(R / ‖y‖) • y‖ ≤ R := by
    intro y
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR0.le (norm_nonneg y))]
    by_cases hn : ‖y‖ = 0
    · rw [hn, mul_zero]; exact hR0.le
    · rw [div_mul_cancel₀ _ hn]
  have hBb : ∀ y : E, ‖(R : ℂ) * cexp (-(I * k * R)) * W ((R / ‖y‖) • y)‖ ≤ R * CR := by
    intro y
    rw [norm_mul, norm_mul, norm_exp_neg_ikr, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hR0.le]
    exact mul_le_mul_of_nonneg_left
      (hCR _ (by rw [Metric.mem_closedBall, dist_zero_right]; exact hray y)) hR0.le
  have hB0 : ∀ (t : ℝ) (y : E), 0 < t →
      (R : ℂ) * cexp (-(I * k * R)) * W ((R / ‖t • y‖) • (t • y)) =
        (R : ℂ) * cexp (-(I * k * R)) * W ((R / ‖y‖) • y) := by
    intro t y ht
    have e5 : (R / ‖t • y‖) • (t • y) = (R / ‖y‖) • y := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, smul_smul]
      congr 1
      rw [mul_comm t ‖y‖, ← div_div, div_mul_cancel₀ _ ht.ne']
    rw [e5]
  have hdil := dilation_zero (E := E) h3 hBm hBb hB0 hP (half_pos hR0) hP1 hP2
  simp only [q2] at hdil
  -- integrability
  have hQm : AEStronglyMeasurable (fun y : E => sph k y *
      (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y)) volume :=
    ((sph_measurable k).mul hSc.measurable).aestronglyMeasurable
  have hQle : ∀ y : E, ‖sph k y * (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y)‖ ≤
      ‖prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y‖ := by
    intro y
    rcases lt_or_ge ‖y‖ R with hy | hy
    · rw [prof_zero_left k hθ1 hy, zero_mul, mul_zero]
    · rw [norm_mul (sph k y), norm_sph]
      have h4 : 1 / ‖y‖ ≤ 1 := by
        rw [div_le_one (lt_of_lt_of_le hR0 hy)]; linarith
      calc 1 / ‖y‖ * ‖prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y‖
          ≤ 1 * ‖prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y‖ :=
            mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
        _ = ‖prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y‖ := one_mul _
  have hQi : Integrable (fun y : E => sph k y *
      (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y)) :=
    (hSc.integrable_of_hasCompactSupport hSs).mono hQm (Filter.Eventually.of_forall hQle)
  have hBQ : Integrable (fun y : E => (R : ℂ) * cexp (-(I * k * R)) * W ((R / ‖y‖) • y) *
      (sph k y * (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y))) :=
    hQi.bdd_mul hBm.aestronglyMeasurable (Filter.Eventually.of_forall hBb)
  have J1 := shell_integrable (E := E) h3 k hθ hR0 hθ1 hθ2 hW
  have hDQ : Integrable (fun y : E => ((‖y‖ : ℂ) * cexp (-(I * k * ‖y‖)) * W y) *
      (sph k y * (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y))) :=
    J1.congr (Filter.Eventually.of_forall q3)
  have emain : shellInt k W (fun r => η (r - R + 1)) =
      ∫ y : E, ((‖y‖ : ℂ) * cexp (-(I * k * ‖y‖)) * W y -
        (R : ℂ) * cexp (-(I * k * R)) * W ((R / ‖y‖) • y)) *
          (sph k y * (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y)) := by
    have e6 : (∫ y : E, ((‖y‖ : ℂ) * cexp (-(I * k * ‖y‖)) * W y -
        (R : ℂ) * cexp (-(I * k * R)) * W ((R / ‖y‖) • y)) *
          (sph k y * (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y))) =
        (∫ y : E, ((‖y‖ : ℂ) * cexp (-(I * k * ‖y‖)) * W y) *
          (sph k y * (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y))) -
        ∫ y : E, (R : ℂ) * cexp (-(I * k * R)) * W ((R / ‖y‖) • y) *
          (sph k y * (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y)) := by
      rw [← integral_sub hDQ hBQ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      beta_reduce
      ring
    rw [e6, hdil, sub_zero]
    unfold shellInt
    exact integral_congr_ae (Filter.Eventually.of_forall q3)
  -- the estimate
  have hpt : ∀ y : E, ‖((‖y‖ : ℂ) * cexp (-(I * k * ‖y‖)) * W y -
      (R : ℂ) * cexp (-(I * k * R)) * W ((R / ‖y‖) • y)) *
        (sph k y * (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y))‖ ≤
      2 * ε' * ‖sph k y * (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y)‖ := by
    intro y
    by_cases hp : prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ = 0
    · rw [hp, zero_mul, mul_zero, mul_zero, norm_zero, mul_zero]
    · have hy1 : R ≤ ‖y‖ := by
        by_contra hcon
        exact hp (prof_zero_left k hθ1 (not_le.1 hcon))
      have hyn : ‖y‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le hR0 hy1)
      have hn0 : ‖(R / ‖y‖) • y‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR0.le (norm_nonneg y)),
          div_mul_cancel₀ _ hyn]
      have hd0 : ‖(R / ‖y‖) • y‖⁻¹ • ((R / ‖y‖) • y) = ‖y‖⁻¹ • y := by
        rw [hn0, smul_smul]
        congr 1
        field_simp
      have b1 := hR₁ y (le_trans hRR hy1)
      have b2 := hR₁ ((R / ‖y‖) • y) (by rw [hn0]; exact hRR)
      rw [hd0, hn0] at b2
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖(‖y‖ : ℂ) * cexp (-(I * k * ‖y‖)) * W y -
            (R : ℂ) * cexp (-(I * k * R)) * W ((R / ‖y‖) • y)‖
          = ‖((‖y‖ : ℂ) * cexp (-(I * k * ‖y‖)) * W y - a' (‖y‖⁻¹ • y)) -
            ((R : ℂ) * cexp (-(I * k * R)) * W ((R / ‖y‖) • y) - a' (‖y‖⁻¹ • y))‖ := by
            congr 1; ring
        _ ≤ ε' + ε' := le_trans (norm_sub_le _ _) (add_le_add b1 b2)
        _ = 2 * ε' := by ring
  have hnormQ : ∀ y : E, ‖sph k y * (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y)‖ =
      ‖prof k (fun s : ℝ => η (s - R + 1)) ‖y‖‖ / ‖y‖ ^ 2 := by
    intro y
    rw [norm_mul, norm_mul, norm_sph]
    ring
  have hshell := radial_shell_bound (E := E) h3
    (f := fun r => ‖prof k (fun s : ℝ => η (s - R + 1)) r‖) (C := C) hR0
    (fun r => by
      beta_reduce
      rw [abs_norm, prof_shift]
      exact hC _)
    (fun r hr => by
      beta_reduce
      rw [prof_zero_left k hθ1 hr, norm_zero])
    (fun r hr => by
      beta_reduce
      rw [prof_zero_right k hθ2 hr, norm_zero])
  rw [emain]
  calc ‖∫ y : E, ((‖y‖ : ℂ) * cexp (-(I * k * ‖y‖)) * W y -
        (R : ℂ) * cexp (-(I * k * R)) * W ((R / ‖y‖) • y)) *
          (sph k y * (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y))‖
      ≤ ∫ y : E, 2 * ε' * ‖sph k y * (prof k (fun s : ℝ => η (s - R + 1)) ‖y‖ * sph k y)‖ :=
        norm_integral_le_of_norm_le (hQi.norm.const_mul (2 * ε'))
          (Filter.Eventually.of_forall hpt)
    _ = 2 * ε' * ∫ y : E, ‖prof k (fun s : ℝ => η (s - R + 1)) ‖y‖‖ / ‖y‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        beta_reduce
        rw [hnormQ]
    _ ≤ 2 * ε' * (4 * Real.pi * C) :=
        mul_le_mul_of_nonneg_left hshell (by linarith)

/-- **Uniqueness of outgoing solutions.** A continuous weak solution of `Δw + k²w = 0` on the
whole space that is, far away, an outgoing spherical wave in every direction vanishes
identically. -/
theorem outgoing_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {k : ℝ} {w a : E → ℂ} (hw : Continuous w)
    (hweak : ∀ χ : E → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ z, w z * (Δ χ z + (k : ℂ) ^ 2 * χ z) = 0)
    (hout : Outgoing k w a) (x : E) : w x = 0 := by
  obtain ⟨η, hη, h1, h2, -⟩ := exists_cutoff
  obtain ⟨C, hC⟩ := prof_bounded k hη h1 h2
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hW : Continuous fun y : E => w (x + y) := hw.comp (continuous_const.add continuous_id)
  have hWout := outgoing_translate hw hout x
  by_contra hne
  have hpos : 0 < ‖w x‖ := norm_pos_iff.2 hne
  have ht : 0 < ‖w x‖ / (4 * (C + 1)) := div_pos hpos (by linarith)
  obtain ⟨R₁, hR₁⟩ := hWout (‖w x‖ / (4 * (C + 1))) ht
  have hfar := far_shell h3 k hη h1 h2 hC (W := fun y : E => w (x + y))
    (a' := fun n => a n * cexp (I * k * (inner ℝ x n : ℝ))) hW ht.le hR₁ (R := max R₁ 1)
    (le_max_right R₁ 1) (le_max_left R₁ 1)
  rw [shell_const h3 hη h1 h2 hw hweak x (le_max_right R₁ 1), norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hfar
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4] at hfar
  have hn : ‖w x‖ = 4 * (C + 1) * (‖w x‖ / (4 * (C + 1))) := by
    field_simp
  have hpt := mul_pos (mul_pos Real.pi_pos ht) (show (0 : ℝ) < C + 2 by linarith)
  nlinarith

/-! ## Scattering states and the Lippmann-Schwinger equation -/

/-- **Scattering state.** A continuous weak solution of `-c Δψ + V ψ = e ψ` that is the plane
wave `e^{i kin·x}` plus a wave that is, far away, the outgoing spherical wave
`f(n) e^{ik|x|}/|x|` in every direction `n`. The function `f` is the scattering amplitude. -/
def IsScatt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (c : ℝ) (V : E → ℝ) (e : ℝ) (kin : E) (ψ : E → ℂ)
    (f : E → ℂ) : Prop :=
  Continuous ψ ∧ IsSol c V e ψ ∧ Outgoing (kOf c e) (fun x => ψ x - planeWave kin x) f

/-- **The Lippmann-Schwinger equation** `ψ = φ + G₀ V ψ` with the incoming plane wave `φ` and
the outgoing Green function `G₀(x, y) = -e^{ik|x - y|} / (4π c |x - y|)`. -/
def IsLS {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (c : ℝ) (V : E → ℝ) (e : ℝ) (kin : E) (ψ : E → ℂ) :
    Prop :=
  ∀ x, ψ x = planeWave kin x +
    -(1 / (4 * Real.pi * c) : ℂ) * ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y)

/-- The amplitude `-(1/4πc) ∫ e^{-ik n·y} V(y) ψ(y) dy`. -/
noncomputable def amp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (c : ℝ) (V : E → ℝ) (e : ℝ)
    (ψ : E → ℂ) (n : E) : ℂ :=
  -(1 / (4 * Real.pi * c) : ℂ) *
    ∫ y, cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) * ((V y : ℂ) * ψ y)

/-- **The first Born amplitude**: the amplitude with the state replaced by the incoming plane
wave, `-(1/4πc) ∫ e^{-i (k n - kin)·y} V(y) dy`. -/
noncomputable def born {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (c : ℝ) (V : E → ℝ) (e : ℝ)
    (kin n : E) : ℂ :=
  -(1 / (4 * Real.pi * c) : ℂ) *
    ∫ y, cexp (-(I * (inner ℝ (kOf c e • n - kin) y : ℝ))) * (V y : ℂ)

theorem kOf_sq {c e : ℝ} (hc : 0 < c) (he : 0 < e) : (c : ℂ) * ((kOf c e : ℝ) : ℂ) ^ 2 = e := by
  have h : kOf c e ^ 2 = e / c := Real.sq_sqrt (div_pos he hc).le
  have h2 : c * kOf c e ^ 2 = e := by rw [h]; field_simp
  exact_mod_cast h2

theorem norm_planeWave {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (kin x : E) :
    ‖planeWave kin x‖ = 1 := by
  unfold planeWave
  rw [Complex.norm_exp]
  simp

/-- The weak equation, split into the free operator and the potential term. -/
theorem weak_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {c e : ℝ} (hc : 0 < c)
    (he : 0 < e) {V : E → ℝ} (hV : Measurable V) {M : ℝ} (hM : ∀ x, |V x| ≤ M) {ψ : E → ℂ}
    (hψ : Continuous ψ) {χ : E → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ x, ψ x * (-(c : ℂ) * Δ χ x + ((V x - e : ℝ) : ℂ) * χ x) =
      -(c : ℂ) * (∫ x, ψ x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x)) +
        ∫ x, (V x : ℂ) * (ψ x * χ x) := by
  have hk := kOf_sq hc he
  have I1 : Integrable fun x : E => ψ x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x) := by
    have e1 : (fun x : E => ψ x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x)) =
        fun x : E => ψ x * Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * (ψ x * χ x) := by
      funext x; ring
    rw [e1]
    exact ((hψ.mul (lap_continuous hχ)).integrable_of_hasCompactSupport
      (lap_compactSupport hχc).mul_left).add
      (((hψ.mul hχ.continuous).integrable_of_hasCompactSupport hχc.mul_left).const_mul _)
  have I2 : Integrable fun x : E => (V x : ℂ) * (ψ x * χ x) :=
    ((hψ.mul hχ.continuous).integrable_of_hasCompactSupport hχc.mul_left).bdd_mul
      (c := M) (Complex.measurable_ofReal.comp hV).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hM x)
  rw [← integral_const_mul, ← integral_add (I1.const_mul _) I2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  beta_reduce
  push_cast
  linear_combination (ψ x * χ x) * hk

/-- The plane wave solves the free equation weakly. -/
theorem plane_weak {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (kin : E) {χ : E → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ x, planeWave kin x * (Δ χ x + ((‖kin‖ ^ 2 : ℝ) : ℂ) * χ x) = 0 := by
  have hφ := planeWave_contDiff kin
  have hib := lap_ibp hφ hχ hχc
  simp only [lap_planeWave] at hib
  have I1 : Integrable fun x : E => planeWave kin x * Δ χ x :=
    (hφ.continuous.mul (lap_continuous hχ)).integrable_of_hasCompactSupport
      (lap_compactSupport hχc).mul_left
  have I2 : Integrable fun x : E => planeWave kin x * χ x :=
    (hφ.continuous.mul hχ.continuous).integrable_of_hasCompactSupport hχc.mul_left
  have e1 : ∫ x, planeWave kin x * (Δ χ x + ((‖kin‖ ^ 2 : ℝ) : ℂ) * χ x) =
      (∫ x, planeWave kin x * Δ χ x) +
        ((‖kin‖ ^ 2 : ℝ) : ℂ) * ∫ x, planeWave kin x * χ x := by
    rw [← integral_const_mul, ← integral_add I1 (I2.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    beta_reduce; ring
  have e2 : (∫ x, -((‖kin‖ ^ 2 : ℝ) : ℂ) * planeWave kin x * χ x) =
      -((‖kin‖ ^ 2 : ℝ) : ℂ) * ∫ x, planeWave kin x * χ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    beta_reduce; ring
  rw [e1, ← hib, e2]
  ring

/-- The potential times a continuous state: measurable, bounded, of bounded support. -/
theorem source_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → ℝ} {M R₀ : ℝ} (hM : ∀ x, |V x| ≤ M)
    (hVs : ∀ x, R₀ < ‖x‖ → V x = 0) {ψ : E → ℂ} (hψ : Continuous ψ) :
    ∃ Mg : ℝ, ∀ y : E, ‖(V y : ℂ) * ψ y‖ ≤ Mg := by
  obtain ⟨Cψ, hCψ⟩ := (isCompact_closedBall (0 : E) R₀).exists_bound_of_continuousOn
    hψ.continuousOn
  refine ⟨|M| * |Cψ|, fun y => ?_⟩
  rcases le_or_gt ‖y‖ R₀ with hy | hy
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (le_trans (hM y) (le_abs_self M))
      (le_trans (hCψ y (by rw [Metric.mem_closedBall, dist_zero_right]; exact hy))
        (le_abs_self Cψ)) (norm_nonneg _) (abs_nonneg M)
  · rw [hVs y hy, Complex.ofReal_zero, zero_mul, norm_zero]
    exact mul_nonneg (abs_nonneg M) (abs_nonneg Cψ)

/-- The weak equation for `ψ` in terms of the weak equation for `ψ - φ - κ u`. -/
theorem weak_w {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {c e : ℝ} (hc : 0 < c) (he : 0 < e) {V : E → ℝ} (hV : Measurable V) {M R₀ : ℝ}
    (hM : ∀ x, |V x| ≤ M) (hVs : ∀ x, R₀ < ‖x‖ → V x = 0) {kin : E}
    (hkin : ‖kin‖ = kOf c e) {ψ : E → ℂ} (hψ : Continuous ψ) {χ : E → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ x, ψ x * (-(c : ℂ) * Δ χ x + ((V x - e : ℝ) : ℂ) * χ x) =
      -(c : ℂ) * ∫ x, (ψ x - planeWave kin x - -(1 / (4 * Real.pi * c) : ℂ) *
        ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y)) *
          (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  obtain ⟨Mg, hMg⟩ := source_bound hM hVs hψ
  have hgm : Measurable fun y : E => (V y : ℂ) * ψ y :=
    (Complex.measurable_ofReal.comp hV).mul hψ.measurable
  have hgs : ∀ y : E, R₀ < ‖y‖ → (V y : ℂ) * ψ y = 0 := fun y hy => by
    rw [hVs y hy, Complex.ofReal_zero, zero_mul]
  have hu : Continuous fun x : E => ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y) :=
    conv_continuous h3 (kOf c e) hgm hMg hgs
  have hφ := (planeWave_contDiff kin).continuous
  have hL : Continuous fun x : E => Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x :=
    (lap_continuous hχ).add (continuous_const.mul hχ.continuous)
  obtain ⟨ρ, hρ⟩ := support_bound hχc
  obtain ⟨ρ', hρ'⟩ := support_bound (lap_compactSupport hχc)
  have hLc : HasCompactSupport fun x : E => Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (max ρ ρ')) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    rw [hρ y (lt_of_le_of_lt (le_max_left ρ ρ') hy),
      hρ' y (lt_of_le_of_lt (le_max_right ρ ρ') hy)]
    ring
  have I1 : Integrable fun x : E => ψ x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x) :=
    (hψ.mul hL).integrable_of_hasCompactSupport hLc.mul_left
  have I2 : Integrable fun x : E => planeWave kin x *
      (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x) :=
    (hφ.mul hL).integrable_of_hasCompactSupport hLc.mul_left
  have I3 : Integrable fun x : E => (∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y)) *
      (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x) :=
    (hu.mul hL).integrable_of_hasCompactSupport hLc.mul_left
  have e1 := weak_split hc he hV hM hψ hχ hχc
  have e2 : ∫ x, planeWave kin x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x) = 0 := by
    have h5 := plane_weak kin hχ hχc
    rw [hkin] at h5
    push_cast at h5
    exact h5
  have e3 := conv_weak h3 (kOf c e) hgm hMg hgs hχ hχc
  have s1 : ∫ x, (ψ x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x) -
      planeWave kin x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x)) =
      (∫ x, ψ x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x)) -
        ∫ x, planeWave kin x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x) := integral_sub I1 I2
  have s2 : ∫ x, ((ψ x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x) -
      planeWave kin x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x)) -
      -(1 / (4 * Real.pi * c) : ℂ) * ((∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y)) *
        (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x))) =
      (∫ x, (ψ x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x) -
        planeWave kin x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x))) -
      ∫ x, -(1 / (4 * Real.pi * c) : ℂ) * ((∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y)) *
        (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x)) :=
    integral_sub (I1.sub I2) (I3.const_mul _)
  have s3 : ∫ x, -(1 / (4 * Real.pi * c) : ℂ) *
      ((∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y)) *
        (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x)) =
      -(1 / (4 * Real.pi * c) : ℂ) * ∫ x, (∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y)) *
        (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x) := integral_const_mul _ _
  have e4 : ∫ x, (ψ x - planeWave kin x - -(1 / (4 * Real.pi * c) : ℂ) *
      ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y)) *
        (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x) =
      (∫ x, ψ x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x)) -
        (∫ x, planeWave kin x * (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x)) -
        -(1 / (4 * Real.pi * c) : ℂ) *
          ∫ x, (∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y)) *
            (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x) := by
    rw [← s3, ← s1, ← s2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    beta_reduce
    ring
  have e5 : (∫ y, (V y : ℂ) * ψ y * χ y) = ∫ x, (V x : ℂ) * (ψ x * χ x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    beta_reduce; ring
  rw [e1, e4, e2, e3, e5]
  field_simp
  ring

/-- **Every scattering state obeys the Lippmann-Schwinger equation**, and its scattering
amplitude is `-(1/4πc) ∫ e^{-ik n·y} V(y) ψ(y) dy`. The outgoing Green function is not
assumed: it is forced by the equation and the outgoing form of the scattered wave. -/
theorem ls_of_scatt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {c e : ℝ} (hc : 0 < c) (he : 0 < e) {V : E → ℝ} (hV : Measurable V) {M R₀ : ℝ}
    (hM : ∀ x, |V x| ≤ M) (hVs : ∀ x, R₀ < ‖x‖ → V x = 0) {kin : E}
    (hkin : ‖kin‖ = kOf c e) {ψ f : E → ℂ} (h : IsScatt c V e kin ψ f) :
    IsLS c V e kin ψ ∧ ∀ n : E, ‖n‖ = 1 → f n = amp c V e ψ n := by
  obtain ⟨hψ, hsol, hout⟩ := h
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  obtain ⟨Mg, hMg⟩ := source_bound hM hVs hψ
  have hgm : Measurable fun y : E => (V y : ℂ) * ψ y :=
    (Complex.measurable_ofReal.comp hV).mul hψ.measurable
  have hgs : ∀ y : E, R₀ < ‖y‖ → (V y : ℂ) * ψ y = 0 := fun y hy => by
    rw [hVs y hy, Complex.ofReal_zero, zero_mul]
  have hu : Continuous fun x : E => ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y) :=
    conv_continuous h3 (kOf c e) hgm hMg hgs
  have hfar := outgoing_const_mul (conv_far h3 (kOf c e) hgm hMg hgs)
    (-(1 / (4 * Real.pi * c) : ℂ))
  have hwout := outgoing_sub hout hfar
  have hwc : Continuous fun x : E => ψ x - planeWave kin x -
      -(1 / (4 * Real.pi * c) : ℂ) * ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y) :=
    (hψ.sub (planeWave_contDiff kin).continuous).sub (continuous_const.mul hu)
  have hweak : ∀ χ : E → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ z, (ψ z - planeWave kin z - -(1 / (4 * Real.pi * c) : ℂ) *
        ∫ y, sph (kOf c e) (z - y) * ((V y : ℂ) * ψ y)) *
          (Δ χ z + ((kOf c e : ℝ) : ℂ) ^ 2 * χ z) = 0 := by
    intro χ hχ hχc
    have e1 := weak_w h3 hc he hV hM hVs hkin hψ hχ hχc
    rw [hsol χ hχ hχc] at e1
    exact (mul_eq_zero.1 e1.symm).resolve_left (neg_ne_zero.2 hc')
  have hzero := outgoing_unique h3 hwc hweak hwout
  have hLS : IsLS c V e kin ψ := fun x => by
    have h4 := hzero x
    beta_reduce at h4
    linear_combination h4
  refine ⟨hLS, fun n hn => ?_⟩
  have hout2 : Outgoing (kOf c e) (fun x => ψ x - planeWave kin x)
      (fun n => -(1 / (4 * Real.pi * c) : ℂ) *
        ∫ y, cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) * ((V y : ℂ) * ψ y)) := by
    have e6 : (fun x : E => ψ x - planeWave kin x) = fun x : E =>
        -(1 / (4 * Real.pi * c) : ℂ) * ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y) := by
      funext x
      rw [hLS x]; ring
    rw [e6]
    exact hfar
  exact outgoing_amp_unique hout hout2 hn

/-- **Every continuous solution of the Lippmann-Schwinger equation is a scattering state**,
with the scattering amplitude `amp`. -/
theorem scatt_of_ls {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {c e : ℝ} (hc : 0 < c) (he : 0 < e) {V : E → ℝ} (hV : Measurable V) {M R₀ : ℝ}
    (hM : ∀ x, |V x| ≤ M) (hVs : ∀ x, R₀ < ‖x‖ → V x = 0) {kin : E}
    (hkin : ‖kin‖ = kOf c e) {ψ : E → ℂ} (hψ : Continuous ψ) (h : IsLS c V e kin ψ) :
    IsScatt c V e kin ψ (amp c V e ψ) := by
  obtain ⟨Mg, hMg⟩ := source_bound hM hVs hψ
  have hgm : Measurable fun y : E => (V y : ℂ) * ψ y :=
    (Complex.measurable_ofReal.comp hV).mul hψ.measurable
  have hgs : ∀ y : E, R₀ < ‖y‖ → (V y : ℂ) * ψ y = 0 := fun y hy => by
    rw [hVs y hy, Complex.ofReal_zero, zero_mul]
  refine ⟨hψ, fun χ hχ hχc => ?_, ?_⟩
  · rw [weak_w h3 hc he hV hM hVs hkin hψ hχ hχc]
    have e1 : (fun x : E => (ψ x - planeWave kin x - -(1 / (4 * Real.pi * c) : ℂ) *
        ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y)) *
          (Δ χ x + ((kOf c e : ℝ) : ℂ) ^ 2 * χ x)) = 0 := by
      funext x
      rw [h x, Pi.zero_apply]
      ring
    rw [e1, integral_zero', mul_zero]
  · have hfar := outgoing_const_mul (conv_far h3 (kOf c e) hgm hMg hgs)
      (-(1 / (4 * Real.pi * c) : ℂ))
    have e6 : (fun x : E => ψ x - planeWave kin x) = fun x : E =>
        -(1 / (4 * Real.pi * c) : ℂ) * ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y) := by
      funext x
      rw [h x]; ring
    rw [e6]
    exact hfar

open FourierTransform

/-! ## The first Born approximation -/

/-- The Born amplitude is the amplitude with the state replaced by the incoming plane wave. -/
theorem born_eq_amp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (c : ℝ) (V : E → ℝ) (e : ℝ)
    (kin n : E) : born c V e kin n = amp c V e (planeWave kin) n := by
  unfold born amp planeWave
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  beta_reduce
  have e1 : cexp (-(I * ((inner ℝ (kOf c e • n - kin) y : ℝ) : ℂ))) =
      cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) * cexp (I * (inner ℝ kin y : ℝ)) := by
    rw [← Complex.exp_add, inner_sub_left, real_inner_smul_left]
    congr 1
    push_cast
    ring
  rw [e1]
  ring

/-- **The Born amplitude is the Fourier transform of the potential** at the momentum transfer
`k n - kin`, times `-1/(4πc)`. (`𝓕` is Mathlib's transform `∫ e^{-2πi v·w} V(v) dv`, hence the
factor `1/2π` in the argument.) -/
theorem born_fourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (c : ℝ) (V : E → ℝ) (e : ℝ)
    (kin n : E) :
    born c V e kin n = -(1 / (4 * Real.pi * c) : ℂ) *
      𝓕 (fun y : E => (V y : ℂ)) ((2 * Real.pi)⁻¹ • (kOf c e • n - kin)) := by
  rw [Real.fourier_eq']
  unfold born
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [smul_eq_mul, real_inner_smul_right, real_inner_comm]
  congr 2
  push_cast
  field_simp

/-- **The error of the Born amplitude.** If the state is within `ε` of the incoming wave at
every point, the amplitude is within `ε ∫|V| / (4πc)` of the Born amplitude. -/
theorem born_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {c : ℝ} (hc : 0 < c)
    {V : E → ℝ} (hV : Measurable V) {M R₀ : ℝ} (hM : ∀ x, |V x| ≤ M)
    (hVs : ∀ x, R₀ < ‖x‖ → V x = 0) (e : ℝ) {kin : E} {ψ : E → ℂ} (hψ : Continuous ψ)
    {ε : ℝ} (hε : ∀ y, ‖ψ y - planeWave kin y‖ ≤ ε) (n : E) :
    ‖amp c V e ψ n - born c V e kin n‖ ≤ ε * (∫ y, |V y|) / (4 * Real.pi * c) := by
  have hφ := (planeWave_contDiff kin).continuous
  have hVc : Measurable fun y : E => (V y : ℂ) := Complex.measurable_ofReal.comp hV
  have hVi : Integrable fun y : E => (V y : ℂ) :=
    qf_integrable_g hVc (M := M) (fun y => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hM y)
      (fun y hy => by rw [hVs y hy, Complex.ofReal_zero])
  have hVn : Integrable fun y : E => |V y| := by
    refine hVi.norm.congr (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hEc : Continuous fun y : E => cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) := by fun_prop
  have hEn : ∀ y : E, ‖cexp (-(I * kOf c e * (inner ℝ n y : ℝ)))‖ = 1 := fun y => by
    rw [Complex.norm_exp]; simp
  obtain ⟨Mψ, hMψ⟩ := source_bound hM hVs hψ
  obtain ⟨Mφ, hMφ⟩ := source_bound hM hVs hφ
  have J1 : Integrable fun y : E =>
      cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) * ((V y : ℂ) * ψ y) :=
    (qf_integrable_g (hVc.mul hψ.measurable) hMψ (fun y hy => by
      rw [hVs y hy, Complex.ofReal_zero, zero_mul])).bdd_mul (c := 1)
      hEc.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun y => (hEn y).le)
  have J2 : Integrable fun y : E =>
      cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) * ((V y : ℂ) * planeWave kin y) :=
    (qf_integrable_g (hVc.mul hφ.measurable) hMφ (fun y hy => by
      rw [hVs y hy, Complex.ofReal_zero, zero_mul])).bdd_mul (c := 1)
      hEc.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun y => (hEn y).le)
  have e1 : amp c V e ψ n - born c V e kin n = -(1 / (4 * Real.pi * c) : ℂ) *
      ∫ y, cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) * ((V y : ℂ) * ψ y) -
        cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) * ((V y : ℂ) * planeWave kin y) := by
    rw [born_eq_amp, integral_sub J1 J2]
    unfold amp
    ring
  have e2 : ‖∫ y, cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) * ((V y : ℂ) * ψ y) -
      cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) * ((V y : ℂ) * planeWave kin y)‖ ≤
      ∫ y, ε * |V y| := by
    refine norm_integral_le_of_norm_le (hVn.const_mul ε) (Filter.Eventually.of_forall fun y => ?_)
    have e3 : cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) * ((V y : ℂ) * ψ y) -
        cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) * ((V y : ℂ) * planeWave kin y) =
        cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) * ((V y : ℂ) * (ψ y - planeWave kin y)) := by
      ring
    rw [e3, norm_mul, norm_mul, hEn, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hε y) (abs_nonneg _)
  have hκ : ‖-(1 / (4 * Real.pi * c) : ℂ)‖ = 1 / (4 * Real.pi * c) := by
    have hpos : 0 < 4 * Real.pi * c := by positivity
    rw [norm_neg, norm_div, norm_one]
    congr 1
    have e4 : ((4 : ℂ) * Real.pi * c) = ((4 * Real.pi * c : ℝ) : ℂ) := by push_cast; ring
    rw [e4, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [e1, norm_mul, hκ]
  calc 1 / (4 * Real.pi * c) *
        ‖∫ y, cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) * ((V y : ℂ) * ψ y) -
          cexp (-(I * kOf c e * (inner ℝ n y : ℝ))) * ((V y : ℂ) * planeWave kin y)‖
      ≤ 1 / (4 * Real.pi * c) * ∫ y, ε * |V y| :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
    _ = ε * (∫ y, |V y|) / (4 * Real.pi * c) := by
        rw [integral_const_mul]
        ring

/-- **Q-0124, the first Born approximation.** Let `ψ` be a scattering state of
`-c Δψ + V ψ = e ψ` in three dimensions for the incoming plane wave `e^{i kin·x}`,
`|kin| = k = sqrt (e/c)`, with scattering amplitude `f`, where `V` is a bounded measurable
potential of bounded reach. Then `ψ` obeys the Lippmann-Schwinger equation with the outgoing
Green function, `f(n) = -(1/4πc) ∫ e^{-ik n·y} V(y) ψ(y) dy`, the first Born amplitude (the
same integral with `ψ` replaced by the incoming wave) is `-1/(4πc)` times the Fourier
transform of the potential at the momentum transfer `k n - kin`, and the exact amplitude is
within `ε ∫|V| / (4πc)` of it whenever the state is within `ε` of the incoming wave. -/
theorem born_approximation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {c e : ℝ} (hc : 0 < c) (he : 0 < e) {V : E → ℝ} (hV : Measurable V) {M R₀ : ℝ}
    (hM : ∀ x, |V x| ≤ M) (hVs : ∀ x, R₀ < ‖x‖ → V x = 0) {kin : E}
    (hkin : ‖kin‖ = kOf c e) {ψ f : E → ℂ} (h : IsScatt c V e kin ψ f) :
    IsLS c V e kin ψ ∧
      (∀ n : E, ‖n‖ = 1 → f n = amp c V e ψ n) ∧
      (∀ n : E, born c V e kin n = amp c V e (planeWave kin) n) ∧
      (∀ n : E, born c V e kin n = -(1 / (4 * Real.pi * c) : ℂ) *
        𝓕 (fun y : E => (V y : ℂ)) ((2 * Real.pi)⁻¹ • (kOf c e • n - kin))) ∧
      (∀ ε : ℝ, (∀ y, ‖ψ y - planeWave kin y‖ ≤ ε) → ∀ n : E, ‖n‖ = 1 →
        ‖f n - born c V e kin n‖ ≤ ε * (∫ y, |V y|) / (4 * Real.pi * c)) := by
  obtain ⟨hLS, hamp⟩ := ls_of_scatt h3 hc he hV hM hVs hkin h
  refine ⟨hLS, hamp, fun n => born_eq_amp c V e kin n, fun n => born_fourier c V e kin n,
    fun ε hε n hn => ?_⟩
  rw [hamp n hn]
  exact born_error hc hV hM hVs e h.1 hε n

/-! ## Existence of the scattering state for weak potentials (the Born series) -/

/-- The Green term changes by at most `(M R₀² / c)` times the largest change of the state. -/
theorem ls_diff_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {c : ℝ} (hc : 0 < c) (e : ℝ) {V : E → ℝ} (hV : Measurable V) {M R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hM : ∀ x, |V x| ≤ M) (hVs : ∀ x, R₀ < ‖x‖ → V x = 0) {ψ₁ ψ₂ : E → ℂ}
    (h₁ : Continuous ψ₁) (h₂ : Continuous ψ₂) {D : ℝ} (hD : ∀ y, ‖ψ₁ y - ψ₂ y‖ ≤ D) (x : E) :
    ‖-(1 / (4 * Real.pi * c) : ℂ) * (∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ₁ y)) -
      -(1 / (4 * Real.pi * c) : ℂ) * ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ₂ y)‖ ≤
      M * R₀ ^ 2 / c * D := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hVc : Measurable fun y : E => (V y : ℂ) := Complex.measurable_ofReal.comp hV
  obtain ⟨M₁, hM₁⟩ := source_bound hM hVs h₁
  obtain ⟨M₂, hM₂⟩ := source_bound hM hVs h₂
  have K1 := conv_integrable (E := E) h3 (kOf c e) (hVc.mul h₁.measurable) hM₁
    (fun y hy => by rw [hVs y hy, Complex.ofReal_zero, zero_mul]) x
  have K2 := conv_integrable (E := E) h3 (kOf c e) (hVc.mul h₂.measurable) hM₂
    (fun y hy => by rw [hVs y hy, Complex.ofReal_zero, zero_mul]) x
  have e1 : -(1 / (4 * Real.pi * c) : ℂ) * (∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ₁ y)) -
      -(1 / (4 * Real.pi * c) : ℂ) * ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ₂ y) =
      -(1 / (4 * Real.pi * c) : ℂ) *
        ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * (ψ₁ y - ψ₂ y)) := by
    have e2 : (∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * (ψ₁ y - ψ₂ y))) =
        (∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ₁ y)) -
          ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ₂ y) := by
      rw [← integral_sub K1 K2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      beta_reduce; ring
    rw [e2]; ring
  have hb := conv_bound (E := E) h3 (kOf c e)
    (g := fun y => (V y : ℂ) * (ψ₁ y - ψ₂ y)) (hVc.mul (h₁.sub h₂).measurable) (M := M * D)
    hR₀
    (fun y => by
      beta_reduce
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hM y) (hD y) (norm_nonneg _) hM0)
    (fun y hy => by
      beta_reduce
      rw [hVs y hy, Complex.ofReal_zero, zero_mul]) x
  have hpos : 0 < 4 * Real.pi * c := by positivity
  have hκ : ‖-(1 / (4 * Real.pi * c) : ℂ)‖ = 1 / (4 * Real.pi * c) := by
    rw [norm_neg, norm_div, norm_one]
    congr 1
    have e4 : ((4 : ℂ) * Real.pi * c) = ((4 * Real.pi * c : ℝ) : ℂ) := by push_cast; ring
    rw [e4, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [e1, norm_mul, hκ]
  calc 1 / (4 * Real.pi * c) *
        ‖∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * (ψ₁ y - ψ₂ y))‖
      ≤ 1 / (4 * Real.pi * c) * (4 * Real.pi * R₀ ^ 2 * (M * D)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = M * R₀ ^ 2 / c * D := by
        field_simp

/-- **The Born series converges for weak potentials.** If `M R₀² < c`, the Lippmann-Schwinger
equation has exactly one continuous solution; it stays within
`(M R₀²/c) / (1 - M R₀²/c)` of the incoming wave at every point. -/
theorem exists_ls {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {c : ℝ} (hc : 0 < c) (e : ℝ) {V : E → ℝ} (hV : Measurable V) {M R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hM : ∀ x, |V x| ≤ M) (hVs : ∀ x, R₀ < ‖x‖ → V x = 0) (kin : E)
    (hsmall : M * R₀ ^ 2 < c) :
    ∃ ψ : E → ℂ, Continuous ψ ∧ IsLS c V e kin ψ ∧
      (∀ y, ‖ψ y - planeWave kin y‖ ≤ M * R₀ ^ 2 / c / (1 - M * R₀ ^ 2 / c)) ∧
      ∀ ψ' : E → ℂ, Continuous ψ' → IsLS c V e kin ψ' → ψ' = ψ := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hγ0 : 0 ≤ M * R₀ ^ 2 / c := div_nonneg (mul_nonneg hM0 (sq_nonneg R₀)) hc.le
  have hγ1 : M * R₀ ^ 2 / c < 1 := (div_lt_one hc).2 hsmall
  have hVc : Measurable fun y : E => (V y : ℂ) := Complex.measurable_ofReal.comp hV
  have hφ := (planeWave_contDiff kin).continuous
  -- the Green term of a bounded continuous state is continuous and small
  have hcont : ∀ ψ : BoundedContinuousFunction E ℂ, Continuous fun x : E =>
      planeWave kin x + -(1 / (4 * Real.pi * c) : ℂ) *
        ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y) := by
    intro ψ
    obtain ⟨Mg, hMg⟩ := source_bound hM hVs ψ.continuous
    exact hφ.add (continuous_const.mul (conv_continuous h3 (kOf c e)
      (hVc.mul ψ.continuous.measurable) hMg
      (fun y hy => by rw [hVs y hy, Complex.ofReal_zero, zero_mul])))
  have hzero : ∀ x : E, (-(1 / (4 * Real.pi * c) : ℂ) *
      ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * (0 : ℂ))) = 0 := by
    intro x
    have e0 : (fun y : E => sph (kOf c e) (x - y) * ((V y : ℂ) * (0 : ℂ))) = 0 := by
      funext y
      rw [mul_zero, mul_zero, Pi.zero_apply]
    rw [e0, integral_zero', mul_zero]
  have hterm : ∀ (ψ : E → ℂ), Continuous ψ → ∀ (D : ℝ), (∀ y, ‖ψ y‖ ≤ D) → ∀ x : E,
      ‖-(1 / (4 * Real.pi * c) : ℂ) * ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y)‖ ≤
        M * R₀ ^ 2 / c * D := by
    intro ψ hψ D hD x
    have h5 := ls_diff_bound h3 hc e hV hR₀ hM hVs hψ (continuous_zero : Continuous (0 : E → ℂ))
      (D := D) (fun y => by rw [Pi.zero_apply, sub_zero]; exact hD y) x
    simp only [Pi.zero_apply] at h5
    rw [hzero x, sub_zero] at h5
    exact h5
  have hbound : ∀ (ψ : BoundedContinuousFunction E ℂ) (x : E),
      ‖planeWave kin x + -(1 / (4 * Real.pi * c) : ℂ) *
        ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y)‖ ≤ 1 + M * R₀ ^ 2 / c * ‖ψ‖ := by
    intro ψ x
    calc ‖planeWave kin x + -(1 / (4 * Real.pi * c) : ℂ) *
          ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y)‖
        ≤ ‖planeWave kin x‖ + ‖-(1 / (4 * Real.pi * c) : ℂ) *
          ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y)‖ := norm_add_le _ _
      _ ≤ 1 + M * R₀ ^ 2 / c * ‖ψ‖ := by
          rw [norm_planeWave]
          exact add_le_add le_rfl
            (hterm ψ ψ.continuous ‖ψ‖ (fun y => ψ.norm_coe_le_norm y) x)
  obtain ⟨T, hT⟩ : ∃ T : BoundedContinuousFunction E ℂ → BoundedContinuousFunction E ℂ,
      ∀ (ψ : BoundedContinuousFunction E ℂ) (x : E), T ψ x = planeWave kin x +
        -(1 / (4 * Real.pi * c) : ℂ) * ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ y) :=
    ⟨fun ψ => BoundedContinuousFunction.ofNormedAddCommGroup _ (hcont ψ) _ (hbound ψ),
      fun ψ x => rfl⟩
  have hlip : ∀ ψ₁ ψ₂ : BoundedContinuousFunction E ℂ,
      dist (T ψ₁) (T ψ₂) ≤ M * R₀ ^ 2 / c * dist ψ₁ ψ₂ := by
    intro ψ₁ ψ₂
    refine (BoundedContinuousFunction.dist_le (mul_nonneg hγ0 dist_nonneg)).2 fun x => ?_
    rw [hT, hT, dist_eq_norm]
    have h5 := ls_diff_bound h3 hc e hV hR₀ hM hVs ψ₁.continuous ψ₂.continuous
      (D := dist ψ₁ ψ₂) (fun y => by
        rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist y) x
    have e5 : planeWave kin x + -(1 / (4 * Real.pi * c) : ℂ) *
        (∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ₁ y)) -
        (planeWave kin x + -(1 / (4 * Real.pi * c) : ℂ) *
          ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ₂ y)) =
        -(1 / (4 * Real.pi * c) : ℂ) * (∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ₁ y)) -
        -(1 / (4 * Real.pi * c) : ℂ) * ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ₂ y) := by
      ring
    rw [e5]
    exact h5
  have hcontr : ContractingWith ⟨M * R₀ ^ 2 / c, hγ0⟩ T :=
    ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ => hlip ψ₁ ψ₂⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : BoundedContinuousFunction E ℂ, Function.IsFixedPt T Ψ :=
    ⟨ContractingWith.fixedPoint T hcontr, hcontr.fixedPoint_isFixedPt⟩
  have hLS : ∀ x : E, Ψ x = planeWave kin x +
      -(1 / (4 * Real.pi * c) : ℂ) * ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * Ψ y) := by
    intro x
    have h6 := hT Ψ x
    rw [hΨ.eq] at h6
    exact h6
  -- the size of the fixed point
  have hnorm : ‖Ψ‖ ≤ 1 / (1 - M * R₀ ^ 2 / c) := by
    have h7 : ‖Ψ‖ ≤ 1 + M * R₀ ^ 2 / c * ‖Ψ‖ := by
      refine (BoundedContinuousFunction.norm_le
        (add_nonneg zero_le_one (mul_nonneg hγ0 (norm_nonneg Ψ)))).2 fun x => ?_
      rw [hLS x]
      exact hbound Ψ x
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  refine ⟨Ψ, Ψ.continuous, hLS, fun y => ?_, fun ψ' hψ' hLS' => ?_⟩
  · have e8 : Ψ y - planeWave kin y =
        -(1 / (4 * Real.pi * c) : ℂ) * ∫ z, sph (kOf c e) (y - z) * ((V z : ℂ) * Ψ z) := by
      rw [hLS y]; ring
    rw [e8]
    have h9 := hterm Ψ Ψ.continuous ‖Ψ‖ (fun z => Ψ.norm_coe_le_norm z) y
    have h10 : M * R₀ ^ 2 / c * ‖Ψ‖ ≤ M * R₀ ^ 2 / c * (1 / (1 - M * R₀ ^ 2 / c)) :=
      mul_le_mul_of_nonneg_left hnorm hγ0
    have e11 : M * R₀ ^ 2 / c * (1 / (1 - M * R₀ ^ 2 / c)) =
        M * R₀ ^ 2 / c / (1 - M * R₀ ^ 2 / c) := by ring
    exact h9.trans (h10.trans e11.le)
  · -- uniqueness: a continuous solution is bounded, hence a fixed point
    obtain ⟨Mg, hMg⟩ := source_bound hM hVs hψ'
    have hb' : ∀ x : E, ‖ψ' x‖ ≤ 1 + 1 / (4 * Real.pi * c) * (4 * Real.pi * R₀ ^ 2 * Mg) := by
      intro x
      have hpos : 0 < 4 * Real.pi * c := by positivity
      have hκ : ‖-(1 / (4 * Real.pi * c) : ℂ)‖ = 1 / (4 * Real.pi * c) := by
        rw [norm_neg, norm_div, norm_one]
        congr 1
        have e4 : ((4 : ℂ) * Real.pi * c) = ((4 * Real.pi * c : ℝ) : ℂ) := by push_cast; ring
        rw [e4, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      have hcb := conv_bound (E := E) h3 (kOf c e) (hVc.mul hψ'.measurable) hR₀ hMg
        (fun y hy => by rw [hVs y hy, Complex.ofReal_zero, zero_mul]) x
      rw [hLS' x]
      calc ‖planeWave kin x + -(1 / (4 * Real.pi * c) : ℂ) *
            ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ' y)‖
          ≤ ‖planeWave kin x‖ + ‖-(1 / (4 * Real.pi * c) : ℂ) *
            ∫ y, sph (kOf c e) (x - y) * ((V y : ℂ) * ψ' y)‖ := norm_add_le _ _
        _ ≤ 1 + 1 / (4 * Real.pi * c) * (4 * Real.pi * R₀ ^ 2 * Mg) := by
            rw [norm_planeWave, norm_mul, hκ]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcb (by positivity))
    have hfp : Function.IsFixedPt T
        (BoundedContinuousFunction.ofNormedAddCommGroup ψ' hψ' _ hb') := by
      refine BoundedContinuousFunction.ext fun x => ?_
      rw [hT]
      exact (hLS' x).symm
    have huniq := hcontr.fixedPoint_unique' hfp hΨ
    funext x
    exact DFunLike.congr_fun huniq x

/-- **Q-0124 for weak potentials, with nothing assumed about the state.** If `M R₀² < c`,
there is exactly one scattering state for the incoming plane wave. Its amplitude is
`amp`, it stays within `γ / (1 - γ)` of the incoming wave, `γ = M R₀² / c`, and its amplitude is
within `γ / (1 - γ) · ∫|V| / (4πc)` of the first Born amplitude in every direction. -/
theorem born_weak {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h3 : Module.finrank ℝ E = 3)
    {c e : ℝ} (hc : 0 < c) (he : 0 < e) {V : E → ℝ} (hV : Measurable V) {M R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) (hM : ∀ x, |V x| ≤ M) (hVs : ∀ x, R₀ < ‖x‖ → V x = 0) {kin : E}
    (hkin : ‖kin‖ = kOf c e) (hsmall : M * R₀ ^ 2 < c) :
    ∃ ψ : E → ℂ, IsScatt c V e kin ψ (amp c V e ψ) ∧
      (∀ ψ' f' : E → ℂ, IsScatt c V e kin ψ' f' →
        ψ' = ψ ∧ ∀ n : E, ‖n‖ = 1 → f' n = amp c V e ψ n) ∧
      (∀ y, ‖ψ y - planeWave kin y‖ ≤ M * R₀ ^ 2 / c / (1 - M * R₀ ^ 2 / c)) ∧
      ∀ n : E, ‖amp c V e ψ n - born c V e kin n‖ ≤
        M * R₀ ^ 2 / c / (1 - M * R₀ ^ 2 / c) * (∫ y, |V y|) / (4 * Real.pi * c) := by
  obtain ⟨ψ, hψ, hLS, hclose, huniq⟩ := exists_ls h3 hc e hV hR₀ hM hVs kin hsmall
  refine ⟨ψ, scatt_of_ls h3 hc he hV hM hVs hkin hψ hLS, fun ψ' f' h' => ?_, hclose,
    fun n => born_error hc hV hM hVs e hψ hclose n⟩
  obtain ⟨hLS', hamp'⟩ := ls_of_scatt h3 hc he hV hM hVs hkin h'
  have e1 := huniq ψ' h'.1 hLS'
  refine ⟨e1, fun n hn => ?_⟩
  rw [hamp' n hn, e1]

end W48_Q0124

import Mathlib

/-!
# Displacement current, covariant Maxwell equations, SU(3) colour factors, anomaly cancellation

Four map squares, proved in one standalone file (`import Mathlib` only).

* `W23Calc`: calculus core. `dd f v x = Df(x) v` is Mathlib's `fderiv` applied to `v` (it is `0`
  where `f` is not differentiable, so every theorem that differentiates states the
  differentiability or `ContDiff ℝ 2` hypothesis it needs); linearity, the chain rule along a
  continuous linear map, and symmetry of second derivatives of `C²` functions (`dd_comm`).
* `W23E0018`, square E-0018. Catalog statement: "Derive Maxwell's displacement current term and
  why it makes Ampère's law consistent with charge conservation." Fields on `ℝ × ℝ³`; flagship
  `W23E0018.E0018_maxwell_displacement_current_complete`.
* `W23E0088`, square E-0088. Catalog statement: "Derive Maxwell's equations as ∂_μF^μν = μ₀J^ν
  together with the Bianchi identity, with the four-current as source." Fields on `ℝ⁴` with
  `x⁰ = c t`, signature `(+,-,-,-)`; flagship
  `W23E0088.E0088_covariant_maxwell_equations_complete`.
* `W23E0111`, square E-0111. Catalog statement: "Derive the colour factors C_F = 4/3, C_A = 3 and
  T_F = 1/2 that set the strength of quark and gluon interactions." Flagship
  `W23E0111.E0111_su3_colour_factors_complete`.
* `W23E0043`, square E-0043. Catalog statement: "Derive the cancellation of all gauge anomalies
  within one generation of quarks and leptons." Flagship
  `W23E0043.E0043_gauge_anomaly_cancellation_generation_complete`.

Each section opens with its own summary. The physical laws taken as given in a theorem (for
example Gauss's law, or the continuity equation) appear as explicit hypotheses of that theorem.
-/

namespace W23Calc

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Directional derivative `dd f v x = Df(x) v`, with Mathlib's `fderiv` (which is `0` at points
where `f` is not differentiable). -/
noncomputable def dd (f : V → ℝ) (v x : V) : ℝ := fderiv ℝ f x v

theorem dd_of_hasFDerivAt {f : V → ℝ} {L : V →L[ℝ] ℝ} {x : V} (h : HasFDerivAt f L x) (v : V) :
    dd f v x = L v := by
  unfold dd; rw [h.fderiv]

theorem dd_add {f g : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (v : V) : dd (fun y => f y + g y) v x = dd f v x + dd g v x := by
  unfold dd; rw [fderiv_fun_add hf hg]; rfl

theorem dd_sub {f g : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (v : V) : dd (fun y => f y - g y) v x = dd f v x - dd g v x := by
  unfold dd; rw [fderiv_fun_sub hf hg]; rfl

theorem dd_neg (f : V → ℝ) (v x : V) : dd (fun y => -f y) v x = -dd f v x := by
  unfold dd; rw [fderiv_fun_neg]; rfl

theorem dd_const_mul (a : ℝ) (f : V → ℝ) (v x : V) : dd (fun y => a * f y) v x = a * dd f v x := by
  unfold dd
  have : (fun y => a * f y) = a • f := rfl
  rw [this, fderiv_const_smul_of_field]; rfl

theorem dd_div_const (f : V → ℝ) (a : ℝ) (v x : V) : dd (fun y => f y / a) v x = dd f v x / a := by
  have : (fun y => f y / a) = fun y => a⁻¹ * f y := by funext y; ring
  rw [this, dd_const_mul]; ring

theorem dd_const (a : ℝ) (v x : V) : dd (fun _ : V => a) v x = 0 := by
  unfold dd; simp

theorem dd_sum {ι : Type*} (s : Finset ι) {f : ι → V → ℝ} {x : V}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (v : V) :
    dd (fun y => ∑ i ∈ s, f i y) v x = ∑ i ∈ s, dd (f i) v x := by
  unfold dd; rw [fderiv_fun_sum hf]; simp

theorem dd_add_dir (f : V → ℝ) (v w x : V) : dd f (v + w) x = dd f v x + dd f w x := by
  unfold dd; simp

theorem dd_smul_dir (f : V → ℝ) (a : ℝ) (v x : V) : dd f (a • v) x = a * dd f v x := by
  unfold dd; simp

theorem dd_zero_dir (f : V → ℝ) (x : V) : dd f 0 x = 0 := by
  unfold dd; simp

/-- Chain rule along a continuous linear map. -/
theorem dd_comp_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : W →L[ℝ] V)
    {f : V → ℝ} {x : W} (hf : DifferentiableAt ℝ f (L x)) (v : W) :
    dd (fun y => f (L y)) v x = dd f (L v) (L x) := by
  unfold dd
  have h := (hf.hasFDerivAt.comp x L.hasFDerivAt)
  rw [show (fun y => f (L y)) = f ∘ L from rfl, h.fderiv]; rfl

theorem hasFDerivAt_dd {f : V → ℝ} (hf : ContDiff ℝ 2 f) (v x : V) :
    HasFDerivAt (fun y => dd f v y)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 := (h1.differentiable (by norm_num) x).hasFDerivAt
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x h2

/-- A directional derivative of a `C^(n+1)` function is `C^n`. -/
theorem contDiff_dd {f : V → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) (v : V) :
    ContDiff ℝ n (fun y => dd f v y) := by
  have h1 : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp h1

theorem differentiable_dd {f : V → ℝ} (hf : ContDiff ℝ 2 f) (v : V) :
    Differentiable ℝ (fun y => dd f v y) :=
  fun x => (hasFDerivAt_dd hf v x).differentiableAt

/-- **Schwarz.** For `C²` `f`, `D_v D_w f = D_w D_v f`. -/
theorem dd_comm {f : V → ℝ} (hf : ContDiff ℝ 2 f) (v w x : V) :
    dd (fun y => dd f w y) v x = dd (fun y => dd f v y) w x := by
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [dd_of_hasFDerivAt (hasFDerivAt_dd hf w x), dd_of_hasFDerivAt (hasFDerivAt_dd hf v x)]
  exact hs _ _

end W23Calc

namespace W23E0018

/-!
# E-0018: Maxwell's displacement current

Catalog statement: "Derive Maxwell's displacement current term and why it makes Ampère's law
consistent with charge conservation."

Setting. Points `p = (t, x)` of `ST = ℝ × ℝ³`; fields `E, B, J : ST → ℝ³`, `ρ : ST → ℝ`;
`dt`, `dx i` are the partial derivatives in `t` and `x_i` (Mathlib's `fderiv`, which is `0` where
the function is not differentiable, so each theorem states its regularity hypotheses);
`divF`, `curlF`, `dtF`, `lap` are the divergence, curl, componentwise time derivative and
Laplacian. `ε₀`, `μ₀` are real parameters, nonzero or positive as each theorem states.

Proved:
* `div curl B = 0` for `C²` `B` (`div_curl`), from the symmetry of mixed partial derivatives;
  `curl curl F = grad div F - Δ F` (`curl_curl`); `∂_t` commutes with `div` and `curl` on `C²`
  fields (`dt_divF`, `dt_curlF`);
* the pre-Maxwell law `curl B = μ₀ J` forces `div J = 0` (`ampere_div_free`), so it contradicts
  the continuity equation wherever `∂_t ρ ≠ 0` (`pre_maxwell_inconsistent`); an explicit charging
  source (`charging_witness`: `ρ = t`, `J = (-x₀, 0, 0)`) has no pre-Maxwell `B` but satisfies all
  four Maxwell equations with `E = (t x₀ / ε₀, 0, 0)`, `B = 0`;
* with Gauss's law, `div (ε₀ ∂_t E) = ∂_t ρ` (`div_displacement`); the Ampère-Maxwell law then
  gives the continuity equation (`continuity_of_maxwell`); for a general added current `K`,
  charge conservation holds iff `div (K - ε₀ ∂_t E) = 0` (`added_current_iff`); every `C¹`
  divergence-free field is the curl of the radial potential `curlPot` (`curl_curlPot`), so a
  consistent `C¹` current `K` is `ε₀ ∂_t E` plus a curl (`added_current_curl`), and adding the
  curl of any `C²` field keeps consistency (`added_current_of_curl`);
* in vacuum the components of `E` and `B` satisfy the wave equation with speed
  `c = 1 / √(μ₀ ε₀)` (`vacuum_wave`), and a travelling wave solves the vacuum equations
  (`plane_wave_solves`).

Flagship: `E0018_maxwell_displacement_current_complete`.
-/

open W23Calc

/-- Space-time points `(t, x)`, `t ∈ ℝ`, `x ∈ ℝ³`. -/
abbrev ST := ℝ × (Fin 3 → ℝ)

/-- Time derivative `∂_t f (t, x)`. -/
noncomputable def dt (f : ST → ℝ) (p : ST) : ℝ := dd f (1, 0) p

/-- Spatial partial derivative `∂_i f (t, x)`. -/
noncomputable def dx (i : Fin 3) (f : ST → ℝ) (p : ST) : ℝ := dd f (0, Pi.single i 1) p

/-- Divergence `div F = ∂_0 F_0 + ∂_1 F_1 + ∂_2 F_2` of a time-dependent vector field. -/
noncomputable def divF (F : ST → Fin 3 → ℝ) (p : ST) : ℝ :=
  dx 0 (fun q => F q 0) p + dx 1 (fun q => F q 1) p + dx 2 (fun q => F q 2) p

/-- Curl `(curl F)_i = ∂_{i+1} F_{i+2} - ∂_{i+2} F_{i+1}` (indices mod 3). -/
noncomputable def curlF (F : ST → Fin 3 → ℝ) (p : ST) : Fin 3 → ℝ :=
  ![dx 1 (fun q => F q 2) p - dx 2 (fun q => F q 1) p,
    dx 2 (fun q => F q 0) p - dx 0 (fun q => F q 2) p,
    dx 0 (fun q => F q 1) p - dx 1 (fun q => F q 0) p]

/-- Componentwise time derivative `∂_t F`. -/
noncomputable def dtF (F : ST → Fin 3 → ℝ) (p : ST) : Fin 3 → ℝ := fun i => dt (fun q => F q i) p

/-- Laplacian `Δ f = ∂_0² f + ∂_1² f + ∂_2² f`. -/
noncomputable def lap (f : ST → ℝ) (p : ST) : ℝ :=
  dx 0 (fun q => dx 0 f q) p + dx 1 (fun q => dx 1 f q) p + dx 2 (fun q => dx 2 f q) p

section Linearity

variable {f g : ST → ℝ} {p : ST}

theorem dx_add (i : Fin 3) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dx i (fun q => f q + g q) p = dx i f p + dx i g p := dd_add hf hg _

theorem dx_sub (i : Fin 3) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dx i (fun q => f q - g q) p = dx i f p - dx i g p := dd_sub hf hg _

theorem dx_const_mul (i : Fin 3) (a : ℝ) : dx i (fun q => a * f q) p = a * dx i f p :=
  dd_const_mul a f _ p

theorem dx_neg (i : Fin 3) : dx i (fun q => -f q) p = -dx i f p := dd_neg f _ p

theorem dt_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dt (fun q => f q + g q) p = dt f p + dt g p := dd_add hf hg _

theorem dt_sub (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dt (fun q => f q - g q) p = dt f p - dt g p := dd_sub hf hg _

theorem dt_const_mul (a : ℝ) : dt (fun q => a * f q) p = a * dt f p := dd_const_mul a f _ p

theorem dt_neg : dt (fun q => -f q) p = -dt f p := dd_neg f _ p

end Linearity

section Regularity

theorem comp_contDiff {F : ST → Fin 3 → ℝ} {n : WithTop ℕ∞} (hF : ContDiff ℝ n F) (i : Fin 3) :
    ContDiff ℝ n (fun q => F q i) := contDiff_pi.1 hF i

theorem diff_dx {f : ST → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    Differentiable ℝ (fun q => dx i f q) := differentiable_dd hf _

theorem diff_dt {f : ST → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fun q => dt f q) := differentiable_dd hf _

theorem contDiff_dx {f : ST → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (fun q => dx i f q) := contDiff_dd (n := 1) hf _

theorem contDiff_dt {f : ST → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun q => dt f q) := contDiff_dd (n := 1) hf _

theorem dx_dx_comm {f : ST → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) (p : ST) :
    dx i (fun q => dx j f q) p = dx j (fun q => dx i f q) p := dd_comm hf _ _ p

theorem dx_dt_comm {f : ST → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) (p : ST) :
    dx i (fun q => dt f q) p = dt (fun q => dx i f q) p := dd_comm hf _ _ p

/-- The components of the curl of a `C²` field are `C¹`. -/
theorem contDiff_curl {F : ST → Fin 3 → ℝ} (hF : ContDiff ℝ 2 F) (i : Fin 3) :
    ContDiff ℝ 1 (fun q => curlF F q i) := by
  have h := fun j => comp_contDiff hF j
  fin_cases i <;> simp only [curlF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;>
    exact (contDiff_dx (h _) _).sub (contDiff_dx (h _) _)

end Regularity

/-- **`div curl B = 0`** for every `C²` vector field `B` (symmetry of mixed second partial
derivatives). -/
theorem div_curl {B : ST → Fin 3 → ℝ} (hB : ContDiff ℝ 2 B) (p : ST) : divF (curlF B) p = 0 := by
  have h := fun j => comp_contDiff hB j
  simp only [divF, curlF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [dx_sub 0 ((diff_dx (h 2) 1) p) ((diff_dx (h 1) 2) p),
    dx_sub 1 ((diff_dx (h 0) 2) p) ((diff_dx (h 2) 0) p),
    dx_sub 2 ((diff_dx (h 1) 0) p) ((diff_dx (h 0) 1) p)]
  have e1 := dx_dx_comm (h 2) 0 1 p
  have e2 := dx_dx_comm (h 1) 0 2 p
  have e3 := dx_dx_comm (h 0) 1 2 p
  linarith

section Ops

/-- Second-derivative form of `dx_sub`: for `C²` `f`, `g`,
`∂_i (∂_j f - ∂_k g) = ∂_i ∂_j f - ∂_i ∂_k g`. -/
theorem dx_sub_dx {f g : ST → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (i j k : Fin 3)
    (p : ST) : dx i (fun q => dx j f q - dx k g q) p = dx i (fun q => dx j f q) p -
      dx i (fun q => dx k g q) p :=
  dx_sub i ((diff_dx hf j) p) ((diff_dx hg k) p)

theorem dt_sub_dx {f g : ST → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (j k : Fin 3)
    (p : ST) : dt (fun q => dx j f q - dx k g q) p = dt (fun q => dx j f q) p -
      dt (fun q => dx k g q) p :=
  dt_sub ((diff_dx hf j) p) ((diff_dx hg k) p)

theorem divF_const_smul (F : ST → Fin 3 → ℝ) (a : ℝ) (p : ST) :
    divF (fun q => a • F q) p = a * divF F p := by
  simp only [divF, Pi.smul_apply, smul_eq_mul, dx_const_mul]; ring

theorem curlF_const_smul (F : ST → Fin 3 → ℝ) (a : ℝ) (p : ST) :
    curlF (fun q => a • F q) p = a • curlF F p := by
  ext i
  fin_cases i <;> simp [curlF, dx_const_mul] <;> ring

theorem divF_sub {F G : ST → Fin 3 → ℝ} {p : ST}
    (hF : ∀ i, DifferentiableAt ℝ (fun q => F q i) p)
    (hG : ∀ i, DifferentiableAt ℝ (fun q => G q i) p) :
    divF (fun q => F q - G q) p = divF F p - divF G p := by
  simp only [divF, Pi.sub_apply]
  rw [dx_sub 0 (hF 0) (hG 0), dx_sub 1 (hF 1) (hG 1), dx_sub 2 (hF 2) (hG 2)]; ring

/-- `∂_i (div F) = ∂_i ∂_0 F_0 + ∂_i ∂_1 F_1 + ∂_i ∂_2 F_2` for `C²` `F`. -/
theorem dx_divF {F : ST → Fin 3 → ℝ} (hF : ContDiff ℝ 2 F) (i : Fin 3) (p : ST) :
    dx i (fun q => divF F q) p = dx i (fun q => dx 0 (fun q' => F q' 0) q) p +
      dx i (fun q => dx 1 (fun q' => F q' 1) q) p + dx i (fun q => dx 2 (fun q' => F q' 2) q) p := by
  have h := fun j => comp_contDiff hF j
  simp only [divF]
  rw [dx_add i (((diff_dx (h 0) 0) p).fun_add ((diff_dx (h 1) 1) p)) ((diff_dx (h 2) 2) p),
    dx_add i ((diff_dx (h 0) 0) p) ((diff_dx (h 1) 1) p)]

/-- `∂_t (div F) = div (∂_t F)` for `C²` `F`. -/
theorem dt_divF {F : ST → Fin 3 → ℝ} (hF : ContDiff ℝ 2 F) (p : ST) :
    dt (fun q => divF F q) p = divF (dtF F) p := by
  have h := fun j => comp_contDiff hF j
  simp only [divF, dtF]
  rw [dt_add (((diff_dx (h 0) 0) p).fun_add ((diff_dx (h 1) 1) p)) ((diff_dx (h 2) 2) p),
    dt_add ((diff_dx (h 0) 0) p) ((diff_dx (h 1) 1) p),
    dx_dt_comm (h 0), dx_dt_comm (h 1), dx_dt_comm (h 2)]

/-- `∂_t (curl F) = curl (∂_t F)` for `C²` `F`. -/
theorem dt_curlF {F : ST → Fin 3 → ℝ} (hF : ContDiff ℝ 2 F) (p : ST) (i : Fin 3) :
    dt (fun q => curlF F q i) p = curlF (dtF F) p i := by
  have h := fun j => comp_contDiff hF j
  fin_cases i <;> simp only [curlF, dtF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;>
    rw [dt_sub_dx (h _) (h _), dx_dt_comm (h _), dx_dt_comm (h _)]

/-- **`curl curl F = grad div F - Δ F`** for `C²` `F`. -/
theorem curl_curl {F : ST → Fin 3 → ℝ} (hF : ContDiff ℝ 2 F) (p : ST) (i : Fin 3) :
    curlF (curlF F) p i = dx i (fun q => divF F q) p - lap (fun q => F q i) p := by
  have h := fun j => comp_contDiff hF j
  rw [dx_divF hF]
  fin_cases i <;> simp only [curlF, lap, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;>
    rw [dx_sub_dx (h _) (h _), dx_sub_dx (h _) (h _)]
  · rw [dx_dx_comm (h 1) 1 0, dx_dx_comm (h 2) 2 0]; ring
  · rw [dx_dx_comm (h 0) 0 1, dx_dx_comm (h 2) 2 1]; ring
  · rw [dx_dx_comm (h 0) 0 2, dx_dx_comm (h 1) 1 2]; ring

end Ops

/-- **Pre-Maxwell Ampère's law forces `div J = 0`.** If `μ₀ ≠ 0`, `B` is `C²` and
`curl B = μ₀ J` everywhere, then `div J = 0` everywhere. -/
theorem ampere_div_free {B J : ST → Fin 3 → ℝ} {μ0 : ℝ} (hμ : μ0 ≠ 0) (hB : ContDiff ℝ 2 B)
    (hA : ∀ p, curlF B p = μ0 • J p) (p : ST) : divF J p = 0 := by
  have hJ : J = fun q => μ0⁻¹ • curlF B q := by
    funext q; rw [hA q, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  rw [hJ, divF_const_smul, div_curl hB p, mul_zero]

/-- **Pre-Maxwell Ampère's law contradicts charge conservation.** If `μ₀ ≠ 0`, the continuity
equation `∂_t ρ + div J = 0` holds everywhere and `∂_t ρ ≠ 0` at some point, then no `C²` field
`B` satisfies `curl B = μ₀ J` everywhere. -/
theorem pre_maxwell_inconsistent {ρ : ST → ℝ} {J : ST → Fin 3 → ℝ} {μ0 : ℝ} (hμ : μ0 ≠ 0)
    (hcont : ∀ p, dt ρ p + divF J p = 0) (hne : ∃ p, dt ρ p ≠ 0) :
    ¬ ∃ B : ST → Fin 3 → ℝ, ContDiff ℝ 2 B ∧ ∀ p, curlF B p = μ0 • J p := by
  rintro ⟨B, hB, hA⟩
  obtain ⟨p, hp⟩ := hne
  have h1 := hcont p
  rw [ampere_div_free hμ hB hA p, add_zero] at h1
  exact hp h1

/-- **The displacement current carries `∂_t ρ`.** If `ε₀ ≠ 0`, `E` is `C²` and Gauss's law
`div E = ρ / ε₀` holds everywhere, then `div (ε₀ ∂_t E) = ∂_t ρ` everywhere. -/
theorem div_displacement {E : ST → Fin 3 → ℝ} {ρ : ST → ℝ} {ε0 : ℝ} (hε : ε0 ≠ 0)
    (hE : ContDiff ℝ 2 E) (hG : ∀ p, divF E p = ρ p / ε0) (p : ST) :
    divF (fun q => ε0 • dtF E q) p = dt ρ p := by
  have hρ : ρ = fun q => ε0 * divF E q := by
    funext q; rw [hG q]; field_simp
  rw [hρ, dt_const_mul, divF_const_smul, dt_divF hE]

/-- **Charge conservation for a general extra current.** Let `μ₀ ≠ 0`, `ε₀ ≠ 0`, let `E`, `B` be
`C²`, let every component of `J` be differentiable, let Gauss's law `div E = ρ / ε₀` hold
everywhere, and let `curl B = μ₀ (J + K)` hold everywhere for some field `K`. Then the
continuity equation `∂_t ρ + div J = 0` holds everywhere if and only if
`div (K - ε₀ ∂_t E) = 0` everywhere: the added current is `ε₀ ∂_t E` up to a divergence-free
field. -/
theorem added_current_iff {E B J K : ST → Fin 3 → ℝ} {ρ : ST → ℝ} {ε0 μ0 : ℝ} (hε : ε0 ≠ 0)
    (hμ : μ0 ≠ 0) (hE : ContDiff ℝ 2 E) (hB : ContDiff ℝ 2 B)
    (hJ : ∀ i, Differentiable ℝ (fun q => J q i)) (hG : ∀ p, divF E p = ρ p / ε0)
    (hA : ∀ p, curlF B p = μ0 • (J p + K p)) :
    (∀ p, dt ρ p + divF J p = 0) ↔ ∀ p, divF (fun q => K q - ε0 • dtF E q) p = 0 := by
  have hK : K = fun q => μ0⁻¹ • curlF B q - J q := by
    funext q; rw [hA q, smul_smul, inv_mul_cancel₀ hμ, one_smul]; abel
  have hKd : ∀ i, Differentiable ℝ (fun q => K q i) := by
    intro i; rw [hK]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (((contDiff_curl hB i).differentiable (by norm_num)).const_mul _).sub (hJ i)
  have hdE : ∀ i, Differentiable ℝ (fun q => (ε0 • dtF E q) i) := by
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, dtF]
    exact (diff_dt (comp_contDiff hE i)).const_mul _
  have hdivK : ∀ p, divF K p = -divF J p := by
    intro p
    have e : divF K p = divF (fun q => μ0⁻¹ • curlF B q - J q) p := by rw [← hK]
    rw [e, divF_sub (fun i => by
        simp only [Pi.smul_apply, smul_eq_mul]
        exact (((contDiff_curl hB i).differentiable (by norm_num)).const_mul _) p)
      (fun i => hJ i p), divF_const_smul, div_curl hB p]
    ring
  have key : ∀ p, divF (fun q => K q - ε0 • dtF E q) p = -(dt ρ p + divF J p) := by
    intro p
    rw [divF_sub (fun i => hKd i p) (fun i => hdE i p), hdivK p,
      div_displacement hε hE hG p]
    ring
  constructor
  · intro h p; rw [key p, h p, neg_zero]
  · intro h p; have := key p; rw [h p] at this; linarith

/-- **Maxwell's displacement current restores charge conservation.** If `μ₀ ≠ 0`, `ε₀ ≠ 0`,
`E` and `B` are `C²`, Gauss's law `div E = ρ / ε₀` and the Ampère-Maxwell law
`curl B = μ₀ (J + ε₀ ∂_t E)` hold everywhere, then `∂_t ρ + div J = 0` everywhere. -/
theorem continuity_of_maxwell {E B J : ST → Fin 3 → ℝ} {ρ : ST → ℝ} {ε0 μ0 : ℝ} (hε : ε0 ≠ 0)
    (hμ : μ0 ≠ 0) (hE : ContDiff ℝ 2 E) (hB : ContDiff ℝ 2 B) (hG : ∀ p, divF E p = ρ p / ε0)
    (hA : ∀ p, curlF B p = μ0 • (J p + ε0 • dtF E p)) (p : ST) : dt ρ p + divF J p = 0 := by
  have hJeq : J = fun q => μ0⁻¹ • curlF B q - ε0 • dtF E q := by
    funext q; rw [hA q, smul_smul, inv_mul_cancel₀ hμ, one_smul]; abel
  have hJ : ∀ i, Differentiable ℝ (fun q => J q i) := by
    intro i; rw [hJeq]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dtF]
    exact (((contDiff_curl hB i).differentiable (by norm_num)).const_mul _).sub
      ((diff_dt (comp_contDiff hE i)).const_mul _)
  refine (added_current_iff hε hμ hE hB hJ hG hA).2 (fun q => ?_) p
  simp only [sub_self]
  simp [divF, dx, dd_const]

/-- **Electromagnetic waves.** Let `μ₀ > 0`, `ε₀ > 0`, `E` and `B` be `C²`, and let the vacuum
Maxwell equations hold everywhere: `curl E = -∂_t B`, `curl B = μ₀ ε₀ ∂_t E`, `div E = 0`,
`div B = 0`. Then every component satisfies the wave equation with speed
`c = 1 / √(μ₀ ε₀)`: `∂_t² E_i = c² Δ E_i` and `∂_t² B_i = c² Δ B_i`. -/
theorem vacuum_wave {E B : ST → Fin 3 → ℝ} {ε0 μ0 : ℝ} (hε : 0 < ε0) (hμ : 0 < μ0)
    (hE : ContDiff ℝ 2 E) (hB : ContDiff ℝ 2 B) (hF : ∀ p, curlF E p = -dtF B p)
    (hA : ∀ p, curlF B p = (μ0 * ε0) • dtF E p) (hdE : ∀ p, divF E p = 0)
    (hdB : ∀ p, divF B p = 0) (p : ST) (i : Fin 3) :
    dt (fun q => dt (fun q' => E q' i) q) p =
        (1 / Real.sqrt (μ0 * ε0)) ^ 2 * lap (fun q => E q i) p ∧
      dt (fun q => dt (fun q' => B q' i) q) p =
        (1 / Real.sqrt (μ0 * ε0)) ^ 2 * lap (fun q => B q i) p := by
  have hk : 0 < μ0 * ε0 := mul_pos hμ hε
  have hc : (1 / Real.sqrt (μ0 * ε0)) ^ 2 = (μ0 * ε0)⁻¹ := by
    rw [div_pow, Real.sq_sqrt hk.le, one_pow, one_div]
  rw [hc]
  -- `∂_t E = (μ₀ ε₀)⁻¹ curl B` and `∂_t B = -curl E` as functions
  have hdtE : dtF E = fun q => (μ0 * ε0)⁻¹ • curlF B q := by
    funext q; rw [hA q, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  have hdtB : dtF B = fun q => (-1 : ℝ) • curlF E q := by
    funext q; rw [hF q]; simp
  have hdivE : ∀ q, dx i (fun q => divF E q) q = 0 := by
    intro q; have : (fun q => divF E q) = fun _ => 0 := funext hdE
    rw [this]; exact dd_const _ _ _
  have hdivB : ∀ q, dx i (fun q => divF B q) q = 0 := by
    intro q; have : (fun q => divF B q) = fun _ => 0 := funext hdB
    rw [this]; exact dd_const _ _ _
  constructor
  · have e1 : (fun q => dt (fun q' => E q' i) q) = fun q => (μ0 * ε0)⁻¹ * curlF B q i := by
      funext q
      have := congrFun (congrFun hdtE q) i
      simpa [dtF] using this
    rw [e1, dt_const_mul, dt_curlF hB, hdtB, curlF_const_smul, Pi.smul_apply, smul_eq_mul,
      curl_curl hE, hdivE]
    ring
  · have e1 : (fun q => dt (fun q' => B q' i) q) = fun q => (-1 : ℝ) * curlF E q i := by
      funext q
      have := congrFun (congrFun hdtB q) i
      simpa [dtF] using this
    rw [e1, dt_const_mul, dt_curlF hE, hdtE, curlF_const_smul, Pi.smul_apply, smul_eq_mul,
      curl_curl hB, hdivB]
    ring

section Witness

theorem dd_fst (v p : ST) : dd (fun q : ST => q.1) v p = v.1 :=
  dd_of_hasFDerivAt (hasFDerivAt_fst) v

theorem hasFDerivAt_snd_apply (j : Fin 3) (p : ST) :
    HasFDerivAt (fun q : ST => q.2 j)
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))) p :=
  ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))).hasFDerivAt

theorem dd_snd_apply (j : Fin 3) (v p : ST) : dd (fun q : ST => q.2 j) v p = v.2 j :=
  dd_of_hasFDerivAt (hasFDerivAt_snd_apply j p) v

theorem dd_fst_mul_snd (j : Fin 3) (v p : ST) :
    dd (fun q : ST => q.1 * q.2 j) v p = p.1 * v.2 j + p.2 j * v.1 := by
  rw [dd_of_hasFDerivAt ((hasFDerivAt_fst (p := p)).fun_mul (hasFDerivAt_snd_apply j p)) v]
  simp

/-- Witness charge density `ρ(t, x) = t` (charge building up uniformly). -/
def rhoW : ST → ℝ := fun p => p.1

/-- Witness current `J(t, x) = (-x₀, 0, 0)`. -/
def JW : ST → Fin 3 → ℝ := fun p => ![-p.2 0, 0, 0]

/-- Witness electric field `E(t, x) = (t x₀ / ε₀, 0, 0)`. -/
noncomputable def EW (ε0 : ℝ) : ST → Fin 3 → ℝ := fun p => ![p.1 * p.2 0 / ε0, 0, 0]

theorem contDiff_EW (ε0 : ℝ) : ContDiff ℝ 2 (EW ε0) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [EW, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · exact (contDiff_fst.mul ((contDiff_apply ℝ ℝ (0 : Fin 3)).comp contDiff_snd)).div_const _
  · exact contDiff_const
  · exact contDiff_const

theorem dtF_EW {ε0 : ℝ} (p : ST) : dtF (EW ε0) p = ![p.2 0 / ε0, 0, 0] := by
  ext i
  fin_cases i <;> simp [dtF, dt, EW, dd_div_const, dd_fst_mul_snd, dd_const]

/-- **A charging source.** For `ρ(t, x) = t`, `J(t, x) = (-x₀, 0, 0)`, `E(t, x) = (t x₀ / ε₀, 0, 0)`
and `B = 0` (any `ε₀ ≠ 0`, `μ₀ ≠ 0`): the continuity equation holds everywhere while
`∂_t ρ = 1` everywhere; hence no `C²` field `B` satisfies the pre-Maxwell law `curl B = μ₀ J`.
The same sources and fields satisfy all four Maxwell equations with the displacement current:
`div E = ρ / ε₀`, `curl B = μ₀ (J + ε₀ ∂_t E)`, `curl E = -∂_t B`, `div B = 0`, with `E` `C²`. -/
theorem charging_witness {ε0 μ0 : ℝ} (hε : ε0 ≠ 0) (hμ : μ0 ≠ 0) :
    (∀ p, dt rhoW p + divF JW p = 0) ∧ (∀ p, dt rhoW p = 1) ∧
    (¬ ∃ B : ST → Fin 3 → ℝ, ContDiff ℝ 2 B ∧ ∀ p, curlF B p = μ0 • JW p) ∧
    ContDiff ℝ 2 (EW ε0) ∧
    (∀ p, divF (EW ε0) p = rhoW p / ε0) ∧
    (∀ p, curlF (fun _ => 0) p = μ0 • (JW p + ε0 • dtF (EW ε0) p)) ∧
    (∀ p, curlF (EW ε0) p = -dtF (fun _ => 0) p) ∧
    (∀ p, divF (fun _ => 0) p = 0) := by
  have hrho : ∀ p, dt rhoW p = 1 := fun p => by
    rw [show rhoW = fun q : ST => q.1 from rfl]; simp [dt, dd_fst]
  have hcont : ∀ p, dt rhoW p + divF JW p = 0 := by
    intro p
    simp [hrho, divF, dx, JW, dd_neg, dd_snd_apply, dd_const]
  refine ⟨hcont, hrho, pre_maxwell_inconsistent hμ hcont ⟨(0, 0), by simp [hrho]⟩, contDiff_EW ε0,
    ?_, ?_, ?_, ?_⟩
  · intro p
    simp [divF, dx, EW, rhoW, dd_div_const, dd_fst_mul_snd, dd_const]
  · intro p
    ext i
    rw [dtF_EW]
    fin_cases i <;> simp [curlF, dx, JW, dd_const, mul_div_cancel₀ _ hε]
  · intro p
    ext i
    fin_cases i <;> simp [curlF, dx, dtF, dt, EW, dd_div_const, dd_fst_mul_snd, dd_const]
  · intro p
    simp [divF, dx, dd_const]

end Witness

section PlaneWave

/-- The phase `x₀ - c t` of a wave moving along `x₀`. -/
def phase (c : ℝ) (p : ST) : ℝ := p.2 0 - c * p.1

theorem hasFDerivAt_sin_phase (c : ℝ) (p : ST) :
    HasFDerivAt (fun q : ST => Real.sin (phase c q))
      (Real.cos (phase c p) • ((ContinuousLinearMap.proj (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)) - c • ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)))
      p := by
  have h : HasFDerivAt (fun q : ST => phase c q)
      ((ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)) -
        c • ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)) p :=
    (hasFDerivAt_snd_apply 0 p).sub ((hasFDerivAt_fst (p := p)).const_smul c)
  exact (Real.hasDerivAt_sin _).comp_hasFDerivAt p h

theorem dd_sin_phase (c : ℝ) (v p : ST) :
    dd (fun q : ST => Real.sin (phase c q)) v p = Real.cos (phase c p) * (v.2 0 - c * v.1) := by
  rw [dd_of_hasFDerivAt (hasFDerivAt_sin_phase c p)]; simp

/-- Plane-wave electric field `E = (0, sin (x₀ - c t), 0)`. -/
noncomputable def Ewave (c : ℝ) : ST → Fin 3 → ℝ := fun p => ![0, Real.sin (phase c p), 0]

/-- Plane-wave magnetic field `B = (0, 0, sin (x₀ - c t) / c)`. -/
noncomputable def Bwave (c : ℝ) : ST → Fin 3 → ℝ := fun p => ![0, 0, Real.sin (phase c p) / c]

theorem contDiff_sin_phase (c : ℝ) : ContDiff ℝ 2 (fun q : ST => Real.sin (phase c q)) := by
  have : ContDiff ℝ 2 (fun q : ST => phase c q) :=
    ((contDiff_apply ℝ ℝ (0 : Fin 3)).comp contDiff_snd).sub (contDiff_const.mul contDiff_fst)
  exact Real.contDiff_sin.comp this

/-- **A travelling wave solves the vacuum equations.** For `ε₀, μ₀ > 0` and
`c = 1 / √(μ₀ ε₀)`, the fields `E = (0, sin (x₀ - c t), 0)` and `B = (0, 0, sin (x₀ - c t) / c)`
are `C²`, satisfy `curl E = -∂_t B`, `curl B = μ₀ ε₀ ∂_t E`, `div E = 0`, `div B = 0` everywhere,
and `E` is not identically zero. -/
theorem plane_wave_solves {ε0 μ0 : ℝ} (hε : 0 < ε0) (hμ : 0 < μ0) :
    let c := 1 / Real.sqrt (μ0 * ε0)
    ContDiff ℝ 2 (Ewave c) ∧ ContDiff ℝ 2 (Bwave c) ∧
    (∀ p, curlF (Ewave c) p = -dtF (Bwave c) p) ∧
    (∀ p, curlF (Bwave c) p = (μ0 * ε0) • dtF (Ewave c) p) ∧
    (∀ p, divF (Ewave c) p = 0) ∧ (∀ p, divF (Bwave c) p = 0) ∧ ∃ p, Ewave c p ≠ 0 := by
  intro c
  have hk : 0 < μ0 * ε0 := mul_pos hμ hε
  have hc : c ≠ 0 := by positivity
  have hcc : μ0 * ε0 * c = 1 / c := by
    have hs : Real.sqrt (μ0 * ε0) ^ 2 = μ0 * ε0 := Real.sq_sqrt hk.le
    have hs0 : Real.sqrt (μ0 * ε0) ≠ 0 := (Real.sqrt_pos.2 hk).ne'
    simp only [c]; field_simp; rw [hs]
  have hS := contDiff_sin_phase c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp only [Ewave, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    · exact contDiff_const
    · exact hS
    · exact contDiff_const
  · refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp only [Bwave, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    · exact contDiff_const
    · exact contDiff_const
    · exact hS.div_const c
  · intro p; ext i
    fin_cases i <;> simp [curlF, dtF, dt, dx, Ewave, Bwave, dd_const, dd_div_const, dd_sin_phase]
    field_simp
  · intro p; ext i
    fin_cases i <;> simp [curlF, dtF, dt, dx, Ewave, Bwave, dd_const, dd_div_const, dd_sin_phase]
    rw [show μ0 * ε0 * (Real.cos (phase c p) * c) = (μ0 * ε0 * c) * Real.cos (phase c p) by ring,
      hcc]
    ring
  · intro p
    simp [divF, dx, Ewave, dd_const, dd_sin_phase]
  · intro p
    simp [divF, dx, Bwave, dd_const, dd_div_const, dd_sin_phase]
  · refine ⟨(0, fun _ => Real.pi / 2), fun h => ?_⟩
    have := congrFun h 1
    simp [Ewave, phase] at this

end PlaneWave

section CurlPotential

open Filter Topology Metric MeasureTheory

/-- Product rule for directional derivatives. -/
theorem dd_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : V) :
    dd (fun y => f y * g y) v x = dd f v x * g x + f x * dd g v x := by
  rw [dd_of_hasFDerivAt (hf.hasFDerivAt.fun_mul hg.hasFDerivAt), dd, dd]
  simp; ring

theorem hasFDerivAt_param {G : ST × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (p : ST) (s : ℝ) :
    HasFDerivAt (fun q => G (q, s)) ((fderiv ℝ G (p, s)).comp (ContinuousLinearMap.inl ℝ ST ℝ))
      p :=
  ((hG.differentiable (by norm_num)) (p, s)).hasFDerivAt.comp p (hasFDerivAt_prodMk_left p s)

/-- **Differentiation under the integral sign.** For a `C¹` function `G` on `ST × ℝ`, the map
`p ↦ ∫₀¹ G(p, s) ds` has derivative `∫₀¹ D_p G(p₀, s) ds` at every `p₀`. -/
theorem hasFDerivAt_integral_param {G : ST × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (p0 : ST) :
    HasFDerivAt (fun p => ∫ s in (0 : ℝ)..1, G (p, s))
      (∫ s in (0 : ℝ)..1, (fderiv ℝ G (p0, s)).comp (ContinuousLinearMap.inl ℝ ST ℝ)) p0 := by
  have hcD : Continuous (fun q : ST × ℝ => (fderiv ℝ G q).comp (ContinuousLinearMap.inl ℝ ST ℝ)) :=
    (hG.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hK : IsCompact (closedBall p0 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall p0 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcD.continuousOn
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun p s => G (p, s))
    (F' := fun p s => (fderiv ℝ G (p, s)).comp (ContinuousLinearMap.inl ℝ ST ℝ))
    (bound := fun _ => C) (ε := 1) one_pos
  · exact Eventually.of_forall fun p =>
      (hG.continuous.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
  · exact (hG.continuous.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable _ _
  · exact (hcD.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun s hs p hp => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    exact hC (p, s) ⟨ball_subset_closedBall hp, ⟨hs.1.le, hs.2⟩⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun s _ p _ => hasFDerivAt_param hG p s

/-- For a `C¹` function `G` on `ST × ℝ`:
`D_v (∫₀¹ G(·, s) ds)(p) = ∫₀¹ D_v G(·, s)(p) ds`. -/
theorem dd_integral_param {G : ST × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (v p : ST) :
    dd (fun q => ∫ s in (0 : ℝ)..1, G (q, s)) v p =
      ∫ s in (0 : ℝ)..1, dd (fun q => G (q, s)) v p := by
  have hcD : Continuous (fun s : ℝ => (fderiv ℝ G (p, s)).comp (ContinuousLinearMap.inl ℝ ST ℝ)) :=
    ((hG.continuous_fderiv (by norm_num)).comp
      (Continuous.prodMk continuous_const continuous_id)).clm_comp continuous_const
  rw [dd_of_hasFDerivAt (hasFDerivAt_integral_param hG p),
    ContinuousLinearMap.intervalIntegral_apply (hcD.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [dd_of_hasFDerivAt (hasFDerivAt_param hG p s)]

/-- For a `C¹` function `G` on `ST × ℝ`, the map `s ↦ D_v G(·, s)(p)` is continuous. -/
theorem continuous_dd_param {G : ST × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (v p : ST) :
    Continuous (fun s : ℝ => dd (fun q => G (q, s)) v p) := by
  have e : (fun s : ℝ => dd (fun q => G (q, s)) v p) =
      fun s => (fderiv ℝ G (p, s)) (v, 0) := by
    funext s
    rw [dd_of_hasFDerivAt (hasFDerivAt_param hG p s)]
    rfl
  rw [e]
  exact ((hG.continuous_fderiv (by norm_num)).comp
    (Continuous.prodMk continuous_const continuous_id)).clm_apply continuous_const

/-- The scaling `(t, x) ↦ (t, s x)`. -/
noncomputable def scaleL (s : ℝ) : ST →L[ℝ] ST :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).prod (s • ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))

theorem scaleL_apply (s : ℝ) (p : ST) : scaleL s p = (p.1, s • p.2) := rfl

/-- Cross product in `ℝ³`. -/
def cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The homotopy integrand `s · (V(t, s x) × x)_k`. -/
noncomputable def homI (V : ST → Fin 3 → ℝ) (k : Fin 3) (q : ST × ℝ) : ℝ :=
  q.2 * cross (V (scaleL q.2 q.1)) q.1.2 k

/-- **The radial vector potential** `W(t, x) = ∫₀¹ s V(t, s x) × x ds`. -/
noncomputable def curlPot (V : ST → Fin 3 → ℝ) (p : ST) : Fin 3 → ℝ :=
  fun k => ∫ s in (0 : ℝ)..1, homI V k (p, s)

theorem contDiff_homI {V : ST → Fin 3 → ℝ} (hV : ContDiff ℝ 1 V) (k : Fin 3) :
    ContDiff ℝ 1 (homI V k) := by
  have hφ : ContDiff ℝ 1 (fun q : ST × ℝ => scaleL q.2 q.1) :=
    (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
  have hc : ∀ j, ContDiff ℝ 1 (fun q : ST × ℝ => V (scaleL q.2 q.1) j) :=
    fun j => (comp_contDiff hV j).comp hφ
  have hx : ∀ j, ContDiff ℝ 1 (fun q : ST × ℝ => q.1.2 j) :=
    fun j => (contDiff_apply ℝ ℝ j).comp (contDiff_snd.comp contDiff_fst)
  unfold homI cross
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    exact contDiff_snd.mul (((hc _).mul (hx _)).sub ((hc _).mul (hx _)))

/-- `D_{(0, x)} f = Σ_j x_j ∂_j f`. -/
theorem dd_zero_vec (f : ST → ℝ) (x : Fin 3 → ℝ) (q : ST) :
    dd f ((0 : ℝ), x) q = ∑ j, x j * dx j f q := by
  have hv : (((0 : ℝ), x) : ST) = ∑ j, x j • (((0 : ℝ), (Pi.single j 1 : Fin 3 → ℝ)) : ST) := by
    ext i
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hv, dd, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]; rfl

/-- `∂_j [V_a(t, s x)] = s (∂_j V_a)(t, s x)`. -/
theorem dx_comp_scale {f : ST → ℝ} (hf : Differentiable ℝ f) (s : ℝ) (j : Fin 3) (p : ST) :
    dd (fun q => f (scaleL s q)) ((0 : ℝ), (Pi.single j 1 : Fin 3 → ℝ)) p =
      s * dx j f (scaleL s p) := by
  rw [dd_comp_clm _ (hf _)]
  have : scaleL s (((0 : ℝ), (Pi.single j 1 : Fin 3 → ℝ)) : ST) =
      s • (((0 : ℝ), (Pi.single j 1 : Fin 3 → ℝ)) : ST) := by
    rw [scaleL_apply]; ext <;> simp
  rw [this, dd_smul_dir]; rfl

/-- The spatial derivative of the homotopy integrand of the shape `s (V_a x_b - V_b x_a)`. -/
theorem dd_hom_shape {V : ST → Fin 3 → ℝ} (hV : ∀ i, Differentiable ℝ (fun r => V r i))
    (s : ℝ) (a b j : Fin 3) (p : ST) :
    dd (fun q => s * (V (scaleL s q) a * q.2 b - V (scaleL s q) b * q.2 a))
        ((0 : ℝ), (Pi.single j 1 : Fin 3 → ℝ)) p =
      s * ((s * dx j (fun r => V r a) (scaleL s p) * p.2 b +
          V (scaleL s p) a * (Pi.single j 1 : Fin 3 → ℝ) b) -
        (s * dx j (fun r => V r b) (scaleL s p) * p.2 a +
          V (scaleL s p) b * (Pi.single j 1 : Fin 3 → ℝ) a)) := by
  have hc : ∀ i, Differentiable ℝ (fun q : ST => V (scaleL s q) i) :=
    fun i => (hV i).comp (scaleL s).differentiable
  have hx : ∀ i, Differentiable ℝ (fun q : ST => q.2 i) :=
    fun i => fun q => (hasFDerivAt_snd_apply i q).differentiableAt
  rw [dd_const_mul, dd_sub (((hc a) p).fun_mul ((hx b) p)) (((hc b) p).fun_mul ((hx a) p)),
    dd_mul ((hc a) p) ((hx b) p), dd_mul ((hc b) p) ((hx a) p),
    dx_comp_scale (hV a), dx_comp_scale (hV b), dd_snd_apply, dd_snd_apply]

/-- **The radial derivative.** For `C¹` `f`:
`∫₀¹ (2 s f(t, s x) + s² Σ_j x_j (∂_j f)(t, s x)) ds = f(t, x)`. -/
theorem radial_ftc {f : ST → ℝ} (hf : ContDiff ℝ 1 f) (p : ST) :
    ∫ s in (0 : ℝ)..1, (2 * s * f (scaleL s p) +
      s ^ 2 * ∑ j, p.2 j * dx j f (scaleL s p)) = f p := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => scaleL s p) (((0 : ℝ), p.2) : ST) s := by
    intro s
    have h := (hasDerivAt_const s p.1).prodMk ((hasDerivAt_id s).smul_const p.2)
    simpa [scaleL_apply] using h
  have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 * f (scaleL s p))
      (2 * s * f (scaleL s p) + s ^ 2 * ∑ j, p.2 j * dx j f (scaleL s p)) s := by
    intro s
    have h1 := (hd (scaleL s p)).hasFDerivAt.comp_hasDerivAt s (hpath s)
    have h2 := (hasDerivAt_pow 2 s).mul h1
    convert h2 using 1
    rw [← dd_zero_vec]
    simp [dd]
  have hcont : Continuous (fun s : ℝ => 2 * s * f (scaleL s p) +
      s ^ 2 * ∑ j, p.2 j * dx j f (scaleL s p)) := by
    have hs : Continuous (fun s : ℝ => scaleL s p) :=
      continuous_const.prodMk (continuous_id.smul continuous_const)
    have hdx : ∀ j, Continuous (fun q => dx j f q) := fun j =>
      (contDiff_dd (n := 0) (by simpa using hf) _).continuous
    refine ((continuous_const.mul continuous_id).mul (hf.continuous.comp hs)).add
      ((continuous_id.pow 2).mul (continuous_finset_sum _ fun j _ =>
        continuous_const.mul ((hdx j).comp hs)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
    (hcont.intervalIntegrable _ _)]
  simp [scaleL_apply]

theorem differentiable_curlPot {V : ST → Fin 3 → ℝ} (hV : ContDiff ℝ 1 V) (k : Fin 3) :
    Differentiable ℝ (fun q => curlPot V q k) :=
  fun p => (hasFDerivAt_integral_param (contDiff_homI hV k) p).differentiableAt

theorem dx_curlPot {V : ST → Fin 3 → ℝ} (hV : ContDiff ℝ 1 V) (j k : Fin 3) (p : ST) :
    dx j (fun q => curlPot V q k) p =
      ∫ s in (0 : ℝ)..1, dd (fun q => homI V k (q, s)) ((0 : ℝ), (Pi.single j 1 : Fin 3 → ℝ)) p :=
  dd_integral_param (contDiff_homI hV k) _ p

/-- **Every divergence-free field is a curl.** If `V` is `C¹` on `ℝ × ℝ³` and `div V = 0`
everywhere, then the radial potential `W(t, x) = ∫₀¹ s V(t, s x) × x ds` has differentiable
components and `curl W = V` everywhere. -/
theorem curl_curlPot {V : ST → Fin 3 → ℝ} (hV : ContDiff ℝ 1 V) (hdiv : ∀ p, divF V p = 0) :
    (∀ k, Differentiable ℝ (fun q => curlPot V q k)) ∧ ∀ p, curlF (curlPot V) p = V p := by
  refine ⟨differentiable_curlPot hV, fun p => ?_⟩
  have hVd : ∀ i, Differentiable ℝ (fun r => V r i) :=
    fun i => (comp_contDiff hV i).differentiable (by norm_num)
  have hint : ∀ j k, IntervalIntegrable
      (fun s => dd (fun q => homI V k (q, s)) ((0 : ℝ), (Pi.single j 1 : Fin 3 → ℝ)) p)
      MeasureTheory.volume 0 1 :=
    fun j k => (continuous_dd_param (contDiff_homI hV k) _ p).intervalIntegrable _ _
  ext i
  fin_cases i
  · simp only [curlF, Fin.zero_eta, Matrix.cons_val_zero]
    rw [dx_curlPot hV, dx_curlPot hV, ← intervalIntegral.integral_sub (hint 1 2) (hint 2 1),
      ← radial_ftc (comp_contDiff hV 0) p]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [homI, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [dd_hom_shape hVd, dd_hom_shape hVd]
    have hd := hdiv (scaleL s p)
    simp only [divF] at hd
    simp [Fin.sum_univ_three]
    linear_combination (-(s ^ 2 * p.2 0)) * hd
  · simp only [curlF, Fin.mk_one, Matrix.cons_val_one]
    rw [dx_curlPot hV, dx_curlPot hV, ← intervalIntegral.integral_sub (hint 2 0) (hint 0 2),
      ← radial_ftc (comp_contDiff hV 1) p]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [homI, cross, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [dd_hom_shape hVd, dd_hom_shape hVd]
    have hd := hdiv (scaleL s p)
    simp only [divF] at hd
    simp [Fin.sum_univ_three]
    linear_combination (-(s ^ 2 * p.2 1)) * hd
  · simp only [curlF, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [dx_curlPot hV, dx_curlPot hV, ← intervalIntegral.integral_sub (hint 0 1) (hint 1 0),
      ← radial_ftc (comp_contDiff hV 2) p]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [homI, cross, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [dd_hom_shape hVd, dd_hom_shape hVd]
    have hd := hdiv (scaleL s p)
    simp only [divF] at hd
    simp [Fin.sum_univ_three]
    linear_combination (-(s ^ 2 * p.2 2)) * hd

/-- **The added current is `ε₀ ∂_t E` plus a curl.** Let `μ₀ ≠ 0`, `ε₀ ≠ 0`, let `E`, `B` be
`C²`, let every component of `J` be differentiable, let `K` be `C¹`, let Gauss's law
`div E = ρ / ε₀` and `curl B = μ₀ (J + K)` hold everywhere, and let the continuity equation
`∂_t ρ + div J = 0` hold everywhere. Then `K = ε₀ ∂_t E + curl W` everywhere, where
`W = curlPot (K - ε₀ ∂_t E)` has differentiable components. -/
theorem added_current_curl {E B J K : ST → Fin 3 → ℝ} {ρ : ST → ℝ} {ε0 μ0 : ℝ} (hε : ε0 ≠ 0)
    (hμ : μ0 ≠ 0) (hE : ContDiff ℝ 2 E) (hB : ContDiff ℝ 2 B)
    (hJ : ∀ i, Differentiable ℝ (fun q => J q i)) (hK : ContDiff ℝ 1 K)
    (hG : ∀ p, divF E p = ρ p / ε0) (hA : ∀ p, curlF B p = μ0 • (J p + K p))
    (hcont : ∀ p, dt ρ p + divF J p = 0) :
    (∀ k, Differentiable ℝ (fun q => curlPot (fun r => K r - ε0 • dtF E r) q k)) ∧
      ∀ p, K p = ε0 • dtF E p + curlF (curlPot (fun r => K r - ε0 • dtF E r)) p := by
  have hdtE : ContDiff ℝ 1 (dtF E) :=
    contDiff_pi.2 fun i => contDiff_dt (comp_contDiff hE i)
  have hV : ContDiff ℝ 1 (fun r => K r - ε0 • dtF E r) := hK.sub (hdtE.const_smul ε0)
  have hdiv := (added_current_iff hε hμ hE hB hJ hG hA).1 hcont
  obtain ⟨hd, hc⟩ := curl_curlPot hV hdiv
  refine ⟨hd, fun p => ?_⟩
  rw [hc p]; abel

/-- **Every curl may be added.** Let `μ₀ ≠ 0`, `ε₀ ≠ 0`, let `E`, `B`, `W` be `C²`, let every
component of `J` be differentiable, let Gauss's law `div E = ρ / ε₀` hold everywhere, and let
`curl B = μ₀ (J + K)` with `K = ε₀ ∂_t E + curl W` everywhere. Then `∂_t ρ + div J = 0`
everywhere. -/
theorem added_current_of_curl {E B J K W : ST → Fin 3 → ℝ} {ρ : ST → ℝ} {ε0 μ0 : ℝ}
    (hε : ε0 ≠ 0) (hμ : μ0 ≠ 0) (hE : ContDiff ℝ 2 E) (hB : ContDiff ℝ 2 B)
    (hW : ContDiff ℝ 2 W) (hJ : ∀ i, Differentiable ℝ (fun q => J q i))
    (hG : ∀ p, divF E p = ρ p / ε0) (hA : ∀ p, curlF B p = μ0 • (J p + K p))
    (hKW : ∀ p, K p = ε0 • dtF E p + curlF W p) : ∀ p, dt ρ p + divF J p = 0 := by
  refine (added_current_iff hε hμ hE hB hJ hG hA).2 fun p => ?_
  have e : (fun q => K q - ε0 • dtF E q) = curlF W := by
    funext q; rw [hKW q]; abel
  rw [e]; exact div_curl hW p

end CurlPotential

/-- **E-0018 flagship: Maxwell's displacement current.** For time-dependent fields on
`ℝ × ℝ³` (`ContDiff ℝ 2` where stated):
1. `div curl B = 0` for every `C²` field `B`;
2. if `μ₀ ≠ 0` and `curl B = μ₀ J` everywhere (`B` `C²`), then `div J = 0` everywhere;
3. hence, if the continuity equation `∂_t ρ + div J = 0` holds everywhere and `∂_t ρ ≠ 0`
   somewhere, no `C²` field `B` satisfies `curl B = μ₀ J` (`μ₀ ≠ 0`);
4. the charging source `ρ = t`, `J = (-x₀, 0, 0)` (with `E = (t x₀ / ε₀, 0, 0)`, `B = 0`) satisfies
   continuity with `∂_t ρ = 1`, has no `C²` pre-Maxwell `B`, and satisfies all four Maxwell
   equations with the displacement current (`ε₀ ≠ 0`, `μ₀ ≠ 0`);
5. with Gauss's law `div E = ρ / ε₀` (`ε₀ ≠ 0`, `E` `C²`): `div (ε₀ ∂_t E) = ∂_t ρ`;
6. with Gauss's law and `curl B = μ₀ (J + ε₀ ∂_t E)` (`ε₀, μ₀ ≠ 0`, `E`, `B` `C²`):
   `∂_t ρ + div J = 0` everywhere;
7. (`ε₀, μ₀ ≠ 0`, `E`, `B` `C²`, components of `J` differentiable, Gauss's law) for every field
   `K` with `curl B = μ₀ (J + K)` everywhere, charge conservation holds everywhere iff
   `div (K - ε₀ ∂_t E) = 0` everywhere;
8. in vacuum (`curl E = -∂_t B`, `curl B = μ₀ ε₀ ∂_t E`, `div E = div B = 0`, `ε₀, μ₀ > 0`,
   `E`, `B` `C²`): `∂_t² E_i = c² Δ E_i` and `∂_t² B_i = c² Δ B_i` with `c = 1 / √(μ₀ ε₀)`;
9. (`ε₀, μ₀ > 0`, `c = 1 / √(μ₀ ε₀)`) the travelling wave `E = (0, sin (x₀ - c t), 0)`,
   `B = (0, 0, sin (x₀ - c t) / c)` satisfies the hypotheses of 8 and is not identically zero;
10. every `C¹` field `V` with `div V = 0` everywhere is `curl W` for the radial potential
   `W = curlPot V`, whose components are differentiable;
11. under the hypotheses of 7 with `K` `C¹` and charge conservation everywhere,
   `K = ε₀ ∂_t E + curl W` everywhere with `W = curlPot (K - ε₀ ∂_t E)`, whose components are
   differentiable; conversely, under the hypotheses of 7, if `K = ε₀ ∂_t E + curl W` everywhere for
   a `C²` field `W`, then charge conservation holds everywhere. -/
theorem E0018_maxwell_displacement_current_complete :
    (∀ B : ST → Fin 3 → ℝ, ContDiff ℝ 2 B → ∀ p, divF (curlF B) p = 0) ∧
    (∀ (B J : ST → Fin 3 → ℝ) (μ0 : ℝ), μ0 ≠ 0 → ContDiff ℝ 2 B →
      (∀ p, curlF B p = μ0 • J p) → ∀ p, divF J p = 0) ∧
    (∀ (ρ : ST → ℝ) (J : ST → Fin 3 → ℝ) (μ0 : ℝ), μ0 ≠ 0 → (∀ p, dt ρ p + divF J p = 0) →
      (∃ p, dt ρ p ≠ 0) → ¬ ∃ B : ST → Fin 3 → ℝ, ContDiff ℝ 2 B ∧ ∀ p, curlF B p = μ0 • J p) ∧
    (∀ ε0 μ0 : ℝ, ε0 ≠ 0 → μ0 ≠ 0 →
      (∀ p, dt rhoW p + divF JW p = 0) ∧ (∀ p, dt rhoW p = 1) ∧
      (¬ ∃ B : ST → Fin 3 → ℝ, ContDiff ℝ 2 B ∧ ∀ p, curlF B p = μ0 • JW p) ∧
      ContDiff ℝ 2 (EW ε0) ∧
      (∀ p, divF (EW ε0) p = rhoW p / ε0) ∧
      (∀ p, curlF (fun _ => 0) p = μ0 • (JW p + ε0 • dtF (EW ε0) p)) ∧
      (∀ p, curlF (EW ε0) p = -dtF (fun _ => 0) p) ∧
      (∀ p, divF (fun _ => 0) p = 0)) ∧
    (∀ (E : ST → Fin 3 → ℝ) (ρ : ST → ℝ) (ε0 : ℝ), ε0 ≠ 0 → ContDiff ℝ 2 E →
      (∀ p, divF E p = ρ p / ε0) → ∀ p, divF (fun q => ε0 • dtF E q) p = dt ρ p) ∧
    (∀ (E B J : ST → Fin 3 → ℝ) (ρ : ST → ℝ) (ε0 μ0 : ℝ), ε0 ≠ 0 → μ0 ≠ 0 →
      ContDiff ℝ 2 E → ContDiff ℝ 2 B → (∀ p, divF E p = ρ p / ε0) →
      (∀ p, curlF B p = μ0 • (J p + ε0 • dtF E p)) → ∀ p, dt ρ p + divF J p = 0) ∧
    (∀ (E B J K : ST → Fin 3 → ℝ) (ρ : ST → ℝ) (ε0 μ0 : ℝ), ε0 ≠ 0 → μ0 ≠ 0 →
      ContDiff ℝ 2 E → ContDiff ℝ 2 B → (∀ i, Differentiable ℝ (fun q => J q i)) →
      (∀ p, divF E p = ρ p / ε0) → (∀ p, curlF B p = μ0 • (J p + K p)) →
      ((∀ p, dt ρ p + divF J p = 0) ↔ ∀ p, divF (fun q => K q - ε0 • dtF E q) p = 0)) ∧
    (∀ (E B : ST → Fin 3 → ℝ) (ε0 μ0 : ℝ), 0 < ε0 → 0 < μ0 → ContDiff ℝ 2 E →
      ContDiff ℝ 2 B → (∀ p, curlF E p = -dtF B p) → (∀ p, curlF B p = (μ0 * ε0) • dtF E p) →
      (∀ p, divF E p = 0) → (∀ p, divF B p = 0) → ∀ p i,
      dt (fun q => dt (fun q' => E q' i) q) p =
          (1 / Real.sqrt (μ0 * ε0)) ^ 2 * lap (fun q => E q i) p ∧
        dt (fun q => dt (fun q' => B q' i) q) p =
          (1 / Real.sqrt (μ0 * ε0)) ^ 2 * lap (fun q => B q i) p) ∧
    (∀ ε0 μ0 : ℝ, 0 < ε0 → 0 < μ0 →
      let c := 1 / Real.sqrt (μ0 * ε0)
      ContDiff ℝ 2 (Ewave c) ∧ ContDiff ℝ 2 (Bwave c) ∧
      (∀ p, curlF (Ewave c) p = -dtF (Bwave c) p) ∧
      (∀ p, curlF (Bwave c) p = (μ0 * ε0) • dtF (Ewave c) p) ∧
      (∀ p, divF (Ewave c) p = 0) ∧ (∀ p, divF (Bwave c) p = 0) ∧ ∃ p, Ewave c p ≠ 0) ∧
    (∀ V : ST → Fin 3 → ℝ, ContDiff ℝ 1 V → (∀ p, divF V p = 0) →
      (∀ k, Differentiable ℝ (fun q => curlPot V q k)) ∧ ∀ p, curlF (curlPot V) p = V p) ∧
    (∀ (E B J K : ST → Fin 3 → ℝ) (ρ : ST → ℝ) (ε0 μ0 : ℝ), ε0 ≠ 0 → μ0 ≠ 0 →
      ContDiff ℝ 2 E → ContDiff ℝ 2 B → (∀ i, Differentiable ℝ (fun q => J q i)) →
      ContDiff ℝ 1 K → (∀ p, divF E p = ρ p / ε0) → (∀ p, curlF B p = μ0 • (J p + K p)) →
      (∀ p, dt ρ p + divF J p = 0) →
      (∀ k, Differentiable ℝ (fun q => curlPot (fun r => K r - ε0 • dtF E r) q k)) ∧
        ∀ p, K p = ε0 • dtF E p + curlF (curlPot (fun r => K r - ε0 • dtF E r)) p) ∧
    (∀ (E B J K W : ST → Fin 3 → ℝ) (ρ : ST → ℝ) (ε0 μ0 : ℝ), ε0 ≠ 0 → μ0 ≠ 0 →
      ContDiff ℝ 2 E → ContDiff ℝ 2 B → ContDiff ℝ 2 W →
      (∀ i, Differentiable ℝ (fun q => J q i)) → (∀ p, divF E p = ρ p / ε0) →
      (∀ p, curlF B p = μ0 • (J p + K p)) → (∀ p, K p = ε0 • dtF E p + curlF W p) →
      ∀ p, dt ρ p + divF J p = 0) :=
  ⟨fun _ hB p => div_curl hB p,
   fun _ _ _ hμ hB hA p => ampere_div_free hμ hB hA p,
   fun _ _ _ hμ hc hne => pre_maxwell_inconsistent hμ hc hne,
   fun _ _ hε hμ => charging_witness hε hμ,
   fun _ _ _ hε hE hG p => div_displacement hε hE hG p,
   fun _ _ _ _ _ _ hε hμ hE hB hG hA p => continuity_of_maxwell hε hμ hE hB hG hA p,
   fun _ _ _ _ _ _ _ hε hμ hE hB hJ hG hA => added_current_iff hε hμ hE hB hJ hG hA,
   fun _ _ _ _ hε hμ hE hB hF hA hdE hdB p i => vacuum_wave hε hμ hE hB hF hA hdE hdB p i,
   fun _ _ hε hμ => plane_wave_solves hε hμ,
   fun _ hV hdiv => curl_curlPot hV hdiv,
   fun _ _ _ _ _ _ _ hε hμ hE hB hJ hK hG hA hc => added_current_curl hε hμ hE hB hJ hK hG hA hc,
   fun _ _ _ _ _ _ _ _ hε hμ hE hB hW hJ hG hA hKW =>
     added_current_of_curl hε hμ hE hB hW hJ hG hA hKW⟩

end W23E0018

namespace W23E0088

/-!
# E-0088: Maxwell's equations as `∂_μ F^{μν} = μ₀ J^ν` with the Bianchi identity

Catalog statement: "Derive Maxwell's equations as ∂_μF^μν = μ₀J^ν together with the Bianchi
identity, with the four-current as source."

Setting. Points `X` of `ℝ⁴` with `x⁰ = c t`; `toST c X = (x⁰ / c, x¹, x², x³)` maps them to the
points `(t, x)` of section `W23E0018`, and `fromST` is its inverse for `c ≠ 0`. `pd f μ X` is the
partial derivative `∂_μ f(X)`. From fields `E(t, x)`, `B(t, x)`: `FU` is `F^{μν}` with
`F^{0i} = -E_i / c`, `F^{ij} = -ε_{ijk} B_k`; `FD` is `F_{μν}` (`Fdn = η Fup η`,
`η = diag(1, -1, -1, -1)`); `JU` is `J^ν = (c ρ, J)`.

Proved:
* `∂_μ F^{μν} = μ₀ J^ν` for all `ν` iff Gauss's law and the Ampère-Maxwell law, when
  `μ₀ ε₀ c² = 1` (`inhomogeneous_iff`);
* the Bianchi identity `∂_λ F_{μν} + ∂_μ F_{νλ} + ∂_ν F_{λμ} = 0` iff `div B = 0` and Faraday's
  law (`bianchi_iff`);
* `∂_ν ∂_μ F^{μν} = 0` for every `C²` antisymmetric family (`div_divT`), so the covariant
  equations force `∂_ν J^ν = 0` and the continuity equation (`covariant_charge_conservation`,
  `four_div_JU`);
* Lorentz covariance: for `Λᵀ η Λ = η` the transformed fields `Λ F Λᵀ` and `Λ J`, evaluated at
  `Λ⁻¹ x`, satisfy the inhomogeneous equations and the Bianchi identity whenever the original
  fields do (`lorentz_covariance`; `divT_tUp` uses only `Λ⁻¹ Λ = 1`); boosts are Lorentz
  matrices (`boost_isLorentz`, `lorentz_factor`).

Flagship: `E0088_covariant_maxwell_equations_complete`.
-/

open W23Calc W23E0018

/-- Points `X = (x⁰, x¹, x², x³)` of `ℝ⁴`, with `x⁰ = c t`. -/
abbrev R4 := Fin 4 → ℝ

/-- Partial derivative `∂_μ f (X) = Df(X) e_μ` on `ℝ⁴`. -/
noncomputable def pd (f : R4 → ℝ) (μ : Fin 4) (X : R4) : ℝ := dd f (Pi.single μ 1) X

/-- `Df(X) w = Σ_μ w_μ ∂_μ f(X)`. -/
theorem dd_eq_sum_pd (f : R4 → ℝ) (w X : R4) : dd f w X = ∑ μ, w μ * pd f μ X := by
  have hw : w = ∑ μ, w μ • (Pi.single μ (1 : ℝ) : R4) := by
    ext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp [dd, map_sum, map_smul, pd]

/-- The coordinate change `X ↦ (t, x) = (x⁰ / c, x¹, x², x³)`. -/
noncomputable def toST (c : ℝ) : R4 →L[ℝ] ST :=
  (c⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).prod
    (ContinuousLinearMap.pi fun i : Fin 3 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ)

theorem toST_apply (c : ℝ) (X : R4) : toST c X = (c⁻¹ * X 0, fun i => X i.succ) := rfl

/-- The inverse coordinate change `(t, x) ↦ (c t, x¹, x², x³)`. -/
def fromST (c : ℝ) (p : ST) : R4 := Fin.cons (c * p.1) p.2

theorem toST_fromST {c : ℝ} (hc : c ≠ 0) (p : ST) : toST c (fromST c p) = p := by
  rw [toST_apply]; simp [fromST, hc]

theorem toST_single_zero (c : ℝ) : toST c (Pi.single 0 1) = c⁻¹ • ((1 : ℝ), (0 : Fin 3 → ℝ)) := by
  rw [toST_apply]; ext <;> simp

theorem toST_single_succ (c : ℝ) (i : Fin 3) :
    toST c (Pi.single i.succ 1) = ((0 : ℝ), (Pi.single i 1 : Fin 3 → ℝ)) := by
  rw [toST_apply]; ext j
  · simp
  · simp [Pi.single_apply, Fin.succ_inj]

/-- **Chain rule for `x⁰ = c t`:** `∂_0 (f ∘ toST) = c⁻¹ ∂_t f`. -/
theorem pd_toST_zero (c : ℝ) {f : ST → ℝ} (hf : Differentiable ℝ f) (X : R4) :
    pd (fun Y => f (toST c Y)) 0 X = c⁻¹ * dt f (toST c X) := by
  rw [pd, dd_comp_clm _ (hf _), toST_single_zero, dd_smul_dir]; rfl

/-- **Chain rule:** `∂_{i+1} (f ∘ toST) = ∂_i f`. -/
theorem pd_toST_succ (c : ℝ) {f : ST → ℝ} (hf : Differentiable ℝ f) (i : Fin 3) (X : R4) :
    pd (fun Y => f (toST c Y)) i.succ X = dx i f (toST c X) := by
  rw [pd, dd_comp_clm _ (hf _), toST_single_succ]; rfl

/-- Contravariant field strength `F^{μν}` built from `E`, `B` (signature `(+,-,-,-)`,
`x⁰ = c t`): `F^{0i} = -E_i / c`, `F^{i0} = E_i / c`, `F^{ij} = -ε_{ijk} B_k`. -/
noncomputable def Fup (c : ℝ) (e b : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -e 0 / c, -e 1 / c, -e 2 / c;
     e 0 / c, 0, -b 2, b 1;
     e 1 / c, b 2, 0, -b 0;
     e 2 / c, -b 1, b 0, 0]

/-- The Minkowski metric `η = diag(1, -1, -1, -1)`. -/
def eta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]

/-- Covariant field strength `F_{μν}`: `F_{0i} = E_i / c`, `F_{i0} = -E_i / c`,
`F_{ij} = -ε_{ijk} B_k`. -/
noncomputable def Fdn (c : ℝ) (e b : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, e 0 / c, e 1 / c, e 2 / c;
     -e 0 / c, 0, -b 2, b 1;
     -e 1 / c, b 2, 0, -b 0;
     -e 2 / c, -b 1, b 0, 0]

/-- `F_{μν} = η_{μα} η_{νβ} F^{αβ}`, i.e. `Fdn = η Fup η`. -/
theorem Fdn_eq_lower (c : ℝ) (e b : Fin 3 → ℝ) : Fdn c e b = eta * Fup c e b * eta := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [Fdn, Fup, eta, Matrix.mul_apply, Matrix.diagonal, neg_div]

theorem Fup_antisymm (c : ℝ) (e b : Fin 3 → ℝ) (μ ν : Fin 4) : Fup c e b ν μ = -Fup c e b μ ν := by
  fin_cases μ <;> fin_cases ν <;> simp [Fup] <;> ring

theorem Fdn_antisymm (c : ℝ) (e b : Fin 3 → ℝ) (μ ν : Fin 4) : Fdn c e b ν μ = -Fdn c e b μ ν := by
  fin_cases μ <;> fin_cases ν <;> simp [Fdn] <;> ring

/-- The field `F^{μν}(X)` on `ℝ⁴` built from fields `E(t, x)`, `B(t, x)`. -/
noncomputable def FU (c : ℝ) (E B : ST → Fin 3 → ℝ) (μ ν : Fin 4) (X : R4) : ℝ :=
  Fup c (E (toST c X)) (B (toST c X)) μ ν

/-- The field `F_{μν}(X)` on `ℝ⁴`. -/
noncomputable def FD (c : ℝ) (E B : ST → Fin 3 → ℝ) (μ ν : Fin 4) (X : R4) : ℝ :=
  Fdn c (E (toST c X)) (B (toST c X)) μ ν

/-- The four-current `J^ν = (c ρ, J)` on `ℝ⁴`. -/
noncomputable def JU (c : ℝ) (ρ : ST → ℝ) (J : ST → Fin 3 → ℝ) (ν : Fin 4) (X : R4) : ℝ :=
  ![c * ρ (toST c X), J (toST c X) 0, J (toST c X) 1, J (toST c X) 2] ν

/-- Derivatives pass through the linear assembly of `F^{μν}` from `E`, `B`. -/
theorem pd_FU (c : ℝ) (E B : ST → Fin 3 → ℝ) (μ ν l : Fin 4) (X : R4) :
    pd (fun Y => FU c E B μ ν Y) l X = Fup c (fun i => pd (fun Y => E (toST c Y) i) l X)
      (fun i => pd (fun Y => B (toST c Y) i) l X) μ ν := by
  fin_cases μ <;> fin_cases ν <;> simp [FU, Fup, pd, dd_neg, dd_div_const, dd_const]

theorem pd_FD (c : ℝ) (E B : ST → Fin 3 → ℝ) (μ ν l : Fin 4) (X : R4) :
    pd (fun Y => FD c E B μ ν Y) l X = Fdn c (fun i => pd (fun Y => E (toST c Y) i) l X)
      (fun i => pd (fun Y => B (toST c Y) i) l X) μ ν := by
  fin_cases μ <;> fin_cases ν <;> simp [FD, Fdn, pd, dd_neg, dd_div_const, dd_const]

section ChainComponents

variable (c : ℝ) {F : ST → Fin 3 → ℝ} (hF : ∀ i, Differentiable ℝ (fun p => F p i))
include hF

theorem pdF0 (i : Fin 3) (X : R4) :
    pd (fun Y => F (toST c Y) i) 0 X = c⁻¹ * dt (fun p => F p i) (toST c X) :=
  pd_toST_zero c (hF i) X

theorem pdF1 (i : Fin 3) (X : R4) :
    pd (fun Y => F (toST c Y) i) 1 X = dx 0 (fun p => F p i) (toST c X) :=
  pd_toST_succ c (hF i) 0 X

theorem pdF2 (i : Fin 3) (X : R4) :
    pd (fun Y => F (toST c Y) i) 2 X = dx 1 (fun p => F p i) (toST c X) :=
  pd_toST_succ c (hF i) 1 X

theorem pdF3 (i : Fin 3) (X : R4) :
    pd (fun Y => F (toST c Y) i) 3 X = dx 2 (fun p => F p i) (toST c X) :=
  pd_toST_succ c (hF i) 2 X

end ChainComponents

/-- `∂_μ F^{μ0} = c⁻¹ div E` (fields with differentiable components). -/
theorem divFU_zero (c : ℝ) {E B : ST → Fin 3 → ℝ} (hE : ∀ i, Differentiable ℝ (fun p => E p i))
    (X : R4) : ∑ μ, pd (fun Y => FU c E B μ 0 Y) μ X = c⁻¹ * divF E (toST c X) := by
  simp [pd_FU, Fin.sum_univ_four, Fup, pdF0 c hE, pdF1 c hE, pdF2 c hE, pdF3 c hE, divF]
  ring

/-- `∂_μ F^{μ,i+1} = (curl B)_i - c⁻² ∂_t E_i` (fields with differentiable components). -/
theorem divFU_succ (c : ℝ) {E B : ST → Fin 3 → ℝ} (hE : ∀ i, Differentiable ℝ (fun p => E p i))
    (hB : ∀ i, Differentiable ℝ (fun p => B p i)) (i : Fin 3) (X : R4) :
    ∑ μ, pd (fun Y => FU c E B μ i.succ Y) μ X =
      curlF B (toST c X) i - c⁻¹ * c⁻¹ * dt (fun q => E q i) (toST c X) := by
  fin_cases i <;>
    simp [pd_FU, Fin.sum_univ_four, Fup, pdF0 c hE, pdF1 c hE, pdF2 c hE, pdF3 c hE,
      pdF0 c hB, pdF1 c hB, pdF2 c hB, pdF3 c hB, curlF] <;> ring

theorem JU_zero (c : ℝ) (ρ : ST → ℝ) (J : ST → Fin 3 → ℝ) (X : R4) :
    JU c ρ J 0 X = c * ρ (toST c X) := rfl

theorem JU_succ (c : ℝ) (ρ : ST → ℝ) (J : ST → Fin 3 → ℝ) (i : Fin 3) (X : R4) :
    JU c ρ J i.succ X = J (toST c X) i := by
  fin_cases i <;> rfl

/-- **Inhomogeneous Maxwell equations, covariant form.** Let `c ≠ 0` and `μ₀ ε₀ c² = 1`, and
let every component of `E` and `B` be differentiable. Then `∂_μ F^{μν} = μ₀ J^ν` holds for all
`ν` at every point of `ℝ⁴` if and only if Gauss's law
`div E = ρ / ε₀` and the Ampère-Maxwell law `curl B - (1/c²) ∂_t E = μ₀ J` hold at every point
`(t, x)`. -/
theorem inhomogeneous_iff {c μ0 ε0 : ℝ} (hc : c ≠ 0) (hrel : μ0 * ε0 * c ^ 2 = 1)
    {E B J : ST → Fin 3 → ℝ} {ρ : ST → ℝ}
    (hE : ∀ i, Differentiable ℝ (fun p => E p i)) (hB : ∀ i, Differentiable ℝ (fun p => B p i)) :
    (∀ ν X, ∑ μ, pd (fun Y => FU c E B μ ν Y) μ X = μ0 * JU c ρ J ν X) ↔
      (∀ p, divF E p = ρ p / ε0) ∧
      ∀ p i, curlF B p i - (1 / c ^ 2) * dtF E p i = μ0 * J p i := by
  have hε : ε0 ≠ 0 := by rintro rfl; simp at hrel
  constructor
  · intro h
    refine ⟨fun p => ?_, fun p i => ?_⟩
    · have h0 := h 0 (fromST c p)
      rw [divFU_zero c hE, JU_zero, toST_fromST hc] at h0
      field_simp at h0
      field_simp
      linear_combination ε0 * h0 + ρ p * hrel
    · have h1 := h i.succ (fromST c p)
      rw [divFU_succ c hE hB, JU_succ, toST_fromST hc] at h1
      rw [← h1]; simp only [dtF]; ring
  · rintro ⟨hG, hA⟩ ν X
    refine Fin.cases ?_ (fun i => ?_) ν
    · rw [divFU_zero c hE, JU_zero, hG]
      field_simp
      linear_combination (-(ρ (toST c X))) * hrel
    · rw [divFU_succ c hE hB, JU_succ, ← hA]; simp only [dtF]; ring

/-- **Homogeneous Maxwell equations, covariant form (Bianchi identity).** Let `c ≠ 0` and let
every component of `E` and `B` be differentiable. Then
`∂_λ F_{μν} + ∂_μ F_{νλ} + ∂_ν F_{λμ} = 0` for all `λ, μ, ν` at every point of `ℝ⁴` if and only
if `div B = 0` and Faraday's law `curl E + ∂_t B = 0` hold at every point `(t, x)`. -/
theorem bianchi_iff {c : ℝ} (hc : c ≠ 0) {E B : ST → Fin 3 → ℝ}
    (hE : ∀ i, Differentiable ℝ (fun p => E p i)) (hB : ∀ i, Differentiable ℝ (fun p => B p i)) :
    (∀ l m n X, pd (fun Y => FD c E B m n Y) l X + pd (fun Y => FD c E B n l Y) m X +
        pd (fun Y => FD c E B l m Y) n X = 0) ↔
      (∀ p, divF B p = 0) ∧ ∀ p i, curlF E p i + dtF B p i = 0 := by
  constructor
  · intro h
    refine ⟨fun p => ?_, fun p i => ?_⟩
    · have h1 := h 1 2 3 (fromST c p)
      simp [pd_FD, Fdn, pdF1 c hE, pdF2 c hE, pdF3 c hE, pdF1 c hB, pdF2 c hB, pdF3 c hB,
          toST_fromST hc] at h1
      simp only [divF]; linarith
    · fin_cases i
      · have h1 := h 0 2 3 (fromST c p)
        simp [pd_FD, Fdn, pdF0 c hE, pdF2 c hE, pdF3 c hE, pdF0 c hB, pdF2 c hB, pdF3 c hB,
          toST_fromST hc] at h1
        field_simp at h1
        simp [curlF, dtF]; linarith
      · have h1 := h 0 3 1 (fromST c p)
        simp [pd_FD, Fdn, pdF0 c hE, pdF1 c hE, pdF3 c hE, pdF0 c hB, pdF1 c hB, pdF3 c hB,
          toST_fromST hc] at h1
        field_simp at h1
        simp [curlF, dtF]; linarith
      · have h1 := h 0 1 2 (fromST c p)
        simp [pd_FD, Fdn, pdF0 c hE, pdF1 c hE, pdF2 c hE, pdF0 c hB, pdF1 c hB, pdF2 c hB,
          toST_fromST hc] at h1
        field_simp at h1
        simp [curlF, dtF]; linarith
  · rintro ⟨hdB, hF⟩ l m n X
    have d := hdB (toST c X)
    have f0 := hF (toST c X) 0
    have f1 := hF (toST c X) 1
    have f2 := hF (toST c X) 2
    simp only [divF] at d
    simp [curlF, dtF] at f0 f1 f2
    have s0 : dt (fun q => B q 0) (toST c X) =
        -(dx 1 (fun q => E q 2) (toST c X) - dx 2 (fun q => E q 1) (toST c X)) := by linarith
    have s1 : dt (fun q => B q 1) (toST c X) =
        -(dx 2 (fun q => E q 0) (toST c X) - dx 0 (fun q => E q 2) (toST c X)) := by linarith
    have s2 : dt (fun q => B q 2) (toST c X) =
        -(dx 0 (fun q => E q 1) (toST c X) - dx 1 (fun q => E q 0) (toST c X)) := by linarith
    have s3 : dx 0 (fun q => B q 0) (toST c X) =
        -(dx 1 (fun q => B q 1) (toST c X) + dx 2 (fun q => B q 2) (toST c X)) := by linarith
    fin_cases l <;> fin_cases m <;> fin_cases n <;>
      simp [pd_FD, Fdn, pdF0 c hE, pdF1 c hE, pdF2 c hE, pdF3 c hE, pdF0 c hB, pdF1 c hB,
        pdF2 c hB, pdF3 c hB] <;> (try simp only [s0, s1, s2, s3]) <;> ring

section ChargeConservation

/-- Divergence `(div F)^ν = ∂_μ F^{μν}` of a family of functions `F^{μν}` on `ℝ⁴`. -/
noncomputable def divT (F : Fin 4 → Fin 4 → R4 → ℝ) (ν : Fin 4) (X : R4) : ℝ :=
  ∑ μ, pd (F μ ν) μ X

theorem differentiable_pd {f : R4 → ℝ} (hf : ContDiff ℝ 2 f) (μ : Fin 4) :
    Differentiable ℝ (fun X => pd f μ X) := differentiable_dd hf _

theorem pd_pd_comm {f : R4 → ℝ} (hf : ContDiff ℝ 2 f) (μ ν : Fin 4) (X : R4) :
    pd (fun Y => pd f ν Y) μ X = pd (fun Y => pd f μ Y) ν X := dd_comm hf _ _ X

theorem pd_neg (f : R4 → ℝ) (μ : Fin 4) (X : R4) : pd (fun Y => -f Y) μ X = -pd f μ X :=
  dd_neg f _ X

/-- **Covariant charge conservation.** For every family of `C²` functions `F^{μν}` on `ℝ⁴` with
`F^{νμ} = -F^{μν}`, `∂_ν ∂_μ F^{μν} = 0` (summed over `μ` and `ν`) at every point. -/
theorem div_divT {F : Fin 4 → Fin 4 → R4 → ℝ} (hF : ∀ μ ν, ContDiff ℝ 2 (F μ ν))
    (hA : ∀ μ ν X, F ν μ X = -F μ ν X) (X : R4) :
    ∑ ν, pd (fun Y => divT F ν Y) ν X = 0 := by
  have hsum : ∀ ν, pd (fun Y => divT F ν Y) ν X = ∑ μ, pd (fun Y => pd (F μ ν) μ Y) ν X :=
    fun ν => dd_sum _ (fun μ _ => (differentiable_pd (hF μ ν) μ) X) _
  simp only [hsum]
  set T : Fin 4 → Fin 4 → ℝ := fun μ ν => pd (fun Y => pd (F μ ν) μ Y) ν X with hTdef
  have hT : ∀ μ ν, T μ ν = -T ν μ := by
    intro μ ν
    simp only [hTdef]
    have e : (fun Y => pd (F ν μ) ν Y) = fun Y => -pd (F μ ν) ν Y := by
      funext Y
      rw [show F ν μ = fun Z => -F μ ν Z from funext (hA μ ν), pd_neg]
    rw [e, pd_neg, pd_pd_comm (hF μ ν), neg_neg]
  have key : ∑ ν, ∑ μ, T μ ν = -∑ ν, ∑ μ, T μ ν := by
    calc ∑ ν, ∑ μ, T μ ν = ∑ ν, ∑ μ, -T ν μ :=
          Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => hT μ ν
      _ = -∑ ν, ∑ μ, T ν μ := by simp [Finset.sum_neg_distrib]
      _ = -∑ ν, ∑ μ, T μ ν := by rw [Finset.sum_comm]
  linarith

theorem contDiff_FU {c : ℝ} {E B : ST → Fin 3 → ℝ} (hE : ContDiff ℝ 2 E) (hB : ContDiff ℝ 2 B)
    (μ ν : Fin 4) : ContDiff ℝ 2 (FU c E B μ ν) := by
  have hEc : ∀ i, ContDiff ℝ 2 (fun X => E (toST c X) i) :=
    fun i => (comp_contDiff hE i).comp (toST c).contDiff
  have hBc : ∀ i, ContDiff ℝ 2 (fun X => B (toST c X) i) :=
    fun i => (comp_contDiff hB i).comp (toST c).contDiff
  have hEn : ∀ i, ContDiff ℝ 2 (fun X => -E (toST c X) i / c) :=
    fun i => (hEc i).neg.div_const c
  have hEp : ∀ i, ContDiff ℝ 2 (fun X => E (toST c X) i / c) := fun i => (hEc i).div_const c
  have hBn : ∀ i, ContDiff ℝ 2 (fun X => -B (toST c X) i) := fun i => (hBc i).neg
  unfold FU
  fin_cases μ <;> fin_cases ν <;> simp [Fup] <;>
    (first | exact contDiff_const | exact hEn _ | exact hEp _ | exact hBn _ | exact hBc _)

theorem FU_antisymm (c : ℝ) (E B : ST → Fin 3 → ℝ) (μ ν : Fin 4) (X : R4) :
    FU c E B ν μ X = -FU c E B μ ν X := Fup_antisymm c _ _ μ ν

/-- **Four-divergence of the four-current.** If `ρ` and the components of `J` are differentiable
and `c ≠ 0`, then `∂_ν J^ν = ∂_t ρ + div J` at the corresponding point. -/
theorem four_div_JU {c : ℝ} (hc : c ≠ 0) {ρ : ST → ℝ} {J : ST → Fin 3 → ℝ}
    (hρ : Differentiable ℝ ρ) (hJ : ∀ i, Differentiable ℝ (fun p => J p i)) (X : R4) :
    ∑ ν, pd (fun Y => JU c ρ J ν Y) ν X = dt ρ (toST c X) + divF J (toST c X) := by
  have h0 : pd (fun Y => JU c ρ J 0 Y) 0 X = dt ρ (toST c X) := by
    simp only [JU_zero]
    rw [pd, dd_const_mul, ← pd, pd_toST_zero c hρ, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  simp only [Fin.sum_univ_four, h0]
  simp [JU, pdF1 c hJ, pdF2 c hJ, pdF3 c hJ, divF]
  ring

/-- **Charge conservation is automatic in the covariant equations.** Let `c ≠ 0`, `μ₀ ≠ 0`, let
`E`, `B` be `C²`, and let `∂_μ F^{μν} = μ₀ J^ν` hold for all `ν` everywhere on `ℝ⁴`. Then
`∂_ν J^ν = 0` everywhere on `ℝ⁴`, and the continuity equation `∂_t ρ + div J = 0` holds at
every point `(t, x)`. -/
theorem covariant_charge_conservation {c μ0 : ℝ} (hc : c ≠ 0) (hμ : μ0 ≠ 0)
    {E B J : ST → Fin 3 → ℝ} {ρ : ST → ℝ} (hE : ContDiff ℝ 2 E) (hB : ContDiff ℝ 2 B)
    (h : ∀ ν X, ∑ μ, pd (fun Y => FU c E B μ ν Y) μ X = μ0 * JU c ρ J ν X) :
    (∀ X, ∑ ν, pd (fun Y => JU c ρ J ν Y) ν X = 0) ∧ ∀ p, dt ρ p + divF J p = 0 := by
  constructor
  · intro X
    have hJ : ∀ ν, (fun Y => JU c ρ J ν Y) = fun Y => μ0⁻¹ * divT (FU c E B) ν Y := by
      intro ν; funext Y
      simp only [divT]
      rw [h ν Y, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
    simp only [hJ]
    simp only [pd, dd_const_mul]
    rw [← Finset.mul_sum]
    have := div_divT (fun μ ν => contDiff_FU (c := c) hE hB μ ν)
      (fun μ ν Y => FU_antisymm c E B μ ν Y) X
    simp only [pd] at this
    rw [this, mul_zero]
  · have hrel : μ0 * (1 / (μ0 * c ^ 2)) * c ^ 2 = 1 := by field_simp
    have hEd : ∀ i, Differentiable ℝ (fun p => E p i) :=
      fun i => (comp_contDiff hE i).differentiable (by norm_num)
    have hBd : ∀ i, Differentiable ℝ (fun p => B p i) :=
      fun i => (comp_contDiff hB i).differentiable (by norm_num)
    obtain ⟨hG, hA⟩ := (inhomogeneous_iff hc hrel hEd hBd).1 h
    have hε : (1 / (μ0 * c ^ 2)) ≠ 0 := by
      have : μ0 * c ^ 2 ≠ 0 := mul_ne_zero hμ (pow_ne_zero 2 hc)
      exact one_div_ne_zero this
    refine continuity_of_maxwell hε hμ hE hB hG (fun p => ?_)
    ext i
    have := hA p i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    field_simp at this
    linarith

end ChargeConservation

section Lorentz

open scoped Matrix

/-- `Λ` is a Lorentz matrix (`Λ ∈ O(1,3)`): `Λᵀ η Λ = η`. -/
def IsLorentz (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop := Λᵀ * eta * Λ = eta

theorem eta_mul_eta : eta * eta = 1 := by
  rw [eta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; fin_cases i <;> simp

theorem eta_transpose : etaᵀ = eta := Matrix.diagonal_transpose _

theorem IsLorentz.left_inv {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ) :
    eta * Λᵀ * eta * Λ = 1 := by
  calc eta * Λᵀ * eta * Λ = eta * (Λᵀ * eta * Λ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h, eta_mul_eta]

theorem IsLorentz.inv_eq {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ) :
    Λ⁻¹ = eta * Λᵀ * eta := Matrix.inv_eq_left_inv h.left_inv

theorem IsLorentz.inv_mul {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ) : Λ⁻¹ * Λ = 1 := by
  rw [h.inv_eq]; exact h.left_inv

/-- For a Lorentz matrix, `(Λ⁻¹)ᵀ η = η Λ`. -/
theorem IsLorentz.transpose_inv_mul_eta {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ) :
    (Λ⁻¹)ᵀ * eta = eta * Λ := by
  rw [h.inv_eq, Matrix.transpose_mul, Matrix.transpose_mul, eta_transpose,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc, eta_mul_eta, Matrix.mul_one]

/-- The map `x ↦ M x` as a continuous linear map of `ℝ⁴`. -/
noncomputable def mvL (M : Matrix (Fin 4) (Fin 4) ℝ) : R4 →L[ℝ] R4 :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' M)

theorem mvL_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (x : R4) : mvL M x = M *ᵥ x := by
  simp [mvL]

/-- **Chain rule for a linear change of coordinates:**
`∂_μ [f(M x)] = Σ_γ M_{γμ} (∂_γ f)(M x)`. -/
theorem pd_comp_mulVec {f : R4 → ℝ} (M : Matrix (Fin 4) (Fin 4) ℝ) {x : R4}
    (hf : DifferentiableAt ℝ f (M *ᵥ x)) (μ : Fin 4) :
    pd (fun y => f (M *ᵥ y)) μ x = ∑ γ, M γ μ * pd f γ (M *ᵥ x) := by
  have h := dd_comp_clm (mvL M) (f := f) (x := x) (by rwa [mvL_apply]) (Pi.single μ 1)
  simp only [mvL_apply] at h
  rw [pd, h, dd_eq_sum_pd, Matrix.mulVec_single_one]
  simp [Matrix.col_apply]

/-- Derivative of a double sum with constant coefficients. -/
theorem pd_double_sum {g : Fin 4 → Fin 4 → R4 → ℝ} (a : Fin 4 → Fin 4 → ℝ) {x : R4}
    (hg : ∀ α β, DifferentiableAt ℝ (g α β) x) (μ : Fin 4) :
    pd (fun y => ∑ α, ∑ β, a α β * g α β y) μ x = ∑ α, ∑ β, a α β * pd (g α β) μ x := by
  rw [pd, dd_sum _ (fun α _ => DifferentiableAt.fun_sum fun β _ => (hg α β).const_mul _)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [dd_sum _ (fun β _ => (hg α β).const_mul _)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [dd_const_mul]; rfl

/-- The transformed contravariant field `F'^{μν}(x) = Λ^μ_α Λ^ν_β F^{αβ}(Λ⁻¹ x)`. -/
noncomputable def tUp (Λ : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → R4 → ℝ)
    (μ ν : Fin 4) (x : R4) : ℝ :=
  ∑ α, ∑ β, Λ μ α * Λ ν β * F α β (Λ⁻¹ *ᵥ x)

/-- The transformed four-vector field `J'^ν(x) = Λ^ν_β J^β(Λ⁻¹ x)`. -/
noncomputable def tVec (Λ : Matrix (Fin 4) (Fin 4) ℝ) (J : Fin 4 → R4 → ℝ) (ν : Fin 4)
    (x : R4) : ℝ :=
  ∑ β, Λ ν β * J β (Λ⁻¹ *ᵥ x)

/-- Lowering both indices with `η`: `F_{μν} = η_{μα} η_{νβ} F^{αβ}`. -/
noncomputable def lowT (F : Fin 4 → Fin 4 → R4 → ℝ) (μ ν : Fin 4) (x : R4) : ℝ :=
  ∑ α, ∑ β, eta μ α * eta ν β * F α β x

/-- Pull-back of a covariant two-index field along `x ↦ M x`:
`G'_{μν}(x) = M_{γμ} M_{δν} G_{γδ}(M x)`. -/
noncomputable def tDn (M : Matrix (Fin 4) (Fin 4) ℝ) (G : Fin 4 → Fin 4 → R4 → ℝ) (μ ν : Fin 4)
    (x : R4) : ℝ :=
  ∑ γ, ∑ δ, M γ μ * M δ ν * G γ δ (M *ᵥ x)

/-- The cyclic sum `∂_λ G_{μν} + ∂_μ G_{νλ} + ∂_ν G_{λμ}`. -/
noncomputable def bianchiT (G : Fin 4 → Fin 4 → R4 → ℝ) (l m n : Fin 4) (x : R4) : ℝ :=
  pd (G m n) l x + pd (G n l) m x + pd (G l m) n x

/-- **The divergence transforms as a four-vector.** If `Λ⁻¹ Λ = 1` (any invertible `Λ`) and every
`F^{αβ}` is differentiable, then `∂_μ F'^{μν}(x) = Λ^ν_β (∂_μ F^{μβ})(Λ⁻¹ x)`. -/
theorem divT_tUp {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : Λ⁻¹ * Λ = 1)
    {F : Fin 4 → Fin 4 → R4 → ℝ} (hF : ∀ α β, Differentiable ℝ (F α β)) (ν : Fin 4) (x : R4) :
    divT (tUp Λ F) ν x = ∑ β, Λ ν β * divT F β (Λ⁻¹ *ᵥ x) := by
  have hg : ∀ α β, DifferentiableAt ℝ (fun y => F α β (Λ⁻¹ *ᵥ y)) x := fun α β =>
    ((hF α β).comp (mvL Λ⁻¹).differentiable x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp [mvL_apply])
  have eT : ∀ μ, tUp Λ F μ ν = fun y => ∑ α, ∑ β, Λ μ α * Λ ν β * F α β (Λ⁻¹ *ᵥ y) :=
    fun μ => rfl
  simp only [divT, eT]
  simp only [pd_double_sum (fun α β => _) (fun α β => hg α β),
    pd_comp_mulVec Λ⁻¹ ((hF _ _) _)]
  set P : Fin 4 → Fin 4 → Fin 4 → ℝ := fun α β γ => pd (F α β) γ (Λ⁻¹ *ᵥ x) with hP
  have step : ∑ μ, ∑ α, ∑ β, Λ μ α * Λ ν β * ∑ γ, Λ⁻¹ γ μ * P α β γ =
      ∑ α, ∑ β, ∑ γ, (Λ⁻¹ * Λ) γ α * (Λ ν β * P α β γ) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
  rw [step, hΛ]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **Lowering commutes with the Lorentz transformation.** If `Λ` is a Lorentz matrix, the
lowered transformed field equals the pull-back of the lowered field along `x ↦ Λ⁻¹ x`:
`(F')_{μν}(x) = (Λ⁻¹)_{γμ} (Λ⁻¹)_{δν} F_{γδ}(Λ⁻¹ x)`. -/
theorem lowT_tUp {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ) (F : Fin 4 → Fin 4 → R4 → ℝ)
    (μ ν : Fin 4) (x : R4) : lowT (tUp Λ F) μ ν x = tDn Λ⁻¹ (lowT F) μ ν x := by
  have e1 : lowT (tUp Λ F) μ ν x =
      ∑ α, ∑ β, (eta * Λ) μ α * (eta * Λ) ν β * F α β (Λ⁻¹ *ᵥ x) := by
    simp only [lowT, tUp, Matrix.mul_apply, Fin.sum_univ_four]; ring
  have e2 : tDn Λ⁻¹ (lowT F) μ ν x =
      ∑ α, ∑ β, ((Λ⁻¹)ᵀ * eta) μ α * ((Λ⁻¹)ᵀ * eta) ν β * F α β (Λ⁻¹ *ᵥ x) := by
    simp only [tDn, lowT, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
  rw [e1, e2, h.transpose_inv_mul_eta]

/-- **The cyclic sum transforms as a tensor.** For any matrix `M` and differentiable `G_{γδ}`,
the cyclic sum of the pulled-back field is
`M_{aλ} M_{bμ} M_{cν}` times the cyclic sum of `G` at `M x`. -/
theorem bianchiT_tDn (M : Matrix (Fin 4) (Fin 4) ℝ) {G : Fin 4 → Fin 4 → R4 → ℝ}
    (hG : ∀ γ δ, Differentiable ℝ (G γ δ)) (l m n : Fin 4) (x : R4) :
    bianchiT (tDn M G) l m n x =
      ∑ a, ∑ b, ∑ c, M a l * M b m * M c n * bianchiT G a b c (M *ᵥ x) := by
  have hg : ∀ γ δ, DifferentiableAt ℝ (fun y => G γ δ (M *ᵥ y)) x := fun γ δ =>
    ((hG γ δ).comp (mvL M).differentiable x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp [mvL_apply])
  have eT : ∀ μ ν, tDn M G μ ν = fun y => ∑ γ, ∑ δ, M γ μ * M δ ν * G γ δ (M *ᵥ y) :=
    fun μ ν => rfl
  simp only [bianchiT, eT]
  simp only [pd_double_sum (fun γ δ => _) (fun γ δ => hg γ δ), pd_comp_mulVec M ((hG _ _) _)]
  simp only [Fin.sum_univ_four]
  ring

/-- **Manifest Lorentz covariance of Maxwell's equations.** Let `Λ` be a Lorentz matrix, let every
`F^{αβ}` be differentiable, and let `J^ν` be any functions on `ℝ⁴`. If `∂_μ F^{μν} = μ₀ J^ν`
everywhere, then `∂_μ F'^{μν} = μ₀ J'^ν` everywhere for the transformed fields
`F'^{μν}(x) = Λ^μ_α Λ^ν_β F^{αβ}(Λ⁻¹ x)`, `J'^ν(x) = Λ^ν_β J^β(Λ⁻¹ x)`; and if the lowered field
`F_{μν} = η_{μα} η_{νβ} F^{αβ}` satisfies the Bianchi identity everywhere, so does the lowered
transformed field. -/
theorem lorentz_covariance {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ) (μ0 : ℝ)
    {F : Fin 4 → Fin 4 → R4 → ℝ} (J : Fin 4 → R4 → ℝ) (hF : ∀ α β, Differentiable ℝ (F α β)) :
    ((∀ ν x, divT F ν x = μ0 * J ν x) → ∀ ν x, divT (tUp Λ F) ν x = μ0 * tVec Λ J ν x) ∧
    ((∀ l m n x, bianchiT (lowT F) l m n x = 0) →
      ∀ l m n x, bianchiT (lowT (tUp Λ F)) l m n x = 0) := by
  constructor
  · intro hM ν x
    rw [divT_tUp h.inv_mul hF, tVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hM]; ring
  · intro hB l m n x
    have e : lowT (tUp Λ F) = tDn Λ⁻¹ (lowT F) := by
      funext μ ν y; exact lowT_tUp h F μ ν y
    have hG : ∀ γ δ, Differentiable ℝ (lowT F γ δ) := fun γ δ =>
      Differentiable.fun_sum fun α _ => Differentiable.fun_sum fun β _ =>
        (hF α β).const_mul _
    rw [e, bianchiT_tDn _ hG]
    simp [hB]

/-- A boost along `x¹` with velocity parameter `β` and factor `γ`. -/
def boost (β γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![γ, -(γ * β), 0, 0; -(γ * β), γ, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- If `γ² (1 - β²) = 1` the boost is a Lorentz matrix. -/
theorem boost_isLorentz {β γ : ℝ} (h : γ ^ 2 * (1 - β ^ 2) = 1) : IsLorentz (boost β γ) := by
  unfold IsLorentz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boost, eta, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;>
    first | linear_combination h | linear_combination -h | ring

/-- For `β² < 1`, `γ = 1 / √(1 - β²)` satisfies `γ² (1 - β²) = 1`. -/
theorem lorentz_factor {β : ℝ} (hβ : β ^ 2 < 1) :
    (1 / Real.sqrt (1 - β ^ 2)) ^ 2 * (1 - β ^ 2) = 1 := by
  have h : 0 < 1 - β ^ 2 := by linarith
  rw [div_pow, Real.sq_sqrt h.le]; field_simp

end Lorentz

/-- **E-0088 flagship: Maxwell's equations as `∂_μ F^{μν} = μ₀ J^ν` with the Bianchi identity.**
On `ℝ⁴` with `x⁰ = c t`, `F^{μν}` built from `E`, `B` and `J^ν = (c ρ, J)`:
1. `F_{μν} = η_{μα} η_{νβ} F^{αβ}` and both are antisymmetric;
2. (`c ≠ 0`, `μ₀ ε₀ c² = 1`, differentiable components) `∂_μ F^{μν} = μ₀ J^ν` for all `ν`
   everywhere iff Gauss's law and the Ampère-Maxwell law hold everywhere;
3. (`c ≠ 0`, differentiable components) the Bianchi identity for `F_{μν}` everywhere iff
   `div B = 0` and `curl E + ∂_t B = 0` everywhere;
4. for every family of `C²` functions `F^{μν}` with `F^{νμ} = -F^{μν}`, `∂_ν ∂_μ F^{μν} = 0`;
5. (`c ≠ 0`, `μ₀ ≠ 0`, `E`, `B` `C²`) the covariant equations force `∂_ν J^ν = 0` and
   `∂_t ρ + div J = 0`; for differentiable `ρ`, `J`, `∂_ν J^ν = ∂_t ρ + div J`;
6. for every Lorentz matrix `Λ` and differentiable `F^{αβ}`, the transformed fields satisfy
   `∂_μ F'^{μν} = μ₀ J'^ν` whenever `∂_μ F^{μν} = μ₀ J^ν`, and the lowered transformed field
   satisfies the Bianchi identity whenever the lowered field does;
7. the boost along `x¹` is a Lorentz matrix whenever `γ² (1 - β²) = 1`, and
   `γ = 1 / √(1 - β²)` satisfies this for `β² < 1`. -/
theorem E0088_covariant_maxwell_equations_complete :
    (∀ (c : ℝ) (e b : Fin 3 → ℝ), Fdn c e b = eta * Fup c e b * eta ∧
      (∀ μ ν, Fup c e b ν μ = -Fup c e b μ ν) ∧ ∀ μ ν, Fdn c e b ν μ = -Fdn c e b μ ν) ∧
    (∀ (c μ0 ε0 : ℝ) (E B J : ST → Fin 3 → ℝ) (ρ : ST → ℝ), c ≠ 0 → μ0 * ε0 * c ^ 2 = 1 →
      (∀ i, Differentiable ℝ (fun p => E p i)) → (∀ i, Differentiable ℝ (fun p => B p i)) →
      ((∀ ν X, ∑ μ, pd (fun Y => FU c E B μ ν Y) μ X = μ0 * JU c ρ J ν X) ↔
        (∀ p, divF E p = ρ p / ε0) ∧
        ∀ p i, curlF B p i - (1 / c ^ 2) * dtF E p i = μ0 * J p i)) ∧
    (∀ (c : ℝ) (E B : ST → Fin 3 → ℝ), c ≠ 0 →
      (∀ i, Differentiable ℝ (fun p => E p i)) → (∀ i, Differentiable ℝ (fun p => B p i)) →
      ((∀ l m n X, pd (fun Y => FD c E B m n Y) l X + pd (fun Y => FD c E B n l Y) m X +
          pd (fun Y => FD c E B l m Y) n X = 0) ↔
        (∀ p, divF B p = 0) ∧ ∀ p i, curlF E p i + dtF B p i = 0)) ∧
    (∀ F : Fin 4 → Fin 4 → R4 → ℝ, (∀ μ ν, ContDiff ℝ 2 (F μ ν)) →
      (∀ μ ν X, F ν μ X = -F μ ν X) → ∀ X, ∑ ν, pd (fun Y => divT F ν Y) ν X = 0) ∧
    (∀ (c μ0 : ℝ) (E B J : ST → Fin 3 → ℝ) (ρ : ST → ℝ), c ≠ 0 → μ0 ≠ 0 →
      ContDiff ℝ 2 E → ContDiff ℝ 2 B →
      (∀ ν X, ∑ μ, pd (fun Y => FU c E B μ ν Y) μ X = μ0 * JU c ρ J ν X) →
      (∀ X, ∑ ν, pd (fun Y => JU c ρ J ν Y) ν X = 0) ∧ ∀ p, dt ρ p + divF J p = 0) ∧
    (∀ (c : ℝ) (ρ : ST → ℝ) (J : ST → Fin 3 → ℝ), c ≠ 0 → Differentiable ℝ ρ →
      (∀ i, Differentiable ℝ (fun p => J p i)) → ∀ X,
      ∑ ν, pd (fun Y => JU c ρ J ν Y) ν X = dt ρ (toST c X) + divF J (toST c X)) ∧
    (∀ (Λ : Matrix (Fin 4) (Fin 4) ℝ) (μ0 : ℝ) (F : Fin 4 → Fin 4 → R4 → ℝ)
      (J : Fin 4 → R4 → ℝ), IsLorentz Λ → (∀ α β, Differentiable ℝ (F α β)) →
      ((∀ ν x, divT F ν x = μ0 * J ν x) → ∀ ν x, divT (tUp Λ F) ν x = μ0 * tVec Λ J ν x) ∧
      ((∀ l m n x, bianchiT (lowT F) l m n x = 0) →
        ∀ l m n x, bianchiT (lowT (tUp Λ F)) l m n x = 0)) ∧
    (∀ β γ : ℝ, γ ^ 2 * (1 - β ^ 2) = 1 → IsLorentz (boost β γ)) ∧
    (∀ β : ℝ, β ^ 2 < 1 → (1 / Real.sqrt (1 - β ^ 2)) ^ 2 * (1 - β ^ 2) = 1) :=
  ⟨fun c e b => ⟨Fdn_eq_lower c e b, fun μ ν => Fup_antisymm c e b μ ν,
      fun μ ν => Fdn_antisymm c e b μ ν⟩,
   fun _ _ _ _ _ _ _ hc hrel hE hB => inhomogeneous_iff hc hrel hE hB,
   fun _ _ _ hc hE hB => bianchi_iff hc hE hB,
   fun _ hF hA X => div_divT hF hA X,
   fun _ _ _ _ _ _ hc hμ hE hB h => covariant_charge_conservation hc hμ hE hB h,
   fun _ _ _ hc hρ hJ X => four_div_JU hc hρ hJ X,
   fun _ μ0 _ J h hF => lorentz_covariance h μ0 J hF,
   fun _ _ h => boost_isLorentz h,
   fun _ h => lorentz_factor h⟩

end W23E0088

namespace W23E0111

/-!
# Square E-0111: the colour factors `T_F = 1/2`, `C_F = 4/3`, `C_A = 3` of `SU(3)`

Catalog statement: "Derive the colour factors C_F = 4/3, C_A = 3 and T_F = 1/2 that set the
strength of quark and gluon interactions."

Conventions. `Mat N` is the type of complex `N x N` matrices. A *generator basis* of `su(N)`
(`IsGenBasis N T`, for a family `T` indexed by a finite type) is a family of Hermitian traceless
matrices with `Tr(T^a T^b) = δ^{ab}/2` such that every Hermitian traceless matrix is a real linear
combination of the family. The structure constants are `fC T a b c = -2 i Tr([T^a, T^b] T^c)` (a
complex number) and `fR T a b c` its real part. `herm0 N` is the real subspace of Hermitian
traceless `N x N` matrices.

General `SU(N)` (`N ≥ 1`, any generator basis):
* completeness `Σ_a Tr(T^a M) T^a = (1/2)(M - (Tr M/N) 1)` for every complex `M` (`complete`);
* the Fierz identity `Σ_a (T^a)_{ij}(T^a)_{kl} = (1/2)(δ_{il}δ_{jk} - (1/N)δ_{ij}δ_{kl})` (`fierz`);
* `Σ_a T^a T^a = ((N² - 1)/(2N)) 1` (`casimir_fund`); the number of generators is `N² - 1`
  (`card_eq_nat`);
* `fC` has zero imaginary part (`fC_im`), is antisymmetric and cyclic (`fC_antisymm`, `fC_cyclic`,
  for every family), and `[T^a, T^b] = i Σ_c f^{abc} T^c` (`bracket`, `bracket_real`);
* `Σ_{c,d} f^{acd} f^{bcd} = N δ^{ab}` (`casimir_adj`);
* the family is a real basis of `herm0 N` (`genBasis`), and for every `N` a generator basis
  exists (`exists_genBasis`, an orthonormal basis for `2 Re Tr(XY)` transported through a real
  embedding into a Euclidean space), so `dim_ℝ herm0 N = N² - 1` for every `N ≥ 1`
  (`finrank_herm0_eq`).

Explicit `SU(3)`: the Gell-Mann matrices `λ^1, ..., λ^8` (`gellMann`, index `0, ..., 7`) and
`T^a = λ^a/2`; each is Hermitian and traceless and `Tr(T^a T^b) = δ^{ab}/2` (`T_F = 1/2`), checked
entry by entry; they span the Hermitian traceless matrices with explicit coefficients (`T_span`) and
are linearly independent over `ℝ` (`T_lin_indep`), so `dim_ℝ su(3) = 8` (`finrank_su3`); the Fierz
identity with `1/3` (`fierz_su3`) and `Σ_a T^a T^a = (4/3) 1` (`casimir_su3`, `C_F = 4/3`) by direct
computation; `Σ_{c,d} f^{acd} f^{bcd} = 3 δ^{ab}` (`casimir_adj_su3`, `C_A = 3`); and the values
`f^{123} = 1`, `f^{147} = 1/2`, `f^{458} = f^{678} = √3/2`.

Flagship: `E0111_su3_colour_factors_complete`.
-/

open Matrix Complex Finset

/-- Complex `N x N` matrices. -/
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

section General

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A generator basis of `su(N)`: a family of Hermitian traceless matrices with
`Tr(T^a T^b) = δ^{ab}/2` such that every Hermitian traceless matrix is a real linear
combination of them. -/
structure IsGenBasis (N : ℕ) (T : ι → Mat N) : Prop where
  herm : ∀ a, (T a).IsHermitian
  trace_zero : ∀ a, (T a).trace = 0
  orth : ∀ a b, (T a * T b).trace = if a = b then (1 / 2 : ℂ) else 0
  span : ∀ M : Mat N, M.IsHermitian → M.trace = 0 → ∃ c : ι → ℝ, M = ∑ a, (c a : ℂ) • T a

/-- For a generator basis `T` of `su(N)`: `Tr(T^b Σ_a c_a T^a) = c_b / 2` for all complex `c`. -/
theorem trace_mul_comb {T : ι → Mat N} (h : IsGenBasis N T) (c : ι → ℂ) (b : ι) :
    (T b * ∑ a, c a • T a).trace = c b / 2 := by
  rw [Matrix.mul_sum, trace_sum]
  simp_rw [Matrix.mul_smul, trace_smul, h.orth, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [div_eq_mul_inv]

/-- For a generator basis `T`: `Σ_a Tr(T^a M) T^a = (1/2) M` for every Hermitian traceless `M`. -/
theorem complete_herm0 {T : ι → Mat N} (h : IsGenBasis N T) {M : Mat N} (hM : M.IsHermitian)
    (ht : M.trace = 0) : ∑ a, (T a * M).trace • T a = (1 / 2 : ℂ) • M := by
  obtain ⟨c, rfl⟩ := h.span M hM ht
  simp_rw [trace_mul_comb h (fun a => (c a : ℂ))]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul]; congr 1; ring

theorem trace_T_mul_one {T : ι → Mat N} (h : IsGenBasis N T) (a : ι) : (T a * 1).trace = 0 := by
  rw [Matrix.mul_one, h.trace_zero]

/-- For a generator basis `T` of `su(N)`, `N ≥ 1`: `Σ_a Tr(T^a M) T^a = (1/2) (M - (Tr M / N) 1)`
for every Hermitian `M`. -/
theorem complete_herm [NeZero N] {T : ι → Mat N} (h : IsGenBasis N T) {M : Mat N}
    (hM : M.IsHermitian) :
    ∑ a, (T a * M).trace • T a = (1 / 2 : ℂ) • (M - (M.trace / N) • 1) := by
  set q : ℂ := M.trace / N with hq
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hstar : star q = q := by
    have h1 : star M.trace = M.trace := by rw [← trace_conjTranspose, hM.eq]
    rw [hq, star_div₀, h1]; simp
  have hM0 : (M - q • 1).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sub, conjTranspose_smul, hstar, hM.eq, conjTranspose_one]
  have ht0 : (M - q • 1).trace = 0 := by
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, hq, smul_eq_mul]
    field_simp; ring
  rw [← complete_herm0 h hM0 ht0]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul, trace_T_mul_one h, smul_zero,
    sub_zero]

/-- **Completeness relation.** For a generator basis `T` of `su(N)`, `N ≥ 1`, and every complex
matrix `M`, `Σ_a Tr(T^a M) T^a = (1/2) (M - (Tr M / N) 1)`. -/
theorem complete [NeZero N] {T : ι → Mat N} (h : IsGenBasis N T) (M : Mat N) :
    ∑ a, (T a * M).trace • T a = (1 / 2 : ℂ) • (M - (M.trace / N) • 1) := by
  set H1 : Mat N := (1 / 2 : ℂ) • (M + Mᴴ) with hH1
  set H2 : Mat N := (-I / 2) • (M - Mᴴ) with hH2
  have hdec : M = H1 + I • H2 := by
    rw [hH1, hH2, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have : I * (-I / 2) = 1 / 2 := by
      rw [show I * (-I / 2) = -(I * I) / 2 by ring, I_mul_I]; norm_num
    rw [this]; ring
  have h1 : H1.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hH1, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    congr 1; simp
  have h2 : H2.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hH2, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    have hs : star (-I / 2) = I / 2 := by simp [star_div₀]
    rw [hs]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  clear_value H1 H2
  have e1 := complete_herm h h1
  have e2 := complete_herm h h2
  have hl : ∀ a, (T a * M).trace = (T a * H1).trace + I * (T a * H2).trace := by
    intro a
    conv_lhs => rw [hdec]
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul]
  simp_rw [hl, add_smul, Finset.sum_add_distrib, ← smul_smul]
  rw [← Finset.smul_sum, e1, e2]
  conv_rhs => rw [hdec]
  rw [trace_add, trace_smul, smul_eq_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- **Fierz completeness identity for `su(N)`.** For a generator basis `T` of `su(N)`, `N ≥ 1`:
`Σ_a (T^a)_{ij} (T^a)_{kl} = (1/2) (δ_{il} δ_{jk} - (1/N) δ_{ij} δ_{kl})`. -/
theorem fierz [NeZero N] {T : ι → Mat N} (h : IsGenBasis N T) (i j k l : Fin N) :
    ∑ a, T a i j * T a k l = (1 / 2 : ℂ) * ((if i = l then 1 else 0) * (if j = k then 1 else 0)
      - (1 / N : ℂ) * (if i = j then 1 else 0) * (if k = l then 1 else 0)) := by
  have hc := congrFun (congrFun (complete h (Matrix.single l k (1 : ℂ))) i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace_mul_single,
    MulOpposite.op_one, one_smul, Matrix.sub_apply, Matrix.one_apply] at hc
  have hs : (Matrix.single l k (1 : ℂ)) i j = if i = l then (if j = k then 1 else 0) else 0 := by
    simp only [Matrix.single, Matrix.of_apply]
    by_cases hil : i = l <;> by_cases hjk : j = k <;> simp [hil, hjk, eq_comm]
  have htr : (Matrix.single l k (1 : ℂ)).trace = if k = l then 1 else 0 := by
    by_cases hkl : k = l
    · subst hkl; simp [trace_single_eq_same]
    · rw [if_neg hkl]; exact trace_single_eq_of_ne _ _ _ (Ne.symm hkl)
  rw [hs, htr] at hc
  rw [show ∑ a, T a i j * T a k l = ∑ a, T a k l * T a i j from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, hc]
  split_ifs <;> ring

/-- **Fundamental quadratic Casimir.** For a generator basis `T` of `su(N)`, `N ≥ 1`:
`Σ_a T^a T^a = ((N² - 1)/(2N)) 1`. -/
theorem casimir_fund [NeZero N] {T : ι → Mat N} (h : IsGenBasis N T) :
    ∑ a, T a * T a = (((N : ℂ) ^ 2 - 1) / (2 * N)) • (1 : Mat N) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext i l
  rw [Matrix.sum_apply]
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  have e : ∀ j : Fin N, (1 / 2 : ℂ) * ((if i = l then 1 else 0) * (if j = j then 1 else 0) -
      (1 / N : ℂ) * (if i = j then 1 else 0) * (if j = l then 1 else 0)) =
      (1 / 2 : ℂ) * (if i = l then 1 else 0) -
        (if j = i then (1 / 2 : ℂ) * (1 / N) * (if i = l then 1 else 0) else 0) := by
    intro j
    by_cases hij : j = i
    · subst hij; simp only [if_true]; split_ifs <;> ring
    · simp only [if_neg hij, if_neg (Ne.symm hij), if_true]; ring
  rw [Finset.sum_congr rfl fun j _ => (fierz h i j j l).trans (e j)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, nsmul_eq_mul, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> field_simp

/-- For a generator basis of `su(N)`, `N ≥ 1`, the number of generators is `N² - 1`
(as an equation in `ℂ`). -/
theorem card_eq [NeZero N] {T : ι → Mat N} (h : IsGenBasis N T) :
    (Fintype.card ι : ℂ) = (N : ℂ) ^ 2 - 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have e := congrArg Matrix.trace (casimir_fund h)
  rw [trace_sum, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at e
  simp only [h.orth, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
  field_simp at e
  linear_combination e

/-- For a generator basis of `su(N)`, `N ≥ 1`, the number of generators is `N² - 1`. -/
theorem card_eq_nat [NeZero N] {T : ι → Mat N} (h : IsGenBasis N T) :
    Fintype.card ι = N ^ 2 - 1 := by
  have e := card_eq h
  have h2 : ((Fintype.card ι + 1 : ℕ) : ℂ) = ((N ^ 2 : ℕ) : ℂ) := by
    push_cast; rw [e]; ring
  have := Nat.cast_injective h2
  omega

/-- Structure constants `f^{abc} = -2 i Tr([T^a, T^b] T^c)` (complex-valued definition). -/
noncomputable def fC (T : ι → Mat N) (a b c : ι) : ℂ :=
  -2 * I * ((T a * T b - T b * T a) * T c).trace

/-- For Hermitian `A, B, C`, `Tr([A, B] C)` is purely imaginary: its conjugate is its negative. -/
theorem star_trace_comm_mul {A B C : Mat N} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) : star ((A * B - B * A) * C).trace = -((A * B - B * A) * C).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_mul, hA.eq, hB.eq, hC.eq, trace_mul_comm, ← trace_neg, ← Matrix.neg_mul, neg_sub]

/-- The structure constants of a generator basis are real. -/
theorem fC_im {T : ι → Mat N} (h : IsGenBasis N T) (a b c : ι) : (fC T a b c).im = 0 := by
  have hs := star_trace_comm_mul (h.herm a) (h.herm b) (h.herm c)
  set t := ((T a * T b - T b * T a) * T c).trace with ht
  have hre : t.re = 0 := by
    have := congrArg Complex.re hs
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
    linarith
  simp [fC, ← ht, hre]

/-- The real structure constants `f^{abc}` (the real part of `fC`). -/
noncomputable def fR (T : ι → Mat N) (a b c : ι) : ℝ := (fC T a b c).re

theorem ofReal_fR {T : ι → Mat N} (h : IsGenBasis N T) (a b c : ι) :
    ((fR T a b c : ℝ) : ℂ) = fC T a b c :=
  Complex.ext (by simp [fR]) (by simp [fR, fC_im h])

omit [Fintype ι] [DecidableEq ι] in
/-- Antisymmetry in the first two indices (for every family `T`). -/
theorem fC_antisymm (T : ι → Mat N) (a b c : ι) : fC T a b c = -fC T b a c := by
  unfold fC
  rw [show T b * T a - T a * T b = -(T a * T b - T b * T a) by abel, Matrix.neg_mul, trace_neg]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Cyclic symmetry `f^{abc} = f^{bca}` (for every family `T`). -/
theorem fC_cyclic (T : ι → Mat N) (a b c : ι) : fC T a b c = fC T b c a := by
  unfold fC
  congr 1
  simp only [Matrix.sub_mul, trace_sub]
  rw [trace_mul_cycle (T b) (T c) (T a), trace_mul_cycle (T b) (T a) (T c)]

omit [Fintype ι] [DecidableEq ι] in
/-- Antisymmetry in the last two indices (for every family `T`). -/
theorem fC_antisymm23 (T : ι → Mat N) (a b c : ι) : fC T a b c = -fC T a c b := by
  rw [fC_cyclic T a c b, fC_antisymm T c b a, ← fC_cyclic T a b c, neg_neg]

omit [Fintype ι] [DecidableEq ι] in
theorem fR_antisymm (T : ι → Mat N) (a b c : ι) : fR T a b c = -fR T b a c := by
  simp [fR, fC_antisymm T a b c]

omit [Fintype ι] [DecidableEq ι] in
theorem fR_cyclic (T : ι → Mat N) (a b c : ι) : fR T a b c = fR T b c a := by
  simp [fR, fC_cyclic T a b c]

omit [Fintype ι] [DecidableEq ι] in
theorem fR_antisymm23 (T : ι → Mat N) (a b c : ι) : fR T a b c = -fR T a c b := by
  simp [fR, fC_antisymm23 T a b c]

/-- A commutator is traceless. -/
theorem trace_comm_zero (A B : Mat N) : (A * B - B * A).trace = 0 := by
  rw [trace_sub, trace_mul_comm, sub_self]

/-- For a generator basis `T` of `su(N)`, `N ≥ 1`: `Σ_a Tr(T^a X) T^a = (1/2) X` for every
traceless complex `X`. -/
theorem complete_traceless [NeZero N] {T : ι → Mat N} (h : IsGenBasis N T) {X : Mat N}
    (hX : X.trace = 0) : ∑ a, (T a * X).trace • T a = (1 / 2 : ℂ) • X := by
  rw [complete h, hX]; simp

/-- **Lie algebra.** For a generator basis `T` of `su(N)`, `N ≥ 1`: `[T^a, T^b] = i Σ_c f^{abc} T^c`. -/
theorem bracket [NeZero N] {T : ι → Mat N} (h : IsGenBasis N T) (a b : ι) :
    T a * T b - T b * T a = I • ∑ c, fC T a b c • T c := by
  have e := complete_traceless h (trace_comm_zero (T a) (T b))
  have hf : ∀ c, fC T a b c • T c = (-2 * I) • ((T c * (T a * T b - T b * T a)).trace • T c) := by
    intro c; unfold fC; rw [trace_mul_comm (T a * T b - T b * T a), smul_smul]
  simp_rw [hf]
  rw [← Finset.smul_sum, e, smul_smul, smul_smul]
  have : I * (-2 * I) * (1 / 2) = 1 := by ring_nf; rw [I_sq]; ring
  rw [this, one_smul]

/-- For a generator basis `T` of `su(N)`, `N ≥ 1`: `[T^a, T^b] = i Σ_c f^{abc} T^c` with the real
structure constants. -/
theorem bracket_real [NeZero N] {T : ι → Mat N} (h : IsGenBasis N T) (a b : ι) :
    T a * T b - T b * T a = I • ∑ c, ((fR T a b c : ℝ) : ℂ) • T c := by
  simp_rw [ofReal_fR h]; exact bracket h a b

/-- For a generator basis `T` of `su(N)`, `N ≥ 1`, and all complex `X, Y`:
`Σ_d Tr(X T^d) Tr(Y T^d) = (1/2) (Tr(XY) - Tr X Tr Y / N)`. -/
theorem pairing [NeZero N] {T : ι → Mat N} (h : IsGenBasis N T) (X Y : Mat N) :
    ∑ d, (X * T d).trace * (Y * T d).trace = (1 / 2 : ℂ) * ((X * Y).trace - X.trace * Y.trace / N) := by
  have e := congrArg (fun M => (X * M).trace) (complete h Y)
  simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_sub,
    trace_sub, Matrix.mul_one] at e
  calc ∑ d, (X * T d).trace * (Y * T d).trace = ∑ d, (T d * Y).trace * (X * T d).trace :=
        Finset.sum_congr rfl fun d _ => by rw [trace_mul_comm Y]; ring
    _ = _ := e
    _ = _ := by ring

/-- For a generator basis `T` of `su(N)`, `N ≥ 1`, and every complex `Y`:
`Σ_c T^c Y T^c = (1/2) (Tr Y 1 - (1/N) Y)`. -/
theorem sandwich [NeZero N] {T : ι → Mat N} (h : IsGenBasis N T) (Y : Mat N) :
    ∑ c, T c * Y * T c = (1 / 2 : ℂ) • (Y.trace • (1 : Mat N) - (1 / N : ℂ) • Y) := by
  ext i l
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  have key : ∀ j k, ∑ c, T c i j * Y j k * T c k l = Y j k * ((1 / 2 : ℂ) *
      ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (1 / N : ℂ) * (if i = j then 1 else 0) * (if k = l then 1 else 0))) := by
    intro j k; rw [← fierz h i j k l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  calc ∑ c, ∑ k, ∑ j, T c i j * Y j k * T c k l
        = ∑ k, ∑ c, ∑ j, T c i j * Y j k * T c k l := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ c, T c i j * Y j k * T c k l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ c, T c i j * Y j k * T c k l := Finset.sum_comm
    _ = _ := by
      simp_rw [key]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
      by_cases hil : i = l
      · subst hil; simp only [if_true]; rw [← Finset.sum_mul]; ring
      · simp only [hil, if_false]; rw [Finset.sum_const_zero]; ring

/-- **Adjoint quadratic Casimir (complex form).** For a generator basis of `su(N)`, `N ≥ 1`:
`Σ_{c,d} f^{acd} f^{bcd} = N δ^{ab}`. -/
theorem casimir_adj_C [NeZero N] {T : ι → Mat N} (h : IsGenBasis N T) (a b : ι) :
    ∑ c, ∑ d, fC T a c d * fC T b c d = (N : ℂ) * (if a = b then 1 else 0) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have s1 : ∀ c, ∑ d, fC T a c d * fC T b c d =
      -2 * ((T a * T c - T c * T a) * (T b * T c - T c * T b)).trace := by
    intro c
    have p := pairing h (T a * T c - T c * T a) (T b * T c - T c * T b)
    rw [trace_comm_zero, trace_comm_zero] at p
    simp only [fC]
    calc ∑ d, -2 * I * ((T a * T c - T c * T a) * T d).trace *
          (-2 * I * ((T b * T c - T c * T b) * T d).trace)
          = (-2 * I) * (-2 * I) * ∑ d, ((T a * T c - T c * T a) * T d).trace *
            ((T b * T c - T c * T b) * T d).trace := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
      _ = _ := by rw [p]; ring_nf; rw [I_sq]; ring
  have tr4 : ∀ A B C D : Mat N, (A * (B * (C * D))).trace = (D * (A * (B * C))).trace := by
    intro A B C D
    rw [show A * (B * (C * D)) = A * (B * C) * D by simp only [Matrix.mul_assoc], trace_mul_comm]
  have s2 : ∀ c, ((T a * T c - T c * T a) * (T b * T c - T c * T b)).trace =
      (T a * (T c * T b * T c)).trace - (T b * T a * (T c * T c)).trace -
        (T a * T b * (T c * T c)).trace + (T c * T a * T c * T b).trace := by
    intro c
    simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, Matrix.mul_assoc]
    rw [tr4 (T a) (T c) (T c) (T b), ← tr4 (T a) (T b) (T c) (T c)]
    ring
  have hS : ∑ c, ((T a * T c - T c * T a) * (T b * T c - T c * T b)).trace =
      -(N : ℂ) * (T a * T b).trace := by
    simp_rw [s2]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [← trace_sum, ← trace_sum, ← trace_sum, ← trace_sum, ← Matrix.mul_sum, ← Matrix.mul_sum,
      ← Matrix.mul_sum]
    rw [show ∑ c, T c * T a * T c * T b = (∑ c, T c * T a * T c) * T b by rw [Matrix.sum_mul]]
    rw [sandwich h, sandwich h, casimir_fund h]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, trace_smul,
      trace_sub, Matrix.mul_one, Matrix.one_mul, h.trace_zero, smul_eq_mul]
    rw [trace_mul_comm (T b) (T a)]
    field_simp; ring
  simp_rw [s1]
  rw [← Finset.mul_sum, hS, h.orth]
  split_ifs <;> ring

/-- **Adjoint quadratic Casimir.** For a generator basis of `su(N)`, `N ≥ 1`:
`Σ_{c,d} f^{acd} f^{bcd} = N δ^{ab}` (real structure constants). -/
theorem casimir_adj [NeZero N] {T : ι → Mat N} (h : IsGenBasis N T) (a b : ι) :
    ∑ c, ∑ d, fR T a c d * fR T b c d = (N : ℝ) * (if a = b then 1 else 0) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [ofReal_fR h]
  rw [casimir_adj_C h]
  split_ifs <;> simp

/-- Hermitian traceless `N x N` complex matrices, as a real subspace. -/
def herm0 (N : ℕ) : Submodule ℝ (Mat N) where
  carrier := {M | M.IsHermitian ∧ M.trace = 0}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, by rw [trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨isHermitian_zero, by simp⟩
  smul_mem' := fun r M hM => by
    refine ⟨?_, by rw [trace_smul, hM.2, smul_zero]⟩
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hM.1.eq, star_trivial]

theorem mem_herm0 {M : Mat N} : M ∈ herm0 N ↔ M.IsHermitian ∧ M.trace = 0 := Iff.rfl

omit [DecidableEq ι] in
/-- A real combination of the family, with real scalars written as complex scalars. -/
theorem real_comb_eq (T : ι → Mat N) (c : ι → ℝ) :
    ∑ a, c a • T a = ∑ a, (c a : ℂ) • T a :=
  Finset.sum_congr rfl fun a _ => RCLike.real_smul_eq_coe_smul (K := ℂ) (c a) (T a)

/-- The members of a generator basis as elements of `herm0 N`. -/
def genVec {T : ι → Mat N} (h : IsGenBasis N T) (a : ι) : herm0 N := ⟨T a, h.herm a, h.trace_zero a⟩

/-- A generator basis is linearly independent over `ℝ`. -/
theorem genVec_linearIndependent {T : ι → Mat N} (h : IsGenBasis N T) :
    LinearIndependent ℝ (genVec h) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg b
  have h1 : ∑ a, g a • T a = 0 := by
    have := congrArg Subtype.val hg
    simpa [genVec] using this
  rw [real_comb_eq] at h1
  have h2 := trace_mul_comb h (fun a => (g a : ℂ)) b
  rw [h1, Matrix.mul_zero, trace_zero] at h2
  have : (g b : ℂ) = 0 := by linear_combination -2 * h2
  exact_mod_cast this

/-- A generator basis spans `herm0 N` over `ℝ`. -/
theorem genVec_span {T : ι → Mat N} (h : IsGenBasis N T) :
    ⊤ ≤ Submodule.span ℝ (Set.range (genVec h)) := by
  rintro ⟨M, hM⟩ -
  obtain ⟨c, hc⟩ := h.span M hM.1 hM.2
  have : (⟨M, hM⟩ : herm0 N) = ∑ a, c a • genVec h a := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, genVec]
    rw [real_comb_eq]; exact hc
  rw [this]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- A generator basis as a real basis of `herm0 N`. -/
noncomputable def genBasis {T : ι → Mat N} (h : IsGenBasis N T) : Module.Basis ι ℝ (herm0 N) :=
  Module.Basis.mk (genVec_linearIndependent h) (genVec_span h)

/-- **Dimension.** If a generator basis of `su(N)` exists (`N ≥ 1`), the real dimension of the
Hermitian traceless matrices is `N² - 1`. -/
theorem finrank_herm0 [NeZero N] {T : ι → Mat N} (h : IsGenBasis N T) :
    Module.finrank ℝ (herm0 N) = N ^ 2 - 1 := by
  rw [Module.finrank_eq_card_basis (genBasis h), card_eq_nat h]

end General

section Existence

/-- For Hermitian `X, Y`, the trace `Tr(XY)` is real. -/
theorem trace_mul_herm_im {N : ℕ} {X Y : Mat N} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (X * Y).trace.im = 0 := by
  have h1 : star (X * Y).trace = (X * Y).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hX.eq, hY.eq, trace_mul_comm]
  have := congrArg Complex.im h1
  rw [Complex.star_def, Complex.conj_im] at this
  linarith

/-- Real coordinates of a complex matrix, scaled by `√2`: `(√2 Re X_{ij}, √2 Im X_{ij})`. -/
noncomputable def coord {N : ℕ} (X : Mat N) (p : Fin 2 × Fin N × Fin N) : ℝ :=
  Real.sqrt 2 * (if p.1 = 0 then (X p.2.1 p.2.2).re else (X p.2.1 p.2.2).im)

/-- The real-linear embedding of complex `N x N` matrices into a real Euclidean space by the
scaled coordinates `coord`. -/
noncomputable def Phi (N : ℕ) : Mat N →ₗ[ℝ] EuclideanSpace ℝ (Fin 2 × Fin N × Fin N) where
  toFun X := WithLp.toLp 2 (coord X)
  map_add' X Y := by
    ext p
    simp only [coord, PiLp.add_apply, Matrix.add_apply, Complex.add_re, Complex.add_im]
    split_ifs <;> ring
  map_smul' r X := by
    ext p
    simp only [coord, PiLp.smul_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    split_ifs <;> ring

/-- `⟪Φ X, Φ Y⟫ = 2 Σ_{ij} (Re X_{ij} Re Y_{ij} + Im X_{ij} Im Y_{ij})`. -/
theorem inner_Phi {N : ℕ} (X Y : Mat N) : inner ℝ (Phi N X) (Phi N Y) =
    2 * ∑ i, ∑ j, ((X i j).re * (Y i j).re + (X i j).im * (Y i j).im) := by
  simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, coord, RCLike.inner_apply,
    conj_trivial, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.isValue, if_true, one_ne_zero, if_false]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination ((X i j).re * (Y i j).re + (X i j).im * (Y i j).im) * hs

/-- For Hermitian `Y`, `⟪Φ X, Φ Y⟫ = 2 Re Tr(XY)`. -/
theorem inner_Phi_herm {N : ℕ} (X Y : Mat N) (hY : Y.IsHermitian) :
    inner ℝ (Phi N X) (Phi N Y) = 2 * (X * Y).trace.re := by
  rw [inner_Phi]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e := hY.apply i j
  rw [← e]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- `Φ` is injective. -/
theorem Phi_injective (N : ℕ) : Function.Injective (Phi N) := by
  intro X Y h
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  ext i j
  apply Complex.ext
  · have := congrArg (fun v => v (0, i, j)) h
    simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, coord, if_true] at this
    exact mul_left_cancel₀ hs this
  · have := congrArg (fun v => v (1, i, j)) h
    simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, coord, Fin.isValue, one_ne_zero, if_false] at this
    exact mul_left_cancel₀ hs this

/-- **Existence of a generator basis for every `N`.** For every `N` there is a family
`T : Fin n → Mat N` (for some `n`) satisfying `IsGenBasis N T`: an orthonormal basis of the
Hermitian traceless matrices for the inner product `2 Re Tr(XY)`, obtained from an orthonormal basis
of the image of `herm0 N` under the embedding `Φ`. -/
theorem exists_genBasis (N : ℕ) : ∃ (n : ℕ) (T : Fin n → Mat N), IsGenBasis N T := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2 × Fin N × Fin N)) := (herm0 N).map (Phi N)
  let b := stdOrthonormalBasis ℝ K
  have hpre : ∀ a, ∃ X, X ∈ herm0 N ∧
      Phi N X = ((b a : K) : EuclideanSpace ℝ (Fin 2 × Fin N × Fin N)) :=
    fun a => Submodule.mem_map.1 (b a).2
  choose T hT hTe using hpre
  have ho := b.orthonormal
  rw [orthonormal_iff_ite] at ho
  refine ⟨_, T, ⟨fun a => (hT a).1, fun a => (hT a).2, fun a c => ?_, fun M hM ht => ?_⟩⟩
  · have h1 : inner ℝ (Phi N (T a)) (Phi N (T c)) = if a = c then 1 else 0 := by
      rw [hTe, hTe, ← Submodule.coe_inner]; exact ho a c
    rw [inner_Phi_herm _ _ (hT c).1] at h1
    have him : ((T a * T c).trace).im = 0 := trace_mul_herm_im (hT a).1 (hT c).1
    apply Complex.ext
    · split_ifs at h1 ⊢ <;> simp <;> linarith
    · split_ifs <;> simp [him]
  · have hy : Phi N M ∈ K := Submodule.mem_map_of_mem ⟨hM, ht⟩
    have hs := congrArg Subtype.val (b.sum_repr' ⟨Phi N M, hy⟩)
    rw [Submodule.coe_sum] at hs
    simp_rw [Submodule.coe_smul] at hs
    refine ⟨fun a => inner ℝ (b a) ⟨Phi N M, hy⟩, ?_⟩
    rw [← real_comb_eq]
    apply Phi_injective N
    rw [map_sum]
    simp_rw [map_smul, hTe]
    exact hs.symm

/-- **`dim_ℝ su(N) = N² - 1`.** For every `N ≥ 1`, the real dimension of the Hermitian traceless
`N x N` complex matrices is `N² - 1`. -/
theorem finrank_herm0_eq (N : ℕ) [NeZero N] : Module.finrank ℝ (herm0 N) = N ^ 2 - 1 := by
  obtain ⟨n, T, h⟩ := exists_genBasis N
  exact finrank_herm0 h

end Existence

section SU3

/-- `1/√3` as a complex number. -/
noncomputable def r3 : ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ)

theorem r3_sq : r3 ^ 2 = 1 / 3 := by
  unfold r3
  rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  push_cast; ring

theorem star_r3 : star r3 = r3 := by simp [r3]

/-- The eight Gell-Mann matrices `λ^1, ..., λ^8` (index `0, ..., 7`), with
`λ^8 = diag(1, 1, -2)/√3`. -/
noncomputable def gellMann : Fin 8 → Mat 3 := ![
  !![0, 1, 0; 1, 0, 0; 0, 0, 0],
  !![0, -I, 0; I, 0, 0; 0, 0, 0],
  !![1, 0, 0; 0, -1, 0; 0, 0, 0],
  !![0, 0, 1; 0, 0, 0; 1, 0, 0],
  !![0, 0, -I; 0, 0, 0; I, 0, 0],
  !![0, 0, 0; 0, 0, 1; 0, 1, 0],
  !![0, 0, 0; 0, 0, -I; 0, I, 0],
  !![r3, 0, 0; 0, r3, 0; 0, 0, -2 * r3]]

/-- The `SU(3)` generators in the fundamental representation, `T^a = λ^a / 2`. -/
noncomputable def T (a : Fin 8) : Mat 3 := (1 / 2 : ℂ) • gellMann a

theorem gellMann_herm (a : Fin 8) : (gellMann a).IsHermitian := by
  unfold Matrix.IsHermitian
  fin_cases a <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [gellMann, star_r3])

/-- Every `T^a` is Hermitian. -/
theorem T_herm (a : Fin 8) : (T a).IsHermitian := by
  unfold Matrix.IsHermitian T
  rw [conjTranspose_smul, (gellMann_herm a).eq]
  congr 1; simp

/-- Every `T^a` is traceless. -/
theorem T_trace (a : Fin 8) : (T a).trace = 0 := by
  unfold T
  rw [trace_smul]
  fin_cases a <;> simp [gellMann, trace_fin_three]
  ring

theorem gellMann_orth (a b : Fin 8) :
    (gellMann a * gellMann b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [gellMann, trace_fin_three]
  all_goals norm_num
  ring_nf; rw [r3_sq]; norm_num

/-- **Trace normalization `T_F = 1/2`.** `Tr(T^a T^b) = δ^{ab}/2`. -/
theorem T_orth (a b : Fin 8) : (T a * T b).trace = if a = b then (1 / 2 : ℂ) else 0 := by
  unfold T
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, gellMann_orth]
  split_ifs <;> simp

/-- **Spanning.** Every Hermitian traceless `3 x 3` complex matrix is a real linear combination
of the `T^a`. -/
theorem T_span (M : Mat 3) (hM : M.IsHermitian) (ht : M.trace = 0) :
    ∃ c : Fin 8 → ℝ, M = ∑ a, (c a : ℂ) • T a := by
  have e : ∀ i j, M i j = star (M j i) := fun i j => (hM.apply i j).symm
  have hre : ∀ i j, (M i j).re = (M j i).re := fun i j => by
    have := congrArg Complex.re (e i j); rwa [Complex.star_def, Complex.conj_re] at this
  have him : ∀ i j, (M i j).im = -(M j i).im := fun i j => by
    have := congrArg Complex.im (e i j); rwa [Complex.star_def, Complex.conj_im] at this
  have d : ∀ i, (M i i).im = 0 := fun i => by have := him i i; linarith
  rw [trace_fin_three] at ht
  have htr : (M 0 0).re + (M 1 1).re + (M 2 2).re = 0 := by
    have := congrArg Complex.re ht; simpa using this
  have hss : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨![2 * (M 0 1).re, -2 * (M 0 1).im, (M 0 0).re - (M 1 1).re, 2 * (M 0 2).re,
    -2 * (M 0 2).im, 2 * (M 1 2).re, -2 * (M 1 2).im,
    Real.sqrt 3 * ((M 0 0).re + (M 1 1).re)], ?_⟩
  ext i j
  rw [Matrix.sum_apply, Fin.sum_univ_eight]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [T, gellMann, r3]
  all_goals first
    | linarith [d 0, d 1, d 2, hre 1 0, him 1 0, hre 2 0, him 2 0, hre 2 1, him 2 1]
    | linear_combination (-((M 0 0).re + (M 1 1).re) / 6) * hss
    | linear_combination htr + (((M 0 0).re + (M 1 1).re) / 3) * hss

/-- The Gell-Mann generators form a generator basis of `su(3)`. -/
theorem T_isGenBasis : IsGenBasis 3 T := ⟨T_herm, T_trace, T_orth, T_span⟩

/-- The right side of the `SU(3)` Fierz identity. -/
noncomputable def fierzRHS3 (i j k l : Fin 3) : ℂ :=
  (1 / 2 : ℂ) * ((if i = l then 1 else 0) * (if j = k then 1 else 0)
    - (1 / 3 : ℂ) * (if i = j then 1 else 0) * (if k = l then 1 else 0))

theorem fierz_su3_0 (j k l : Fin 3) : ∑ a, T a 0 j * T a k l = fierzRHS3 0 j k l := by
  rw [Fin.sum_univ_eight]
  fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [T, gellMann, fierzRHS3]
  all_goals first
    | linear_combination (1 / 4 : ℂ) * r3_sq | linear_combination (1 / 2 : ℂ) * r3_sq
    | linear_combination r3_sq | linear_combination (1 / 4 : ℂ) * I_sq
    | linear_combination (-1 / 4 : ℂ) * I_sq

theorem fierz_su3_1 (j k l : Fin 3) : ∑ a, T a 1 j * T a k l = fierzRHS3 1 j k l := by
  rw [Fin.sum_univ_eight]
  fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [T, gellMann, fierzRHS3]
  all_goals first
    | linear_combination (1 / 4 : ℂ) * r3_sq | linear_combination (1 / 2 : ℂ) * r3_sq
    | linear_combination r3_sq | linear_combination (1 / 4 : ℂ) * I_sq
    | linear_combination (-1 / 4 : ℂ) * I_sq

theorem fierz_su3_2 (j k l : Fin 3) : ∑ a, T a 2 j * T a k l = fierzRHS3 2 j k l := by
  rw [Fin.sum_univ_eight]
  fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [T, gellMann, fierzRHS3]
  all_goals first
    | linear_combination (1 / 4 : ℂ) * r3_sq | linear_combination (1 / 2 : ℂ) * r3_sq
    | linear_combination r3_sq | linear_combination (1 / 4 : ℂ) * I_sq
    | linear_combination (-1 / 4 : ℂ) * I_sq

/-- **Fierz identity for `SU(3)`, by direct computation from the explicit matrices.**
`Σ_a (T^a)_{ij} (T^a)_{kl} = (1/2) (δ_{il} δ_{jk} - (1/3) δ_{ij} δ_{kl})`. -/
theorem fierz_su3 (i j k l : Fin 3) :
    ∑ a, T a i j * T a k l = (1 / 2 : ℂ) * ((if i = l then 1 else 0) * (if j = k then 1 else 0)
      - (1 / 3 : ℂ) * (if i = j then 1 else 0) * (if k = l then 1 else 0)) := by
  fin_cases i
  · exact fierz_su3_0 j k l
  · exact fierz_su3_1 j k l
  · exact fierz_su3_2 j k l

/-- **Fundamental Casimir `C_F = 4/3`, by direct computation.** `Σ_a T^a T^a = (4/3) 1`. -/
theorem casimir_su3 : ∑ a, T a * T a = (4 / 3 : ℂ) • (1 : Mat 3) := by
  ext i l
  rw [Matrix.sum_apply, Fin.sum_univ_eight]
  fin_cases i <;> fin_cases l <;> simp [T, gellMann, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals first
    | linear_combination (-1 / 2 : ℂ) * I_sq + (1 / 4 : ℂ) * r3_sq
    | linear_combination (-1 / 2 : ℂ) * I_sq + r3_sq

/-- The general formula `Σ_a T^a T^a = ((N² - 1)/(2N)) 1` at `N = 3`, for the Gell-Mann generators. -/
theorem casimir_su3_general :
    ∑ a, T a * T a = ((((3 : ℕ) : ℂ) ^ 2 - 1) / (2 * ((3 : ℕ) : ℂ))) • (1 : Mat 3) :=
  casimir_fund T_isGenBasis

/-- The real Lie algebra `su(3)`: Hermitian traceless `3 x 3` complex matrices, as a real subspace. -/
abbrev su3 : Submodule ℝ (Mat 3) := herm0 3

/-- The `T^a` form a real basis of `su3`. -/
noncomputable def su3Basis : Module.Basis (Fin 8) ℝ su3 := genBasis T_isGenBasis

theorem su3Basis_apply (a : Fin 8) : (su3Basis a : Mat 3) = T a := by
  simp [su3Basis, genBasis, genVec]

/-- **`dim su(3) = 8`.** -/
theorem finrank_su3 : Module.finrank ℝ su3 = 8 := by
  rw [finrank_herm0 T_isGenBasis]; norm_num

/-- The real structure constants `f^{abc}` of the Gell-Mann generators. -/
noncomputable abbrev f3 (a b c : Fin 8) : ℝ := fR T a b c

/-- `[T^a, T^b] = i Σ_c f^{abc} T^c` for the Gell-Mann generators. -/
theorem bracket_su3 (a b : Fin 8) : T a * T b - T b * T a = I • ∑ c, ((f3 a b c : ℝ) : ℂ) • T c :=
  bracket_real T_isGenBasis a b

/-- **Adjoint Casimir `C_A = 3`.** `Σ_{c,d} f^{acd} f^{bcd} = 3 δ^{ab}`. -/
theorem casimir_adj_su3 (a b : Fin 8) :
    ∑ c, ∑ d, f3 a c d * f3 b c d = 3 * (if a = b then 1 else 0) := by
  have := casimir_adj T_isGenBasis a b
  rw [this]; norm_num

/-- `f^{123} = 1`. -/
theorem f3_012 : f3 0 1 2 = 1 := by
  simp [f3, fR, fC, T, gellMann, trace_fin_three]
  norm_num

/-- `f^{147} = 1/2`. -/
theorem f3_036 : f3 0 3 6 = 1 / 2 := by
  simp [f3, fR, fC, T, gellMann, trace_fin_three]
  norm_num

/-- `f^{458} = √3/2`. -/
theorem f3_347 : f3 3 4 7 = Real.sqrt 3 / 2 := by
  simp [f3, fR, fC, T, gellMann, trace_fin_three, r3]
  ring

/-- `f^{678} = √3/2`. -/
theorem f3_567 : f3 5 6 7 = Real.sqrt 3 / 2 := by
  simp [f3, fR, fC, T, gellMann, trace_fin_three, r3]
  ring

/-- The Gell-Mann generators are linearly independent over `ℝ`. -/
theorem T_lin_indep (c : Fin 8 → ℝ) (hc : ∑ a, (c a : ℂ) • T a = 0) : ∀ a, c a = 0 := by
  intro b
  have h2 := trace_mul_comb T_isGenBasis (fun a => (c a : ℂ)) b
  rw [hc, Matrix.mul_zero, trace_zero] at h2
  have : (c b : ℂ) = 0 := by linear_combination -2 * h2
  exact_mod_cast this

/-- A complex `3 x 3` matrix lies in `su3` iff it is a real linear combination of the `T^a`. -/
theorem mem_su3_iff (M : Mat 3) : M ∈ su3 ↔ ∃ c : Fin 8 → ℝ, M = ∑ a, (c a : ℂ) • T a := by
  constructor
  · intro hM; exact T_span M hM.1 hM.2
  · rintro ⟨c, rfl⟩
    rw [← real_comb_eq]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ⟨T_herm a, T_trace a⟩

/-- **Flagship, square E-0111.** Explicit `SU(3)`: the Gell-Mann generators `T^a = λ^a/2` are
Hermitian and traceless with `Tr(T^a T^b) = δ^{ab}/2` (`T_F = 1/2`); they lie in `su3` (the
Hermitian traceless `3 x 3` matrices), every element of `su3` is a real combination of them, real
combinations vanish only with all coefficients zero, and `dim_ℝ su3 = 8`; the Fierz identity with
`1/3`; `Σ_a T^a T^a = (4/3) 1` (`C_F = 4/3`); the structure constants `f^{abc} = -2 i Tr([T^a,T^b] T^c)`
have zero imaginary part, are antisymmetric in the first two indices, cyclic, and antisymmetric in
the last two indices (so totally antisymmetric), and give
`[T^a, T^b] = i Σ_c f^{abc} T^c`; `Σ_{c,d} f^{acd} f^{bcd} = 3 δ^{ab}` (`C_A = 3`).
General `SU(N)`, `N ≥ 1`: for every family `T` indexed by a finite type `ι : Type` with
`IsGenBasis N T`, the Fierz identity
with `1/N`, `Σ_a T^a T^a = ((N² - 1)/(2N)) 1`, the number of generators is `N² - 1`, and
`Σ_{c,d} f^{acd} f^{bcd} = N δ^{ab}`; for every `N` such a family exists (indexed by `Fin n`), and
for `N ≥ 1` the real dimension of the Hermitian traceless `N x N` matrices is `N² - 1`. -/
theorem E0111_su3_colour_factors_complete :
    (∀ a, (T a).IsHermitian) ∧
    (∀ a, (T a).trace = 0) ∧
    (∀ a b, (T a * T b).trace = if a = b then (1 / 2 : ℂ) else 0) ∧
    (∀ M : Mat 3, M ∈ su3 ↔ ∃ c : Fin 8 → ℝ, M = ∑ a, (c a : ℂ) • T a) ∧
    (∀ c : Fin 8 → ℝ, ∑ a, (c a : ℂ) • T a = 0 → ∀ a, c a = 0) ∧
    Module.finrank ℝ su3 = 8 ∧
    (∀ i j k l : Fin 3, ∑ a, T a i j * T a k l = (1 / 2 : ℂ) *
      ((if i = l then 1 else 0) * (if j = k then 1 else 0)
        - (1 / 3 : ℂ) * (if i = j then 1 else 0) * (if k = l then 1 else 0))) ∧
    ∑ a, T a * T a = (4 / 3 : ℂ) • (1 : Mat 3) ∧
    (∀ a b c, (fC T a b c).im = 0) ∧
    (∀ a b c, f3 a b c = -f3 b a c) ∧
    (∀ a b c, f3 a b c = f3 b c a) ∧
    (∀ a b c, f3 a b c = -f3 a c b) ∧
    (∀ a b, T a * T b - T b * T a = I • ∑ c, ((f3 a b c : ℝ) : ℂ) • T c) ∧
    (∀ a b, ∑ c, ∑ d, f3 a c d * f3 b c d = 3 * (if a = b then 1 else 0)) ∧
    (∀ (N : ℕ), 0 < N → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ι → Mat N),
      IsGenBasis N S →
        (∀ i j k l : Fin N, ∑ a, S a i j * S a k l = (1 / 2 : ℂ) *
          ((if i = l then 1 else 0) * (if j = k then 1 else 0)
            - (1 / N : ℂ) * (if i = j then 1 else 0) * (if k = l then 1 else 0))) ∧
        ∑ a, S a * S a = (((N : ℂ) ^ 2 - 1) / (2 * N)) • (1 : Mat N) ∧
        Fintype.card ι = N ^ 2 - 1 ∧
        (∀ a b, ∑ c, ∑ d, fR S a c d * fR S b c d = (N : ℝ) * (if a = b then 1 else 0))) ∧
    (∀ N : ℕ, ∃ (n : ℕ) (S : Fin n → Mat N), IsGenBasis N S) ∧
    (∀ N : ℕ, 0 < N → Module.finrank ℝ (herm0 N) = N ^ 2 - 1) := by
  refine ⟨T_herm, T_trace, T_orth, mem_su3_iff, T_lin_indep, finrank_su3, fierz_su3, casimir_su3,
    fC_im T_isGenBasis, fR_antisymm T, fR_cyclic T, fR_antisymm23 T, bracket_su3,
    casimir_adj_su3, ?_,
    exists_genBasis, ?_⟩
  · intro N hN ι _ _ S hS
    haveI : NeZero N := ⟨by omega⟩
    exact ⟨fierz hS, casimir_fund hS, card_eq_nat hS, casimir_adj hS⟩
  · intro N hN
    haveI : NeZero N := ⟨by omega⟩
    exact finrank_herm0_eq N

end SU3

end W23E0111

namespace W23E0043

/-!
# E-0043: gauge anomaly cancellation within one generation

Catalog statement: "Derive the cancellation of all gauge anomalies within one generation of quarks
and leptons."

Fermions are left-handed Weyl multiplets of `SU(3) × SU(2) × U(1)_Y` (`Weyl`: a colour
representation `1`, `3` or `3̄`, a weak representation `1` or `2`, a rational hypercharge). The
anomaly coefficients of a list of multiplets are defined from the representation data (dimension,
Dynkin index `T(3) = T(3̄) = T(2) = 1/2`, cubic index `A(3) = 1`, `A(3̄) = -1`):
`aSU3cubed`, `aSU3sqY`, `aSU2sqY`, `aYcubed`, `aGravY`, and `doublets` (number of `SU(2)`
doublets with colour multiplicity, whose parity is Witten's global `SU(2)` condition).

Proved:
* one generation has `15` Weyl fermions, and `16` with `ν^c` (`gen_components`);
* the coefficients of one generation `Q = (3,2,yQ)`, `u^c = (3̄,1,yu)`, `d^c = (3̄,1,yd)`,
  `L = (1,2,yL)`, `e^c = (1,1,ye)` (and with `ν^c = (1,1,ynu)`) are the familiar polynomials
  (`gen15_*`, `gen16_*`); `[SU(3)]³ = 2 - 1 - 1 = 0` and there are `4` doublets for all
  hypercharges;
* at `(1/6, -2/3, 1/3, -1/2, 1)` (and `ynu = 0`) every coefficient vanishes and the doublet count
  is even (`genSM_anomaly_free`, `genSM16_anomaly_free`); quarks alone and leptons alone fail
  `[SU(2)]² U(1)_Y`, `[U(1)_Y]³` and the doublet parity (`quarks_alone`, `leptons_alone`);
* over any field of characteristic zero the four hypercharge anomaly equations hold iff
  `yQ = yL = ye = 0, yu = -yd` or `(yQ, yu, yd, yL, ye) = yQ (1, -4, 2, -3, 6)` up to swapping
  `yu`, `yd` (`hypercharge_unique`, `hypercharge_ratios`, `gen15_anomaly_free_iff`);
* with `Q = T₃ + Y`: `Q_proton + Q_electron = 2 [SU(2)]² U(1)_Y`, so it vanishes for every
  anomaly-free assignment, and `Q_neutron = -Q_ν` (`charge_quantization`); anomaly freedom plus
  opposite charges for the conjugate singlets holds exactly at the Standard Model values
  (`sm_unique_with_pairing`);
* scope: with `ν^c` the `B - L` charges are also anomaly-free, so the uniqueness statement is for
  the 15-Weyl content (`bMinusL_scope`).
* the representation data are traces of explicit generators: `T(3) = 1/2` is the trace
  normalization of the Gell-Mann generators `W23E0111.T` (`dynkin_three_from_gellMann`); the
  antifundamental generators `T̄^a = -(T^a)ᵀ` obey the same brackets (`Tbar_bracket`), have
  `T(3̄) = 1/2` (`Tbar_dynkin`) and symmetrized cubic traces `d_{3̄} = -d_3` (`dsym_Tbar`), and
  `d_3` is not identically zero (`dsym_T_800`); the doublet generators `τ^a = σ^a/2` obey the
  `su(2)` brackets (`tau_su2`), have `T(2) = 1/2` (`tau_dynkin`) and vanishing symmetrized cubic
  traces (`tau_dsym_zero`), which is why no `[SU(2)]³` coefficient appears.

Flagship: `E0043_gauge_anomaly_cancellation_generation_complete`.
-/

/-- The `SU(3)` representations used: singlet, fundamental `3`, antifundamental `3̄`. -/
inductive ColourRep
  | one
  | three
  | threeBar
  deriving DecidableEq

/-- The `SU(2)` representations used: singlet and doublet. -/
inductive WeakRep
  | one
  | two
  deriving DecidableEq

/-- Dimension of a colour representation: `1, 3, 3`. -/
def dimC : ColourRep → ℕ
  | .one => 1
  | .three => 3
  | .threeBar => 3

/-- Cubic anomaly index `A(r)` of a colour representation (`d^{abc}` normalized by `A(3) = 1`):
`A(1) = 0`, `A(3) = 1`, `A(3̄) = -1`. -/
def anomC : ColourRep → ℚ
  | .one => 0
  | .three => 1
  | .threeBar => -1

/-- Dynkin index `T(r)` of a colour representation (`Tr(T^a T^b) = T(r) δ^{ab}`):
`T(1) = 0`, `T(3) = T(3̄) = 1/2`. -/
def dynkinC : ColourRep → ℚ
  | .one => 0
  | .three => 1 / 2
  | .threeBar => 1 / 2

/-- Dimension of a weak representation: `1, 2`. -/
def dimW : WeakRep → ℕ
  | .one => 1
  | .two => 2

/-- Dynkin index of a weak representation: `T(1) = 0`, `T(2) = 1/2`. -/
def dynkinW : WeakRep → ℚ
  | .one => 0
  | .two => 1 / 2

/-- A left-handed Weyl multiplet: colour representation, weak representation, hypercharge. -/
structure Weyl where
  colour : ColourRep
  weak : WeakRep
  hyp : ℚ

/-- `[SU(3)]³` anomaly coefficient: `Σ A(r) · dim(w)`. -/
def aSU3cubed (l : List Weyl) : ℚ :=
  (l.map fun f => anomC f.colour * (dimW f.weak : ℚ)).sum

/-- `[SU(3)]² U(1)_Y` anomaly coefficient: `Σ T(r) · dim(w) · Y`. -/
def aSU3sqY (l : List Weyl) : ℚ :=
  (l.map fun f => dynkinC f.colour * (dimW f.weak : ℚ) * f.hyp).sum

/-- `[SU(2)]² U(1)_Y` anomaly coefficient: `Σ T(w) · dim(r) · Y`. -/
def aSU2sqY (l : List Weyl) : ℚ :=
  (l.map fun f => dynkinW f.weak * (dimC f.colour : ℚ) * f.hyp).sum

/-- `[U(1)_Y]³` anomaly coefficient: `Σ dim(r) · dim(w) · Y³`. -/
def aYcubed (l : List Weyl) : ℚ :=
  (l.map fun f => (dimC f.colour : ℚ) * (dimW f.weak : ℚ) * f.hyp ^ 3).sum

/-- Mixed gravitational anomaly coefficient `[grav]² U(1)_Y`: `Σ dim(r) · dim(w) · Y`. -/
def aGravY (l : List Weyl) : ℚ :=
  (l.map fun f => (dimC f.colour : ℚ) * (dimW f.weak : ℚ) * f.hyp).sum

/-- Number of `SU(2)` doublets of Weyl fermions, counted with colour multiplicity. Witten's global
`SU(2)` anomaly condition is that this number be even; here it is only the count. -/
def doublets (l : List Weyl) : ℕ :=
  (l.map fun f => if f.weak = .two then dimC f.colour else 0).sum

/-! Additivity over concatenation. -/

theorem aSU3cubed_append (l₁ l₂ : List Weyl) :
    aSU3cubed (l₁ ++ l₂) = aSU3cubed l₁ + aSU3cubed l₂ := by
  simp [aSU3cubed]

theorem aSU3sqY_append (l₁ l₂ : List Weyl) : aSU3sqY (l₁ ++ l₂) = aSU3sqY l₁ + aSU3sqY l₂ := by
  simp [aSU3sqY]

theorem aSU2sqY_append (l₁ l₂ : List Weyl) : aSU2sqY (l₁ ++ l₂) = aSU2sqY l₁ + aSU2sqY l₂ := by
  simp [aSU2sqY]

theorem aYcubed_append (l₁ l₂ : List Weyl) : aYcubed (l₁ ++ l₂) = aYcubed l₁ + aYcubed l₂ := by
  simp [aYcubed]

theorem aGravY_append (l₁ l₂ : List Weyl) : aGravY (l₁ ++ l₂) = aGravY l₁ + aGravY l₂ := by
  simp [aGravY]

theorem doublets_append (l₁ l₂ : List Weyl) : doublets (l₁ ++ l₂) = doublets l₁ + doublets l₂ := by
  simp [doublets]

/-! One generation. -/

/-- The quark multiplets of one generation: `Q = (3, 2, yQ)`, `u^c = (3̄, 1, yu)`,
`d^c = (3̄, 1, yd)`. -/
def quarks (yQ yu yd : ℚ) : List Weyl :=
  [⟨.three, .two, yQ⟩, ⟨.threeBar, .one, yu⟩, ⟨.threeBar, .one, yd⟩]

/-- The lepton multiplets of one generation: `L = (1, 2, yL)`, `e^c = (1, 1, ye)`. -/
def leptons (yL ye : ℚ) : List Weyl :=
  [⟨.one, .two, yL⟩, ⟨.one, .one, ye⟩]

/-- One generation of 15 left-handed Weyl fermions with symbolic hypercharges. -/
def gen15 (yQ yu yd yL ye : ℚ) : List Weyl := quarks yQ yu yd ++ leptons yL ye

/-- One generation with a sterile `ν^c = (1, 1, ynu)` added (16 Weyl fermions). -/
def gen16 (yQ yu yd yL ye ynu : ℚ) : List Weyl := gen15 yQ yu yd yL ye ++ [⟨.one, .one, ynu⟩]

/-- Number of Weyl fermions (field components) in a list of multiplets: `Σ dim(r) · dim(w)`. -/
def components (l : List Weyl) : ℕ :=
  (l.map fun f => dimC f.colour * dimW f.weak).sum

/-- One generation has `15` Weyl fermions, and `16` with `ν^c`. -/
theorem gen_components (yQ yu yd yL ye ynu : ℚ) :
    components (gen15 yQ yu yd yL ye) = 15 ∧ components (gen16 yQ yu yd yL ye ynu) = 16 := by
  constructor <;> rfl

section Formulas

variable (yQ yu yd yL ye ynu : ℚ)

theorem gen15_aSU3cubed : aSU3cubed (gen15 yQ yu yd yL ye) = 2 * 1 + 1 * (-1) + 1 * (-1) := by
  simp [aSU3cubed, gen15, quarks, leptons, anomC, dimW]; norm_num

theorem gen15_aSU3cubed_eq_zero : aSU3cubed (gen15 yQ yu yd yL ye) = 0 := by
  rw [gen15_aSU3cubed]; norm_num

theorem gen15_aSU3sqY : aSU3sqY (gen15 yQ yu yd yL ye) = (1 / 2) * (2 * yQ + yu + yd) := by
  simp [aSU3sqY, gen15, quarks, leptons, dynkinC, dimW]; ring

theorem gen15_aSU2sqY : aSU2sqY (gen15 yQ yu yd yL ye) = (1 / 2) * (3 * yQ + yL) := by
  simp [aSU2sqY, gen15, quarks, leptons, dynkinW, dimC]; ring

theorem gen15_aYcubed : aYcubed (gen15 yQ yu yd yL ye) =
    6 * yQ ^ 3 + 3 * yu ^ 3 + 3 * yd ^ 3 + 2 * yL ^ 3 + ye ^ 3 := by
  simp [aYcubed, gen15, quarks, leptons, dimC, dimW]; ring

theorem gen15_aGravY : aGravY (gen15 yQ yu yd yL ye) =
    6 * yQ + 3 * yu + 3 * yd + 2 * yL + ye := by
  simp [aGravY, gen15, quarks, leptons, dimC, dimW]; ring

theorem gen15_doublets : doublets (gen15 yQ yu yd yL ye) = 4 := by
  simp [doublets, gen15, quarks, leptons, dimC]

theorem gen16_aSU3cubed_eq_zero : aSU3cubed (gen16 yQ yu yd yL ye ynu) = 0 := by
  rw [gen16, aSU3cubed_append, gen15_aSU3cubed_eq_zero]; simp [aSU3cubed, anomC]

theorem gen16_aSU3sqY : aSU3sqY (gen16 yQ yu yd yL ye ynu) = (1 / 2) * (2 * yQ + yu + yd) := by
  rw [gen16, aSU3sqY_append, gen15_aSU3sqY]; simp [aSU3sqY, dynkinC]

theorem gen16_aSU2sqY : aSU2sqY (gen16 yQ yu yd yL ye ynu) = (1 / 2) * (3 * yQ + yL) := by
  rw [gen16, aSU2sqY_append, gen15_aSU2sqY]; simp [aSU2sqY, dynkinW]

theorem gen16_aYcubed : aYcubed (gen16 yQ yu yd yL ye ynu) =
    6 * yQ ^ 3 + 3 * yu ^ 3 + 3 * yd ^ 3 + 2 * yL ^ 3 + ye ^ 3 + ynu ^ 3 := by
  rw [gen16, aYcubed_append, gen15_aYcubed]; simp [aYcubed, dimC, dimW]

theorem gen16_aGravY : aGravY (gen16 yQ yu yd yL ye ynu) =
    6 * yQ + 3 * yu + 3 * yd + 2 * yL + ye + ynu := by
  rw [gen16, aGravY_append, gen15_aGravY]; simp [aGravY, dimC, dimW]

theorem gen16_doublets : doublets (gen16 yQ yu yd yL ye ynu) = 4 := by
  rw [gen16, doublets_append, gen15_doublets]; simp [doublets]

end Formulas

/-! The Standard Model values. -/

/-- One Standard Model generation: `(yQ, yu, yd, yL, ye) = (1/6, -2/3, 1/3, -1/2, 1)`. -/
def genSM : List Weyl := gen15 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1

/-- **All six anomalies cancel in one Standard Model generation**: the four local anomaly
coefficients and the gravitational one vanish, and the number of `SU(2)` doublets is `4`, which
is even. -/
theorem genSM_anomaly_free :
    aSU3cubed genSM = 0 ∧ aSU3sqY genSM = 0 ∧ aSU2sqY genSM = 0 ∧ aYcubed genSM = 0 ∧
      aGravY genSM = 0 ∧ doublets genSM = 4 ∧ Even (doublets genSM) := by
  refine ⟨gen15_aSU3cubed_eq_zero _ _ _ _ _, ?_, ?_, ?_, ?_, gen15_doublets _ _ _ _ _, ?_⟩
  · rw [genSM, gen15_aSU3sqY]; norm_num
  · rw [genSM, gen15_aSU2sqY]; norm_num
  · rw [genSM, gen15_aYcubed]; norm_num
  · rw [genSM, gen15_aGravY]; norm_num
  · rw [genSM, gen15_doublets]; exact ⟨2, rfl⟩

/-- **With a sterile `ν^c` of hypercharge `0`** the six anomalies also cancel (16 Weyl
fermions). -/
theorem genSM16_anomaly_free :
    aSU3cubed (gen16 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1 0) = 0 ∧
      aSU3sqY (gen16 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1 0) = 0 ∧
      aSU2sqY (gen16 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1 0) = 0 ∧
      aYcubed (gen16 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1 0) = 0 ∧
      aGravY (gen16 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1 0) = 0 ∧
      Even (doublets (gen16 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1 0)) := by
  refine ⟨gen16_aSU3cubed_eq_zero _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gen16_aSU3sqY]; norm_num
  · rw [gen16_aSU2sqY]; norm_num
  · rw [gen16_aYcubed]; norm_num
  · rw [gen16_aGravY]; norm_num
  · rw [gen16_doublets]; exact ⟨2, rfl⟩

/-- **Quarks alone are anomalous** (Standard Model values): `[SU(2)]² U(1)_Y = 1/4`,
`[U(1)_Y]³ = -3/4`, and `3` doublets (odd). Their `[SU(3)]³`, `[SU(3)]² U(1)_Y` and
gravitational coefficients are `0`. -/
theorem quarks_alone :
    aSU2sqY (quarks (1 / 6) (-2 / 3) (1 / 3)) = 1 / 4 ∧
      aYcubed (quarks (1 / 6) (-2 / 3) (1 / 3)) = -3 / 4 ∧
      doublets (quarks (1 / 6) (-2 / 3) (1 / 3)) = 3 ∧
      ¬ Even (doublets (quarks (1 / 6) (-2 / 3) (1 / 3))) ∧
      aSU3cubed (quarks (1 / 6) (-2 / 3) (1 / 3)) = 0 ∧
      aSU3sqY (quarks (1 / 6) (-2 / 3) (1 / 3)) = 0 ∧
      aGravY (quarks (1 / 6) (-2 / 3) (1 / 3)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [aSU2sqY, quarks, dynkinW, dimC]; norm_num
  · simp [aYcubed, quarks, dimC, dimW]; norm_num
  · simp [doublets, quarks, dimC]
  · simp [doublets, quarks, dimC]; decide
  · simp [aSU3cubed, quarks, anomC, dimW]; norm_num
  · simp [aSU3sqY, quarks, dynkinC, dimW]; norm_num
  · simp [aGravY, quarks, dimC, dimW]; norm_num

/-- **Leptons alone are anomalous** (Standard Model values): `[SU(2)]² U(1)_Y = -1/4`,
`[U(1)_Y]³ = 3/4`, and `1` doublet (odd). Their `[SU(3)]³`, `[SU(3)]² U(1)_Y` and
gravitational coefficients are `0`. -/
theorem leptons_alone :
    aSU2sqY (leptons (-1 / 2) 1) = -1 / 4 ∧ aYcubed (leptons (-1 / 2) 1) = 3 / 4 ∧
      doublets (leptons (-1 / 2) 1) = 1 ∧ ¬ Even (doublets (leptons (-1 / 2) 1)) ∧
      aSU3cubed (leptons (-1 / 2) 1) = 0 ∧ aSU3sqY (leptons (-1 / 2) 1) = 0 ∧
      aGravY (leptons (-1 / 2) 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [aSU2sqY, leptons, dynkinW, dimC]; norm_num
  · simp [aYcubed, leptons, dimC, dimW]; norm_num
  · simp [doublets, leptons, dimC]
  · simp [doublets, leptons, dimC]
  · simp [aSU3cubed, leptons, anomC]
  · simp [aSU3sqY, leptons, dynkinC]
  · simp [aGravY, leptons, dimC, dimW]; norm_num

/-! Uniqueness of the hypercharges. -/

/-- **The anomaly equations force the Standard Model hypercharge ratios.** Over any field `K` of
characteristic zero, the four equations `2 yQ + yu + yd = 0` (`[SU(3)]² U(1)_Y`),
`3 yQ + yL = 0` (`[SU(2)]² U(1)_Y`), `6 yQ + 3 yu + 3 yd + 2 yL + ye = 0` (gravitational) and
`6 yQ³ + 3 yu³ + 3 yd³ + 2 yL³ + ye³ = 0` (`[U(1)_Y]³`) hold if and only if either
`yQ = yL = ye = 0` and `yu = -yd`, or `yL = -3 yQ`, `ye = 6 yQ` and
`(yu, yd) = (-4 yQ, 2 yQ)` or `(2 yQ, -4 yQ)`. -/
theorem hypercharge_unique {K : Type*} [Field K] [CharZero K] (yQ yu yd yL ye : K) :
    (2 * yQ + yu + yd = 0 ∧ 3 * yQ + yL = 0 ∧ 6 * yQ + 3 * yu + 3 * yd + 2 * yL + ye = 0 ∧
        6 * yQ ^ 3 + 3 * yu ^ 3 + 3 * yd ^ 3 + 2 * yL ^ 3 + ye ^ 3 = 0) ↔
      (yQ = 0 ∧ yL = 0 ∧ ye = 0 ∧ yu = -yd) ∨
        (yL = -3 * yQ ∧ ye = 6 * yQ ∧
          ((yu = -4 * yQ ∧ yd = 2 * yQ) ∨ (yu = 2 * yQ ∧ yd = -4 * yQ))) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hL : yL = -3 * yQ := by linear_combination h2
    have hd : yd = -2 * yQ - yu := by linear_combination h1
    subst hL hd
    have he : ye = 6 * yQ := by linear_combination h3
    subst he
    have key : 18 * (yQ * ((yu + 4 * yQ) * (yu - 2 * yQ))) = 0 := by linear_combination -h4
    have h18 : (18 : K) ≠ 0 := by norm_num
    rcases mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left h18) with h | h
    · subst h
      left; refine ⟨rfl, by ring, by ring, by ring⟩
    · rcases mul_eq_zero.1 h with h' | h'
      · right; refine ⟨rfl, rfl, Or.inl ⟨by linear_combination h', by linear_combination -h'⟩⟩
      · right; refine ⟨rfl, rfl, Or.inr ⟨by linear_combination h', by linear_combination -h'⟩⟩
  · rintro (⟨hQ, hL, he, hu⟩ | ⟨hL, he, ⟨hu, hd⟩ | ⟨hu, hd⟩⟩)
    · subst hQ hL he hu; refine ⟨by ring, by ring, by ring, by ring⟩
    · subst hL he hu hd; refine ⟨by ring, by ring, by ring, by ring⟩
    · subst hL he hu hd; refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Nonzero normalization.** Over any field of characteristic zero, if the four anomaly
equations hold and `yQ ≠ 0`, then `(yQ, yu, yd, yL, ye) = yQ · (1, -4, 2, -3, 6)` or
`yQ · (1, 2, -4, -3, 6)` (the same up to swapping `yu`, `yd`). -/
theorem hypercharge_ratios {K : Type*} [Field K] [CharZero K] {yQ yu yd yL ye : K}
    (h1 : 2 * yQ + yu + yd = 0) (h2 : 3 * yQ + yL = 0)
    (h3 : 6 * yQ + 3 * yu + 3 * yd + 2 * yL + ye = 0)
    (h4 : 6 * yQ ^ 3 + 3 * yu ^ 3 + 3 * yd ^ 3 + 2 * yL ^ 3 + ye ^ 3 = 0) (hQ : yQ ≠ 0) :
    (yu = -4 * yQ ∧ yd = 2 * yQ ∧ yL = -3 * yQ ∧ ye = 6 * yQ) ∨
      (yu = 2 * yQ ∧ yd = -4 * yQ ∧ yL = -3 * yQ ∧ ye = 6 * yQ) := by
  rcases (hypercharge_unique yQ yu yd yL ye).1 ⟨h1, h2, h3, h4⟩ with h | ⟨hL, he, h | h⟩
  · exact absurd h.1 hQ
  · exact Or.inl ⟨h.1, h.2, hL, he⟩
  · exact Or.inr ⟨h.1, h.2, hL, he⟩

/-- **Uniqueness in terms of the anomaly coefficients** of the 15-Weyl generation (over `ℚ`):
`[SU(3)]² U(1)_Y`, `[SU(2)]² U(1)_Y`, gravitational and `[U(1)_Y]³` coefficients all vanish if
and only if the hypercharges are of one of the two forms of `hypercharge_unique`. -/
theorem gen15_anomaly_free_iff (yQ yu yd yL ye : ℚ) :
    (aSU3sqY (gen15 yQ yu yd yL ye) = 0 ∧ aSU2sqY (gen15 yQ yu yd yL ye) = 0 ∧
        aGravY (gen15 yQ yu yd yL ye) = 0 ∧ aYcubed (gen15 yQ yu yd yL ye) = 0) ↔
      (yQ = 0 ∧ yL = 0 ∧ ye = 0 ∧ yu = -yd) ∨
        (yL = -3 * yQ ∧ ye = 6 * yQ ∧
          ((yu = -4 * yQ ∧ yd = 2 * yQ) ∨ (yu = 2 * yQ ∧ yd = -4 * yQ))) := by
  rw [gen15_aSU3sqY, gen15_aSU2sqY, gen15_aGravY, gen15_aYcubed, ← hypercharge_unique]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linear_combination 2 * h1, by linear_combination 2 * h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linear_combination (1 / 2 : ℚ) * h1, by linear_combination (1 / 2 : ℚ) * h2, h3, h4⟩

/-! Electric charge `Q = T₃ + Y`. -/

/-- Up-quark charge `Q_u = 1/2 + yQ` (upper component of `Q`). -/
def chargeU (yQ : ℚ) : ℚ := 1 / 2 + yQ

/-- Down-quark charge `Q_d = -1/2 + yQ` (lower component of `Q`). -/
def chargeD (yQ : ℚ) : ℚ := -1 / 2 + yQ

/-- Neutrino charge `Q_ν = 1/2 + yL` (upper component of `L`). -/
def chargeNu (yL : ℚ) : ℚ := 1 / 2 + yL

/-- Electron charge `Q_e = -1/2 + yL` (lower component of `L`). -/
def chargeE (yL : ℚ) : ℚ := -1 / 2 + yL

/-- Proton charge `2 Q_u + Q_d`. -/
def chargeProton (yQ : ℚ) : ℚ := 2 * chargeU yQ + chargeD yQ

/-- Neutron charge `Q_u + 2 Q_d`. -/
def chargeNeutron (yQ : ℚ) : ℚ := chargeU yQ + 2 * chargeD yQ

/-- `Q_proton + Q_electron = 2 · [SU(2)]² U(1)_Y` for every 15-Weyl hypercharge assignment. -/
theorem proton_electron_eq (yQ yu yd yL ye : ℚ) :
    chargeProton yQ + chargeE yL = 2 * aSU2sqY (gen15 yQ yu yd yL ye) := by
  rw [gen15_aSU2sqY]; simp only [chargeProton, chargeU, chargeD, chargeE]; ring

/-- **Charge quantization.** If the `[SU(2)]² U(1)_Y` anomaly of the 15-Weyl generation vanishes
(in particular for every anomaly-free assignment), then `Q_proton + Q_electron = 0` and
`Q_neutron = -Q_ν`. -/
theorem charge_quantization {yQ yu yd yL ye : ℚ} (h : aSU2sqY (gen15 yQ yu yd yL ye) = 0) :
    chargeProton yQ + chargeE yL = 0 ∧ chargeNeutron yQ = -chargeNu yL := by
  have h2 : 3 * yQ + yL = 0 := by
    rw [gen15_aSU2sqY] at h; linear_combination 2 * h
  refine ⟨?_, ?_⟩
  · simp only [chargeProton, chargeU, chargeD, chargeE]; linear_combination h2
  · simp only [chargeNeutron, chargeU, chargeD, chargeNu]; linear_combination h2

/-- At the Standard Model values: `Q_u = 2/3`, `Q_d = -1/3`, `Q_e = -1`, `Q_ν = 0`, proton
charge `1`, neutron charge `0`, and the conjugate singlets carry the opposite charges of their
doublet partners: `yu = -Q_u`, `yd = -Q_d`, `ye = -Q_e`. -/
theorem sm_charges :
    chargeU (1 / 6) = 2 / 3 ∧ chargeD (1 / 6) = -1 / 3 ∧ chargeE (-1 / 2) = -1 ∧
      chargeNu (-1 / 2) = 0 ∧ chargeProton (1 / 6) = 1 ∧ chargeNeutron (1 / 6) = 0 ∧
      (-2 / 3 : ℚ) = -chargeU (1 / 6) ∧ (1 / 3 : ℚ) = -chargeD (1 / 6) ∧
      (1 : ℚ) = -chargeE (-1 / 2) := by
  simp only [chargeU, chargeD, chargeE, chargeNu, chargeProton, chargeNeutron]
  norm_num

/-- **Anomaly freedom plus charge conjugate pairing fixes the Standard Model.** For the 15-Weyl
generation over `ℚ`: the four hypercharge anomaly coefficients vanish and the conjugate singlets
carry the opposite charges of their doublet partners (`yu = -Q_u`, `yd = -Q_d`, `ye = -Q_e`) if
and only if `(yQ, yu, yd, yL, ye) = (1/6, -2/3, 1/3, -1/2, 1)`. -/
theorem sm_unique_with_pairing (yQ yu yd yL ye : ℚ) :
    ((aSU3sqY (gen15 yQ yu yd yL ye) = 0 ∧ aSU2sqY (gen15 yQ yu yd yL ye) = 0 ∧
        aGravY (gen15 yQ yu yd yL ye) = 0 ∧ aYcubed (gen15 yQ yu yd yL ye) = 0) ∧
      yu = -chargeU yQ ∧ yd = -chargeD yQ ∧ ye = -chargeE yL) ↔
      (yQ = 1 / 6 ∧ yu = -2 / 3 ∧ yd = 1 / 3 ∧ yL = -1 / 2 ∧ ye = 1) := by
  rw [gen15_anomaly_free_iff]
  simp only [chargeU, chargeD, chargeE]
  constructor
  · rintro ⟨h | ⟨hL, he, h | h⟩, hu, hd, he'⟩
    · obtain ⟨hQ, hL, he, -⟩ := h
      subst hQ hL he
      norm_num at he'
    · obtain ⟨hu', hd'⟩ := h
      have hQ : yQ = 1 / 6 := by linear_combination (hu' - hu) / 3
      subst hQ
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> linarith
    · obtain ⟨hu', hd'⟩ := h
      have hQ : yQ = -1 / 6 := by linear_combination (hu - hu') / 3
      subst hQ
      have : ye = -1 := by linarith
      have : ye = 0 := by linarith
      linarith
  · rintro ⟨hQ, hu, hd, hL, he⟩
    subst hQ hu hd hL he
    refine ⟨Or.inr ⟨by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩, ?_, ?_, ?_⟩ <;>
      norm_num

/-! Scope: the sterile neutrino opens a second direction. -/

/-- **`B - L` is anomaly-free only with `ν^c`.** With 16 Weyl fermions the charges
`(1/3, -1/3, -1/3, -1, 1, 1)` cancel all five local and gravitational anomalies, so uniqueness
needs the 15-Weyl content; with 15 Weyl fermions the charges `(1/3, -1/3, -1/3, -1, 1)` have
gravitational coefficient `-1 ≠ 0`. -/
theorem bMinusL_scope :
    aSU3cubed (gen16 (1 / 3) (-1 / 3) (-1 / 3) (-1) 1 1) = 0 ∧
      aSU3sqY (gen16 (1 / 3) (-1 / 3) (-1 / 3) (-1) 1 1) = 0 ∧
      aSU2sqY (gen16 (1 / 3) (-1 / 3) (-1 / 3) (-1) 1 1) = 0 ∧
      aYcubed (gen16 (1 / 3) (-1 / 3) (-1 / 3) (-1) 1 1) = 0 ∧
      aGravY (gen16 (1 / 3) (-1 / 3) (-1 / 3) (-1) 1 1) = 0 ∧
      aGravY (gen15 (1 / 3) (-1 / 3) (-1 / 3) (-1) 1) = -1 := by
  refine ⟨gen16_aSU3cubed_eq_zero _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gen16_aSU3sqY]; norm_num
  · rw [gen16_aSU2sqY]; norm_num
  · rw [gen16_aYcubed]; norm_num
  · rw [gen16_aGravY]; norm_num
  · rw [gen15_aGravY]; norm_num

section RepresentationData

open Matrix Complex

/-- The Dynkin index `dynkinC .three = 1/2` is the trace normalization of the Gell-Mann generators:
`Tr(T^a T^b) = T(3) δ^{ab}`. -/
theorem dynkin_three_from_gellMann (a b : Fin 8) :
    (W23E0111.T a * W23E0111.T b).trace = (dynkinC .three : ℂ) * (if a = b then 1 else 0) := by
  rw [W23E0111.T_orth]; split_ifs <;> simp [dynkinC]

/-- Generators of the antifundamental representation `3̄`: `T̄^a = -(T^a)ᵀ`. -/
noncomputable def Tbar (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ := -(W23E0111.T a)ᵀ

/-- `3̄` represents the same Lie algebra: `[T̄^a, T̄^b] = i Σ_c f^{abc} T̄^c`. -/
theorem Tbar_bracket (a b : Fin 8) :
    Tbar a * Tbar b - Tbar b * Tbar a = I • ∑ c, ((W23E0111.f3 a b c : ℝ) : ℂ) • Tbar c := by
  have e1 : Tbar a * Tbar b - Tbar b * Tbar a =
      -(W23E0111.T a * W23E0111.T b - W23E0111.T b * W23E0111.T a)ᵀ := by
    simp only [Tbar, neg_mul_neg, ← transpose_mul, transpose_sub]; abel
  rw [e1, W23E0111.bracket_su3 a b]
  simp [Tbar, Matrix.transpose_sum, Finset.sum_neg_distrib]

/-- The Dynkin index of `3̄` is `dynkinC .threeBar = 1/2`: `Tr(T̄^a T̄^b) = T(3̄) δ^{ab}`. -/
theorem Tbar_dynkin (a b : Fin 8) :
    (Tbar a * Tbar b).trace = (dynkinC .threeBar : ℂ) * (if a = b then 1 else 0) := by
  simp only [Tbar, neg_mul_neg, ← transpose_mul, trace_transpose]
  rw [trace_mul_comm, W23E0111.T_orth]; split_ifs <;> simp [dynkinC]

/-- Symmetrized cubic trace `d_R(a, b, c) = Tr(R^a {R^b, R^c})` of a family of matrices. -/
noncomputable def dsym {n : ℕ} (R : Fin 8 → Matrix (Fin n) (Fin n) ℂ) (a b c : Fin 8) : ℂ :=
  (R a * (R b * R c + R c * R b)).trace

/-- For all square complex matrices:
`Tr((-Aᵀ) ((-Bᵀ)(-Cᵀ) + (-Cᵀ)(-Bᵀ))) = -Tr(A (B C + C B))`. -/
theorem trace_neg_transpose_cubic {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ) :
    ((-Aᵀ) * ((-Bᵀ) * (-Cᵀ) + (-Cᵀ) * (-Bᵀ))).trace = -(A * (B * C + C * B)).trace := by
  rw [neg_mul_neg, neg_mul_neg, ← transpose_mul, ← transpose_mul, ← transpose_add, neg_mul,
    ← transpose_mul, trace_neg, trace_transpose, trace_mul_comm, add_comm (C * B)]

/-- The cubic anomaly index of `3̄` relative to `3` is `anomC .threeBar = -1`:
`d_{3̄}(a, b, c) = A(3̄) d_3(a, b, c)` for all `a, b, c`. -/
theorem dsym_Tbar (a b c : Fin 8) :
    dsym Tbar a b c = (anomC .threeBar : ℂ) * dsym W23E0111.T a b c := by
  simp only [dsym, Tbar]
  rw [trace_neg_transpose_cubic]
  simp [anomC]

/-- The fundamental's symmetrized cubic trace is not identically zero:
`d_3(8, 1, 1) = Tr(T^8 {T^1, T^1}) = 1/(2√3)` (indices `7, 0, 0`), so the `[SU(3)]³` cancellation
`2·1 + 1·(-1) + 1·(-1) = 0` is a balance and not a triviality. -/
theorem dsym_T_800 : dsym W23E0111.T 7 0 0 = W23E0111.r3 / 2 ∧ dsym W23E0111.T 7 0 0 ≠ 0 := by
  have hv : dsym W23E0111.T 7 0 0 = W23E0111.r3 / 2 := by
    simp [dsym, W23E0111.T, W23E0111.gellMann, trace_fin_three]
    ring
  refine ⟨hv, ?_⟩
  rw [hv]
  have : W23E0111.r3 ≠ 0 := by
    unfold W23E0111.r3
    exact Complex.ofReal_ne_zero.2 (by positivity)
  exact div_ne_zero this two_ne_zero

/-- The weak generators on the doublet, `τ^a = σ^a / 2` (Pauli matrices). -/
noncomputable def tau : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![(1 / 2 : ℂ) • !![0, 1; 1, 0], (1 / 2 : ℂ) • !![0, -I; I, 0], (1 / 2 : ℂ) • !![1, 0; 0, -1]]

/-- The `τ^a` represent `su(2)`: `[τ^1, τ^2] = i τ^3`, `[τ^2, τ^3] = i τ^1`, `[τ^3, τ^1] = i τ^2`;
each is traceless. -/
theorem tau_su2 :
    tau 0 * tau 1 - tau 1 * tau 0 = I • tau 2 ∧ tau 1 * tau 2 - tau 2 * tau 1 = I • tau 0 ∧
      tau 2 * tau 0 - tau 0 * tau 2 = I • tau 1 ∧ ∀ a, (tau a).trace = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [tau] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [tau] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [tau] <;> ring_nf <;> simp [I_sq] <;> ring
  · intro a; fin_cases a <;> simp [tau, trace_fin_two]

/-- The Dynkin index of the doublet is `dynkinW .two = 1/2`: `Tr(τ^a τ^b) = T(2) δ^{ab}`. -/
theorem tau_dynkin (a b : Fin 3) :
    (tau a * tau b).trace = (dynkinW .two : ℂ) * (if a = b then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> simp [tau, dynkinW, trace_fin_two]
  · ring
  · linear_combination (-1 / 2 : ℂ) * I_mul_I
  · ring

/-- The doublet has no cubic anomaly: `Tr(τ^a {τ^b, τ^c}) = 0` for all `a, b, c`. -/
theorem tau_dsym_zero (a b c : Fin 3) : (tau a * (tau b * tau c + tau c * tau b)).trace = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [tau, trace_fin_two] <;> ring

end RepresentationData

/-- **E-0043 flagship.** (1) For all rational hypercharges the anomaly coefficients of one
generation (15 Weyl fermions, and 16 with `ν^c`) are: `[SU(3)]³ = 2·1 + 1·(-1) + 1·(-1) = 0`,
`[SU(3)]² U(1)_Y = (2 yQ + yu + yd)/2`, `[SU(2)]² U(1)_Y = (3 yQ + yL)/2`,
`[U(1)_Y]³ = 6 yQ³ + 3 yu³ + 3 yd³ + 2 yL³ + ye³ (+ ynu³)`,
`grav² U(1)_Y = 6 yQ + 3 yu + 3 yd + 2 yL + ye (+ ynu)`, and `4` doublets. (2) All of them vanish,
with an even doublet count, at `(1/6, -2/3, 1/3, -1/2, 1)` (and `ynu = 0`). (3) Quarks alone and
leptons alone fail `[SU(2)]² U(1)_Y`, `[U(1)_Y]³` and the doublet parity. (4) Over every field
`K : Type` of characteristic zero the four hypercharge equations hold iff the hypercharges are
trivial-leptonless (`yQ = yL = ye = 0`, `yu = -yd`) or `yQ (1, -4, 2, -3, 6)` up to swapping
`yu`, `yd`; the same over `ℚ` in terms of the anomaly coefficients. (5) With `Q = T₃ + Y`, a
vanishing `[SU(2)]² U(1)_Y` coefficient gives `Q_proton + Q_electron = 0` and
`Q_neutron = -Q_ν`; anomaly freedom plus opposite charges of the conjugate singlets holds exactly
at the Standard Model values. (6) With `ν^c`, the `B - L` charges `(1/3, -1/3, -1/3, -1, 1, 1)` make all five
coefficients vanish; without `ν^c`, `(1/3, -1/3, -1/3, -1, 1)` has gravitational coefficient
`-1`. (7) The representation data are traces of explicit generators: `Tr(T^a T^b) = T(3) δ^{ab}`
for the Gell-Mann generators; `T̄^a = -(T^a)ᵀ` satisfies the same brackets, has
`Tr(T̄^a T̄^b) = T(3̄) δ^{ab}` and `d_{3̄} = A(3̄) d_3` for the symmetrized cubic traces, with
`d_3(8, 1, 1) ≠ 0`; the doublet generators `τ^a = σ^a/2` satisfy the `su(2)` brackets, are
traceless, have `Tr(τ^a τ^b) = T(2) δ^{ab}` and `Tr(τ^a {τ^b, τ^c}) = 0`. (8) One generation has
`15` Weyl fermions, and `16` with `ν^c`. -/
theorem E0043_gauge_anomaly_cancellation_generation_complete :
    (∀ yQ yu yd yL ye : ℚ,
      aSU3cubed (gen15 yQ yu yd yL ye) = 2 * 1 + 1 * (-1) + 1 * (-1) ∧
      aSU3cubed (gen15 yQ yu yd yL ye) = 0 ∧
      aSU3sqY (gen15 yQ yu yd yL ye) = (1 / 2) * (2 * yQ + yu + yd) ∧
      aSU2sqY (gen15 yQ yu yd yL ye) = (1 / 2) * (3 * yQ + yL) ∧
      aYcubed (gen15 yQ yu yd yL ye) = 6 * yQ ^ 3 + 3 * yu ^ 3 + 3 * yd ^ 3 + 2 * yL ^ 3 + ye ^ 3 ∧
      aGravY (gen15 yQ yu yd yL ye) = 6 * yQ + 3 * yu + 3 * yd + 2 * yL + ye ∧
      doublets (gen15 yQ yu yd yL ye) = 4) ∧
    (∀ yQ yu yd yL ye ynu : ℚ,
      aSU3cubed (gen16 yQ yu yd yL ye ynu) = 0 ∧
      aSU3sqY (gen16 yQ yu yd yL ye ynu) = (1 / 2) * (2 * yQ + yu + yd) ∧
      aSU2sqY (gen16 yQ yu yd yL ye ynu) = (1 / 2) * (3 * yQ + yL) ∧
      aYcubed (gen16 yQ yu yd yL ye ynu) =
        6 * yQ ^ 3 + 3 * yu ^ 3 + 3 * yd ^ 3 + 2 * yL ^ 3 + ye ^ 3 + ynu ^ 3 ∧
      aGravY (gen16 yQ yu yd yL ye ynu) = 6 * yQ + 3 * yu + 3 * yd + 2 * yL + ye + ynu ∧
      doublets (gen16 yQ yu yd yL ye ynu) = 4) ∧
    (aSU3cubed genSM = 0 ∧ aSU3sqY genSM = 0 ∧ aSU2sqY genSM = 0 ∧ aYcubed genSM = 0 ∧
      aGravY genSM = 0 ∧ doublets genSM = 4 ∧ Even (doublets genSM)) ∧
    (aSU3cubed (gen16 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1 0) = 0 ∧
      aSU3sqY (gen16 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1 0) = 0 ∧
      aSU2sqY (gen16 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1 0) = 0 ∧
      aYcubed (gen16 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1 0) = 0 ∧
      aGravY (gen16 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1 0) = 0 ∧
      Even (doublets (gen16 (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1 0))) ∧
    (aSU2sqY (quarks (1 / 6) (-2 / 3) (1 / 3)) = 1 / 4 ∧
      aYcubed (quarks (1 / 6) (-2 / 3) (1 / 3)) = -3 / 4 ∧
      doublets (quarks (1 / 6) (-2 / 3) (1 / 3)) = 3 ∧
      ¬ Even (doublets (quarks (1 / 6) (-2 / 3) (1 / 3)))) ∧
    (aSU2sqY (leptons (-1 / 2) 1) = -1 / 4 ∧ aYcubed (leptons (-1 / 2) 1) = 3 / 4 ∧
      doublets (leptons (-1 / 2) 1) = 1 ∧ ¬ Even (doublets (leptons (-1 / 2) 1))) ∧
    (∀ (K : Type) [Field K] [CharZero K] (yQ yu yd yL ye : K),
      (2 * yQ + yu + yd = 0 ∧ 3 * yQ + yL = 0 ∧ 6 * yQ + 3 * yu + 3 * yd + 2 * yL + ye = 0 ∧
          6 * yQ ^ 3 + 3 * yu ^ 3 + 3 * yd ^ 3 + 2 * yL ^ 3 + ye ^ 3 = 0) ↔
        (yQ = 0 ∧ yL = 0 ∧ ye = 0 ∧ yu = -yd) ∨
          (yL = -3 * yQ ∧ ye = 6 * yQ ∧
            ((yu = -4 * yQ ∧ yd = 2 * yQ) ∨ (yu = 2 * yQ ∧ yd = -4 * yQ)))) ∧
    (∀ yQ yu yd yL ye : ℚ,
      (aSU3sqY (gen15 yQ yu yd yL ye) = 0 ∧ aSU2sqY (gen15 yQ yu yd yL ye) = 0 ∧
          aGravY (gen15 yQ yu yd yL ye) = 0 ∧ aYcubed (gen15 yQ yu yd yL ye) = 0) ↔
        (yQ = 0 ∧ yL = 0 ∧ ye = 0 ∧ yu = -yd) ∨
          (yL = -3 * yQ ∧ ye = 6 * yQ ∧
            ((yu = -4 * yQ ∧ yd = 2 * yQ) ∨ (yu = 2 * yQ ∧ yd = -4 * yQ)))) ∧
    (∀ yQ yu yd yL ye : ℚ, aSU2sqY (gen15 yQ yu yd yL ye) = 0 →
      chargeProton yQ + chargeE yL = 0 ∧ chargeNeutron yQ = -chargeNu yL) ∧
    (chargeU (1 / 6) = 2 / 3 ∧ chargeD (1 / 6) = -1 / 3 ∧ chargeE (-1 / 2) = -1 ∧
      chargeNu (-1 / 2) = 0 ∧ chargeProton (1 / 6) = 1 ∧ chargeNeutron (1 / 6) = 0) ∧
    (∀ yQ yu yd yL ye : ℚ,
      ((aSU3sqY (gen15 yQ yu yd yL ye) = 0 ∧ aSU2sqY (gen15 yQ yu yd yL ye) = 0 ∧
          aGravY (gen15 yQ yu yd yL ye) = 0 ∧ aYcubed (gen15 yQ yu yd yL ye) = 0) ∧
        yu = -chargeU yQ ∧ yd = -chargeD yQ ∧ ye = -chargeE yL) ↔
        (yQ = 1 / 6 ∧ yu = -2 / 3 ∧ yd = 1 / 3 ∧ yL = -1 / 2 ∧ ye = 1)) ∧
    (aSU3cubed (gen16 (1 / 3) (-1 / 3) (-1 / 3) (-1) 1 1) = 0 ∧
      aSU3sqY (gen16 (1 / 3) (-1 / 3) (-1 / 3) (-1) 1 1) = 0 ∧
      aSU2sqY (gen16 (1 / 3) (-1 / 3) (-1 / 3) (-1) 1 1) = 0 ∧
      aYcubed (gen16 (1 / 3) (-1 / 3) (-1 / 3) (-1) 1 1) = 0 ∧
      aGravY (gen16 (1 / 3) (-1 / 3) (-1 / 3) (-1) 1 1) = 0 ∧
      aGravY (gen15 (1 / 3) (-1 / 3) (-1 / 3) (-1) 1) = -1) ∧
    ((∀ a b : Fin 8, (W23E0111.T a * W23E0111.T b).trace =
        (dynkinC .three : ℂ) * (if a = b then 1 else 0)) ∧
      (∀ a b : Fin 8, Tbar a * Tbar b - Tbar b * Tbar a =
        Complex.I • ∑ c, ((W23E0111.f3 a b c : ℝ) : ℂ) • Tbar c) ∧
      (∀ a b : Fin 8, (Tbar a * Tbar b).trace = (dynkinC .threeBar : ℂ) * (if a = b then 1 else 0)) ∧
      (∀ a b c : Fin 8, dsym Tbar a b c = (anomC .threeBar : ℂ) * dsym W23E0111.T a b c) ∧
      dsym W23E0111.T 7 0 0 ≠ 0 ∧
      (tau 0 * tau 1 - tau 1 * tau 0 = Complex.I • tau 2 ∧
        tau 1 * tau 2 - tau 2 * tau 1 = Complex.I • tau 0 ∧
        tau 2 * tau 0 - tau 0 * tau 2 = Complex.I • tau 1 ∧ ∀ a, (tau a).trace = 0) ∧
      (∀ a b : Fin 3, (tau a * tau b).trace = (dynkinW .two : ℂ) * (if a = b then 1 else 0)) ∧
      (∀ a b c : Fin 3, (tau a * (tau b * tau c + tau c * tau b)).trace = 0)) ∧
    (∀ yQ yu yd yL ye ynu : ℚ,
      components (gen15 yQ yu yd yL ye) = 15 ∧ components (gen16 yQ yu yd yL ye ynu) = 16) := by
  obtain ⟨q1, q2, q3, q4, -, -, -⟩ := quarks_alone
  obtain ⟨l1, l2, l3, l4, -, -, -⟩ := leptons_alone
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := sm_charges
  exact ⟨fun yQ yu yd yL ye => ⟨gen15_aSU3cubed _ _ _ _ _, gen15_aSU3cubed_eq_zero _ _ _ _ _,
      gen15_aSU3sqY _ _ _ _ _, gen15_aSU2sqY _ _ _ _ _, gen15_aYcubed _ _ _ _ _,
      gen15_aGravY _ _ _ _ _, gen15_doublets _ _ _ _ _⟩,
    fun yQ yu yd yL ye ynu => ⟨gen16_aSU3cubed_eq_zero _ _ _ _ _ _, gen16_aSU3sqY _ _ _ _ _ _,
      gen16_aSU2sqY _ _ _ _ _ _, gen16_aYcubed _ _ _ _ _ _, gen16_aGravY _ _ _ _ _ _,
      gen16_doublets _ _ _ _ _ _⟩,
    genSM_anomaly_free, genSM16_anomaly_free, ⟨q1, q2, q3, q4⟩, ⟨l1, l2, l3, l4⟩,
    fun K _ _ yQ yu yd yL ye => hypercharge_unique yQ yu yd yL ye,
    gen15_anomaly_free_iff, fun _ _ _ _ _ h => charge_quantization h,
    ⟨c1, c2, c3, c4, c5, c6⟩, sm_unique_with_pairing, bMinusL_scope,
    ⟨dynkin_three_from_gellMann, Tbar_bracket, Tbar_dynkin, dsym_Tbar, dsym_T_800.2, tau_su2,
      tau_dynkin, tau_dsym_zero⟩, gen_components⟩

end W23E0043

import Mathlib

noncomputable section

open scoped Topology
open MeasureTheory Filter

namespace W36_F0055

def dd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (v : X) (f : X → G) (x : X) : G :=
  fderiv ℝ f x v

def ddw {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] : List X → (X → G) → X → G
  | [], f => f
  | v :: w, f => dd v (ddw w f)

def npd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] : List X → (X → F →L[ℝ] ℝ) → X → F →L[ℝ] ℝ
  | [], A => A
  | v :: w, A => npd w (fun y => -dd v A y)

def cur {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] : List X → (X → F →L[ℝ] ℝ) → (X → F) → X → X
  | [], _, _ => fun _ => 0
  | v :: w, A, ζ => fun x => A x (ddw w ζ x) • v + cur w (fun y => -dd v A y) ζ x

def dvg {ι : Type*} [Fintype ι] [DecidableEq ι] (V : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  ∑ i, fderiv ℝ V x (Pi.single i 1) i

def jet {X : Type*} {F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {κ : Type*} (word : κ → List X) (φ : X → F) (x : X) : κ → F :=
  fun a => ddw (word a) φ x

def dens {X : Type*} {F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {κ : Type*} (L : X × (κ → F) → ℝ) (word : κ → List X) (φ : X → F)
    (x : X) : ℝ :=
  L (x, jet word φ x)

def mom {X : Type*} {F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {κ : Type*} [DecidableEq κ] (L : X × (κ → F) → ℝ)
    (word : κ → List X) (φ : X → F) (a : κ) (x : X) : F →L[ℝ] ℝ :=
  (fderiv ℝ L (x, jet word φ x)).comp
    ((ContinuousLinearMap.inr ℝ X (κ → F)).comp (ContinuousLinearMap.single ℝ (fun _ : κ => F) a))

def el {X : Type*} {F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {κ : Type*} [Fintype κ] [DecidableEq κ] (L : X × (κ → F) → ℝ)
    (word : κ → List X) (φ : X → F) (x : X) : F →L[ℝ] ℝ :=
  ∑ a, npd (word a) (mom L word φ a) x

def flux {X : Type*} {F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {κ : Type*} [Fintype κ] [DecidableEq κ] (L : X × (κ → F) → ℝ)
    (word : κ → List X) (φ : X → F) (ζ : X → F) (x : X) : X :=
  ∑ a, cur (word a) (mom L word φ a) ζ x

theorem contDiffAt_dd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {m : WithTop ℕ∞} {f : X → G} {x : X} (v : X)
    (hf : ContDiffAt ℝ (m + 1) f x) : ContDiffAt ℝ m (dd v f) x :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

theorem contDiffAt_ddw {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x : X} :
    ∀ (w : List X) (f : X → G) (m n : ℕ), m + w.length ≤ n →
      ContDiffAt ℝ n f x → ContDiffAt ℝ m (ddw w f) x
  | [], f, m, n, h, hf => hf.of_le (by exact_mod_cast h)
  | v :: w, f, m, n, h, hf => by
    have h1 : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (ddw w f) x :=
      contDiffAt_ddw w f (m + 1) n (by simp only [List.length_cons] at h; omega) hf
    exact contDiffAt_dd v (by exact_mod_cast h1)

theorem dvg_add {ι : Type*} [Fintype ι] [DecidableEq ι] {V W : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    dvg (fun y => V y + W y) x = dvg V x + dvg W x := by
  have h : fderiv ℝ (fun y => V y + W y) x = fderiv ℝ V x + fderiv ℝ W x :=
    (hV.hasFDerivAt.add hW.hasFDerivAt).fderiv
  simp only [dvg, h, ContinuousLinearMap.add_apply, Pi.add_apply, Finset.sum_add_distrib]

theorem dvg_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    {V : κ → (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} (hV : ∀ a, DifferentiableAt ℝ (V a) x) :
    dvg (fun y => ∑ a, V a y) x = ∑ a, dvg (V a) x := by
  have h : fderiv ℝ (fun y => ∑ a, V a y) x = ∑ a, fderiv ℝ (V a) x :=
    fderiv_fun_sum fun a _ => hV a
  simp only [dvg, h, ContinuousLinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_comm

theorem trace_smulRight {ι : Type*} [Fintype ι] [DecidableEq ι] (T : (ι → ℝ) →L[ℝ] ℝ)
    (v : ι → ℝ) : ∑ i, T (Pi.single i 1) * v i = T v := by
  have h2 : ∀ i : ι, (Pi.single i (v i) : ι → ℝ) = v i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    intro i
    ext j
    simp [Pi.single_apply]
  have h3 : T v = ∑ i, T (Pi.single i (v i)) := by
    rw [← map_sum, Finset.univ_sum_single]
  rw [h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2 i, map_smul, smul_eq_mul, mul_comm]

theorem dvg_smul_const {ι : Type*} [Fintype ι] [DecidableEq ι] {h : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (v : ι → ℝ) (hh : DifferentiableAt ℝ h x) :
    dvg (fun y => h y • v) x = fderiv ℝ h x v := by
  have h1 : fderiv ℝ (fun y => h y • v) x = (fderiv ℝ h x).smulRight v :=
    (hh.hasFDerivAt.smul_const v).fderiv
  simp only [dvg, h1, ContinuousLinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul]
  exact trace_smulRight _ v

theorem ibp {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (x : ι → ℝ) :
    ∀ (w : List (ι → ℝ)) (A : (ι → ℝ) → F →L[ℝ] ℝ) (ζ : (ι → ℝ) → F),
      ContDiffAt ℝ w.length A x → ContDiffAt ℝ w.length ζ x →
      DifferentiableAt ℝ (cur w A ζ) x ∧
        A x (ddw w ζ x) = dvg (cur w A ζ) x + npd w A x (ζ x) := by
  intro w
  induction w with
  | nil =>
    intro A ζ _ _
    refine ⟨differentiableAt_const _, ?_⟩
    simp [cur, dvg, npd, ddw]
  | cons v w ih =>
    intro A ζ hA hζ
    have hA1 : ContDiffAt ℝ ((w.length : WithTop ℕ∞) + 1) A x := by exact_mod_cast hA
    have hζ1 : ContDiffAt ℝ ((w.length + 1 : ℕ) : WithTop ℕ∞) ζ x := hζ
    have hB : ContDiffAt ℝ w.length (fun y => -dd v A y) x := (contDiffAt_dd v hA1).neg
    have hg : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (ddw w ζ) x :=
      contDiffAt_ddw w ζ 1 (w.length + 1) (by omega) hζ1
    have hζ0 : ContDiffAt ℝ w.length ζ x := hζ1.of_le (by exact_mod_cast Nat.le_succ _)
    obtain ⟨hd, he⟩ := ih (fun y => -dd v A y) ζ hB hζ0
    have hAd : DifferentiableAt ℝ A x := hA1.differentiableAt (by simp)
    have hgd : DifferentiableAt ℝ (ddw w ζ) x := hg.differentiableAt (by simp)
    have hh : DifferentiableAt ℝ (fun y => A y (ddw w ζ y)) x := hAd.clm_apply hgd
    have hs : DifferentiableAt ℝ (fun y => A y (ddw w ζ y) • v) x := hh.smul_const v
    refine ⟨hs.add hd, ?_⟩
    have h1 : dvg (cur (v :: w) A ζ) x
        = dvg (fun y => A y (ddw w ζ y) • v) x + dvg (cur w (fun y => -dd v A y) ζ) x :=
      dvg_add hs hd
    have he' : dvg (cur w (fun y => -dd v A y) ζ) x + npd w (fun y => -dd v A y) x (ζ x)
        = -(fderiv ℝ A x v (ddw w ζ x)) := by
      rw [← he]
      rfl
    rw [show npd (v :: w) A = npd w (fun y => -dd v A y) from rfl, h1, dvg_smul_const v hh,
      fderiv_clm_apply hAd hgd, add_assoc, he']
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    show A x (fderiv ℝ (ddw w ζ) x v) = _
    ring

theorem contDiffAt_mom {X : Type*} {F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : X × (κ → F) → ℝ) (word : κ → List X) (φ : X → F) (x : X) (n : ℕ)
    (hn : ∀ a, (word a).length ≤ n) (hL : ContDiffAt ℝ (n + 1) L (x, jet word φ x))
    (hφ : ContDiffAt ℝ (2 * n) φ x) (a : κ) : ContDiffAt ℝ n (mom L word φ a) x := by
  have hφ' : ContDiffAt ℝ ((2 * n : ℕ) : WithTop ℕ∞) φ x := by exact_mod_cast hφ
  have hj : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y => (y, jet word φ y)) x :=
    contDiffAt_id.prodMk
      (contDiffAt_pi.2 fun b => contDiffAt_ddw (word b) φ n (2 * n) (by have := hn b; omega) hφ')
  have hd : ContDiffAt ℝ (n : WithTop ℕ∞) (fderiv ℝ L) (x, jet word φ x) :=
    hL.fderiv_right le_rfl
  exact (hd.comp x hj).clm_comp contDiffAt_const

theorem variation {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : (ι → ℝ) × (κ → F) → ℝ) (word : κ → List (ι → ℝ)) (φ ζ : (ι → ℝ) → F) (x : ι → ℝ)
    (n : ℕ) (hn : ∀ a, (word a).length ≤ n) (hL : ContDiffAt ℝ (n + 1) L (x, jet word φ x))
    (hφ : ContDiffAt ℝ (2 * n) φ x) (hζ : ContDiffAt ℝ n ζ x) :
    DifferentiableAt ℝ (flux L word φ ζ) x ∧
      ∑ a, mom L word φ a x (ddw (word a) ζ x)
        = dvg (flux L word φ ζ) x + el L word φ x (ζ x) := by
  have h : ∀ a, DifferentiableAt ℝ (cur (word a) (mom L word φ a) ζ) x ∧
      mom L word φ a x (ddw (word a) ζ x)
        = dvg (cur (word a) (mom L word φ a) ζ) x + npd (word a) (mom L word φ a) x (ζ x) :=
    fun a => ibp x (word a) (mom L word φ a) ζ
      ((contDiffAt_mom L word φ x n hn hL hφ a).of_le (by exact_mod_cast hn a))
      (hζ.of_le (by exact_mod_cast hn a))
  have hf : flux L word φ ζ = fun y => ∑ a, cur (word a) (mom L word φ a) ζ y := rfl
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact DifferentiableAt.fun_sum fun a _ => (h a).1
  · rw [hf, dvg_sum fun a => (h a).1]
    simp only [el, ContinuousLinearMap.sum_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (h a).2

theorem ddw_congr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x : X} :
    ∀ (w : List X) (f g : X → G), f =ᶠ[𝓝 x] g → ddw w f =ᶠ[𝓝 x] ddw w g
  | [], _, _, h => h
  | v :: w, f, g, h => (ddw_congr w f g h).fderiv.mono fun y hy => by
    show fderiv ℝ (ddw w f) y v = fderiv ℝ (ddw w g) y v
    rw [hy]

theorem dd_dd {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Y → G} {p : Y} (u v : Y)
    (hf : ContDiffAt ℝ 2 f p) : dd u (dd v f) p = fderiv ℝ (fderiv ℝ f) p u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero
  show fderiv ℝ (fun q => fderiv ℝ f q v) p u = _
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

theorem dd_comm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Y → G} {p : Y} (u v : Y)
    (hf : ContDiffAt ℝ 2 f p) : dd u (dd v f) p = dd v (dd u f) p := by
  rw [dd_dd u v hf, dd_dd v u hf]
  exact (hf.isSymmSndFDerivAt (by simp)).eq u v

theorem dd_ddw_comm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {p : Y} (u : Y) :
    ∀ (w : List Y) (f : Y → G), ContDiffAt ℝ ((w.length + 1 : ℕ) : WithTop ℕ∞) f p →
      ∀ᶠ q in 𝓝 p, dd u (ddw w f) q = ddw w (dd u f) q
  | [], _, _ => Eventually.of_forall fun _ => rfl
  | v :: w, f, hf => by
    have h2 : ContDiffAt ℝ 2 (ddw w f) p := by
      exact_mod_cast contDiffAt_ddw w f 2 ((v :: w).length + 1)
        (by rw [List.length_cons]; omega) hf
    have h2' : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 (ddw w f) q := h2.eventually (by simp)
    have ih := (dd_ddw_comm u w f
      (hf.of_le (by exact_mod_cast Nat.le_succ (w.length + 1)))).eventually_nhds
    filter_upwards [h2', ih] with q hq hi
    show dd u (dd v (ddw w f)) q = dd v (ddw w (dd u f)) q
    rw [dd_comm u v hq]
    have h5 : fderiv ℝ (dd u (ddw w f)) q = fderiv ℝ (ddw w (dd u f)) q :=
      Filter.EventuallyEq.fderiv_eq hi
    show fderiv ℝ (dd u (ddw w f)) q v = fderiv ℝ (ddw w (dd u f)) q v
    rw [h5]

theorem slice_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : ℝ × X → G} {s : ℝ} {y : X}
    (hg : DifferentiableAt ℝ g (s, y)) :
    fderiv ℝ (fun z => g (s, z)) y = (fderiv ℝ g (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ X) :=
  (hg.hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)).fderiv

theorem time_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : ℝ × X → G} {y : X}
    (hg : DifferentiableAt ℝ g (0, y)) :
    deriv (fun s => g (s, y)) 0 = dd ((1 : ℝ), (0 : X)) g (0, y) := by
  have h := (hg.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (0 : ℝ) y)).hasDerivAt
  exact h.deriv

theorem slice {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ × X} :
    ∀ (w : List X) (P : ℝ × X → G), ContDiffAt ℝ ((w.length : ℕ) : WithTop ℕ∞) P p →
      ∀ᶠ q in 𝓝 p,
        ddw w (fun y => P (q.1, y)) q.2 = ddw (w.map fun v => ((0 : ℝ), v)) P q
  | [], _, _ => Eventually.of_forall fun _ => rfl
  | v :: w, P, hP => by
    have h1 : ContDiffAt ℝ 1 (ddw (w.map fun v => ((0 : ℝ), v)) P) p := by
      exact_mod_cast contDiffAt_ddw (w.map fun v => ((0 : ℝ), v)) P 1 (v :: w).length
        (by simp [add_comm]) hP
    have h1' : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (ddw (w.map fun v => ((0 : ℝ), v)) P) q :=
      (h1.eventually (by simp)).mono fun q hq => hq.differentiableAt one_ne_zero
    have ih := (slice w P (hP.of_le (by exact_mod_cast Nat.le_succ w.length))).eventually_nhds
    filter_upwards [h1', ih] with q hq hi
    have hc : Tendsto (fun y : X => (q.1, y)) (𝓝 q.2) (𝓝 q) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have he : (ddw w fun y => P (q.1, y))
        =ᶠ[𝓝 q.2] fun y => ddw (w.map fun v => ((0 : ℝ), v)) P (q.1, y) := hc.eventually hi
    show fderiv ℝ (ddw w fun y => P (q.1, y)) q.2 v
      = fderiv ℝ (ddw (w.map fun v => ((0 : ℝ), v)) P) q ((0 : ℝ), v)
    rw [he.fderiv_eq, slice_fderiv hq]
    rfl

theorem slice_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (Ψ : ℝ → X → G) (φ : X → G) (x₀ : X) (w : List X)
    (hΨ : ContDiffAt ℝ ((w.length + 1 : ℕ) : WithTop ℕ∞) (fun q : ℝ × X => Ψ q.1 q.2) (0, x₀))
    (hΨ0 : ∀ᶠ y in 𝓝 x₀, Ψ 0 y = φ y) :
    ∃ D : ℝ × X →L[ℝ] G, HasFDerivAt (fun q : ℝ × X => ddw w (Ψ q.1) q.2) D (0, x₀) ∧
      D (1, 0) = ddw w (fun y => deriv (fun s => Ψ s y) 0) x₀ ∧
      HasFDerivAt (ddw w φ) (D.comp (ContinuousLinearMap.inr ℝ ℝ X)) x₀ := by
  have hlen : (w.map fun v => ((0 : ℝ), v)).length = w.length := List.length_map _
  have hcy : Tendsto (fun y : X => ((0 : ℝ), y)) (𝓝 x₀) (𝓝 ((0 : ℝ), x₀)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hsl := slice w (fun q : ℝ × X => Ψ q.1 q.2)
    (hΨ.of_le (by exact_mod_cast Nat.le_succ w.length))
  have hg1 : ContDiffAt ℝ 1 (ddw (w.map fun v => ((0 : ℝ), v)) fun q : ℝ × X => Ψ q.1 q.2)
      (0, x₀) := by
    exact_mod_cast contDiffAt_ddw (w.map fun v => ((0 : ℝ), v)) (fun q : ℝ × X => Ψ q.1 q.2) 1
      (w.length + 1) (by omega) hΨ
  have hgd := hg1.differentiableAt one_ne_zero
  refine ⟨fderiv ℝ (ddw (w.map fun v => ((0 : ℝ), v)) fun q : ℝ × X => Ψ q.1 q.2) (0, x₀),
    hgd.hasFDerivAt.congr_of_eventuallyEq hsl, ?_, ?_⟩
  · have hc := (dd_ddw_comm ((1 : ℝ), (0 : X)) (w.map fun v => ((0 : ℝ), v))
      (fun q : ℝ × X => Ψ q.1 q.2) (by rw [hlen]; exact hΨ)).self_of_nhds
    have hQ : ContDiffAt ℝ ((w.length : ℕ) : WithTop ℕ∞)
        (dd ((1 : ℝ), (0 : X)) fun q : ℝ × X => Ψ q.1 q.2) (0, x₀) :=
      contDiffAt_dd _ (by exact_mod_cast hΨ)
    have hs2 := (slice w (dd ((1 : ℝ), (0 : X)) fun q : ℝ × X => Ψ q.1 q.2) hQ).self_of_nhds
    have hΨ1 : ContDiffAt ℝ 1 (fun q : ℝ × X => Ψ q.1 q.2) (0, x₀) :=
      hΨ.of_le (by exact_mod_cast Nat.le_add_left 1 w.length)
    have hd : ∀ᶠ q in 𝓝 ((0 : ℝ), x₀), DifferentiableAt ℝ (fun q : ℝ × X => Ψ q.1 q.2) q :=
      (hΨ1.eventually (by simp)).mono fun q hq => hq.differentiableAt one_ne_zero
    have hζ : (fun y => deriv (fun s => Ψ s y) 0)
        =ᶠ[𝓝 x₀] fun y => dd ((1 : ℝ), (0 : X)) (fun q : ℝ × X => Ψ q.1 q.2) (0, y) := by
      filter_upwards [hcy.eventually hd] with y hy
      exact time_deriv hy
    exact hc.trans (hs2.symm.trans (ddw_congr w _ _ hζ).self_of_nhds.symm)
  · have ha : ∀ᶠ y in 𝓝 x₀, ddw w (Ψ 0) y
        = ddw (w.map fun v => ((0 : ℝ), v)) (fun q : ℝ × X => Ψ q.1 q.2) (0, y) :=
      hcy.eventually hsl
    have hb : ddw w (Ψ 0) =ᶠ[𝓝 x₀] ddw w φ := ddw_congr w _ _ hΨ0
    have h0 : (fun y => ddw (w.map fun v => ((0 : ℝ), v)) (fun q : ℝ × X => Ψ q.1 q.2) (0, y))
        =ᶠ[𝓝 x₀] ddw w φ := by
      filter_upwards [ha, hb] with y h1 h2
      rw [← h1, h2]
    exact (hgd.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right (0 : ℝ) x₀)).congr_of_eventuallyEq
      h0.symm

theorem mixed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (M : ℝ → X → G) (x₀ : X)
    (hM : ContDiffAt ℝ 2 (fun q : ℝ × X => M q.1 q.2) (0, x₀)) :
    HasDerivAt (fun s => fderiv ℝ (M s) x₀)
      (fderiv ℝ (fun y => deriv (fun s => M s y) 0) x₀) 0 := by
  have hd : ∀ᶠ q in 𝓝 ((0 : ℝ), x₀), DifferentiableAt ℝ (fun q : ℝ × X => M q.1 q.2) q :=
    (hM.eventually (by simp)).mono fun q hq => hq.differentiableAt (by simp)
  have hcs : Tendsto (fun s : ℝ => (s, x₀)) (𝓝 0) (𝓝 ((0 : ℝ), x₀)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hcy : Tendsto (fun y : X => ((0 : ℝ), y)) (𝓝 x₀) (𝓝 ((0 : ℝ), x₀)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have h1 : (fun s => fderiv ℝ (M s) x₀) =ᶠ[𝓝 0] fun s =>
      (fderiv ℝ (fun q : ℝ × X => M q.1 q.2) (s, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ X) := by
    filter_upwards [hcs.eventually hd] with s hs
    exact slice_fderiv hs
  have hdd : DifferentiableAt ℝ (fderiv ℝ fun q : ℝ × X => M q.1 q.2) (0, x₀) :=
    (hM.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ (fun q : ℝ × X => M q.1 q.2) (s, x₀))
      (fderiv ℝ (fderiv ℝ fun q : ℝ × X => M q.1 q.2) (0, x₀) (1, 0)) 0 := by
    have h := (hdd.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (0 : ℝ) x₀)).hasDerivAt
    exact h
  have h3 : HasDerivAt (fun s : ℝ =>
      (fderiv ℝ (fun q : ℝ × X => M q.1 q.2) (s, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ X))
      ((fderiv ℝ (fderiv ℝ fun q : ℝ × X => M q.1 q.2) (0, x₀) (1, 0)).comp
        (ContinuousLinearMap.inr ℝ ℝ X)) 0 := by
    simpa using h2.clm_comp (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.inr ℝ ℝ X))
  have h4 : fderiv ℝ (fun y => deriv (fun s => M s y) 0) x₀
      = (fderiv ℝ (fderiv ℝ fun q : ℝ × X => M q.1 q.2) (0, x₀) (1, 0)).comp
        (ContinuousLinearMap.inr ℝ ℝ X) := by
    have hζ : (fun y => deriv (fun s => M s y) 0)
        =ᶠ[𝓝 x₀] fun y => dd ((1 : ℝ), (0 : X)) (fun q : ℝ × X => M q.1 q.2) (0, y) := by
      filter_upwards [hcy.eventually hd] with y hy
      exact time_deriv hy
    have hQ : DifferentiableAt ℝ (dd ((1 : ℝ), (0 : X)) fun q : ℝ × X => M q.1 q.2) (0, x₀) :=
      (contDiffAt_dd _ (m := 1) (by rw [one_add_one_eq_two]; exact hM)).differentiableAt
        one_ne_zero
    rw [hζ.fderiv_eq, slice_fderiv hQ]
    ext v
    show dd ((0 : ℝ), v) (dd ((1 : ℝ), (0 : X)) fun q : ℝ × X => M q.1 q.2) (0, x₀)
      = fderiv ℝ (fderiv ℝ fun q : ℝ × X => M q.1 q.2) (0, x₀) (1, 0) (0, v)
    rw [dd_dd _ _ hM]
    exact (hM.isSymmSndFDerivAt (by simp)).eq _ _
  rw [h4]
  exact h3.congr_of_eventuallyEq h1

theorem localize {ι : Type*} [Fintype ι] {g h : (ι → ℝ) → ℝ} {x₀ : ι → ℝ}
    (hg : ∀ᶠ x in 𝓝 x₀, ContinuousAt g x) (hh : ∀ᶠ x in 𝓝 x₀, ContinuousAt h x)
    (heq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∫ x in Metric.closedBall x₀ r, g x = ∫ x in Metric.closedBall x₀ r, h x) :
    g x₀ = h x₀ := by
  obtain ⟨s, hs, hso, hxs⟩ := eventually_nhds_iff.1 hg
  obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 hh
  have hB : Tendsto (fun r => Metric.closedBall x₀ r) (𝓝[>] (0 : ℝ)) (𝓝 x₀).smallSets :=
    (tendsto_closedBall_smallSets x₀).mono_left nhdsWithin_le_nhds
  have A := (hs x₀ hxs).integral_sub_linear_isLittleO_ae (μ := volume)
    (ContinuousAt.stronglyMeasurableAtFilter hso hs x₀ hxs) hB
  have B := (ht x₀ hxt).integral_sub_linear_isLittleO_ae (μ := volume)
    (ContinuousAt.stronglyMeasurableAtFilter hto ht x₀ hxt) hB
  by_contra hne
  have hd : 0 < |g x₀ - h x₀| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨r, ⟨hr, hreq⟩, hle⟩ :=
    ((eventually_mem_nhdsWithin.and heq).and
      (Asymptotics.isLittleO_iff.1 (A.sub B) (half_pos hd))).exists
  have hm : 0 < volume.real (Metric.closedBall x₀ r) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x₀ hr).ne'
      measure_closedBall_lt_top.ne
  rw [hreq] at hle
  simp only [smul_eq_mul, Real.norm_eq_abs] at hle
  have key : (∫ x in Metric.closedBall x₀ r, h x) - volume.real (Metric.closedBall x₀ r) * g x₀
      - ((∫ x in Metric.closedBall x₀ r, h x) - volume.real (Metric.closedBall x₀ r) * h x₀)
      = -(volume.real (Metric.closedBall x₀ r) * (g x₀ - h x₀)) := by ring
  rw [key, abs_neg, abs_mul, abs_of_pos hm] at hle
  linarith [mul_pos hm hd]

theorem pullback {ι : Type*} [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)} (u : (ι → ℝ) → ℝ)
    {x₀ : ι → ℝ} (hf : ContDiffAt ℝ 1 f x₀) (hdet : (fderiv ℝ f x₀).det ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∫ y in f '' Metric.closedBall x₀ r, u y
        = ∫ x in Metric.closedBall x₀ r, |(fderiv ℝ f x).det| * u (f x) := by
  have hstrict : HasStrictFDerivAt f
      (((fderiv ℝ f x₀).toContinuousLinearEquivOfDetNeZero hdet : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) :
        (ι → ℝ) →L[ℝ] (ι → ℝ)) x₀ := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hf.hasStrictFDerivAt one_ne_zero
  have hdiff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt_one
  filter_upwards [(eventually_closedBall_subset
    (hdiff.and hstrict.eventually_left_inverse)).filter_mono nhdsWithin_le_nhds] with r hr
  exact integral_image_eq_integral_abs_det_fderiv_smul volume
    Metric.isClosed_closedBall.measurableSet
    (fun x hx => (hr hx).1.hasFDerivAt.hasFDerivWithinAt)
    (Set.LeftInvOn.injOn fun x hx => (hr hx).2) u

theorem det_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ι → ℝ → ℝ} {a' : ι → ι → ℝ}
    (ha : ∀ i j, HasDerivAt (a i j) (a' i j) 0)
    (h0 : ∀ i j, a i j 0 = if i = j then 1 else 0) :
    HasDerivAt (fun s => Matrix.det (Matrix.of fun i j => a i j s)) (∑ i, a' i i) 0 := by
  have key : HasDerivAt
      (fun s => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, a (σ i) i s)
      (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, a (σ j) j 0) • a' (σ i) i) 0 :=
    HasDerivAt.fun_sum fun σ _ =>
      (HasDerivAt.fun_finset_prod fun i _ => ha (σ i) i).const_mul _
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine key.congr_deriv ?_
  rw [Fintype.sum_eq_single 1]
  · simp [h0]
  · intro σ hσ
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra hcon
      push_neg at hcon
      have hi : σ i = i := by
        by_contra hne
        exact hne (σ.injective (hcon (σ i) hne))
      refine hσ (Equiv.ext fun k => ?_)
      by_cases hk : k = i
      · rw [hk]
        exact hi
      · exact hcon k hk
    have hz : ∏ k ∈ Finset.univ.erase i, a (σ k) k 0 = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩) (by rw [h0, if_neg hj])
    rw [hz, zero_smul]

theorem det_curve {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ)} {A' : (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (hA : HasDerivAt A A' 0) (h0 : A 0 = ContinuousLinearMap.id ℝ (ι → ℝ)) :
    HasDerivAt (fun s => |(A s).det|) (∑ i, A' (Pi.single i 1) i) 0 := by
  have hvec : ∀ j : ι, HasDerivAt (fun s => A s (Pi.single j 1)) (A' (Pi.single j 1)) 0 := by
    intro j
    simpa using hA.clm_apply (hasDerivAt_const (0 : ℝ) (Pi.single j (1 : ℝ)))
  have hent : ∀ i j : ι,
      HasDerivAt (fun s => A s (Pi.single j 1) i) (A' (Pi.single j 1) i) 0 :=
    fun i j => hasDerivAt_pi.1 (hvec j) i
  have hval : ∀ i j : ι, A 0 (Pi.single j 1) i = if i = j then 1 else 0 := by
    intro i j
    simp [h0, Pi.single_apply]
  have hmat : ∀ s, (A s).det = Matrix.det (Matrix.of fun i j => A s (Pi.single j 1) i) := by
    intro s
    refine (LinearMap.det_toMatrix' _).symm.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_))
    rw [LinearMap.toMatrix'_apply, Matrix.of_apply]
    exact congrArg (fun v => A s v i) (funext fun k => (Pi.single_apply j (1 : ℝ) k).symm)
  have hdet : HasDerivAt (fun s => (A s).det) (∑ i, A' (Pi.single i 1) i) 0 :=
    (det_entries hent hval).congr_of_eventuallyEq (Filter.Eventually.of_forall hmat)
  have hone : (A 0).det = 1 := by
    rw [h0]
    exact LinearMap.det_id
  have hpos : 0 < (A 0).det := by
    rw [hone]
    exact one_pos
  exact ((hasDerivAt_abs_pos hpos).comp 0 hdet).congr_deriv (one_mul _)

def gen {X : Type*} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (M : ℝ → X → G)
    (x : X) : G :=
  deriv (fun s => M s x) 0

def current {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (L : (ι → ℝ) × (κ → F) → ℝ)
    (word : κ → List (ι → ℝ)) (φ : (ι → ℝ) → F) (Γ : ℝ → (ι → ℝ) → (ι → ℝ))
    (Ψ : ℝ → (ι → ℝ) → F) (Λ : ℝ → (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  dens L word φ x • gen Γ x + flux L word φ (gen Ψ) x - gen Λ x

theorem natCast_ne_infty (m : ℕ) : ((m : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast ENat.coe_ne_top m

theorem slice_contDiffAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {P : ℝ × X → G} {s : ℝ} {y : X} {m : WithTop ℕ∞}
    (h : ContDiffAt ℝ m P (s, y)) : ContDiffAt ℝ m (fun z => P (s, z)) y :=
  h.comp y (contDiffAt_const.prodMk contDiffAt_id)

theorem contDiffAt_gen {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (M : ℝ → X → G) (x₀ : X) (m : WithTop ℕ∞)
    (hM : ContDiffAt ℝ (m + 1) (fun q : ℝ × X => M q.1 q.2) (0, x₀)) :
    ContDiffAt ℝ m (gen M) x₀ := by
  have hcy : Tendsto (fun y : X => ((0 : ℝ), y)) (𝓝 x₀) (𝓝 ((0 : ℝ), x₀)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × X => M q.1 q.2) (0, x₀) := hM.of_le le_add_self
  have hd : ∀ᶠ q in 𝓝 ((0 : ℝ), x₀), DifferentiableAt ℝ (fun q : ℝ × X => M q.1 q.2) q :=
    (h1.eventually (by simp)).mono fun q hq => hq.differentiableAt one_ne_zero
  have hζ : gen M
      =ᶠ[𝓝 x₀] fun y => dd ((1 : ℝ), (0 : X)) (fun q : ℝ × X => M q.1 q.2) (0, y) := by
    filter_upwards [hcy.eventually hd] with y hy
    exact time_deriv hy
  exact (slice_contDiffAt (contDiffAt_dd _ hM)).congr_of_eventuallyEq hζ

theorem gen_hasDerivAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (M : ℝ → X → G) (x₀ : X)
    (hM : DifferentiableAt ℝ (fun q : ℝ × X => M q.1 q.2) (0, x₀)) :
    HasDerivAt (fun s => M s x₀) (gen M x₀) 0 := by
  have h := (hM.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (0 : ℝ) x₀)).hasDerivAt
  have h' : DifferentiableAt ℝ (fun s : ℝ => M s x₀) 0 := h.differentiableAt
  exact h'.hasDerivAt

theorem mom_sum {X : Type*} {F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : X × (κ → F) → ℝ) (word : κ → List X) (φ : X → F) (x : X) (z : κ → F) :
    fderiv ℝ L (x, jet word φ x) (0, z) = ∑ a, mom L word φ a x (z a) := by
  have hz : ((0 : X), z) = ∑ a, ContinuousLinearMap.inr ℝ X (κ → F) (Pi.single a (z a)) := by
    rw [← map_sum, Finset.univ_sum_single]
    rfl
  rw [hz, map_sum]
  rfl

theorem jet_zero {X : Type*} {F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*}
    (word : κ → List X) (φ : X → F) (Γ : ℝ → X → X) (Ψ : ℝ → X → F) (x₀ : X)
    (hΓ0 : ∀ᶠ x in 𝓝 x₀, Γ 0 x = x) (hΨ0 : ∀ᶠ x in 𝓝 x₀, Ψ 0 x = φ x) :
    (Γ 0 x₀, jet word (Ψ 0) (Γ 0 x₀)) = (x₀, jet word φ x₀) := by
  rw [hΓ0.self_of_nhds]
  exact congrArg (Prod.mk x₀) (funext fun a => (ddw_congr (word a) _ _ hΨ0).self_of_nhds)

theorem dens_curve {X : Type*} {F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : X × (κ → F) → ℝ) (word : κ → List X) (φ : X → F) (Γ : ℝ → X → X) (Ψ : ℝ → X → F)
    (x₀ : X) (n : ℕ) (hn : ∀ a, (word a).length ≤ n)
    (hL : ContDiffAt ℝ (n + 1) L (x₀, jet word φ x₀))
    (hΓ : ContDiffAt ℝ 2 (fun q : ℝ × X => Γ q.1 q.2) (0, x₀))
    (hΨ : ContDiffAt ℝ (n + 1) (fun q : ℝ × X => Ψ q.1 q.2) (0, x₀))
    (hΓ0 : ∀ᶠ x in 𝓝 x₀, Γ 0 x = x) (hΨ0 : ∀ᶠ x in 𝓝 x₀, Ψ 0 x = φ x) :
    DifferentiableAt ℝ (dens L word φ) x₀ ∧
      HasDerivAt (fun s => dens L word (Ψ s) (Γ s x₀))
        (fderiv ℝ (dens L word φ) x₀ (gen Γ x₀)
          + ∑ a, mom L word φ a x₀ (ddw (word a) (gen Ψ) x₀)) 0 := by
  have hΨa : ∀ a, ContDiffAt ℝ (((word a).length + 1 : ℕ) : WithTop ℕ∞)
      (fun q : ℝ × X => Ψ q.1 q.2) (0, x₀) :=
    fun a => hΨ.of_le (by exact_mod_cast Nat.succ_le_succ (hn a))
  choose D hD hD1 hD2 using fun a => slice_deriv Ψ φ x₀ (word a) (hΨa a) hΨ0
  have hΓd : HasDerivAt (fun s => Γ s x₀) (gen Γ x₀) 0 :=
    gen_hasDerivAt Γ x₀ (hΓ.differentiableAt two_ne_zero)
  have hγ : HasDerivAt (fun s : ℝ => (s, Γ s x₀)) ((1 : ℝ), gen Γ x₀) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk hΓd
  have hR : ∀ a, HasDerivAt (fun s => ddw (word a) (Ψ s) (Γ s x₀)) (D a (1, gen Γ x₀)) 0 := by
    intro a
    have h : HasFDerivAt (fun q : ℝ × X => ddw (word a) (Ψ q.1) q.2) (D a)
        ((0 : ℝ), Γ 0 x₀) := by
      rw [hΓ0.self_of_nhds]
      exact hD a
    exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) h hγ
  have hc : HasDerivAt (fun s => (Γ s x₀, jet word (Ψ s) (Γ s x₀)))
      (gen Γ x₀, fun a => D a (1, gen Γ x₀)) 0 :=
    hΓd.prodMk (hasDerivAt_pi.2 hR)
  have hLd0 : HasFDerivAt L (fderiv ℝ L (x₀, jet word φ x₀)) (x₀, jet word φ x₀) :=
    (hL.differentiableAt (by simp)).hasFDerivAt
  have hLd : HasFDerivAt L (fderiv ℝ L (x₀, jet word φ x₀))
      (Γ 0 x₀, jet word (Ψ 0) (Γ 0 x₀)) := by
    rw [jet_zero word φ Γ Ψ x₀ hΓ0 hΨ0]
    exact hLd0
  have hcurve := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hLd hc
  have hjφ : HasFDerivAt (fun y => (y, jet word φ y))
      ((ContinuousLinearMap.id ℝ X).prod
        (ContinuousLinearMap.pi fun a => (D a).comp (ContinuousLinearMap.inr ℝ ℝ X))) x₀ :=
    (hasFDerivAt_id x₀).prodMk (hasFDerivAt_pi.2 fun a => hD2 a)
  have hdens : HasFDerivAt (dens L word φ)
      ((fderiv ℝ L (x₀, jet word φ x₀)).comp ((ContinuousLinearMap.id ℝ X).prod
        (ContinuousLinearMap.pi fun a => (D a).comp (ContinuousLinearMap.inr ℝ ℝ X)))) x₀ :=
    hLd0.comp x₀ hjφ
  refine ⟨hdens.differentiableAt, ?_⟩
  have hDa : ∀ a, D a (1, gen Γ x₀)
      = (D a).comp (ContinuousLinearMap.inr ℝ ℝ X) (gen Γ x₀) + ddw (word a) (gen Ψ) x₀ := by
    intro a
    have h1 : ((1 : ℝ), gen Γ x₀) = ((0 : ℝ), gen Γ x₀) + ((1 : ℝ), (0 : X)) := by simp
    rw [h1, map_add, hD1 a]
    rfl
  have hvec : (gen Γ x₀, fun a => D a (1, gen Γ x₀))
      = ((ContinuousLinearMap.id ℝ X).prod
          (ContinuousLinearMap.pi fun a => (D a).comp (ContinuousLinearMap.inr ℝ ℝ X)))
          (gen Γ x₀)
        + ((0 : X), fun a => ddw (word a) (gen Ψ) x₀) := by
    refine Prod.ext (by simp) (funext fun a => ?_)
    exact hDa a
  have hval : fderiv ℝ L (x₀, jet word φ x₀) (gen Γ x₀, fun a => D a (1, gen Γ x₀))
      = fderiv ℝ (dens L word φ) x₀ (gen Γ x₀)
        + ∑ a, mom L word φ a x₀ (ddw (word a) (gen Ψ) x₀) := by
    rw [hvec, map_add, mom_sum L word φ x₀, hdens.fderiv]
    rfl
  rw [← hval]
  exact hcurve

theorem jac_zero {ι : Type*} [Fintype ι] (Γ : ℝ → (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ)
    (hΓ0 : ∀ᶠ x in 𝓝 x₀, Γ 0 x = x) : |(fderiv ℝ (Γ 0) x₀).det| = 1 := by
  rw [(Filter.EventuallyEq.fderiv_eq hΓ0).trans fderiv_id']
  show |LinearMap.det (LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| = 1
  rw [LinearMap.det_id, abs_one]

theorem jac_curve {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : ℝ → (ι → ℝ) → (ι → ℝ))
    (x₀ : ι → ℝ) (hΓ : ContDiffAt ℝ 2 (fun q : ℝ × (ι → ℝ) => Γ q.1 q.2) (0, x₀))
    (hΓ0 : ∀ᶠ x in 𝓝 x₀, Γ 0 x = x) :
    HasDerivAt (fun s => |(fderiv ℝ (Γ s) x₀).det|) (dvg (gen Γ) x₀) 0 :=
  det_curve (mixed Γ x₀ hΓ) ((Filter.EventuallyEq.fderiv_eq hΓ0).trans fderiv_id')

theorem dvg_curve {ι : Type*} [Fintype ι] [DecidableEq ι] (Λ : ℝ → (ι → ℝ) → (ι → ℝ))
    (x₀ : ι → ℝ) (hΛ : ContDiffAt ℝ 2 (fun q : ℝ × (ι → ℝ) => Λ q.1 q.2) (0, x₀)) :
    HasDerivAt (fun s => dvg (Λ s) x₀) (dvg (gen Λ) x₀) 0 := by
  have h := mixed Λ x₀ hΛ
  show HasDerivAt (fun s => ∑ i, fderiv ℝ (Λ s) x₀ (Pi.single i 1) i)
    (∑ i, fderiv ℝ (fun y => deriv (fun s => Λ s y) 0) x₀ (Pi.single i 1) i) 0
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h1 := h.clm_apply (hasDerivAt_const (0 : ℝ) (Pi.single i (1 : ℝ) : ι → ℝ))
  simpa using hasDerivAt_pi.1 h1 i

theorem dvg_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {V W : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    dvg (fun y => V y - W y) x = dvg V x - dvg W x := by
  have h : fderiv ℝ (fun y => V y - W y) x = fderiv ℝ V x - fderiv ℝ W x :=
    (hV.hasFDerivAt.sub hW.hasFDerivAt).fderiv
  simp only [dvg, h, ContinuousLinearMap.sub_apply, Pi.sub_apply, Finset.sum_sub_distrib]

theorem dvg_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {h : (ι → ℝ) → ℝ}
    {V : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} (hh : DifferentiableAt ℝ h x)
    (hV : DifferentiableAt ℝ V x) :
    dvg (fun y => h y • V y) x = fderiv ℝ h x (V x) + h x * dvg V x := by
  have h1 : fderiv ℝ (fun y => h y • V y) x
      = h x • fderiv ℝ V x + (fderiv ℝ h x).smulRight (V x) :=
    (hh.hasFDerivAt.smul hV.hasFDerivAt).fderiv
  have h2 : ∑ i, fderiv ℝ h x (Pi.single i 1) * V x i = fderiv ℝ h x (V x) :=
    trace_smulRight _ _
  simp only [dvg, h1, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h2]
  ring

theorem first_variation {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : (ι → ℝ) × (κ → F) → ℝ) (word : κ → List (ι → ℝ)) (φ ζ : (ι → ℝ) → F) (x₀ : ι → ℝ)
    (n : ℕ) (hn : ∀ a, (word a).length ≤ n) (hL : ContDiffAt ℝ (n + 1) L (x₀, jet word φ x₀))
    (hφ : ContDiffAt ℝ (2 * n) φ x₀) (hφ1 : ContDiffAt ℝ (n + 1) φ x₀)
    (hζ : ContDiffAt ℝ (n + 1) ζ x₀) :
    HasDerivAt (fun ε : ℝ => dens L word (fun y => φ y + ε • ζ y) x₀)
      (dvg (flux L word φ ζ) x₀ + el L word φ x₀ (ζ x₀)) 0 := by
  have hΓ : ContDiffAt ℝ 2 (fun q : ℝ × (ι → ℝ) => q.2) ((0 : ℝ), x₀) := contDiffAt_snd
  have hΨ : ContDiffAt ℝ (n + 1) (fun q : ℝ × (ι → ℝ) => φ q.2 + q.1 • ζ q.2) ((0 : ℝ), x₀) :=
    (hφ1.comp ((0 : ℝ), x₀) contDiffAt_snd).add
      (contDiffAt_fst.smul (hζ.comp ((0 : ℝ), x₀) contDiffAt_snd))
  obtain ⟨-, hcurve⟩ := dens_curve L word φ (fun _ y => y) (fun ε y => φ y + ε • ζ y) x₀ n hn hL
    hΓ hΨ (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun y => by simp)
  have hgΓ : gen (fun (_ : ℝ) (y : ι → ℝ) => y) x₀ = 0 := by simp [gen]
  have hgΨ : gen (fun (ε : ℝ) (y : ι → ℝ) => φ y + ε • ζ y) = ζ := by
    funext y
    have h : HasDerivAt (fun s : ℝ => φ y + s • ζ y) (ζ y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ζ y)).const_add (φ y)
    exact h.deriv
  rw [hgΓ, hgΨ, map_zero, zero_add,
    (variation L word φ ζ x₀ n hn hL hφ (hζ.of_le le_self_add)).2] at hcurve
  exact hcurve

theorem characteristic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (Γ : ℝ → X → X) (Ψ U : ℝ → X → G) (φ : X → G)
    (x₀ : X) (hΓ : DifferentiableAt ℝ (fun q : ℝ × X => Γ q.1 q.2) (0, x₀))
    (hΨ : ContDiffAt ℝ 1 (fun q : ℝ × X => Ψ q.1 q.2) (0, x₀))
    (hΓ0 : ∀ᶠ x in 𝓝 x₀, Γ 0 x = x) (hΨ0 : ∀ᶠ x in 𝓝 x₀, Ψ 0 x = φ x)
    (hU : ∀ᶠ s in 𝓝 (0 : ℝ), Ψ s (Γ s x₀) = U s x₀) :
    gen U x₀ = gen Ψ x₀ + fderiv ℝ φ x₀ (gen Γ x₀) := by
  obtain ⟨D, hD, hD1, hD2⟩ := slice_deriv Ψ φ x₀ [] (by simpa using hΨ) hΨ0
  have hγ : HasDerivAt (fun s : ℝ => (s, Γ s x₀)) ((1 : ℝ), gen Γ x₀) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (gen_hasDerivAt Γ x₀ hΓ)
  have h : HasFDerivAt (fun q : ℝ × X => Ψ q.1 q.2) D ((0 : ℝ), Γ 0 x₀) := by
    rw [hΓ0.self_of_nhds]
    exact hD
  have hcomp := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) h hγ
  have hc : HasDerivAt (fun s => U s x₀) (D (1, gen Γ x₀)) 0 :=
    hcomp.congr_of_eventuallyEq (hU.mono fun s hs => hs.symm)
  have h1 : ((1 : ℝ), gen Γ x₀) = ((1 : ℝ), (0 : X)) + ((0 : ℝ), gen Γ x₀) := by simp
  have h2 : fderiv ℝ φ x₀ = D.comp (ContinuousLinearMap.inr ℝ ℝ X) := hD2.fderiv
  rw [show gen U x₀ = D (1, gen Γ x₀) from hc.deriv, h1, map_add, hD1, h2]
  rfl

theorem pointwise {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {κ : Type*} [Fintype κ]
    (L : (ι → ℝ) × (κ → F) → ℝ) (word : κ → List (ι → ℝ)) (φ : (ι → ℝ) → F)
    (Γ : ℝ → (ι → ℝ) → (ι → ℝ)) (Ψ : ℝ → (ι → ℝ) → F) (Λ : ℝ → (ι → ℝ) → (ι → ℝ))
    (x₀ : ι → ℝ) (n : ℕ) (hn : ∀ a, (word a).length ≤ n)
    (hL : ContDiffAt ℝ (n + 1) L (x₀, jet word φ x₀)) (hφ : ContDiffAt ℝ (2 * n) φ x₀)
    (hΓ : ContDiffAt ℝ 2 (fun q : ℝ × (ι → ℝ) => Γ q.1 q.2) (0, x₀))
    (hΨ : ContDiffAt ℝ (n + 1) (fun q : ℝ × (ι → ℝ) => Ψ q.1 q.2) (0, x₀))
    (hΛ : ContDiffAt ℝ 2 (fun q : ℝ × (ι → ℝ) => Λ q.1 q.2) (0, x₀))
    (hΓ0 : ∀ᶠ x in 𝓝 x₀, Γ 0 x = x) (hΨ0 : ∀ᶠ x in 𝓝 x₀, Ψ 0 x = φ x)
    (hsym : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∫ y in Γ s '' Metric.closedBall x₀ r, dens L word (Ψ s) y
        = ∫ x in Metric.closedBall x₀ r, (dens L word φ x + dvg (Λ s) x)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), |(fderiv ℝ (Γ s) x₀).det| * dens L word (Ψ s) (Γ s x₀)
      = dens L word φ x₀ + dvg (Λ s) x₀ := by
  have hcs : Tendsto (fun s : ℝ => (s, x₀)) (𝓝 0) (𝓝 ((0 : ℝ), x₀)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hjac := jac_curve Γ x₀ hΓ hΓ0
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), (0 : ℝ) < |(fderiv ℝ (Γ s) x₀).det| :=
    hjac.continuousAt.tendsto.eventually
      (lt_mem_nhds (by rw [jac_zero Γ x₀ hΓ0]; exact one_pos))
  have hΓev : ∀ᶠ q in 𝓝 ((0 : ℝ), x₀),
      ContDiffAt ℝ 2 (fun q : ℝ × (ι → ℝ) => Γ q.1 q.2) q := hΓ.eventually (by simp)
  have hΛev : ∀ᶠ q in 𝓝 ((0 : ℝ), x₀),
      ContDiffAt ℝ 2 (fun q : ℝ × (ι → ℝ) => Λ q.1 q.2) q := hΛ.eventually (by simp)
  have hE1 : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 (Γ s) x₀ :=
    (hcs.eventually hΓev).mono fun s hs => (slice_contDiffAt hs).of_le one_le_two
  have hΓc : ContinuousAt (fun q : ℝ × (ι → ℝ) => Γ q.1 q.2) ((0 : ℝ), x₀) := hΓ.continuousAt
  have hk1 : Tendsto (fun q : ℝ × (ι → ℝ) => Γ q.1 q.2) (𝓝 ((0 : ℝ), x₀)) (𝓝 x₀) := by
    have h : Tendsto (fun q : ℝ × (ι → ℝ) => Γ q.1 q.2) (𝓝 ((0 : ℝ), x₀)) (𝓝 (Γ 0 x₀)) :=
      hΓc.tendsto
    rwa [hΓ0.self_of_nhds] at h
  have hfst : Tendsto (fun q : ℝ × (ι → ℝ) => q.1) (𝓝 ((0 : ℝ), x₀)) (𝓝 (0 : ℝ)) :=
    continuousAt_fst.tendsto
  have hT : Tendsto (fun q : ℝ × (ι → ℝ) => (q.1, Γ q.1 q.2)) (𝓝 ((0 : ℝ), x₀))
      (𝓝 ((0 : ℝ), x₀)) := hfst.prodMk_nhds hk1
  have hΨev : ∀ᶠ q in 𝓝 ((0 : ℝ), x₀),
      ContDiffAt ℝ (n + 1) (fun q : ℝ × (ι → ℝ) => Ψ q.1 q.2) q :=
    hΨ.eventually (by exact_mod_cast natCast_ne_infty (n + 1))
  have hΨev' : ∀ᶠ q in 𝓝 ((0 : ℝ), x₀),
      ContDiffAt ℝ (n + 1) (fun q : ℝ × (ι → ℝ) => Ψ q.1 q.2) (q.1, Γ q.1 q.2) :=
    hT.eventually hΨev
  have hLev : ∀ᶠ z in 𝓝 (x₀, jet word φ x₀), ContinuousAt L z :=
    (hL.eventually (by exact_mod_cast natCast_ne_infty (n + 1))).mono fun z hz => hz.continuousAt
  have hk2 : ∀ a, Tendsto (fun q : ℝ × (ι → ℝ) => ddw (word a) (Ψ q.1) (Γ q.1 q.2))
      (𝓝 ((0 : ℝ), x₀)) (𝓝 (ddw (word a) φ x₀)) := by
    intro a
    obtain ⟨D, hD, -, -⟩ := slice_deriv Ψ φ x₀ (word a)
      (hΨ.of_le (by exact_mod_cast Nat.succ_le_succ (hn a))) hΨ0
    have h : Tendsto (fun q : ℝ × (ι → ℝ) => ddw (word a) (Ψ q.1) (Γ q.1 q.2))
        (𝓝 ((0 : ℝ), x₀)) (𝓝 (ddw (word a) (Ψ 0) x₀)) := hD.continuousAt.tendsto.comp hT
    rwa [(ddw_congr (word a) _ _ hΨ0).self_of_nhds] at h
  have hK : Tendsto (fun q : ℝ × (ι → ℝ) => (Γ q.1 q.2, jet word (Ψ q.1) (Γ q.1 q.2)))
      (𝓝 ((0 : ℝ), x₀)) (𝓝 (x₀, jet word φ x₀)) :=
    hk1.prodMk_nhds (tendsto_pi_nhds.2 hk2)
  have hLev' : ∀ᶠ q in 𝓝 ((0 : ℝ), x₀),
      ContinuousAt L (Γ q.1 q.2, jet word (Ψ q.1) (Γ q.1 q.2)) := hK.eventually hLev
  have hjoint := ((hΓev.and hΨev').and (hLev'.and hΛev)).curry_nhds
  have hφ0 : ∀ᶠ x in 𝓝 x₀, ContinuousAt (dens L word φ) x := by
    have hj : ContDiffAt ℝ ((0 : ℕ) : WithTop ℕ∞) (fun y => (y, jet word φ y)) x₀ :=
      contDiffAt_id.prodMk (contDiffAt_pi.2 fun b =>
        contDiffAt_ddw (word b) φ 0 (2 * n) (by have := hn b; omega) (by exact_mod_cast hφ))
    have hd : ContDiffAt ℝ ((0 : ℕ) : WithTop ℕ∞) (dens L word φ) x₀ :=
      (hL.of_le (by simp)).comp x₀ hj
    exact (hd.eventually (natCast_ne_infty 0)).mono fun x hx => hx.continuousAt
  filter_upwards [hpos, hE1, hjoint, hsym] with s hs1 hs2 hs3 hs4
  refine localize (g := fun x => |(fderiv ℝ (Γ s) x).det| * dens L word (Ψ s) (Γ s x))
    (h := fun x => dens L word φ x + dvg (Λ s) x) ?_ ?_ ?_
  · filter_upwards [hs3] with x hx
    obtain ⟨⟨hx1, hx2⟩, hx3, -⟩ := hx
    have hΓs : ContDiffAt ℝ 2 (Γ s) x := slice_contDiffAt hx1
    have hΨs : ContDiffAt ℝ (n + 1) (Ψ s) (Γ s x) := slice_contDiffAt hx2
    have hc1 : ContinuousAt (Γ s) x := hΓs.continuousAt
    have hc2 : ContinuousAt (fderiv ℝ (Γ s)) x :=
      (hΓs.fderiv_right (m := 0) (by rw [zero_add]; exact one_le_two)).continuousAt
    have hc3 : ∀ a, ContinuousAt (ddw (word a) (Ψ s)) (Γ s x) := fun a =>
      (contDiffAt_ddw (word a) (Ψ s) 0 (n + 1) (by have := hn a; omega)
        (by exact_mod_cast hΨs)).continuousAt
    have hc4 : ContinuousAt (fun y => (Γ s y, jet word (Ψ s) (Γ s y))) x :=
      hc1.prodMk (continuousAt_pi.2 fun a => (hc3 a).comp hc1)
    have hc5 : ContinuousAt (fun y => dens L word (Ψ s) (Γ s y)) x :=
      ContinuousAt.comp (g := L) hx3 hc4
    have hc6 : ContinuousAt (fun y => |(fderiv ℝ (Γ s) y).det|) x :=
      continuous_abs.continuousAt.comp
        (ContinuousLinearMap.continuous_det.continuousAt.comp hc2)
    exact hc6.mul hc5
  · filter_upwards [hs3, hφ0] with x hx hx0
    obtain ⟨-, -, hx4⟩ := hx
    have hΛs : ContDiffAt ℝ 2 (Λ s) x := slice_contDiffAt hx4
    have hc2 : ContinuousAt (fderiv ℝ (Λ s)) x :=
      (hΛs.fderiv_right (m := 0) (by rw [zero_add]; exact one_le_two)).continuousAt
    have hc7 : ContinuousAt (fun y => ∑ i, fderiv ℝ (Λ s) y (Pi.single i 1) i) x :=
      tendsto_finset_sum _ fun i _ =>
        (continuous_apply i).continuousAt.comp (hc2.clm_apply continuousAt_const)
    exact hx0.add hc7
  · filter_upwards [pullback (dens L word (Ψ s)) hs2 (abs_pos.1 hs1), hs4] with r hr1 hr2
    exact hr1.symm.trans hr2

theorem identity {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : (ι → ℝ) × (κ → F) → ℝ) (word : κ → List (ι → ℝ)) (φ : (ι → ℝ) → F)
    (Γ : ℝ → (ι → ℝ) → (ι → ℝ)) (Ψ : ℝ → (ι → ℝ) → F) (Λ : ℝ → (ι → ℝ) → (ι → ℝ))
    (x₀ : ι → ℝ) (n : ℕ) (hn : ∀ a, (word a).length ≤ n)
    (hL : ContDiffAt ℝ (n + 1) L (x₀, jet word φ x₀)) (hφ : ContDiffAt ℝ (2 * n) φ x₀)
    (hΓ : ContDiffAt ℝ 2 (fun q : ℝ × (ι → ℝ) => Γ q.1 q.2) (0, x₀))
    (hΨ : ContDiffAt ℝ (n + 1) (fun q : ℝ × (ι → ℝ) => Ψ q.1 q.2) (0, x₀))
    (hΛ : ContDiffAt ℝ 2 (fun q : ℝ × (ι → ℝ) => Λ q.1 q.2) (0, x₀))
    (hΓ0 : ∀ᶠ x in 𝓝 x₀, Γ 0 x = x) (hΨ0 : ∀ᶠ x in 𝓝 x₀, Ψ 0 x = φ x)
    (hsym : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∫ y in Γ s '' Metric.closedBall x₀ r, dens L word (Ψ s) y
        = ∫ x in Metric.closedBall x₀ r, (dens L word φ x + dvg (Λ s) x)) :
    dvg (current L word φ Γ Ψ Λ) x₀ = -(el L word φ x₀ (gen Ψ x₀)) := by
  obtain ⟨hdd, hcurve⟩ := dens_curve L word φ Γ Ψ x₀ n hn hL hΓ hΨ hΓ0 hΨ0
  have hG := (jac_curve Γ x₀ hΓ hΓ0).mul hcurve
  have hH : HasDerivAt (fun s => dens L word φ x₀ + dvg (Λ s) x₀) (dvg (gen Λ) x₀) 0 :=
    (dvg_curve Λ x₀ hΛ).const_add _
  have hEq := pointwise L word φ Γ Ψ Λ x₀ n hn hL hφ hΓ hΨ hΛ hΓ0 hΨ0 hsym
  have hder := (hG.congr_of_eventuallyEq (Filter.EventuallyEq.symm hEq)).unique hH
  have hd0 : dens L word (Ψ 0) (Γ 0 x₀) = dens L word φ x₀ :=
    congrArg L (jet_zero word φ Γ Ψ x₀ hΓ0 hΨ0)
  rw [hd0, jac_zero Γ x₀ hΓ0, one_mul] at hder
  obtain ⟨hfl, hvar⟩ := variation L word φ (gen Ψ) x₀ n hn hL hφ (contDiffAt_gen Ψ x₀ n hΨ)
  have hgΓ : DifferentiableAt ℝ (gen Γ) x₀ :=
    (contDiffAt_gen Γ x₀ 1 (by rw [one_add_one_eq_two]; exact hΓ)).differentiableAt one_ne_zero
  have hgΛ : DifferentiableAt ℝ (gen Λ) x₀ :=
    (contDiffAt_gen Λ x₀ 1 (by rw [one_add_one_eq_two]; exact hΛ)).differentiableAt one_ne_zero
  have h1 : DifferentiableAt ℝ (fun y => dens L word φ y • gen Γ y) x₀ := hdd.smul hgΓ
  have h2 : dvg (current L word φ Γ Ψ Λ) x₀
      = dvg (fun y => dens L word φ y • gen Γ y) x₀ + dvg (flux L word φ (gen Ψ)) x₀
        - dvg (gen Λ) x₀ := by
    rw [← dvg_add h1 hfl]
    exact dvg_sub (h1.add hfl) hgΛ
  rw [h2, dvg_smul hdd hgΓ]
  linarith

theorem head {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : (ι → ℝ) × (κ → F) → ℝ) (word : κ → List (ι → ℝ)) (φ : (ι → ℝ) → F)
    (Γ : ℝ → (ι → ℝ) → (ι → ℝ)) (Ψ : ℝ → (ι → ℝ) → F) (Λ : ℝ → (ι → ℝ) → (ι → ℝ))
    (x₀ : ι → ℝ) (n : ℕ) (hn : ∀ a, (word a).length ≤ n)
    (hL : ContDiffAt ℝ (n + 1) L (x₀, jet word φ x₀)) (hφ : ContDiffAt ℝ (2 * n) φ x₀)
    (hΓ : ContDiffAt ℝ 2 (fun q : ℝ × (ι → ℝ) => Γ q.1 q.2) (0, x₀))
    (hΨ : ContDiffAt ℝ (n + 1) (fun q : ℝ × (ι → ℝ) => Ψ q.1 q.2) (0, x₀))
    (hΛ : ContDiffAt ℝ 2 (fun q : ℝ × (ι → ℝ) => Λ q.1 q.2) (0, x₀))
    (hΓ0 : ∀ᶠ x in 𝓝 x₀, Γ 0 x = x) (hΨ0 : ∀ᶠ x in 𝓝 x₀, Ψ 0 x = φ x)
    (hsym : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∫ y in Γ s '' Metric.closedBall x₀ r, dens L word (Ψ s) y
        = ∫ x in Metric.closedBall x₀ r, (dens L word φ x + dvg (Λ s) x))
    (hEL : el L word φ x₀ = 0) :
    dvg (current L word φ Γ Ψ Λ) x₀ = 0 := by
  rw [identity L word φ Γ Ψ Λ x₀ n hn hL hφ hΓ hΨ hΛ hΓ0 hΨ0 hsym, hEL]
  simp

end W36_F0055

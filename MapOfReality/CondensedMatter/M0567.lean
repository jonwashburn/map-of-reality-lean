import Mathlib

/-!
| Square | Catalog sentence (verbatim) | Headline theorems |
|---|---|---|
| M-0567 | "Derive the spectrum of a chain with asymmetric hopping, real with open ends and complex on a ring, and the piling of its eigenstates at one end, the non-Hermitian skin effect." | `open_similarity`, `open_spectrum`, `all_open_modes`, `uniform_localization`, `singular_spectrum`, `ring_by_roots`, `ring_nonreal`, `ring_real_modes`, `ring_small_or_equal`, `ring_uniform` |
-/

namespace W35M0567

noncomputable section

open Module Module.End Real Finset

variable {n : ℕ}

theorem modes_span {t : Module.End ℂ (Fin n → ℂ)} {μ : Fin n → ℂ}
    {v : Fin n → Fin n → ℂ} (h : ∀ k, t.HasEigenvector (μ k) (v k))
    (hinj : Function.Injective μ) : Submodule.span ℂ (Set.range v) = ⊤ := by
  by_cases hn : n = 0
  · subst n
    refine eq_top_iff.mpr fun x _ => ?_
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  exact (eigenvectors_linearIndependent' t μ hinj v h).span_eq_top_of_card_eq_finrank
    (finrank_pi ℂ).symm

theorem spectrum_of_span {t : Module.End ℂ (Fin n → ℂ)} {μ : Fin n → ℂ}
    {v : Fin n → Fin n → ℂ} (h : ∀ k, t.HasEigenvector (μ k) (v k))
    (hs : Submodule.span ℂ (Set.range v) = ⊤) : spectrum ℂ t = Set.range μ := by
  ext z
  rw [← hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro hz
    by_contra hn
    let f : Module.End ℂ (Fin n → ℂ) := t - z • LinearMap.id
    have htop : LinearMap.range f = ⊤ := by
      apply eq_top_iff.mpr
      rw [← hs]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      have hd : μ k - z ≠ 0 := sub_ne_zero.mpr (fun e => hn ⟨k, e⟩)
      refine LinearMap.mem_range.mpr ⟨(μ k - z)⁻¹ • v k, ?_⟩
      rw [map_smul]
      have hf : f (v k) = (μ k - z) • v k := by
        simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          (h k).apply_eq_smul, sub_smul]
      rw [hf, inv_smul_smul₀ hd]
    obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
    apply (hasEigenvector_iff.mp hx).2
    apply (LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp htop))
    simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hx.apply_eq_smul, sub_self, map_zero]
  · rintro ⟨k, rfl⟩
    exact hasEigenvalue_of_hasEigenvector (h k)

def prev (v : Fin n → ℂ) (j : Fin n) : ℂ :=
  if h : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0

def nextSite (v : Fin n → ℂ) (j : Fin n) : ℂ :=
  if h : j.val + 1 < n then v ⟨j.val + 1, h⟩ else 0

def openPath (n : ℕ) (a b c : ℝ) : Module.End ℂ (Fin n → ℂ) where
  toFun v j := a * prev v j + b * nextSite v j + c * v j
  map_add' v w := by
    funext j
    simp only [prev, nextSite, Pi.add_apply]
    split_ifs <;> ring
  map_smul' z v := by
    funext j
    simp only [prev, nextSite, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

theorem open_apply (a b c : ℝ) (v : Fin n → ℂ) (j : Fin n) :
    openPath n a b c v j = a * prev v j + b * nextSite v j + c * v j := rfl

def gauge (n : ℕ) (r : ℝ) (hr : 0 < r) : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun v j := (r : ℂ) ^ j.val * v j
  invFun v j := ((r : ℂ) ^ j.val)⁻¹ * v j
  left_inv v := by
    funext j
    exact inv_mul_cancel_left₀ (pow_ne_zero j.val (Complex.ofReal_ne_zero.mpr hr.ne')) _
  right_inv v := by
    funext j
    exact mul_inv_cancel_left₀ (pow_ne_zero j.val (Complex.ofReal_ne_zero.mpr hr.ne')) _
  map_add' v w := by
    funext j
    exact mul_add _ _ _
  map_smul' z v := by
    funext j
    exact mul_left_comm _ _ _

def ratio (a b : ℝ) : ℝ := √(a / b)

theorem ratio_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < ratio a b :=
  Real.sqrt_pos.mpr (div_pos ha hb)

theorem gauge_rates {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(a * b) * ratio a b = a ∧ b * ratio a b = √(a * b) := by
  have hr := ratio_pos ha hb
  have hr2 : (ratio a b) ^ 2 = a / b := Real.sq_sqrt (div_pos ha hb).le
  have he : b * ratio a b = √(a * b) := by
    apply (sq_eq_sq₀ (mul_pos hb hr).le (Real.sqrt_nonneg _)).mp
    rw [mul_pow, hr2, Real.sq_sqrt (mul_pos ha hb).le]
    field_simp
  refine ⟨?_, he⟩
  rw [← he, mul_assoc, ← sq, hr2]
  field_simp

theorem open_similarity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) (v : Fin n → ℂ) :
    openPath n a b c (gauge n (ratio a b) (ratio_pos ha hb) v) =
      gauge n (ratio a b) (ratio_pos ha hb) (openPath n √(a*b) √(a*b) c v) := by
  let r := ratio a b
  let g := √(a*b)
  let D := gauge n r (ratio_pos ha hb)
  have hp : (g : ℂ) * (r : ℂ) = (a : ℂ) := by exact_mod_cast (gauge_rates ha hb).1
  have hn : (b : ℂ) * (r : ℂ) = (g : ℂ) := by exact_mod_cast (gauge_rates ha hb).2
  have hd (w : Fin n → ℂ) (j : Fin n) : D w j = (r : ℂ) ^ j.val * w j := rfl
  change openPath n a b c (D v) = D (openPath n g g c v)
  funext j
  have left : (a : ℂ) * prev (D v) j = (r : ℂ) ^ j.val * (g * prev v j) := by
    unfold prev
    split
    · next hj =>
        rw [hd, ← hp]
        have hh : (r : ℂ) ^ j.val = (r : ℂ) ^ (j.val - 1) * r :=
          by simpa only [Nat.sub_add_cancel hj] using pow_succ (r : ℂ) (j.val - 1)
        rw [hh]
        ring
    · simp
  have right : (b : ℂ) * nextSite (D v) j = (r : ℂ) ^ j.val * (g * nextSite v j) := by
    unfold nextSite
    split
    · rw [hd, ← hn]
      simp only [pow_succ]
      ring
    · simp
  rw [open_apply, left, right, hd, hd, open_apply]
  ring

def phase (k : Fin n) : ℝ := ((k.val + 1 : ℕ) : ℝ) * π / (n + 1 : ℝ)

theorem phase_mem (k : Fin n) : phase k ∈ Set.Ioo 0 π := by
  have h : ((k.val + 1 : ℕ) : ℝ) < (n : ℝ) + 1 := by
    exact_mod_cast Nat.succ_lt_succ k.isLt
  constructor
  · unfold phase
    positivity
  · unfold phase
    rw [div_lt_iff₀ (by positivity), mul_comm π]
    exact mul_lt_mul_of_pos_right h pi_pos

theorem phase_strict : StrictMono (phase (n := n)) := by
  intro k l h
  have he : ((k.val + 1 : ℕ) : ℝ) < ((l.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_lt_succ (Fin.lt_def.mp h)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right he pi_pos) (by positivity)

def ss (x : ℝ) (i : ℕ) : ℂ := (Real.sin ((i : ℝ) * x) : ℂ)

def sine (k j : Fin n) : ℂ := ss (phase k) (j.val + 1)

theorem ss_start (x : ℝ) : ss x 0 = 0 := by simp [ss]

theorem ss_stop (k : Fin n) : ss (phase k) (n+1) = 0 := by
  have hh : ((n + 1 : ℕ) : ℝ) * phase k = ((k.val + 1 : ℕ) : ℝ) * π := by
    unfold phase
    push_cast
    field_simp
  rw [ss, hh, Real.sin_nat_mul_pi, Complex.ofReal_zero]

theorem sine_prev (k j : Fin n) : prev (sine k) j = ss (phase k) j.val := by
  unfold prev
  split
  · next hj => simp only [sine, Nat.sub_add_cancel hj]
  · next hj => rw [Nat.eq_zero_of_not_pos hj, ss_start]

theorem sine_next (k j : Fin n) :
    nextSite (sine k) j = ss (phase k) (j.val+2) := by
  unfold nextSite
  split
  · rfl
  · next hj =>
      rw [show j.val + 2 = n + 1 by omega, ss_stop]

theorem ss_recurrence (x : ℝ) (i : ℕ) :
    ss x i + ss x (i+2) = (2 : ℂ) * (Real.cos x : ℂ) * ss x (i+1) := by
  have h : Real.sin ((i : ℝ) * x) + Real.sin (((i + 2 : ℕ) : ℝ) * x) =
      2 * Real.cos x * Real.sin (((i + 1 : ℕ) : ℝ) * x) := by
    let y := ((i + 1 : ℕ) : ℝ) * x
    have h1 : (i : ℝ) * x = y - x := by unfold y; push_cast; ring
    have h2 : ((i + 2 : ℕ) : ℝ) * x = y + x := by unfold y; push_cast; ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]
    change _ = 2 * Real.cos x * Real.sin y
    ring
  unfold ss
  exact_mod_cast h

theorem sine_apply (g c : ℝ) (k : Fin n) :
    openPath n g g c (sine k) = ((c + 2 * g * Real.cos (phase k) : ℝ) : ℂ) • sine k := by
  funext j
  rw [open_apply, sine_prev, sine_next, ← mul_add, ss_recurrence, Pi.smul_apply,
    smul_eq_mul, sine]
  push_cast
  ring

def mode (a b : ℝ) (k j : Fin n) : ℂ :=
  (ratio a b : ℂ) ^ j.val * sine k j

def energy (a b c : ℝ) (k : Fin n) : ℂ :=
  ((c + 2 * √(a * b) * Real.cos (phase k) : ℝ) : ℂ)

theorem mode_zero (a b : ℝ) (k : Fin n) :
    mode a b k ⟨0, Nat.zero_lt_of_lt k.isLt⟩ = (Real.sin (phase k) : ℂ) := by
  simp [mode, sine, ss]

theorem mode_nonzero (a b : ℝ) (k : Fin n) : mode a b k ≠ 0 := by
  intro h
  have e := mode_zero a b k
  rw [h, Pi.zero_apply] at e
  exact (Complex.ofReal_ne_zero.mpr
    (Real.sin_pos_of_pos_of_lt_pi (phase_mem k).1 (phase_mem k).2).ne') e.symm

theorem open_modes {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) (k : Fin n) :
    (openPath n a b c).HasEigenvector (energy a b c k) (mode a b k) := by
  rw [hasEigenvector_iff, mem_eigenspace_iff]
  refine ⟨?_, mode_nonzero a b k⟩
  let D := gauge n (ratio a b) (ratio_pos ha hb)
  change openPath n a b c (D (sine k)) = energy a b c k • D (sine k)
  unfold D
  rw [open_similarity ha hb, sine_apply, map_smul]
  rfl

theorem energy_injective {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    Function.Injective (energy (n := n) a b c) := by
  intro k l he
  apply phase_strict.injective
  apply Real.strictAntiOn_cos.injOn (Set.Ioo_subset_Icc_self (phase_mem k))
    (Set.Ioo_subset_Icc_self (phase_mem l))
  have hh := Complex.ofReal_injective he
  exact mul_left_cancel₀ (show 2 * √(a*b) ≠ 0 by positivity) (add_left_cancel hh)

theorem open_complete {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    Submodule.span ℂ (Set.range (mode (n := n) a b)) = ⊤ :=
  modes_span (open_modes ha hb c) (energy_injective ha hb c)

theorem open_spectrum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    spectrum ℂ (openPath n a b c) = Set.range (energy (n := n) a b c) :=
  spectrum_of_span (open_modes ha hb c) (open_complete ha hb c)

theorem open_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ (openPath n a b c)) : z.im = 0 := by
  rw [open_spectrum ha hb] at hz
  obtain ⟨k, rfl⟩ := hz
  exact Complex.ofReal_im _

theorem equal_hopping {b : ℝ} (hb : 0 < b) (k : Fin n) : mode b b k = sine k := by
  funext j
  simp [mode, ratio, div_self hb.ne']

theorem vanish {a b c : ℝ} (hb : b ≠ 0) {v : Fin n → ℂ} {z : ℂ}
    (he : openPath n a b c v = z • v) (h0 : ∀ h : 0 < n, v ⟨0, h⟩ = 0) : v = 0 := by
  funext j
  obtain ⟨i, hi⟩ := j
  change v ⟨i, hi⟩ = 0
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact h0 hi
    | succ i =>
      let k : Fin n := ⟨i, by omega⟩
      have hk : v k = 0 := ih i (by omega) k.isLt
      have hp : prev v k = 0 := by
        unfold prev
        split
        · exact ih (i-1) (by omega) (by omega)
        · rfl
      have hn : nextSite v k = v ⟨i+1, hi⟩ := by
        simp only [nextSite, k, dif_pos hi]
      have hj := congrFun he k
      rw [open_apply, hp, hn, hk, Pi.smul_apply, hk, smul_zero, mul_zero, mul_zero,
        zero_add, add_zero] at hj
      exact (mul_eq_zero.mp hj).resolve_left (Complex.ofReal_ne_zero.mpr hb)

theorem all_open_modes {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    {v : Fin n → ℂ} {z : ℂ} (hv : (openPath n a b c).HasEigenvector z v) :
    ∃ k : Fin n, z = energy a b c k ∧ ∃ u : ℂ, u ≠ 0 ∧ v = u • mode a b k := by
  have hz := (hasEigenvalue_of_hasEigenvector hv).mem_spectrum
  rw [open_spectrum ha hb] at hz
  obtain ⟨k, rfl⟩ := hz
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  have hne : mode a b k i ≠ 0 := by
    rw [show mode a b k i = _ from mode_zero a b k]
    exact Complex.ofReal_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi (phase_mem k).1 (phase_mem k).2).ne'
  let u := v i / mode a b k i
  have hh : v - u • mode a b k = 0 := by
    apply vanish (a := a) (c := c) hb.ne' (z := energy a b c k)
    · rw [map_sub, map_smul, hv.apply_eq_smul, (open_modes ha hb c k).apply_eq_smul,
        smul_sub, smul_comm u]
    · intro h
      change v i - u * mode a b k i = 0
      rw [show u = _ from rfl, div_mul_cancel₀ _ hne, sub_self]
  have hvu := sub_eq_zero.mp hh
  refine ⟨k, rfl, u, ?_, hvu⟩
  intro hu
  rw [hu, zero_smul] at hvu
  exact (hasEigenvector_iff.mp hv).2 hvu

def flipVec (v : Fin n → ℂ) (i : Fin n) : ℂ := v i.rev

theorem flip_flip (v : Fin n → ℂ) : flipVec (flipVec v) = v := by
  funext j
  simp [flipVec]

theorem flip_prev (v : Fin n → ℂ) (j : Fin n) :
    prev (flipVec v) j = nextSite v j.rev := by
  unfold prev nextSite flipVec
  split_ifs
  · apply congrArg v
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  · rename_i h hn
    rw [Fin.val_rev] at hn
    omega
  · rename_i h hn
    rw [Fin.val_rev] at hn
    omega
  · rfl

theorem flip_next (v : Fin n → ℂ) (j : Fin n) :
    nextSite (flipVec v) j = prev v j.rev := by
  simpa only [flip_flip, Fin.rev_rev] using (flip_prev (flipVec v) j.rev).symm

theorem flip_path (a b c : ℝ) (v : Fin n → ℂ) :
    openPath n b a c (flipVec v) = flipVec (openPath n a b c v) := by
  funext j
  rw [open_apply, flip_prev, flip_next]
  simp only [flipVec, open_apply, add_comm ((b : ℂ) * _)]

theorem flip_eigen {a b c : ℝ} {v : Fin n → ℂ} {z : ℂ}
    (hv : (openPath n a b c).HasEigenvector z v) :
    (openPath n b a c).HasEigenvector z (flipVec v) := by
  rw [hasEigenvector_iff, mem_eigenspace_iff, flip_path, hv.apply_eq_smul]
  refine ⟨rfl, ?_⟩
  intro hh
  apply (hasEigenvector_iff.mp hv).2
  rw [← flip_flip v, hh]
  rfl

theorem sine_size (x : ℝ) (i : ℕ) :
    |Real.sin ((i : ℝ) * x)| ≤ (i : ℝ) * |Real.sin x| := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

theorem ratio_lt {a b : ℝ} (hb : 0 < b) (hlt : a < b) : ratio a b < 1 := by
  unfold ratio
  rw [Real.sqrt_lt' zero_lt_one, one_pow]
  exact (div_lt_one hb).mpr hlt

theorem envelope {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) {v : Fin n → ℂ} {z : ℂ}
    (hv : (openPath n a b c).HasEigenvector z v) (j : Fin n) :
    ‖v j‖ ≤ ((j.val : ℝ) + 1) * ratio a b ^ j.val * ‖v ⟨0, Nat.zero_lt_of_lt j.isLt⟩‖ := by
  obtain ⟨k, _, u, _, rfl⟩ := all_open_modes ha hb hv
  rw [Pi.smul_apply, Pi.smul_apply, mode_zero, smul_eq_mul, smul_eq_mul, norm_mul,
    norm_mul, mode, norm_mul, norm_pow, sine, ss, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (ratio_pos ha hb)]
  have h := sine_size (phase k) (j.val+1)
  push_cast at h ⊢
  calc
    _ ≤ ‖u‖ * (ratio a b ^ j.val * (((j.val : ℝ) + 1) * |Real.sin (phase k)|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
        (pow_nonneg (ratio_pos ha hb).le _)) (norm_nonneg _)
    _ = _ := by ring

def mass (v : Fin n → ℂ) : ℝ := ∑ j, ‖v j‖ ^ 2

theorem point_le_mass (v : Fin n → ℂ) (j : Fin n) : ‖v j‖ ^ 2 ≤ mass v :=
  single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)

theorem mass_pos {v : Fin n → ℂ} (hv : v ≠ 0) : 0 < mass v := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hj) 2) (point_le_mass v j)

theorem flip_mass (v : Fin n → ℂ) : mass (flipVec v) = mass v :=
  Equiv.sum_comp (Fin.revPerm (n := n)) (fun i => ‖v i‖ ^ 2)

def tailConstant (r : ℝ) : ℝ := ∑' i : ℕ, ((i : ℝ) + 1)^2 * r^i

theorem weight_sum {r : ℝ} (hp : 0 < r) (hr : r < 1) :
    Summable (fun i : ℕ => ((i : ℝ) + 1)^2 * r^i) := by
  have hrn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hp]
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrn
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hrn
  apply ((h2.add (h1.mul_left 2)).add (summable_geometric_of_norm_lt_one hrn)).congr
  intro i
  ring

theorem tail_limit {r : ℝ} (hp : 0 < r) (hr : r < 1) :
    Filter.Tendsto (fun d : ℕ => tailConstant r * r ^ d) Filter.atTop (nhds 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hr).const_mul (tailConstant r)

theorem left_tail {a b c : ℝ} (ha : 0 < a) (hlt : a < b) {v : Fin n → ℂ} {z : ℂ}
    (hv : (openPath n a b c).HasEigenvector z v) (d : ℕ) :
    (∑ j : Fin n, if d ≤ j.val then ‖v j‖ ^ 2 else 0) / mass v ≤
      tailConstant (ratio a b) * ratio a b ^ d := by
  have hb := ha.trans hlt
  have hm := mass_pos (hasEigenvector_iff.mp hv).2
  let r := ratio a b
  have hp : 0 < r := ratio_pos ha hb
  have hr : r < 1 := ratio_lt hb hlt
  apply (div_le_iff₀ hm).mpr
  calc
    _ ≤ ∑ j : Fin n, (((j.val : ℝ) + 1)^2 * r ^ j.val * r ^ d * mass v) := by
      refine sum_le_sum fun j _ => ?_
      split
      · next hj =>
        let i : Fin n := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
        have hpj : r ^ j.val ≤ r ^ d := pow_le_pow_of_le_one hp.le hr.le hj
        calc
          _ ≤ (((j.val : ℝ) + 1) * r ^ j.val * ‖v i‖)^2 :=
            pow_le_pow_left₀ (norm_nonneg _) (envelope ha hb hv j) 2
          _ = ((j.val : ℝ) + 1)^2 * r ^ j.val * r ^ j.val * ‖v i‖ ^ 2 := by ring
          _ ≤ _ := by
            gcongr
            exact point_le_mass v i
      · positivity
    _ = (∑ j : Fin n, ((j.val : ℝ) + 1)^2 * r ^ j.val) * r ^ d * mass v := by
      rw [sum_mul, sum_mul]
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ((j : ℝ) + 1)^2 * r ^ j) n]
      have hs : (∑ j ∈ range n, ((j : ℝ) + 1)^2 * r ^ j) ≤ tailConstant r :=
        (weight_sum hp hr).sum_le_tsum _ (fun _ _ => by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
        (pow_nonneg hp.le _)) hm.le

theorem right_tail {a b c : ℝ} (hb : 0 < b) (hlt : b < a) {v : Fin n → ℂ} {z : ℂ}
    (hv : (openPath n a b c).HasEigenvector z v) (d : ℕ) :
    (∑ j : Fin n, if d ≤ j.rev.val then ‖v j‖ ^ 2 else 0) / mass v ≤
      tailConstant (ratio b a) * ratio b a ^ d := by
  have h := left_tail hb hlt (flip_eigen hv) d
  rw [flip_mass] at h
  have hsum := Equiv.sum_comp (Fin.revPerm (n := n))
    (fun j => if d ≤ j.rev.val then ‖v j‖ ^ 2 else 0)
  rw [← hsum]
  simpa only [Fin.revPerm_apply, Fin.rev_rev, flipVec] using h

theorem right_only_value {a c : ℝ} {v : Fin n → ℂ} {z : ℂ}
    (hv : (openPath n a 0 c).HasEigenvector z v) : z = (c : ℂ) := by
  by_contra hn
  apply (hasEigenvector_iff.mp hv).2
  funext j
  obtain ⟨i, hi⟩ := j
  change v ⟨i, hi⟩ = 0
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let k : Fin n := ⟨i, hi⟩
    have hp : prev v k = 0 := by
      unfold prev
      split
      · next hk => exact ih (i-1) (by change 0 < i at hk; omega) (by omega)
      · rfl
    have hh := congrFun hv.apply_eq_smul k
    rw [open_apply, hp, mul_zero, Complex.ofReal_zero, zero_mul, zero_add, zero_add,
      Pi.smul_apply, smul_eq_mul] at hh
    have hx : (z - (c : ℂ)) * v k = 0 := by rw [sub_mul, hh, sub_self]
    exact (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hn)

theorem right_only_mode {a c : ℝ} (ha : a ≠ 0) {v : Fin n → ℂ} {z : ℂ} :
    (openPath n a 0 c).HasEigenvector z v ↔
      z = (c : ℂ) ∧ v ≠ 0 ∧ ∀ j : Fin n, j.val + 1 < n → v j = 0 := by
  constructor
  · intro h
    refine ⟨right_only_value h, (hasEigenvector_iff.mp h).2, ?_⟩
    intro j hj
    let k : Fin n := ⟨j.val+1, hj⟩
    have hp : prev v k = v j := by simp [prev, k]
    have he := congrFun h.apply_eq_smul k
    rw [open_apply, hp, Complex.ofReal_zero, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul,
      right_only_value h] at he
    exact (mul_eq_zero.mp (add_right_cancel (he.trans (zero_add _).symm))).resolve_left
      (Complex.ofReal_ne_zero.mpr ha)
  · rintro ⟨rfl, hn, h⟩
    rw [hasEigenvector_iff, mem_eigenspace_iff]
    refine ⟨?_, hn⟩
    funext j
    have hp : prev v j = 0 := by
      unfold prev
      split
      · exact h _ (by simp only; omega)
      · rfl
    simp [open_apply, hp]

theorem left_only_mode {b c : ℝ} (hb : b ≠ 0) {v : Fin n → ℂ} {z : ℂ} :
    (openPath n 0 b c).HasEigenvector z v ↔
      z = (c : ℂ) ∧ v ≠ 0 ∧ ∀ j : Fin n, 0 < j.val → v j = 0 := by
  constructor
  · intro h
    have hr := (right_only_mode hb).mp (flip_eigen h)
    refine ⟨hr.1, (hasEigenvector_iff.mp h).2, ?_⟩
    intro j hj
    simpa only [flipVec, Fin.rev_rev] using hr.2.2 j.rev (by rw [Fin.val_rev]; omega)
  · rintro ⟨rfl, hn, h⟩
    rw [hasEigenvector_iff, mem_eigenspace_iff]
    refine ⟨?_, hn⟩
    funext j
    have hp : nextSite v j = 0 := by
      unfold nextSite
      split
      · exact h _ (by simp)
      · rfl
    simp [open_apply, hp]

theorem no_hop (c : ℝ) (v : Fin n → ℂ) : openPath n 0 0 c v = (c : ℂ) • v := by
  funext j
  simp [open_apply]

theorem right_only_spectrum (a c : ℝ) :
    spectrum ℂ (openPath n a 0 c) = {z : ℂ | 0 < n ∧ z = (c : ℂ)} := by
  ext z
  rw [← hasEigenvalue_iff_mem_spectrum, Set.mem_setOf_eq]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    obtain ⟨j, _⟩ := Function.ne_iff.mp (hasEigenvector_iff.mp hv).2
    exact ⟨Nat.zero_lt_of_lt j.isLt, right_only_value hv⟩
  · rintro ⟨hn, rfl⟩
    let k : Fin n := ⟨n-1, by omega⟩
    let v : Fin n → ℂ := Pi.single k 1
    have hv : v ≠ 0 := by
      intro h
      have hh := congrFun h k
      simp [v] at hh
    apply hasEigenvalue_of_hasEigenvector (x := v)
    rw [hasEigenvector_iff, mem_eigenspace_iff]
    refine ⟨?_, hv⟩
    funext j
    have hp : prev v j = 0 := by
      unfold prev
      split
      · have hne : (⟨j.val - 1, by omega⟩ : Fin n) ≠ k := by
          intro h
          have e := congrArg Fin.val h
          simp only [k] at e
          omega
        exact Pi.single_eq_of_ne hne _
      · rfl
    simp [open_apply, hp]

theorem singular_spectrum {a b : ℝ} (h : a = 0 ∨ b = 0) (c : ℝ) :
    spectrum ℂ (openPath n a b c) = {z : ℂ | 0 < n ∧ z = (c : ℂ)} := by
  rcases h with rfl | rfl
  · rw [← right_only_spectrum b c]
    ext z
    rw [← hasEigenvalue_iff_mem_spectrum, ← hasEigenvalue_iff_mem_spectrum]
    constructor
    · intro hz
      obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
      exact hasEigenvalue_of_hasEigenvector (flip_eigen hv)
    · intro hz
      obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
      exact hasEigenvalue_of_hasEigenvector (flip_eigen hv)
  · exact right_only_spectrum a c

def forward (j : Fin n) : Fin n :=
  if h : j.val + 1 < n then ⟨j.val + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt j.isLt⟩

def backward (j : Fin n) : Fin n :=
  if h : 0 < j.val then ⟨j.val - 1, by omega⟩ else ⟨n-1, by have := j.isLt; omega⟩

theorem forward_backward (j : Fin n) : forward (backward j) = j := by
  unfold backward
  split
  · next hj =>
      unfold forward
      rw [dif_pos (show j.val - 1 + 1 < n by omega)]
      exact Fin.ext (Nat.sub_add_cancel hj)
  · next hj =>
      unfold forward
      rw [dif_neg (show ¬ n - 1 + 1 < n by omega)]
      exact Fin.ext (Nat.eq_zero_of_not_pos hj).symm

def ringPath (n : ℕ) (a b c : ℝ) : Module.End ℂ (Fin n → ℂ) where
  toFun v j := a * v (backward j) + b * v (forward j) + c * v j
  map_add' v w := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' z v := by
    funext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

theorem ring_apply (a b c : ℝ) (v : Fin n → ℂ) (j : Fin n) :
    ringPath n a b c v j = a * v (backward j) + b * v (forward j) + c * v j := rfl

def primitive (n : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / n)

def root (k : Fin n) : ℂ := primitive n ^ k.val

theorem primitive_spec (hn : 0 < n) : IsPrimitiveRoot (primitive n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem root_pow (k : Fin n) : root k ^ n = 1 := by
  have hp := primitive_spec (Nat.zero_lt_of_lt k.isLt)
  rw [root, ← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]

theorem root_norm (k : Fin n) : ‖root k‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (root_pow k) (Nat.zero_lt_of_lt k.isLt).ne'

theorem root_nonzero (k : Fin n) : root k ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [root_norm]; exact one_ne_zero)

theorem root_inj : Function.Injective (root (n := n)) := by
  intro k l h
  exact Fin.ext ((primitive_spec (Nat.zero_lt_of_lt k.isLt)).pow_inj k.isLt l.isLt h)

theorem all_roots (hn : 0 < n) :
    Set.range (root (n := n)) = {z : ℂ | z ^ n = 1} := by
  haveI : NeZero n := ⟨hn.ne'⟩
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    exact root_pow k
  · intro hz
    obtain ⟨i, hi, hh⟩ := (primitive_spec hn).eq_pow_of_pow_eq_one (ξ := z) hz
    exact ⟨⟨i, hi⟩, hh⟩

def plane (k j : Fin n) : ℂ := root k ^ j.val

theorem plane_size (k j : Fin n) : ‖plane k j‖ = 1 := by
  rw [plane, norm_pow, root_norm, one_pow]

theorem plane_ne (k : Fin n) : plane k ≠ 0 := by
  intro h
  have he := plane_size k k
  rw [h, Pi.zero_apply, norm_zero] at he
  exact zero_ne_one he

theorem plane_forward (k j : Fin n) : plane k (forward j) = root k * plane k j := by
  simp only [plane, ← pow_succ']
  unfold forward
  split
  · rfl
  · next hj =>
      rw [show j.val + 1 = n by omega, root_pow]
      exact pow_zero _

theorem plane_backward (k j : Fin n) : plane k (backward j) = (root k)⁻¹ * plane k j := by
  rw [← inv_mul_cancel_left₀ (root_nonzero k) (plane k (backward j)),
    ← plane_forward, forward_backward]

def ringEnergy (a b c : ℝ) (k : Fin n) : ℂ :=
  (a : ℂ) * (root k)⁻¹ + (b : ℂ) * root k + c

theorem ring_modes (a b c : ℝ) (k : Fin n) :
    (ringPath n a b c).HasEigenvector (ringEnergy a b c k) (plane k) := by
  rw [hasEigenvector_iff, mem_eigenspace_iff]
  refine ⟨?_, plane_ne k⟩
  funext j
  rw [ring_apply, plane_backward, plane_forward, Pi.smul_apply, smul_eq_mul, ringEnergy]
  ring

theorem ring_complete : Submodule.span ℂ (Set.range (plane (n := n))) = ⊤ := by
  apply modes_span (t := ringPath n 0 1 0) (μ := root) _ root_inj
  intro k
  simpa [ringEnergy] using ring_modes 0 1 0 k

theorem ring_spectrum (a b c : ℝ) :
    spectrum ℂ (ringPath n a b c) = Set.range (ringEnergy (n := n) a b c) :=
  spectrum_of_span (ring_modes a b c) ring_complete

theorem ring_by_roots (hn : 0 < n) (a b c : ℝ) :
    spectrum ℂ (ringPath n a b c) =
      (fun z : ℂ => a * z⁻¹ + b * z + c) '' {z : ℂ | z ^ n = 1} := by
  rw [ring_spectrum, ← all_roots hn, ← Set.range_comp]
  rfl

open scoped ComplexConjugate

theorem root_star (k : Fin n) : conj (root k) = (root k)⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, root_norm]
  simp

theorem ring_im (a b c : ℝ) (k : Fin n) :
    (ringEnergy a b c k).im = (b - a) * (root k).im := by
  rw [ringEnergy, ← root_star]
  simp [Complex.mul_im]
  ring

theorem ring_real_iff (a b c : ℝ) (k : Fin n) :
    (ringEnergy a b c k).im = 0 ↔ a = b ∨ n ∣ k.val * 2 := by
  rw [ring_im, mul_eq_zero, sub_eq_zero, eq_comm (a := b), ← Complex.conj_eq_iff_im,
    root_star]
  have he : (root k)⁻¹ = root k ↔ root k ^ 2 = 1 := by
    constructor
    · intro h
      simpa only [h, ← sq] using mul_inv_cancel₀ (root_nonzero k)
    · intro h
      apply mul_left_cancel₀ (root_nonzero k)
      rw [mul_inv_cancel₀ (root_nonzero k), ← sq, h]
  rw [he, root, ← pow_mul, (primitive_spec (Nat.zero_lt_of_lt k.isLt)).pow_eq_one_iff_dvd]

theorem ring_nonreal {a b : ℝ} (h : a ≠ b) (c : ℝ) (hn : 3 ≤ n) :
    ∃ z ∈ spectrum ℂ (ringPath n a b c), z.im ≠ 0 := by
  let k : Fin n := ⟨1, by omega⟩
  refine ⟨ringEnergy a b c k, ?_, ?_⟩
  · exact (hasEigenvalue_of_hasEigenvector (ring_modes a b c k)).mem_spectrum
  · rw [Ne, ring_real_iff]
    intro he
    have hd : n ∣ 2 := by simpa [k] using he.resolve_left h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega

theorem ring_small_or_equal {a b c : ℝ} (h : n ≤ 2 ∨ a = b) {z : ℂ}
    (hz : z ∈ spectrum ℂ (ringPath n a b c)) : z.im = 0 := by
  rw [ring_spectrum] at hz
  obtain ⟨k, rfl⟩ := hz
  rw [ring_real_iff]
  rcases h with hn | e
  · right
    have hk : k.val < n := k.isLt
    have hd : n ∣ 2 := by
      rcases (show n = 1 ∨ n = 2 by omega) with e | e <;> (subst n; decide)
    exact dvd_mul_of_dvd_right hd k.val
  · exact Or.inl e

theorem ring_real_modes {a b : ℝ} (h : a ≠ b) (c : ℝ) (k : Fin n) :
    (ringEnergy a b c k).im = 0 ↔ k.val = 0 ∨ k.val * 2 = n := by
  rw [ring_real_iff, or_iff_right h]
  constructor
  · rintro ⟨m, hm⟩
    have hlt : m < 2 := by
      by_contra! hg
      have := Nat.mul_le_mul_left n hg
      omega
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · rw [mul_zero] at hm
      exact Or.inl (by omega)
    · rw [mul_one] at hm
      exact Or.inr hm
  · rintro (e | e)
    · rw [e, zero_mul]
      exact dvd_zero _
    · rw [e]

theorem ring_re (a b c : ℝ) (k : Fin n) :
    (ringEnergy a b c k).re = (a + b) * (root k).re + c := by
  rw [ringEnergy, ← root_star]
  simp [Complex.mul_re]
  ring

theorem ring_injective {a b : ℝ} (h : a ≠ b) (hp : a + b ≠ 0) (c : ℝ) :
    Function.Injective (ringEnergy (n := n) a b c) := by
  intro i j e
  apply root_inj
  apply Complex.ext
  · have he := congrArg Complex.re e
    rw [ring_re, ring_re] at he
    exact mul_left_cancel₀ hp (add_right_cancel he)
  · have he := congrArg Complex.im e
    rw [ring_im, ring_im] at he
    exact mul_left_cancel₀ (sub_ne_zero.mpr h.symm) he

theorem ring_uniform {a b c : ℝ} (h : a ≠ b) (hp : a + b ≠ 0)
    {v : Fin n → ℂ} {z : ℂ} (hv : (ringPath n a b c).HasEigenvector z v)
    (i j : Fin n) : ‖v i‖ = ‖v j‖ := by
  have hz := (hasEigenvalue_of_hasEigenvector hv).mem_spectrum
  rw [ring_spectrum] at hz
  obtain ⟨k, rfl⟩ := hz
  have hspan : v ∈ Submodule.span ℂ (Set.range plane) := by rw [ring_complete]; trivial
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hspan
  have hli := eigenvectors_linearIndependent' (ringPath n a b c) (ringEnergy a b c)
    (ring_injective h hp c) (plane (n := n)) (ring_modes a b c)
  have he : ∑ l, (u l * ringEnergy a b c l) • plane l =
      ∑ l, (ringEnergy a b c k * u l) • plane l := by
    have heq := hv.apply_eq_smul
    rw [← hu, map_sum, smul_sum] at heq
    simpa only [map_smul, fun l => (ring_modes a b c l).apply_eq_smul, smul_smul] using heq
  have hu0 (l : Fin n) (hl : l ≠ k) : u l = 0 := by
    have hmul := Fintype.linearIndependent_iffₛ.mp hli
      (fun m => u m * ringEnergy a b c m) (fun m => ringEnergy a b c k * u m) he l
    by_contra hu'
    apply hl
    apply ring_injective h hp c
    exact mul_left_cancel₀ hu' (hmul.trans (mul_comm _ _))
  rw [sum_eq_single k (fun l _ hl => by rw [hu0 l hl, zero_smul])
    (fun hn => (hn (mem_univ k)).elim)] at hu
  rw [← hu, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
    plane_size, plane_size]

theorem uniform_localization {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, ∀ (n : ℕ) (c : ℝ) (z : ℂ) (v : Fin n → ℂ),
      (openPath n a b c).HasEigenvector z v →
        (∑ j : Fin n, if d ≤ (if a < b then j.val else j.rev.val) then ‖v j‖ ^ 2 else 0)
          / mass v < ε := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have ht := tail_limit (ratio_pos ha hb) (ratio_lt hb hlt)
    obtain ⟨d, hd⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨d, ?_⟩
    intro n c z v hv
    simp only [if_pos hlt]
    exact lt_of_le_of_lt (left_tail ha hlt hv d) hd
  · have ht := tail_limit (ratio_pos hb ha) (ratio_lt ha hgt)
    obtain ⟨d, hd⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨d, ?_⟩
    intro n c z v hv
    simp only [if_neg hgt.not_gt]
    exact lt_of_le_of_lt (right_tail hb hgt hv d) hd

end

end W35M0567

import Mathlib

open Set Filter Topology
open scoped BoundedContinuousFunction

namespace W37T0095

def symmetrySet {G E : Type*} (act : G → E → E) (x : E) : Set G :=
  {g | act g x = x}

section Topological

variable {P S : Type*} [TopologicalSpace P]

def SymmetryChangePoint (sym : P → S) (p : P) : Prop :=
  ∀ N ∈ 𝓝 p, ∃ q ∈ N, sym q ≠ sym p

theorem connected_region_joining_different_symmetries_contains_symmetry_change_point
    {sym : P → S} {W : Set P} (hW : IsPreconnected W) {a b : P}
    (ha : a ∈ W) (hb : b ∈ W) (hab : sym a ≠ sym b) :
    ∃ p ∈ W, SymmetryChangePoint sym p := by
  by_contra hcon
  have hloc : ∀ p ∈ W, ∀ᶠ q in 𝓝 p, sym q = sym p := by
    intro p hp
    by_contra hne
    refine hcon ⟨p, hp, fun N hN => ?_⟩
    by_contra hall
    apply hne
    filter_upwards [hN] with q hq
    by_contra hq'
    exact hall ⟨q, hq, hq'⟩
  have hu : IsOpen {q | ∀ᶠ r in 𝓝 q, sym r = sym a} := isOpen_setOf_eventually_nhds
  have hv : IsOpen {q | ∀ᶠ r in 𝓝 q, sym r ≠ sym a} := isOpen_setOf_eventually_nhds
  have hcover : W ⊆ {q | ∀ᶠ r in 𝓝 q, sym r = sym a} ∪ {q | ∀ᶠ r in 𝓝 q, sym r ≠ sym a} := by
    intro p hp
    by_cases h : sym p = sym a
    · left
      filter_upwards [hloc p hp] with q hq
      exact hq.trans h
    · right
      filter_upwards [hloc p hp] with q hq
      rw [hq]
      exact h
  have hau : (W ∩ {q | ∀ᶠ r in 𝓝 q, sym r = sym a}).Nonempty := ⟨a, ha, hloc a ha⟩
  have hbv : (W ∩ {q | ∀ᶠ r in 𝓝 q, sym r ≠ sym a}).Nonempty := by
    refine ⟨b, hb, ?_⟩
    filter_upwards [hloc b hb] with q hq
    rw [hq]
    exact fun h => hab h.symm
  obtain ⟨q, -, hq1, hq2⟩ := hW _ _ hu hv hcover hau hbv
  exact hq2.self_of_nhds hq1.self_of_nhds

theorem line_with_free_end_cannot_carry_all_symmetry_change_points
    {sym : P → S} {U L : Set P} (hconn : IsPreconnected (U \ L)) {a b : P}
    (ha : a ∈ U \ L) (hb : b ∈ U \ L) (hab : sym a ≠ sym b) :
    ¬ ∀ p ∈ U, SymmetryChangePoint sym p → p ∈ L := by
  intro hall
  obtain ⟨p, hp, hchange⟩ :=
    connected_region_joining_different_symmetries_contains_symmetry_change_point hconn ha hb hab
  exact hp.2 (hall p hp.1 hchange)

def SymmetryChangingLineTerminatesAt (sym : P → S) (L : Set P) (c : P) : Prop :=
  ∃ U : Set P, IsOpen U ∧ c ∈ U ∧ IsPreconnected (U \ L) ∧
    (∀ p ∈ U, SymmetryChangePoint sym p → p ∈ L) ∧
    ∃ a ∈ U \ L, ∃ b ∈ U \ L, sym a ≠ sym b

theorem symmetry_changing_coexistence_line_cannot_terminate
    (sym : P → S) (L : Set P) (c : P) :
    ¬ SymmetryChangingLineTerminatesAt sym L c := by
  rintro ⟨U, -, -, hconn, hall, a, ha, b, hb, hab⟩
  exact line_with_free_end_cannot_carry_all_symmetry_change_points hconn ha hb hab hall

end Topological

section Analytic

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem symmetry_persists_across_transition_free_region
    {state : P → E} {T : E → E} {W A : Set P}
    (hT : AnalyticOnNhd ℝ T Set.univ)
    (hW : IsPreconnected W) (hstate : AnalyticOnNhd ℝ state W)
    (hA : IsOpen A) (hAW : (A ∩ W).Nonempty)
    (hsym : ∀ p ∈ A, T (state p) = state p) :
    ∀ p ∈ W, T (state p) = state p := by
  obtain ⟨p₀, hp₀A, hp₀W⟩ := hAW
  have hf : AnalyticOnNhd ℝ (fun p => T (state p) - state p) W := fun p hp =>
    ((hT (state p) (Set.mem_univ _)).comp (hstate p hp)).sub (hstate p hp)
  have h0 : (fun p => T (state p) - state p) =ᶠ[𝓝 p₀] 0 := by
    filter_upwards [hA.mem_nhds hp₀A] with p hp
    simp [hsym p hp]
  intro p hp
  exact sub_eq_zero.mp (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hW hp₀W h0 hp)

theorem every_path_between_phases_of_different_symmetry_crosses_a_transition
    {state : P → E} {T : E → E} {A : Set P} {a b : P}
    (hT : AnalyticOnNhd ℝ T Set.univ) (hA : IsOpen A) (ha : a ∈ A)
    (hsymA : ∀ p ∈ A, T (state p) = state p) (hb : T (state b) ≠ state b)
    (γ : Path a b) :
    ∃ t, ¬ AnalyticAt ℝ state (γ t) := by
  by_contra hno
  push_neg at hno
  have hW : IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
  have han : AnalyticOnNhd ℝ state (Set.range γ) := by
    rintro p ⟨t, rfl⟩
    exact hno t
  exact hb (symmetry_persists_across_transition_free_region hT hW han hA
    ⟨a, ha, ⟨0, γ.source⟩⟩ hsymA b ⟨1, γ.target⟩)

theorem phases_joined_without_transition_have_equal_symmetry
    {G : Type*} {act : G → E → E} {state : P → E} {W A B : Set P} {HA HB : Set G}
    (hact : ∀ g, AnalyticOnNhd ℝ (act g) Set.univ)
    (hW : IsPreconnected W) (hstate : AnalyticOnNhd ℝ state W)
    (hA : IsOpen A) (hB : IsOpen B)
    (hAW : (A ∩ W).Nonempty) (hBW : (B ∩ W).Nonempty)
    (hHA : ∀ p ∈ A, symmetrySet act (state p) = HA)
    (hHB : ∀ p ∈ B, symmetrySet act (state p) = HB) :
    HA = HB := by
  obtain ⟨a, haA, haW⟩ := hAW
  obtain ⟨b, hbB, hbW⟩ := hBW
  ext g
  constructor
  · intro hg
    have hall := symmetry_persists_across_transition_free_region (hact g) hW hstate hA
      ⟨a, haA, haW⟩ (fun p hp => by
        have hmem : g ∈ symmetrySet act (state p) := by
          rw [hHA p hp]
          exact hg
        exact hmem)
    have hmem : g ∈ symmetrySet act (state b) := hall b hbW
    rwa [hHB b hbB] at hmem
  · intro hg
    have hall := symmetry_persists_across_transition_free_region (hact g) hW hstate hB
      ⟨b, hbB, hbW⟩ (fun p hp => by
        have hmem : g ∈ symmetrySet act (state p) := by
          rw [hHB p hp]
          exact hg
        exact hmem)
    have hmem : g ∈ symmetrySet act (state a) := hall a haW
    rwa [hHA a haA] at hmem

def EndsAtCriticalPoint (state : P → E) (L A B : Set P) (c : P) : Prop :=
  ∃ U : Set P, IsOpen U ∧ c ∈ U ∧ IsPreconnected (U \ L) ∧
    AnalyticOnNhd ℝ state (U \ L) ∧ (A ∩ (U \ L)).Nonempty ∧ (B ∩ (U \ L)).Nonempty

theorem coexistence_line_cannot_end_at_critical_point_of_distinguishing_symmetry
    {state : P → E} {T : E → E} {L A B : Set P}
    (hT : AnalyticOnNhd ℝ T Set.univ) (hA : IsOpen A)
    (hsymA : ∀ p ∈ A, T (state p) = state p)
    (hbrokenB : ∀ p ∈ B, T (state p) ≠ state p) (c : P) :
    ¬ EndsAtCriticalPoint state L A B c := by
  rintro ⟨U, -, -, hconn, han, hAU, ⟨b, hbB, hbW⟩⟩
  exact hbrokenB b hbB
    (symmetry_persists_across_transition_free_region hT hconn han hA hAU hsymA b hbW)

theorem coexistence_line_between_phases_of_different_symmetry_cannot_end_at_critical_point
    {G : Type*} {act : G → E → E} {state : P → E} {L A B : Set P} {HA HB : Set G}
    (hact : ∀ g, AnalyticOnNhd ℝ (act g) Set.univ)
    (hA : IsOpen A) (hB : IsOpen B)
    (hHA : ∀ p ∈ A, symmetrySet act (state p) = HA)
    (hHB : ∀ p ∈ B, symmetrySet act (state p) = HB)
    (hdiff : HA ≠ HB) (c : P) :
    ¬ EndsAtCriticalPoint state L A B c := by
  rintro ⟨U, -, -, hconn, han, hAU, hBU⟩
  exact hdiff
    (phases_joined_without_transition_have_equal_symmetry hact hconn han hA hB hAU hBU hHA hHB)

def halfLineFrom (c u : P) : Set P :=
  {x | ∃ s : ℝ, 0 ≤ s ∧ x = c + s • u}

theorem complement_of_straight_line_ending_at_point_is_preconnected
    {U : Set P} {c u : P} (hU : Convex ℝ U) (hu : u ≠ 0) (hz : c - u ∈ U) :
    IsPreconnected (U \ halfLineFrom c u) := by
  have hstar : StarConvex ℝ (c - u) (U \ halfLineFrom c u) := by
    intro q hq α β hα hβ hαβ
    refine ⟨hU hz hq.1 hα hβ hαβ, ?_⟩
    rintro ⟨s, hs, hEq⟩
    rcases eq_or_lt_of_le hβ with hβ0 | hβpos
    · have hα1 : α = 1 := by linarith
      subst hα1
      subst hβ0
      rw [zero_smul, add_zero, one_smul] at hEq
      have h3 : (s + 1) • u = 0 := by
        have h4 : (s + 1) • u = (c + s • u) - (c - u) := by module
        rw [h4, ← hEq, sub_self]
      rcases smul_eq_zero.mp h3 with h | h
      · linarith
      · exact hu h
    · apply hq.2
      refine ⟨(s + α) / β, div_nonneg (add_nonneg hs hα) hβpos.le, ?_⟩
      have hβne : β ≠ 0 := ne_of_gt hβpos
      have hα' : α = 1 - β := by linarith
      subst hα'
      have h1 : β • q = β • (c + ((s + (1 - β)) / β) • u) := by
        have h2 : β • q = c + s • u - (1 - β) • (c - u) := by
          rw [← hEq]
          abel
        rw [h2, smul_add, smul_smul, mul_div_cancel₀ _ hβne]
        module
      exact smul_right_injective P hβne h1
  exact isPreconnected_of_forall (c - u) fun q hq =>
    ⟨segment ℝ (c - u) q, starConvex_iff_segment_subset.mp hstar hq,
      left_mem_segment ℝ (c - u) q, right_mem_segment ℝ (c - u) q,
      (convex_segment (c - u) q).isPreconnected⟩

theorem phases_on_both_sides_of_straight_line_that_ends_have_equal_symmetry
    {G : Type*} {act : G → E → E} {state : P → E} {U A B : Set P} {HA HB : Set G} {c u : P}
    (hact : ∀ g, AnalyticOnNhd ℝ (act g) Set.univ)
    (hU : Convex ℝ U) (hu : u ≠ 0) (hz : c - u ∈ U)
    (hstate : AnalyticOnNhd ℝ state (U \ halfLineFrom c u))
    (hA : IsOpen A) (hB : IsOpen B)
    (hAU : (A ∩ (U \ halfLineFrom c u)).Nonempty)
    (hBU : (B ∩ (U \ halfLineFrom c u)).Nonempty)
    (hHA : ∀ p ∈ A, symmetrySet act (state p) = HA)
    (hHB : ∀ p ∈ B, symmetrySet act (state p) = HB) :
    HA = HB :=
  phases_joined_without_transition_have_equal_symmetry hact
    (complement_of_straight_line_ending_at_point_is_preconnected hU hu hz)
    hstate hA hB hAU hBU hHA hHB

end Analytic

section SolidLiquid

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]

noncomputable def translateDensity (v : V) : (V →ᵇ ℝ) →L[ℝ] (V →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ρ => ρ.compContinuous ⟨fun x => x + v, continuous_id.add continuous_const⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun ρ => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg ρ)).mpr
        (fun x => ρ.norm_coe_le_norm (x + v)))

theorem translateDensity_apply (v : V) (ρ : V →ᵇ ℝ) (x : V) :
    translateDensity v ρ x = ρ (x + v) :=
  rfl

def IsLiquidDensity (ρ : V →ᵇ ℝ) : Prop :=
  ∀ v : V, translateDensity v ρ = ρ

def IsCrystallineDensity (ρ : V →ᵇ ℝ) : Prop :=
  ∃ v : V, translateDensity v ρ ≠ ρ

theorem solid_liquid_coexistence_line_cannot_end_at_critical_point
    {state : P → (V →ᵇ ℝ)} {L Liquid Solid : Set P}
    (hLiquidOpen : IsOpen Liquid)
    (hLiquid : ∀ p ∈ Liquid, IsLiquidDensity (state p))
    (hSolid : ∀ p ∈ Solid, IsCrystallineDensity (state p)) (c : P) :
    ¬ EndsAtCriticalPoint state L Liquid Solid c := by
  rintro ⟨U, -, -, hconn, han, hLU, ⟨b, hbS, hbW⟩⟩
  obtain ⟨v, hv⟩ := hSolid b hbS
  exact hv (symmetry_persists_across_transition_free_region
    ((translateDensity v).analyticOnNhd Set.univ) hconn han hLiquidOpen hLU
    (fun p hp => hLiquid p hp v) b hbW)

theorem every_path_from_liquid_to_solid_crosses_a_transition
    {state : P → (V →ᵇ ℝ)} {Liquid : Set P} {a b : P}
    (hLiquidOpen : IsOpen Liquid) (ha : a ∈ Liquid)
    (hLiquid : ∀ p ∈ Liquid, IsLiquidDensity (state p))
    (hb : IsCrystallineDensity (state b)) (γ : Path a b) :
    ∃ t, ¬ AnalyticAt ℝ state (γ t) := by
  obtain ⟨v, hv⟩ := hb
  exact every_path_between_phases_of_different_symmetry_crosses_a_transition
    ((translateDensity v).analyticOnNhd Set.univ) hLiquidOpen ha
    (fun p hp => hLiquid p hp v) hv γ

end SolidLiquid

section Witnesses

theorem witness_phases_of_different_symmetry_exist :
    ∃ (act : Bool → ℝ → ℝ) (state : ℝ → ℝ) (A B : Set ℝ) (HA HB : Set Bool),
      (∀ g, AnalyticOnNhd ℝ (act g) Set.univ) ∧ IsOpen A ∧ IsOpen B ∧
      A.Nonempty ∧ B.Nonempty ∧
      (∀ p ∈ A, symmetrySet act (state p) = HA) ∧
      (∀ p ∈ B, symmetrySet act (state p) = HB) ∧ HA ≠ HB ∧
      (∃ p, SymmetryChangePoint (fun q => symmetrySet act (state q)) p) ∧
      (∀ γ : Path (-1 : ℝ) 1, ∃ t, ¬ AnalyticAt ℝ state (γ t)) := by
  have hact : ∀ g : Bool, AnalyticOnNhd ℝ (fun x : ℝ => if g then -x else x) Set.univ := by
    intro g
    cases g
    · simpa using (analyticOnNhd_id : AnalyticOnNhd ℝ (fun x : ℝ => x) Set.univ)
    · simpa using (analyticOnNhd_id : AnalyticOnNhd ℝ (fun x : ℝ => x) Set.univ).neg
  have hHA : ∀ p ∈ Set.Iio (0 : ℝ),
      symmetrySet (fun (g : Bool) (x : ℝ) => if g then -x else x) (max p 0) = Set.univ := by
    intro p hp
    have hp' : max p 0 = 0 := max_eq_right (le_of_lt hp)
    ext g
    simp [symmetrySet, hp']
  have hHB : ∀ p ∈ Set.Ioi (0 : ℝ),
      symmetrySet (fun (g : Bool) (x : ℝ) => if g then -x else x) (max p 0) = {false} := by
    intro p hp
    have hp0 : (0 : ℝ) < p := hp
    have hp' : max p 0 = p := max_eq_left (le_of_lt hp0)
    ext g
    cases g
    · simp [symmetrySet]
    · have hne : ¬ (-p = p) := by
        intro h
        linarith
      simp [symmetrySet, hp', hne]
  have hdiff : (Set.univ : Set Bool) ≠ {false} := by
    intro h
    have hmem : true ∈ (Set.univ : Set Bool) := Set.mem_univ true
    rw [h] at hmem
    simp at hmem
  refine ⟨fun g x => if g then -x else x, fun p => max p 0, Set.Iio 0, Set.Ioi 0,
    Set.univ, {false}, hact, isOpen_Iio, isOpen_Ioi, ⟨-1, by norm_num⟩, ⟨1, by norm_num⟩,
    hHA, hHB, hdiff, ?_, ?_⟩
  · obtain ⟨p, -, hp⟩ :=
      connected_region_joining_different_symmetries_contains_symmetry_change_point
        (sym := fun q : ℝ => symmetrySet (fun (g : Bool) (x : ℝ) => if g then -x else x) (max q 0))
        isPreconnected_univ (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
        (by
          have h1 := hHA (-1) (by norm_num)
          have h2 := hHB 1 (by norm_num)
          intro h
          exact hdiff (h1.symm.trans (h.trans h2)))
    exact ⟨p, hp⟩
  · intro γ
    refine every_path_between_phases_of_different_symmetry_crosses_a_transition
      (hact true) isOpen_Iio (show (-1 : ℝ) ∈ Set.Iio (0 : ℝ) by norm_num) ?_ ?_ γ
    · intro p hp
      have hp' : max p 0 = 0 := max_eq_right (le_of_lt hp)
      simp [hp']
    · norm_num

theorem witness_line_between_phases_of_equal_symmetry_can_end_at_critical_point :
    ∃ (act : Unit → ℝ → ℝ) (state : ℝ × ℝ → ℝ) (L A B : Set (ℝ × ℝ)) (HA HB : Set Unit)
      (c : ℝ × ℝ),
      (∀ g, AnalyticOnNhd ℝ (act g) Set.univ) ∧ IsOpen A ∧ IsOpen B ∧
      (∀ p ∈ A, symmetrySet act (state p) = HA) ∧
      (∀ p ∈ B, symmetrySet act (state p) = HB) ∧ HA = HB ∧
      EndsAtCriticalPoint state L A B c := by
  refine ⟨fun _ x => x, fun p => p.2, halfLineFrom ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)),
    {p | 0 < p.2}, {p | p.2 < 0}, Set.univ, Set.univ, (0, 0), ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro _
    exact analyticOnNhd_id
  · exact isOpen_lt continuous_const continuous_snd
  · exact isOpen_lt continuous_snd continuous_const
  · intro p _
    ext g
    simp [symmetrySet]
  · intro p _
    ext g
    simp [symmetrySet]
  · refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_, ?_, ?_, ?_⟩
    · exact complement_of_straight_line_ending_at_point_is_preconnected convex_univ
        (by simp) (Set.mem_univ _)
    · exact fun p _ => analyticAt_snd
    · refine ⟨(0, 1), by simp, Set.mem_univ _, ?_⟩
      rintro ⟨s, -, hs⟩
      have h2 := congrArg Prod.snd hs
      simp at h2
    · refine ⟨(0, -1), by simp, Set.mem_univ _, ?_⟩
      rintro ⟨s, -, hs⟩
      have h2 := congrArg Prod.snd hs
      simp at h2

noncomputable def periodicDensity : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup Real.cos Real.continuous_cos 1
    (fun x => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one x)

theorem periodicDensity_apply (x : ℝ) : periodicDensity x = Real.cos x :=
  rfl

theorem witness_solid_liquid_model_exists :
    ∃ (state : ℝ → (ℝ →ᵇ ℝ)) (Liquid Solid : Set ℝ),
      IsOpen Liquid ∧ Liquid.Nonempty ∧ Solid.Nonempty ∧
      (∀ p ∈ Liquid, IsLiquidDensity (state p)) ∧
      (∀ p ∈ Solid, IsCrystallineDensity (state p)) ∧
      (∀ p ∈ Solid, translateDensity (2 * Real.pi) (state p) = state p) := by
  refine ⟨fun p => BoundedContinuousFunction.const ℝ 1 + (max p 0) • periodicDensity,
    Set.Iio 0, Set.Ioi 0, isOpen_Iio, ⟨-1, by norm_num⟩, ⟨1, by norm_num⟩, ?_, ?_, ?_⟩
  · intro p hp v
    have hp' : max p 0 = 0 := max_eq_right (le_of_lt hp)
    ext x
    simp [translateDensity_apply, hp']
  · intro p hp
    have hp0 : (0 : ℝ) < p := hp
    have hp' : max p 0 = p := max_eq_left (le_of_lt hp0)
    refine ⟨Real.pi, fun h => ?_⟩
    have h2 := congrArg (fun f : ℝ →ᵇ ℝ => f 0) h
    simp [translateDensity_apply, periodicDensity_apply, hp'] at h2
    linarith
  · intro p _
    ext x
    simp [translateDensity_apply, periodicDensity_apply]

end Witnesses

end W37T0095

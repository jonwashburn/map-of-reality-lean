import Mathlib

noncomputable section

namespace W35B.Mayer

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Nat Classical

abbrev Labels := Finset ℕ
abbrev Graph := Finset Labels

def bonds (s : Labels) := s.powerset.erase ∅

def graphs (s : Labels) := (bonds s).powerset

lemma valid {g : Graph} {s : Labels} :
    g ∈ graphs s ↔ ∀ e ∈ g, e.Nonempty ∧ e ⊆ s := by
  simp only [graphs, bonds, mem_powerset, subset_iff, mem_erase, nonempty_iff_ne_empty]

def Sealed (g : Graph) (t : Labels) : Prop :=
  ∀ e ∈ g, ∀ i ∈ e, i ∈ t → e ⊆ t

def Joined (r : ℕ) (s : Labels) (g : Graph) : Prop :=
  ∀ t : Labels, r ∈ t → Sealed g t → s ⊆ t

def linked (r : ℕ) (s : Labels) := (graphs s).filter (Joined r s)

def core (r : ℕ) (s : Labels) (g : Graph) : Labels :=
  s.filter fun i => ∀ t : Labels, r ∈ t → Sealed g t → i ∈ t

lemma sealed_core {s : Labels} {g : Graph} (hg : g ∈ graphs s) (r : ℕ) :
    Sealed g (core r s g) := by
  intro e he i hi h j hj
  exact mem_filter.mpr ⟨(valid.mp hg e he).2 hj, fun t ht hs =>
    hs e he i hi ((mem_filter.mp h).2 t ht hs) hj⟩

lemma core_joined {s : Labels} {g : Graph} (hg : g ∈ graphs s) {r : ℕ} (hr : r ∈ s) :
    (g.filter fun e => e ⊆ core r s g) ∈ linked r (core r s g) := by
  refine mem_filter.mpr ⟨valid.mpr ?_, ?_⟩
  · intro e he
    obtain ⟨he, hs⟩ := mem_filter.mp he
    exact ⟨(valid.mp hg e he).1, hs⟩
  · intro t ht hc i hi
    have hrt : r ∈ core r s g := mem_filter.mpr ⟨hr, fun _ h _ => h⟩
    have hc' : Sealed g (t ∩ core r s g) := by
      intro e he j hj h
      obtain ⟨hjt, hjc⟩ := mem_inter.mp h
      have hs := sealed_core hg r e he j hj hjc
      exact subset_inter (hc e (mem_filter.mpr ⟨he, hs⟩) j hj hjt) hs
    exact (mem_inter.mp ((mem_filter.mp hi).2 _ (mem_inter.mpr ⟨ht, hrt⟩) hc')).1

abbrev Split := Σ _ : Labels, Graph × Graph

def pieces (r : ℕ) (s : Labels) : Finset Split :=
  s.powerset.sigma fun t => linked r (insert r t) ×ˢ graphs (s \ t)

def joinG (q : Split) := q.2.1 ∪ q.2.2

def splitG (r : ℕ) (s : Labels) (g : Graph) : Split :=
  let u := core r (insert r s) g
  ⟨u.erase r, g.filter (fun e => e ⊆ u), g.filter (fun e => ¬ e ⊆ u)⟩

lemma split_surj {r : ℕ} {s : Labels} {g : Graph} (hg : g ∈ graphs (insert r s)) :
    ∃ q ∈ pieces r s, joinG q = g := by
  let u := core r (insert r s) g
  have hr : r ∈ u := mem_filter.mpr ⟨mem_insert_self _ _, fun _ h _ => h⟩
  refine ⟨splitG r s g, ?_, ?_⟩
  · simp only [splitG, pieces, mem_sigma, mem_powerset, mem_product]
    change u.erase r ⊆ s ∧ (g.filter fun e => e ⊆ u) ∈ linked r (insert r (u.erase r)) ∧
      (g.filter fun e => ¬ e ⊆ u) ∈ graphs (s \ u.erase r)
    rw [insert_erase hr]
    refine ⟨?_, core_joined hg (mem_insert_self _ _), valid.mpr ?_⟩
    · intro i hi
      obtain ⟨hne, hm⟩ := mem_erase.mp hi
      exact (mem_insert.mp (mem_filter.mp hm).1).resolve_left hne
    · intro e he
      obtain ⟨he, hn⟩ := mem_filter.mp he
      refine ⟨(valid.mp hg e he).1, ?_⟩
      intro i hi
      have hnu : i ∉ u := fun h => hn (sealed_core hg r e he i hi h)
      have hir : i ≠ r := fun h => hnu (h.symm ▸ hr)
      exact mem_sdiff.mpr ⟨(mem_insert.mp ((valid.mp hg e he).2 hi)).resolve_left hir,
        fun h => hnu (mem_erase.mp h).2⟩
  · exact filter_union_filter_not_eq (fun e => e ⊆ u) g

lemma sides {r : ℕ} {s t : Labels} (hr : r ∉ s) :
    Disjoint (insert r t) (s \ t) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨his, hit⟩ := mem_sdiff.mp hj
  rcases mem_insert.mp hi with rfl | h
  · exact hr his
  · exact hit h

lemma apart {a b : Graph} {u v : Labels} (ha : a ∈ graphs u) (hb : b ∈ graphs v)
    (hd : Disjoint u v) : Disjoint a b := by
  refine disjoint_left.mpr ?_
  intro e he hf
  obtain ⟨i, hi⟩ := (valid.mp ha e he).1
  exact disjoint_left.mp hd ((valid.mp ha e he).2 hi) ((valid.mp hb e hf).2 hi)

lemma recover {r : ℕ} {s u v : Labels} {a b : Graph} (ha : a ∈ linked r u)
    (hb : b ∈ graphs v) (hd : Disjoint u v) (hu : u ⊆ s) (hr : r ∈ u) :
    core r s (a ∪ b) = u ∧ ((a ∪ b).filter fun e => e ⊆ u) = a ∧
      ((a ∪ b).filter fun e => ¬ e ⊆ u) = b := by
  obtain ⟨hga, hja⟩ := mem_filter.mp ha
  have hn (e : Labels) (he : e ∈ b) (i : ℕ) (hi : i ∈ e) : i ∉ u :=
    fun h => disjoint_left.mp hd h ((valid.mp hb e he).2 hi)
  have hh (e : Labels) (he : e ∈ b) : ¬ e ⊆ u := by
    obtain ⟨i, hi⟩ := (valid.mp hb e he).1
    exact fun h => hn e he i hi (h hi)
  have hs : Sealed (a ∪ b) u := by
    intro e he i hi h
    rcases mem_union.mp he with he | he
    · exact (valid.mp hga e he).2
    · exact (hn e he i hi h).elim
  refine ⟨Subset.antisymm ?_ ?_, ?_, ?_⟩
  · exact fun _ hi => (mem_filter.mp hi).2 u hr hs
  · intro i hi
    exact mem_filter.mpr ⟨hu hi, fun t ht hc =>
      hja t ht (fun e he => hc e (mem_union.mpr (.inl he))) hi⟩
  · ext e
    rw [mem_filter, mem_union]
    exact ⟨fun ⟨h, h'⟩ => h.resolve_right (fun he => hh e he h'),
      fun he => ⟨.inl he, (valid.mp hga e he).2⟩⟩
  · ext e
    rw [mem_filter, mem_union]
    exact ⟨fun ⟨h, h'⟩ => h.resolve_left (fun he => h' (valid.mp hga e he).2),
      fun he => ⟨.inr he, hh e he⟩⟩

lemma cutback {r : ℕ} {s : Labels} (hr : r ∉ s) (q : Split) (hq : q ∈ pieces r s) :
    splitG r s (joinG q) = q := by
  obtain ⟨t, a, b⟩ := q
  simp only [pieces, mem_sigma, mem_powerset, mem_product] at hq
  obtain ⟨ht, ha, hb⟩ := hq
  obtain ⟨h1, h2, h3⟩ := recover ha hb (sides hr) (insert_subset_insert r ht) (mem_insert_self _ _)
  have hrt : r ∉ t := fun h => hr (ht h)
  simp only [splitG, joinG, h1, h2, h3, erase_insert hrt]

def total (w : Labels → ℝ) (s : Labels) := ∑ g ∈ graphs s, ∏ e ∈ g, w e

def cluster (w : Labels → ℝ) (r : ℕ) (s : Labels) :=
  ∑ g ∈ linked r s, ∏ e ∈ g, w e

/-- (w : Labels → ℝ) {r : ℕ} {s : Labels} (hr : r ∉ s) : total w (insert r s) = ∑ t ∈ s.powerset, cluster w r (insert r t) * total w (s \ t) -/
theorem factor (w : Labels → ℝ) {r : ℕ} {s : Labels} (hr : r ∉ s) :
    total w (insert r s) = ∑ t ∈ s.powerset, cluster w r (insert r t) * total w (s \ t) := by
  have aux (t : Labels) : cluster w r (insert r t) * total w (s \ t) =
      ∑ ab ∈ linked r (insert r t) ×ˢ graphs (s \ t),
        (∏ e ∈ ab.1, w e) * ∏ e ∈ ab.2, w e := by
    rw [sum_product]
    rw [cluster, total, sum_mul]
    simp only [mul_sum]
  simp_rw [aux]
  rw [sum_sigma']
  symm
  apply sum_bij (fun q _ => joinG q)
  · rintro ⟨t, a, b⟩ hq
    simp only [mem_sigma, mem_powerset, mem_product] at hq
    obtain ⟨ht, ha, hb⟩ := hq
    apply valid.mpr
    intro e he
    rcases mem_union.mp he with h | h
    · obtain ⟨hne, hs⟩ := valid.mp (mem_filter.mp ha).1 e h
      exact ⟨hne, hs.trans (insert_subset_insert r ht)⟩
    · obtain ⟨hne, hs⟩ := valid.mp hb e h
      exact ⟨hne, hs.trans (sdiff_subset.trans (subset_insert _ _))⟩
  · intro q hq p hp h
    have h₁ := cutback hr q hq
    rw [h] at h₁
    exact h₁.symm.trans (cutback hr p hp)
  · intro g hg
    obtain ⟨q, hq, h⟩ := split_surj hg
    exact ⟨q, hq, h⟩
  · rintro ⟨t, a, b⟩ hq
    simp only [mem_sigma, mem_powerset, mem_product] at hq
    exact (prod_union (apart (mem_filter.mp hq.2.1).1 hq.2.2 (sides hr))).symm

def weight (E : Labels → ℝ) (s : Labels) := Real.exp (-∑ e ∈ bonds s, E e)

def bond (E : Labels → ℝ) (e : Labels) := Real.exp (-E e) - 1

/-- (E : Labels → ℝ) (s : Labels) : weight E s = total (bond E) s -/
theorem expansion (E : Labels → ℝ) (s : Labels) : weight E s = total (bond E) s := by
  unfold weight
  rw [← sum_neg_distrib, Real.exp_sum]
  unfold total graphs
  rw [← prod_one_add]
  simp [bond]

def pairEnergy (V : Labels → ℝ) (e : Labels) : ℝ := if e.card = 2 then V e else 0

def pairs (P : Finset Graph) := P.filter fun g => ∀ e ∈ g, e.card = 2

lemma pair_restrict (V : Labels → ℝ) (P : Finset Graph) :
    (∑ g ∈ P, ∏ e ∈ g, bond (pairEnergy V) e) = ∑ g ∈ pairs P, ∏ e ∈ g, bond V e := by
  calc
    _ = ∑ g ∈ pairs P, ∏ e ∈ g, bond (pairEnergy V) e := by
      symm
      apply sum_subset (filter_subset _ _)
      intro g hg hn
      have h : ¬ ∀ e ∈ g, e.card = 2 := fun h => hn (mem_filter.mpr ⟨hg, h⟩)
      push Not at h
      obtain ⟨e, he, he2⟩ := h
      exact prod_eq_zero he (by simp [bond, pairEnergy, he2])
    _ = _ := by
      refine sum_congr rfl fun g hg => prod_congr rfl fun e he => ?_
      rw [bond, pairEnergy, if_pos ((mem_filter.mp hg).2 e he), bond]

/-- (V : Labels → ℝ) (r : ℕ) (s : Labels) : weight (pairEnergy V) s = (∑ g ∈ pairs (graphs s), ∏ e ∈ g, bond V e) ∧ cluster (bond (pairEnergy V)) r s = ∑ g ∈ pairs (linked r s), ∏ e ∈ g, bond V e -/
theorem pair_formula (V : Labels → ℝ) (r : ℕ) (s : Labels) :
    weight (pairEnergy V) s = (∑ g ∈ pairs (graphs s), ∏ e ∈ g, bond V e) ∧
      cluster (bond (pairEnergy V)) r s = ∑ g ∈ pairs (linked r s), ∏ e ∈ g, bond V e := by
  rw [expansion]
  exact ⟨pair_restrict V _, pair_restrict V _⟩

section Config

variable {E : Type*} [MeasurableSpace E]

def W (H : Labels → (ℕ → E) → ℝ) (s : Labels) (x : ℕ → E) : ℝ :=
  weight (fun e => H e x) s

def U (H : Labels → (ℕ → E) → ℝ) (r : ℕ) (s : Labels) (x : ℕ → E) : ℝ :=
  cluster (bond fun e => H e x) r s

def Z (μ : Measure (ℕ → E)) (H : Labels → (ℕ → E) → ℝ) (s : Labels) :=
  ∫ x, W H s x ∂μ

def C (μ : Measure (ℕ → E)) (H : Labels → (ℕ → E) → ℝ) (r : ℕ) (s : Labels) :=
  ∫ x, U H r s x ∂μ

def LocalOn (s : Labels) (f : (ℕ → E) → ℝ) : Prop :=
  ∀ x y : ℕ → E, (∀ i ∈ s, x i = y i) → f x = f y

omit [MeasurableSpace E] in
lemma weight_local {H : Labels → (ℕ → E) → ℝ} (hl : ∀ e, LocalOn e (H e))
    (s : Labels) : LocalOn s (W H s) := by
  intro x y h
  unfold W weight
  congr 2
  exact sum_congr rfl fun e he =>
    hl e x y fun i hi => h i (mem_powerset.mp (mem_erase.mp he).2 hi)

omit [MeasurableSpace E] in
lemma cluster_local {H : Labels → (ℕ → E) → ℝ} (hl : ∀ e, LocalOn e (H e))
    (r : ℕ) (s : Labels) : LocalOn s (U H r s) := by
  intro x y h
  refine sum_congr rfl fun g hg => prod_congr rfl fun e he => ?_
  have he' := (valid.mp (mem_filter.mp hg).1 e he).2
  simp only [bond, hl e x y (fun i hi => h i (he' hi))]

lemma weight_meas {H : Labels → (ℕ → E) → ℝ} (hm : ∀ e, Measurable (H e))
    (s : Labels) : Measurable (W H s) := by
  unfold W weight
  fun_prop

lemma cluster_meas {H : Labels → (ℕ → E) → ℝ} (hm : ∀ e, Measurable (H e))
    (r : ℕ) (s : Labels) : Measurable (U H r s) := by
  unfold U cluster bond
  fun_prop

def pad [Nonempty E] (s : Labels) (x : ↥s → E) (i : ℕ) : E :=
  if h : i ∈ s then x ⟨i,h⟩ else Classical.arbitrary E

lemma pad_meas [Nonempty E] (s : Labels) : Measurable (pad (E := E) s) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i ∈ s
  · simpa only [pad, dif_pos hi] using (measurable_pi_apply (X := fun _ : ↥s => E) ⟨i,hi⟩)
  · simp only [pad, dif_neg hi]
    exact measurable_const

lemma local_indep [Nonempty E] {μ : Measure (ℕ → E)}
    (hi : iIndepFun (fun i (x : ℕ → E) => x i) μ)
    {s t : Labels} (hd : Disjoint s t)
    {f g : (ℕ → E) → ℝ} (hf : LocalOn s f) (hg : LocalOn t g)
    (mf : Measurable f) (mg : Measurable g) : IndepFun f g μ := by
  have h := (hi.indepFun_finset s t hd (fun i => measurable_pi_apply i)).comp
    (mf.comp (pad_meas s)) (mg.comp (pad_meas t))
  have eq (u : Labels) (a : (ℕ → E) → ℝ) (ha : LocalOn u a) :
      (a ∘ pad u) ∘ (fun (x : ℕ → E) (i : ↥u) => x i) = a := by
    funext x
    exact ha _ x (by intro i hi'; simp [pad, hi'])
  rwa [eq s f hf, eq t g hg] at h

omit [MeasurableSpace E] in
lemma weight_empty (H : Labels → (ℕ → E) → ℝ) (x : ℕ → E) : W H ∅ x = 1 := by
  simp [W, weight, bonds]

omit [MeasurableSpace E] in
lemma rooted (H : Labels → (ℕ → E) → ℝ) {r : ℕ} {s : Labels} (hr : r ∉ s) (x : ℕ → E) :
    W H (insert r s) x = ∑ t ∈ s.powerset, U H r (insert r t) x * W H (s \ t) x := by
  unfold W U
  simp_rw [expansion]
  exact factor _ hr

variable {μ : Measure (ℕ → E)} {H : Labels → (ℕ → E) → ℝ}

lemma indep_factors [Nonempty E] (hi : iIndepFun (fun i (x : ℕ → E) => x i) μ)
    (hm : ∀ e, Measurable (H e)) (hl : ∀ e, LocalOn e (H e)) {r : ℕ} {s : Labels}
    (hr : r ∉ s) (t : Labels) :
    IndepFun (U H r (insert r t)) (W H (s \ t)) μ :=
  local_indep hi (sides hr) (cluster_local hl _ _) (weight_local hl _)
    (cluster_meas hm _ _) (weight_meas hm _)

lemma cluster_int [Nonempty E] (hi : iIndepFun (fun i (x : ℕ → E) => x i) μ)
    (hm : ∀ e, Measurable (H e)) (hl : ∀ e, LocalOn e (H e))
    (hw : ∀ s, Integrable (W H s) μ) (r : ℕ) (s : Labels) (hr : r ∉ s) :
    Integrable (U H r (insert r s)) μ := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let f (t : Labels) (x : ℕ → E) := U H r (insert r t) x * W H (s \ t) x
    have hsum : Integrable (fun x => ∑ t ∈ s.powerset.erase s, f t x) μ := by
      apply integrable_finset_sum
      intro t ht
      obtain ⟨hnt, ht⟩ := mem_erase.mp ht
      have hts := mem_powerset.mp ht
      exact (indep_factors hi hm hl hr t).integrable_mul
        (ih t (Finset.ssubset_iff_subset_ne.mpr ⟨hts, hnt⟩) (fun h => hr (hts h))) (hw _)
    have he : U H r (insert r s) =
        W H (insert r s) - fun x => ∑ t ∈ s.powerset.erase s, f t x := by
      funext x
      rw [Pi.sub_apply, rooted H hr, eq_sub_iff_add_eq]
      have ht := add_sum_erase s.powerset (fun t => f t x) (mem_powerset.mpr (Subset.refl s))
      have hs : f s x = U H r (insert r s) x := by
        simp only [f, show s \ s = ∅ from sdiff_self, weight_empty, mul_one]
      rw [← hs]
      exact ht
    rw [he]
    exact (hw _).sub hsum

theorem integrate_root [Nonempty E] (hi : iIndepFun (fun i (x : ℕ → E) => x i) μ)
    (hm : ∀ e, Measurable (H e)) (hl : ∀ e, LocalOn e (H e))
    (hw : ∀ s, Integrable (W H s) μ) (r : ℕ) (s : Labels) (hr : r ∉ s) :
    Z μ H (insert r s) = ∑ t ∈ s.powerset, C μ H r (insert r t) * Z μ H (s \ t) := by
  let f (t : Labels) (x : ℕ → E) := U H r (insert r t) x * W H (s \ t) x
  have h : ∀ t ∈ s.powerset, Integrable (f t) μ := by
    intro t ht
    exact (indep_factors hi hm hl hr t).integrable_mul
      (cluster_int hi hm hl hw r t fun h => hr (mem_powerset.mp ht h)) (hw _)
  calc
    _ = ∫ x, ∑ t ∈ s.powerset, f t x ∂μ :=
      integral_congr_ae (Eventually.of_forall (rooted H hr))
    _ = ∑ t ∈ s.powerset, ∫ x, f t x ∂μ := integral_finset_sum _ h
    _ = _ := by
      refine sum_congr rfl fun t _ => ?_
      exact (indep_factors hi hm hl hr t).integral_fun_mul_eq_mul_integral
        (cluster_meas hm _ _).aestronglyMeasurable (weight_meas hm _).aestronglyMeasurable

lemma Z_empty [IsProbabilityMeasure μ] (H : Labels → (ℕ → E) → ℝ) : Z μ H ∅ = 1 := by
  simp [Z, weight_empty]

def Stable (H : Labels → (ℕ → E) → ℝ) (B : ℝ) : Prop :=
  ∀ (s : Labels) (x : ℕ → E), -B * s.card ≤ ∑ e ∈ bonds s, H e x

omit [MeasurableSpace E] in
lemma stable_bound {B : ℝ} (hs : Stable H B) (s : Labels) (x : ℕ → E) :
    ‖W H s x‖ ≤ Real.exp B ^ s.card := by
  rw [W, weight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul,
    Real.exp_le_exp]
  linarith only [hs s x]

lemma stable_int [IsProbabilityMeasure μ] {B : ℝ} (hm : ∀ e, Measurable (H e))
    (hs : Stable H B) (s : Labels) : Integrable (W H s) μ :=
  (integrable_const (Real.exp B ^ s.card)).mono' (weight_meas hm s).aestronglyMeasurable
    (Eventually.of_forall (stable_bound hs s))

lemma stable_Z [IsProbabilityMeasure μ] {B : ℝ} (hs : Stable H B) (s : Labels) :
    |Z μ H s| ≤ Real.exp B ^ s.card := by
  simpa only [Z, Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall (stable_bound hs s)))

end Config

section Symmetry

variable {E : Type*}

lemma relabel_sets (s t : Labels) (hc : s.card = t.card) :
    ∃ σ : Equiv.Perm ℕ, s.map σ.toEmbedding = t := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    exact ⟨Equiv.refl _, (map_empty _).trans (card_eq_zero.mp hc.symm).symm⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hc
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < t.card by omega)
    obtain ⟨σ, hσ⟩ := ih (t.erase j) (by rw [card_erase_of_mem hj]; omega)
    have h1 : σ i ∉ t.erase j := by
      rw [← hσ]
      exact fun h => hi ((mem_map.mp h).elim fun k hk => σ.injective hk.2 ▸ hk.1)
    let τ := Equiv.swap (σ i) j
    refine ⟨σ.trans τ, ?_⟩
    have h2 : (t.erase j).map τ.toEmbedding = t.erase j := by
      refine eq_of_subset_of_card_le ?_ (by rw [card_map])
      intro k hk
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hk
      have he : τ a = a := Equiv.swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem ha h1) (mem_erase.mp ha).1
      exact he.symm ▸ ha
    change (insert i s).map (σ.toEmbedding.trans τ.toEmbedding) = t
    rw [← Finset.map_map, map_insert, map_insert, hσ, h2]
    simpa only [Equiv.coe_toEmbedding, τ, Equiv.swap_apply_left] using insert_erase hj

lemma weight_relabel (H : Labels → (ℕ → E) → ℝ)
    (hH : ∀ (σ : Equiv.Perm ℕ) e x, H (e.map σ.toEmbedding) x = H e (x ∘ σ))
    (σ : Equiv.Perm ℕ) (s : Labels) (x : ℕ → E) :
    weight (fun e => H e (x ∘ σ)) s = weight (fun e => H e x) (s.map σ.toEmbedding) := by
  unfold weight
  congr 2
  have hi : Function.Bijective (Finset.map σ.toEmbedding) := by
    refine ⟨map_injective _, fun e => ⟨e.map σ.symm.toEmbedding, ?_⟩⟩
    have he : σ.symm.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl ℕ := by
      ext i
      simp
    rw [Finset.map_map, he, map_refl]
  exact sum_bijective _ hi
    (fun e => by simp only [bonds, mem_erase, mem_powerset, ne_eq, map_eq_empty, map_subset_map])
    (fun e _ => (hH σ e x).symm)

variable [MeasurableSpace E]

theorem config_symm (μ : Measure (ℕ → E)) (H : Labels → (ℕ → E) → ℝ)
    (hs : ∀ σ : Equiv.Perm ℕ, MeasurePreserving (fun x : ℕ → E => x ∘ σ) μ μ)
    (hH : ∀ (σ : Equiv.Perm ℕ) e x, H (e.map σ.toEmbedding) x = H e (x ∘ σ))
    (hm : ∀ e, Measurable (H e)) (s t : Labels) (hc : s.card = t.card) :
    (∫ x, weight (fun e => H e x) s ∂μ) = ∫ x, weight (fun e => H e x) t ∂μ := by
  obtain ⟨σ, rfl⟩ := relabel_sets s t hc
  have hme : Measurable (fun x => weight (fun e => H e x) s) := by
    unfold weight
    fun_prop
  have h := integral_map (μ := μ) (hs σ).measurable.aemeasurable hme.aestronglyMeasurable
  rw [(hs σ).map_eq] at h
  exact h.trans (integral_congr_ae (Filter.Eventually.of_forall (weight_relabel H hH σ s)))

lemma product_symm (ν : Measure E) [IsProbabilityMeasure ν] (σ : Equiv.Perm ℕ) :
    MeasurePreserving (fun x : ℕ → E => x ∘ σ)
      (Measure.infinitePi fun _ : ℕ => ν) (Measure.infinitePi fun _ : ℕ => ν) := by
  have he : (fun x : ℕ → E => x ∘ σ) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ => E) σ.symm) := by
    funext x i
    obtain ⟨j, rfl⟩ := σ.symm.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply, Function.comp_apply, Equiv.apply_symm_apply]
  rw [he]
  exact ⟨MeasurableEquiv.measurable _, Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => ν) σ.symm⟩

lemma product_indep (ν : Measure E) [IsProbabilityMeasure ν] :
    iIndepFun (fun i (x : ℕ → E) => x i) (Measure.infinitePi fun _ : ℕ => ν) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => @id E) (fun _ => measurable_id)

end Symmetry

def coeff (Z : Labels → ℝ) (n : ℕ) := Z (range n) / n.factorial

def connected (C : ℕ → Labels → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => C n (range (n + 1)) / (n + 1).factorial

lemma rooted_count (Z : Labels → ℝ) (C : ℕ → Labels → ℝ)
    (hsym : ∀ s t : Labels, s.card = t.card → Z s = Z t)
    (r : ℕ) (s : Labels) (k : ℕ)
    (hsmall : ∀ t ⊆ s, t.card = k → C r (insert r t) = C k (range (k + 1))) :
    ∑ t ∈ powersetCard k s, C r (insert r t) * Z (s \ t) =
      (s.card.choose k : ℝ) * (C k (range (k + 1)) * Z (range (s.card - k))) := by
  calc
    _ = ∑ _t ∈ powersetCard k s, C k (range (k + 1)) * Z (range (s.card - k)) := by
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨hts, htk⟩ := mem_powersetCard.mp ht
      rw [hsmall t hts htk, hsym (s \ t) (range (s.card - k))
        (by rw [card_sdiff_of_subset hts, htk, card_range])]
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]

lemma rooted_symmetric (Z : Labels → ℝ) (C : ℕ → Labels → ℝ)
    (h0 : Z ∅ = 1) (hsym : ∀ s t : Labels, s.card = t.card → Z s = Z t)
    (hrec : ∀ (r : ℕ) (s : Labels), r ∉ s →
      Z (insert r s) = ∑ t ∈ s.powerset, C r (insert r t) * Z (s \ t))
    (n : ℕ) (r : ℕ) (s : Labels) (hr : r ∉ s) (hs : s.card = n) :
    C r (insert r s) = C n (range (n + 1)) := by
  induction n using Nat.strong_induction_on generalizing r s with
  | h n ih =>
    have aux (i : ℕ) (u : Labels) (hi : i ∉ u) (hu : u.card = n) :
        Z (range (n + 1)) =
          (∑ k ∈ range n, (n.choose k : ℝ) * (C k (range (k + 1)) * Z (range (n - k)))) +
            C i (insert i u) := by
      rw [hsym (range (n + 1)) (insert i u) (by rw [card_range, card_insert_of_notMem hi, hu]),
        hrec i u hi, sum_powerset, sum_range_succ, powersetCard_self, sum_singleton,
        show u \ u = ∅ from sdiff_self, h0, mul_one, hu]
      refine congrArg (· + C i (insert i u)) (sum_congr rfl fun k hk => ?_)
      have h := rooted_count Z C hsym i u k
        (fun t ht htk => ih k (mem_range.mp hk) i t (fun hit => hi (ht hit)) htk)
      rw [hu] at h
      exact h
    have b := aux n (range n) notMem_range_self (card_range n)
    rw [← range_add_one] at b
    exact add_left_cancel ((aux r s hr hs).symm.trans b)

lemma factorial_simplify (n : ℕ) (x : ℝ) :
    (n + 1 : ℝ) * (x / (n + 1).factorial) = x / n.factorial := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_div_assoc,
    mul_div_mul_left _ _ (by positivity)]

lemma coeff_recurrence (Z : Labels → ℝ) (C : ℕ → Labels → ℝ)
    (h0 : Z ∅ = 1) (hsym : ∀ s t : Labels, s.card = t.card → Z s = Z t)
    (hrec : ∀ (r : ℕ) (s : Labels), r ∉ s →
      Z (insert r s) = ∑ t ∈ s.powerset, C r (insert r t) * Z (s \ t)) (n : ℕ) :
    (n + 1 : ℝ) * coeff Z (n + 1) =
      ∑ k ∈ range (n + 1), (k + 1 : ℝ) * connected C (k + 1) * coeff Z (n - k) := by
  have hmain : Z (range (n + 1)) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (C k (range (k + 1)) * Z (range (n - k))) := by
    conv_lhs => rw [range_add_one, hrec n (range n) notMem_range_self, sum_powerset, card_range]
    refine sum_congr rfl fun k _ => ?_
    have h := rooted_count Z C hsym n (range n) k (fun t ht htk =>
      rooted_symmetric Z C h0 hsym hrec k n t (fun h => notMem_range_self (ht h)) htk)
    rw [card_range] at h
    exact h
  rw [coeff, factorial_simplify, hmain, sum_div]
  refine sum_congr rfl fun k hk => ?_
  rw [connected, factorial_simplify, coeff]
  have e : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  field_simp
  rw [← e]
  ring

lemma coeff_bound (Z : Labels → ℝ) (K : ℝ) (hb : ∀ s : Labels, |Z s| ≤ K ^ s.card) (n : ℕ) :
    |(n + 1 : ℝ) * coeff Z (n + 1)| ≤ K ^ (n + 1) := by
  rw [coeff, factorial_simplify, abs_div, Nat.abs_cast]
  have h : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  refine (div_le_self (abs_nonneg _) h).trans ?_
  simpa only [card_range] using hb (range (n + 1))

private def dTerm (a : ℕ → ℝ) (n : ℕ) : ℝ := (↑n + 1) * a (n+1)

private def valSer (a : ℕ → ℝ) (z : ℝ) : ℝ := ∑' n, a n * z^n

private theorem dTerm_bound (a b : ℕ → ℝ) (K : ℝ) (hK : 0 < K) (ha : a 0 = 1)
    (bd : ∀ n, |dTerm a n| ≤ K ^ (n+1))
    (recEq : ∀ n, dTerm a n = ∑ k ∈ range (n+1), dTerm b k * a (n-k)) :
    ∀ n, |dTerm b n| ≤ 2^n * K^(n+1) := by
  have ba : ∀ n, |a n| ≤ K^n := by
    intro n
    cases n with
    | zero => simp [ha]
    | succ n =>
      refine le_trans ?_ (bd n)
      rw [dTerm, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (↑n + 1 : ℝ))]
      exact le_mul_of_one_le_left (abs_nonneg _) (by simp)
  have geom : ∀ n, 1 + ∑ k ∈ range n, (2 : ℝ)^k = 2^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      linarith only [ih]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hr := recEq n
    rw [sum_range_succ, Nat.sub_self, ha, mul_one] at hr
    have eq : dTerm b n = dTerm a n - ∑ k ∈ range n, dTerm b k * a (n-k) := by
      linarith only [hr]
    rw [eq]
    refine (abs_sub _ _).trans ?_
    calc
      _ ≤ K^(n+1) + ∑ k ∈ range n, 2^k * K^(n+1) := by
        refine add_le_add (bd n) ((abs_sum_le_sum_abs _ _).trans ?_)
        refine sum_le_sum fun k hk => ?_
        have hk' := mem_range.mp hk
        rw [abs_mul]
        refine (mul_le_mul (ih k hk') (ba _) (abs_nonneg _) (by positivity)).trans ?_
        rw [mul_assoc, ← pow_add, show k + 1 + (n - k) = n + 1 by omega]
      _ = 2^n * K^(n+1) := by
        rw [← sum_mul, ← one_add_mul, geom]

private def monDeriv (c : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, y => dTerm c n * y^n

private theorem series_deriv (c : ℕ → ℝ) (K : ℝ) (hK : 0 < K)
    (bd : ∀ n, |dTerm c n| ≤ 2^n * K^(n+1)) {z : ℝ}
    (hz : z ∈ Set.Ioo (-(1/(4*K))) (1/(4*K))) :
    Summable (fun n => c n * z^n) ∧ Summable (fun n => dTerm c n * z^n) ∧
      HasDerivAt (valSer c) (valSer (dTerm c) z) z := by
  let δ := 1 / (4*K)
  let s := Set.Ioo (-δ) δ
  have hd : 0 < δ := by unfold δ; positivity
  have h0 : (0 : ℝ) ∈ s := ⟨neg_lt_zero.mpr hd, hd⟩
  let g := fun (n : ℕ) (y : ℝ) => c n * y^n
  let u := fun n : ℕ => 2*K*(1/2:ℝ)^n
  have hu : Summable u :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_left (2*K)
  have hg : ∀ n y, y ∈ s → HasDerivAt (g n) (monDeriv c n y) y := by
    intro n y _
    cases n with
    | zero => simpa [g, monDeriv] using hasDerivAt_const y (c 0)
    | succ n =>
      convert (hasDerivAt_pow (n+1) y).const_mul (c (n+1)) using 1
      simp [monDeriv, dTerm]
      ring
  have hgu : ∀ n y, y ∈ s → ‖monDeriv c n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [monDeriv, u, hK.le]
    | succ n =>
      have hy' : |y| < δ := abs_lt.mpr hy
      rw [monDeriv, Real.norm_eq_abs, abs_mul, abs_pow]
      calc
        _ ≤ 2^n * K^(n+1) * δ^n :=
          mul_le_mul (bd n) (pow_le_pow_left₀ (abs_nonneg _) hy'.le n)
            (by positivity) (by positivity)
        _ = K * (2*K*δ)^n := by rw [pow_succ, mul_pow, mul_pow]; ring
        _ = u (n+1) := by
          have he : 2*K*δ = 1/2 := by unfold δ; field_simp; ring
          unfold u
          rw [he, pow_succ]
          ring
  have hsum0 : Summable (fun n => g n 0) := by
    rw [← summable_nat_add_iff 1]
    simp [g, summable_zero]
  have hsum := summable_of_summable_hasDerivAt_of_isPreconnected hu isOpen_Ioo
    isPreconnected_Ioo hg hgu h0 hsum0 hz
  have hder := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    isPreconnected_Ioo hg hgu h0 hsum0 hz
  have hsum' : Summable (fun n => monDeriv c n z) :=
    Summable.of_norm_bounded hu (fun n => hgu n z hz)
  refine ⟨hsum, (summable_nat_add_iff 1).mpr hsum', ?_⟩
  rw [hsum'.tsum_eq_zero_add] at hder
  simpa [monDeriv, g, valSer] using hder

private theorem valSer_zero (c : ℕ → ℝ) : valSer c 0 = c 0 := by
  have h : Summable (fun n => c n * (0:ℝ)^n) := by
    rw [← summable_nat_add_iff 1]
    simp [summable_zero]
  rw [valSer, h.tsum_eq_zero_add]
  simp

theorem analytic (a b : ℕ → ℝ) (K : ℝ) (hK : 0 < K) (ha : a 0 = 1) (hb : b 0 = 0)
    (bd : ∀ n : ℕ, |(↑n + 1 : ℝ) * a (n+1)| ≤ K ^ (n+1))
    (recEq : ∀ n : ℕ, (↑n + 1 : ℝ) * a (n+1) =
      ∑ k ∈ range (n+1), (↑k + 1 : ℝ) * b (k+1) * a (n-k)) :
    ∀ z : ℝ, |z| < 1 / (4*K) →
      Summable (fun n => a n * z^n) ∧ Summable (fun n => b n * z^n) ∧
      (∑' n, a n * z^n) = Real.exp (∑' n, b n * z^n) := by
  let δ := 1 / (4*K)
  let s := Set.Ioo (-δ) δ
  have hd : 0 < δ := by unfold δ; positivity
  have h0 : (0 : ℝ) ∈ s := ⟨neg_lt_zero.mpr hd, hd⟩
  have ba : ∀ n, |dTerm a n| ≤ 2^n * K^(n+1) := fun n =>
    (bd n).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  have bb := dTerm_bound a b K hK ha bd recEq
  let f := fun x => valSer a x * Real.exp (-valSer b x)
  have df : ∀ x ∈ s, HasDerivAt f 0 x := by
    intro x hx
    obtain ⟨sa, _, da⟩ := series_deriv a K hK ba hx
    obtain ⟨_, sb, db⟩ := series_deriv b K hK bb hx
    have eq : valSer (dTerm a) x = valSer (dTerm b) x * valSer a x := by
      unfold valSer
      rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm sb.norm sa.norm]
      apply tsum_congr
      intro n
      rw [show dTerm a n = ∑ k ∈ range (n+1), dTerm b k * a (n-k) from recEq n, sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have le : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [show x^n = x^k * x^(n-k) by rw [← pow_add, Nat.add_sub_of_le le]]
      ring
    convert da.mul db.neg.exp using 1
    rw [eq]
    ring
  intro z hz
  have hm : z ∈ s := abs_lt.mp hz
  refine ⟨(series_deriv a K hK ba hm).1, (series_deriv b K hK bb hm).1, ?_⟩
  have de : s.EqOn (deriv f) 0 := fun {x} hx => (df x hx).deriv
  have e := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (df x hx).differentiableAt.differentiableWithinAt) de hm h0
  unfold f at e
  rw [valSer_zero, valSer_zero, ha, hb, neg_zero, Real.exp_zero, one_mul,
    Real.exp_neg, ← div_eq_mul_inv] at e
  exact (div_eq_one_iff_eq (Real.exp_pos _).ne').mp e

section Gas

variable {E : Type*} [MeasurableSpace E]

def SymmetricEnergy (H : Labels → (ℕ → E) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm ℕ) e x, H (e.map σ.toEmbedding) x = H e (x ∘ σ)

abbrev productLaw (ν : Measure E) :=
  Measure.infinitePi fun _ : ℕ => ν

def canonical (ν : Measure E) (H : Labels → (ℕ → E) → ℝ) :=
  coeff (Z (productLaw ν) H)

def ursell (ν : Measure E) (H : Labels → (ℕ → E) → ℝ) :=
  connected (C (productLaw ν) H)

lemma canonical_empty (ν : Measure E) [IsProbabilityMeasure ν] (H : Labels → (ℕ → E) → ℝ) :
    canonical ν H 0 = 1 := by
  simp [canonical, coeff, Z_empty]

lemma coefficient_rule [Nonempty E] (ν : Measure E) [IsProbabilityMeasure ν]
    (H : Labels → (ℕ → E) → ℝ) (hm : ∀ e, Measurable (H e))
    (hl : ∀ e, LocalOn e (H e)) (hs : SymmetricEnergy H)
    (hw : ∀ s, Integrable (W H s) (productLaw ν)) (n : ℕ) :
    (n + 1 : ℝ) * canonical ν H (n+1) =
      ∑ k ∈ range (n+1), (k + 1 : ℝ) * ursell ν H (k+1) * canonical ν H (n-k) :=
  coeff_recurrence _ _ (Z_empty H) (config_symm _ H (product_symm ν) hs hm)
    (integrate_root (product_indep ν) hm hl hw) n

def grand (ν : Measure E) (H : Labels → (ℕ → E) → ℝ) (z : ℝ) :=
  ∑' n, canonical ν H n * z^n

def connectedSum (ν : Measure E) (H : Labels → (ℕ → E) → ℝ) (z : ℝ) :=
  ∑' n, ursell ν H n * z^n

/-- [Nonempty E] (ν : Measure E) [IsProbabilityMeasure ν] (H : Labels → (ℕ → E) → ℝ) (hm : ∀ e, Measurable (H e)) (hl : ∀ e, LocalOn e (H e)) (hs : SymmetricEnergy H) (B : ℝ) (hb : Stable H B) (z : ℝ) (hz : |z| < 1 / (4 * Real.exp B)) : Summable (fun n => canonical ν H n * z^n) ∧ Summable (fun n => ursell ν H n * z^n) ∧ grand ν H z = Real.exp (connectedSum ν H z) ∧ 0 < grand ν H z ∧ Real.log (grand ν H z) = connectedSum ν H z -/
theorem mayer [Nonempty E] (ν : Measure E) [IsProbabilityMeasure ν]
    (H : Labels → (ℕ → E) → ℝ) (hm : ∀ e, Measurable (H e))
    (hl : ∀ e, LocalOn e (H e)) (hs : SymmetricEnergy H) (B : ℝ) (hb : Stable H B)
    (z : ℝ) (hz : |z| < 1 / (4 * Real.exp B)) :
    Summable (fun n => canonical ν H n * z^n) ∧ Summable (fun n => ursell ν H n * z^n) ∧
      grand ν H z = Real.exp (connectedSum ν H z) ∧ 0 < grand ν H z ∧
      Real.log (grand ν H z) = connectedSum ν H z := by
  obtain ⟨ha, hc, he⟩ := analytic (canonical ν H) (ursell ν H) _ (Real.exp_pos B)
    (canonical_empty ν H) rfl (coeff_bound _ _ (stable_Z hb))
    (coefficient_rule ν H hm hl hs (stable_int hm hb)) z hz
  change grand ν H z = Real.exp (connectedSum ν H z) at he
  exact ⟨ha, hc, he, he.symm ▸ Real.exp_pos _, he.symm ▸ Real.log_exp _⟩

end Gas

lemma exp_coefficient (b : ℕ → ℝ) (hb : b 0 = 0) (n N : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (PowerSeries.subst (PowerSeries.mk b) (PowerSeries.exp ℝ)) =
      ∑ j ∈ range (N + 1), PowerSeries.coeff n ((PowerSeries.mk b) ^ j) / j.factorial := by
  have hz : PowerSeries.constantCoeff (PowerSeries.mk b) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hb]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hz
  rw [PowerSeries.coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := range (N + 1)) ?_]
  · refine sum_congr rfl fun j _ => ?_
    rw [PowerSeries.coeff_exp, smul_eq_mul, map_div₀, map_one, map_natCast, one_div,
      mul_comm, div_eq_mul_inv]
  · intro j hj
    apply mem_range.mpr
    by_contra! h
    have hd := pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hz) j
    have hv := PowerSeries.X_pow_dvd_iff.mp hd n (lt_of_le_of_lt hn h)
    exact hj (by simp only [hv, smul_zero])

lemma derivative_power_term (b : ℕ → ℝ) (n j : ℕ) :
    (n + 1 : ℝ) * (PowerSeries.coeff (n + 1) (PowerSeries.mk b ^ (j + 1)) /
        (j + 1).factorial) =
      ∑ i ∈ range (n + 1), (i + 1 : ℝ) * b (i + 1) *
        (PowerSeries.coeff (n - i) (PowerSeries.mk b ^ j) / j.factorial) := by
  have h := congrArg (PowerSeries.coeff n)
    ((PowerSeries.derivative ℝ).leibniz_pow (PowerSeries.mk b) (j + 1))
  rw [PowerSeries.coeff_derivative, Nat.add_sub_cancel, map_nsmul, smul_eq_mul,
    mul_comm _ (PowerSeries.derivative ℝ _), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  rw [← mul_div_assoc, mul_comm (n + 1 : ℝ), h, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_div_mul_left _ _ (by positivity), sum_div]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
  ring

theorem formal_exp (a b : ℕ → ℝ) (ha : a 0 = 1) (hb : b 0 = 0)
    (recEq : ∀ n : ℕ, (n + 1 : ℝ) * a (n + 1) =
      ∑ k ∈ range (n + 1), (k + 1 : ℝ) * b (k + 1) * a (n - k)) :
    PowerSeries.mk a = PowerSeries.subst (PowerSeries.mk b) (PowerSeries.exp ℝ) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [ha, exp_coefficient b hb 0 0 le_rfl]
      simp
    | succ m =>
      apply mul_left_cancel₀ (show (m + 1 : ℝ) ≠ 0 by positivity)
      rw [recEq]
      conv_rhs =>
        rw [exp_coefficient b hb (m + 1) (m + 1) le_rfl, sum_range_succ', pow_zero,
          PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero _), zero_div, add_zero, mul_sum]
      simp_rw [derivative_power_term]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [ih (m - i) (Nat.lt_succ_of_le (Nat.sub_le m i)),
        exp_coefficient b hb (m - i) m (Nat.sub_le m i), mul_sum]

section Volume

open scoped NNReal ENNReal

variable {E : Type*} [MeasurableSpace E]

/-- [Nonempty E] (ν : Measure E) [IsProbabilityMeasure ν] (H : Labels → (ℕ → E) → ℝ) (hm : ∀ e, Measurable (H e)) (hl : ∀ e, LocalOn e (H e)) (hs : SymmetricEnergy H) (hw : ∀ s, Integrable (W H s) (productLaw ν)) : PowerSeries.mk (canonical ν H) = PowerSeries.subst (PowerSeries.mk (ursell ν H)) (PowerSeries.exp ℝ) -/
theorem formal_mayer [Nonempty E] (ν : Measure E) [IsProbabilityMeasure ν] (H : Labels → (ℕ → E) → ℝ)
    (hm : ∀ e, Measurable (H e)) (hl : ∀ e, LocalOn e (H e)) (hs : SymmetricEnergy H)
    (hw : ∀ s, Integrable (W H s) (productLaw ν)) :
    PowerSeries.mk (canonical ν H) =
      PowerSeries.subst (PowerSeries.mk (ursell ν H)) (PowerSeries.exp ℝ) :=
  formal_exp _ _ (canonical_empty ν H) rfl (coefficient_rule ν H hm hl hs hw)

lemma volumes (ν : Measure E) [IsProbabilityMeasure ν] (V : ℝ≥0) (s : Labels) :
    (Measure.pi fun _ : ↥s => V • ν) = V ^ s.card • (Measure.pi fun _ : ↥s => ν) := by
  refine Measure.pi_eq fun t _ => ?_
  simp only [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul,
    prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, ENNReal.coe_pow]

def box [Nonempty E] (ν : Measure E) (V : ℝ≥0) (s : Labels)
    (f : (ℕ → E) → ℝ) :=
  ∫ x, f (pad s x) ∂Measure.pi (fun _ : ↥s => V • ν)

lemma box_eq [Nonempty E] (ν : Measure E) [IsProbabilityMeasure ν] (V : ℝ≥0) (s : Labels)
    (f : (ℕ → E) → ℝ) (hm : Measurable f) (hl : LocalOn s f) :
    box ν V s f = (V : ℝ) ^ s.card * ∫ x, f x ∂productLaw ν := by
  have he := integral_restrict_infinitePi (fun _ : ℕ => ν) (s := s)
    (f := fun x => f (pad s x)) (hm.comp (pad_meas s)).aestronglyMeasurable
  have he' : (fun x : ℕ → E => f (pad s (s.restrict x))) = f := by
    funext x
    exact hl _ _ (by intro i hi; simp [pad, hi, Finset.restrict])
  rw [he'] at he
  rw [box, volumes, integral_smul_nnreal_measure, ← he, NNReal.smul_def, NNReal.coe_pow,
    smul_eq_mul]

def partTerm [Nonempty E] (ν : Measure E) (V : ℝ≥0)
    (H : Labels → (ℕ → E) → ℝ) (n : ℕ) :=
  box ν V (range n) (W H (range n)) / n.factorial

def clusterTerm [Nonempty E] (ν : Measure E) (V : ℝ≥0)
    (H : Labels → (ℕ → E) → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => box ν V (range (n+1)) (U H n (range (n+1))) / (n+1).factorial

lemma volume_terms [Nonempty E] (ν : Measure E) [IsProbabilityMeasure ν] (V : ℝ≥0)
    (H : Labels → (ℕ → E) → ℝ) (hm : ∀ e, Measurable (H e)) (hl : ∀ e, LocalOn e (H e))
    (z : ℝ) :
    (fun n => partTerm ν V H n * z^n) = (fun n => canonical ν H n * (V * z)^n) ∧
    (fun n => clusterTerm ν V H n * z^n) = (fun n => ursell ν H n * (V * z)^n) := by
  constructor
  · funext n
    rw [partTerm, box_eq ν V _ _ (weight_meas hm _) (weight_local hl _), card_range,
      canonical, coeff, Z, mul_pow]
    ring
  · funext n
    cases n with
    | zero => simp [clusterTerm, ursell, connected]
    | succ n =>
      rw [clusterTerm, box_eq ν V _ _ (cluster_meas hm _ _) (cluster_local hl _ _),
        card_range, ursell, connected, C, mul_pow]
      ring

/-- [Nonempty E] (ν : Measure E) [IsProbabilityMeasure ν] (V : ℝ≥0) (H : Labels → (ℕ → E) → ℝ) (hm : ∀ e, Measurable (H e)) (hl : ∀ e, LocalOn e (H e)) (hs : SymmetricEnergy H) (B : ℝ) (hb : Stable H B) (z : ℝ) (hz : |(V : ℝ) * z| < 1 / (4 * Real.exp B)) : Summable (fun n => partTerm ν V H n * z^n) ∧ Summable (fun n => clusterTerm ν V H n * z^n) ∧ (∑' n, partTerm ν V H n * z^n) = Real.exp (∑' n, clusterTerm ν V H n * z^n) ∧ Real.log (∑' n, partTerm ν V H n * z^n) = ∑' n, clusterTerm ν V H n * z^n -/
theorem finite_volume [Nonempty E] (ν : Measure E) [IsProbabilityMeasure ν] (V : ℝ≥0)
    (H : Labels → (ℕ → E) → ℝ) (hm : ∀ e, Measurable (H e))
    (hl : ∀ e, LocalOn e (H e)) (hs : SymmetricEnergy H) (B : ℝ) (hb : Stable H B)
    (z : ℝ) (hz : |(V : ℝ) * z| < 1 / (4 * Real.exp B)) :
    Summable (fun n => partTerm ν V H n * z^n) ∧ Summable (fun n => clusterTerm ν V H n * z^n) ∧
    (∑' n, partTerm ν V H n * z^n) = Real.exp (∑' n, clusterTerm ν V H n * z^n) ∧
    Real.log (∑' n, partTerm ν V H n * z^n) = ∑' n, clusterTerm ν V H n * z^n := by
  obtain ⟨hp, hc⟩ := volume_terms ν V H hm hl z
  rw [hp, hc]
  obtain ⟨a, b, c, _, d⟩ := mayer ν H hm hl hs B hb _ hz
  exact ⟨a, b, c, d⟩

end Volume

section Pair

open scoped NNReal

variable {E : Type*} [MeasurableSpace E]

def pairH (P : Labels → (ℕ → E) → ℝ) (e : Labels) (x : ℕ → E) :=
  pairEnergy (fun u => P u x) e

omit [MeasurableSpace E] in
lemma pair_local {P : Labels → (ℕ → E) → ℝ} (hl : ∀ e : Labels, e.card = 2 → LocalOn e (P e))
    (e : Labels) : LocalOn e (pairH P e) := by
  intro x y h
  unfold pairH pairEnergy
  split
  · exact hl e ‹_› x y h
  · rfl

lemma pair_meas {P : Labels → (ℕ → E) → ℝ} (hm : ∀ e : Labels, e.card = 2 → Measurable (P e))
    (e : Labels) : Measurable (pairH P e) := by
  by_cases he : e.card = 2
  · have h : pairH P e = P e := by
      funext x
      exact if_pos he
    rw [h]
    exact hm e he
  · have h : pairH P e = fun _ => 0 := by
      funext x
      exact if_neg he
    rw [h]
    exact measurable_const

omit [MeasurableSpace E] in
lemma pair_symm {P : Labels → (ℕ → E) → ℝ}
    (hs : ∀ (σ : Equiv.Perm ℕ) (e : Labels), e.card = 2 →
      ∀ x, P (e.map σ.toEmbedding) x = P e (x ∘ σ)) : SymmetricEnergy (pairH P) := by
  intro σ e x
  simp only [pairH, pairEnergy, card_map]
  split
  · exact hs σ e ‹_› x
  · rfl

def pairCoeff [Nonempty E] (ν : Measure E) (V : ℝ≥0)
    (P : Labels → (ℕ → E) → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => box ν V (range (n+1)) (fun x =>
      ∑ g ∈ pairs (linked n (range (n+1))), ∏ e ∈ g, (Real.exp (-P e x) - 1)) /
      (n+1).factorial

lemma pairCoeff_eq [Nonempty E] (ν : Measure E) (V : ℝ≥0) (P : Labels → (ℕ → E) → ℝ) :
    clusterTerm ν V (pairH P) = pairCoeff ν V P := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    have h : U (pairH P) n (range (n+1)) = fun x =>
        ∑ g ∈ pairs (linked n (range (n+1))), ∏ e ∈ g, (Real.exp (-P e x) - 1) := by
      funext x
      exact (pair_formula (fun e => P e x) n (range (n+1))).2
    rw [clusterTerm, h, pairCoeff]

/-- [Nonempty E] (ν : Measure E) [IsProbabilityMeasure ν] (V : ℝ≥0) (P : Labels → (ℕ → E) → ℝ) (hm : ∀ e : Labels, e.card = 2 → Measurable (P e)) (hl : ∀ e : Labels, e.card = 2 → LocalOn e (P e)) (hs : ∀ (σ : Equiv.Perm ℕ) (e : Labels), e.card = 2 → ∀ x, P (e.map σ.toEmbedding) x = P e (x ∘ σ)) (B : ℝ) (hb : Stable (pairH P) B) (z : ℝ) (hz : |(V : ℝ) * z| < 1 / (4 * Real.exp B)) : Summable (fun n => partTerm ν V (pairH P) n * z^n) ∧ Summable (fun n => pairCoeff ν V P n * z^n) ∧ Real.log (∑' n, partTerm ν V (pairH P) n * z^n) = ∑' n, pairCoeff ν V P n * z^n -/
theorem pair_gas [Nonempty E] (ν : Measure E) [IsProbabilityMeasure ν] (V : ℝ≥0)
    (P : Labels → (ℕ → E) → ℝ) (hm : ∀ e : Labels, e.card = 2 → Measurable (P e))
    (hl : ∀ e : Labels, e.card = 2 → LocalOn e (P e))
    (hs : ∀ (σ : Equiv.Perm ℕ) (e : Labels), e.card = 2 →
      ∀ x, P (e.map σ.toEmbedding) x = P e (x ∘ σ))
    (B : ℝ) (hb : Stable (pairH P) B) (z : ℝ) (hz : |(V : ℝ) * z| < 1 / (4 * Real.exp B)) :
    Summable (fun n => partTerm ν V (pairH P) n * z^n) ∧
    Summable (fun n => pairCoeff ν V P n * z^n) ∧
    Real.log (∑' n, partTerm ν V (pairH P) n * z^n) = ∑' n, pairCoeff ν V P n * z^n := by
  have h := finite_volume ν V (pairH P) (pair_meas hm) (pair_local hl) (pair_symm hs) B hb z hz
  rw [pairCoeff_eq] at h
  exact ⟨h.1, h.2.1, h.2.2.2⟩

end Pair

end W35B.Mayer

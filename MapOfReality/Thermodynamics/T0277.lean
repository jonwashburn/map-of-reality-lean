import Mathlib

-- Derive, from postings drawn independently, which way energy passes between two groups of cells and where the division between them settles.

-- Each tick draws an ordered pair uniformly with replacement. Refusals leave the holding unchanged.
-- The division settles in distribution. The comparison of one-tick probabilities includes ties.
noncomputable section
open Finset Filter Topology
namespace W35I.T0277

section Mixing

variable {X D : Type} [Fintype D] (P : X → D → X)

def step (f : X → ℝ) (x : X) : ℝ :=
  (∑ d, f (P x d)) / Fintype.card D

def evolve (f : X → ℝ) (n : ℕ) := (step P)^[n] f

lemma advance (f : X → ℝ) (n : ℕ) :
    evolve P f (n+1) = step P (evolve P f n) :=
  Function.iterate_succ_apply' _ _ _

def play : (n : ℕ) → (Fin n → D) → X → X
  | 0, _, x => x
  | n+1, u, x => play n (fun i => u i.succ) (P x (u 0))

lemma iid (f : X → ℝ) (n : ℕ) (x : X) :
    evolve P f n x = (∑ u : Fin n → D, f (play P n u x)) / (Fintype.card D : ℝ)^n := by
  induction n generalizing x with
  | zero => simp [evolve, play]
  | succ n ih =>
    rw [advance, step]
    have h := (Fin.consEquiv (fun _ : Fin (n+1) => D)).sum_comp
      (fun u => f (play P (n+1) u x))
    rw [← h, Fintype.sum_prod_type]
    simp only [ih, play, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ← sum_div,
      pow_succ]
    ring

variable [Nonempty D]

lemma row_identity (f : X → ℝ) (x : X) :
    ∑ d, (f (P x d) - step P f x)^2 =
      (∑ d, (f (P x d))^2) - Fintype.card D * (step P f x)^2 := by
  have h : (∑ d, f (P x d)) = Fintype.card D * step P f x := by
    rw [step, mul_div_cancel₀ _ (by positivity : (Fintype.card D : ℝ) ≠ 0)]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul]
  rw [h]
  ring

variable [Fintype X]

def mass2 (f : X → ℝ) := ∑ x, f x ^ 2

variable (inv : ∀ g : X → ℝ, ∑ x, step P g x = ∑ x, g x)

include inv in
lemma loss (f : X → ℝ) :
    ∑ x, ∑ d, (f (P x d) - step P f x)^2 =
      Fintype.card D * (mass2 f - mass2 (step P f)) := by
  have h := inv (fun x => f x ^ 2)
  simp only [step, ← sum_div] at h
  have e := (div_eq_iff (by positivity : (Fintype.card D : ℝ) ≠ 0)).mp h
  simp only [row_identity, sum_sub_distrib, ← mul_sum, mass2]
  rw [e]
  ring

include inv in
lemma discrepancy (f : X → ℝ) (x : X) (d : D) :
    Tendsto (fun n => evolve P f n (P x d) - evolve P f (n+1) x) atTop (𝓝 0) := by
  let a (n : ℕ) := mass2 (evolve P f n)
  have mono : Antitone a := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp [a]
    rw [advance]
    have h : 0 ≤ (Fintype.card D : ℝ) *
        (mass2 (evolve P f n) - mass2 (step P (evolve P f n))) := by
      rw [← loss P inv]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))
  have low : BddBelow (Set.range a) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact sum_nonneg fun _ _ => sq_nonneg _
  have lim := tendsto_atTop_ciInf mono low
  have diff : Tendsto (fun n => (Fintype.card D : ℝ) * (a n - a (n+1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, mul_zero] using
      (lim.sub (lim.comp (tendsto_add_atTop_nat 1))).const_mul (Fintype.card D : ℝ)
  have limsq : Tendsto (fun n => (evolve P f n (P x d) - evolve P f (n+1) x)^2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds diff
      (fun _ => sq_nonneg _) ?_
    intro n
    dsimp [a]
    rw [advance, ← loss P inv]
    exact le_trans (single_le_sum (f := fun b => (evolve P f n (P x b) -
      step P (evolve P f n) x)^2) (fun _ _ => sq_nonneg _) (mem_univ d))
      (single_le_sum (f := fun y => ∑ b, (evolve P f n (P y b) -
        step P (evolve P f n) y)^2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ x))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using limsq.sqrt

include inv in
theorem mixing (loop : ∀ x, ∃ d, P x d = x)
    (reach : ∀ (B : X → Prop), (∀ x d, B x → B (P x d)) → ∀ x y, B x → B y)
    (f : X → ℝ) (x : X) :
    Tendsto (fun n => evolve P f n x) atTop (𝓝 ((∑ y, f y) / Fintype.card X)) := by
  haveI : Nonempty X := ⟨x⟩
  have edge (y : X) (d : D) :
      Tendsto (fun n => evolve P f n y - evolve P f n (P y d)) atTop (𝓝 0) := by
    obtain ⟨b, hb⟩ := loop y
    simpa only [hb, sub_sub_sub_cancel_right, sub_zero] using
      (discrepancy P inv f y b).sub (discrepancy P inv f y d)
  have allDiff (y : X) :
      Tendsto (fun n => evolve P f n x - evolve P f n y) atTop (𝓝 0) := by
    refine reach (fun z => Tendsto (fun n => evolve P f n x - evolve P f n z)
      atTop (𝓝 0)) ?_ x y (by simp)
    intro z d h
    simpa only [sub_add_sub_cancel, add_zero] using h.add (edge z d)
  have total (n : ℕ) : ∑ y, evolve P f n y = ∑ y, f y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [advance, inv, ih]
  have s := tendsto_finset_sum univ (fun y _ => allDiff y)
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, total, mul_zero] at s
  have hp : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simpa only [sub_add_cancel, zero_add, mul_div_cancel_left₀ _ hp] using
    (s.add_const (∑ y, f y)).div_const (Fintype.card X : ℝ)

end Mixing

section Draw

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ}

abbrev Shell (ι : Type) [Fintype ι] (M : ℕ) := ↥((univ : Finset ι).powersetCard M)

omit [DecidableEq ι] in
lemma size (s : Shell ι M) : s.val.card = M := (mem_powersetCard.mp s.property).2

def can (s : Shell ι M) (p : ι × ι) := p.1 ∈ s.val ∧ p.2 ∉ s.val

def post (s : Shell ι M) (p : ι × ι) : Shell ι M :=
  if h : p.1 ∈ s.val ∧ p.2 ∉ s.val then
    ⟨insert p.2 (s.val.erase p.1), mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_insert_of_notMem (fun h' => h.2 (mem_of_mem_erase h')),
        card_erase_of_mem h.1, Nat.sub_add_cancel (card_pos.mpr ⟨_, h.1⟩), size]⟩⟩
  else s

lemma hit {s : Shell ι M} {p : ι × ι} (h : can s p) :
    (post s p).val = insert p.2 (s.val.erase p.1) := by
  unfold can at h
  rw [post, dif_pos h]

lemma miss {s : Shell ι M} {p : ι × ι} (h : ¬can s p) : post s p = s := by
  unfold can at h
  rw [post, dif_neg h]

lemma reverse_hit {s : Shell ι M} {p : ι × ι} (h : can s p) : can (post s p) p.swap := by
  have ne : p.1 ≠ p.2 := fun e => h.2 (e ▸ h.1)
  simp [can, hit h, ne]

lemma undo {s : Shell ι M} {p : ι × ι} (h : can s p) : post (post s p) p.swap = s := by
  apply Subtype.ext
  have out : p.2 ∉ s.val.erase p.1 := fun hx => h.2 (mem_of_mem_erase hx)
  rw [hit (reverse_hit h), hit h]
  exact (congrArg (insert p.1) (erase_insert out)).trans (insert_erase h.1)

def reverseDraw (z : Shell ι M × (ι × ι)) :=
  (post z.1 z.2, if z.2.1 ∈ z.1.val ∧ z.2.2 ∉ z.1.val then z.2.swap else z.2)

lemma reverse_twice : Function.Involutive (reverseDraw (ι := ι) (M := M)) := by
  rintro ⟨s,p⟩
  by_cases h : can s p
  · have h' := reverse_hit h
    have e := undo h
    unfold can at h h'
    simp only [reverseDraw, if_pos h, if_pos h', e, Prod.swap_swap]
  · have e := miss h
    unfold can at h
    simp only [reverseDraw, if_neg h, e]

omit [DecidableEq ι] in
lemma find_cell (s t : Shell ι M) (h : s ≠ t) : ∃ i ∈ s.val, i ∉ t.val :=
  not_subset.mp fun sub => h (Subtype.ext (eq_of_subset_of_card_le sub (by rw [size, size])))

lemma accessible (B : Shell ι M → Prop) (hb : ∀ s p, B s → B (post s p))
    (s t : Shell ι M) (hs : B s) : B t := by
  generalize he : (s.val \ t.val).card = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases e : s = t
    · exact e ▸ hs
    obtain ⟨i, hi, hi'⟩ := find_cell s t e
    obtain ⟨j, hj, hj'⟩ := find_cell t s (Ne.symm e)
    have h : can s (i,j) := ⟨hi, hj'⟩
    have lt : ((post s (i,j)).val \ t.val).card < n := by
      rw [← he, hit h]
      apply card_lt_card
      constructor
      · intro k hk
        obtain ⟨hk, ho⟩ := mem_sdiff.mp hk
        rcases mem_insert.mp hk with eq | hk
        · exact (ho (eq.symm ▸ hj)).elim
        · exact mem_sdiff.mpr ⟨mem_of_mem_erase hk, ho⟩
      · intro sub
        have hb' := (mem_sdiff.mp (sub (mem_sdiff.mpr ⟨hi, hi'⟩))).1
        have ne : i ≠ j := fun eq => hj' (eq ▸ hi)
        simp [ne] at hb'
    exact ih _ lt _ (hb s (i,j) hs) rfl

variable [Nonempty ι]

lemma invariant (f : Shell ι M → ℝ) : ∑ x, step post f x = ∑ x, f x := by
  have h := Equiv.sum_comp ((reverse_twice (ι := ι) (M := M)).toPerm _)
    (fun z => f z.1)
  change (∑ z : Shell ι M × (ι × ι), f (post z.1 z.2)) = ∑ z : Shell ι M × (ι × ι), f z.1 at h
  conv_lhs at h => rw [Fintype.sum_prod_type]
  conv_rhs at h => rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  simp only [step, ← sum_div, h]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma settle (f : Shell ι M → ℝ) (s : Shell ι M) :
    Tendsto (fun n => evolve post f n s) atTop
      (𝓝 ((∑ t, f t) / Fintype.card (Shell ι M))) := by
  apply mixing post invariant _ accessible
  intro t
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨(i,i), miss (fun h => h.2 h.1)⟩

end Draw

section Division

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ}

def units (A : Finset ι) (s : Shell ι M) := (s.val ∩ A).card

lemma count_splits (A : Finset ι) (k m : ℕ) (le : k ≤ m) :
    (((univ : Finset ι).powersetCard m).filter (fun s => (s ∩ A).card = k)).card =
      A.card.choose k * (Aᶜ).card.choose (m-k) := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  have decomp (s : Finset ι) : (s ∩ A) ∪ (s \ A) = s := by
    rw [union_comm, sdiff_union_inter]
  have left (b d : Finset ι) (hb : b ⊆ A) (hd : d ⊆ Aᶜ) : (b ∪ d) ∩ A = b := by
    ext i
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨h, hi⟩ => h.elim id fun hi' => (mem_compl.mp (hd hi') hi).elim,
      fun h => ⟨Or.inl h, hb h⟩⟩
  have right (b d : Finset ι) (hb : b ⊆ A) (hd : d ⊆ Aᶜ) : (b ∪ d) \ A = d := by
    apply Finset.ext
    intro i
    constructor
    · intro h
      obtain ⟨h', hi⟩ := mem_sdiff.mp h
      exact (mem_union.mp h').elim (fun hi' => (hi (hb hi')).elim) id
    · intro h
      exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inr h), mem_compl.mp (hd h)⟩
  refine card_bij' (fun s _ => (s ∩ A, s \ A)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hp,hk⟩ := mem_filter.mp hs
    have h := card_sdiff_add_card_inter s A
    rw [hk, (mem_powersetCard.mp hp).2] at h
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hk⟩,
      mem_powersetCard.mpr ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2, by
        change (s \ A).card = m-k
        omega⟩⟩
  · rintro ⟨b,d⟩ hp
    obtain ⟨hb,hk⟩ := mem_powersetCard.mp (mem_product.mp hp).1
    obtain ⟨hd,hl⟩ := mem_powersetCard.mp (mem_product.mp hp).2
    have dis : Disjoint b d :=
      disjoint_left.mpr fun _ hi hj => mem_compl.mp (hd hj) (hb hi)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · change (b ∪ d).card = m
      rw [card_union_of_disjoint dis, hk, hl, Nat.add_sub_of_le le]
    · exact (congrArg Finset.card (left b d hb hd)).trans hk
  · intro s _
    exact decomp s
  · rintro ⟨b,d⟩ hp
    have hb := (mem_powersetCard.mp (mem_product.mp hp).1).1
    have hd := (mem_powersetCard.mp (mem_product.mp hp).2).1
    exact Prod.ext (left b d hb hd) (right b d hb hd)

def splitAt (A : Finset ι) (k : ℕ) (s : Shell ι M) : ℝ := if units A s = k then 1 else 0

def ways (a b m k : ℕ) := a.choose k * b.choose (m-k)

lemma event_sum (A : Finset ι) (k : ℕ) (le : k ≤ M) :
    (∑ s : Shell ι M, splitAt A k s) = (ways A.card (Aᶜ).card M k : ℝ) := by
  have h := sum_coe_sort ((univ : Finset ι).powersetCard M)
    (fun s => if (s ∩ A).card = k then (1:ℝ) else 0)
  unfold splitAt units Shell
  rw [h, sum_boole, count_splits A k M le]
  rfl

variable [Nonempty ι]

theorem split_limit (A : Finset ι) (s : Shell ι M) (k : ℕ) (hk : k ≤ M) :
    Tendsto (fun n => evolve post (splitAt A k) n s) atTop
      (𝓝 ((ways A.card (Aᶜ).card M k : ℝ) / (Fintype.card ι).choose M)) := by
  have e := settle (splitAt A k) s
  rw [event_sum A k hk] at e
  have h : Fintype.card (Shell ι M) = (Fintype.card ι).choose M := by
    unfold Shell
    rw [Fintype.card_coe, card_powersetCard, card_univ]
  rwa [h] at e

end Division

section Direction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ}

omit [DecidableEq ι] in
theorem shell_exists (hm : M ≤ Fintype.card ι) : Nonempty (Shell ι M) := by
  apply Fintype.card_pos_iff.mp
  unfold Shell
  rw [Fintype.card_coe, card_powersetCard, card_univ]
  exact Nat.choose_pos hm

lemma shift (A : Finset ι) {s : Shell ι M} {i j : ι} (h : can s (i,j)) :
    units A (post s (i,j)) + (if i ∈ A then 1 else 0) =
      units A s + (if j ∈ A then 1 else 0) := by
  have count (t : Finset ι) (k : ι) (hk : k ∉ t) :
      ((insert k t) ∩ A).card = (t ∩ A).card + (if k ∈ A then 1 else 0) := by
    rw [← filter_mem_eq_inter, card_filter, sum_insert hk, ← card_filter, filter_mem_eq_inter,
      add_comm]
  have old := count (s.val.erase i) i (notMem_erase _ _)
  rw [insert_erase h.1] at old
  unfold units
  rw [hit h]
  change (insert j (s.val.erase i) ∩ A).card + _ = _
  rw [count _ j (fun he => h.2 (mem_of_mem_erase he)), old]
  omega

lemma moves (A : Finset ι) (s : Shell ι M) (p : ι × ι) :
    (units A s < units A (post s p) ↔ p ∈ (s.val \ A) ×ˢ (A \ s.val)) ∧
    (units A (post s p) < units A s ↔ p ∈ (s.val ∩ A) ×ˢ (Aᶜ \ s.val)) := by
  obtain ⟨i,j⟩ := p
  simp only [mem_product, Finset.mem_sdiff, mem_inter, Finset.mem_compl]
  by_cases h : can s (i,j)
  · have e := shift A h
    change i ∈ s.val ∧ j ∉ s.val at h
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
      simp [hi, hj, h.1, h.2] at e ⊢ <;> omega
  · rw [miss h]
    change ¬(i ∈ s.val ∧ j ∉ s.val) at h
    simp only [lt_self_iff_false, false_iff]
    tauto

lemma others (A : Finset ι) (s : Shell ι M) : (s.val \ A).card = M - units A s := by
  have h := card_sdiff_add_card_inter s.val A
  rw [size] at h
  unfold units
  omega

lemma up_count (A : Finset ι) (s : Shell ι M) :
    (univ.filter fun p => units A s < units A (post s p)).card =
      (M - units A s) * (A.card - units A s) := by
  have h : (univ.filter fun p => units A s < units A (post s p)) =
      (s.val \ A) ×ˢ (A \ s.val) := by
    apply Finset.ext
    intro p
    simp only [mem_filter, mem_univ, true_and, (moves A s p).1]
  rw [h, card_product, others, card_sdiff]
  rfl

lemma down_count (A : Finset ι) (s : Shell ι M) :
    (univ.filter fun p => units A (post s p) < units A s).card =
      units A s * ((Aᶜ).card - (M - units A s)) := by
  have h : (univ.filter fun p => units A (post s p) < units A s) =
      (s.val ∩ A) ×ˢ (Aᶜ \ s.val) := by
    apply Finset.ext
    intro p
    simp only [mem_filter, mem_univ, true_and, (moves A s p).2]
  have g : s.val ∩ Aᶜ = s.val \ A := by
    apply Finset.ext
    intro i
    rw [mem_inter, Finset.mem_sdiff, Finset.mem_compl]
  rw [h, card_product, card_sdiff, g, others]
  rfl

variable [Nonempty ι]

def gain (A : Finset ι) (s : Shell ι M) :=
  step post (fun t => if units A s < units A t then 1 else 0) s

def outflow (A : Finset ι) (s : Shell ι M) :=
  step post (fun t => if units A t < units A s then 1 else 0) s

theorem direction (A : Finset ι) (s : Shell ι M) :
    outflow A s < gain A s ↔
    units A s * ((Aᶜ).card - (M - units A s)) < (M - units A s) * (A.card - units A s) := by
  unfold outflow gain step
  rw [sum_boole, sum_boole, up_count, down_count, div_lt_div_iff_of_pos_right (by positivity)]
  exact_mod_cast Iff.rfl

theorem ratio (A : Finset ι) (s : Shell ι M) (ha : units A s < A.card)
    (hb : M - units A s < (Aᶜ).card) :
    outflow A s < gain A s ↔ (units A s : ℝ) / ↑(A.card - units A s) <
      (↑(M - units A s) : ℝ) / ↑((Aᶜ).card - (M - units A s)) := by
  rw [direction, div_lt_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt ha)
    (by exact_mod_cast Nat.sub_pos_of_lt hb)]
  exact_mod_cast Iff.rfl

theorem equal_chances (A : Finset ι) (s : Shell ι M) :
    outflow A s = gain A s ↔
    units A s * ((Aᶜ).card - (M - units A s)) = (M - units A s) * (A.card - units A s) := by
  unfold outflow gain step
  rw [sum_boole, sum_boole, up_count, down_count, div_left_inj' (by positivity)]
  exact_mod_cast Iff.rfl

theorem split_mixture (A : Finset ι) (ρ : Shell ι M → ℝ) (hρ : ∑ s, ρ s = 1)
    (k : ℕ) (hk : k ≤ M) :
    Tendsto (fun n => ∑ s, ρ s * evolve post (splitAt A k) n s) atTop
      (𝓝 ((ways A.card (Aᶜ).card M k : ℝ) / (Fintype.card ι).choose M)) := by
  have z := tendsto_finset_sum univ (fun s _ => (split_limit A s k hk).const_mul (ρ s))
  simpa only [← sum_mul, hρ, one_mul] using z

omit [Nonempty ι] in
theorem no_trade (s : Shell ι M) (i : ι) (n : ℕ) :
    play post n (fun _ => (i,i)) s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [play, miss (fun h => h.2 h.1)]
    exact ih

end Direction

section Peak

theorem adjacent (a b k l : ℕ) :
    ways a b (k+l+1) (k+1) * ((k+1)*(b-l)) = ways a b (k+l+1) k * ((a-k)*(l+1)) := by
  unfold ways
  rw [show k+l+1-(k+1) = l by omega, show k+l+1-k = l+1 by omega]
  calc
    _ = (a.choose (k+1)*(k+1)) * (b.choose l*(b-l)) := by ring
    _ = (a.choose k*(a-k)) * (b.choose (l+1)*(l+1)) := by
      rw [Nat.choose_succ_right_eq, Nat.choose_succ_right_eq]
    _ = _ := by ring

theorem peak_test {a b k l : ℕ} (ha : k+1 ≤ a) (hb : l+1 ≤ b) :
    (ways a b (k+l+1) k < ways a b (k+l+1) (k+1) ↔ (k+1)*(b-l) < (a-k)*(l+1)) ∧
    (ways a b (k+l+1) k = ways a b (k+l+1) (k+1) ↔ (k+1)*(b-l) = (a-k)*(l+1)) := by
  have p : 0 < (k+1)*(b-l) := Nat.mul_pos (by omega) (by omega)
  have q : 0 < ways a b (k+l+1) k := by
    unfold ways
    rw [show k+l+1-k = l+1 by omega]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos hb)
  constructor
  · rw [← Nat.mul_lt_mul_right p, adjacent, Nat.mul_lt_mul_left q]
  · exact ⟨fun h => Nat.eq_of_mul_eq_mul_left q (by
              conv_lhs => lhs; rw [h]
              exact adjacent a b k l),
      fun h => Nat.eq_of_mul_eq_mul_right p (by
        rw [adjacent]
        exact congrArg _ h)⟩

theorem peak_location {a b m k : ℕ} (hm : k < m) (ha : k+1 ≤ a) (hb : m-k ≤ b) :
    (ways a b m k < ways a b m (k+1) ↔ (k+1)*(a+b+2) < (m+1)*(a+1)) ∧
    (ways a b m k = ways a b m (k+1) ↔ (k+1)*(a+b+2) = (m+1)*(a+1)) := by
  obtain ⟨l, rfl⟩ : ∃ l, m = k+l+1 := ⟨m-k-1, by omega⟩
  have h : l+1 ≤ b := by omega
  obtain ⟨u,v⟩ := peak_test ha h
  rw [u,v]
  have ha' : k ≤ a := by omega
  have hb' : l ≤ b := by omega
  zify [ha', hb']
  constructor <;> constructor <;> intro e <;> linarith

theorem single_peak {a b m k r : ℕ}
    (hkr : k < r) (hm : r < m) (ha : r+1 ≤ a) (hb : m-k ≤ b)
    (fall : ways a b m (k+1) ≤ ways a b m k) :
    ways a b m (r+1) < ways a b m r := by
  obtain ⟨u,_⟩ := peak_location (lt_trans hkr hm) (by omega : k+1 ≤ a) hb
  obtain ⟨v,w⟩ := peak_location hm ha (by omega : m-r ≤ b)
  have e := not_lt.mp (mt u.mpr (not_lt.mpr fall))
  have g := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hkr) (by omega : 0 < a+b+2)
  exact lt_of_not_ge fun h => (lt_or_eq_of_le h).elim
    (fun y => (not_lt.mpr (le_trans e g.le)) (v.mp y)) (fun y => (ne_of_lt (lt_of_le_of_lt e g)) (w.mp y).symm)

end Peak

end W35I.T0277

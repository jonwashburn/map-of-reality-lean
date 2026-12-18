import Mathlib

/-!
| Square | Catalog sentence (verbatim) | Headline theorems |
|---|---|---|
| T-0013 | "Derive the relation between a macrostate and the number of microstates compatible with it." | `multiplicity`, `partition_sum`, `refinement`, `uniform_pushforward`, `occupation_count`, `two_level` |
-/

namespace W35A.Microstates

open Finset
open scoped Nat

section Counting

variable {X Y Z : Type*} [Fintype X] [DecidableEq Y]

def countOf (f : X → Y) (y : Y) : ℕ := Fintype.card {x // f x = y}

theorem multiplicity (f : X → Y) (y : Y) :
    countOf f y = ∑ x, if f x = y then 1 else 0 := by
  simp [countOf, Fintype.card_subtype, Finset.sum_boole]

theorem empty_iff (f : X → Y) (y : Y) :
    countOf f y = 0 ↔ ∀ x, f x ≠ y := by
  simp [countOf, Fintype.card_eq_zero_iff, isEmpty_subtype]

theorem event_sum (f : X → Y) (s : Finset Y) :
    ∑ y ∈ s, countOf f y = #{x | f x ∈ s} := by
  simp only [countOf, Fintype.card_subtype]
  exact Finset.sum_card_fiberwise_eq_card_filter _ _ _

theorem partition_sum [Fintype Y] (f : X → Y) :
    ∑ y, countOf f y = Fintype.card X := by
  simpa using event_sum f univ

theorem refinement [Fintype Y] [DecidableEq Z] (f : X → Y) (g : Y → Z) (z : Z) :
    countOf (g ∘ f) z = ∑ y ∈ univ.filter (fun y => g y = z), countOf f y := by
  rw [event_sum]
  simp [countOf, Fintype.card_subtype]

def uniformMass (f : X → Y) (y : Y) : ℚ := (countOf f y : ℚ) / Fintype.card X

theorem uniform_pushforward (f : X → Y) (s : Finset Y) :
    (∑ y ∈ s, uniformMass f y) = ∑ _x ∈ univ.filter (fun x => f x ∈ s),
      (1 : ℚ) / Fintype.card X := by
  simp only [uniformMass, ← Finset.sum_div, ← Nat.cast_sum, event_sum, sum_const,
    nsmul_eq_mul, mul_one]

theorem normalized [Fintype Y] [Nonempty X] (f : X → Y) :
    (∀ y, 0 ≤ uniformMass f y) ∧ ∑ y, uniformMass f y = 1 := by
  refine ⟨fun y => by unfold uniformMass; positivity, ?_⟩
  simp only [uniformMass, ← Finset.sum_div, ← Nat.cast_sum, partition_sum]
  exact div_self (by positivity)

end Counting

section Occupations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Words (N : ℕ) (n : ι → ℕ) := {f : Fin N → ι // ∀ i, countOf f i = n i}

abbrev Slots (n : ι → ℕ) := Σ i, Fin (n i)

abbrev Marking {N : ℕ} {n : ι → ℕ} (w : Words N n) :=
  ∀ i, Fin (n i) ≃ {x // w.val x = i}

def flatten {N : ℕ} {n : ι → ℕ} (p : Σ w : Words N n, Marking w) :
    Slots n ≃ Fin N :=
  (Equiv.sigmaCongrRight p.2).trans (Equiv.sigmaFiberEquiv p.1.val)

omit [Fintype ι] in
theorem flatten_label {N : ℕ} {n : ι → ℕ} (p : Σ w : Words N n, Marking w)
    (v : Slots n) : p.1.val (flatten p v) = v.1 := (p.2 v.1 v.2).property

omit [Fintype ι] in
theorem flatten_injective (N : ℕ) (n : ι → ℕ) :
    Function.Injective (flatten (N := N) (n := n)) := by
  rintro ⟨w,h⟩ ⟨w',h'⟩ he
  have hw : w = w' := by
    apply Subtype.ext
    funext x
    obtain ⟨v, rfl⟩ := (flatten ⟨w,h⟩).surjective x
    change w.val _ = w'.val _
    exact (flatten_label ⟨w,h⟩ v).trans (by rw [he]; exact (flatten_label ⟨w',h'⟩ v).symm)
  subst w'
  suffices hh : h = h' by rw [hh]
  funext i
  apply Equiv.ext
  intro j
  apply Subtype.ext
  exact DFunLike.congr_fun he ⟨i,j⟩

omit [Fintype ι] [DecidableEq ι] in
noncomputable def splitSlots {N : ℕ} {n : ι → ℕ} (e : Slots n ≃ Fin N) (i : ι) :
    Fin (n i) ≃ {x // (e.symm x).1 = i} := by
  let f : Fin (n i) → {x // (e.symm x).1 = i} :=
    fun j => ⟨e ⟨i,j⟩, by simp⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro j k h
    have he : (⟨i,j⟩ : Slots n) = ⟨i,k⟩ := e.injective (congrArg Subtype.val h)
    exact (Sigma.mk.inj he).2.eq
  · rintro ⟨x,hx⟩
    obtain ⟨⟨l,j⟩, rfl⟩ := e.surjective x
    simp only [Equiv.symm_apply_apply] at hx
    subst l
    exact ⟨j, rfl⟩

omit [Fintype ι] in
theorem flatten_surjective (N : ℕ) (n : ι → ℕ) :
    Function.Surjective (flatten (N := N) (n := n)) := by
  intro e
  let f : Fin N → ι := fun x => (e.symm x).1
  have hw : ∀ i, countOf f i = n i := fun i =>
    (Fintype.card_congr (splitSlots e i)).symm.trans (Fintype.card_fin (n i))
  refine ⟨⟨⟨f,hw⟩, splitSlots e⟩, ?_⟩
  apply Equiv.ext
  rintro ⟨i,j⟩
  rfl

theorem marked_count (N : ℕ) (n : ι → ℕ) (h : ∑ i, n i = N) :
    Fintype.card (Words N n) * (∏ i, (n i)!) = N ! := by
  classical
  have e : Slots n ≃ Fin N := Fintype.equivOfCardEq (by simp [Slots, h])
  have he := Fintype.card_congr (Equiv.ofBijective flatten
    ⟨flatten_injective N n, flatten_surjective N n⟩)
  have hc (w : Words N n) : Fintype.card (Marking w) = ∏ i, (n i)! := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    let u : Fin (n i) ≃ {x // w.val x = i} :=
      Fintype.equivOfCardEq ((Fintype.card_fin _).trans (w.property i).symm)
    rw [Fintype.card_equiv u, Fintype.card_fin]
  rw [Fintype.card_sigma, Fintype.card_equiv e, Fintype.card_congr e, Fintype.card_fin] at he
  simpa only [hc, sum_const, card_univ, smul_eq_mul] using he

theorem occupation_count (N : ℕ) (n : ι → ℕ) (h : ∑ i, n i = N) :
    Fintype.card (Words N n) = N ! / (∏ i, (n i)!) := by
  have hp : 0 < ∏ i, (n i)! := Finset.prod_pos fun i _ => Nat.factorial_pos _
  rw [← marked_count N n h, Nat.mul_div_cancel _ hp]

theorem impossible_count (N : ℕ) (n : ι → ℕ) (h : ∑ i, n i ≠ N) :
    Fintype.card (Words N n) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun w => h ?_⟩
  simp_rw [← w.property]
  exact (partition_sum w.val).trans (Fintype.card_fin _)

theorem two_level (a b : ℕ) :
    Fintype.card (Words (a + b) ![a, b]) = (a + b).choose b := by
  have hc {α : Type} {s t : Fintype α} : @Fintype.card α s = @Fintype.card α t := by
    rw [Subsingleton.elim s t]
  refine hc.trans ((occupation_count (a + b) ![a, b] (by simp [Fin.sum_univ_two])).trans ?_)
  rw [Fin.prod_univ_two, Nat.add_choose]
  rfl

end Occupations

end W35A.Microstates

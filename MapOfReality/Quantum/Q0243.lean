import Mathlib

-- Derive why many observers agree on an outcome by reading independent copies of its record in the environment.

noncomputable section
namespace W35F.Copies
open Complex
open scoped Classical ComplexConjugate

variable {S X I Y : Type*}

def pull {A : Type*} (e : Equiv.Perm A) (ψ : A → ℂ) (a : A) : ℂ :=
  ψ (e.symm a)

theorem pull_linear {A : Type*} (e : Equiv.Perm A) (a b : ℂ) (ψ φ : A → ℂ) :
    pull e (fun q => a * ψ q + b * φ q) =
      fun q => a * pull e ψ q + b * pull e φ q := rfl

theorem pull_unitary {A : Type*} [Fintype A] (e : Equiv.Perm A) (ψ φ : A → ℂ) :
    ∑ q, conj (pull e ψ q) * pull e φ q = ∑ q, conj (ψ q) * φ q :=
  Equiv.sum_comp e.symm (fun q => conj (ψ q) * φ q)

theorem pull_inverse {A : Type*} (e : Equiv.Perm A) (ψ : A → ℂ) :
    pull e.symm (pull e ψ) = ψ := by
  funext q
  simp [pull]

section Writer

variable (v : S → X) (b : I → X) (c : I → Equiv.Perm X)

def write (J : Set I) (q : S × (I → X)) : S × (I → X) :=
  (q.1, fun i => if i ∈ J then Equiv.swap (b i) (c i (v q.1)) (q.2 i) else q.2 i)

theorem reversible (J : Set I) : Function.Involutive (write v b c J) := by
  intro q
  refine Prod.ext rfl ?_
  funext i
  by_cases h : i ∈ J <;> simp [write, h]

def writer (J : Set I) : Equiv.Perm (S × (I → X)) :=
  (reversible v b c J).toPerm

theorem separate_targets {J K : Set I} (h : Disjoint J K) (q : S × (I → X)) :
    writer v b c J (writer v b c K q) = writer v b c (J ∪ K) q := by
  refine Prod.ext rfl ?_
  funext i
  change (write v b c J (write v b c K q)).2 i = (write v b c (J ∪ K) q).2 i
  by_cases hj : i ∈ J
  · simp [write, hj, Set.disjoint_left.mp h hj]
  · simp [write, hj]

theorem commute_writes {J K : Set I} (h : Disjoint J K) :
    Function.Commute (writer v b c J) (writer v b c K) := by
  intro q
  rw [separate_targets v b c h, separate_targets v b c h.symm, Set.union_comm]

theorem leaves_others (J : Set I) {i : I} (hi : i ∉ J) (q : S × (I → X)) :
    (writer v b c J q).2 i = q.2 i := by
  change (write v b c J q).2 i = _
  simp [write, hi]

theorem imprint (s : S) :
    writer v b c Set.univ (s, b) = (s, fun i => c i (v s)) := by
  refine Prod.ext rfl ?_
  funext i
  change (write v b c Set.univ (s, b)).2 i = _
  simp [write]

def prepared (ψ : S → ℂ) (q : S × (I → X)) : ℂ :=
  if q.2 = b then ψ q.1 else 0

def tag (i : I) (x y : X) : ℂ :=
  if y = c i x then 1 else 0

def readTag (i : I) (y : X) : X := (c i).symm y

theorem tag_readable (i : I) (x y : X) (h : readTag c i y ≠ x) : tag c i x y = 0 := by
  have hne : y ≠ c i x := by
    rintro rfl
    exact h (Equiv.symm_apply_apply (c i) x)
  exact if_neg hne

theorem tag_unit [Fintype X] (i : I) (x : X) :
    ∑ y, normSq (tag c i x y) = 1 := by
  simp [tag, apply_ite]

end Writer

variable [Fintype I]

def branch (v : S → X) (f : I → X → Y → ℂ) (ψ : S → ℂ)
    (s : S) (r : I → Y) : ℂ :=
  ψ s * ∏ i, f i (v s) (r i)

theorem copy_from_blank (v : S → X) (b : I → X) (c : I → Equiv.Perm X)
    (ψ : S → ℂ) (s : S) (r : I → X) :
    pull (writer v b c Set.univ) (prepared b ψ) (s, r) =
      branch v (tag c) ψ s r := by
  let e := writer v b c Set.univ
  have eq : (e.symm (s,r)).2 = b ↔ r = fun i => c i (v s) := by
    have h : (e.symm (s,r)).1 = s := rfl
    constructor
    · intro hr
      have aux : e.symm (s,r) = (s,b) := Prod.ext h hr
      have he := e.symm_apply_eq.mp aux
      rw [show e (s,b) = _ from imprint v b c s] at he
      exact congrArg Prod.snd he
    · intro hr
      have he : (s,r) = e (s,b) := by rw [show e (s,b) = _ from imprint v b c s, hr]
      exact congrArg Prod.snd (e.symm_apply_eq.mpr he)
  change prepared b ψ (e.symm (s,r)) = _
  have hfst : (e.symm (s,r)).1 = s := rfl
  simp only [prepared, eq, hfst, branch, tag, Fintype.prod_ite_zero, Finset.prod_const_one]
  by_cases hr : r = fun i => c i (v s)
  · rw [if_pos hr, if_pos (fun i => congrFun hr i), mul_one]
  · rw [if_neg hr, if_neg (fun h => hr (funext h)), mul_zero]

def reads (d : I → Y → X) (r : I → Y) : I → X := fun i => d i (r i)

def Faithful (d : I → Y → X) (f : I → X → Y → ℂ) : Prop :=
  ∀ i x y, d i y ≠ x → f i x y = 0

variable {d : I → Y → X} {f : I → X → Y → ℂ}

theorem support (v : S → X) (hf : Faithful d f) (ψ : S → ℂ)
    (s : S) (r : I → Y) (h : branch v f ψ s r ≠ 0) :
    reads d r = fun _ => v s := by
  funext i
  by_contra hi
  exact h (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
    (hf i (v s) (r i) hi)))

theorem impossible_disagreement (v : S → X) (hf : Faithful d f) (ψ : S → ℂ)
    (s : S) (r : I → Y) (i j : I) (h : reads d r i ≠ reads d r j) :
    branch v f ψ s r = 0 := by
  by_contra hne
  apply h
  rw [support v hf ψ s r hne]

def select (d : I → Y → X) (i : I) (x : X) (Φ : S → (I → Y) → ℂ)
    (s : S) (r : I → Y) : ℂ :=
  if d i (r i) = x then Φ s r else 0

omit [Fintype I] in
theorem reads_commute (d : I → Y → X) (i j : I) (x y : X) (Φ : S → (I → Y) → ℂ) :
    select d i x (select d j y Φ) = select d j y (select d i x Φ) := by
  funext s r
  simp only [select]
  split_ifs <;> rfl

theorem first_read (v : S → X) (hf : Faithful d f) (ψ : S → ℂ) (i : I) (x : X) :
    select d i x (branch v f ψ) = branch v f (fun s => if v s = x then ψ s else 0) := by
  funext s r
  by_cases hi : d i (r i) = v s
  · simp [select, hi, branch, ite_mul]
  · have hz : (∏ k, f k (v s) (r k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hf i _ _ hi)
    simp [select, branch, hz]

theorem later_read (v : S → X) (hf : Faithful d f) (ψ : S → ℂ)
    (i j : I) (x y : X) :
    select d j y (select d i x (branch v f ψ)) =
      if x = y then select d i x (branch v f ψ) else 0 := by
  rw [first_read v hf, first_read v hf]
  by_cases h : x = y
  · subst y
    rw [if_pos rfl]
    congr 1
    funext s
    split_ifs <;> rfl
  · rw [if_neg h]
    funext s r
    by_cases hy : v s = y
    · simp [branch, hy, Ne.symm h]
    · simp [branch, hy]

variable [Fintype Y]

def UnitResponses (f : I → X → Y → ℂ) : Prop :=
  ∀ i x, ∑ y, normSq (f i x y) = 1

omit [Fintype Y] in
theorem conditional_independence (v : S → X) (f : I → X → Y → ℂ) (ψ : S → ℂ)
    (s : S) (r : I → Y) :
    normSq (branch v f ψ s r) = normSq (ψ s) * ∏ i, normSq (f i (v s) (r i)) := by
  rw [branch, normSq_mul, map_prod]

theorem branch_weight (v : S → X) (hu : UnitResponses f) (ψ : S → ℂ) (s : S) :
    ∑ r, normSq (branch v f ψ s r) = normSq (ψ s) := by
  simp_rw [conditional_independence]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun i y => normSq (f i (v s) y))]
  simp [hu _ _]

theorem off_diagonal (v : S → X) (hf : Faithful d f) (ψ : S → ℂ)
    (i : I) (s t : S) (hne : v s ≠ v t) :
    ∑ r, branch v f ψ s r * conj (branch v f ψ t r) = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  by_cases he : reads d r i = v s
  · have ht : branch v f ψ t r = 0 := by
      by_contra h
      exact hne (he.symm.trans (congrFun (support v hf ψ t r h) i))
    simp [ht]
  · have hs : branch v f ψ s r = 0 := by
      by_contra h
      exact he (congrFun (support v hf ψ s r h) i)
    simp [hs]

variable [Fintype S]

theorem joint_law (v : S → X) (hf : Faithful d f) (hu : UnitResponses f) (ψ : S → ℂ)
    (P : S → (I → X) → Prop) :
    (∑ s, ∑ r, if P s (reads d r) then normSq (branch v f ψ s r) else 0) =
      ∑ s, if P s (fun _ => v s) then normSq (ψ s) else 0 := by
  apply Finset.sum_congr rfl
  intro s _
  conv_rhs => rw [← branch_weight v hu ψ s]
  by_cases hp : P s (fun _ => v s)
  · rw [if_pos hp]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hz : branch v f ψ s r = 0
    · simp [hz]
    · rw [support v hf ψ s r hz, if_pos hp]
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hz : branch v f ψ s r = 0
    · simp [hz]
    · rw [support v hf ψ s r hz, if_neg hp]

theorem same_marginal (v : S → X) (hf : Faithful d f) (hu : UnitResponses f)
    (ψ : S → ℂ) (i : I) (x : X) :
    (∑ s, ∑ r, if reads d r i = x then normSq (branch v f ψ s r) else 0) =
      ∑ s, if v s = x then normSq (ψ s) else 0 :=
  joint_law v hf hu ψ (fun _ a => a i = x)

theorem agreement (v : S → X) (hf : Faithful d f) (hu : UnitResponses f)
    (ψ : S → ℂ) :
    (∑ s, ∑ r, if ∀ i j, reads d r i = reads d r j then normSq (branch v f ψ s r) else 0) =
      ∑ s, normSq (ψ s) := by
  have h := joint_law v hf hu ψ (fun _ a => ∀ i j, a i = a j)
  convert h using 1
  · congr! 6
  · simp

theorem independent_copies [Fintype X] (v : S → X) (b : I → X) (c : I → Equiv.Perm X)
    (ψ : S → ℂ) (P : S → (I → X) → Prop) :
    (∑ s, ∑ r, if P s (reads (readTag c) r) then
       normSq (pull (writer v b c Set.univ) (prepared b ψ) (s,r)) else 0) =
      ∑ s, if P s (fun _ => v s) then normSq (ψ s) else 0 := by
  simp_rw [copy_from_blank]
  exact joint_law v (tag_readable c) (tag_unit c) ψ P

end W35F.Copies

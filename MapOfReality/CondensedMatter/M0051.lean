import Mathlib

namespace W35B.Burgers

abbrev V := ℤ × ℤ × ℤ

inductive Axis
  | x | y | z
  deriving DecidableEq

open Axis FreeAbelianGroup

def step : Axis → V
  | x => (1, 0, 0)
  | y => (0, 1, 0)
  | z => (0, 0, 1)

abbrev Edge := V × Axis
abbrev Chain := FreeAbelianGroup Edge
abbrev Field := Edge → V

def tip (e : Edge) : V := e.1 + step e.2

noncomputable def ends : Chain →+ FreeAbelianGroup V :=
  lift fun e => of (tip e) - of e.1

noncomputable def readout (A : Field) : Chain →+ V := lift A

def rim (p : V) (i j : Axis) : Chain :=
  of (p,i) + of (p + step i,j) - of (p + step j,i) - of (p,j)

theorem circuit (p : V) (i j : Axis) : ends (rim p i j) = 0 := by
  simp only [ends, rim, map_add, map_sub, lift_apply_of, tip]
  rw [add_right_comm p (step i) (step j)]
  abel

def face (p : V) : Axis → Chain
  | x => rim p y z
  | y => rim p z x
  | z => rim p x y

noncomputable def flux (A : Field) (p : V) (i : Axis) : V :=
  readout A (face p i)

def shell (p : V) : Chain :=
  face (p + step x) x - face p x + (face (p + step y) y - face p y) +
    (face (p + step z) z - face p z)

theorem shell_zero (p : V) : shell p = 0 := by
  unfold shell
  simp only [face, rim]
  rw [add_right_comm p (step x) (step y), add_right_comm p (step y) (step z),
      add_right_comm p (step z) (step x)]
  abel

/-- (A : Field) (p : V) : flux A (p + step x) x + flux A (p + step y) y + flux A (p + step z) z = flux A p x + flux A p y + flux A p z -/
theorem junction (A : Field) (p : V) :
    flux A (p + step x) x + flux A (p + step y) y + flux A (p + step z) z =
    flux A p x + flux A p y + flux A p z := by
  have h := congrArg (readout A) (shell_zero p)
  simp only [shell, map_add, map_sub, map_zero] at h
  unfold flux
  rw [← sub_eq_zero]
  convert h using 1
  abel

variable {ι : Type*}

def surface (s : Finset ι) (p : ι → V) (i : ι → Axis) (m : ι → ℤ) : Chain :=
  ∑ a ∈ s, m a • face (p a) (i a)

theorem stokes (A : Field) (s : Finset ι) (p : ι → V) (i : ι → Axis) (m : ι → ℤ) :
    readout A (surface s p i m) = ∑ a ∈ s, m a • flux A (p a) (i a) := by
  simp [surface, map_sum, map_zsmul, flux]

theorem surface_circuit (s : Finset ι) (p : ι → V) (i : ι → Axis) (m : ι → ℤ) :
    ends (surface s p i m) = 0 := by
  have h (q : V) (a : Axis) : ends (face q a) = 0 := by
    cases a <;> apply circuit
  simp [surface, map_sum, map_zsmul, h]

def exactField (u : V → V) : Field := fun e => u (tip e) - u e.1

theorem potential (u : V → V) (c : Chain) :
    readout (exactField u) c = lift u (ends c) := by
  have h : readout (exactField u) = (lift u).comp ends := by
    ext e <;> simp [ends, readout, exactField]
  exact DFunLike.congr_fun h c

def cross (e : Edge) : ℤ :=
  match e with
  | ((a,b,_), y) => if 0 < a ∧ b = 0 then 1 else 0
  | _ => 0

noncomputable def winding : Chain →+ ℤ := lift cross

def jump (b : V) (n : ℤ) : V := n • b

def cut (u : V → V) (b : V) : Field :=
  fun e => exactField u e + jump b (cross e)

def displacement (u : V → V) (b : V) (p : V) (n : ℤ) := u p + jump b n

theorem lift_step (u : V → V) (b : V) (e : Edge) (n : ℤ) :
    displacement u b (tip e) (n + cross e) - displacement u b e.1 n = cut u b e := by
  simp only [displacement, cut, jump, exactField, add_smul]
  abel

theorem circulation (u : V → V) (b : V) (c : Chain) :
    readout (cut u b) c = lift u (ends c) + winding c • b := by
  let L : ℤ →+ V := { toFun := fun n => n • b, map_zero' := zero_smul ℤ b,
                      map_add' := fun m n => add_smul m n b }
  have h : readout (cut u b) = (lift u).comp ends + L.comp winding := by
    ext e <;> simp [ends, readout, cut, exactField, winding, jump, L]
  exact DFunLike.congr_fun h c

/-- (u : V → V) (b : V) (c : Chain) (hc : ends c = 0) : readout (cut u b) c = winding c • b -/
theorem linking (u : V → V) (b : V) (c : Chain) (hc : ends c = 0) :
    readout (cut u b) c = winding c • b := by
  rw [circulation, hc, map_zero, zero_add]

theorem pierced (p : V) (i : Axis) :
    winding (face p i) = if i = z ∧ p.1 = 0 ∧ p.2.1 = 0 then 1 else 0 := by
  obtain ⟨a,d,k⟩ := p
  cases i <;> simp [winding, face, rim, step, cross]
  split_ifs <;> omega


theorem straight (u : V → V) (b p : V) (i : Axis) :
    flux (cut u b) p i = if i = z ∧ p.1 = 0 ∧ p.2.1 = 0 then b else 0 := by
  have h : ends (face p i) = 0 := by cases i <;> apply circuit
  unfold flux
  rw [linking u b _ h, pierced]
  split <;> simp

theorem intersection (u : V → V) (b : V) (s : Finset ι) (p : ι → V)
    (i : ι → Axis) (m : ι → ℤ) :
    readout (cut u b) (surface s p i m) =
      (∑ a ∈ s with i a = z ∧ (p a).1 = 0 ∧ (p a).2.1 = 0, m a) • b := by
  rw [stokes, Finset.sum_filter, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro a _
  rw [straight]
  split <;> simp

theorem cannot_flatten (u : V → V) (b : V) (hb : b ≠ 0) :
    ¬ ∃ v : V → V, cut u b = exactField v := by
  rintro ⟨v,h⟩
  have t : flux (cut u b) (0,0,0) z = b := by simp [straight]
  rw [h, flux, face, potential, circuit, map_zero] at t
  exact hb t.symm

def dot (a b : V) : ℤ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

def screw (b : V) : Prop := b ≠ 0 ∧ ∃ n : ℤ, b = n • step z
def edge (b : V) : Prop := b ≠ 0 ∧ dot b (step z) = 0

theorem screw_cut (u : V → V) (d : ℤ) (hd : d ≠ 0) (k : ℤ) :
    flux (cut u (0,0,d)) (0,0,k) z = (0,0,d) ∧ screw (0,0,d) := by
  refine ⟨by simp [straight], ?_, d, ?_⟩
  · exact fun h => hd (congrArg (fun a : V => a.2.2) h)
  · simp [step, Prod.smul_mk]

theorem edge_cut (u : V → V) (r s : ℤ) (hn : (r,s) ≠ (0,0)) (k : ℤ) :
    flux (cut u (r,s,0)) (0,0,k) z = (r,s,0) ∧ edge (r,s,0) := by
  refine ⟨by simp [straight], ?_, by simp [dot, step]⟩
  exact fun h => hn (congrArg (fun a : V => (a.1, a.2.1)) h)

theorem pure_types_disjoint (b : V) (hs : screw b) : ¬ edge b := by
  obtain ⟨hn, n, rfl⟩ := hs
  rintro ⟨_, h⟩
  simp [step, Prod.smul_mk, dot] at h
  exact hn (by rw [h, zero_smul])

theorem region (A : Field) (s : Finset V) :
    ∑ p ∈ s, (flux A (p + step x) x + flux A (p + step y) y + flux A (p + step z) z) =
      ∑ p ∈ s, (flux A p x + flux A p y + flux A p z) :=
  Finset.sum_congr rfl fun p _ => junction A p

theorem through_line (A : Field) (p : V)
    (hx : flux A (p + step x) x = 0) (hx' : flux A p x = 0)
    (hy : flux A (p + step y) y = 0) (hy' : flux A p y = 0) :
    flux A (p + step z) z = flux A p z := by
  simpa only [hx, hx', hy, hy', zero_add] using junction A p

theorem deform (A : Field) (c d : Chain) (s : Finset ι) (p : ι → V)
    (i : ι → Axis) (m : ι → ℤ) (h : c - d = surface s p i m)
    (ha : ∀ a ∈ s, flux A (p a) (i a) = 0) : readout A c = readout A d := by
  rw [← sub_eq_zero, ← map_sub, h, stokes]
  exact Finset.sum_eq_zero fun a hmem => by rw [ha a hmem, smul_zero]

theorem once_around (u : V → V) (b : V) (c : Chain) (hc : ends c = 0)
    (hw : winding c = 1) : readout (cut u b) c = b := by
  rw [linking u b c hc, hw, one_smul]

end W35B.Burgers

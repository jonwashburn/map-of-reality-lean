import Mathlib

/-!
# W41_T0194: Crooks work fluctuation theorem

Everything below is mathematics about a driven Markov process on an arbitrary measurable state
space. No property of any particular system is assumed.

## Setting (definitions)

* `X` is any measurable space (the states). `ρ` is any nonzero measure on `X` (the reference
  measure: counting measure for a finite system, Lebesgue measure for coordinates).
* `Λ` is any type of control parameters. `E : Λ → X → ℝ` is the energy of a state at a parameter.
* `β : ℝ` is the inverse temperature. The Crooks and Jarzynski statements hold for every real `β`;
  the Second Law statements ask `0 < β`.
* `partitionFn β ρ e = ∫ exp (-(β * e x)) ∂ρ`, `gibbs β ρ e` is the measure with density
  `exp (-(β * e x)) / partitionFn β ρ e` against `ρ`, `freeEnergy β ρ e = -(β⁻¹ * log Z)`.
* `κ : Λ → Kernel X X` are Markov kernels, the thermal relaxation at each parameter value.
* A protocol is any finite list of parameter values `a 0, ..., a (n + 1)`, `a : Fin (n + 2) → Λ`.
  The driven process `pathMeasure β ρ E κ a` is the law of the path `x 0, ..., x n`:
  `x 0` is drawn from the Gibbs measure at `a 0`; for `i = 1, ..., n` the parameter is switched
  from `a (i - 1)` to `a i` at the fixed state `x (i - 1)` and then the state relaxes from
  `x (i - 1)` to `x i` by `κ (a i)`; last, the parameter is switched from `a n` to `a (n + 1)`
  at `x n`. So there are `n + 1` switches and `n` relaxations in between.
* `work E a x = ∑ i, (E (a (i + 1)) (x i) - E (a i) (x i))` is the energy put in at the switches.
* `deltaF β ρ E a` is `freeEnergy` at `a (n + 1)` minus `freeEnergy` at `a 0`.
* The reverse process is the same construction on the reversed protocol `revProtocol a`:
  `pathMeasure β ρ E κ (revProtocol a)`, with its own work `work E (revProtocol a)`.

## Hypotheses of the main theorem `crooks_fluctuation_theorem`

1. `hE`: each of the `n + 2` energies `E (a i)` is measurable.
2. `hint`: each Boltzmann weight `exp (-(β * E (a i) x))` is `ρ`-integrable (the partition
   function is finite, so the Gibbs measure is a probability measure).
3. `hdb`: for the `n` interior values `i = 1, ..., n`, the relaxation kernel `κ (a i)` is in
   detailed balance (`Kernel.IsReversible`) with the Gibbs measure at `a i`.

There is no other hypothesis. The state space, the reference measure, the energies, the number
of steps, the protocol and the kernels are arbitrary.

## What is proved

* `path_crooks`: the law of the forward path has density `exp (β * (W - ΔF))` against the law of
  the time-reversed path of the reverse process. This path-level identity is a theorem, proved by
  induction on the number of steps from single-step detailed balance (`crooks_engine`). It is not
  a hypothesis of any statement about the driven process.
* `work_crooks`: the law of the forward work has density `exp (β * (w - ΔF))` against the law of
  minus the reverse work. `work_crooks_rnDeriv` is the Radon-Nikodym form.
* `work_crooks_singleton`, `work_support_iff`, `work_crooks_ratio`: for every real `w`,
  `P_F (W = w) = exp (β * (w - ΔF)) * P_R (W_R = -w)`; one side is nonzero exactly when the other
  is; and where they are nonzero the ratio is `exp (β * (w - ΔF))`.
* `jarzynski`: `exp (-(β * W))` is integrable and its mean is `exp (-(β * ΔF))`.
* `second_law`, `second_law_eq_iff` (`0 < β`, `W` integrable): `ΔF ≤ mean W` by Jensen's
  inequality for `exp`, with equality exactly when `W = ΔF` almost surely.
* `crooks_finite_state`: for a finite state space with counting measure the only hypothesis is the
  pointwise detailed balance of the transition probabilities; integrability is automatic.

The integrability of `W` in the Second Law is needed for the mean work to be a real number. It is
a stated hypothesis in the general theorem and is proved in the finite case.

## More general than detailed balance

All statements are proved for two kernel families `κ`, `κ'` in duality with respect to the Gibbs
measures (`IsDualPair`: the mass sent from `A` to `B` by `κ` equals the mass sent from `B` to `A`
by `κ'`). The reverse process then runs `κ'`. Detailed balance is the case `κ' = κ`
(`isDualPair_self_iff`), and then the reverse process is the same dynamics on the reversed protocol.

## The lemmas in the section `Abstract`

`lintegral_work_of_path_ratio`, `work_law_of_path_ratio`, `jarzynski_lintegral_of_path_ratio` and
`jarzynski_of_path_ratio` are the measure-theoretic step from a path-level density identity to
statements about work values, for two arbitrary measures on arbitrary measurable path spaces.
Their hypothesis `hpath` is the path-level identity. For the driven process that identity is
proved (`path_crooks`), and every headline theorem applies these lemmas to it.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace W41T0194

noncomputable section

variable {X : Type*} {Λ : Type*}

/-- Time reversal of a path: the same states in the opposite order. -/
def pathRev {n : ℕ} (p : Fin n → X) : Fin n → X := fun i => p (Fin.rev i)

/-- Reversing a path twice gives the path back. -/
theorem pathRev_pathRev {n : ℕ} (p : Fin n → X) : pathRev (pathRev p) = p := by
  funext i
  simp [pathRev]

/-- Reversal turns a state put in front of a path into a state put at its end. -/
theorem pathRev_cons {n : ℕ} (z : X) (q : Fin (n + 1) → X) :
    pathRev (Fin.cons z q : Fin (n + 2) → X) = Fin.snoc (pathRev q) z := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [pathRev]
  · simp [pathRev, Fin.rev_castSucc]

/-- The last state of the reversed path is the first state of the path. -/
theorem pathRev_last {n : ℕ} (q : Fin (n + 1) → X) : pathRev q (Fin.last n) = q 0 := by
  simp [pathRev]

/-- Work along a path: the sum over the `n + 1` parameter switches of the energy jump
`E (a (i + 1)) (x i) - E (a i) (x i)` at the state `x i` where the switch happens. -/
def work (E : Λ → X → ℝ) {n : ℕ} (a : Fin (n + 2) → Λ) (p : Fin (n + 1) → X) : ℝ :=
  ∑ i : Fin (n + 1), (E (a i.succ) (p i) - E (a i.castSucc) (p i))

/-- With a single switch the work is the energy jump at the initial state. -/
theorem work_one_step (E : Λ → X → ℝ) (a : Fin 2 → Λ) (p : Fin 1 → X) :
    work E a p = E (a 1) (p 0) - E (a 0) (p 0) := by
  simp [work]

/-- Work of a path with one more state at the end: the work of the shorter path on the shorter
protocol plus the last energy jump. -/
theorem work_snoc (E : Λ → X → ℝ) {n : ℕ} (a : Fin (n + 3) → Λ) (q : Fin (n + 1) → X) (z : X) :
    work E a (Fin.snoc q z : Fin (n + 2) → X)
      = work E (fun i => a i.castSucc) q
        + (E (a (Fin.last (n + 2))) z - E (a (Fin.last (n + 1)).castSucc) z) := by
  unfold work
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last]
  rfl

/-- The work of a path on the reversed protocol is minus the work of the reversed path on the
protocol. -/
theorem work_rev (E : Λ → X → ℝ) {n : ℕ} (a : Fin (n + 2) → Λ) (q : Fin (n + 1) → X) :
    work E (fun i => a (Fin.rev i)) q = -work E a (pathRev q) := by
  unfold work pathRev
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun i => ?_)
  simp only [Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
  ring

/-- The reversed protocol: the same parameter values in the opposite order. -/
abbrev revProtocol {n : ℕ} (a : Fin n → Λ) : Fin n → Λ := fun i => a (Fin.rev i)

/-- Reversing a protocol twice gives the protocol back. -/
theorem revProtocol_revProtocol {n : ℕ} (a : Fin n → Λ) : revProtocol (revProtocol a) = a := by
  funext i
  simp [revProtocol]

/-- Work is odd under time reversal: the forward work of the reversed path is minus the reverse
work of the path. This is proved from the definition of `work`, not assumed. -/
theorem work_pathRev (E : Λ → X → ℝ) {n : ℕ} (a : Fin (n + 2) → Λ) (q : Fin (n + 1) → X) :
    work E a (pathRev q) = -work E (revProtocol a) q := by
  change work E a (pathRev q) = -work E (fun i => a (Fin.rev i)) q
  rw [work_rev, neg_neg]

variable [MeasurableSpace X]

/-- Partition function `Z = ∫ exp (-(β * e x)) ∂ρ` of the energy `e`. -/
def partitionFn (β : ℝ) (ρ : Measure X) (e : X → ℝ) : ℝ :=
  ∫ x, Real.exp (-(β * e x)) ∂ρ

/-- Gibbs measure of the energy `e`: density `exp (-(β * e x)) / Z` against `ρ`. By Mathlib's
convention for `Measure.tilted` it is the zero measure when the Boltzmann weight is not integrable,
which is why integrability is a stated hypothesis wherever a Gibbs measure is used. -/
def gibbs (β : ℝ) (ρ : Measure X) (e : X → ℝ) : Measure X :=
  ρ.tilted (fun x => -(β * e x))

/-- Free energy `F = -(β⁻¹ * log Z)`. -/
def freeEnergy (β : ℝ) (ρ : Measure X) (e : X → ℝ) : ℝ :=
  -(β⁻¹ * Real.log (partitionFn β ρ e))

/-- The partition function is positive when it is finite and `ρ` is not the zero measure. -/
theorem partitionFn_pos {β : ℝ} {ρ : Measure X} [NeZero ρ] {e : X → ℝ}
    (he : Integrable (fun x => Real.exp (-(β * e x))) ρ) : 0 < partitionFn β ρ e :=
  integral_exp_pos he

/-- The Gibbs measure is a probability measure when the Boltzmann weight is integrable. -/
theorem isProbabilityMeasure_gibbs {β : ℝ} {ρ : Measure X} [NeZero ρ] {e : X → ℝ}
    (he : Integrable (fun x => Real.exp (-(β * e x))) ρ) :
    IsProbabilityMeasure (gibbs β ρ e) :=
  isProbabilityMeasure_tilted he

/-- Integrals against the Gibbs measure in terms of the unnormalized Boltzmann weight. -/
theorem lintegral_gibbs {β : ℝ} {ρ : Measure X} [NeZero ρ] {e : X → ℝ}
    (he : Integrable (fun x => Real.exp (-(β * e x))) ρ) (g : X → ℝ≥0∞) :
    ENNReal.ofReal (partitionFn β ρ e) * ∫⁻ x, g x ∂(gibbs β ρ e)
      = ∫⁻ x, ENNReal.ofReal (Real.exp (-(β * e x))) * g x ∂ρ := by
  have hZ : 0 < partitionFn β ρ e := partitionFn_pos he
  rw [gibbs, lintegral_tilted, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr (fun x => ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hZ.le]
  congr 2
  change partitionFn β ρ e * (Real.exp (-(β * e x)) / partitionFn β ρ e) = _
  field_simp

/-! ## Paths -/

/-- Putting a state in front of a path is measurable. -/
theorem measurable_consMap (n : ℕ) :
    Measurable (fun p : X × (Fin (n + 1) → X) => (Fin.cons p.1 p.2 : Fin (n + 2) → X)) := by
  refine measurable_pi_iff.mpr (fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd

/-- Putting a state at the end of a path is measurable. -/
theorem measurable_snocMap (n : ℕ) :
    Measurable (fun p : (Fin (n + 1) → X) × X => (Fin.snoc p.1 p.2 : Fin (n + 2) → X)) := by
  refine measurable_pi_iff.mpr (fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

/-- Time reversal of paths is measurable. -/
theorem measurable_pathRev (n : ℕ) : Measurable (pathRev : (Fin n → X) → (Fin n → X)) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (Fin.rev i))

/-- Law of the path `x 0, ..., x n` given its initial state `x 0`: the state `x i` is drawn from
`κ (a i) (x (i - 1))` for `i = 1, ..., n`. The values `a 0` and `a (n + 1)` do not enter. -/
def pathKernel (κ : Λ → Kernel X X) :
    (n : ℕ) → (Fin (n + 2) → Λ) → Kernel X (Fin (n + 1) → X)
  | 0, _ => Kernel.deterministic (fun x _ => x) (measurable_pi_lambda _ (fun _ => measurable_id))
  | n + 1, a =>
      (Kernel.id ×ₖ ((pathKernel κ n (fun i => a i.succ)) ∘ₖ (κ (a (Fin.succ 0))))).map
        (fun p : X × (Fin (n + 1) → X) => (Fin.cons p.1 p.2 : Fin (n + 2) → X))

/-- The path law is a Markov kernel. -/
theorem isMarkovKernel_pathKernel (κ : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] :
    ∀ (n : ℕ) (a : Fin (n + 2) → Λ), IsMarkovKernel (pathKernel κ n a)
  | 0, _ => by unfold pathKernel; infer_instance
  | n + 1, a => by
      haveI := isMarkovKernel_pathKernel κ n (fun i => a i.succ)
      unfold pathKernel
      exact Kernel.IsMarkovKernel.map _ (measurable_consMap n)

/-- The path law is a Markov kernel (instance form). -/
instance instIsMarkovKernelPathKernel (κ : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)]
    (n : ℕ) (a : Fin (n + 2) → Λ) : IsMarkovKernel (pathKernel κ n a) :=
  isMarkovKernel_pathKernel κ n a

/-- With no relaxation the path is the initial state. -/
theorem lintegral_pathKernel_zero (κ : Λ → Kernel X X) (a : Fin 2 → Λ) (x : X)
    {f : (Fin 1 → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(pathKernel κ 0 a x) = f (fun _ => x) := by
  unfold pathKernel
  exact Kernel.lintegral_deterministic' _ hf

/-- First-step decomposition of the path law. -/
theorem lintegral_pathKernel_succ (κ : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] (n : ℕ)
    (a : Fin (n + 3) → Λ) (x : X) {f : (Fin (n + 2) → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(pathKernel κ (n + 1) a x)
      = ∫⁻ y, ∫⁻ q, f (Fin.cons x q) ∂(pathKernel κ n (fun i => a i.succ) y)
          ∂(κ (a (Fin.succ 0)) x) := by
  have hc := measurable_consMap (X := X) n
  have h1 : Measurable (fun q : Fin (n + 1) → X => f (Fin.cons x q)) :=
    hf.comp (hc.comp (measurable_const.prodMk measurable_id))
  rw [pathKernel, Kernel.lintegral_map _ hc _ hf, Kernel.lintegral_id_prod (show Measurable (fun p : X × (Fin (n + 1) → X) =>
      f (Fin.cons p.1 p.2)) from hf.comp hc),
    Kernel.lintegral_comp _ _ _ h1]

/-- Under the path law started at `x`, the first state of the path is `x`. -/
theorem lintegral_pathKernel_first (κ : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] (n : ℕ)
    (a : Fin (n + 2) → Λ) (x : X) {g : X × (Fin (n + 1) → X) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g (p 0, p) ∂(pathKernel κ n a x) = ∫⁻ p, g (x, p) ∂(pathKernel κ n a x) := by
  have h1 : Measurable (fun p : Fin (n + 1) → X => g (p 0, p)) :=
    hg.comp ((measurable_pi_apply 0).prodMk measurable_id)
  have h2 : Measurable (fun p : Fin (n + 1) → X => g (x, p)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  cases n with
  | zero => rw [lintegral_pathKernel_zero κ a x h1, lintegral_pathKernel_zero κ a x h2]
  | succ n =>
    rw [lintegral_pathKernel_succ κ n a x h1, lintegral_pathKernel_succ κ n a x h2]
    simp only [Fin.cons_zero]

/-- Measurability of an integral against a kernel evaluated at a measurable point. -/
theorem measurable_lintegral_kernel_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (η : Kernel X B) [IsSFiniteKernel η] {g : A → X} (hg : Measurable g)
    {F : A × B → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun a => ∫⁻ b, F (a, b) ∂(η (g a))) := by
  have h := Measurable.lintegral_kernel_prod_right' (κ := η.comap g hg) hF
  simpa only [Kernel.comap_apply] using h

/-- Last-step decomposition of the path law: a path of `n + 2` states is a path of `n + 1`
states followed by one relaxation from its last state. -/
theorem lintegral_pathKernel_snoc (κ : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] :
    ∀ (n : ℕ) (a : Fin (n + 3) → Λ) (x : X) {f : (Fin (n + 2) → X) → ℝ≥0∞}, Measurable f →
    ∫⁻ p, f p ∂(pathKernel κ (n + 1) a x)
      = ∫⁻ q, ∫⁻ z, f (Fin.snoc q z) ∂(κ (a (Fin.last (n + 1)).castSucc) (q (Fin.last n)))
          ∂(pathKernel κ n (fun i => a i.castSucc) x) := by
  intro n
  induction n with
  | zero =>
    intro a x f hf
    have hG : Measurable (fun q : Fin 1 → X =>
        ∫⁻ z, f (Fin.snoc q z) ∂(κ (a (Fin.last 1).castSucc) (q (Fin.last 0)))) :=
      measurable_lintegral_kernel_comp (κ _) (measurable_pi_apply _)
        (hf.comp (measurable_snocMap 0))
    rw [lintegral_pathKernel_succ κ 0 a x hf, lintegral_pathKernel_zero κ _ x hG]
    have h0 : ∀ y, ∫⁻ q, f (Fin.cons x q) ∂(pathKernel κ 0 (fun i => a i.succ) y)
        = f (Fin.cons x (fun _ => y)) := by
      intro y
      exact lintegral_pathKernel_zero κ _ y
        (hf.comp ((measurable_consMap 0).comp (measurable_const.prodMk measurable_id)))
    simp_rw [h0]
    have hc : ∀ y : X, (Fin.cons x (fun _ : Fin 1 => y) : Fin 2 → X)
        = Fin.snoc (fun _ : Fin 1 => x) y := by
      intro y; funext i; fin_cases i <;> rfl
    simp_rw [hc]
    rfl
  | succ n ih =>
    intro a x f hf
    have hfc : Measurable (fun q : Fin (n + 2) → X => f (Fin.cons x q)) :=
      hf.comp ((measurable_consMap (n + 1)).comp (measurable_const.prodMk measurable_id))
    have hG : Measurable (fun q : Fin (n + 2) → X =>
        ∫⁻ z, f (Fin.snoc q z) ∂(κ (a (Fin.last (n + 2)).castSucc) (q (Fin.last (n + 1))))) :=
      measurable_lintegral_kernel_comp (κ _) (measurable_pi_apply _)
        (hf.comp (measurable_snocMap (n + 1)))
    rw [lintegral_pathKernel_succ κ (n + 1) a x hf,
      lintegral_pathKernel_succ κ n (fun i => a i.castSucc) x hG]
    refine lintegral_congr (fun y => ?_)
    rw [ih (fun i => a i.succ) y hfc]
    refine lintegral_congr (fun q => ?_)
    simp only [Fin.cons_snoc_eq_snoc_cons]
    rfl

/-! ## Work is measurable -/

/-- Work is a measurable function of the path when the energies are measurable. -/
theorem measurable_work {E : Λ → X → ℝ} {n : ℕ} {a : Fin (n + 2) → Λ}
    (hE : ∀ i, Measurable (E (a i))) : Measurable (work E a) := by
  change Measurable (fun p : Fin (n + 1) → X =>
    ∑ i : Fin (n + 1), (E (a i.succ) (p i) - E (a i.castSucc) (p i)))
  exact Finset.measurable_sum _ (fun i _ =>
    ((hE i.succ).comp (measurable_pi_apply i)).sub ((hE i.castSucc).comp (measurable_pi_apply i)))

/-! ## Duality of kernels -/

/-- Two kernels are in duality with respect to `π` when the `π`-mass sent from `A` to `B` by `κ`
equals the `π`-mass sent from `B` to `A` by `κ'`. With `κ' = κ` this is detailed balance. -/
def IsDualPair (κ κ' : Kernel X X) (π : Measure X) : Prop :=
  ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
    ∫⁻ x in A, κ x B ∂π = ∫⁻ y in B, κ' y A ∂π

/-- A kernel is in duality with itself exactly when it is reversible (detailed balance) in
Mathlib's sense. -/
theorem isDualPair_self_iff (κ : Kernel X X) (π : Measure X) :
    IsDualPair κ κ π ↔ Kernel.IsReversible κ π := Iff.rfl

/-- Duality is symmetric. -/
theorem IsDualPair.symm {κ κ' : Kernel X X} {π : Measure X} (h : IsDualPair κ κ' π) :
    IsDualPair κ' κ π := fun _ _ hA hB => (h hB hA).symm

/-- Duality on rectangles extends to all measurable functions of two states. -/
theorem IsDualPair.lintegral_eq {κ κ' : Kernel X X} [IsMarkovKernel κ] [IsMarkovKernel κ']
    {π : Measure X} [IsFiniteMeasure π] (h : IsDualPair κ κ' π)
    {F : X × X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, F (x, y) ∂(κ x) ∂π = ∫⁻ y, ∫⁻ x, F (x, y) ∂(κ' y) ∂π := by
  have hrect : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      (π ⊗ₘ κ) (A ×ˢ B) = ((π ⊗ₘ κ').map Prod.swap) (A ×ˢ B) := by
    intro A B hA hB
    rw [Measure.compProd_apply_prod hA hB, Measure.map_apply measurable_swap (hA.prod hB),
      Set.preimage_swap_prod, Measure.compProd_apply_prod hB hA]
    exact h hA hB
  have hμ : π ⊗ₘ κ = (π ⊗ₘ κ').map Prod.swap := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact hrect A B hA hB
    · rw [← Set.univ_prod_univ]
      exact hrect _ _ MeasurableSet.univ MeasurableSet.univ
  calc ∫⁻ x, ∫⁻ y, F (x, y) ∂(κ x) ∂π
      = ∫⁻ p, F p ∂(π ⊗ₘ κ) := (Measure.lintegral_compProd hF).symm
    _ = ∫⁻ p, F p ∂((π ⊗ₘ κ').map Prod.swap) := by rw [hμ]
    _ = ∫⁻ p, F p.swap ∂(π ⊗ₘ κ') := lintegral_map hF measurable_swap
    _ = ∫⁻ y, ∫⁻ x, F (x, y) ∂(κ' y) ∂π :=
        Measure.lintegral_compProd (hF.comp measurable_swap)

/-- Duality with respect to the Gibbs measure, written with the unnormalized Boltzmann weight. -/
theorem dual_boltzmann {β : ℝ} {ρ : Measure X} [NeZero ρ] {e : X → ℝ}
    (he : Integrable (fun x => Real.exp (-(β * e x))) ρ)
    {κ κ' : Kernel X X} [IsMarkovKernel κ] [IsMarkovKernel κ']
    (h : IsDualPair κ κ' (gibbs β ρ e)) {F : X × X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(β * e x))) * ∫⁻ y, F (x, y) ∂(κ x) ∂ρ
      = ∫⁻ y, ENNReal.ofReal (Real.exp (-(β * e y))) * ∫⁻ x, F (x, y) ∂(κ' y) ∂ρ := by
  haveI := isProbabilityMeasure_gibbs he
  rw [← lintegral_gibbs he (fun x => ∫⁻ y, F (x, y) ∂(κ x)),
    ← lintegral_gibbs he (fun y => ∫⁻ x, F (x, y) ∂(κ' y)), h.lintegral_eq hF]

/-! ## The path-level identity -/

/-- Tonelli step used in the induction: a relaxation from the first state of a path and the path
law started at that state can be integrated in either order. -/
theorem inner_swap (κ' : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ' b)] (η : Kernel X X)
    [IsMarkovKernel η] (n : ℕ) (b : Fin (n + 2) → Λ) (y : X)
    {e : (Fin (n + 1) → X) → ℝ≥0∞} (he : Measurable e)
    {G : (Fin (n + 1) → X) × X → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, e q * ∫⁻ z, G (q, z) ∂(η (q 0)) ∂(pathKernel κ' n b y)
      = ∫⁻ z, ∫⁻ q, e q * G (q, z) ∂(pathKernel κ' n b y) ∂(η y) := by
  have hg : Measurable (fun w : X × (Fin (n + 1) → X) => e w.2 * ∫⁻ z, G (w.2, z) ∂(η w.1)) :=
    (he.comp measurable_snd).mul
      (measurable_lintegral_kernel_comp η measurable_fst
        (F := fun w : (X × (Fin (n + 1) → X)) × X => G (w.1.2, w.2))
        (hG.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  rw [lintegral_pathKernel_first κ' n b y hg]
  have h1 : ∀ q : Fin (n + 1) → X, e q * ∫⁻ z, G (q, z) ∂(η y) = ∫⁻ z, e q * G (q, z) ∂(η y) :=
    fun q => (lintegral_const_mul _ (hG.comp (measurable_const.prodMk measurable_id))).symm
  simp_rw [h1]
  exact lintegral_lintegral_swap
    (((he.comp measurable_fst).mul hG).aemeasurable)

/-- Path-level Crooks identity in unnormalized form, for every measurable test function `f`:
the forward path law started from the Boltzmann weight at `a 0` equals the time-reversed path law
of the dual kernels on the reversed protocol started from the Boltzmann weight at `a (n + 1)`,
weighted by `exp (β * W)`. Proved by induction on the number of relaxations from the duality of
each single relaxation. -/
theorem crooks_engine (β : ℝ) (ρ : Measure X) [NeZero ρ] (E : Λ → X → ℝ)
    (κ κ' : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] [∀ b, IsMarkovKernel (κ' b)] :
    ∀ (n : ℕ) (a : Fin (n + 2) → Λ),
      (∀ i, Measurable (E (a i))) →
      (∀ i, Integrable (fun x => Real.exp (-(β * E (a i) x))) ρ) →
      (∀ i : Fin n, IsDualPair (κ (a i.succ.castSucc)) (κ' (a i.succ.castSucc))
        (gibbs β ρ (E (a i.succ.castSucc)))) →
      ∀ {f : (Fin (n + 1) → X) → ℝ≥0∞}, Measurable f →
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(β * E (a 0) x))) * ∫⁻ p, f p ∂(pathKernel κ n a x) ∂ρ
        = ∫⁻ y, ENNReal.ofReal (Real.exp (-(β * E (a (Fin.last (n + 1))) y))) *
            ∫⁻ q, ENNReal.ofReal (Real.exp (β * work E a (pathRev q))) * f (pathRev q)
              ∂(pathKernel κ' n (fun i => a (Fin.rev i)) y) ∂ρ := by
  intro n
  induction n with
  | zero =>
    intro a hE _ _ f hf
    have hm : Measurable (fun q : Fin 1 → X =>
        ENNReal.ofReal (Real.exp (β * work E a (pathRev q))) * f (pathRev q)) :=
      ((((measurable_work hE).comp (measurable_pathRev _)).const_mul β).exp.ennreal_ofReal).mul
        (hf.comp (measurable_pathRev _))
    refine lintegral_congr (fun x => ?_)
    rw [lintegral_pathKernel_zero κ a x hf, lintegral_pathKernel_zero κ' _ x hm]
    have hp : pathRev (fun _ : Fin 1 => x) = fun _ => x := rfl
    rw [hp, work_one_step, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have h1 : (Fin.last (0 + 1) : Fin (0 + 2)) = 1 := rfl
    rw [h1]
    congr 3
    ring
  | succ n ih =>
    intro a hE hint hdual f hf
    have hE' : ∀ i : Fin (n + 2), Measurable (E (a i.castSucc)) := fun i => hE i.castSucc
    have hint' : ∀ i : Fin (n + 2),
        Integrable (fun x => Real.exp (-(β * E (a i.castSucc) x))) ρ := fun i => hint i.castSucc
    have hdual' : ∀ i : Fin n, IsDualPair (κ (a i.succ.castSucc.castSucc))
        (κ' (a i.succ.castSucc.castSucc)) (gibbs β ρ (E (a i.succ.castSucc.castSucc))) :=
      fun i => hdual i.castSucc
    have hW : Measurable (work E (fun i : Fin (n + 2) => a i.castSucc)) := measurable_work hE'
    have hf₁ : Measurable (fun q : Fin (n + 1) → X =>
        ∫⁻ z, f (Fin.snoc q z) ∂(κ (a (Fin.last (n + 1)).castSucc) (q (Fin.last n)))) :=
      measurable_lintegral_kernel_comp (κ _) (measurable_pi_apply _)
        (hf.comp (measurable_snocMap n))
    have he : Measurable (fun q : Fin (n + 1) → X =>
        ENNReal.ofReal (Real.exp (β * work E (fun i : Fin (n + 2) => a i.castSucc) (pathRev q)))) :=
      (((hW.comp (measurable_pathRev _)).const_mul β).exp).ennreal_ofReal
    have hG : Measurable (fun w : (Fin (n + 1) → X) × X => f (Fin.snoc (pathRev w.1) w.2)) :=
      hf.comp ((measurable_snocMap n).comp
        (((measurable_pathRev _).comp measurable_fst).prodMk measurable_snd))
    have hH : Measurable (fun w : X × X => ∫⁻ q,
        ENNReal.ofReal (Real.exp (β * work E (fun i : Fin (n + 2) => a i.castSucc) (pathRev q))) *
          f (Fin.snoc (pathRev q) w.2)
        ∂(pathKernel κ' n (fun i => a (Fin.rev i).castSucc) w.1)) := by
      refine measurable_lintegral_kernel_comp
        (pathKernel κ' n (fun i => a (Fin.rev i).castSucc)) measurable_fst
        (F := fun w : (X × X) × (Fin (n + 1) → X) =>
          ENNReal.ofReal (Real.exp (β * work E (fun i : Fin (n + 2) => a i.castSucc)
            (pathRev w.2))) * f (Fin.snoc (pathRev w.2) w.1.2)) ?_
      exact (he.comp measurable_snd).mul (hf.comp ((measurable_snocMap n).comp
        (((measurable_pathRev _).comp measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))))
    have hmeas : Measurable (fun p : Fin (n + 2) → X =>
        ENNReal.ofReal (Real.exp (β * work E a (pathRev p))) * f (pathRev p)) :=
      ((((measurable_work hE).comp (measurable_pathRev _)).const_mul β).exp.ennreal_ofReal).mul
        (hf.comp (measurable_pathRev _))
    -- forward side: peel the last relaxation, then use the induction hypothesis
    have step12 : ∫⁻ x, ENNReal.ofReal (Real.exp (-(β * E (a 0) x))) *
          ∫⁻ p, f p ∂(pathKernel κ (n + 1) a x) ∂ρ
        = ∫⁻ y, ENNReal.ofReal (Real.exp (-(β * E (a (Fin.last (n + 1)).castSucc) y))) *
            ∫⁻ q, ENNReal.ofReal
                (Real.exp (β * work E (fun i : Fin (n + 2) => a i.castSucc) (pathRev q))) *
              ∫⁻ z, f (Fin.snoc (pathRev q) z) ∂(κ (a (Fin.last (n + 1)).castSucc) (q 0))
              ∂(pathKernel κ' n (fun i => a (Fin.rev i).castSucc) y) ∂ρ := by
      have h := ih (fun i => a i.castSucc) hE' hint' hdual' hf₁
      simp only [pathRev_last] at h
      refine Eq.trans (lintegral_congr (fun x => ?_)) h
      rw [lintegral_pathKernel_snoc κ n a x hf, Fin.castSucc_zero]
    rw [step12]
    -- swap the two inner integrals
    have step3 : ∀ y : X,
        ∫⁻ q, ENNReal.ofReal
            (Real.exp (β * work E (fun i : Fin (n + 2) => a i.castSucc) (pathRev q))) *
          ∫⁻ z, f (Fin.snoc (pathRev q) z) ∂(κ (a (Fin.last (n + 1)).castSucc) (q 0))
          ∂(pathKernel κ' n (fun i => a (Fin.rev i).castSucc) y)
        = ∫⁻ z, ∫⁻ q, ENNReal.ofReal
              (Real.exp (β * work E (fun i : Fin (n + 2) => a i.castSucc) (pathRev q))) *
            f (Fin.snoc (pathRev q) z)
            ∂(pathKernel κ' n (fun i => a (Fin.rev i).castSucc) y)
            ∂(κ (a (Fin.last (n + 1)).castSucc) y) := fun y =>
      inner_swap κ' (κ (a (Fin.last (n + 1)).castSucc)) n _ y he hG
    simp_rw [step3]
    -- duality of the relaxation at the pivot parameter
    refine Eq.trans (dual_boltzmann (hint (Fin.last (n + 1)).castSucc)
      (show IsDualPair (κ (a (Fin.last (n + 1)).castSucc)) (κ' (a (Fin.last (n + 1)).castSucc))
        (gibbs β ρ (E (a (Fin.last (n + 1)).castSucc))) from hdual (Fin.last n)) hH) ?_
    refine lintegral_congr (fun z => ?_)
    rw [lintegral_pathKernel_succ κ' n (fun i => a (Fin.rev i)) z hmeas]
    simp only [Fin.rev_succ, Fin.rev_zero, pathRev_cons, work_snoc]
    have hsplit : ∀ q : Fin (n + 1) → X,
        ENNReal.ofReal (Real.exp (β * (work E (fun i : Fin (n + 2) => a i.castSucc) (pathRev q)
            + (E (a (Fin.last (n + 2))) z - E (a (Fin.last (n + 1)).castSucc) z)))) *
          f (Fin.snoc (pathRev q) z)
        = ENNReal.ofReal (Real.exp (β * (E (a (Fin.last (n + 2))) z
            - E (a (Fin.last (n + 1)).castSucc) z))) *
          (ENNReal.ofReal
            (Real.exp (β * work E (fun i : Fin (n + 2) => a i.castSucc) (pathRev q))) *
            f (Fin.snoc (pathRev q) z)) := by
      intro q
      rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc,
        mul_comm (ENNReal.ofReal (Real.exp (β * (E (a (Fin.last (n + 2))) z
            - E (a (Fin.last (n + 1)).castSucc) z))))]
    simp_rw [hsplit, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 3
    ring

/-! ## The driven process, its reverse, and the path-level Crooks identity -/

/-- The driven process: initial state from the Gibbs measure at `a 0`, then the path law. -/
def pathMeasure (β : ℝ) (ρ : Measure X) (E : Λ → X → ℝ) (κ : Λ → Kernel X X) {n : ℕ}
    (a : Fin (n + 2) → Λ) : Measure (Fin (n + 1) → X) :=
  (gibbs β ρ (E (a 0))).bind (pathKernel κ n a)

/-- Free energy difference between the last and the first parameter value of the protocol. -/
def deltaF (β : ℝ) (ρ : Measure X) (E : Λ → X → ℝ) {n : ℕ} (a : Fin (n + 2) → Λ) : ℝ :=
  freeEnergy β ρ (E (a (Fin.last (n + 1)))) - freeEnergy β ρ (E (a 0))

/-- Integrals against the driven process. -/
theorem lintegral_pathMeasure (β : ℝ) (ρ : Measure X) (E : Λ → X → ℝ) (κ : Λ → Kernel X X)
    {n : ℕ} (a : Fin (n + 2) → Λ) {f : (Fin (n + 1) → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(pathMeasure β ρ E κ a)
      = ∫⁻ x, ∫⁻ p, f p ∂(pathKernel κ n a x) ∂(gibbs β ρ (E (a 0))) := by
  unfold pathMeasure
  exact Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable

/-- The driven process is a probability measure. -/
theorem isProbabilityMeasure_pathMeasure {β : ℝ} {ρ : Measure X} [NeZero ρ] {E : Λ → X → ℝ}
    (κ : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] {n : ℕ} (a : Fin (n + 2) → Λ)
    (h0 : Integrable (fun x => Real.exp (-(β * E (a 0) x))) ρ) :
    IsProbabilityMeasure (pathMeasure β ρ E κ a) := by
  haveI := isProbabilityMeasure_gibbs h0
  constructor
  rw [← lintegral_one (μ := pathMeasure β ρ E κ a),
    lintegral_pathMeasure β ρ E κ a (f := fun _ => 1) measurable_const]
  simp

/-- `exp (-(β * ΔF))` is the ratio of the partition functions, for every real `β`. -/
theorem exp_neg_beta_freeEnergy_sub {β : ℝ} {ρ : Measure X} [NeZero ρ] {e₀ e₁ : X → ℝ}
    (h₀ : Integrable (fun x => Real.exp (-(β * e₀ x))) ρ)
    (h₁ : Integrable (fun x => Real.exp (-(β * e₁ x))) ρ) :
    Real.exp (-(β * (freeEnergy β ρ e₁ - freeEnergy β ρ e₀)))
      = partitionFn β ρ e₁ / partitionFn β ρ e₀ := by
  have hZ₀ := partitionFn_pos h₀
  have hZ₁ := partitionFn_pos h₁
  by_cases hβ : β = 0
  · subst hβ
    have h01 : partitionFn 0 ρ e₁ = partitionFn 0 ρ e₀ := by simp [partitionFn]
    rw [h01, div_self hZ₀.ne']
    simp
  · unfold freeEnergy
    have hlog : -(β * (-(β⁻¹ * Real.log (partitionFn β ρ e₁))
        - -(β⁻¹ * Real.log (partitionFn β ρ e₀))))
        = Real.log (partitionFn β ρ e₁) - Real.log (partitionFn β ρ e₀) := by
      field_simp
      ring
    rw [hlog, Real.exp_sub, Real.exp_log hZ₁, Real.exp_log hZ₀]

/-- Path-level Crooks identity for every measurable test function. -/
theorem lintegral_path_crooks (β : ℝ) (ρ : Measure X) [NeZero ρ] (E : Λ → X → ℝ)
    (κ κ' : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] [∀ b, IsMarkovKernel (κ' b)]
    {n : ℕ} (a : Fin (n + 2) → Λ)
    (hE : ∀ i, Measurable (E (a i)))
    (hint : ∀ i, Integrable (fun x => Real.exp (-(β * E (a i) x))) ρ)
    (hdual : ∀ i : Fin n, IsDualPair (κ (a i.succ.castSucc)) (κ' (a i.succ.castSucc))
      (gibbs β ρ (E (a i.succ.castSucc))))
    {f : (Fin (n + 1) → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(pathMeasure β ρ E κ a)
      = ∫⁻ q, ENNReal.ofReal (Real.exp (β * (work E a (pathRev q) - deltaF β ρ E a))) *
          f (pathRev q) ∂(pathMeasure β ρ E κ' (revProtocol a)) := by
  have hZ0 := partitionFn_pos (hint 0)
  have hZN := partitionFn_pos (hint (Fin.last (n + 1)))
  have hmeas' : Measurable (fun q : Fin (n + 1) → X =>
      ENNReal.ofReal (Real.exp (β * (work E a (pathRev q) - deltaF β ρ E a))) *
        f (pathRev q)) :=
    ((((((measurable_work hE).comp (measurable_pathRev _)).sub_const _).const_mul β).exp
      ).ennreal_ofReal).mul (hf.comp (measurable_pathRev _))
  have h0 : ENNReal.ofReal (partitionFn β ρ (E (a 0))) ≠ 0 := by
    simpa using hZ0
  refine (ENNReal.mul_right_inj h0 ENNReal.ofReal_ne_top).mp ?_
  have hrev0 : revProtocol a 0 = a (Fin.last (n + 1)) := by simp [revProtocol]
  rw [lintegral_pathMeasure β ρ E κ a hf, lintegral_gibbs (hint 0),
    crooks_engine β ρ E κ κ' n a hE hint hdual hf,
    lintegral_pathMeasure β ρ E κ' (revProtocol a) hmeas', hrev0,
    ← lintegral_gibbs (hint (Fin.last (n + 1)))]
  have hc : ∀ q : Fin (n + 1) → X,
      ENNReal.ofReal (Real.exp (β * (work E a (pathRev q) - deltaF β ρ E a))) * f (pathRev q)
      = ENNReal.ofReal (partitionFn β ρ (E (a (Fin.last (n + 1)))) / partitionFn β ρ (E (a 0))) *
        (ENNReal.ofReal (Real.exp (β * work E a (pathRev q))) * f (pathRev q)) := by
    intro q
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_pos hZN hZ0).le,
      ← exp_neg_beta_freeEnergy_sub (hint 0) (hint (Fin.last (n + 1))), ← Real.exp_add]
    congr 3
    unfold deltaF
    ring
  simp_rw [hc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← mul_assoc, ← ENNReal.ofReal_mul hZ0.le, mul_div_cancel₀ _ hZ0.ne']

/-- **Path-level Crooks identity.** The law of the forward path equals the law of the
time-reversed path of the reverse process, weighted by the density `exp (β * (W - ΔF))`.
In density notation: `p_F (x) / p_R (reversed x) = exp (β * (W x - ΔF))`. -/
theorem path_crooks (β : ℝ) (ρ : Measure X) [NeZero ρ] (E : Λ → X → ℝ)
    (κ κ' : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] [∀ b, IsMarkovKernel (κ' b)]
    {n : ℕ} (a : Fin (n + 2) → Λ)
    (hE : ∀ i, Measurable (E (a i)))
    (hint : ∀ i, Integrable (fun x => Real.exp (-(β * E (a i) x))) ρ)
    (hdual : ∀ i : Fin n, IsDualPair (κ (a i.succ.castSucc)) (κ' (a i.succ.castSucc))
      (gibbs β ρ (E (a i.succ.castSucc)))) :
    pathMeasure β ρ E κ a
      = ((pathMeasure β ρ E κ' (revProtocol a)).map pathRev).withDensity
          (fun p => ENNReal.ofReal (Real.exp (β * (work E a p - deltaF β ρ E a)))) := by
  have hD : Measurable (fun p : Fin (n + 1) → X =>
      ENNReal.ofReal (Real.exp (β * (work E a p - deltaF β ρ E a)))) :=
    ((((measurable_work hE).sub_const _).const_mul β).exp).ennreal_ofReal
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_map (hD.indicator hs) (measurable_pathRev _), ← lintegral_indicator_one hs,
    lintegral_path_crooks β ρ E κ κ' a hE hint hdual (measurable_one.indicator hs)]
  refine lintegral_congr (fun q => ?_)
  by_cases hq : pathRev q ∈ s
  · simp [hq]
  · simp [hq]

/-! ## From paths to work values: the measure-theoretic step -/

section Abstract

variable {ΩF ΩR : Type*} [MeasurableSpace ΩF] [MeasurableSpace ΩR]

/-- Measure-theoretic step: from a path-level density identity `hpath` and oddness of work under
the reversal map to integrals of functions of the work. For the driven process `hpath` is the
theorem `path_crooks`. -/
theorem lintegral_work_of_path_ratio {PF : Measure ΩF} {PR : Measure ΩR} {θ : ΩR → ΩF}
    {WF : ΩF → ℝ} {WR : ΩR → ℝ} {β ΔF : ℝ} (hθ : Measurable θ) (hWF : Measurable WF)
    (hodd : ∀ ω, WF (θ ω) = -WR ω)
    (hpath : PF = (PR.map θ).withDensity
      (fun ω => ENNReal.ofReal (Real.exp (β * (WF ω - ΔF)))))
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, φ (WF ω) ∂PF
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (β * (-WR ω - ΔF))) * φ (-WR ω) ∂PR := by
  have hD : Measurable (fun ω => ENNReal.ofReal (Real.exp (β * (WF ω - ΔF)))) :=
    (((hWF.sub_const ΔF).const_mul β).exp).ennreal_ofReal
  have hφW : Measurable (fun ω => φ (WF ω)) := hφ.comp hWF
  have h1 : ∫⁻ ω, φ (WF ω) ∂((PR.map θ).withDensity
        (fun ω => ENNReal.ofReal (Real.exp (β * (WF ω - ΔF)))))
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (β * (WF ω - ΔF))) * φ (WF ω) ∂(PR.map θ) :=
    lintegral_withDensity_eq_lintegral_mul (PR.map θ) hD hφW
  have h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (β * (WF ω - ΔF))) * φ (WF ω) ∂(PR.map θ)
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (β * (WF (θ ω) - ΔF))) * φ (WF (θ ω)) ∂PR :=
    lintegral_map (hD.mul hφW) hθ
  rw [hpath, h1, h2]
  refine lintegral_congr (fun ω => ?_)
  rw [hodd]

/-- Measure-theoretic step: a path-level density identity gives the same identity for the laws
of the work. For the driven process `hpath` is the theorem `path_crooks`. -/
theorem work_law_of_path_ratio {PF : Measure ΩF} {PR : Measure ΩR} {θ : ΩR → ΩF}
    {WF : ΩF → ℝ} {WR : ΩR → ℝ} {β ΔF : ℝ} (hθ : Measurable θ) (hWF : Measurable WF)
    (hodd : ∀ ω, WF (θ ω) = -WR ω)
    (hpath : PF = (PR.map θ).withDensity
      (fun ω => ENNReal.ofReal (Real.exp (β * (WF ω - ΔF))))) :
    PF.map WF = ((PR.map WR).map Neg.neg).withDensity
      (fun w => ENNReal.ofReal (Real.exp (β * (w - ΔF)))) := by
  have hWR : Measurable WR := by
    have h : WR = fun ω => -WF (θ ω) := by
      funext ω
      rw [hodd, neg_neg]
    rw [h]
    exact (hWF.comp hθ).neg
  have hg : Measurable (fun w : ℝ => ENNReal.ofReal (Real.exp (β * (w - ΔF)))) :=
    (((measurable_id.sub_const ΔF).const_mul β).exp).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hWF hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    Measure.map_map measurable_neg hWR,
    lintegral_map (hg.indicator hs) (measurable_neg.comp hWR),
    ← lintegral_indicator_one (hWF hs)]
  have h := lintegral_work_of_path_ratio hθ hWF hodd hpath (φ := s.indicator 1)
    (measurable_one.indicator hs)
  refine Eq.trans ?_ (h.trans (lintegral_congr (fun ω => ?_)))
  · refine lintegral_congr (fun ω => ?_)
    by_cases hω : WF ω ∈ s
    · simp [hω]
    · simp [hω]
  · by_cases hω : -WR ω ∈ s
    · simp [hω]
    · simp [hω]

/-- Measure-theoretic step: a path-level density identity gives the Jarzynski equality (in
`ℝ≥0∞`, with no integrability hypothesis). -/
theorem jarzynski_lintegral_of_path_ratio {PF : Measure ΩF} {PR : Measure ΩR}
    [IsProbabilityMeasure PR] {θ : ΩR → ΩF}
    {WF : ΩF → ℝ} {WR : ΩR → ℝ} {β ΔF : ℝ} (hθ : Measurable θ) (hWF : Measurable WF)
    (hodd : ∀ ω, WF (θ ω) = -WR ω)
    (hpath : PF = (PR.map θ).withDensity
      (fun ω => ENNReal.ofReal (Real.exp (β * (WF ω - ΔF))))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(β * WF ω))) ∂PF = ENNReal.ofReal (Real.exp (-(β * ΔF))) := by
  have hφ : Measurable (fun w : ℝ => ENNReal.ofReal (Real.exp (-(β * w)))) :=
    (((measurable_id.const_mul β).neg).exp).ennreal_ofReal
  rw [lintegral_work_of_path_ratio hθ hWF hodd hpath hφ]
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (β * (-WR ω - ΔF))) *
      ENNReal.ofReal (Real.exp (-(β * -WR ω))) = ENNReal.ofReal (Real.exp (-(β * ΔF))) := by
    intro ω
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  simp_rw [hpt]
  rw [lintegral_const, measure_univ, mul_one]

/-- Measure-theoretic step: a path-level density identity gives integrability of
`exp (-(β * W))` and the Jarzynski equality. -/
theorem jarzynski_of_path_ratio {PF : Measure ΩF} {PR : Measure ΩR}
    [IsProbabilityMeasure PR] {θ : ΩR → ΩF}
    {WF : ΩF → ℝ} {WR : ΩR → ℝ} {β ΔF : ℝ} (hθ : Measurable θ) (hWF : Measurable WF)
    (hodd : ∀ ω, WF (θ ω) = -WR ω)
    (hpath : PF = (PR.map θ).withDensity
      (fun ω => ENNReal.ofReal (Real.exp (β * (WF ω - ΔF))))) :
    Integrable (fun ω => Real.exp (-(β * WF ω))) PF ∧
      ∫ ω, Real.exp (-(β * WF ω)) ∂PF = Real.exp (-(β * ΔF)) := by
  have hJ := jarzynski_lintegral_of_path_ratio hθ hWF hodd hpath
  have hm : Measurable (fun ω => Real.exp (-(β * WF ω))) := ((hWF.const_mul β).neg).exp
  have hnn : 0 ≤ᵐ[PF] fun ω => Real.exp (-(β * WF ω)) :=
    ae_of_all _ (fun _ => (Real.exp_pos _).le)
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hJ]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable, hJ,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]

end Abstract

/-! ## Second Law from the Jarzynski equality (Jensen) -/

section SecondLaw

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Jensen's inequality for `exp` turns the Jarzynski equality into `ΔF ≤ mean W`. -/
theorem second_law_of_jarzynski {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ}
    {β ΔF : ℝ} (hβ : 0 < β)
    (hexp : Integrable (fun ω => Real.exp (-(β * W ω))) P)
    (hJ : ∫ ω, Real.exp (-(β * W ω)) ∂P = Real.exp (-(β * ΔF)))
    (hW : Integrable W P) : ΔF ≤ ∫ ω, W ω ∂P := by
  have hjen := convexOn_exp.map_integral_le (μ := P) (f := fun ω => -(β * W ω))
    Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ (fun _ => Set.mem_univ _))
    ((hW.const_mul β).neg) hexp
  rw [hJ, integral_neg, integral_const_mul] at hjen
  have h := Real.exp_le_exp.mp hjen
  nlinarith

/-- Equality case of Jensen's inequality for the strictly convex `exp`: given the Jarzynski
equality, `mean W = ΔF` exactly when `W = ΔF` almost surely. -/
theorem second_law_eq_iff_of_jarzynski {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ}
    {β ΔF : ℝ} (hβ : 0 < β)
    (hexp : Integrable (fun ω => Real.exp (-(β * W ω))) P)
    (hJ : ∫ ω, Real.exp (-(β * W ω)) ∂P = Real.exp (-(β * ΔF)))
    (hW : Integrable W P) :
    ∫ ω, W ω ∂P = ΔF ↔ W =ᵐ[P] fun _ => ΔF := by
  constructor
  · intro heq
    have hstrict := strictConvexOn_exp.ae_eq_const_or_map_average_lt (μ := P)
      (f := fun ω => -(β * W ω)) Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ (fun _ => Set.mem_univ _)) ((hW.const_mul β).neg) hexp
    simp only [average_eq_integral] at hstrict
    have hmean : ∫ ω, -(β * W ω) ∂P = -(β * ΔF) := by
      rw [integral_neg, integral_const_mul, heq]
    rcases hstrict with hconst | hlt
    · filter_upwards [hconst] with ω hω
      have h1 : -(β * W ω) = -(β * ΔF) := by
        rw [hω, Function.const_apply, hmean]
      exact mul_left_cancel₀ hβ.ne' (neg_injective h1)
    · exfalso
      rw [hJ, hmean] at hlt
      exact lt_irrefl _ hlt
  · intro hae
    rw [integral_congr_ae hae, integral_const]
    simp

end SecondLaw

/-! ## Crooks, Jarzynski and the Second Law for the driven process -/

/-- **Crooks relation for the work laws.** The law of the forward work equals the law of minus
the reverse work weighted by the density `exp (β * (w - ΔF))`. -/
theorem work_crooks (β : ℝ) (ρ : Measure X) [NeZero ρ] (E : Λ → X → ℝ)
    (κ κ' : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] [∀ b, IsMarkovKernel (κ' b)]
    {n : ℕ} (a : Fin (n + 2) → Λ)
    (hE : ∀ i, Measurable (E (a i)))
    (hint : ∀ i, Integrable (fun x => Real.exp (-(β * E (a i) x))) ρ)
    (hdual : ∀ i : Fin n, IsDualPair (κ (a i.succ.castSucc)) (κ' (a i.succ.castSucc))
      (gibbs β ρ (E (a i.succ.castSucc)))) :
    (pathMeasure β ρ E κ a).map (work E a)
      = (((pathMeasure β ρ E κ' (revProtocol a)).map (work E (revProtocol a))).map
          Neg.neg).withDensity
          (fun w => ENNReal.ofReal (Real.exp (β * (w - deltaF β ρ E a)))) :=
  work_law_of_path_ratio (measurable_pathRev _) (measurable_work hE) (work_pathRev E a)
    (path_crooks β ρ E κ κ' a hE hint hdual)

/-- A density identity between two measures on `ℝ` evaluated at one point. -/
theorem singleton_of_work_law {μF μR : Measure ℝ} {β ΔF : ℝ}
    (h : μF = (μR.map Neg.neg).withDensity
      (fun w => ENNReal.ofReal (Real.exp (β * (w - ΔF))))) (w : ℝ) :
    μF {w} = ENNReal.ofReal (Real.exp (β * (w - ΔF))) * μR {-w} := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' {w} = {-w} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      rw [← hx, neg_neg]
    · intro hx
      rw [hx, neg_neg]
  rw [h, withDensity_apply _ (measurableSet_singleton w), lintegral_singleton,
    Measure.map_apply measurable_neg (measurableSet_singleton w), hpre]

/-- **Crooks relation for every work value.**
`P_F (W = w) = exp (β * (w - ΔF)) * P_R (W_R = -w)` for every real `w`. -/
theorem work_crooks_singleton (β : ℝ) (ρ : Measure X) [NeZero ρ] (E : Λ → X → ℝ)
    (κ κ' : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] [∀ b, IsMarkovKernel (κ' b)]
    {n : ℕ} (a : Fin (n + 2) → Λ)
    (hE : ∀ i, Measurable (E (a i)))
    (hint : ∀ i, Integrable (fun x => Real.exp (-(β * E (a i) x))) ρ)
    (hdual : ∀ i : Fin n, IsDualPair (κ (a i.succ.castSucc)) (κ' (a i.succ.castSucc))
      (gibbs β ρ (E (a i.succ.castSucc)))) (w : ℝ) :
    pathMeasure β ρ E κ a (work E a ⁻¹' {w})
      = ENNReal.ofReal (Real.exp (β * (w - deltaF β ρ E a))) *
        pathMeasure β ρ E κ' (revProtocol a) (work E (revProtocol a) ⁻¹' {-w}) := by
  have hE' : ∀ i, Measurable (E (revProtocol a i)) := fun i => hE (Fin.rev i)
  have h := singleton_of_work_law (work_crooks β ρ E κ κ' a hE hint hdual) w
  rwa [Measure.map_apply (measurable_work hE) (measurableSet_singleton w),
    Measure.map_apply (measurable_work hE') (measurableSet_singleton (-w))] at h

/-- The forward work takes the value `w` with nonzero probability exactly when the reverse work
takes the value `-w` with nonzero probability. -/
theorem work_support_iff (β : ℝ) (ρ : Measure X) [NeZero ρ] (E : Λ → X → ℝ)
    (κ κ' : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] [∀ b, IsMarkovKernel (κ' b)]
    {n : ℕ} (a : Fin (n + 2) → Λ)
    (hE : ∀ i, Measurable (E (a i)))
    (hint : ∀ i, Integrable (fun x => Real.exp (-(β * E (a i) x))) ρ)
    (hdual : ∀ i : Fin n, IsDualPair (κ (a i.succ.castSucc)) (κ' (a i.succ.castSucc))
      (gibbs β ρ (E (a i.succ.castSucc)))) (w : ℝ) :
    pathMeasure β ρ E κ a (work E a ⁻¹' {w}) ≠ 0 ↔
      pathMeasure β ρ E κ' (revProtocol a) (work E (revProtocol a) ⁻¹' {-w}) ≠ 0 := by
  rw [work_crooks_singleton β ρ E κ κ' a hE hint hdual w]
  have hpos : ENNReal.ofReal (Real.exp (β * (w - deltaF β ρ E a))) ≠ 0 := by
    simpa using Real.exp_pos (β * (w - deltaF β ρ E a))
  simp [hpos]

/-- **Crooks ratio.** For every work value `w` with nonzero probability,
`P_F (W = w) / P_R (W_R = -w) = exp (β * (w - ΔF))`. -/
theorem work_crooks_ratio (β : ℝ) (ρ : Measure X) [NeZero ρ] (E : Λ → X → ℝ)
    (κ κ' : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] [∀ b, IsMarkovKernel (κ' b)]
    {n : ℕ} (a : Fin (n + 2) → Λ)
    (hE : ∀ i, Measurable (E (a i)))
    (hint : ∀ i, Integrable (fun x => Real.exp (-(β * E (a i) x))) ρ)
    (hdual : ∀ i : Fin n, IsDualPair (κ (a i.succ.castSucc)) (κ' (a i.succ.castSucc))
      (gibbs β ρ (E (a i.succ.castSucc)))) (w : ℝ)
    (hw : pathMeasure β ρ E κ' (revProtocol a) (work E (revProtocol a) ⁻¹' {-w}) ≠ 0) :
    (pathMeasure β ρ E κ a (work E a ⁻¹' {w})).toReal /
        (pathMeasure β ρ E κ' (revProtocol a) (work E (revProtocol a) ⁻¹' {-w})).toReal
      = Real.exp (β * (w - deltaF β ρ E a)) := by
  haveI := isProbabilityMeasure_pathMeasure κ' (revProtocol a) (hint (Fin.rev 0))
  have hne : (pathMeasure β ρ E κ' (revProtocol a)
      (work E (revProtocol a) ⁻¹' {-w})).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hw, measure_ne_top _ _⟩
  rw [work_crooks_singleton β ρ E κ κ' a hE hint hdual w, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_div_assoc, div_self hne, mul_one]

/-- **Jarzynski equality.** `exp (-(β * W))` is integrable under the driven process and its mean
is `exp (-(β * ΔF))`. -/
theorem jarzynski (β : ℝ) (ρ : Measure X) [NeZero ρ] (E : Λ → X → ℝ)
    (κ κ' : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] [∀ b, IsMarkovKernel (κ' b)]
    {n : ℕ} (a : Fin (n + 2) → Λ)
    (hE : ∀ i, Measurable (E (a i)))
    (hint : ∀ i, Integrable (fun x => Real.exp (-(β * E (a i) x))) ρ)
    (hdual : ∀ i : Fin n, IsDualPair (κ (a i.succ.castSucc)) (κ' (a i.succ.castSucc))
      (gibbs β ρ (E (a i.succ.castSucc)))) :
    Integrable (fun p => Real.exp (-(β * work E a p))) (pathMeasure β ρ E κ a) ∧
      ∫ p, Real.exp (-(β * work E a p)) ∂(pathMeasure β ρ E κ a)
        = Real.exp (-(β * deltaF β ρ E a)) := by
  haveI := isProbabilityMeasure_pathMeasure κ' (revProtocol a) (hint (Fin.rev 0))
  exact jarzynski_of_path_ratio (measurable_pathRev _) (measurable_work hE) (work_pathRev E a)
    (path_crooks β ρ E κ κ' a hE hint hdual)

/-- **Second Law.** For `0 < β` and integrable work, `ΔF ≤ mean W`. The integrability of `W`
is needed for the mean to be a real number; it is automatic on finite state spaces. -/
theorem second_law (β : ℝ) (ρ : Measure X) [NeZero ρ] (E : Λ → X → ℝ)
    (κ κ' : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] [∀ b, IsMarkovKernel (κ' b)]
    {n : ℕ} (a : Fin (n + 2) → Λ)
    (hE : ∀ i, Measurable (E (a i)))
    (hint : ∀ i, Integrable (fun x => Real.exp (-(β * E (a i) x))) ρ)
    (hdual : ∀ i : Fin n, IsDualPair (κ (a i.succ.castSucc)) (κ' (a i.succ.castSucc))
      (gibbs β ρ (E (a i.succ.castSucc))))
    (hβ : 0 < β) (hW : Integrable (work E a) (pathMeasure β ρ E κ a)) :
    deltaF β ρ E a ≤ ∫ p, work E a p ∂(pathMeasure β ρ E κ a) := by
  haveI := isProbabilityMeasure_pathMeasure κ a (hint 0)
  obtain ⟨hexp, hJ⟩ := jarzynski β ρ E κ κ' a hE hint hdual
  exact second_law_of_jarzynski hβ hexp hJ hW

/-- **Equality in the Second Law.** For `0 < β` and integrable work, `mean W = ΔF` exactly when
`W = ΔF` almost surely under the driven process. -/
theorem second_law_eq_iff (β : ℝ) (ρ : Measure X) [NeZero ρ] (E : Λ → X → ℝ)
    (κ κ' : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] [∀ b, IsMarkovKernel (κ' b)]
    {n : ℕ} (a : Fin (n + 2) → Λ)
    (hE : ∀ i, Measurable (E (a i)))
    (hint : ∀ i, Integrable (fun x => Real.exp (-(β * E (a i) x))) ρ)
    (hdual : ∀ i : Fin n, IsDualPair (κ (a i.succ.castSucc)) (κ' (a i.succ.castSucc))
      (gibbs β ρ (E (a i.succ.castSucc))))
    (hβ : 0 < β) (hW : Integrable (work E a) (pathMeasure β ρ E κ a)) :
    ∫ p, work E a p ∂(pathMeasure β ρ E κ a) = deltaF β ρ E a ↔
      work E a =ᵐ[pathMeasure β ρ E κ a] fun _ => deltaF β ρ E a := by
  haveI := isProbabilityMeasure_pathMeasure κ a (hint 0)
  obtain ⟨hexp, hJ⟩ := jarzynski β ρ E κ κ' a hE hint hdual
  exact second_law_eq_iff_of_jarzynski hβ hexp hJ hW

/-- **Crooks relation, Radon-Nikodym form.** The derivative of the law of the forward work with
respect to the law of minus the reverse work is `exp (β * (w - ΔF))`. This is the statement
`P_F (W) / P_R (-W) = exp (β * (W - ΔF))` for arbitrary (continuous or discrete) work laws. -/
theorem work_crooks_rnDeriv (β : ℝ) (ρ : Measure X) [NeZero ρ] (E : Λ → X → ℝ)
    (κ κ' : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] [∀ b, IsMarkovKernel (κ' b)]
    {n : ℕ} (a : Fin (n + 2) → Λ)
    (hE : ∀ i, Measurable (E (a i)))
    (hint : ∀ i, Integrable (fun x => Real.exp (-(β * E (a i) x))) ρ)
    (hdual : ∀ i : Fin n, IsDualPair (κ (a i.succ.castSucc)) (κ' (a i.succ.castSucc))
      (gibbs β ρ (E (a i.succ.castSucc)))) :
    ((pathMeasure β ρ E κ a).map (work E a)).rnDeriv
        (((pathMeasure β ρ E κ' (revProtocol a)).map (work E (revProtocol a))).map Neg.neg)
      =ᵐ[((pathMeasure β ρ E κ' (revProtocol a)).map (work E (revProtocol a))).map Neg.neg]
        fun w => ENNReal.ofReal (Real.exp (β * (w - deltaF β ρ E a))) := by
  haveI := isProbabilityMeasure_pathMeasure κ' (revProtocol a) (hint (Fin.rev 0))
  have hg : Measurable (fun w : ℝ => ENNReal.ofReal (Real.exp (β * (w - deltaF β ρ E a)))) :=
    (((measurable_id.sub_const _).const_mul β).exp).ennreal_ofReal
  rw [work_crooks β ρ E κ κ' a hE hint hdual]
  exact Measure.rnDeriv_withDensity _ hg

/-! ## Detailed balance: the reverse process is the same dynamics on the reversed protocol -/

/-- The heat-bath kernel that redraws the state from `π` is in detailed balance with `π`. So for
every energy function with integrable Boltzmann weights there are kernels meeting the hypotheses
of the main theorem. -/
theorem isReversible_const (π : Measure X) : Kernel.IsReversible (Kernel.const X π) π := by
  intro A B _ _
  simp only [Kernel.const_apply, setLIntegral_const]
  exact mul_comm _ _

/-- **Crooks work fluctuation theorem, with the Jarzynski equality and the Second Law.**
Hypotheses: measurable energies, integrable Boltzmann weights, and detailed balance of each
relaxation with the Gibbs measure at its parameter value. The reverse process is the same
dynamics `κ` on the reversed protocol. Conclusions, in order: the path-level identity; the
identity for the work laws; `P_F (W = w) = exp (β * (w - ΔF)) * P_R (W_R = -w)` for every `w`;
the ratio form where the reverse probability is nonzero; the Jarzynski equality; and, for `0 < β`
and integrable work, `ΔF ≤ mean W` with equality exactly when `W = ΔF` almost surely. -/
theorem crooks_fluctuation_theorem (β : ℝ) (ρ : Measure X) [NeZero ρ] (E : Λ → X → ℝ)
    (κ : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] {n : ℕ} (a : Fin (n + 2) → Λ)
    (hE : ∀ i, Measurable (E (a i)))
    (hint : ∀ i, Integrable (fun x => Real.exp (-(β * E (a i) x))) ρ)
    (hdb : ∀ i : Fin n, Kernel.IsReversible (κ (a i.succ.castSucc))
      (gibbs β ρ (E (a i.succ.castSucc)))) :
    pathMeasure β ρ E κ a
        = ((pathMeasure β ρ E κ (revProtocol a)).map pathRev).withDensity
            (fun p => ENNReal.ofReal (Real.exp (β * (work E a p - deltaF β ρ E a))))
      ∧ (pathMeasure β ρ E κ a).map (work E a)
        = (((pathMeasure β ρ E κ (revProtocol a)).map (work E (revProtocol a))).map
            Neg.neg).withDensity
            (fun w => ENNReal.ofReal (Real.exp (β * (w - deltaF β ρ E a))))
      ∧ (∀ w : ℝ, pathMeasure β ρ E κ a (work E a ⁻¹' {w})
          = ENNReal.ofReal (Real.exp (β * (w - deltaF β ρ E a))) *
            pathMeasure β ρ E κ (revProtocol a) (work E (revProtocol a) ⁻¹' {-w}))
      ∧ (∀ w : ℝ,
          pathMeasure β ρ E κ (revProtocol a) (work E (revProtocol a) ⁻¹' {-w}) ≠ 0 →
          (pathMeasure β ρ E κ a (work E a ⁻¹' {w})).toReal /
            (pathMeasure β ρ E κ (revProtocol a) (work E (revProtocol a) ⁻¹' {-w})).toReal
            = Real.exp (β * (w - deltaF β ρ E a)))
      ∧ ∫ p, Real.exp (-(β * work E a p)) ∂(pathMeasure β ρ E κ a)
          = Real.exp (-(β * deltaF β ρ E a))
      ∧ (0 < β → Integrable (work E a) (pathMeasure β ρ E κ a) →
          deltaF β ρ E a ≤ ∫ p, work E a p ∂(pathMeasure β ρ E κ a)
          ∧ (∫ p, work E a p ∂(pathMeasure β ρ E κ a) = deltaF β ρ E a ↔
              work E a =ᵐ[pathMeasure β ρ E κ a] fun _ => deltaF β ρ E a)) :=
  ⟨path_crooks β ρ E κ κ a hE hint hdb,
    work_crooks β ρ E κ κ a hE hint hdb,
    work_crooks_singleton β ρ E κ κ a hE hint hdb,
    work_crooks_ratio β ρ E κ κ a hE hint hdb,
    (jarzynski β ρ E κ κ a hE hint hdb).2,
    fun hβ hW => ⟨second_law β ρ E κ κ a hE hint hdb hβ hW,
      second_law_eq_iff β ρ E κ κ a hE hint hdb hβ hW⟩⟩

/-- Path-level Crooks identity for single paths, when single states are measurable:
`P_F {x} = exp (β * (W x - ΔF)) * P_R {reversed x}`. -/
theorem path_crooks_singleton [MeasurableSingletonClass X] (β : ℝ) (ρ : Measure X) [NeZero ρ]
    (E : Λ → X → ℝ)
    (κ κ' : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)] [∀ b, IsMarkovKernel (κ' b)]
    {n : ℕ} (a : Fin (n + 2) → Λ)
    (hE : ∀ i, Measurable (E (a i)))
    (hint : ∀ i, Integrable (fun x => Real.exp (-(β * E (a i) x))) ρ)
    (hdual : ∀ i : Fin n, IsDualPair (κ (a i.succ.castSucc)) (κ' (a i.succ.castSucc))
      (gibbs β ρ (E (a i.succ.castSucc)))) (p : Fin (n + 1) → X) :
    pathMeasure β ρ E κ a {p}
      = ENNReal.ofReal (Real.exp (β * (work E a p - deltaF β ρ E a))) *
        pathMeasure β ρ E κ' (revProtocol a) {pathRev p} := by
  have hpre : (pathRev : (Fin (n + 1) → X) → (Fin (n + 1) → X)) ⁻¹' {p} = {pathRev p} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← h, pathRev_pathRev]
    · intro h
      rw [h, pathRev_pathRev]
  have h := congrArg (fun μ : Measure (Fin (n + 1) → X) => μ {p})
    (path_crooks β ρ E κ κ' a hE hint hdual)
  simp only at h
  rw [h, withDensity_apply _ (measurableSet_singleton p), lintegral_singleton,
    Measure.map_apply (measurable_pathRev _) (measurableSet_singleton p), hpre]

/-! ## Finite state spaces -/

section FiniteState

/-- On a countable state space the mass sent from `A` to `B` is a double sum over states. -/
theorem setLIntegral_kernel_eq_tsum [Countable X] [MeasurableSingletonClass X]
    (κ : Kernel X X) (π : Measure X) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, κ x B ∂π
      = ∑' x, ∑' y, A.indicator (fun _ => (1 : ℝ≥0∞)) x *
          B.indicator (fun _ => (1 : ℝ≥0∞)) y * (π {x} * κ x {y}) := by
  rw [← lintegral_indicator hA, lintegral_countable']
  refine tsum_congr (fun x => ?_)
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, ← (κ x).tsum_indicator_apply_singleton B hB,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr (fun y => ?_)
    by_cases hy : y ∈ B
    · simp [hx, hy, mul_comm]
    · simp [hy]
  · simp [hx]

/-- On a countable state space duality follows from the pointwise identity
`π {x} * κ x {y} = π {y} * κ' y {x}`. -/
theorem isDualPair_of_pointwise [Countable X] [MeasurableSingletonClass X]
    {κ κ' : Kernel X X} {π : Measure X}
    (h : ∀ x y, π {x} * κ x {y} = π {y} * κ' y {x}) : IsDualPair κ κ' π := by
  intro A B hA hB
  rw [setLIntegral_kernel_eq_tsum κ π hA hB, setLIntegral_kernel_eq_tsum κ' π hB hA,
    ENNReal.tsum_comm]
  refine tsum_congr (fun y => tsum_congr (fun x => ?_))
  rw [h x y, mul_comm (A.indicator (fun _ => (1 : ℝ≥0∞)) x)]

/-- For a finite state space with counting measure the partition function is the finite
Boltzmann sum. -/
theorem partitionFn_count [Fintype X] [MeasurableSingletonClass X] (β : ℝ) (e : X → ℝ) :
    partitionFn β Measure.count e = ∑ x, Real.exp (-(β * e x)) := by
  unfold partitionFn
  exact integral_count _

/-- For counting measure the Gibbs probability of a state is `exp (-(β * e x)) / Z`. -/
theorem gibbs_count_singleton [MeasurableSingletonClass X] (β : ℝ) (e : X → ℝ) (x : X) :
    gibbs β Measure.count e {x}
      = ENNReal.ofReal (Real.exp (-(β * e x)) / partitionFn β Measure.count e) := by
  rw [gibbs, tilted_apply' _ _ (measurableSet_singleton x), lintegral_singleton,
    Measure.count_singleton, mul_one]
  rfl

/-- For a finite state space, detailed balance of the transition probabilities with the
Boltzmann weights, `exp (-(β * e x)) * κ x {y} = exp (-(β * e y)) * κ y {x}`, gives detailed
balance with the Gibbs measure. -/
theorem isReversible_gibbs_count_of_detailed_balance [Fintype X] [MeasurableSingletonClass X]
    (β : ℝ) (e : X → ℝ) (κ : Kernel X X)
    (h : ∀ x y, ENNReal.ofReal (Real.exp (-(β * e x))) * κ x {y}
      = ENNReal.ofReal (Real.exp (-(β * e y))) * κ y {x}) :
    Kernel.IsReversible κ (gibbs β Measure.count e) := by
  refine isDualPair_of_pointwise (fun x y => ?_)
  have hZ : 0 < partitionFn β Measure.count e := by
    rw [partitionFn_count]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨x, Finset.mem_univ x⟩
  rw [gibbs_count_singleton, gibbs_count_singleton, ENNReal.ofReal_div_of_pos hZ,
    ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, h x y,
    mul_right_comm]

/-- On a countable space a function is almost surely constant exactly when it takes that value
at every point of nonzero mass. -/
theorem ae_eq_const_iff_of_countable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (c : ℝ) :
    f =ᵐ[μ] (fun _ => c) ↔ ∀ ω, μ {ω} ≠ 0 → f ω = c := by
  constructor
  · intro h ω hω
    by_contra hne
    have hsub : ({ω} : Set Ω) ⊆ {ω' | ¬ f ω' = c} := by
      intro ω' hω'
      rw [Set.mem_singleton_iff] at hω'
      rw [hω']
      exact hne
    exact hω (measure_mono_null hsub (ae_iff.mp h))
  · intro h
    rw [Filter.EventuallyEq, ae_iff]
    have hU : {ω | ¬ f ω = c} = ⋃ ω ∈ {ω | ¬ f ω = c}, ({ω} : Set Ω) := by
      rw [Set.biUnion_of_singleton]
    rw [hU, measure_biUnion_null_iff (Set.to_countable _)]
    intro ω hω
    by_contra hne
    exact hω (h ω hne)

/-- **Finite state spaces.** State space finite and nonempty with counting measure, any
energies, any Markov kernels whose transition probabilities are in detailed balance with the
Boltzmann weights at the interior protocol values. No measurability or integrability hypothesis
is needed. Conclusions: the Crooks identity for every single path; the Crooks identity for every
work value; the Jarzynski equality; and for `0 < β` the Second Law `ΔF ≤ mean W`, with equality
exactly when `W = ΔF` on every path of nonzero probability. -/
theorem crooks_finite_state [Fintype X] [Nonempty X] [MeasurableSingletonClass X]
    (β : ℝ) (E : Λ → X → ℝ) (κ : Λ → Kernel X X) [∀ b, IsMarkovKernel (κ b)]
    {n : ℕ} (a : Fin (n + 2) → Λ)
    (hdb : ∀ (i : Fin n) (x y : X),
      ENNReal.ofReal (Real.exp (-(β * E (a i.succ.castSucc) x))) * κ (a i.succ.castSucc) x {y}
        = ENNReal.ofReal (Real.exp (-(β * E (a i.succ.castSucc) y))) *
          κ (a i.succ.castSucc) y {x}) :
    (∀ p : Fin (n + 1) → X, pathMeasure β Measure.count E κ a {p}
        = ENNReal.ofReal (Real.exp (β * (work E a p - deltaF β Measure.count E a))) *
          pathMeasure β Measure.count E κ (revProtocol a) {pathRev p})
      ∧ (∀ w : ℝ, pathMeasure β Measure.count E κ a (work E a ⁻¹' {w})
          = ENNReal.ofReal (Real.exp (β * (w - deltaF β Measure.count E a))) *
            pathMeasure β Measure.count E κ (revProtocol a) (work E (revProtocol a) ⁻¹' {-w}))
      ∧ ∫ p, Real.exp (-(β * work E a p)) ∂(pathMeasure β Measure.count E κ a)
          = Real.exp (-(β * deltaF β Measure.count E a))
      ∧ (0 < β →
          deltaF β Measure.count E a ≤ ∫ p, work E a p ∂(pathMeasure β Measure.count E κ a)
          ∧ (∫ p, work E a p ∂(pathMeasure β Measure.count E κ a) = deltaF β Measure.count E a ↔
              ∀ p, pathMeasure β Measure.count E κ a {p} ≠ 0 →
                work E a p = deltaF β Measure.count E a)) := by
  haveI : NeZero (Measure.count : Measure X) := ⟨Measure.count_ne_zero''⟩
  have hE : ∀ i, Measurable (E (a i)) := fun i => measurable_of_finite _
  have hint : ∀ i, Integrable (fun x => Real.exp (-(β * E (a i) x))) (Measure.count : Measure X) :=
    fun i => Integrable.of_finite
  have hrev : ∀ i : Fin n, IsDualPair (κ (a i.succ.castSucc)) (κ (a i.succ.castSucc))
      (gibbs β Measure.count (E (a i.succ.castSucc))) := fun i =>
    isReversible_gibbs_count_of_detailed_balance β _ _ (hdb i)
  haveI := isProbabilityMeasure_pathMeasure (β := β) (ρ := Measure.count) (E := E) κ a (hint 0)
  have hW : Integrable (work E a) (pathMeasure β Measure.count E κ a) := Integrable.of_finite
  refine ⟨path_crooks_singleton β _ E κ κ a hE hint hrev,
    work_crooks_singleton β _ E κ κ a hE hint hrev,
    (jarzynski β _ E κ κ a hE hint hrev).2, fun hβ => ⟨?_, ?_⟩⟩
  · exact second_law β _ E κ κ a hE hint hrev hβ hW
  · rw [second_law_eq_iff β _ E κ κ a hE hint hrev hβ hW]
    exact ae_eq_const_iff_of_countable _ _ _

end FiniteState

end

end W41T0194
